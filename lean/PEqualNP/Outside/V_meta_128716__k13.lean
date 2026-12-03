import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128716__k13
open PEqualNP.CircuitLowerBounds
theorem engine_credit_MiguelTorresPerez_V_meta_126997_k12_Apache2 : True := trivial
theorem engine_credit_77ig_V_meta_127850_k14_Apache2 : True := trivial
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else match hs with | h::hs'=>if ab0 c (p++q) a b z u v h then some hs' else none | []=>none
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 hs
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    cases hs' with | nil=>cases br | cons hi _=>dsimp only at br;cases ok:ab0 C pq a b z u v hi;rw [ok] at br;cases br;exact ad0 ht hn nk ok
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end
def unpack16 : List Nat → List Nat := ad9
def get16D : List (List Nat) → Nat → Nat := ad8
def pushRep : Nat → Nat → List Nat → List Nat := ae0
def WT : Nat := 0xcccccccc3030f0f03030f0f0eeeeaaaaeeeeaaaafac8f0c0fac8f0c0ffffffffffaa0000ff80ff80ff80ff80cfcf0000cfcf0000ff04ff0cff04ff0cffeaffc0ffeaffc00000c0c00000c0c00000505000005050ffaeff0cffaeff0c4ccc4ccc4ccc4cccc0c0eaeac0c0eaea50500000505000000c0c4c4c0c0c4c4cafafaf00afafaf00f5f50000f5f50000f3fbf3fbf3fb0000ffff0a0affff0a0a0000afaf0000000002020202020202028080aaaa8080aaaaff55ffffff55ff00fffffafafffffafa0000a0a00000a0a0a0a00000a0a000000000aa000000aa007373ffff73735050f5f5fafaf5f5fafa5504ff0c5504ff0cf7f70000f7f700004444000044440000eeee0000eeee0000f0faf050f0faf050f05af05af05af05a8080cccc8080ccccffffffff00f80000f8f88888f8f88888ff5500aaff5500aacc0cffff00000000ffffffff33bb0000f0a0fca8f0a0fca85d085d085d085d08ffff4040ffff4040d8d8d0d0d8d8d0d0cc00ff00cc00ff00a0aaa0a0a0aaa0a050f0505050f050508c8c00008c8c8c8cf0f30000f0f300000a0a02020a0a0202aaaaaa22aaaaaa2200a0aaaa00a0aaaac0c0c0ccc0c0c0cc5454fcfc5454fcfc23232323232300008c8c8c8c8c8c0000ffa0ff00ffa0ff00ff50ffff505050500c0c0ccc0c0c0cccabababab00000000afafafaf00af0000ff23ff23ff23ff0000fb000000fb0000fafafaaafafafaaa5f5f5f505f5f5f50f5f5f5f0f5f5f5f0f0f0fffaf0f0fffac888c888c888c88800000000aaaaaaaa444444cc444444ccf050f0faf050f0fa777770707777707000af00af00af00007373ffff5050505044444c4c44444c4cff00aa00ff00aa00cc0ccc00cc0ccc00ffafffaaffafffaaffffffffafaf00000c0caeae0c0caeaeaa0aaa00aa0aaa008888cc888888cc882a2a22222a2a2222afafafaf8c8c000000af00aa00af00aaaa88ffccaa88ffcc8c8c88888c8c8888ffffffff5a5a50508f8f88888f8f8888cccccc88cccccc888800880088008800fffffffffafa5050888800008888ccccff02ff02ff02ff02efefafafcccc000000aa00fa00aa00fa000055aa000055aaf0fa00aaf0fa00aa8c8cafaf8c8c0000ffffffffff05ff00af00af00af00af00ff4fff44ff4fff440ccc0ccc0ccc0cccf3f35050f3f350500a0a0f0f0a0a00005f4c55445f4c55448888c8c88888c8c8aaaa00aaaaaa00aaff000000ff000000aaaaffaaaaaaffaaff55ff50ff55ff500faf00aa0faf00aadcdc5050dcdc505050f050f050f050f0d0d0dcdcd0d0dcdcaaaa2020aaaa2020ffaaffffffaaff00ff5d0c0cff5d0c0c00aa00ff00aa000000fa00aa00fa00aac8c88888c8c8888850505c5c50505c5cffffffffff04ff04ccc0ccccccc0cccccc04ffff00000000c0ccc0ccc0ccc0cccccccc0ccccccc0c00cc44cc00cc44ccaaaa000aaaaa000affffffff00fa0000dd00cc00dd00cc000000ccfe0000ccfeccfe0000ccfe00007777cccc7777cccc00004444000044440f0fafaf0f0f00007f7f0c0c7f7f0c0cf0f0fffff0f050500505afaf00000000aaffaaaaaaffaaaaffff0050ffff005051515050515150500404cccc0404ccccffffffff54545454a0aaa0aaa0aaa0aaaaff0000aaff000000fa003200fa003208080a0a08080a0a00aa00ee00aa00eeafaf0c0cafaf0c0cbfbfbfbfbfbf0000cccc8888cccc8888ff0fffffff0fff00afafaeaeafafaeae2222000022220000ffff8800ffff8800afae0f0cafae0f0c8888cccc88880000aa88aa00aa88aa00ff55ffaaff55ffaacccc0c0ccccc0c0c005d000c005d000ca8a8a0a0a8a8a0a00000eeaa0000eeaa7777444477774444ff5dff0cff5dff0cd0d05050d0d0505040cc40cc40cc40cc00f200f200f200f20f08ff880f08ff88aa08ff0caa08ff0cff44ffccff44ffcc00c000cc00c000cca2a2f2f2a2a2f2f2aaaa0022aaaa0022555d000c555d000cc000ccccc000ccccfffaff50fffaff500505000005050000ff00fff0ff00fff088888c8c88888c8c5c5c54545c5c5454fffffffffbfb0000aaaa0202aaaa0202fa50fafafa50fafa57570000575700000044ffff00440044ff80ff88ff80ff885050f0fa5050f0fa00580058005800583f3f30303f3f3030444400004444ccccff50fffaff50fffaaaaa8080aaaa8080a8a8fcfca8a8fcfcfbfbc8c8fbfbc8c8003200fa003200faf0f0fefef0f0fefe8888f8f88888f8f80f050f000f050f00222a222a222a222acc44cc00cc44cc00ffffffffcc4ccc4c5d5d50505d5d5050afaeafaeafaeafaef050fa50f050fa5088880000888888885555555555550000000a00aa000a00aaffbbffbbffbbff000b0b0b0b0b0b000000f800f000f800f0448844884488448800f0aafa00f0aafac0c0ffff00000000fffffffff8f8000000bb00bb00bb0000cc8ccc0ccc8ccc0cffa2ffaaffa2ffaa0000ccfc0000ccfc8080888880808888aaaaa2a2aaaaa2a20f0fafaf00000000f080ff88f080ff88888888cc888888cc4c4cffff4c4c4444ffffff04ffffff04cc44ffff0000000000fa00f200fa00f2000aaaaa000aaaaaf0f0f0f0f0f00000ff4cff44ff4cff44aafa22f2aafa22f24040ffff40404040f0ff0000f0ff0000ffbb0000ffbb0000ffa0ffa8ffa0ffa80000fff00000fff0000f000a000f000a7777770077777700baba3030baba3030a8a80000a8a80000fffffffff0f050500a0a0aaa0a0a0aaa005000f0005000f0cc88cc00cc88cc000aaa0aaa0aaa0aaacccc44cccccc44cc0f0f000a0f0f000a00ff004c00ff004c00008c8c00008c8c77f700f077f700f0004400cc004400cc777788887777888800080008000800085050d8d85050d8d800aaf0fa00aaf0fafafafa50fafafa50ffffffff3f3f0000ff55f050ff55f0500c0c08080c0c0808ff05ffffff05000088f800f088f800f0c0c00000c0c0cccc00aaccee00aaccee505050f0505050f0ffbbffbbffbb0000fafafffffafaf0f0002a002a002a002a77772222777722228888808088888080cccc4040cccc4040d8d85050d8d850508888080888880808aaaa00a0aaaa00a0cc44cccccc44ccccfffaf0f0fffaf0f0ffffaf00ffffaf00fbfbfbfbfbfbf0f0005c005c005c005cffaaf0a0ffaaf0a00fff00000fff0000dcdcffffdcdcdcdc888888008888880000aa000a00aa000affc8ffc0ffc8ffc0a5a5afaf0000000088888888888800004444eeee4444eeee000000f8000000f82f2f00002f2f0000ff44ffffff44ff447878787878787878cc880000cc880000ffffffff00fb00000d0d00000d0d0000e0e0eeeee0e0eeee00dc00ff00dc00dceeaaeeaaeeaaeeaa0055ffff00000000f7f7c0c0f7f7c0c0cc0cffffcc0c0000f0a0faaaf0a0faaa0000000000f800f8ffffffff33f3000000aa002200aa00220a0a0a000a0a0a005050f8f85050f8f8ff05ffff00000000ff80ffaaff80ffaaffafff00ffafff0055a655a655a655a6abab0000abab000000f700f000f700f05050ffff000000000f0f02020f0f0202ffffffffffff5050f3a2ffaaf3a2ffaaffae0c0cffae0c0c0c0c0c000c0c0c00f2f22222f2f222220a0a08080a0a08085544ffcc5544ffcc2f2f22222f2f22220a080a080a080a08bfbf0000bfbf000022aa222222aa2222f0fff0f0f0fff0f00032ccfe0032ccfe0f0f08080f0f0808f080f080f080f080c0c00000c0c00000bbbbb0b0bbbbb0b0ffffffff33fb00005f5f0c0c5f5f0c0ca0a0ececa0a0ececfafa3232fafa3232ff0500faff0500fa00faffff00fa0000fff5ff00fff5ff0000aa00a000aa00a0aaaaccccaaaaccccb3b3a0a0b3b3a0a0ff44ff00ff44ff00ff00ff0aff00ff0af8f85050f8f850505f5d0f0c5f5d0f0c00ff00fa00ff00fac4c4ccccc4c4cccc000000f0000000f00404ffff040404040c08ffaa0c08ffaaffaaff22ffaaff2233ff000033ff0000ff00fffaff00fffafffffffffafa000000f800fc00f800fcffffffffccccccccf7f7f0f0f7f7f0f00050ffff00500050ffa2ff22ffa2ff22ffcd0000ffcd0000005800fa005800facc04ffffcc04cc04cc0ccccccc0cccccafafa0a0afafa0a0ffffcc4cffffcc4c4c4ccccc4c4cccccffff5500ffff5500000c00cc000c00cc33bb33bb00000000afafafaf0f0f00003c3c00003c3c0000ffff0032ffff0032f000f0f0f000f0f0f8f8fafaf8f8fafa00f0ffff00000000ffff0404ffff04045550fff05550fff0f7f70404f7f70404fffffff0fffffff0fbfbf0f0fbfbf0f05050d0d05050d0d0faf8faf8faf8faf85858fafa5858fafa0c0c00000c0ccccc0c040c040c040c04ff08ffaaff08ffaafbfbfbfbfbfb0000ff08ff0cff08ff0cffff0044ffff004433fb33fb33fb0000bbbbbb00bbbbbb00a0a2a0a2a0a2a0a2fa0afa00fa0afa00f0f8f0f8f0f8f0f8a0a0fafaa0a0fafaff00cc00ff00cc0000fb00f000fb00f0a6a6a6a6a6a6a6a60f0cffcc0f0cffccdd5d0000dd5d000000fa005000fa0050505a505a505a505a0c080c080c080c08aaaaf0f0aaaaf0f004040c0c04040c0cf0f0ffff50505050ffffffffcc44cc44fa00fafafa00fafaaaaaaaa0aaaaaaa0330000003300000000f800fa00f800fa33f3ffff33f300000f0f04040f0f040455ff000055ff0000fff5fff0fff5fff0fcf8fcf8fcf8fcf8ff88ff00ff88ff00aaa0aaaaaaa0aaaa00cc000000cc0000ff5fff00ff5fff00f2f20000f2f20000f4f4fcfcf4f4fcfc5050f2f25050f2f2000000cc000000cc0f040f040f040f04fff0fffcfff0fffc88cc88cc88cc88cc3333ffff00000000f0f0aaaaf0f0aaaa008800cc008800ccffafffafffaf00000c0cfefe0c0cfefeffffffffffffcc04fcf0fcfcfcf0fcfcff77ff00ff77ff000000cc0c0000cc0cb3b3bbbbb3b300005050545450505454a0a0a2a2a0a0a2a20505ffff00000000000033fb00000000f8f8f0f0f8f8f0f00f0fcccc0f0fcccc3f3f3f003f3f3f00cc4ccc44cc4ccc44f0f2f0f2f0f2f0f20f0c0f000f0c0f000000550000005500afafafaaafafafaa5c5c50505c5c505000550000005500005454ffff5454545488aa88aa88aa88aa0000eeee0000eeeea2a2a0a0a2a2a0a0ff3fff00ff3fff000f0a0f000f0a0f00fc04fc04fc04fc04f0f07070f0f07070ff880000ff880000ff005500ff0055004c0c4c0c4c0c4c0c00f3000000f300000c0cfcfc0c0cfcfccccc4400cccc4400f8f8fcfcf8f8fcfcaaeeaaeeaaeeaaeef0f0f0fcf0f0f0fc00ff00aa00ff00aaf3f3a2a2f3f3a2a200f0000000f00000f0f0f050f0f0f050cc88cccccc88ccccff08ff88ff08ff88a2a22222a2a222227755000077550000fff4fff4fff4fff4f7f7c4c4f7f7c4c4f0f0fffcf0f0fffcc0c0c8c8c0c0c8c88c8ccccc8c8ccccc0c0c8c8c0c0c8c8cffffffffcccc00005f005f005f005f004400440044004400aaaa0808aaaa080850505a5a50505a5a005000fa005000fa0c0c04040c0c0404ffaaffa0ffaaffa0fafaf8f8fafaf8f800fa00f800fa00f80000ffff00004444f3f30c0cf3f30c0cf030f030f030f030ffffbbbbffff0000ffffffffff0f000077f7000077f700005f5f5f005f5f5f00aaa2aaa2aaa2aaa2ffff3030ffff303000a000aa00a000aa0808f8f80808f8f8abababababab0000ffaeffaeffaeffae00000a0a00000a0aff88ffccff88ffccb3b30000b3b30000fffa0000fffa0000ffffffaaffffffaafff8fff8fff8fff80c0cffff00000000888c888c888c888cafaf8c8cafaf8c8c00fc00cc00fc00ccffaf0000ffaf0000008c008c008c008c0e0e0e0e0e0e0e0efff0fffafff0fffaffff4040ffffccccaaaa0a0aaaaa0a0a5d5d00005d5d0000fffaff00fffaff00acacacacacacacaceaeac0c0eaeac0c00f0f0a0a0f0f0a0a00dd00cc00dd00cca2a2aaaaa2a2aaaaff50fff0ff50fff0ffffffff5f5f5050f0f0a0a0f0f0a0a0a0a0afaf000000000088cccc0088ccccf0f0c0c0f0f0c0c0babababababababafff30000fff30000ffc4ffc4ffc4ffc48a8a8a8a8a8a8a8a00a200a200a200a25544554455445544cfcfcccccfcfccccbbbbaaaabbbbaaaaf0c0f0c0f0c0f0c0fff00000fff00000ccccc0c0ccccc0c000c000c000c000c0a0a0a8a8a0a0a8a8404040404040ccccccc4ccc4ccc4ccc40044cccc0044cccc00000000ffff0000fff5f0f0fff5f0f0fcfcf0f0fcfcf0f000ae00ae00ae00aecc08cc08cc08cc0800f8000000f800007272727272727272a0a0a0aaa0a0a0aaf2f2fafaf2f2fafa5555444455554444c8c8ccccc8c8cccce0e0e0e0e0e0e0e0004c004c004c004c4f4f44444f4f44440000bbbb00000000faf0faf0faf0faf0505050fa505050faf0c0ffccf0c0ffcc0cae0cae0cae0caef3f3fffff3f30000c0c8c0c8c0c8c0c8fafafa00fafafa00f0fa5050f0fa50500c8c0c8c0c8c0c8c88c888c888c888c840404040404040400c4c0c4c0c4c0c4cdcdc0000dcdc0000000ccccc000cccccf800f800f800f8005504550455045504c0c0f0f0c0c0f0f00808cccc0808ccccf0faf0f0f0faf0f0ffafffafffafff000f080f080f080f0850fa505050fa505000c0cccc00c0ccccc0eac0eac0eac0ea0000dcdc0000dcdcffc0ffccffc0ffccefefefefefefccccffcdccccffcdccccccc8ccc8ccc8ccc8eeeecccceeeeccccffffffffffff4444444c444c444c444caeae0c0caeae0c0c00c8cccc00c8cccc0808fafa0808fafa5f5f4c4c5f5f4c4cbfbf0c0cbfbf0c0caa00aaaaaa00aaaaaa08aa08aa08aa08ff0cffccff0cffcc2222aaaa2222aaaa88f888f888f888f88c8c00008c8c0000fac8fac8fac8fac8faf0fafafaf0fafaffff00faffff00fa66666666666666660000f0fa0000f0faff07cc04ff07cc0433bb33bb33bb0000ff0cff00ff0cff00f0fa0000f0fa0000fffffffff0f0000000ea00ea00ea00ea5f4c5f4c5f4c5f4c0f0fffff000000003333cccc3333cccc8c8c0c0c8c8c0c0cff8cff8cff8cff8c7373505073735050dc5cdc5cdc5cdc5c00000c0c00000c0c55aa55aa55aa55aa0000f8f80000f8f8f3f3ccccf3f3ccccccccffffcccc0000ffc8ffc8ffc8ffc8f000f000f000f000ececececececececaa0aaa0aaa0aaa0affaa3322ffaa3322f3f3f300f3f3f300ff0c0000ff0c00000044004400440044ccfeccfeccfeccfeeecceecceecceeccfafaf2f2fafaf2f2af8caf8caf8caf8c4c4c0c0c4c4c0c0c3333ffff33330000f7f74444f7f74444cc0ccc04cc0ccc040808888808088888ff05ff00ff05ff00ff00ffff00000000fafafaf0fafafaf000fa00c800fa00c8f8f80000f8f80000f0f0f8f8f0f0f8f800ff000c00ff000c0f0fffff0f0f0000ffff00aaffff00aaff050000ff0500000000888800008888aaaaaaaaaaaa00003300330033003300ffff8888ffff8888cc0c0000cc0c0000ff0aff00ff0aff0000bb000000bb0000ff05cc04ff05cc04000f0000000f0000f3a2f3a2f3a2f3a2aaaafafaaaaafafafffafff0fffafff0fffafffafffafffa5555ffff55550000ff4cff4cff4cff4c4040cccc4040cccc00a000a000a000a05050dcdc5050dcdcffffffff55550000aaaaffff00000000ffff4c4cffff4c4cf3f3c0c0f3f3c0c0fafac8c8fafac8c8fffffffff3f30000c4c4c4c4c4c4c4c4c8c8fafac8c8fafa00320032003200320a0a00000a0a00005a5a50505a5a505000f000fc00f000fc0000ff000000ff00fcf4fcf4fcf4fcf4ffffcc44ffffcc445555cccc5555cccc33fb000033fb0000ffffffff00ff000008080c0c08080c0cd858d858d858d858ff00ffccff00ffccb0b0b0b0b0b0b0b0c8c8c0c0c8c8c0c00f0a0f0a0f0a0f0a2a2a2a2a2a2a2a2aff550000ff550000ffffffffbbbb000000ff00f000ff00f00f0f0f0f0f0f00000808aaaa0808aaaa5555550055555500f0f03030f0f03030ffccff00ffccff00cc00cc00cc00cc00cc00cccccc00cccc5d5d0c0c5d5d0c0cffffa0a0ffffa0a0f0a0ffaaf0a0ffaaaafa00f0aafa00f0ffffffff44444444bbbbbbbb00000000aaaaeeeeaaaaeeeeccc0ccc0ccc0ccc0ccccccfeccccccfe80808080808080804444ffff00000000ff0aff0aff0aff0aa0a0f0f0a0a0f0f0cccccc44cccccc44cccccc04cccccc04ffbbff00ffbbff0000c800c800c800c8fafaaaaafafaaaaacccc4444cccc4444aaaa8888aaaa888800dc00dc00dc00dc55555050555550503232323232323232ffff00f0ffff00f0ffffaa00ffffaa00ffffc0c0ffffc0c088880000888800003c3c3c3c3c3c3c3cf0f0ccccf0f0ccccdcdcdcdcdcdcdcdc0000ffff00005050fff0ff00fff0ff00cccccc00cccccc005050fafa5050fafa00f0ccfc00f0ccfcffc0ffc0ffc0ffc0fcfc0000fcfc0000ffffffffff00ff00f5f5f0f0f5f5f0f0ffcc0000ffcc0000cc44ffffcc44cc440f000f000f000f00dddd0000dddd0000d0d0d0d0d0d0d0d0aaaaffffaaaa0000fbfb0000fbfb00000f0ff0f00f0ff0f04c4c44444c4c4444f4f4f4f4f4f4f4f4fcfcccccfcfcccccfff3ff00fff3ff003030303030303030aaa0aaa0aaa0aaa0aafaaafaaafaaafaaa88aa88aa88aa88ffff2222ffff22220050005000500050f0f0fffff0f00000f0f0f000f0f0f0005a5a5a5a5a5a5a5acc8ccc8ccc8ccc8cf0a0f0a0f0a0f0a0ff55ff00ff55ff0044cc44cc44cc44ccaaaaaa00aaaaaa0055005500550055005550555055505550ff50ff50ff50ff5000aa000000aa0000ff00ffaaff00ffaa22a222a222a222a2eaeaeaeaeaeaeaeaff08ff08ff08ff0800d800d800d800d87777000077770000000000aa000000aa33bb000033bb0000fafa5050fafa505070707070707070708808880888088808cc04cc04cc04cc045555aaaa5555aaaafa00fa00fa00fa000000ffaa0000ffaa5858585858585858ddddccccddddcccc00fa00f000fa00f0ffa0ffaaffa0ffaa8888aaaa8888aaaa54545454545454540000ffcc0000ffccccfcccfcccfcccfcffff5050ffff5050f0f0f0faf0f0f0facc4ccc4ccc4ccc4cffa2ffa2ffa2ffa2ffffcc04ffffcc04afafaaaaafafaaaad8d8d8d8d8d8d8d85f5f00005f5f00000a0aaaaa0a0aaaaa000000fa000000fa00f000fa00f000fa0f0f0f000f0f0f000000fcfc0000fcfc5c5c5c5c5c5c5c5c0c0c00000c0c0000eeeeeeeeeeeeeeee0f0c0f0c0f0c0f0c00fa000000fa00000404040404040404f3f3f0f0f3f3f0f00f0f0c0c0f0f0c0c3f3f00003f3f0000bbbbbbbbbbbb0000aaaaa0a0aaaaa0a0f050f050f050f050aaaa2222aaaa222233f3000033f300000000f0f00000f0f0ffffffff0f0f0000ffaa0000ffaa0000f0f0ffff000000005555ffff00000000000a000a000a000affa0ffa0ffa0ffa0ffffcc0cffffcc0caa00aa00aa00aa00f0f05050f0f05050afaf0000afaf0000ffffafafffff000000880088008800884444ffff444444445050f0f05050f0f0ffffffff50505050ff22ff22ff22ff224444cccc4444ccccaeaeaeaeaeaeaeaeffffffffaaaa0000ffffaaaaffffaaaaafafafaf00000000000c000c000c000c00fc00fc00fc00fc8c8c8c8c8c8c8c8c5f5f50505f5f5050ffff4444ffff4444ff04ff04ff04ff04a8a8a8a8a8a8a8a8ff44ff44ff44ff44fafa0000fafa00002222222222222222f0faf0faf0faf0faf2f2f2f2f2f2f2f2ffff0c0cffff0c0c0000fafa0000fafafcfcfcfcfcfcfcfccc88cc88cc88cc884c4c4c4c4c4c4c4cf0f0fcfcf0f0fcfc3333000033330000ff0f0000ff0f0000080808080808080800ff00cc00ff00ccff88ff88ff88ff88ffaaff00ffaaff005050ffff50505050ffccffccffccffcccc44cc44cc44cc44ff0fff00ff0fff00c8c8c8c8c8c8c8c88888cccc8888cccca0a0aaaaa0a0aaaac0c0ccccc0c0ccccfafaf0f0fafaf0f0a2a2a2a2a2a2a2a25555000055550000f8f8f8f8f8f8f8f800ff000000ff0000fffff0f0fffff0f0ff0cff0cff0cff0cbbbb0000bbbb000000f800f800f800f8cccc0000cccc00000c0ccccc0c0cccccc0c0c0c0c0c0c0c0f0f00000f0f00000f0f0fafaf0f0fafaf3f30000f3f300000000aaaa0000aaaa0a0a0a0a0a0a0a0affffff00ffffff00444444444444444400cc00cc00cc00ccafafafafafaf0000ffaaffaaffaaffaacc0ccc0ccc0ccc0caaaa0000aaaa0000fff0fff0fff0fff0a0a0a0a0a0a0a0a0ffffccccffffcccc00f000f000f000f00f0f00000f0f000000aa00aa00aa00aa0000cccc0000cccc888888888888888800fa00fa00fa00fafafafafafafafafa0c0c0c0c0c0c0c0c0000ffff000000005050505050505050ffffffffffff0000ffffffff00000000f0f0f0f0f0f0f0f0ff00ff00ff00ff00ccccccccccccccccaaaaaaaaaaaaaaaaffff0000ffff0000
theorem engine_credit_DavidMacro_V_meta_127551_k13_Apache2 : True := trivial
def sp : Nat → Nat → List Nat → List Nat
  | 0, _, r => r
  | n + 1, w, r => Nat.mod w 18446744073709551616 :: sp n (Nat.div w 18446744073709551616) r
def unW : List Nat → List Nat
  | [] => []
  | c :: cs => sp 64 c (unW cs)
def gW (i : Nat) : Nat := Nat.land (Nat.shiftRight WT (Nat.mul 64 i)) 18446744073709551615
def rdI : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: r =>
    if Nat.blt b 8 then b :: rdI f r
    else if Nat.blt b 13 then
      match r with
      | x :: r => Nat.add (Nat.add 8 (Nat.mul 16 (Nat.sub b 8))) x :: rdI f r
      | [] => []
    else if Nat.blt b 15 then
      match r with
      | x :: y :: r => Nat.add (Nat.add 88 (Nat.mul 256 (Nat.sub b 13))) (Nat.add (Nat.mul 16 x) y) :: rdI f r
      | _ => []
    else
      match r with
      | x :: y :: z :: r => Nat.add (Nat.mul 256 x) (Nat.add (Nat.mul 16 y) z) :: rdI f r
      | _ => []
def frc {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)
def grS : Nat → Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _, _ => []
  | _ + 1, _, [], _ => []
  | f + 1, 0, n :: r, _ => grS f n r []
  | f + 1, 1, i :: r, acc => frc (gW i) (fun w => (w :: acc) :: grS f 0 r [])
  | f + 1, c + 2, i :: r, acc => frc (gW i) (fun w => grS f (c + 1) r (w :: acc))
def dS (F : Nat) (c : List Nat) : List (List Nat) := grS F 0 (rdI F (unpack16 (unW c))) []
def rdH (pal : List (List Nat)) (prev nw : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 10 then
      let h := get16D pal b
      rdH pal h nw n bs (h :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 10 (Nat.add (Nat.mul 16 (Nat.sub b 10)) x))
        rdH pal h nw n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 13 then frc nw (fun v => rdH pal v (Nat.succ v) n bs (v :: acc))
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.blt r 14 then rdH pal prev nw n rest (pushRep prev (Nat.add r 2) acc)
        else
          match rest with
          | x :: y :: rest2 =>
            if Nat.beq r 14 then rdH pal prev nw n rest2 (pushRep prev (Nat.add 16 (Nat.add x (Nat.mul 16 y))) acc)
            else
              let h := get16D pal (Nat.add 58 (Nat.add x (Nat.mul 16 y)))
              rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
    else
      match bs with
      | x :: y :: z :: rest =>
        let h := Nat.add x (Nat.mul 16 (Nat.add y (Nat.mul 16 z)))
        if Nat.beq h 4095 then
          match rest with
          | a :: b :: c :: d :: e :: rest2 =>
            let h := Nat.add a (Nat.mul 16 (Nat.add b (Nat.mul 16 (Nat.add c (Nat.mul 16 (Nat.add d (Nat.mul 16 e)))))))
            rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
        else rdH pal h nw n rest (h :: acc)
      | _ => acc.reverse
def dH (P : List (List Nat)) (nw n : Nat) (c : List Nat) : List Nat := rdH P 0 nw n (unpack16 (unW c)) []
def s0_T : Nat := 17220338886723170042
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s0_QM : List Nat := [1,4,256,4096]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 12 4 16 18764998447377 281474976710655 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P_3 : List (List Nat) := []
def s0_d_3 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s0_P_3 0 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P_2 : List (List Nat) := []
def s1_d_2 := dS 4 [0x1243]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P_2 0 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 16918030148870662856
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s2_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P_3 : List (List Nat) := []
def s2_d_3 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s2_P_3 0 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P_2 : List (List Nat) := []
def s3_d_2 := dS 4 [0x1243]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P_2 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 12609145457021333244
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs; unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s4_QM : List Nat := [1,2,256,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P_3 : List (List Nat) := []
def s4_d_3 := dS 10 [0x145b34f3d2434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s4_P_3 2 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 2 = s4_d_3.length := by decide +kernel
def s4_P_4 : List (List Nat) := []
def s4_d_4 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (dH s4_P_4 2 4 [0xfdd001f]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 7378697629483820646
def s5_R : List Nat := [0,1]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 2 2 4 5 15 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P_2 : List (List Nat) := []
def s5_d_2 := dS 3 [0x122]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s5_P_2 0 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs; unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P_3 : List (List Nat) := []
def s6_d_3 := dS 4 [0x1243]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P_3 1 2 [0x1e000f]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12385087956713516
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs; unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32]
def s7_QM : List Nat := [1,2,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 8191 3 13 8192 67117057 549755813887 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P_4 : List (List Nat) := []
def s7_d_4 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s7_P_4 1 2 [0x7e000f]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 434041037028460038
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs; unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8,16,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P_3 : List (List Nat) := []
def s8_d_3 := dS 4 [0x1243]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P_3 1 2 [0x1e000f]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 644024573749102832
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs; unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[0]],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,64,128,2048]
def s9_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P_4 : List (List Nat) := []
def s9_d_4 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P_4 1 2 [0xae000f]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 634048842186922
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,5,[2,0,3,4],false) := mkSlice (w := 2) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (281470681808895,5,[1,2,0,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(225176545447116,4,[2,0,3],false),(14757395258967641292,5,[2,0,3,4],false),(13889313184910721216,4,[0,3,4],false),(281470681808895,5,[1,2,0,3],false),(264913582878960,4,[1,0,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs; unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(4,[]),(3,[]),(4,[(0,0,2)]),(4,[(2,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[1,3,5,7,14,17],[0,2,4,6,8,9,10,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,128,16384,131072]
def s10_QM : List Nat := [1,4,16,64,256,512,1024,2048,4096,8192,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 7 7 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P_3 : List (List Nat) := []
def s10_d_3 := dS 20 [0x6877e40468a7e404143f6824468dc2f404]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P_3 7 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 4 = s10_d_3.length := by decide +kernel
def s10_P_4 : List (List Nat) := [[0]]
def s10_d_4 := dS 390 [0x53f14305106d64d305ef2f124351e53f43051e6d00d305223f14305177e4305a7e1430568106d4056858d2405681d84056857e24054979d682456824b7e0568e6d430568245c29588e682405682409de568d9e2405f3d4dd2405684dd2405137d43051843f4305d2d12435d2dc8d1235d2d14b43514b4370d5c8d14b30514b34d305e6d43e805d2d6812456814b40510d106d40510d1d84054dd24305d2d10d124510d14b4054dd12405124386d51aa2f4305243e886d514d43e80514daae143514d14386d514d033f13051221e386d514d121e3056824386d568f3d24056814d43056809194051243c82f5af2f1430512433ce5144d43056836e2405684828d4056846e2405122d430514b43051243603f5793f1430514d14305683b43053b43e805]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 4) (nx := s10_x_3) (dH s10_P_4 7 10 [0xdd00ef00af00dfd00bfd00]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 65 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[2,1,4,0,3,48,23,33,12,55,16,74,59,56,15,21],[22,24,41,40,58,5,36,39,34,60,42,30,29,44,45,46],[77,47,35,53,54,62,26,25,28,6,9,31,57,63,37]]
def s10_d_5 := dS 614 [0x633f1243061433f2430679d1243296106d4305106d43029658d12430604d1243061d84305091295e306dcd124306157e2430609128d4306ba2f12430612772f43064979d12436124b7e3061243b3d061e6d4305491e6d430637e124306124653f30612435c2964912435c688e124306124309de6d9e12430679d681240668124029668091240668128d24064968243066824305c668f3d240568f3d2430668f3d1240653d124306124307bd61243e80619a2430610d124306d2d12435d2d124306d2d1243e8612430a4e6124370de86c8d123e80614b430514b43e80614b2430649243e806243e805c6f3d243e80668124e80679d10d1240610d12402960910d1240610d128d240610d243e80610d124e806aae10d12436883f124306124386d51243086d610d124386d6f3d124306f3d10d1240614d1430514d12430614d10d1430610d1221e306681243066810d2430609191430668192430619243e8061d33f243069cd1243061243cb0636e12430648128d430668482430648243e80646e124306dc1243061243da06743f1243063b143053ba814306194814306]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 65) (nx := s10_x_4) (dH s10_P_5 7 257 [0x521088f0047f0ba0e33cdaba046f0bb2703df026f11a0fa10045f211085f82a5aa25fb32c0b33043ffb07083f1042f0273a091082f0041fab9b081f12a9080f3cbb3a25a07effa04a0a2aaa07af2c293a9ab076f051f9b0a034f033f4cea073f1032f05216b08271a10c08aca8a7b06ff070f5b251072f0031f5406ef34b7b413b6b9a8b5b4b9a3b02bf044306bf0b443608a069f9a60432068fda4430067f01c4c05ff1bca064f8bea05ef42b377061f1020f07a1c205dfcbeb05bf7a6606a1b2beb01bfdb6a04cb1adb167a6057f6a05a10c5a0a02014f1a013f112012f052f180a4a184a04ff049f00048f00ef104ef18200bf04bf1ddd010]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 89 = s10_d_5.length := by decide +kernel
def s10_P_6 : List (List Nat) := [[0,2,4,1,3,44,84,24,73,30,93,43,72,10,7,17],[12,19,60,35,52,41,25,46,42,56,40,39,38,37,58,31],[61,62,63,22,21,15,64,65,16,14,66,67,68,69,23,74],[81,45]]
def s10_d_6 := dS 84 [0x79d1243061243029609124306128d2430649124306124305c6f3d124306681243061243e80610d1243061912430648124306]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 89) (nx := s10_x_5) (dH s10_P_6 7 322 [0xa0e4006c03cea00a3e41e005ff2a05ef9a0a1e20a4e40b5f0b4f2e42e005cf05bf2e005af8aaa059f25c2cba01e16331c0b4c1e02110b1f3057f2e3160aff7a055f6a00160e31e023e3160c1b1eb5a0acf052f3a6c44000e282dbda440028050f8a04ff9a0a7f40a6f2e404ef004df2e0228004cf2aaa04bf05c1e44e0800cb7c44008b7b6b5922a047f2fa909ff3306af046f115a4b53c2c09cf09bf1c0cdbcb8b7b6b1a706ff068f9bbb28a03bf24b1a092f33065f039f116afa72037f036f035faa22033f1aca3032f306cf308af089f088f108bf17a1031f030f02ffda7c55b51a2b3b06ef067fabfbeaba081f080f0b1b972b3b22024f9a022f021f020f25b9076f075f074f0e301af063f01df01cf01bf0e1073f3aca7004c3319bab0e14a0e0206df7a012f5a1e314a11011eb33bbfb4a3e02066f6a00bf3a062f3061f2e31d11]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 12 = s10_d_6.length := by decide +kernel
def s10_P_7 : List (List Nat) := [[1,4,2]]
def s10_d_7 := dS 6 [0x124305]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 12) (nx := s10_x_6) (dH s10_P_7 7 37 [0x1dd0e003f01001cf001bf000f000f212d2d1e01dd1dddd014f00013fd22d]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 9870352142957185274
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s11_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P_3 : List (List Nat) := []
def s11_d_3 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P_3 0 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 3386195639074172670
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs; unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s12_QM : List Nat := [1,256,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P_3 : List (List Nat) := []
def s12_d_3 := dS 10 [0x12fcd44251d434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P_3 2 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_P_4 : List (List Nat) := []
def s12_d_4 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (dH s12_P_4 2 4 [0xfd001fd]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 12465028069888666876
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,3,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs; unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s13_QM : List Nat := [1,2,256,512,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P_3 : List (List Nat) := []
def s13_d_3 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P_3 1 1 [0xf]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 16918593107414149834
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s14_QM : List Nat := [1,4,16,32,256,1024,4096]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P_3 : List (List Nat) := []
def s14_d_3 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P_3 0 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 7957419012188434030
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs; unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64]
def s15_QM : List Nat := [1,16,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 7 5 3 8 4681 32767 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P_3 : List (List Nat) := []
def s15_d_3 := dS 4 [0x1243]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P_3 1 2 [0x1e000f]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 9478532996690248586
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12249977906276641280,3,[1,2],true) := mkSlice (w := 9) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(12249977906276641280,3,[1,2],true),(1085102592571150095,3,[0,3,1],false),(12297829382473034410,4,[3,2,1],true),(18374966859414961920,4,[1,2,0],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs; unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,7,8,9,15],[0,2,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,128,256,512,32768]
def s16_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P_3 : List (List Nat) := []
def s16_d_3 := dS 10 [0x75d113f24475d125b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P_3 4 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 2 = s16_d_3.length := by decide +kernel
def s16_P_4 : List (List Nat) := [[2]]
def s16_d_4 := dS 17 [0x75d124418124351245b35]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (dH s16_P_4 4 7 [0x3f004f1e0d0d]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 3 = s16_d_4.length := by decide +kernel
def s16_P_5 : List (List Nat) := [[3]]
def s16_d_5 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (dH s16_P_5 4 9 [0xd6e001f0dd09e000f]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 16910955908235774156
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,10,14),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (4919131752989213764,4,[4,3,2],true) := mkSlice (w := 2) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (17361641481138401520,4,[1,0,4,3],false) := mkSlice (w := 4) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (14757170082422194176,4,[2,3,0],true) := mkSlice (w := 18) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (6148820867675914240,4,[2,3,1],true) := mkSlice (w := 16) s17_B s15_B s15_L (by decide +kernel)
def s17_Z : List SliceD := [(4919131752989213764,4,[4,3,2],true),(71777214294589695,4,[0,1,4,2],false),(17361641481138401520,4,[1,0,4,3],false),(6148914691236517205,6,[1,2,3,4],false),(14757170082422194176,4,[2,3,0],true),(67555025218437360,3,[0,1,4],false),(23925738098196565,3,[1,4,2],false),(18374966859414961920,4,[0,1,2,4],false),(6148820867675914240,4,[2,3,1],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs; unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(5,[]),(2,[]),(6,[]),(7,[]),(8,[]),(3,[]),(1,[]),(3,[(1,1,2)]),(3,[(3,2,3),(2,0,4)]),(3,[(2,0,1),(2,3,4)]),(3,[(2,1,2)]),(3,[(3,1,3),(2,0,4)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,6,7,11,14,15,16,17,18,19,21,23,25,27,29,30,31],[0,1,4,5,8,9,10,12,13,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,64,128,2048,16384,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s17_QM : List Nat := [1,2,16,32,256,512,1024,4096,8192,1048576,4194304,16777216,67108864,268435456]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 14 14 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P_4 : List (List Nat) := []
def s17_d_4 := dS 24 [0x75d118d40511f2f43058ee118d435e3d892305]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P_4 14 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 4 = s17_d_4.length := by decide +kernel
def s17_P_5 : List (List Nat) := [[5,3,2,1,9,0]]
def s17_d_5 := dS 128 [0x123de4306118d430514a4305f975d1240675d12793061247b2f3061423f24306124382e06197d24306e3d2430512fcd79306882f124306b33f1243060975d124061295e43068ee12435124593588189230618923b806]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (dH s17_P_5 14 43 [0x11f000ff51e00af0e00df1d020e0102100ef041400d33220e004f2d50e00bf1008f3d]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 19 = s17_d_5.length := by decide +kernel
def s17_P_6 : List (List Nat) := [[3,0,5,1,2,4,8,7,6]]
def s17_d_6 := dS 84 [0xf9124306124533f306781243061279430675d124306881243061243b80612fcd430609124306128d243061812430618924306]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 19) (nx := s17_x_5) (dH s17_P_6 14 255 [0x80e201df21e14e8288d002d120e3220e8741e16e41e135e5482e4112e80622088d100e3000e8700e801cf016f0062267e14e87d50d5055013f2e5d1155005d331e572e400ff0e00cf442422e42427247010d25e40300d24000efd06e009f04d0e50d110e5255d35e5711d20e361e30e1233d002660e3710e4136633d160e12e4006364e37114033001e3d100e10062200e300e3711dd13303e1622633004e37]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 12 = s17_d_6.length := by decide +kernel
def s17_P_7 : List (List Nat) := [[1,0]]
def s17_d_7 := dS 6 [0x124305]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 12) (nx := s17_x_6) (dH s17_P_7 14 24 [0xd11dd11ddddd1e10d0d0d0d03ee007f]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 2013139751509433328
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (9838263505978427528,3,[2,3],false) := mkSlice (w := 3) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(9838263505978427528,3,[2,3],false),(2459565876494606882,3,[2,3],false),(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[2,1,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs; unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[]),(4,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,32,64,128,256,512,2048,4096]
def s18_QM : List Nat := [1,2,4,8,1024,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P_4 : List (List Nat) := [[3]]
def s18_d_4 := dS 17 [0x75d1243512fcd43510d2434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s18_P_4 5 4 [0x1e000f0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 3 = s18_d_4.length := by decide +kernel
def s18_P_5 : List (List Nat) := [[0,1,2]]
def s18_d_5 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (dH s18_P_5 5 15 [0xd004f004fd1ae0d2e020e122]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 9852337469565601978
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,128,2048,32768]
def s19_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P_3 : List (List Nat) := []
def s19_d_3 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P_3 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 11074839325847960496
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1080880403494997760,4,[4,1,0],true) := mkSlice (w := 8) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,5,[2,3,4,0],false) := mkSlice (w := 0) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (18374686483949813760,3,[0,1],true) := mkSlice (w := 24) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (1085102592571150095,6,[3,0,1,4],false) := mkSlice (w := 0) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (71777214294589695,4,[2,0,4,1],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (17361376567555522560,4,[3,1,0],true) := mkSlice (w := 20) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (71776119077928960,3,[1,0,2],true) := mkSlice (w := 16) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (17361641481138401520,5,[3,4,1,0],true) := mkSlice (w := 4) s20_B s9_B s9_L (by decide +kernel)
def s20_Z : List SliceD := [(1080880403494997760,4,[4,1,0],true),(3689348814741910323,5,[2,3,4,0],false),(18374686483949813760,3,[0,1],true),(1085102592571150095,6,[3,0,1,4],false),(12297641735351828480,3,[1,2,3],false),(18446462603027742720,6,[3,2,1,0],true),(71777214294589695,4,[2,0,4,1],false),(17361376567555522560,4,[3,1,0],true),(71776119077928960,3,[1,0,2],true),(2459565876494606882,3,[2,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(17361641481138401520,5,[3,4,1,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs; unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(6,[]),(10,[]),(7,[]),(9,[]),(5,[]),(4,[]),(11,[]),(1,[(1,0,1)]),(3,[(3,2,3),(1,1,2)]),(8,[]),(2,[]),(3,[]),(5,[(3,2,3)]),(0,[(2,0,1)]),(3,[(3,2,3)]),(3,[(3,2,3),(2,0,4)]),(1,[(0,2,3)]),(5,[(1,0,2)]),(3,[(1,1,2)]),(3,[(2,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,7,8,9,11,12,13,15,16,20,21,23,24,27,28,31],[0,1,2,3,6,10,14,17,18,19,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,128,256,512,2048,4096,8192,32768,65536,1048576,2097152,8388608,16777216,134217728,268435456,2147483648]
def s20_QM : List Nat := [1,2,4,8,64,1024,16384,131072,262144,524288,4194304,33554432,67108864,536870912,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 22 22 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P_3 : List (List Nat) := []
def s20_d_3 := dS 10 [0xc6e12b841b17cdb84]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P_3 22 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_3 : 2 = s20_d_3.length := by decide +kernel
def s20_P_4 : List (List Nat) := [[0,22]]
def s20_d_4 := dS 54 [0xeae1b12b8538e12b805c6e124351b10d12b85127cdb8051b17cd4351b151d3b851b82d51d4353bd151db805]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (dH s20_P_4 22 9 [0x11f00cf017f0d0ed012f0]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_4 : 9 = s20_d_4.length := by decide +kernel
def s20_P_5 : List (List Nat) := [[2,0,7,10,12,9,11,4,27,24,1,6,22]]
def s20_d_5 := dS 100 [0x1b123b851b1573f2436eae1b124361b82d12436703f1b124363bd12b80538e1243061013f243510d12b8051b10d12436127cd4306ab123b8061251d3b8061b151d4353bd151d4306]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 9) (nx := s20_x_4) (dH s20_P_5 22 77 [0xe45544859401ef66011f37d37013f017f0a1a012f20e52a60101001df0dd2100005f2866010001af11d370a019fdd101092a3d221a2d2d1]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 15 = s20_d_5.length := by decide +kernel
def s20_P_6 : List (List Nat) := [[0,2,3,1,5,4,7,9,10,8,11,15,6]]
def s20_d_6 := dS 47 [0x123b8051b124353bd124306f3d12430610d124306ab1243061251d4306]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 15) (nx := s20_x_5) (dH s20_P_6 22 198 [0x6e51e0024f1e570e0701ff1e071e55e001cf07019f018f7010f010f8d584e3441a401bf4548344017f44d1a1ad85582a2a3d44d11d001e311013016f0a660e10019901131d221004400e2d622a2a622020029902e40e210e0d00d0a1010e00a660e10e09901031d300015fd0e32231e00ef100109902233014fd1e620212920d60e3d3231e233]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 7 = s20_d_6.length := by decide +kernel
def s20_P_7 : List (List Nat) := [[0,1,6,8]]
def s20_d_7 := dS 6 [0x124305]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 7) (nx := s20_x_6) (dH s20_P_7 22 34 [0x1e23e00df0d00d1e21d00103311e2d00d03301dd1]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 17220357535471173616
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,16,17),(1,24,26),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs; unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29,30,31],[0,1,2,3,16,18,24,28])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s21_QM : List Nat := [1,2,4,8,65536,262144,16777216,268435456]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P_5 : List (List Nat) := []
def s21_d_5 := dS 6 [0x124305]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s21_P_5 1 2 [0x7e000f]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 30962719891783790
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs; unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64]
def s22_QM : List Nat := [1,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P_4 : List (List Nat) := []
def s22_d_4 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s22_P_4 1 2 [0x7e000f]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 30717606108144
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s23_B s18_B s18_L (by decide +kernel)
def s23_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs; unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,32,64,128,256,512,2048,4096]
def s23_QM : List Nat := [1,2,4,8,1024,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P_6 : List (List Nat) := []
def s23_d_6 := dS 6 [0x124305]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s23_P_6 1 2 [0x25ee000f]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 12948046500200494
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32]
def s24_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 4095 4 12 4096 68736258049 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P_3 : List (List Nat) := []
def s24_d_3 := dS 5 [0x12434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s24_P_3 0 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 16915778512265210606
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (14757395258967641292,4,[4,3,0,2],true) := mkSlice (w := 2) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (71777214294589695,4,[1,2,0,4],false) := mkSlice (w := 0) s25_B s11_B s11_L (by decide +kernel)
def s25_Z : List SliceD := [(1085102592571150095,4,[0,3,1,4],false),(14757395258967641292,4,[4,3,0,2],true),(71777214294589695,4,[1,2,0,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs; unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,6,7,9,11,13,14,15,22,23,25,27,29,30,31],[0,4,8,10,12,16,17,18,19,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,32,64,128,512,2048,8192,16384,32768,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s25_QM : List Nat := [1,16,256,1024,4096,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P_5 : List (List Nat) := []
def s25_d_5 := dS 6 [0x124305]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s25_P_5 3 4 [0xf000f002f001f]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def stop_T : Nat := 18421956339969805316
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,3,11),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (9838263505978427528,4,[3,2,5,4],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (38281180957114504,3,[2,5,4],false) := mkSlice (w := 3) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3472328296227680304,4,[0,4,3,5],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (723401728380766730,5,[3,5,4,1],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4042322160,4,[3,4,0,1],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (168430090,3,[3,4,1],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446744069414584320,8,[2,1,4,0,3],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (2814792717434890,3,[5,4,1],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1229782938247303441,4,[4,3,5,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4222189076152335,5,[5,4,1,0],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (71776119061217280,4,[1,2,0],true) := mkSlice (w := 48) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (13369344,3,[0,2],true) := mkSlice (w := 18) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4294967295,8,[3,4,0,2,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (93823560602965,4,[1,3,5,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14757170078986272768,4,[0,2,3],true) := mkSlice (w := 50) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (71777214294589695,8,[0,2,5,4,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (16711935,6,[4,0,2,1],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (12297829382473034410,6,[3,2,5,4,1],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (2863311530,4,[4,3,1,2],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3435973836,5,[0,2,4,3],true) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1095216660735,4,[5,0,1,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (14757395258967641292,7,[4,5,2,0,3],true) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (57421771422302208,4,[4,2,0],true) := mkSlice (w := 34) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (47851476196393130,4,[2,5,4,1],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (57421771435671756,6,[4,5,2,0],true) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (983055,3,[4,1,0],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (225176545447116,4,[2,0,5,3],true) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (876173328588,3,[2,0,5],true) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (57420895248973824,3,[0,2],true) := mkSlice (w := 50) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (281470681808895,6,[5,1,3,0,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
def stop_Z : List SliceD := [(9838263505978427528,4,[3,2,5,4],false),(38281180957114504,3,[2,5,4],false),(3472328296227680304,4,[0,4,3,5],false),(723401728380766730,5,[3,5,4,1],false),(4042322160,4,[3,4,0,1],false),(168430090,3,[3,4,1],false),(18446744069414584320,8,[2,1,4,0,3],true),(2814792717434890,3,[5,4,1],false),(1229782938247303441,4,[4,3,5,2],false),(4222189076152335,5,[5,4,1,0],false),(71776119061217280,4,[1,2,0],true),(13369344,3,[0,2],true),(4294967295,8,[3,4,0,2,1],false),(93823560602965,4,[1,3,5,2],false),(14757170078986272768,4,[0,2,3],true),(71777214294589695,8,[0,2,5,4,1],false),(16711935,6,[4,0,2,1],false),(12297829382473034410,6,[3,2,5,4,1],false),(2863311530,4,[4,3,1,2],false),(3435973836,5,[0,2,4,3],true),(1095216660735,4,[5,0,1,2],false),(14757395258967641292,7,[4,5,2,0,3],true),(57421771422302208,4,[4,2,0],true),(47851476196393130,4,[2,5,4,1],false),(57421771435671756,6,[4,5,2,0],true),(983055,3,[4,1,0],false),(225176545447116,4,[2,0,5,3],true),(876173328588,3,[2,0,5],true),(57420895248973824,3,[0,2],true),(281470681808895,6,[5,1,3,0,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs; unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(14,[]),(3,[]),(11,[]),(10,[]),(8,[]),(13,[]),(17,[]),(24,[]),(2,[]),(9,[]),(29,[]),(0,[]),(21,[]),(1,[]),(3,[(1,1,2)]),(5,[]),(18,[]),(4,[]),(23,[]),(17,[(1,2,3)]),(19,[]),(26,[]),(9,[(1,0,1)]),(25,[]),(20,[]),(24,[(3,2,3)]),(7,[]),(24,[(0,2,3)]),(27,[]),(16,[]),(15,[(1,0,1)]),(6,[(1,0,3),(3,4,5)]),(12,[(0,2,4)]),(21,[(0,2,3)]),(6,[(0,1,3)]),(3,[(3,0,3)]),(9,[(0,2,3)]),(15,[(0,0,3)]),(15,[(2,0,1)]),(22,[]),(15,[(3,1,3)]),(15,[]),(21,[(0,0,3)]),(15,[(3,0,3)]),(6,[(2,0,3),(0,1,3)]),(24,[(0,0,3)]),(6,[(2,0,3)]),(15,[(1,2,3),(1,0,1)]),(6,[(3,0,3)]),(6,[(0,0,3),(2,1,5)]),(12,[(3,2,3)]),(6,[(1,0,3),(0,1,5)]),(6,[(2,1,3)]),(6,[(2,1,3),(2,2,5)]),(6,[(3,0,1)]),(15,[(2,0,1),(0,4,5)]),(6,[(1,0,3)]),(15,[(1,2,3)]),(12,[(3,3,4)]),(28,[]),(6,[(0,0,3)]),(6,[(2,3,4)]),(12,[(3,2,4)]),(6,[(2,0,4),(2,1,5)]),(12,[(3,2,4),(2,1,5)]),(12,[(1,2,3),(3,0,5)]),(12,[(0,2,3)]),(16,[(1,1,2)]),(12,[(1,2,3)]),(6,[(0,0,1)]),(12,[(2,2,3)]),(12,[(0,1,2)]),(6,[(3,0,1),(2,0,3)]),(15,[(3,1,3),(2,0,5)]),(12,[(0,3,4)]),(6,[(1,0,4)]),(15,[(3,1,4)]),(15,[(2,2,3),(1,0,1)]),(12,[]),(15,[(0,0,3),(1,1,5)]),(6,[(3,0,2)]),(6,[]),(6,[(0,2,3)]),(12,[(2,1,3)]),(6,[(2,0,4)]),(12,[(3,0,3),(2,4,5)]),(6,[(1,3,4)]),(15,[(3,1,3),(1,0,1)]),(12,[(3,3,4),(3,2,3)]),(12,[(3,2,3),(0,2,4)]),(12,[(2,1,2),(2,4,5)]),(6,[(1,0,3),(0,2,5)]),(15,[(3,0,3),(2,4,5)]),(6,[(0,1,3),(1,0,5)]),(15,[(3,1,4),(1,2,3)]),(15,[(2,2,3),(3,1,4)]),(12,[(0,1,3),(2,4,5)]),(6,[(2,0,3),(2,1,5)]),(6,[(0,0,3),(2,2,5)]),(6,[(2,2,3),(2,1,5)]),(12,[(2,1,3),(3,2,3)]),(12,[(0,2,3),(2,4,5)]),(6,[(0,2,3),(1,0,5)]),(6,[(3,0,2),(2,0,3)]),(12,[(3,2,3),(2,4,5)]),(12,[(2,1,2)]),(6,[(0,0,2),(2,1,5)]),(6,[(3,0,3),(2,0,3)]),(6,[(2,2,3)]),(15,[(3,1,4),(2,3,5)]),(12,[(1,2,3),(0,4,5)]),(12,[(3,2,3),(2,1,5)]),(6,[(2,3,4),(1,0,5)]),(15,[(3,1,3),(1,2,3)]),(15,[(3,0,4),(2,3,5)]),(12,[(0,1,3)]),(16,[(3,2,3),(2,0,4)]),(6,[(3,0,1),(1,0,3)]),(15,[(1,0,1),(3,1,4)]),(6,[(2,0,3),(2,2,5)]),(12,[(3,3,4),(2,1,5)]),(12,[(2,1,3),(2,2,5)]),(6,[(3,0,2),(2,3,5)]),(6,[(3,0,1),(2,3,5)]),(6,[(3,0,1),(1,3,5)]),(12,[(3,3,4),(2,2,5)]),(6,[(0,0,2)]),(6,[(0,0,3),(1,4,5)]),(6,[(2,3,4),(2,0,5)]),(6,[(0,0,1),(2,2,5)]),(6,[(0,0,1),(1,3,5)]),(15,[(0,0,3),(1,2,3)]),(15,[(2,0,1),(1,2,3)]),(6,[(0,0,3),(1,0,3)]),(6,[(3,0,1),(3,3,5)]),(6,[(2,0,3),(1,4,5)]),(6,[(2,0,4),(1,3,5)]),(6,[(1,3,4),(0,2,5)]),(6,[(0,0,3),(0,1,3)]),(6,[(3,0,3),(1,4,5)]),(6,[(1,0,3),(1,0,4)]),(6,[(2,2,3),(1,0,5)]),(6,[(0,0,3),(1,0,3),(3,4,6)]),(6,[(2,3,4),(2,0,3)]),(15,[(3,1,4),(0,3,5)]),(6,[(0,0,1),(1,0,3)]),(6,[(1,0,3),(1,4,5)]),(6,[(2,3,4),(2,0,4)]),(6,[(2,0,4),(1,0,3)]),(12,[(0,2,3),(0,2,4)]),(6,[(1,0,3),(0,4,5)]),(6,[(1,0,3),(3,2,5)]),(6,[(1,0,3),(2,0,4),(2,1,6)]),(6,[(3,0,1),(0,3,5)]),(6,[(0,0,3),(1,0,3),(3,5,6)]),(6,[(2,1,3),(1,0,5)]),(6,[(3,0,2),(1,0,3)]),(12,[(3,2,3),(3,3,4),(2,1,6)]),(6,[(2,0,3),(1,0,4)]),(6,[(2,0,3),(1,0,3),(3,4,6)]),(6,[(0,2,3),(2,0,5)]),(6,[(1,3,4),(3,0,5)]),(6,[(1,3,4),(0,0,5)]),(6,[(3,0,3),(2,1,5)]),(6,[(2,3,4),(2,0,4),(2,0,3)]),(6,[(0,0,2),(1,0,3)]),(6,[(2,1,3),(0,0,3)]),(6,[(2,0,4),(2,2,5)]),(6,[(1,0,3),(0,0,2),(2,1,6)]),(6,[(2,1,3),(2,0,3)]),(15,[(3,1,4),(0,0,3)]),(6,[(2,0,3),(1,3,4)]),(6,[(2,0,3),(2,0,4),(2,1,6)]),(6,[(2,0,3),(3,4,5)]),(6,[(1,3,4),(0,1,5)]),(6,[(2,0,4),(2,0,3)]),(6,[(1,0,4),(3,3,5)]),(6,[(1,0,3),(3,4,5),(0,2,5)]),(15,[(2,2,3),(2,0,1)]),(6,[(1,0,3),(0,0,3),(1,4,6)]),(12,[(1,2,3),(0,1,5)]),(6,[(2,2,3),(2,0,5)]),(6,[(2,0,3),(0,0,3),(2,2,6)]),(6,[(1,0,3),(3,2,5),(3,4,5)]),(15,[(3,1,4),(0,0,5)]),(12,[(0,2,3),(2,1,5)]),(6,[(0,0,3),(1,3,4)]),(6,[(0,0,1),(0,3,5)]),(6,[(3,0,2),(1,3,5)]),(6,[(0,0,3),(1,2,5)]),(6,[(3,0,3),(0,0,3)]),(6,[(0,0,2),(2,3,5)]),(6,[(2,0,3),(0,0,2)]),(6,[(0,0,2),(1,3,5)]),(6,[(3,0,3),(2,2,5)]),(6,[(2,0,3),(1,0,3)]),(6,[(2,0,3),(0,0,2),(2,1,6)]),(6,[(2,0,4),(2,1,5),(2,2,5)]),(6,[(2,0,3),(0,0,1)]),(6,[(0,1,3),(2,0,5)]),(6,[(3,0,1),(0,0,1)]),(6,[(0,0,1),(3,3,5)]),(15,[(3,1,3),(1,0,1),(1,2,3)]),(6,[(3,0,3),(3,4,5)]),(16,[(3,2,3),(1,1,2)]),(15,[(3,1,4),(2,0,5)]),(12,[(0,1,2),(1,2,3)]),(6,[(2,0,4),(1,0,4)]),(15,[(3,1,4),(1,0,1),(1,2,3)]),(12,[(3,0,2),(1,2,3)]),(6,[(3,0,3),(1,0,3)]),(6,[(1,0,4),(0,3,5)]),(15,[(3,1,4),(0,3,5),(1,2,3)]),(15,[(1,2,3),(0,0,3),(1,1,6)]),(6,[(2,1,3),(0,1,3)]),(15,[(1,2,3),(3,1,3),(2,0,6)]),(6,[(0,0,3),(3,4,5)]),(6,[(2,1,3),(2,0,5)]),(6,[(0,0,1),(2,3,5)]),(6,[(2,0,3),(0,0,3)]),(6,[(2,0,3),(0,0,2),(2,3,6)]),(6,[(2,3,4),(0,0,3)]),(15,[(3,1,4),(2,0,5),(1,0,1)]),(6,[(2,2,3),(0,2,3)]),(15,[(3,1,4),(0,0,3),(1,1,6)]),(6,[(3,0,2),(0,3,5)]),(6,[(3,0,2),(3,3,5)]),(15,[(3,1,4),(0,0,3),(1,2,3)]),(6,[(0,0,3),(1,0,3),(0,1,6)]),(12,[(0,1,2),(1,2,3),(3,0,6)]),(6,[(1,0,3),(0,0,3),(2,2,6)]),(6,[(2,3,4),(1,3,4)]),(6,[(1,0,3),(0,0,1),(2,2,6)]),(6,[(1,0,3),(0,4,5),(0,2,5)]),(6,[(2,0,4),(2,3,5)]),(6,[(0,0,2),(3,3,5)]),(15,[(3,1,4),(1,2,3),(0,0,3),(1,1,7)]),(6,[(2,0,3),(0,0,1),(2,2,6)]),(6,[(2,0,3),(2,0,4),(2,2,6)]),(6,[(2,0,3),(0,2,3)]),(6,[(1,0,3),(2,0,4),(2,2,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,10,11,14,15,16,17,18,21,23,24,25,26,27,28,29,30,31,32,33,34,35,37,39,40,41,42,43,45,46,47,48,49,50,53,55,56,57,58,59,60,61,62,63],[0,1,3,4,5,6,7,8,9,12,13,19,20,22,36,38,44,51,52,54])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,1024,2048,16384,32768,65536,131072,262144,2097152,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,137438953472,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,8,16,32,64,128,256,512,4096,8192,524288,1048576,4194304,68719476736,274877906944,17592186044416,2251799813685248,4503599627370496,18014398509481984]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 241 241 1048575 44 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1048577]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P_3 : List (List Nat) := []
def stop_d_3 := dS 10 [0xfde4c2040809d320d4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P_3 241 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 2 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[241]]
def stop_d_4 := dS 264 [0x81412d20d5139e4398515d14cbe6513df8d830508713d320d5181f8304e5fde7205518f82eb0568f82d90588785d20588f89a20518f89a30518f84b3059ce4c230508a3d28320d508d809d305d809d30654e2fd809d05509d3020d551a94ead6540d38f82053878f82053818f820518f87a305cc72593508722cd3578d4bd2eb0548f84304e548f8d83057484a3ec573df8240573d74a05573d0c2055dc88f8205b978d4bd205f8eb91402d5b91402d79e508b91402d5b91402d65c1e1402d5508142ed05142ed065b9f82405a842ed055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (dH stop_P_4 241 5 [0xf2fd0ed]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 44 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[14,2,5,251,17,270,280,0,1,261,22,36,269,268,266,265],[3,272,4,263,262,273,260,259,256,255,274,275,276,11,8,245],[13,284]]
def stop_d_5_0 := dS 670 [0xcc5a243065ae0d24306ccc4d24306cc1245936081242cd36cc2a2430678cc72306cc723b80619f823b80618cc723061819f823060819725936722cd305667d1eed2436081eed2436f8243cb06728acb05678d12eb0664bd24eb066124eb0b72f6124eb029d61f8265d436381265d4661f824394d63812494d66ba1249c061f8249c06ba128b3061f828b30638128b06642e48f8430648f88fd43068848f8230608748d8306748d8306648f823b8065848f8430648f84309861848f8230648f88923067484c4a3067874823ec65874843ec67484a30ac6f82e1d430674ae1d30560c2e1d30560873d7240673d72406673d78720565873d740560873d1240673d1240665873d14056dcf82430608dc887206dc8872066f8243da0674a3da056faf824306b978d12066b912bb2f066b92d2f24066b94bd24066b94bd24056b91240e73f608b9103d406b9103d4066b91402d55b914002d56c1e103d405608b9152d406b9152d40666c2fb914056b9124029d63ddb912466b9124bbd66b91240ac2f6b9124066b915e12056081d80a3061d80a30665808b9140658b914066e5d10a305608b9140986b91409866142ed055b912406c6b9db24066f8240a306b9724066b9a824066b9a8409856c2d243066c2d4309856]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 44) (nx := stop_x_4) (dH stop_P_5 241 50 [0xcadacadadd0102fdd3eadfad0fef0fdf0fcfddd3d0fafd0f7f0f6fdd4b4b6b5bdd3b5bd0f4f0f3fdd6e6b3b3b0f1f0f2fdd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 670 [0x38127d64d0560838187d40638187d406638187d64d05638187d32d056387fe1240638124c92f061248fe05631d127d40563ed381246638124fdd66381ede2406382ce124063839d1523f2463839d124cfe6083839d12463839d12466f8e3812402d63812402d79e6083812402d63812402d66381269d06631d12402d56381240ee66381244de663812a8e0661ede243062ce1243066b381269666b40d3812666b387812663812fbe056385a2406638d0d2406608a0d1d82836081d828320d69bd1d82805608a3dd828306a3dd8283066a3d283020d56d809d30556b3812b866381211d06638122b06608124ead06124ead06608cbd12406cbd1240661246d283661274d28398608991283986ea9912805638121dd406383cd12406952f3814056381a9498661a94ead05638add140560912280b6662d38124663812495d666b381812663889e120566b38125956380fd1205618c2d2306618c2d309856c2d2307b56c2d23d9056382a24066382a40985681d381246638124c5d66124e7e06681d17a436638db2406638126906638f8240540d387206678f8228306387872066a1d3872056f87a2430618f82283063818720661877a30663872590560fd72305699d382f1230699d1230a43f6a885d2430638a887d4056cbda824056ea54d2405608122d43bde68a2f122d4056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 44) (nx := stop_x_4) (dH stop_P_5 261 42 [0x1552a3ad4addd1a8ad0ed6a1a48a801af9a0aa009ff0108f0d9ad00ff4b9aa9dd480]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 671 [0xea997105608c1d723986eac1d72056d6df824306f33f124306783f1243061f8a94398609881f8206097120b6662d1f824361f824395d641d1f82306a4df8243061842e1f8306181f88fd30658181f8306181f8309867ba1259367236ce05679ce230563c1f823061f823d90621d18f823061872eb0667259eb056fa18f82306187a6e305672ece3056ba1245936ba12437b681d1f824361f824c5d362cba124062c1f82406badb24306dbf824306ba12693061f826930668f824ffd066888f82056889d720566818f82306086872d9066872d90666888737d056688811e20566888dfd2056785d24306f89a24306088879a2068879a2066081879a3061879a306668a1d72056f84b2430609f824e80618f823e806081874b3061874b30660872593e86aee72305672e8e4d0560c16de230668d74c2306714a23ec6780c123ec67122b3ec64ad1243ec65818713ec661d7123ec60c122be30626d712593668d7230ac618c2d230ac66ad1243ec62ee09124060912499e0678d144d3066581c143ec68ed1243ec6afd1f824361f8260e436c6dba12406c6d1f82406c6d714a05639f8230e963918f82306381202e066081fd3814061fd38140660838147fd0638147fd066381232d0660838127d40638127d4066127d46bd056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 44) (nx := stop_x_4) (dH stop_P_5 271 46 [0x23d0ad10ff02b115f9d480476a2e00b3002bbad111b0bba1dd12d17a7a0addfa09df0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 517 [0xc2f124306139e24306a0dcae1d84361d8472f4306cae1d8430608a3d14320d61d88be4366081d8412d061d8412d0661412d020d560813d14320d60865e1d8436083c881420d69bd1d840b563c1d840b66dae12406615d143986615d14cbe0568ce1474d3986c5e124066091d840b6618146d4366181474d398618142dd3e9d61814e0e398618142dd366a62f243056124eb0e9d62a24eb066abe2430665de56d143665808d14366dbe12693661849d143660818bc13986081d83a3061d83a30661d8d4398661813a3986668882b0e05688185d240643d185d243643d1ed12436124193f306881269d0660914b470d66185d24e806872fba124061f824304e61f824463f06ba0c123060c1f823061f8d830508a0d71d8360871d8320d69bd71d805608713dd8306713dd83066713d3020d56081d86dd3061d86dd3066a82f1d86dd0561f8d823061f82ffdb806ba1211d3061f8211d306ba82d2430682df824306eaba12406ea1f8240601d1f8230671246d36671274d39860899713986]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 44) (nx := stop_x_4) (dH stop_P_5 280 37 [0x11bf1157b77bd6711afdd074f0ecf11b117f101f0a00119f662ad3ad4a11023f0ea0e2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 362 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[0,5,14,1,2,4,8,15,3,17,16,11,19,13,22,12],[6,20,9,7,36,21,26,31,116,23,18,44,258,47,77,72],[475,281,35,347,280,529,458,560,382,466,348,561,352,307,356,39],[353,152,486,485,24,508,256,164,479,477,478,476,241,277,471,470],[520,282,527,459,531,157,449,530,469,255,284,242,569,402,557,564],[303,325,283,568,245,340,391,142,212,386,385,383,384,202,346,580],[578,581,582,377,159,302,374,354,349,371,285,345,394,365,590,597],[362,361,360,358,357,367,549,369,372,592,373,574,556,375,379,380],[183,381,389,390,339,393,351,404,403,422,363,330,329,327,328,25],[320,423,424,28,504,442,314,443,312,301,300,447,401,298,460,400],[297,463,472,473,484,487,489,501,505,278,261,260,467,512,513,294],[521,397,522,526,253,528,450,250,488,524,293,399,523,326,544,172],[304,410,545,299,546,548,227,243,558,565,247,213,566,567,395,398],[571,295,573,296,577,251,586,215,197,244,588,254,364,366]]
def stop_d_6_0 := dS 744 [0xdc14359d564814359d561243c7eda6722e143da057122c2f4305714a43da0575a243da0578f2f1243057124da16d05799143da057efd1243067087243da077243da06778723da05758743da05708a8243da07a8243da06758a843da0578c143da057081823d123071823d123067fa7243067fa7430985708124383d07124383d0675814383d0572a24383d0573dd1240a367124bbd0a36708b91240612eb9124057b9124066b91240567d53fb9124057272fb9124057082fb9124057c1eb9124057b9103d4056b9152d405608b9124307b91243067b912405b5d7b9f9124057b912402957b91240a0673ddb9124057b9124bbd057124394e06712440e0a067b9124056120a38a0575a20a3056b912790a057127940e0a057120a316d05715e120a30579910a30560888120a30788120a30671d80a3056120a3b80675808140a30758140a306758b91405658b9143057588810a305708140a30987140a309867b9140985618120a30670818920a30718920a306749b91240571240fe3057b9c8124057e62f1243057db240a3067b9db240567240a3067b9724056a8240a3067b9a824056a840a309857c2d243056c2d12305608b94812407b948124067c2d4823056d72f1230563b748305631e48143fb648143fb4fd60848143fb648143fb66cc48124307481e0d24307]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 241 329 [0xe43a61e3a53a53a553a550e03a3a5003a3a53a0e06ffe1eaa8dd1d11fe02fe0170fe80171feac01a1fe9bfe9910ef109f2b92b61a99dd7afe7dfedd1afe9ffe10df108f968b1ad61a3a8b661a3a10af9d61add1e3add2e60e3ad1a1addd3aaaaa3a3a001a3a9d61a08b3a1a70fe71fe1afe90fe8d1a6d9d1a61a012b04ac2b49d61a663a1a11661160e5101f6aa6d3116630e58cc8810ffedd3a3a0e31e5388a1fe017afe0dd663a0e60e3ad9bfe1017dfe10dd660e3a8dfed3e3a011a8b67a031a9d61a04190fe49d61a663a1a1afed09d6aa62e1a61e3a1a9ffe11fe9d6aaaa668dfeaaaa6aad02fe9d36366d531151a51a50e1a1151a51a51a331e10e1a377be022000a17e02a100]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 751 [0x5814289c0574f2f128b30576a18b30561ae128b30578c18b305614a8b30569918b30561ae1243057087128b3077128b306758718b3057128b28306738128b05612436e2f0571243e6e05708481d84307481d843067089ed1243079ed124306708e3d4824307e3d48243067589ed143057e5d4814305708487c24307487c2430670848293d430748293d430677ba482430748f824306748f824307748238a0577484a305670c48230579974830560cd723056088874823078874823067748d830560874823b80774823b806758087484307587484306758887483057087484309877484309867081874823071874823067087488923077488923067787484c2307587484c43077482430ec726d7482430778748230ac758748430ac748fc4c2430708482e1d4307482e1d430670872e1d430772e1d430677872e1d305773d724056587e1d43057ba48124307481f8243070812e1d430712e1d4306773d124056581e1d4305708384812407384812406708b1e124307b1e1243067084ed143064ed14306663d1d8430576a2f1243057913f1243057124572f30578812459e057862f124305788123ee30572a2f1243057712abd3057b92f124305712192f43057ec2f12430578812e8e3057c13f48143564a2f12435608dc8812407dc8812406708dc724307dc7243067dc8872056124ebe3067]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 280 219 [0x18fe9a005a5a0052e05a5a00330e5a0dd07a0413c49d61a663a1aaa016fe7cc0a2bfe20ffe2a902b0630fcf386fe5ffe60fe89fe63fe66fedd07fe117f03fe0f6f2a2a124f0e156ffe99fe80fe5123f122f11aaaa3350e31e11eaa0e357b16feabd12bfedd3a3a1e30e53d1d611d1d01d097fed75fedd1bd1a1b00121f120fd11ffdddddaa11ef1a1a1eaa0e3a0b1ad2a30fe800110fe80dd18fe1aaaaa0b1ad2e011045c331a30405a7a035a51a5007b9ab2b7babddd60e3a0e61e3a663a012b1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 748 [0x197238a0570819723b80719723b80670818197230718197230671972593057cca8243061c9eed2435767d1c9243b871867d1c924371c9243b898d7181c924398d7bbe1c924357081c9243b871c9243b86708181c92437181c9243671eed243057bbe12430571c9269356fad1c9b7d24371c9b7d24317d7fad1c9243c7d71c924317dc7d7cc1c924361c9e0d24361c924385e61c9e0d24307b5e1c92436cc1c924307cc1243fb61e0d243fb67e2f1243061243792f061243c33f0571248acb0575a243cb057f9e1243067124cbca057087243cb077243cb06778723cb05708a8243cb07a8243cb067cc1243cb071e0d243cb0767d1c9243cb71c9243cb98d71c924cb17d57081c9243cb71c9243cb67124cb17d05708181e8d2307181e8d23067bee1243061245ce30612435d35b5d708124eb0612e124eb057124eb066124eb0567124eb05723f7363f124eb057124eb0fb2f57081243eb071243eb067124eb05b5d7f9124eb057124eb029571243b6e0671205d3b8067181205d30678b2f1243061b03f2430612673f43057abba124307ab1f8243070838ab1240738ab1240675838ab1405771265d43671265d428367381265d40577124394d6712428394d6738124094d5714a49c05699149c0566a149c0561243a9c0578c149c0560871249c0771249c067587149c05708124289c07124289c067]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 310 207 [0x556fe4dd4017fedd0d3d1e7143f1d1142fd6a10350a035f0a005771e00a0a0e02a1e07701e0a000a0a0e01e200e2a00770a000e0a2a2a56a56fe182a85a72dd6a5a770a000e0a2a2a772a0a2a0a0ad22d220a636a50ad1a56a0ad6a1a1a044000a000e0a2a2a5afa137f7135f13bf139f4a136f2134f1b7930fe4b5cfe5efe23c10fe3b618fed05cfe401d0ada6ad0815efe8d005a5a5500555a5a1e05a5a0051e0dd07a030fe44110fe4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 757 [0x405731d38a824057b9d38a824057381ba824057a8c9d243057eaa82428057a824f9d305738a8240985708a87a24307a87a243067a87a43098570854d2430654d2430661b54d24305754d2430985755e122830570854d1230654d12306654d1230295718d1d124367d1d12437b57bfe1243057d1d1228366122834ae05708122d4306122d43066122d430567122d43057d2f7122d430bde5708122d24307122d2430670812430d029712430d0296712430d38d057080912430d070912430d0671269330d05712430dca057123a330d057081228330d071228330d067122830d029577122b30577d1d1236658083b14307583b143067083b14309873b14309867083b12283073b12283067083b1c4e2437083b12431ad70851e12430751e12430670812437ad0712437ad067581437ad0573bd1d1243673b1243f7d67083b7123073b712306708a812431ad7d1d12431ad57ea39a824057cc1243e72f07cc3d2f1243079c2f1e0d243071e0d2430d2f07fc2f1e0d243071e0d24b82f307282f1e0d2430778cc124307781e0d2430708195a24307195a2430670841e12430741e1243067cc1243b8071e0d243b8070819c4d2430719c4d24306718cc124307181e0d24307081912459371242cd305708192a24307192a243067ccc8124307c81e0d2430768cc124307681e0d24307cc72430619f824306087819723077819723067,0x38a824066b1d38a82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 330 164 [0x770e1dfe0e22a2a6d71dfe71dfe4afe1bfe1bfecad20e722709afd8a10a0a12140e212171211152f0e1770e17dd8a1011300331221711e211fa14a110110103e145a002a0a6f002a051fe150f0a0a272a14ff2a1dd10027000a14ef52fed53fe14df014bf0a17fe114cf0dd7a06a144fd0051fe7752fe53fe774e0a254fe83fe20e2a141f221b2a00d27]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 756 [0xf0d1228329571228308e0570812283d5d0712283d5d0674908381240749381240677be3812405738124b3d0570812433d30712433d3067713f12433d30712433d30643f77be124305712430f2f0571233d3b805712692830673812690563812693057a1d1228305749381269057126933d30570838c81240738c812406706e381240573850dc81240738c812406c738124ca0571228cab805708f5d124307f5d1243067f5d123b805706e124305712431e2f057f5d12693057f5d50d124307f5d124306c74938c82405708683812407683812406749683824057682433d305753d381240571240a2f3057c3d381240571249e2f3057f8242830608387240638724066b1d3872405731d3872405740d387205678722830673878720560877a2430777a24306718722830673818720561877a30567259283057122830bd057080c1243070c12430670c43e1243070c1243063e7823f124305708eaa812407eaa812406708fed124307fed124306768e124305762da812436708cdd124307cdd124306758cdd14305708a812437b7081c3e243071c3e24306781da8124367082ca8124072ca8124067582ca8140570871d12430771d12430675871d14305716e1269305799d12305699d123a3057686be2305608a89a24307a89a2430676be12305608a84b24307a84b2430670809a824e80709a824e80670838a82406]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 342 232 [0x7924c0ada6a5a002a0a011042a07a07a06a348814c89d668534032a0a33661a2a0a35a3801006a555a0036a30b40e3661a330ada8822163f4a0e26c0e4a0e215ef2efe20c3f2979770a972a4e0a2afe22c20c2d2afe2e22dfe23661a0a2afe639d0eca0e636332cd79d336630e636d699bd0c9bd9d60e3a24fe0e63a61e3a9d0e359dd302701207aba00167a00ba010e0baba0e0101153dd11ca0e34d411534487727]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 761 [0xed3071247ed30670838124aa0738124aa06762d381240573812495d0571201e28305714a283aa0579be12283057991283aa05741d1228306758147ed3057583814aa0570838a6d1240738a6d124067580817a43075817a430670817a43098717a43098670807d12430707d124306707df91240570812430dd0712430dd067581430dd0576b17a2436717a24bb367083817a24073817a240670817a24e2d0717a24e2d06712bcd2830576b18122836789e122830571812bb28367381812280676b3818120571812e2d2806758081812830758181283067081812830987181283098671810ad28305718a6d12830671817a2830670812592836125928329576b125928357381259280571259e2d2805712283e4d0570fd12283057122830ed05783e22830563c122830670812283d90712283d9067581283d9057182a2283067182a2830985718c2d230562a228307b572a2283d9057187c22830677c25928305718124bb36738181240679f2f381240571814f9d30571814bb39857381814098571817a4306738124590570fd1243057124bb37b573812407b5717a4307b5738124d90572a24283067382a24056382a2430572a428309857c2d2a24305781d1242836712428c5d3672c12428067381245b06781d3812405738124c5d057124e7e05617a45b306781d17a43057db2428306738db24056c8e12283057f0d1228366,0x81247]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 357 198 [0x881870a40fe3efe22add0ada1a3093c0e13a0012ffe0172f312ffe0c3cd1a3dfed41e10ccf100d0f109b991191193dfe9d170f324fe93d31fe1166116517123bfe0defa3fe9d5daa5533fe5a2fe3395d3d930c50fe2a3a1a39a1a1a36feca9b090ada1a324fe31fe4998a8a6a50fe11fe9d6336636fe3360ecad02fe637fe8039fe1038fe4014ba42b37fe38fe2a3afe167f2bd6d0ada39d0b0e639fe2ad413afe49d61a6a6a3a1a0e21217121]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 753 [0x124067a1d38124057381248a0575a24283067385a24056385a24305799d5a243057381240e967a2d381240573888d124057d0d2428306738d0d2405638d0d24305716ed0d2430571274d283068bd122830612792832967081228316d071228316d067089912830699128306699128302957991283bed05708991228307991228306712283bed057122830b66081d8283061d8283066a0d1d82830571d8283020d57a3dd8283056081d82283071d8228306750e12830566b12283b86712bb283b867381228b80676b3812b805708197d228307197d2283067124bb3b86738124b806708381b12407381b124067081c9d243071c9d2430671211d283067381211d05658083812407583812406758b9d3814057f03f3812405758127928367e5d1228305758381b14057581c9d4305738124f8d057122b28306738122b05638122b305789d1228305738b0d12405708ea1242807ea1242806708124f9d307124f9d3067083812409873812409867124ead056cbd12405601d1228306778122839867ea7812280571246d283057081279283987ea12792805799128309857121dd4283073cd1242830708381a92407381a924067381a98cd4057dd2f381240571a942839867381a9409857add142830573812438d05738aed124057080938124070938124067080988122807098812280670912280b05762d1242836712428395d67,0x3878]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 374 264 [0x22c765fe2a4cfe661a8a6a165fe9d663366a62a81fe6a081fe9d6a6a10e7121fe0e7113e2123fe80e711eb17712e2121eb1371812e22cfe23fe2112217795fe77fe40e794fe722e77c7c1e2427c7c2232fe2d77cdd8a44bfedd335d55d3533410e41168a8a581cfe181cfe3b4ad10e4a07944fe45fe249fe049fe09d61a663a1a79248fe617af22fe643fe6a48fe09d6681ffe8ba820fe1ffe8120fe8184f1ffe29fe183f20fedd3eca1a178f7eca1a1add1a1bfe023fe21fe22fe010debd47fedd8a45fe88144fe81d29fedd36629fe8011d43fedd9a36a3600442cfe4d840fe8ba0013efe8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 758 [0x1232d056b1d381232d05738127d4056b1d38127d405738187d4056b1d38187d4057083812405ed73812405ed670831d381240731d3812406731d12405ed5731d38124d62f0731d381240023f7b1d31d12405740d38124067381249b0673ed3812405738124fdd0570838103d240738103d240673839d124563839d1240573812402d5638124002d57381269d05631d103d2405708b9d3812407b9d38124067381240ee0573812404de573812a8e0560838128cd40738128cd4067e13f381240573812d13f40570807d381240707d3812406707d31d1240570838f91240738f912406738f9124ebd0738f9124029d738ded1240570838124029738124029673891d1202957381264d029573804d124057381232d305738127d4305708103d24307103d243067f9103d240576b0838124076b38124666b381240676b3812690570838124bb0738124bb6638124bb0673809e124bb0738124bb06ee740d3812280676b40d3812057381240be05738124c0e0576b38124367381247ee05738124bb36738124d3e0570816fd2430716fd243067124e2dbb66b1d3812405731d381240576b781228367387812280676b387812057a1d3812280577812e2d2806708122838a07122838a06712fbe2830573812288a0571260d2838a07122838a080d70814a22830714a2283067122839fd0571228392d0575a22838a057f1d22838a057,0xb1d083812407b1d38124067b1d1246bd057b1d381264d05738]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 401 239 [0x791b3f1aff21b4f1b2f1aef1a9f1b1f61b0f1adf9d66361acfdd3e6d58fed61a58fedd1a155fdd6dddda0ad6a2dfe4a57fe4ffe2a3bd6d0ada1a1f19df4b94b0a0addda1a0f19cf3b19bf3b2a66dddd0adadd3a2e60e0b87fe0b0b0adadd63a61a87fe9d660b55fe3ad79199f198f2197fd0ada1ad9d61a663a1a361a0ada3a1a03b4b0da00a03671213100a880dd8182a883a02a946fe22ffe246fe46fe1e24efe220a24dfe13fe24cd2a2a0a0a1e0b1f220a0e2a0a4efe2dfe3bdcaca66a36a21cfe85a35a0a0eac3661a0ada13fe013fe2c74cd34cfe862fe678162fed8a1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 757 [0x1fc2437b571c03f243057181fc4c23071fc243ec61fc2430ec76ad14c243071fcf82430726d1fc243626d1fc24307ba1fc243076ad12430ac7ba1243042d71f8243042d7712a33f305771259342d572ee124306124399e0684d122b30570884d091240784d091240675884d09140573a3f124344e570912444e5608144d430612e144d43057144d43066144d43056708144d24307144d243067122b3d3d057124b3dd3d05712693d3d057124d3dca05758081c14307581c143067081c14309871c143098670834e12430734e12430670812438dd0712438dd067581438dd057ba1c1243071c1f824307781c14c2307581c14c43071c12430ec78ed14c2430726d1c124307581c1430ac78ed12430ac7ba1236d43071f8236d4307712f23f3057714a36d3057afd712436771260e436708c6d712407c6d7124067c6d7871205758c6d71405708ea3912407ea3912406762d3912436781d391243672c3912406739f824306397230e967ea397240573918723067391873098573972307b5739723b3d05710e14305b5d771230bd05708132e24307132e243067081d1e243071d1e243067080912457d070912457d067081243f2e071243f2e067dfd124305791d1228306711e1243057124fbd05e33f7124fbd05b5d7171e4305b5d76b1269283676b124bb36708381246bd07381246bd067381202e0561fd381405638147fd056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 437 199 [0x41a5b4a4a0a0a4a4a001c6f0cfe4a2a000ad6a2a02a0a2a0a06a770e0220e050bfe1c5ffa0a000e0a4a4a1c4f4a05ba0ddba0ba5a0eba1a0b0b2a0e0a2a0a0ad20a635a5a11fa4a10a012a22a5b2a1b7cfe6ad00cfed01b6a0a01beffa70a1c0f61fe1bdf4a5b22a1b1bcf5d0d00dd0d7a025dfe4a4a5bfe206bf06bf4a1e203fed4afed28a393351012e80ba07a03006a4dfe810a114b91b8f1b6f4b0a1aaf1abf3b1b9f1b7f1b5f3b2a9d66dd66dd1eca0b0b1a1a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 756 [0x87db243077db243067587db430571f8892306f0d71236649ba124307491f8243070871269307712693067a1d7123057712314e057bac8124307c81f824307f7e7123057712cab80577122ae30577c8269305750d12433d30712433d306c768f82430668728a05608688872066888720665868887205768722b305768887a920570868187230768187230676872d905653d688872057687232d305768737d430576811e243057c3d68887205768dfd2430570879a2430779a2430678879a20561879a305668ba124307681f82430768724b3d057687269305768724ca05771232d30577137d43057f8243e8060878723e80778723e8067787260d3e80778723e8080d774a23e8057780c23e8057722b3e80570874b2430774b2430670809724e80709724e8067097872e8057580974e80570818723e80718723e8067581873e80571874b305672593e805761d723e8057714c4a230778716de2307780c14c2307714c22b3074ad14c24307712343f43075818714c307714c25930761d714c23071871d14c230778d71230ec7787123ec67871230ec75871243ec771a9243ec71871230ec71f82430ec726d78712307787122be307714a230ac7780c1230ac77122b30ac74ad12430ac726d1871230758187130ac77125930ac761d71230ac7fa187230ac71871d1230ac7181fc439857]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 455 316 [0xdd07a01e4a5b4a4a2266fe2212211e27171ecf221ebf0dd0016b45842a00a34407a07a006cfe1e4a6bfe4a84a4ad2a2a4a4a1e0f07fe118a8a11618a11e41e7ec7b74b772785e7ddc0e21e43e200feab23b22459fe659fe59fed7dc0e4618cfcd9c01fedd53a8a52e3a2e58a546afe3a1e3f36b6b4d45d47dc1e2fd43ecfc4d00fe01fed4dd3a62e3a1eca9a9acaca9a9a3ecadd5e3a55150e3a50e3a522a34d434405400e22e4a21daf69fe4a68fe288275504fe405fed48d5404fefa0efe05fe4ad3dd3e3a35ddd31d0f99fe2fb67fed1cef1cdf1b064fe330bfed09fe330024a2297fe4a4a22774a4ad09fe0e2d0764fe75fe7cfe0d0d09fe0cfe0d5bd02a02cb80fed1c9f3d3d3d38a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 764 [0x71246d305708712793987ea71279057d8e71230579971309857c1d72309857087d6d243077d6d24306708164e24307164e2430677121dd4307ba1a9243073cd71243071f8a92430771a9439867add7143057853f1a9243071e43fa92430798e712305771291e305709ba124307091f824307097128a057080988712070988712067097120b0575809887105771247e3057ba1243aa071f8243aa0762d712436771296e30577124395d6771201e3057714a3aa0570841d71230741d71230675841d713057087a4d243077a4d243067587a4d430570815cd2430715cd2430675815cd43057187ba12307181f823061871f82307712bcd305758081871307581871306708187130987187130986718710ad305708712593671259329577123e4d05768d72305608187125937081871237b771230ed057768e123057083c7123073c7123067087123d9077123d906758713d90577ced23d905721d1872306721d725930571872eb056fa18723067fa187309857fa72307b57fa723d90571872383d057187c2d2305708771d12307771d12306758771d13057081871d123071871d123067fa771d2305718ba124307181f824307087124593768d724305708712437b7726e243057ba1245b3071f8245b30781d71243677124c5d367082c7124072c71240672c78712057582c714057]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 495 223 [0xd1bb08fe10d7bfe79fe0155dd8a311dd8a3110dd0e010d78fe0e01d0107a3e04076fe69febc22a07fe17b48d06feab4d8469a207f206f205f22a204fd0d05dd1fff74fe73fe4a4add6bfe68fe83fe63febc1fbf221faf1f7f2efe51d1fa14ad1e10efe1117fe19911e0bfed572fe1e11d1f1c8f5d55d5919561d78c129cd0e5d6efe9b0935afe6dfe9d53a3a533d53a3a0e35d23bfeaada3fe95d33fe55a2fe0e591c7f10031f4f1f3f25bfe2efe2a03fe90d90d41f0ffa0a1eef1f2f1f1f1eff4a5b2a1edfd0d00dd07a0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 := dS 754 [0x5a2693e80570819a24e80719a24e8067ba273f124307ba12782f4307953f1f8243071f8243ffd0742e1f824307b63f1f8243071f828fd4307a63f1f824307f9ba124307f91f824307f91243863f07f91563f2430771269e30577126ed3057ba124302971f824302970891d71230791d712306791d163f123057787ba123077871f823070871238a0771238a06771260d38a0771238a080d708714a2307714a2306771239fd057714a260d307714a23080d7712392d0570870c1230770c12306770c43e1230770c123063e7780c43e12307780c123063e70c1238a05770c1260d30770c123080d778ba124307781f8243070c12460d3070c1243080d7ba12430e971f82430e9771274d3068bd712306089971306997130660cd9973056089971230799712306708c1d72306c1d723066881f8230671230b660871d830671d83066a0d71d8305771d83020d57713dd830561d86dd30560871d8230771d8230671f823b8061bba1243071b1f8243070871211d30771211d306708782d24307782d243067087dd1243077dd124306758ba124307581f8243075871279367e5d7123057587111d305758782d43057587dd143057087122b3077122b306789d71230577123e9e057ba124309871f8243098708ea712407ea71240670801d71230701d71230677871239867ea78712057]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 532 302 [0x8d8dfa058f70a059ffa2a21bf1eaf203f132f2ad61fe06ff4ad25b1b2a1b2202f2a1b131f2e8000e84802228f26c7227f7e152d71d2cbfb67fefbcb1cbfb206c77a07a005dfe10dfe11e71001e71221001e210e71bb7113e7113e20e13311aaaa3533bb70e120e108fe17717113e712212212176fe4a826cfe4a1e286fe0e4a2226f21cf2e27106fe4a12212211223cfe8bfefa778afe721ff7726e74a2288fed85fe1e221ef22d785fe53dd8a3584fedd5daaaa1e355188f53ddd8a3550e34e51716fe422bfed44a4abc4a84a4ad1e4a54fe5ffe721af218f0a0a82fe2219f7ffe2a217f2a1dddd082fe7ffe074fe060fe10afe7efe216ffa215f4a214f278fe73fe2a20df89fe0dd00d4a210dfe0afe1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 := dS 757 [0x37d40571243c73f5668a2d12405768881200e05712c0d2b3057081812c0d3071812c0d306708a0e124307a0e124306712c0d32d3057137dc0d430573ed1249b367124fdd9b3679919b3056081d0e243071d0e24306718129b30670818929b30718929b3067124b0e30575e2f1243057086888129b076888129b06749688829b0576824b0e3057124183f30571249bca05712b53f4305712083f3056122d9b3056185d2430619a85d243071ed1243061ed19a24307088819a24078819a24067081819a43071819a4306743d7de1243643d12431be643d19aeb2f243743d19a243a73f70843d19a243743d19a243671814359d567ce124306712469d3067881269d05668185d24307681ed1243070812e7d430712e7d4306712e7d460d30712e7d43080d7085a243e8075a243e80675a2460d3e8075a243e8080d70870e12430770e124306712973f4305752e243e80571248ae306714b24370d670912470d660912470de8670912e7d405708091234d407091234d40675809134d40570914ccde8057080914b4e8070914b4e80670914b470d05718124370d671243362f05718143ccd057081814b43071814b4306708124593e87aee1243057124e8e4d05768d243e8057124462f305783e243e805708124cad307124cad30675814cad30575be1243067082a243e8072a243e8067582a43e8057873f2a24305712372f693057,0x68a1d12405768881232d05768881]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 557 163 [0x6b6a366afe6116a3157fe814ffe00e10e30e5017a030782233f4d0e3801e10e30e5232f41c1e442fe1e1f156f1c2e40dbdb4409ec8d8efe00fe80fc11001fe14db61e0b51c441c44db4100e4dd412e0551e400e5d8182a808efe09d660b0b655fe42fe000e10e012b0014fe884baba0e48814fe114fed9a9a8cfe04fe40a05fe2a0efe1d4f572fe388]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 := dS 759 [0xd2430670812b3e430712b3e43067f2d24683f3057f2d1243203f5708f2d12436f2d12436650d1d7d24307f2d50d124361d7d24306c7fce124306c749d12436c6f2d12436c618c2f43ca05708124cab807124cab80671243893f0571243b93f057124cad5d057f2d1243ca5750d124cab807124cab806c708bc1243987eabc12405701dbc1230570818bc1230718bc12306718bc1309857089dd1243079dd12430679dd14309857bc50d1243987bc123b806c7bc12cab8057124373e06c712473eca05708a2d124307a2d1243067a2d12405b5d7a2d124029571243aad0670888123a30788123a30671d83a3056123a3b80671243a39867ea1243a0571240a3f3057081d8d243071d8d2430671d8d43054ee71d8d43098571243482f05718123a30671813a309857123a3d90570818923a30718923a3067123a3d5d057a2d50d1243078850d123a307a2d124306c71243aad06c788123a306c7123a3b806c71243a3986c7a2d124ca057123acab805708188c14307188c1430678c143d90572c8c140568cdb430563be12430671243c93f0571b8e430566889d1240576888122b0576888b0d240570868124d90768124d90676830e24d9057124ebd905708687c24307687c24306708f0e124307f0e12430670868293d430768293d43067081bfd243071bfd24306768a1d1269057124d2f6930571243c23f05768a1d1232d057,0x812fd2430712f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 564 103 [0x9e0550500e50118335519fe19fe1d8a08a535a91fe07a6a193fe192fedd559a9a33891fe228ffe15fe8ffe0d15fe0d0e0f5a3150158555a38110060e09a9a0050e00e13e57efe6a3638c0a9c2a33a6b35a6b6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 := dS 738 [0x2c991405672d48e2430672d05e2430648e124306105e24306db4a4305699db430560856d1430656d1430665de56d1430571243c62f0571814376d66181459376d5718f0d1243670818924593708ddd124307ddd1243067dddf9124057fee124305758181a143672f2f12430577f2f12430570808d12430708d12430675808d14305708d14309857003f12430571243cf2f057124d924d0575847d124367ea47d12405701d47d123057084cd1243074cd12430674cd1430985712439ae06712a5d3b8067ea124a5d057086a143b8076a143b80670819d6a1430719d6a1430676a1434ce0575ee6a14056ea6a1405608186a14307186a1430676a143d90572c6a140566adb4305619d124306719d1430985712434ce0575ee12405693e6a140561200d813f306a13f1200d30611cd693056a1d11cd6930571a1269366dbe126930576a1693056126930bd0571269392d05711cd43056a1d11cd430571279693669916930561d8693056126959356f2d126935612b9e4366b23f145d24307145d243d23f07933f145d24307145d24692f3072e2f145d24307403f145d243078ad1243c83f078ad543f12430714be2436608c81d84307c81d843067081d7d243071d7d243067145d243b8078ad1243b80749d124366091d7d240571503f24305718145d24307188ad1243070818c814398718c814398671849d143057583f1243057]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 569 214 [0x8a68a61e9a443e070a007e4222e00e71e06e4222a3e05a5a00555a5a2e023cfd7a000e20e06a96fe12fe5a30096fe10d3caca5a36aba108a8103baba63a3a1a0e0113001e9a005a5aca3baba63a3a1a1e01e9a4e0880e71e80080e21e01e45e51e018123af113e0d00351e46e55a018100e11e00e1000e5044559a9a3310505e80e10101e800793fe27292fe00e8012fe01100101019fe18cfe12fe15fe1d3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 := dS 762 [0xe3067c5e124056091240b6609881240b670809881d840709881d84067091d840b05708091b4d2407091b4d2406758091b4d40570988e5d14057833f1243057124ace30671812474d3071812430b6758181794367e5d181430571878143986718146d430570818179439870818140ad30718140ad30671856d1430670888124593788124e4d05712436ce0571812459e0e37581884e145937581814593e9d71814592dd35758081814593758181459367081899143071899143067081899145937189984e1430718991430e9d708181459398756d1459305712459a5e35712437c2f05718124e0e30761d18143986718142dd3057124a5e3561814a430673c881240671243acdd967cfd143d9057124d9b8067d2e30e243057ced243f4e057181243acd6708124593d97124d9e4d05714a43d90573c124d90676d2f124305708124312d07124312d06712412d05b5d712412d029575814312d05718e3e124367082a12437b7e3e12437b57124d912d057181245ce3071814ed2f305721d2a2430671812435d3be2f712435d3d9571812435d367181435d3985712435d37b5718124eb0671814eb0985712459eb057124eb07b572a24eb0562a243eb05708e1e124307e1e12430670817c2459370817c2437b71814a6e3057124ece3057fa7c243067fa7c4309857abe2430567c24383d0572c14a40562c5a124057ce2f1243057,0x8c1d1243987eac1d124057124d5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 573 149 [0x8fe0179fe001247f809d6641eba406fe2cfe8828fe0e428fe4d9a9a4012b8025fe104a027fe34a25fe27fe0d5a0d0e0ea05a1fef26fe0243fd19afe100ea26fe97a05a40526fe101efed9afe0d0e01efe0240fd1efeea5a067a05501bf904559a1a41fe98fe3ca46efe41fe2aca1a90ad35afe99d6a556a191f6f97a06a6dfe98fe9d001e9a6067a05a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 := dS 748 [0x2d05b5d712492d029570815d12430715d124306715d143054ee73bd15d1430571243ab2f05712460d392d07124392d080d71248a92d05725d12460d3625d124380d68ce12474d3078bd1243903f078bd1a92f243070825d1243625d12436699141ee05699143e6e0571241ee05654e9914056124f6d3296708781d84307781d84306708a0d1d843608a0d1d84307a0d1d843067a0d1d8b73f4307a0d1d8430172f7081d84320d69bd1d840560811bdd8430711bdd84306708a3d1d84307a3d1d843067a3d143020d571d88be430571d8412d0560813d1d8430713d1d84306713d143020d5765e1d84305708a0d1d824370888a0d1d843788a0d1d83e957881d84e4d05708881d84320d7889bd1d84057083c881d84073c881d840673c8814020d57081d8430b071d8430b661d8430b0671de1d8430b071d8430b075e7a0d1d8430b571d8430b20d573c1d840b0571d84396d66a0d1d84396d570888a0d124371d82430b67152d430b660890e12430790e12430671248ab80670874e12430774e12430671243b8b4e67083fd1243073fd12430671242de3067dae12405658124f6d367e5d1d8430571d82b3056881d82b30571b4d22b3057e3d122b305712435b2f05719b2f2430571249eeb80571246cd3067db2f124305788126cd30571246d43665a12439867ea5a12405715d1430985712474d39860899143986ea9914056,0x1b8e438a05708124392d07124392d0671249]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 584 263 [0x9dfe53100d9cfed007a505a248f16e03e1aa1e1551e08b8b1e9a127ea43cfe95fe44eaeadea4256fea257fea5cea1e4ea3e48bfe77fe35fe3ffe7e4223f18cfea44d4d4435fe94fe4253f7432fe254f44252f24d4bfe3251f0d45c3dd5d1e53ffe8afe24ff44cc88fe40ffed84fed45c344049a34fe4024df9a34fe4a0fe4d49a0422779efe22422a0fe4a241e270e40e242ea9efe34dd9a9a3e42203bfea428fe4a488771e42288100124bf809d61a663a1a155a44551e363152e8027fe0100afe22fe119dfe21209cfe0dd001180d025fe00dfe21fe1100bbeb1144113e07bfe47fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 := dS 23 [0xa1d126ed056124dbd3067a2d04d124057]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 362) (nx := stop_x_5) (dH stop_P_6 603 6 [0x1e46418]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)) ++ ((stop_d_6_13 ++ stop_d_6_14) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)) (LevelN_append (LevelN_append stop_l_6_13 stop_l_6_14) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1635 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[4,0,5,1,2,8,11,3,14,6,7,16,13,15,9,19],[17,10,12,18,20,21,22,23,27,24,26,35,25,31,28,47],[36,44,39,33,51,72,77,79,88,42,67,55,53,65,49,89],[73,87,109,97,59,63,93,581,104,45,94,95,117,103,64,101],[100,110,287,30,930,931,92,111,91,679,132,677,1728,85,119,46],[118,52,131,144,112,113,140,705,665,98,669,683,682,421,143,99],[681,129,1742,133,1741,102,106,154,1501,134,342,341,339,338,1085,684],[159,663,1086,560,142,107,135,147,1098,1095,315,1234,128,145,662,1235],[1718,247,1190,136,1629,1184,504,762,501,702,499,158,1084,148,137,167],[168,1135,71,164,1014,503,314,340,1144,1153,1661,1759,1669,459,457,155],[114,1441,828,777,426,563,169,424,1398,524,127,170,526,1391,1390,529],[525,527,530,423,1725,422,564,570,179,571,182,580,1484,870,392,627],[389,387,80,626,602,1488,385,393,391,664,668,196,1292,388,666,386],[673,667,674,390,1510,821,1521,172,1067,289,1066,1737,267,1057,703,704],[1543,1313,258,160,1757,1614,1305,745,420,1087,820,775,1295,153,776,859],[1298,795,796,384,1282,1054,175,1273,1272,1270,1587,840,837,152,1037,835],[1588,896,1248,1246,1630,156,1631,244,1729,1247,1245,1645,150,181,146,139],[163,991,151,178,203,1778,1034,1035,173,130,1103,1667,1200,1666,243,124],[1199,396,116,1198,398,1108,1126,1193,1192,122,1158,120,687,1755,176,797],[82,1803,1179,1174,171,1178,1173,1138,1177,1175]]
def stop_d_7_0 := dS 792 [0xfe43da050858143da057c81243da050868124da0577243da057391243da0508a8243da057a81243da050808481243da008481243da06085848143da050848a8243da050866d1243da0508dc124da0570823d12430723d12430677823d1230571823d1230571c12430570823d48124300823d481243060823d48a82305708fa124307fa1243067fa124302950858fa143057fa14309857fa7243057fa7123057fa12283057faa82430573a2f1243057124383d057fa124383d05081240a30572a1243057fa2a243057fa74823057fa1243da0508fa23d12305748124383d0508482a243057081240a3071240a3067f91240a305081240a30295083dd1240a30508124bbd0a30508b9124056b91243057b91240a057124394e05712440e0a05778120a305712790a305788120a3057120a3b805758140a3057140a30985717a24305718120a305718920a3057491240a30508c81240a30508db240a30577240a305739120a3057a8240a3057a8120a305708481240a3008481240a30608b94812405774824305748a820a3057fa120a30570877d12430777d12430673b1243057777d482305777d1243da050877d120a3057481243e93f05083b48143057b8d48243057fa12430571c9243561243fb56081948143071948143067194814302950848143fb56481430fb570819481243008194812430608481c924357481243fb57,0x12f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 241 1680 [0x20d0e201e2dd0e233dd0e2d300e30e233dd4470e2a0a2a2a10ff8e2a232a32a3d02e36ad2252a4470e2a0a51e2a552a4e52e2add22dd0e522d1e58a8a500e5062e5dd551e2a1e626d2a2e6222a2a220e68a8a1e60fef607feab060636606060600a060a5e32e98a6ad6606605e6202a2a8a64e066dd6633232a2a63631e633d7600d55135d7616accd66153566ad616aa61626d2a660a2a6222a1e58e6366add2a1e5331e51e60e38a60e3226602e63001e3663366336add6b1e533531e5d0e53d50e32266263222a2a2e632232a2ad6360e30fbf45c223a22420faf47b22822dd52a552e2a52a52a52a2e57e2a5c7b533551e2a6364e31e69226606d600660060661e06222a2a02a2a1e202a2a332e00e2111eda0e3a05fe1e21e3a10bbf0e20bbf4c4c27a221122eca8824c0e205fe4c09b09b4a4a3e3aa11021100e4a0a7e30e22a2a632232a2a47fe63630e638a3362b2b226631e232a2ad6360e32a2a02a0e02a2a22d1e34c4c224a032e01105e32200e2b3660e38a2e38a0e38a0e31e230e0aa11221100e1c032e01a111a5e32e101010106e7a21e3011003ee9be19e39e11e305ee91a0e21a1acdfe21a0e121a23e1a25a25a2110e5a1e4fe15a2e16010ad11d4e4119a0cee396110611060601e311911d0e1d1e1221129e30e61102e120e1d0e1d12112206602e611060606060e01160ae10103e39ae170671e39911,0xe22bfa1107a12251e21e0137f51e2003300222b21e2b225cfe0e22b0e22b2b60e26ad3535355d54e6b1e50fdf352202a030303001e3202a2a1e00fcf30223302a32202a2a8a32e01e21e6b30e08a002251c2250e0aa11221101c02a2e0ddaa11aa211202b2b6b2a6b55d2b6b02a0e06b02a0e06b2a2a6b2a002a136f6acc616aa6162608fe2a660a0a55331e53e62e38a62e3220ea01e30e0aa11221100eea0900e8a5e01e231e0d502e32206060604e6202a2a31e00f9f606eaea4e202a2a1e00f8f302a2a02a0e02a2a220ea31e02eea0e52e0338a6a16a26a133f129f6a6a776a22117f0e6a113f10ef16a6a07fe6a10af6a1a6a6a16a20e6a2cc6e6a1ecc211135f17a2134f7131f128f124f9ffe77120fcccc22116f114f22112f10df15a1aba2fe109fcccca8fe5a25a1104f2a8fe2100f2126f72a26acc766253562a12afa125f0a532a0ad55123f7561235d55122ffa6acc10e26532d6addd6a51b51b51b51b2a52a52a111f510cf2a0e52a1b2ad2a6a2a108f2a106f101f1b1b2a0fff1b2e2ad2a6a2ad2ad2a52a1bd2a2ad3e2add6a2ad2ad2ad2a2a1b52a110f6e2a6b6b2a12aaa2a12a22a2a0a02a0a2a2a0a0a2a2a00a990a6ad1e6a6d6d511cf0e54e6101f1e6103f660e560a2e2a66ad515aa515208fe2a2a0e562e59558a58a556ad6764676fad2a2a511bf552a558e60a660e560e22e52255e2d1522002,0x5661c61e41e50e04142f13ff3e4648b70a0a113ef0a2233066003e601e0a2e01e0add66bd6b62e6bd3e65e6b60a0a66b0306bdd00e6bdea0e00e6b660a0a30061c0a0a3420e424244600a60660a0a648b4d4225501e601e0a0e00a0a20eda13df3a0e2111eda0e3aec111e3a183e3a13a3a0c7fca20eca13cfca220c7f11ca2111eca7229c115a15a5a15e21e4a020e32dd064a2e0204a4a2e30ec9c0660330e606060600a060a1e32e98a0e25c16a0e27b1cc22060e063e363226a26a6a7a26a0e16a6a76a139f0e6a3a1e21e6a1b3fe0e2b3fe240fe0e2b3fecccc2e272138f2cc28]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 789 [0x77482793057887482305774823b805758748430577484309857187482305774889230577484c243077482430ac7748fc2430508748243042d508482e1d4305772e1d4305708748124300874812430608587481430508497482430508748c8243050812e1d43057397482305748a824305708481242830084812428306083848124057b1e12430570848a82430748a824306748a82430295085848a84305748a843098573b48a84305748a8ecd43057a8db243057748a82305748124330d05080848151d430748151d4306728e481430574ed1430564ed4814305763d124329578863d1243050863d1243b805085863d1243571863d1243050863d18924305084963d124357124359e0571243ee30576a1430566a12430575863d4814357486a1430575bd71243050812d7e305612abd3056124abd3057b0d12430575bd4814398575bd63d1243574812d7e30574812abd3057481e6d4305748b0d243057852f1243057c812432bd5758481432bd578866d1243050866d1243e80508766d1243050812437ae057124e8e30578c124305766d48143985766d12432bd574812437ae05088c4814305708dc124307dc1243067dc8812405758dc143057dc124e8057dc7243057dca8243057124ebe3057dc19a430574819a43057081243da071243da0671243c7eda0508781243da0508127943da0508efd1243057efd1243da0508,0x748243029508787482305]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 326 1515 [0x60601e31e9116060606060601e32e606068a8a00a060a1e32e98a603e61e0158f60223313e6110611060601e31199041315dfdbe19e39e107ee309ee7de18e7015df5501e109ee76e509550d5500e12e7118e70a35533e10e606646061191e411fb61610e62e41e161157f62e10e3be473e33e1500be41e50e04e19915508a2e160e1778a7e1fb1133e02e4001e18a1e1668e70a1108a8a00993e0110771e1601006065e1473159f0103d347441a7b0341d9e40e5353551e48a08a0e09090e07a7a515aa1e7a5d50a7a7ad51e7a8a08a0e09090e00e11e0101001e19104e41e50e01e10e2a012e2a1e0d2a02a2a2e10e01d104400112a7a40a00a0e0225221e013ef550e0113e08a0e130fe41e25dfe24e423a6a6a2424e414231fe1e40e232fe28e4282151f240e2dd51b1b550a2a2a33fe1e1b0a2e1b2a2a3e50a0a1b1b08fe1b2a2250a00507a0e00a0e50e0a2e07a00221b1b066001e601e0a0e00a0add22d2a1e54e2a51e2a554e2a22552200500a0a6b1e52e00a00a6ad515aa5152508fe2a550a5222a3e52a4e59550a500e502252e2ad21e2a00e2a00a002a2e0a2252e2ad11e2a02e2a00e0a002a4e0a0e42246a3a6a3a8e4224145f141f04ee47a414ef24146f89ffe8ae4224144f140f44d6448b46d440a143f48bd662d6d648bd666b0add0a6b6ad1c552b5655aa11521150e1c0e501c1c0051e1c00e6eaea0a,0x2f1e517ef17af005172f64e5dd551e2a66224e2a65cfe4e620e6dd066008e6202a2a3e060dd0606232a2a0e060e35e6338a8a3663d32a2ad0e65cd5c2a2a630e699179f0e2a30e67b669d7bd32a2ad1e2a630e6997b331e69365c7b5356d5c7b2336dd222a2a1e68a3653e2a0e6361e9ddd32a2ad2a0e630e6d6e2a31e69221a2216ff1d225a22d116ef0e04116cf9960355665c7b535664dd232a2a616aa61626d2a660a2a63360e36d5e2a1e38e62206060603e633001e3663366331e20e38a8a0e6b0e361e38a38a16bf45c169f224216af47b168f22dd52a332e2a52a52a52a51e37e2add233556631e9aa1162111e2a6330e8a634e98a225c221122141f26a6a23a0e210e20e095f08af0e208af0e27b221122140f22100f280e2121ea0a2251e013ff0e50e08a0e22e03322ea21eea2262ea0e2eaea220fef0e28a28a2247fe34e200331e2300366338a8a1e26b6b0e3033aa1122111e6b333e032e232a2a47fe2e060e362e366902a2a02a0e02a2a0e12167f128e12166f121e11e68a8a3e6d11d115e0a0bee3aa11621161e0a1e31e8a22611061101e0a1e31e13e8a7a7a1e07a117a0a7a7a0e1470a161f315ff3d663d3474a5563532e62e41161fb61aa138a63d9aa1336d941e64e4110e61619e4665353d0e4606060a60a667a7a515aa1e7a5d50a7a7ad51e7a60606060661e7a11a1a111a21129e3de96060606,0x532a2e2143f3217ff17bf2174f2e2dd02e2d3e20e6b22d301e6bd227e323dd99fe0e2a33feae2a3232a3d033002e3dd2252a52a0e56e2a52e2add22d1e514]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 782 [0x57124289c057a81249c057081255d3061255d3066f72f1255d3057c81255d3057081255d43071255d43067781255d305708128b306128b3066a72f128b3057123ae8b30575818b30561a128b3057c8128b3057fa128b30572a128b3057081248b3071248b30671243ae8b3050878128b305712798b305758148b3057c81248b305082a1248b305087128b305739128b3057128b283057a8128b305712972f43057124cd2f30570824e12430724e1243067081261e43071261e43067182f124305748118d430572b2f1243057682f12430574812438a05084814a43057485a24305748f1d2430575c2f1243057943f1243057092f1243057bd2f1243057b6d4824305748d0d243057a53f1243057392f124305748124316d050899481430570cd1243057124d73f30570888481243008884812430608481d84305713d12430579ed124305708481243b8008481243b80608e3d4824305748c4d24305758084814307584814306758884814305085848b0d430575848a7d43057586a14305748a7d243057084814309874814309867df2f4814305758481430570818481243008184812430608487c243057084818924300848189243060848293d4305749481439857481200d30574812693057492f124305748c81439857481243ca050808481243e8008481243e806085848143e805080874824307748243067f97482430508,0x71249c057391249c0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 403 1600 [0xf1e34112244040147f01e3118f31e08a8a07e31e2eafe32e0aa11221100a0d02e33e0226262e262620e3226ce318df30fe73a117f1a1f123a19ff2e7fe31fe78116f211a0f12819ef2dd440a0a18bf32e03348b8b0165f4401e0a1e3115f305e30a0a1e232e0aa11221100e1c02e33e0dd19bf0e61e30e616aa6162608fe2a660a67e398a998a19df218afda6a6adada6a19cf28dfeca29ffecaca114fdd52a2a62e31e6922552251e08a8a0e6b0e52e08a08a84fe0e21e42113f5e10e20e17a21e121212218efe210e21e42112f1e10e20e17a2199fe510ff0d31d115000e400fb12e0115000e40e1001990e101e4558e41e53e02e19010e91106993e12112e286fe212e244210ef9e1212112e293fe20e12117a2244210df11220a0a0e620e10e60a0a2e60e961e8a115515110a0a552e199110e9187fe13df6a212199f21aec295fe13cfa2fe2198f25a9c2dd0661e0632e68cfe2197f3a10af1a207fe221b9fe2196f8109f5a2ab2dd91e063366991e60e46606646061193e4116162e1312e41e3be473e33e1503be41e5033111e4994999e40a1e37e98a0e602e60e0602a2a006006062e062a7a70a77007420e4242440a00a92218df18af84fe86fe87fe8cfe5dfe145f6a26a21a1a2211178f176f7b3e5cd5c5c7b7b22e7fe8dfe8efe93fe95feb9fe32fe144f40fe2a8fe25a5ad7bd7b7b2211177f175f2a5c7b5356,0x3300e21e4120e11e20e4211e26afe208a28a0e2303005ee11e0a5e10e0a07bfe55007ee10e34133e130e43d553d130e8a1e31e1fb1001e4103e100e40d550d004e12202b50e0aa11221100e2b00e31e02200eea0550e0aa11221100eea034e0de49e11a6a6a26dfe6a6a27e109ee49e15a25a279fe223fe221aa11218a38a338a1e12211334122e1330e423e10d021e1003302e4133e130e431e13d318a38a4e31e10a55e11e0a1e07bfe5505e1fbaa1d550355358a1e5338a3dd222a2ad1e2a352e6aaaa30e1332111e2a30668a8a0e31e230e0303030303030330030033e0336ad313aa31323d2a330a2a3222a1e561e51e30e53220ea33aa11221130eea36008a8a0e3ae400e33e04e30e1301ee74e14e3111a1a4e473e121a1a29e15a5a8e473e125a5a201ee40e1a21a201ee17a1802ee40e5a25a23e19440e91e10e94e40a1e31e11e9220e0a551e0220e00a0a55009090a0a0e4669e40a355398a8a98a998a2e10044103e105e41e50e011192f626224a4a11ef2211191f53e0220014bf0e50e0909111e251e08a8a220014af0011df52e08a08a0e26330e61e2632e62200aa11031100a0d0300e13e022611231130a260a311398a8a98a998a1e1338e40a3e3114e46337e460a1e398a8a98a998aae464e390e191e10e56e455331e18a02ee40a37a7a398a8a98a998ace4037a7a0e0116b60607148f311af2218f,0xdd222a2ad1e2a1b1b2e6aaaa60e1662111e2a604e62202b1b0e0aa11221100e2b064e0dd616aa6162616df2a660a2a621b2a2a1b1bd3e63e1b6220ea01e1b0e0aa11221100eea064e00fee43a20e3a208ee122ee4820e828e1340e32e42e1330e40a3e11e31e137e42e1330e40a1e33e10aee41e3a21a21a29e114ee41e825a25a2112e40e32e42e1330e40a3e11e310ee426dfe6a6a206ee123ee4279fe223fe25e13e24120e11e20e42111abf021e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 771 [0x1c9b7d243071c92430c7d731e1243fb61243fb4fd6bae1243fb571243b8fb57181243fb57681243fb57081243fb61243fb66bae1243057781243fb57c81243fb5731e191243fb7191243fb4fd71b7d243fb61243fbc7d608191243fb7191243fb671c9243fb5712432fe057089cd1243079cd124306712436b2f5612433ce56081243cb071243cb067fad1243cb0508781243cb0508f9e1243057c81243cb05087243cb057a8243cb05708191243cb008191243cb0608fad19124305081b7d243cb071243cb0c7d71c9243cb571c9243cb05081243cbfb57081e8d243071e8d243067181e8d230570821d12430721d1243067f921d1243050821d124302950812435d35612430de56124eb0561243eb0570812405d30712405d3067f912405d3050812405d30295081243b6e0571205d3b8057181205d30570880e12430780e12430671c52f243561243773f56ab14a43057e52f124305799ab143057124162f3057ab6a143057ab1243a30508ab8c14305708ab71243008ab71243060858ab7143050808ab124283008ab124283060838ab12405758ab142830508ab3b14305708ab1914307ab19143067ab143fb561265d436671265d4305081265d42830508124394d66662f1243057c8124394d5771243094d508124283094d508081249c061249c066781249c057127949c05758149c0561a1249c057c81249c057]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 438 1615 [0x7e80a3a65fe327353532b50a6ad515aa5152335e50e30e52e36ad3353350a1e30a330e50a0a33550a1e36ad02b2b030032b1e32b2b333e00e37a21a0e12eda3a3a1aec0e1a5a1e1a11a1d1a1a11a1a0c9f8d0c9f5a0e9c5a5a7a25a0e12eca885a9c0e5a0e4a1a5e36060606060606e7a21e3066003ee9be19e39e11e303ee93e41e01e11baf40e11abf51e013e422ae40a3e10099009900e40e35e14a4111b9f4111e36afe313318a8a1e3ae40e20e38a230e23e3226e32e49be10cfe4111b8f41133111aef3119199db1b7fd558a351e406e11b6f40e11acf51e01da1b5f3a6dfe5c169f1dd11c0f1bdfca1b4f879fe7b168faa11b3f7bfe551c3f4cb1b2f16ff3a6a421c2f41bff1bcf5b1b1f16ef823fedd1c1f6331e61a3b3b61bef61bbf63366aefe37e2a616df2a2a09fe69a6d0a1b0f16cf53e2334c4c224a4a0e0332e0331a7e11a1167f1a110e1a1e10e5a9e15a1166f5ace19e3de903ee19191fee421c0f21bff25e1d1a7b229aa1212119d12d0a1aab199223909ee7de1ae721bdf21bcf21e13e28e70a1108a8a00993e01e1661e1d22aa1211221d313212d0a2310ee421b5f21b2f206ee123ee421b4f21b1f25e13e24120e11e20e4211d021e1006600e21e4120e11e20e4210e26d208a260e2606005ee11e0a5e10e0a01b3f01b0f007ee10e64163e160e41e1b6d668e1fb1001e4103e100e401b0d0d004e1,0x15a1104fe112c2c4e41e34e42e1990e471e31e13e314e944aa11aa20a0a0e25e38a08a0e03e93a3a41a7a41a3e41e3a1a40e1a5a1e1a11a1d1a1a11e48845ad45a0e45a5a7a45a3e41e85a40e5a2e7a1e41a0e7a29e36060606060601e303ee9be19e39e11e303ee91e41a46a3a6a3a3a8e41a1a1e9f1e6f4e417e45a41ebf863fe88ae45a5a1e8f1e5f0e4248b11ddf1e7f48b9a2d20add96ad339a0e3aa119a2119a5e39a00a0a9a0a9a9a1e348b0a710a0addd99d30e2a1e34e2a5e390a0add3e31e01e3990a0a1dff441a0e4dd41def445a0e4ac24aa171e44e3ce45e3494eac449a1a1a5e34040e05e34941145e3424009add9a249a9ad5e349dd211248b0a210a0ad9e44e34e45e340e9dada1dcf3a2111eda0e3a05fe114e3a83e3a13a3acaca1dbfca0d9f11ca2111eca75a5a4c1125a5a1212dd1e64a4a3366993a3a7a21a0e11a1a771a1a1d7f1d0f0e3a1a07fe0e1a5a1a1a11a1d1a1a11a1a1e2ffe88d2ffe5a0eab5a5a7a25a0e75a5a775a5a1d5f1cff0e85aab0e5a472771cdf1a2ffe92796041fa1197a10a1ccf1a9ad1a6e7a29e36060606060601e303ee9be19e39e11e303ee9d1addd1a1a9ad9ad9ad9a9e360606060606004ee32e9dd1a119a2119a1a9ad9ad9ad9a7e3606060607e36a113a6a3a6a3a3a6a3a3a16a13a6a3a17e3a81e3a13a3a65fe11821187863fe881caf0e821864fe865fe65fe1,0x1e41e31e404fe04fe44d0e4991e41e34e417fe17fe4daa5e9d112c2c4eac1e31e103ef1d2e1990eac71e31e13e31e98e73a9e15e71e3a1e10f6f07ee107ee78de1be71e81e10f5f5e13111e30e42e1331e73e11e37e435e435e45e35e40e12e38e47113e31e733e700732e05e72e32e0ae73a9e15e71e3a1e1cdfe0aee10aee78de1be71e81e1e4fe5e1311330e42e1335e70a3e11e3113e30e42e1331e73e11e33e1311e310e34102e1331e71e33e13a3a10e1a04fe11a0e41e3a1a0f6f11a5e11f2f1a4e18810e5a1f1f15a2c15a0e41e85a0f5f15a1110ee41a1e3011005ee9be19e39e11e305ee93a3a10e1a7a11a0e41e3a1acdfe11a9e1d1a5e18810e5ad15a2e17a15a0e41e85ae4fe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 803 [0x305083b124301ad50851e124305712437ad0573b12437ad0508083ba812430083ba8124306083ba81430985083bd1d124305083b12430f7d5083b7123057a8124301ad50808a812ecd43008a812ecd4306080839a82430739a824306739a8243098508cc12430619cc1243071e0d24306191e0d2430719106d4305711ce2430571911ce243050808781912430087819124306081912438a0508195a24305741e124305719d0d2430571dfe24305708191243b8008191243b8060819c4d24305719b0d2430570818191243008181912430608191245930508192a24305719126930570819c8124300819c812430608191243ca050808681912430086819124306080819724307197243067f91972430508197243029508781972305719723b805718197230570819a82430719a8243067f919a8243050819a8243029508191243085e7b5e191243071c9243b857181c92435767d1c924361c924398d61c924317d571c924cce3578c1c924357681c924357081c924361c9243661c924329571c9243e9571c9243b80508581c924357181c92430508124317d057124cce3057491c9243571967d1c92437191c924398d7fad191c9243508191c924317d5081c9b7d24361c9243c7d608191c9243708191c9243008191c924367191c92430608f9191c9243508191c9243295081967d1c9243008191c9243098d0819124317d0508,0xf93b124305083b1243029508583b1430573b143098573b122830573b1c4e24]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 503 1655 [0x1150b50b33530e5334e5208f206f0b552353e3fc03003207f205f0fc331a1100efc0303320d01e343ad3e4d43a8e7a21a21a21a21a21a21a2e20e41e3a1e41a2c2c7a0e1a25e2cfa8d4eac1fa1d182c8e7a1125a1125a25a25a25a25a112e2411422535340407a7a0e42424490905111a5d59a352310107a7a0e323e30ba02eba1e0ba110ba0ba1e50e010091133223030e030e0221a1102e31e01e20e043a203f2e41201f13a9e7a1a21a21a21a21a1121e7a4e04fe2e17a04fe7a0e1a15e2c48202f6e41200f182c8e7a1125a1125a25a25a25a25a112e23e451132e419a9a1e0a90905e4134e415e3dd54520e474a55235416e41e50e1600991ddfbaa101211220d06e41e7a1e424535344101091917a7a515aa3e355d50a21e35238a08a01e3410e40e3ae413311d33e10e913a3a42e1a5a1a41a1e2f1e3a1a21a440e1a04fe0e1a4cfe2e1a2c2c8812125bfe2c5a2c2c15a5afa5a1e1f1e85a222e11fcf1faf41a2c4601fbf1f9ffa94fafa1e0f41e3606060608e04fe1a9add9a1e306600e04fe5bfe04fe1a03ee91a119a5e32e10101e34cfe0e2c11a9add9a1e30110ae36e93a3a10e1a41a1dff1e3a1a21a112e1a5a0e04fe1a1d1a1a0e1215a5a150fe1a1a2c2c881212d2c5a2c2c15a5a45a1def1e85a222e11a1a4efe0e1214ac41a2c992496041fa11911a5a14421150fe1a5aaa4efe0e1210404ac7a3e41ddf,0x1f6e4121df18804fe04fe0e15bfe4efe4dd48dd80e17fed811217f8215f841e817fe110f1f10e17fe1a1a1e810e5a117fe5bfe4efe5a11f1f15a5a45a1e3f1e85a0f1f5a5e10a2e53e00e1001e10a0a5501e10a0a1e47e13fafa0e4335535e101041fa1178fe21226f1a1a2224f21d875fed1213a225f5a5a2223f240210f47fa7fa91eef971edfdd32e0337a21e31ecf330e03dd3e3aaaa50e1554e30a51eef0a0e3008a8a01e311331130e1333e43313131133441e14e30e40a1e31e11e31a220f77fe203f7da6a6adada6a7d5a21ff72fed7202f7ca5a63fecaca1cafdd0e32e01e3eaea330e031e133e03e4001176fe201f11dcf6a21cf121af1a1a205fe1a1d6ffed1200f11dbf64fe219f5a5a24c5ad41320bf412129d9dd3004e3eaea330e03115510e34130e1331fdf135e41e5310e32115a1d1ad120e10477a7791771eaf20e47dd420e478fe3a3a77fe76fe3a3a1a1a111e1a1e9f0e3a1a5c0e1a11a1a5a6e1ad1e1a6cfe875fe8872fe6ffe8d6cfe1e85a5a113e5a1e8f0e85a7b0e5a15a10a1a6cfe5353650add6e31e7f50e355355d553533dd50b30e2a335330a0a34e51e2a0e30a33dd02a0ce2a00e38a33d02a2a0e30e0333a3a110e3a1e6f3a3a20e3a82e3ad1e3a0a6f2e8112e81e5f8820e83a0a6f9b01e18810e5a17fe15a2e11f6f15a5e41e85a15a113a3a10e1a1f4f11a5e41e3a1a11a7e103ef1a,0xea4a2705fe4c09b0270ea0eafa1107a1dd0021e0237f09b004c4c9b04a031e033004ceadd00ea4a4a1eea331e0661e2eaea8a8a22dd3302a00e2a1e30e202a2a3e3d005fe4c09b001d09b0200dd4a4a0ea4a0e0aa11021104a090a0a4e0ddaa11aa211200e4a2a2adea5e4a04a02a02a02a2a4a000a0027cfe0e2232f3a212236f235f6bfe0e8214a0e2628ad05fe4c09b2231f9b09b0d0e211221dd06064a000e347fe04e3204a4a3e033d3229b113d13a2205fe22822ba14c223a221e3a210e20e3a0bef20bef1e8221e82122d4a3228a1e4228f113a43a222f6e4121ef13a1a11218f1a216f1a4214f3a3a1a20af3a1a110f2f4cfe50fe112c2c11a41ad1e3a1ad110e1a113a3a11e1a110e1a4cfe50fe1a11f2f11a1a41a1e4f1e3a1a0f2f1a2e11e4227f1184822]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 795 [0x43098608eaa812405701da812430508a8d6d243057fed1243057feda812430508a8124338d0508a8124f1e305080809a8124300809a81243060809f9a8124050808a81243aa008a81243aa060862da81243050858a8143aa0508a8a4d243057cdd12430570818a8124300818a81243060818a8143098508a8124307b5081c3e24305708a81245b3008a81245b3060881da8124305082ca812405758a8145b3050871d1243057a81243b3d0508a812693057a81243ca0508a8123a30570868a82430768a824306768a829b3057a89a243057a8129b305708a8243e807a8243e806758a8243e80508a8a9243e80508a84b24305709a824e805708a82428307a82428306738a8240561ba8242830508a824283098508a87a24305754d24305608a81228307a812283067a81228302950854d123056d1d12436618d1d1243050849d1d124357d1d1228305712434ae057f73f12430575a1243057d1da81243671200d30561243f7d66d0d1243057c81243f7d57a81243f7d67124963f056ade143056ade1243057085ad1243075ad1243067122d43056122d24305708124330d07124330d06712430d0295758124330d05081a924330d05080912430d05749124330d0508c8124330d05086812430d0571228330d0577871230575871243050871a92430508187123057087a8123077a81230677d1d123057083b1243073b1243067,0xa81242b30508afe124305708a8124309808a812]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 580 1548 [0x100e300e6c0301135e023e821ffe80fe80fe1eca281fe82236fbaba0e23a2122be7308ee71e37e79e308ee78de19e7820e821e14e70e3118e70a0e393e12e01e11e3110bdf223e820bdf1127a21eca882235f110e23e7a5e4a9e3ba0ba00e7a00e4a009ee33e7a5e4a0dee3ba0ba00e7a00e4a05e30eba0ba00e7a01e4a7e3aa11020a0a00e4a0a7e30e211dada0e3a257f252f3a0e12e21e3a10d8f0e20d8f1127a221120eca882256f251f20e11e2d3a2dd25e4a8e33a3a0d020d00e4a009ee3ddea0ea020ea01e4a1e3aa11021100e4a8ade3277dada250f6eda7ffe1da24dfdada2722dada248fca6eda70fe77ca277ca7efe7efeca24ff6eca7dfe1ca24cfcaca2722caca247f7efe7efedd4a4a21e4a22e4a00eaea004a246f0ba0ba0ba0e0da70fe4a014a4adddba4a6ea0eaea5e0ea0ea3300332e0304a06c0e03dda70fe4a074a4ad3d220e30033004a4a33e00b223e34e0dd227efe7efe9ad3e31e03e30e2332332233221e4a020e3205aa10ba3d91ba91a7b00aa10119ebbb064a00300330033204a4a3e03021a1a220eda7cfe0e21a1a121a24e1a0dbf225a5a20dbf281fe22eca6bfe0e21e5a125a22d80fe2334a330e21e4a007e3243f241fdada3a3a7cfe23ff227a223df0e123cf277ffe239f73a111a0e21124c3e05fe105fe05fe4c4c242f240fcaca886bfe23ef221e4c211277dfe238f78115a0e2112,0x4aea0a0a4a2b4a3eea0a4ad027dfdd4a4ad9b4a4a300e4a2e355aa11aa21120e4a0a0e08e30e530736c32233411221137324bf3d00111e30fa773724af22030e233249fdd000e3dada223eda44da20eda2278f2dada70e22eda0ddf2caca0ddf220e73eca244ca20eca2277f0e2727229a300d9a00e30e0dd5eaea0eaea551e033551e09a000a0a3e022330331e239a9ad9a000e33ada0e3a275f85feda773a3a70e3a4482e3a773a3a0e8ca0e8274f89feca0baf880e40e8445a5a44000e4b3a0baf44dd0ea0ea3e6b0e362e30a0a330e0a3dd0ea1b040770e1b00a0a1b0e00a0a271fda3e3a267f264f1e3a82e3a88270fca0e829fe1e8266f29fe0e8263f885a5ad3a3afed3afe3a4e33a3a3afe3afe526cf5268f501ee30b0b3afe0b3a0bd0bd1e35d0b51e3d262f3a29fed9d4a9dd265f261fdd0e4f0e4f0d1e6b7e3d3a2dfed2dfe3a5e4a8e33a3a2dfe2dfe5d5d51e4a07ee30e1a1e2248f25ff1a223ff1e20e1a29fe22e5a25a229fe2259f2e2247f25ef5a223ef0e2d3246f25dfd1a2d2dfe1a1a2dfe2dfe9a29ad26060606060600fee31e94e1ffe1eca81e1ffe4b4bbaca825cfba80e1ffe2828281fe82259f0e82821ffeae7a2e2daa1012d61d11e2003380fe80fe332e03322d0e6f24e33e2258f3300337a7aaa11aa0e4a1e22e4a8a08a090904ad0eba00ba0ba1e0ba1102eba0ba03114e0223001e30e0aa1,0xddc1e4b3e0ba1102eba0ba09116e028ffda3a2228df11217a241f128efca282228cf1127a1240f1dd639fe26af6eaeaaa11aaba11ba661eea2b39fe3eea690622eaea0550e0aa01163e08a8a00dd006622aa11aa01130eea0a98a8a908a8a008a8a026908afa1130a24ef5d85fe424df3a227ffe4289fe4b4424cf8227dfe42eaba79b3a2289f11228af282ba1288f112d31ba30287f8a1e22e6b000e6b61e08a8a00ddd9b4a01e4a66aa11aa21120e4a398a8a908a8a008a8a0eb2286f3a2285f25cf1bb82284f4a626d308afe11325bf1dd06603360606060606068a8a3e0334e68a68a282fda3a227ff283f2281fca82ba127efdba131ba3dd280fea0e4a6eaeaaa114aba110e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 817 [0x571812830985718a6d12830571817a28305712592830571812592830508181228307b50861d122830573c1228305712283d90571812283d905082a12283057182a2283057187c228305718124283060818124bb30508381812405738181243050818142830985081817a4305712459283050812428307b508124283d905082a24283057124285b3060881d124283050812428c5d305082c12428057381245b05717a45b3057db24283057081892283071892283067f9189228305081892283029508f0d1228305712283d5d0571812283057490812428300849124283060849381240574938124305084912283b80508124283b3d050812433d30574912433d305081269283057491269283050808c8124283008c8124283060838c812405738c812430508c812283b8050850dc8124283008c812428306c08124283ca0508f5d1243057f5dc81243050849c824283050808681242830086812428306086838124057496824283050853d1242830508c3d1242830508087242830772428306738724056787228305777a24305718722830570839122830739122830673912283029508a9d1228305740d1228305708a8124302908a8124302960855e12430571cde24305708a812430e908a812430e96080c12430570c12430e9508a812411d3050882da824305713fe2430575808a8124300858a812430608a81243f8d0508,0xf91812283050818122830295086b181228305081812bb2830508381812280571812e2d2805758181283]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 657 1469 [0xad0e1daa1e90add0a233d03e3668a08a003992a8f4e940e10e32bcf6ad373437323dd33770e3d6e5330e53d7d32bbf72b4f225a722baf721a2b3f22dd660e5f0e5f9a35fe1e33c1a2b8f0e3b2b7f1a3e35665935fe0e9ad9a11fe0c3b9a11fe2b6f9a9a772b1f9a706a1cfe009a2b5f2b2fd42aef005ad71a2adf0032b1f37d753ddd233d66001e9aa11aa1e90add0a00113d308a8a01e9dd903119d73921fe73adada227222fe78caca22dd0c0c26fe0e32a0e32e9a3b9a1a9a0ffe9a11fe1e31e2a9a9a99d73d39ad7d3556d71aabd0398feda1e6a3a3a6a3a3a1a97fe6a3a10e3a1a5a6e1a5a5a96feca0e5a0c3f820fe0eca885a94fe1efe8d0c3f0e5a10e85ad1a36fed36fe1a1e390fe2e32a36fe2a1a2a52a52a8ffece3992e2a36fe2a1a2ad2ad2ad1e31e2a1e96ad55d4a2e51e3551e4a1e535dd5335565637fe31e2a6364e32e96add4a1e564a0e5d551e3d54a4a1e50e350e1a1e23a10e3a1e21e1a22e820e81e2810e80e2300a220e30e0300d132e0220e3220300a32e0fa7727250ffa7727a7724fffafa0e4a260faa11aa011307a7a3911908a8a009902233aa1124e4a20e3008a8a221e321e3294f293f7a1dd23e4a2e355aaaad0e1daa4e4a0a0e20e308a8a02e32419109662e20eaea601eea0552e08a08a0e2eaaa112e21eea60eea08a8a0e0eaea668a08a02243fbaba1ba12ba1242fbaba1ba17baba3,0x52251e200d152e0d1e06ad2a2a03e2a0202a00a2a6e0dd2201e2a16fed2a4a4a16fe16fe04a04a00a0a1e04a4a2a0e00a2a2f2f2a223302a3003033002202a2a0fcf32e06ad550d0def550d506a00d0d501e36ad3302a2a00e30d02a2a32e012eff2eef41adfe81efe15a5a22e2f5adaa102ebf0122e6f10106ad533552eaf1e58ffe332e6a52e8f52e5f2e52e1f353e350b0b5d9a530e4a9a52e3f9a2e0f9000a00a0a04a8ad1dd0a368a22dff6ad110a0300337fe331e6a02e4f300e30e00e36a42d41aabd332263344fe6a31121dd7631d50a51cd4a54a54a4a6addd1e533531e5d1e50fdf5d33592ddf2dcf2dbf5b1ba2daf45a15acc02fe12d6f5a2d4fd2d9f0a12d5f255135d1aab2d8f0a313220336ad616aa616ba51b0e58e64a60a2a2a6608fe1e2a4a66ad6a6a61a6d6d530e52e60e31e62d3f61e36d2a2a6608fe2e2a66ad6a6d1e63160a0a2e31e6336ad616aa61626d2a660a0a1e54e6993a3a13a23a3a2cef3a3a6a2e3a84e3a43fe43fe1e81843fe82d1f21e82cdf8802fe843fe43fe880e23a43fe23d32d0f22d0e8f22d1e3000e33e2d330033dd223e31e00a2e36a02fe3302a2a0301e3202a2a8a34e0332ccf72c8f3a6a722cbf782c7f81dfedd6699a9a35fe339a9a926fe1a3b3b1a2e35a5fe52bdf35665935fed9a9a0ffe26fe39a779a0ffe2c9f9a3a4fe2c4f9a9a174a52c2f52c4f57d735ddaaa,0x2a16fe226a02fe06202a02ad0302f0ad30cf6301f1600dd6a02fe6060e206ad6a6ad552e2a8ffe2a2a300f5aefe3e52a55e2a6ad2a2a53e2a5332fff50a551e2a0e3533dd0e5021e02f7f8a54e0604a551e03300dd00616fe16fe1e2a8e6d222a2a8a68a0e62f5f666ad2e65562e50e36ad3306603037fe33e03d6a1e2dd2dd2e2dd2202032020e044fe2006a6a02fe006012f0f6a060212f3f225]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 812 [0x950878122830571228316d0579912830569912283057088812283078812283067122830b0571d82830561d822830570812283b80712283b8067dad122830571228382e0576b12283b8050812bb283b80508381228b8057197d2283057c4d12283057124283b80608124bb3b8050838124b8057081b1242830081b1242830608381b1240571c9d2430571211d2830575808124283008581242830608583812405758381243050858127928305085888122830508581b142830508124283f8d05081249fe3057122b283057b0d12428305080812428309808124283098608ea12428057124f9d3057124bb39857381240985701d1228305778122830985081279283098508081a9242830081a9242830608381a924057381a92430508881a9228305081a9428309850812428338d0508aed1242830508080912428300809124283060809f9124280508093812405709127928305080988122805708124283aa008124283aa060862d124283050812428395d05081247ed305738124aa0577812283aa05081279283aa050841d122830575814283aa050808a6d124283008a6d124283060838a6d1240570817a2430717a243067f917a243050817a2430295085817a4305717a430985707d124305712430dd0570817a2428300817a2428306086b17a243050817a24bb305083817a2405717a24e2d057081812283071812283067,0x124bb3e957381240e9573812430e9508d0d24283057081279283071279283067127928302]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 786 1633 [0x6a3a44b336f4b0fe488b8fe4dfe82a7ba1b0ab7fe6dd52a55baba554e2a52a52a52a0e52a36e2a8a0e2a1b003dd447552e2ad1b2a2b52a0a4e2a552a3a13a330f32ef76a3a332f331f7ba81832ff32df7326f8d32cf0aba55135d1aab616232bf0a236dd616aa61626b06691e2a0666b325f0e66b98a96b8a98a6b6bdd63b61a6d6d6566364a324f4e64a4a93e2a69a66d21dd3d6ad2a1e56651e6252a2a8a552e65660add0a5323f40e6a07fe3a6a4ba322f488305fab823fedd535656362e30e656565656366aefe3be2a9a6321f31ff6a6a21127f5fe31af716a6a11a1a97fe267f0e1a11a1ab3e07fe107fe07fe1eab320f31efadfe2d6f1eab21127b8fe319f712cc15a5aabab94fe266f0e5a15a12a27b7fe707feab0606702a61107a1dd21e0318f0e50e0abab61e500990099ab6dd551e2a52e622a2a623e6265f8a8addd2a52a03e2a02a02a02a02a02a00a02a0e00a990add616aa6162001c666bd4e66b8a98a6b6b315f313f0e6a123a97fe317f316f314f312f88304f12894fed6610060661d07feab601e6060dd52a52a32a2a52a52a52a55e39e2add355652a2a636656565652a2a60a5e33e96a6a30afb4fe0ccf0ccf6a10e6aeb303f21e6a2f9f11e6a3a6a20e6a02fe2e6a02fe02fe310f30ef30df30bf69feb1fe0d0f0d0f305f11304f02fe02fe1efebb02fe02fe224dfe2f8f123fe1128822f6f2f1f2,0xa1cfe2276ad6a0b6a6ad0e9a09fe4a1e2a0e9a4a9a4a2e30e9add2a0e4a00200e2a1e04a4a0e0223303322033276f32e07367fca28ca83feca80ecad477557356ad54a54a54a54a5332e52a4a2a2a2e31e4a9e39a9a312365f72363f6a6a13a6a341f12364f72342f362f8818361fdd359f3e626cf3c1a60e3b66563366360f5be2a9a6dd222a2a358f6616aa69902a2a60a8a068a2e626bf98a98a6ad6626d2a0e6222a568a8a0e54e60e5635ff71321f30afba6a6a13a6a1ba35ef7b5fe1320f69feba8818356fdd359f4e51c1f5d51a3b3b56530e5355f2e5352f9a9a5d9a9a55324f159a5357f9a3354fba9a9a1d0346f4b54b04b33dd0ad8a533af5ba57d0a354b4b5117e4bbe5091916ad15dd0e533d50116e5dc0e50d715ef03351fcb3a1134ff17a34df76a3ac2fe131ffb4fe350f5b81134ef17a34cf7349f8c1fe68fe131efb1fedd2a12aaa2a12aba347f344f2a2b7e2a26af2a0a1e2a34af1e2add616aa6069634af2a660a0a60668a1e62ecf3e6269f0efe0e67a7a552a2a51e2a0e6262ebf4e62a3b2a1add0e52a2a31e2a33bf2a2eaf5e2a268f2a2ad1e2ad3e2a6adaaaa18e6352a2a8a552e6566dd7cd12dd4a15d340f71210e2d1233ff7268fed1210e2dd5533bf53c1a50e3b5567e5338f9a55d5d9a50c3b9a5339f9a01011043a53fe43003d12d0ad122313fad0a53d4015bf35337f49bfe43a3af5fe,0x6a57a7a3320e366992e6ad330e5333e53e3385f52e39a55d53d559a353384f9a11db36ad0e13dd0e31e03d9920e3a23a3a37ff3a22c2fe37df3a379f0e3a1e23ad3a3a0a5f22c7fe122e8d0a5f1e237ef82b5fe237cf2378f0e820e80e2d7c37bf0e23e30e2337c7c1323000e233dd1e23372e3003e3d3a2d56fe3a3a56fe56fe4a24ad4a0bee33a3a56fe56fe020c5fe04a0d05e3dd333a56fe56fe020c5fe04a0327f06e32200d3e340e3a443a9bfecb42e3a23a6a0e3a375f370f2e3a86e3a53fe53fe442e85b5b8b0fe5b4853fe53fe1e853fe8376f28825b0e8374f36ff0e81e2d0f0f0e2331e7c20e3722e302333f7c0e22e3d3ac3fedc3fe3a5e16febe33ac3fec3fe0d0d00e16fe00a04ee3d1e3dd0e2a02a02a02a00e2a0302e3202a2a0a302e33e00e3223a3a70e6a71e6a76a6a369f41e6a2dada5b0e6a776a6a1cfe1cfe2285b1cfe1cfe4436df436cfca20e5bca36bf5b5b4dfe368f441cfe1cfeca2ca2caca0e21e52e27c27522001e202e22e4a23e0b4ad200e24a4a2d7736af4a5d26]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 794 [0x4d1242830508124fbd0561243fbd057171e43056171e2430576b1243666b081242830086b124283676b12428306081242837ee05086b12692830508eee124056124bb3661243d3e057313f124305708124bb283008124bb28367124bb283060809e124bb283008124bb28306ee08124283d3e05086b124bb3050808381240638124066381246bd057b1d381240573812405ed5731d3812405740d38124057381249b05738103d24057b9d3812405738128cd405707d38124057083812430738124306738f91240573812402957b1d381243050831d3812430508103d2430570838124280738124280676b3812405738124bb057b1d3812428050831d3812428050840d381228057083812428300838124283060838f912428050838124280295086b381243050838124bb30508b1d124283050831d12428305080812439ad0712439ad06716fd24305708124e2d2807124e2d28067124e2dbb0573812405608781228307781228306778122830295086b7812283576b781228305087812bb283573878122805738781228305087812e2d28057781260d283077812283080d7122838a05778122838a050812693056781269305714a22830575a12283057785a228305778f1d22830577812428306086b7812435738781240573878124305081242838a05081246930575a242830571242830e960888d12428305081243a3057,0x124c0e283050891d1228305791d122830295081264d283029508]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 906 1892 [0xa20bfe7fa35560afefa1aab7031a1123c1acb3a3a11a13a6f1e3a5a1e1a11a1a1ed4fe811887a283b83bd4fe0e81883a5fd4fed4fe1e8dd06060636606060608a068a5e32e98a1a41afa3c1acb6a1e3a6a41a1a313f6a3e3a1a5a6e1a1ed2fe5a445a5a3a4ffa5a3b5a5bd2fe839df0e85b5b45a5a312f30bf8d2fed2fe2e85afafad0e9ffa41afa0e76efa0a1e350efa660a50a53e93c1e3b1a5e33b3b2a1a2a52a500ee32e93b3b2a1a2ad2ad1e31e2a1e923e6a226a6a39cf11e6a396f3e26a381f6a6acbfe20caf223a1f223a0f39df2c1fecbfe0e220fe2382fcbfe1e239bf11dfe0e2395f2e24a11e32e5322336ad3239ff710e3223235e236ad6a6ad2e590fe335535a5fe3e530e57c7cd57c4a5399fa4fe4ffe06ad71e37c335533755337c7c55353322e52251e2398f42e6a555e23e526a1e2397f12e52e2dd3e2774ffedd7c1e51e24a4add277392f391f09ee707ee1303030305e11e34122e1331e72e100330dd55200329f50300d2e52e0220e30033003300d27bf32e0222e5255355d1e533222e53e2d0e50e212390f78220fe3a15a5a238df5a3345e10e3110e36ad5332e590fe33553c6a53b3b6a5534e538cf353e355d9a534a0c3b9a538ef9a38bf922770575fad4a54a54a08ee736e16e36ad22dd1e5335e5d3359225a7a77a389f725a386f387f75733db237a7a515aa1e3dbdb50a5335038a08a004e3,0xadd9a9add9a9a09fe59a9ad4e59a9a609fe9a9a91e9ad5560e9a1e6dd35df6626df2a2a661a3b3b6d6d63366d56e2a6dd9a3b9a1a9ad9ad1e0b633ef0b0e60b0b5e9a0e69add52a552ad554e2a52a52a52a0e52a33e2a663c6f0c3c1f0c0c3a6a0c0c337f32ef0c0c21fe1a0cdada21121a1a0c20c0c3baf11f5fe0c1a0c0c3b5e0c13bcb0e3b5b3c5f5b3c0f5b3b3b5b883fe5b5b336f32df5b3b3b5a22fe5a5bcaca1e3b27725a5a725b73b9f11b8fe75a5a7dd2a2a4a4a3c1ad0e3bd1a9a9a35535665d9911fe9a119a3b8fb7fe910bfe1190afe1a3b3b1add9a9ad54a53d4a2a52a52a2a9a0ffe9ad4a4a7a7a9a0bfe9a20afe29a9a22a2a3a9f3dd2a29a9a0c3b3a7f1ddd9a52a2a00e9a002aaaaa00e1007a200e1000a00e900e0a002b0e01e9a0e090a0e090a1a3b7f1a3b3f6a0e3a323f1a1a315f6a3a98fe2e3a1a0ecb6a3a5a6e1a1e3b83b6f3b5f883b2f3b1f83b83a0f0e8322f88314f30df83b3b96fe3e80e5b3aef8d0b7fd0b7fd39ff0e36630cf3e399a9a3adf31a3b3b1a1e35a5fe5d356651e90afe9a9a0bfed0b1fd0b1fd3c1ad0e3bd1a5e30e65655e30e9a0bfe9a0afe2a0f73abf355629fffa1a3b3acf536ad6a6ad55329ef2e0b509fe1e535333a3acb3a6ada723a3aaf3a8f885b836bfca7284a1a3bd990afe530a990bfe9d534a90ad336af9a139a0bfed9aa4fe29a9a1d0c3b9a0afed0e9a219,0x7a85afe83f7f885afe3b5f73a1f8221dfe52573a9f735d333b4f732309ee19e99e11e31e11e92e0efe7a0efe0efa20e0efe8fa8367f80e7a21e0efe4b4bbafa0eba282effba85a25a25a25a2e25a25a25a25a27a7aaa11aa9112e251512a2a101091910eba1e0ba5500ba11094eba0ba1e50e019911a1a3b3ffa10e25a5a1e0efe83b2f3a8f883a4ffa81a1a185afe0efe8836cf1e2ba88316f30ef80efe0efe2e8225afe5a3b1ffa1a11e21a1a3b0ffa40e22e5a3afffa1a10e2313fa3a7ffa53d419229926a3a6a3a365f35ff34df340f3a6a6a3a1a2ccf1a2bbf98fe3a3a1a271f3a1a1c3f1a16bf3f5f3f0f3e6f3e4fcb6a6a3a3daf3d2f3cdf3c9fcb1a1a21fe3b00ee3c1a3c3c3e3b8390f8389f81e3b364f35ef34cf33ff82eef2daf83e3b5a2cbf5a2baf96fe885a270f85a1c2f5a16af1e3b3f4f3eff3e5f3e3f5b3def3ddf83d9f3d1f3ccf3c8f5b5a5a22fedd3c1a2a0e3b2a2a0afe2a2a09fe0b0bd0b0b2a2ad2a2ad3e2a09fe2a2a92e0b3eef4e2add2a2a2a0f26ffd9a9ad7fe1a3b3b1a9a9a33d5d5d3d5d6d6d53bdf990ffe0afed7fe9a3b9a1add9a0bfe1e0b1e2a5e0b1e9a3e2f9add2a2a29ff26ef9ad7fed9a3d3f3c7f3c1ad0e3bd1a9a9a355356653c2f9911fe0bfed6ad5330e529ef6e0b50b50b50b4e50e4a336ad6a6a9a1a9ad9ad539a32e2a1e30e09fe9a1e32e9a33dd2a0e53c1a9a0e3b9a9,0x3abffa31036ad157c0e54a4a30e7c10e51e0550113bff31133bef53bdf7d032e7a1a1a9ad9a0e7a9a9e36561a7a7a622a2a69a1e303ee97a7a1a119a0e7a9a1a9ad9a0e7a9a6e34e2a69a5e92e7a1a1a9ad1a0e7a29e36060606060601e303ee97a7a6060606060601e3606068a8a00a060a0e38a6e98ace789e17e71e80bee16a6a3b7f76a5a226a1ed8fe83b6f3aaf88778d8fe8836df88188317f310f8d8fed8fe4e81a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 820 [0x87136d4305080839124302908391243029608f62f12430573912438a05083912430e960888d3912430508391243b80608e03f12430575808391243008583912430608391243f8d0508073f12430570839124309808391243098608ea39124057062f124305739124338d0508080939124300809391243060809f939124050808391243aa008391243aa060862d39124305085839143aa0508d52f1243057391812430608391814309850839124307b508391243d90508391245b3060881d39124305082c39124057391243b3d0508391243ca05080839724307397243067397230e957391b72430508397243098508391872305708397123073971230673971230295084939723057683972305712436fe05710e14305610e12430573912431fe0508391269305739d0d243057a9d712305712430bd0571dee2430573912430bd050839123a3057395a2430570840d12430740d124306740d712305740d129b3057132e24305739129b305708124357d07124357d06758124357d05081a924357d05081d1e2430570912457d057081d9d243071d9d243067f91d9d24305081d9d2430295081243f2e05739124443f05739db24305739124383d0508392a24305708f9124283008f91242830608f9124283ebd008f9124283029d081240be2830508ded12428305080812428302908124283029608f912428029508124c0e3057,0x1c1243042d5080871236d4300871236d4306087871236d30508afd71243050871260e430508c6d71240575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1021 1302 [0xa0a0e25e38a08a05e32e7a3a3afad3a0e7aba0dee3ba0ba02eba0ba05e30eba0ba02eba0ba07e3ba0ba01eba0a0ba0a7e37030072230e0303033003003030330033e0332290031331300330e03133922030303001e300300406f1e027bf307a7aaa11aa30a0a0e20e5353558a08a0e09090e0d295f0eba00ba0baba0ba02eba0ba1e58e03030e0295f2230e031e00e32e03322900331e0332e03390e6a1e2116a3a0e6a405f111e21e6a1dafe288dafe2ca0e2dafe112e2825b2404f112e2030303001e32032e0276f30220e9a1e201e32e0dd55202b2b55aa11021108a335e56e0220e30e030e01e32e0333a13a23ad9fe3e3a13a3a403f401fd9fe7e3a86e3a1ed5fe811887a28810fe3e8188402f400f10fed5fed5fe7e8100ba3313ad5fe1330dd02b02b1c1c33aa11021100e1c02e301e34e02e3ddbaba2b2b02b2b2e04a0e02b2b1e02b1e03a3a2113a73a3fff1e3a128e3a83e3a13a3a88d6fe1187a280e182783fef1e8122d6fed6fe1e8221212273ad6fe32732b0fa1137a1ddaa11aa21125e38a08a0e05e32202b50e0aa11221100e2b064e01e230033030303030300e35e08a8a0e02a2a30e02a6b1e291e0334e03393c6f77270e25b723c5f72cb7270e23c4f7ab7270e23c3f71a7270e23acf752353c2f7d353a73afa3c1f76a3a878fa77a3c0f73fcf8c7fe7fa9721efaaa116efa91efa01512a2a10109191,0xec9c0606611061417fdaeb3a3a1a5c1aec1a1a1d419f418f416fcabb885a7b5ad19c5a5a415f4a323d0ddaa1ba13dc91ba9d1a7b229aa1210119ddd4a414f664a4a2e6aaaa60e166ba114a4ace2a0a6d05aa103993a11281127a12200aa1107a0a0a337a7a554e0323227c7c82c4fe8112814a5703300eca5b25b5b885b2202b50e0aa11223300e2b064e00e23a3a17a10e288170374b4b00aa115e4b554e0413fd9fe3a1127a122412f10fe2811217a22dd40cf6639feaa11aaba11ba661e2b9b39fe1e2b2250e0aa11031100e2b064e030304401f23a424400f28422b1b72b3a112411f28112d0331001e250e0aa11221100e1c064e0ddfe2802fe815a1124adcfe238a6226a409f3030e04a4a2a0a0a000a2a410f240ff10fe82811281d03316ad52b2e1b1151b115661e2b4a4a3e2b408f70373770073a6a3a6a6a0e3a6a1e3a6a264f3a3a86e3a3bfe3bfe8c4fecacaddfe8d3bfe3eca1e840fe263f880e6ad0e4a0e533532e5355333a3bfe35262f53d4a53dcfe355cfe261f6ad0d4a0336a6a0d4a4a0e300331e032e00e21a1a21a1a0e23a3a0e225ff1a225e1a225a0e25a5a22e81e2880e225ef5a2033025df22000e31e0300333bfe3bfe300d003001e3221e920e039a0e09009a2290e092e07a7aaa11aa0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 816 [0x8497c82430508c812433d3050808687243076872430676878723057688872056586872430508687a92430508681872305753d6872430508c3d687243050840d6872305779a24305708687124300868712430608496872430508687c8243050853d712430508c3d712430508087243e8077243e806778723e8057587243e805087a9243e8050874b24305709724e805718723e805778714c230758714c243008714ca924300818714c2307712430ec726d71243077871230ac758712430ac0871a92430ac081871230ac71fc2439857181fc24305081243b62f0576ad12430570871fc24300871fc24306081871fc2305087762f1fc24300871fc2430353f086ad7124305081fc4c243071fc2430ac7f83f71243042d0871243042d562f080871243042d0871243042d608787123042d50871292f2430508187123042d5081fc243042d50876e14305676e12430570884d12430784d12430675884d1243050884d1a9243050884d09124057124344e561243513f56144d43056144d243057081243d3d071243d3d067581243d3d05081a9243d3d0508491243d3d0508c81243d3d0508081c1243071c1243067f91c124305081c1243029508581c1430571c1430985734e124305712438dd0570871c124300871c124306087871c12305085871c14305087a2f71243050878ed124305081c14c243071c12430ac71c1fc2430508,0x7c8123b80508750dc812430087c8124306c0871243ca05088c71243050]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1054 1684 [0x19ebbb6d0d0dfe14fe0e3419912e7a20e4a1a0e7a29e3de96060606060601e31e97a7a6060606060601e32e606068a8a00a060a1e32e98a38feda1a1a7a21a0e10eda3a3a1a439f435f1a0e11e1a5a1e1a11a1d1a1a11a1adefe834feca5a5addefe5a0e15a5a7a25a0e10eca885a437f434f5a0e11e5a52feaa1ba10ba3d91ba91adefeaa121010119ddd64a4a1e643afba1e4a5e60e8a62e7a24e4a9a9e36d61a7a7a629ad0e4a9a1e303ee9be19e39e11e303ee9d1addd1a4e4a9a9e36060606060601e303ee9dd6060606060601e3606060608a068a1e36e98a2116eda19efe1dada71ada1a1aca1eda1dada3cfe77ca277ca5a5a3cfe5ecaa0fe1ca5a75a75a5a0baba1ba13dda3cfe1010739a12b0f9a9ad3dda3cfe9a72c3f9a9ad42ff42dfdada3a3a1a1a211279efe429f73a1121a1a11a1a19c1eec1ecec9c9c42ef42cfcaca885a5a1e9c21127a0fe428f781125a5a15a5a12a4a27ec9c060670602a61107a1dd21e0427f8a8a00609a033e09900dd0064a4a1e2a335e622a2a61e8add4a2a02a9a0e0aa11021106030a0a0e00a990add616aa6162008a663d2e691e69a4e63a1aeb21a5c1a1a1ecd85abb25a7bd9c5a5a1332424f1e05423f41ff8a30e9413dcba1a7b03a3febbfe1d0e4ad69a9a33ecdec64a1e646d4a4a69a1e399aa7b6aa1e9d9c1a1ad64a4a330e6771a677d4a4a671e33e96ec9c01e6060,0xffdfe44b4b3d4b4b1afafe57fe31e4dd53355652a2a6471f31e2a6364e3990a0a2e69ddd4a66d2e6440e6770a0a02e6009a9a0e60add34ad633d304a00e4a3e3eaeadd0e304a4a0e3ea06fe06fe463f462f06fe4a3317ff444a4a424f306fe332e4adecfe06fed0e3d468f461f17ef423f413d94d9ecfe3460f1ada3fe4491d64a4aeb45ffeb64a0e644ef0e4a66bb0e3dd4a4a2e36a3d1a1acacad8dd2ecaddd85a5aca881e5a17df15fed5a0e15a5a44df44cf5a0e12eca885a422f110e5a45df0eda457fdada3a3a1e1a17cf449f448f1a0e12eda3a3a1a420f110e1a5a3e1a11a1032f1a1a1d03fe4a3317bf03fe31133d03fe1e4adebfe0e3d456f17afaa41ff13d91d91a7bebfe3aabbfe119dbbd60e4a0e6bb31133dd4a4a2e3d3d64a4a2a2a330e2a6451f67a7a67a2a2a0e621e611daa10012d21d14b4baa114b4e4a20e4a24e4a4e4b4a9290e20eba1e0ba0ba00ba11094eba0ba03110e019910e21a215a0dfe3ffe21a223efe14fe5a216ebbb0644ef2200e25a1a240dfe3ffe21a223efe14fe5a210544bf446f0ba33dc11ba93e4a66d30dfe0dfedd0dfe3e4a1e3daaaaa3fe0e0dfe0e15fedaa994a3399179f1e9d1ad14fe1a4a4a3366032f1ad1e14fe1a2e4a71e3d11bbfe3e906fe3a3a0dfe1a1a5a5a445f1a1a03fe88444f14fe5a5a23a3a20e1a5a1d1a5a288d125a5a06fe03fe411e31a7b900410101,0xda51fe009a4a2f42c2f005a49ff4f6fe1a0058fe149efd3d9485f47792c3f77430f05410133d99019041d94100dd33032daf8fe1edaf9feda773eda441a1ada2dada48df5dfedacbca0eda75eda24feca2cafbfe1ecafcfecad24fe0eca443eca445a5aca2caca48cf32feca5b224a4a224a4a3e2d4a2004a24a2524a200d3a59fed59fe3a2a59fe2a3a2afefe2afffe01df47e372e30a04ee32a2a59fe2a3a2a493f2a48ff48bf0e2a33fe2a309fe4e3d044b53d4b4bdda24fe030e45dd02a3e4a0020e0d4a00e4a04a048af1e04a2e0d40487f3dd2add4da24fe485f03d229a9a3309a09a30e09a220330e0279f9a033dd50bd9a50e2a59a9ad52a2a03e9a0e52a2a2e9a09a9a0a0a9a9a0a0a9a9a3a1a1a221a722cb7d85a5a22d75a5b225b347309ad3d9a3da24fe9ad0342a8f9a0413dd63fbf471a7b033fdf1ada5ffe3a1a2eda1a47af5efeda474f3a0e70e1a771e3a1a445a4e1a70e1a71a1a0e5acafafe8480f85a2eca5a479f477fca473f8dfafe0e5a0e40e5a441e85a44dd0e34a55476f4a33771e3dd1e34a4ad57fe3d5475]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := dS 835 [0x4ad124305774ad1243050808712430980871243098608ea712405701d712305701d7124305087871230985087127930985087d6d243057164e2430570871a924300871a924306088871a923050871a923b8050871a943098508c9e71a924300871a9243056e087124338d05087124f1e305085871a9430508aed712430508712133f4305080809712430080971243060809f97124050809787123050809887120575809714305080ae7124305085ae7124305080871243aa00871243aa060862d7124305087124395d0508787123aa050841d7123057587143aa05087a4d24305715cd2430570818712307187123067f918712305081871230295085818713057187130985771259305718712593050818712307b50861d71230573c71230577123d9057187123d9050872a12305721d18723057fa18723057771d1230571871d12305718771d1230508081871243008187124306081878712305081871230e9508581871430508187143098508712459305085dd7124305087124307b50861d7124305081871d124305080871245b300871245b3060881d7124305087124c5d305082c7124057787125b30508587145b305087db2430570871892307718923067f0d712305749087124300849712430608497123b8050871243b3d050871269305749712693050871e6d243050849f5d12430508087c812430087c812430608,0x5871248d305087122b305771242b30508587122b305087b0d12430508]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1188 1301 [0xe2d2e2d20223232e2470fd1e220bf2467f455f2442f2443f244fedebbb0060304ccfd0603024c8f1e2057fe00ecfeebfe550e200d1e0d0dd02a1e4a004a4a0e04a204a4e04a0dd2204ad2a1e4a4e2ad2a494fce2a4a2a002a0e02a4c7fea2202a0332202a2a1e01e38a036ad02a2a033d02a2a0e303e3d2a337fe038a30036ad0d6b06a453f6a6a0d0d334bff00d0e32f4fd033ddd60e4a0e6224a4a2e34bff1e4a00e303dd09eea00eaea3e00e35465f452f533d3a6a6a4bcf4baf6a6a27ff1d8ddfe1efed15a40fe27ef4ebbb0623600600e541527df334a3dcfe6aa1451f15cfe9bd1a7b2633d944fe41212119041dc290fd639d409f41e0fe119450f15411a7b28bf30e50e35594b4fdaeb1ae2fe285f1d4b6f4b5f4b3fcabb5ae6fed1284fdaa1ba13dc91ba9d1a7b2033aa1210119dd4b2f4a4b1f664a4a2e6aaaa60e166ba114a4ace2a0a62d4a32dc0d0e9feaa103dd232a2ad1e2a6361e3aaaa30e1332111e2a333e6320edaebdada3a3a8cfe2e3a113a3a111e3a88e3a0c6f84acf22ecabbcaca88b9fe1e8d0c6f1e81188111e822d0edf24a4a00334a3323e3221e4a001e321d3aedfe2b4f22d10e8eefe2b3f044a48fe2b2f348fe9487f408f47792b0f77432fdd33dd0034bfef0fe350e3554430e133211373431f30e0110e304134bfef2fe1a7b9005594101011901133f2fe9222c8f5a1d25a1a22d1122c7f,0xf3ab2fec9fe1a50af86fe508f111a7a142df11d515fca513f8b6febafed0fe5a509f93fed1507f115a7a142cf1dd511f50ef6640cf2e6aaaa60e166ba1169bae2a0a6dd2a0e6aaaa0e6111e6332a2a2e6569b55aa1559bdd4a3221d2dd4add32d21dd222e2a652e6aaaa0e61102e6dd616aa91692a2a60a38a8a398a8a998a98a0e2112d1d2bafed22d11221123abcfefffe0e40030ada51fe000e4dd2aa121210e01107b1d1a00d10110d341fa119054100410190413d51a7b03410bdfe5efe38fe445fe3a1a5dfe1a9efe41a1dbefe477fd434fe441fe85a32fe5aa0fe45a2a414a0e6476fd03200ddbffe0e2a440e4a770e2a4ad4e4a1e2a33fe2a2a4a4a0a4a0a4a4ad475f4152fe0a0500a9a413d914b9411a7b0090494edf3a1a4eaf4e7f111a1d4f2f4f0f4ecf85a4e9fd14e6f115adaa1ba13d91ba9d1a7b226aa121211932d2ddd4ebf60e4a0e61e4a1e6224a4a2e6569bd4e8faa14e5f8add222a2ad1e2a656e2a02e6dd4a4ad64a4a616aa6162ae4a698a98ac8fec9fedadaf9fe474f76fe87fe116a6a4dbf24d7f4d6f245fe4d1f3a3a26a26a4c4f4c1fbb1eebd1eebcffed0fecacafcfe473f6ffe95fedbbdbbbb1102fe1efebbbb2241fe4d0f8824cdf24caf4c3f4c0f2a4a2ebbb06202a02ad04dafdd0fdfe468f456f5521e04cff1e04c2f0604a1e03300dd0064a4a6e2a5e6d222a2a0e64c9f69bd09df1,0x5500dc13dd33dd00498f47bf005546bf459f11affe433f002e5410050311034157e4b0eba11aa3e4bba0a0113011019913dc46af458f1516fda514]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 := dS 814 [0x81243e8008181243e8060818124370d05085818143e805081814b43057124593e8050861d1243e80508124cad305718124cad305085be12430572a243e8057182a243e80508200d3e805612693e805708c81243e8008c81243e8060850dc81243e8008c81243e806c088c1243e805080868124e80768124e8067496824e805719a24e8057ba1243067ba1243071f82430671f82430708f971243008f9712430608f971243ebd008f971243029d087118d24305087ded1243050808712430290871243029608f9712402950891d712305791d71230295087106d2430508704d124305081393f24305708787123077871230677871230295087871260d307787123080d771238a0577871238a0508714a2305778714a23050878712b2e3050875a12305770c123057780c1230577870c12305080878712430087871243060878712460d30087871243080d08714a2430508780c1243050808712430e908712430e96087871230e95087172e24305081cde2430e9508087127930771279306799713056997123057c1d723056088871230788712306771230b05771d8305671d823057087123b8077123b8067dad7123057081b712430081b71243060871211d3057712411d30508782d2430577dd124305758087124300858712430608587871230508587127930508588871230508587123b80508581b7143050871243f8d0508,0x91234d4057580914e80570914b4e8057081]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1309 1538 [0x390e20eda2b2fe53df3a53af0e23a538f2e3a1e23a3a111e3a23ad3e3a0c0f2cacad0c0f220ecaa7fe253cf8539f2e28537f2e820e81188111e8d3a2d91fe25e4a5e34a4a03ee33a3a91fe91fe02092fe00e4a01e3d2e3dd3a91fe91fe02092fe00e4a003e318ff06e3204a4a1e3eafe0033d3a2d0dcf25e4a3a0dcf0dcf02050bf01e4a09ee34a4a5e3eafe1e3bdfedaf8feda1e3a18df0e73a3a0e43a3a2dada3a534f52ef6e3a73a3a82e3a75e3abefecafbfeca1e8e7fedbcfe0e80e7880e488bcfe8535f21eca8533f52df6e878722d0eef0e23e4a024f7f4a2e23320e377230e20e3d3a9dfed9dfe3a5e4a3a9dfe9dfe0d0d01e4a5e34a4a5e3d01ee3d2e3dd2a02a02a02a00e4a0204a4a0e03e318bf2e03e30a031e00e320eda45fedada21eda77fe18af77dada1e46adaca2eda70eda7dada51feca20eca41fecaca21eca72fe8dfed51fe0eca44caca1e45bca224a4a524a4a0e24a220e4a200e24a0e213a529f527f1a1a1525f11d504f2d121506f8528f526f5a5a1524f1dd222a2a51ff1e2a654e620e2a22e60e56aa12dd222a2a51ef1e2a654e620e2a02e6dd222a2a51df0e2aaaaa2a0e12a2a0991e2a0a38a8a398a8a98a998ac8fe84fe42ff11d3a51cfba1ba1a7fecffe8efed11ba42ef1851bfba1ba12050dfd0021510fbffefefe99fe44b00e4b3d0544b4aacfe4b4baa1dd8ad501f3acfe477baba9,0xeda3a3a1a426f1a41df0e1a11a1a564fca55efca544f8540fcaca536f852cfca852af522f517f503fca4fbf4f3fca84e3f4bdf4b7f4adf85a0dfe0dfe145ef3efecaddca0e15fe8dddd5a4aaf5a4a4f5a49df488f482f5aca15fe40ef82a3f88213f5a1c4f5a194f170f5a0e15fe559f0eca4e2f81a5a15fecaca881e5a193f3efe5a444f1eca885a425f5a41cf5a7b7b5a2a3f5a5a2272721dca2d772da2272727dca227272d71a22727209a3d5470ba7baba903d472a4f55df3afa111a1d55cfcacad1fa115a17a419dd4a4a554a4a114a4a52e4a1e04ad11301a7b9a0054101011903412a6ffafa1e4a2a2aaa11aa6e4a11001104a4a919125ffe78fe0e26a6a0e2558f554f0e254ef221e06fed53ef206fe03fe2ca22b6fe0e2480f75fe2d03fe280e220fe53ff03fe1e2557f553f0e254df24a0e247ff06fe06fe50e206fe45cf550e2556f03fe2551f0e2547f1e247ef5246df03fe225503fe1e2555f550f0e2546f2dd2e24a004faf4a2249cf4a24a4a210f192f4a4a771e4a7c4a2dd2548fdd2004eef300d0e047df00191f1e046ef45bf041af041bf552dd032200e2300300300d1e01e3103dd4a33190fdd1e4a001e320e4a33230e247cf52dd6e2d1e306fe03fe46cf45af5dd326a294f1d88220fed1123a293f25488fe8543f26a6a11a542f0dc05541010119354113dd3926a21d2c4fed12884191e041010119,0xddba0e1b589fea0a0a1b1b1e0a4a4a1b1b1e752fed1e70a0a475f01e0a4e00a0ad2e70a0add6d1b1b01e6001e605e0a1581f01fe474f57ff7579f1a1a6a575f1a1584f1580f00fe473f578f5a5a6efe574f5adaa135fc08a71fe32720d0fdfe577f0573fd13dd440a03003471f31e038b8b440a0a300e30e00e3d4247d9924d34d9470f57fe1a7d990d9ddaa11aa21121eea1e3dea009e303396ad02b1e3aa11021100e1c032e02e3dd3ea33d2eea1a1a773deaea33ea0e900300905ee73702ee3de41e71e37e434533d6e42e3433d43775a7271a2e71a77400497997793a3a21e1a221a11a273fe1e23e1a21e85a271e5a225a0e774fe21e7330e0730e0770e37337731e0add0b0b0a00a000a1e00a0e06001e601e62e0a565fda55ffda545f3a541f1eda3a52bf523f518f505fda4fcf4f4fda3a4bef4b8f3a1a4abf1a4a5f1a489f1ada1e3a1a1c5f1a171f3ffe11a14fe14fe1eda1e3a1ad1ad2e1a55af0eda4e4fdada3a3a1e1a195f1a5a1e1a3ffe1a445f1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 := dS 803 [0x9b30508124fdd9b3050878129b305712799b30571d0e24305718129b305718929b3057491249b30508c81249b3050808681249b3008681249b306086888129b0574968249b3050853d1249b30508c3d1249b305085ad129b305768122d430570819a2430719a2430678819a2405719aa9430571819a430577de19a2430719a24301be743d12435643d19a2435743d19a2430508124359d5619a24359d577ce124305712469d3057086819a2430086819a24306086843d12435768124359d57dc688812405081f6e430561f6e243057d2d124366124f53f3057d2d1243e867124370d661243d82f05722e124305708124370de8008124370de867124370de80608672f124370de8008124370de80f93f0822e1243e8050808781243e8008781243e80608d2d781243577812460d3e8008781243e8080d0812e7d430577812e7d43050814a243e805085a243e8057785a243e805081243982f057124370de957d0d243e805708c8d124307c8d1243067081234d43071234d4306770e1243057581234d4305081243ccd0571243ccde805081242b3e80508b0d243e8057b0d1243e805081a9234d4305080814b2430714b2430675814b430571248ae30570814b243e800814b243e8060814b24370d05085814b43e805081c72f243e805080809124e80709124e806758e091240570912470d0570912470de805080978124e80508,0x49682c0d43050853d12c0d430508c3d12c0d43050840d12c0d3057081249b3071249b30673ed124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1420 1673 [0x1e845a5a58ff58df18fe54fe54fe0e40e5a40e845a2771a2e71a1a71a71a5a75a271a1e740049799779125ffe59cf1a1a2598f1a8727480f3a59bf5a5a2597f5a3343e71e13e34247ff59af1a1a27596f1a1247ef1a599f882595f8ddaa11aa1e31e6c1e358cf6c8a08a07e3dd94b004b99047df4b4b9ddfafa00331e01a1a99fafa0a0a33570f90a0a23dd229be71e34e4774e30e47330e70e32e4737733e707330e04e70a0a990a0a3a6a2e3a116a3a6a3a70e3a116a3a3a770e3a81e3a13a3a10fe10fe0a1f0a1f1e81e0a1f278282870e8186efe8877882dada2111eda0e3a58bfda1594f16e3a83e3a13a3acaca0a2f7782771eca75a5a58afca8593f10e85a5a7272dd0ea4a4a1e3aa11021100e4a0a7e3589f0ba31ba3ae7153535e477582f47791917588f77599daffe5159d47bf1e707670e04e70a0a3399073a0a2f30131e4581f5e413a6a6a3a1a1a47af275f1a02ee415e4580f9e4186efe590f85a5a44479f274f5a5e4710e40e00a0a0e503e41e0a550993e06ad616aa6162608fe2a668a8a55331e53e62e38a62e31a4587f420e47458ff5a4586f420e47d48b606585f678a7707990a00a1e9474494438fe58bf2e4587f1e45efe85fe3e422e42be458ef458df34fe58af2e4586f3e4477f89fe3e422e425e466464a5e60e8a644d43eba44a4eba44667e40a0a77d648b6585f06670a2ba476f48bd606061,0xd41445abf4e45a9f4d4d2e47a45a3f5e47867fe5a0f8220e474fe48cf277f0e422e417dd50b0b50a50b0b0a0a3e0b59ff0b0b0a0b48bf1e0b0a0e0b0a7e0b662250a001e0a550e00e100111e052e00a0add50a1e05a2f100a032e048af52e0200e0a00a0e033e052e4045a8f405e41e5041e9a2e06e4104acac5acac09a9a55aaac05a7fac00e72e9a1e5001e9a2e0170e0172e40b50e0b57e4040409a02e9a09a2e0ae7a20441e2050e66fe55d400dac040e66fe1e5001e9a2e066fe66fe000e4dd200e4dd204ac440448b0a0117ee72e1d9e12e9a09a01e114ff10e49a54409a9a00e400e7007a41e9a1e50150f01e9a2e0170e0176ad59a9a0aaaa00e1007a200e1000a00e902b2b0e00a2e00a6ad515aa51522b2b558a9a5d2b8e58a59a0e5059a5521e473fe2217dd421e474fe2210b9a9a02e9a0e02209a9a09a00e9a09a1e03e200e70b0b2e7040e73e9a041e05e70e9a09a0010e0150f00772a2a551e2a0a2a2a1e7a6e429e36060606060601e303ee9446060606060601e3606068a8a08a068a1e36e98a8e789e17e71e809ee102ee735e13e31e75a71e82e40e71e5a70e845a777a5a0e754fe7a7a1e40e7a254fe4480e7a20e18fe2e40e7a2458ef0e18fe48584f485a25a21e7a225a25a25a25a25a25a27a7a515aa1e3db550a535333e54e35e4550041109904e41e50e0199122e75a5a1e54fe1a1a0e45a18fe,0xe3030e9a3d5b3fd2a3a42fe035b5f4e20305b2f32e06a76a26a3ccb6a6a76a22cb2e6a16a6a5c0f6a5bdf6a1a6a6a76a20e6a25b6e6a1e1afe2115c3f17a25c2fca3b5b3ddf0e5b1afe1afe225b85b5b22167fe15bff5bef5bcf1afe1afecaca1e5b2ca2ca2d553dcf57235d6a6a3dbf6a1afe14e23e54e20e7c21522001e201e2330e21e0b3d300e30e233dd52a02a02a02a2a02a02a02a00e2a0a0a02a0a0e2a090a90a6ad2a2a05e2a0e0200e2a08a2a6e0dd3300230e2a00330e00e37d55135306a1afe9a5b4fd9a9a00321fe3a5b9fda223a227222fe85b8fca22822dd0c0c72a2a9a0c0c5b7f332e2a9a9a1e32e2a9a9a3326fe7dd74a9a0ffe7d3552a11fe06a1afedd03220e31e239a3d9a35b1f02e3220e30033004a4a31e00b0b00b1e201e300d35e05acf2e45aaf47a45a4f5e413a6a6a3a22473fe48df278f0e42be41d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 := dS 786 [0x71242ae30578c50d1243078c124306c78cbc12430508bc125fd430508125fd43a30508491243a30508c81200d3057c812693057c81246930508681248a057685a24305768f1d24305725e1243057233f1243057582f12430571a2f12430576888d12405768b6d24305768d0d2430571243e92f0575fe1243057689914305768c1d2430576824f6d30571d2f1243057124043f30570868881240768881240676888120e9575868881240508681242b3050868b0d24305768a7d243057072f1243057992f124305768881a9240508086818124300868181243060868124d9057682a243057687c243057d2e1243057f0e1243057086818924300868189243060868b8d24305768293d43057592f12430571bfd243057686a1430574968882405768200d3056681200d30576812693057681246930508681243a30508124302e05733e14305633e1243057181243a8d0508491243a8d5733e681430574968243a8d571207e30561232d305612432d3057137d4305653d6888124050853d1243a8d5768124b3d057681207e3057681232d30576812432d3050868137d430579a2f1243057c812437bd5712400e30571e82f243057c3d68881240508c3d12437bd5768124ca0576812400e305080812c0d430712c0d430677812c0d30575812c0d4305081a92c0d4305081812c0d3057a0e1243057086812c0d430086812c0d430608,0x8c145b30575a2f124305712436f2f0573be124305]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1478 1760 [0x331e4a2e0770e36e70e37070e32e05e72e32e01e7d3e7007f0fe0e06e70d552e0778bfe9a0e30f0fe9a550355382fe9a33009a09a0037a7a50b50b00b50b0b559a51e0b58a08a09a09a09a9a1e7a424e0cfe2a5ac5454520cfe0cfe52a2a02a02a02a02e2a02a02a02a02a02a02e2a02a2e0442a02a02a02a02e2a02a02e2a02a02a0a0a02e2a02a0e00a990aaa108a020d027001203e720e70e07220b9a9a003e9a09a09a09a09a00e9a09a6e00e0b7224200e7224e7be19e39e107ee309ee7de18e70484f5501e109ee76e509550484f55009ee703ee18e70483f5501e1493f0ffe35cff5cef0a025f38bfe2700120775cdf2773e00e73703e7007487f0e07702e72e01e733e700730e05e72e32e01e7d3e7007492f0e06e705c5f552e077d3d730492f035505c5f55077d70e03e7007491f0e06e705c4f552e0773e25e10a330a1108a8a00993e011077117a7a515aa53521edb22db5008a08a0e09090e05e40447707a404e41e52e08a78a748ff11fe3a3dfe35cbf7382fe0e07d707077223300400e70e0485f0e020e0771e05b4f0077d3d3003030e020eda2111eda0e3a5c9f3a15c7f14e3a83e3a13a3a42fe820eca42fe7782771eca7225c8f885c6f18225a75a75e21e4a32003300ba3d31ba33a42fe033013dd02a4a03000e3204a4a301e3dd02a9a033aa11021100a060a7e33a1a7dada0e26a85a5bcaca0e25b,0xe155447790e190e71e32e42e72e3441e71e3441e732e70a000a300a0a1e13055000a0e10ade77a07a3770a00a07790a90aae7037a7a2e077220e30033004a4a32e0411221101e3005c1f35e0220e3001e3771e30a3201e30030a1e3223223320e32232230e2332233004a30e0aa11221104e35e022aa112e27e38a08a05e31e473af8fe1e3a49e3a5b9f5acf30fe773a3a3c3a21fe86e3a3dfe81e43dfe3dfe78fbfe1e84be85b8f5abf31fe77883b822fe4e40e70e32e4372e39a0e477330afefe0a5535e2f5e1f3d9ad9a0498f9a5505caf577d707700e0a000a300a0a0e70e00a0e10a7734e792e00e70e01e709e703552e0770e409a9a0401e9a09a07a0a0a02e9a09a1e00a7a000a990a3a3dfe44fffe4355f9fe2775e0f25dcf5c9f6a5aaf16a25daf2fcfe75dff25dbf5c8f5bef5a9f167fe25d9f2dd0a0a00a0a03e4d0e0494f4a0e00a0a9d1e0550e01e0a22332240770a000a30e00a3300554e00a00add0e300330e03002e31e0220ea00aa1122110ea0300e8a0335e0ddaa11021100a990a30a0a330a0a30a990ada25d8f3a5bdf3a25d6f227ca25d7f85bcf825d5f0e20e3001e30a0a0e30a0a1e32e00a1e3dd0e3003303001e32e0220e30e0aa11221104e35e0dd1e3aa11021104e32e03e3220e300330e030e01a11221102e34e07e43e30b735b7f326fe771e30e70a0a0e370a0a3e703ee4a8e704e4a04e7,0x1e4d2e42e5d5050a0a50a0e5334e41109902e41e50e019917e40e5353447070e08a78a76adaa11099011090a0d550e019914b4b515aa6e4b6e58a58a0e504a1f53e404001e47a404e403a6a6a0e04e402e11e01011e01e17a4eba0ba0ba0ba0e01e10013baba30131e08a8a008a8a08a0e08a0012e351131e1331e70e30e4102e1331e71e39e130e14bfe04102e1330e70f2fe0333e104bfe412e355322774a44277fa0e249cf4a0e2441e7a1e25525277223340030a000a30e00a0a20300552e00a00a2239a9a223e9a229a229a229a9a2e200aa11031106c0300e100d008a8a2e022aa11231130a990a311000a0a00a990a7731e73305e72e32e02e70e32e70e35e75e308a8a0ae74a4a443379771]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 := dS 803 [0xdc81243050849d12430570988c8124050841dc812430508f52f124305711b2f2430570818c8124300818c81243060818c8143985718c8143098508c812437b57c81243d9050812fd2430572cc812405772dc8243057dbc8243057c63f124305708c8189243008c81892430608c8124376d57c81243d5d050812b3e43057f2d243056f2d124356f2dc812435708c812435c7c812435c67f2d12430578850dc8124300850dc81243b800850dc8124398750dc812435c788c8124306c08c81243b806c08c81243986c7c812435c6c7c81b2d4356081243ca071243ca067f7e1243057da2f1243ca05081243caaad0508124cab80571ca2f24305709124ca057181243ca0508189243ca0508c8124cab80508c81243ca5c50850d1243ca071243ca06c708bc124307bc124306758bc12430508bc124309850818bc1230579dd1243057bcc8123b80508bcc8124398508bc50d124307bc124306c7bc1243ca0508c8124373e0508081243a3071243a30671243a3029508a2d1243057a2d1243a305081243aad05788123a3057123a3b80571243a30985081243a3aa05081d8d24305718123a305718923a3057d0d1243a30508a2dc812430508c81243aad050888c8123a30508c8123a3b80508c81243a39850850d1243a3071243a306c71243a3ca0508088c1243078c1243067888c12430508098c1430578c143aa057188c143057,0x14fe24305749dc812435708c81243987c812439867eac812405701]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1513 1602 [0xa615f0e8a9fe1182111eca0e8612f11815a5a1000eba31ba3dd4ad3614fe0fe8a8a36611f8add0d4a0331e0204a4a2e30dd0d4a4a33aa11061100e4a0a7e3da60ff04a4a60ef50610f0120eda7ad01e3a83a3a2111eda3a0e0aaaa5e3aaa3aa9fea9fe8288d1e058fe1182115a7860df70e011015a5a1fa3d7357760cfdad4a754a4ad1e7a6a60bf6a77a7a606f0e6a16a6a5fff6a5f7f1a6a6a0e27a4e6a2bfe7a0d5f7a1e2bfe0e81e7a760afa6fe72bfe2bfe2828605f603f0e7a602f19afe15fef5faf5f6f885a25a0e25353608f0a53dddbddbd1e582fedbaa77aa7a777a5577a7a708a8a079970e50a036ad511aa91195db5510109191dd4433fafa550a0a1e3fa353fa3d02e36ad223344350a00a1e50a5000a0a0033dddb58a8a36538a5fcf5f9f58a5d53dd0d0d55aa1107a1100a0d017a7a0e091916ad0d0e0f552e07a1e0d7a7a4e0dd00233d5002e30303035f4f5f2fdb5edf2773376a9cfe4a5f3f5f0f32003db6a5eff00db5ecf31005eef1e7a6ad6a77a7ad0e6a16a6a0e01a6a6a0e07a7a3e6a7a2e2bfe1e7a7dd72bfe2bfe7a7add0e7ad1010e0885a05a0e05353d753d2e415ebf1220e7a4e473a6a6a3a22ce1ba1ba4e415eafbaba1221e17ababa3e4ba789afeba8221e154b34b4b0ba0baba31e4540e00a0a00a003e40041e00a00a11fafa0e5100fb0e1fafa0a0add0e01100a0300321e0d12e0303,0x48bd061ff04a5f8f5e9f0addaa11091190a061ff0a3113311391911e4fb0eba3e41141eba4a55ba5e8fbaba09ee42e1990e40a1e31e191e191e1fb0e4102e1660e4035505e7f002e167e104ee40a35538e1213a5f7f3a262ef28213a85f6f8262df211310e01e13377331e148b4a061ef00a61df35f5fddaa1101e30a061ef03e31e01e308ee73de18e7232d31e11e75e32e10101010de91a11272d71e301101e9627f1a01623f1007061cf00e32e01e1991199112262af223e1211e7881e18870e812629f2277881e1d0e1d4e71e35e1332e131e71e35e15e30e70a1e39e13a5f3f7240403ad0da6a6adada61bfda6a73e4041e04044610f2e01e4110020d201e1485f0f210108d04d09cfe0761af60ff5eff2e1001011e010d107705eef17a7a000e10e810d1077881e11a119a5e36efb9a1e3de9ce7a1101190e71e276a3a6a3a7621f4e43e72201ee71e7a3e7277fafa8a6fe87620f4e477a3e72270efa54a3f5aa1157a0a0a337a7a3e50050e950fa37a4560cfd435edffafaddfafa3033fa44770efa3fa3fcfc004477004a2f2b5f9e400e400e104405e41e54e0190911e44a4a00fc0e40e07e41e041e0fc8a00fa7fa0d007fa7fa3d37d061bf61af00760ef5ecf77d73e4046a3a6a3a4dae4006e48e73efa89cfe87d7a71010077a3e700720eda7a619f616f3a0e2111eda0e3a613f111e3a183e3a13a3aa9fe820ec,0x11600602e198a8a9606060630e68a96610e698a98a0fb0fb007a1624f10e7a17a13e7a94e171c6fe11a12217a77619f7a10e7a3e17a1e118fe18fe77881e171c0fe15a12217a639f17a777a602f17a7a12112eba0e7aa7ba0e71eba618fba601fba1e15e7aa1617f5135e0fe311d1e10e71632f1e10221e1004e70a3553226e1fc48b4a550aba4ad1fbaa14a558a05d000ee40a35535e11e4113be40a1e31e11e3c6fe616f6a5ebf12126a630f2dc0fed615f5faf5eaf12129afe62ff2fcfc1e0fc0fcfc1e0fc0fcfc12e0dd71fe1aa1d614f5f9f1e20e044100e1077551e1fc0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 := dS 762 [0x96a1430576a143aa057186a1430576a145b3057a9e12430571243d4e05719d124305712467e30576a12ad43066a14303ad66a14324d0576a12ad243076a124303ad7081b2d43061b2d4306693e1a1b2d40571a1f13fb2d405712adb2d43061b2d4303ad61b2d4324d05793e1a1240576a1b2d43057491279436749991430574912430b57491d843057cc2f1243057491814398574912459357253f124305749f0d1243571693f243057491b2d435649f2d12435749081a12437491a124367496a143057081200d3061200d30663c2f1200d3061200d30fa2f666e1200d3057081200d43071200d43067781200d3057181200d305766e124305708126930612693066a1d126930571269314e057f5e12693057186e26930571a12693057a9d126930575a126930570812469307124693067a1d1243057a1d1246930508124314e0571279693057881269305712693b8057186e243057181269305718926930575a1246930508491a12693571200d693057f5e124305708a3e124307a3e1243067081253e43071253e43067493f12430577812435c6712b9e430573b2f124305712427e30571812427e30508d92f1243057145d243068ad12430690dc812436714be2430570888c8124300888c812430608c8124396d57c81d843057c8152d430571d7d243057c81d7d243050808c81243b8008c81243b80608fcec812430508]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1594 1742 [0xe130e73d553d130e11e32250e04400e70033070d034e00e200570f0550e04772203070d034e0de77e11a6a6a2edfe6a6a27e11e75e10e81e76e1abfe281e7be1815a25a2eefe21dfe26e4552e48bfe44a7f4ffe5e4554e4d0d1e4009901e50a3113517e756e73e5955048fe511d1131e4133e130e731e13d31e16e36e470a0a1e36e7373d030e13e37e736e70a1e57710100a0a3030331100ae402e17e02e1012e00e10d104e402e15e0ce430e14e31e53311e35e10e31d31ce4739e738e10e30e76e32e12e04103e105e4014e01e24e722e12e28e10e28e722e12e26e723e1773e25e11e723e70e25e724e10e2773e25e43e38e40a7e30e1211220e10e2772212649f22770e10e277dde78e10e74e31e71e35e7337708a8a01e3ae420e30e20e31e24e391e1338e40a113e3211221127863bf4e4171636f1821e127dd78dd8d11d20e1225a25a25a25a25a25a25a25a271122113a73a63af4e4171635f13a1a0e1221a21a71e3a1a11221e11a71ad1e3a1ad110e1a111e717a7788112e717a0e15a5a640f7a0e1d00ee70a1e32e12e33a606f2163ff123a63df2883a8605f2163ef12863cf2113441e133773311dd3e030e013fe40bcbc8b00300e71fe03300604f35e03e133e42e1330e40a1e33e1dd33638fdbaa11aa1e3dbdb501e308a8a05e3628f626f3da6a6adada621fda6ad727dca2a6fecaca620fca603fda625f5,0x21a20dee17a6e17a6e409ee10e7a15a25a25a25a21e12e40e644611466fb41e1b665af663e40a6110b13e9a19a12e9aaa19a2e1fb11e0b9a0cfe11e9a0a1121125e3ceaa0e1beaa05ee9be19e3be11e305ee99e44e35e46e92e40e64461146441e1b665af668e40a67e46d4660cfe461e344e97e460a1e32e98a127210e21e12281e21e711abfe81649f211221e11e030e07e41331164df34e01472e473370e37730e73377337441e031e03006e40330064cf35e09e472e301ee7308a8a01e33e400104410e01e40e00e121001e41e01e420e164bf51e017e4008e403308a8a7e040e340e1331e4332e13133ce401e134e04e31e15e3be19e905ee1919118e71331164af33e1919925e1210e2162af23e12788221e13e711655f811221629f21e11e033069e413311653f32e06618e73abe15e73a20e3a2be1d06ee1d9e78de19e7820e821e10fee45e3be433e41e3ce7304ee71e37e79e311331e40e1341e39e47113e3ce73a9e176e3a7e188fe3a1e1ae78053f789e786e1871e825a25a21e731e13113770e34122e1331e73e11e311334e40e38e47113e33e40e11e39e40a3e14e39e79e14e72edfe6a6a206ee19e76e1abfe2e707ee1655f5e72eefe21dfe21e16e4552e45d4f44a7f4ffe4e435544d0d1e4003307e751e72e574e5355048fe52e1012e04100e10064bf105e4014e01100ae4016e011d11330e11e324133,0x1e454000e4009e4044e0990e07e10e56631e60a0e60a0add330e0a030031a11021109a0d0118e38e1d4110cfe1e413e3d131e0a1e30e42a52a03e2a02a02a0a0a00e2a02a0e00a990a7e40e56634668a98a91e69a698a98a6ad0d0b01e3aa11021100a0d0a663e3baba616aa68a8a26d2a660a2a631e50e2a2e31e632e68a68a0e49a5e37a7a1a25fe2e41a0e31ade964622a2a69a1e31a25fe61a1e91e7a11a1a119a2119a9e3de96161a61622a2a69a1e31e97a7a41140440e25e34960600e6060665e41e33e41e93e4671e399116aa1e97e11e2a1e31e95e12a2a671e33e99e4de10e7a11a21a21a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 := dS 794 [0x306756d143056f0d124366f0d1243295758f0d124357124308e05714a243057d83f124305708f0d189243008f0d18924367f0d1892430608f0d189bc2f243008f0d1892430f92f08124376d660e2f124305718924376d67991430569912430570862e12430762e1243067081243d5d071243d5d067581814305718124593050808181894307181894306718143076d571818945930508181894307b508081818924300818189243060818f0d1243050818924593050808b8d124307b8d1243067b8d1243029508081293d43071293d43067f91293d4305081293d43029508ddd12430571a124329671a1243e967081a1243b80081a1243b80608581a124367ea1a12405701d1a1243050841d1a12430508c43f124305708181a1243008181a1243060858181a1430508181a1430985083c1a124305081a1243d9050808d12430571808d124305082c1a1240571adb243057fd2f124305708124324d07124324d067ad2f124305718d2f24305718124324d050812ad24324d07124324d03ad70847d12430747d12430675847d1243050847d12430985084cd124305708124a5d307124a5d3067124a5d302950812439ae05712a5d3b8057124a5d3098508124a5d3aa0508086a143066a1430666a143029576a1430e9576a143b8057a9e6a1430576a143d4e05719d6a1430576a1467e3057086a1243076a12430676a14309857,0x7818924306083e2f124305718922b30570818945b30718945b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1636 1529 [0x133e135e4339e460a8e34e13e71a76a3a6a3a3a2e43e71a1a02ee73efa8d1fe882e43e75a5afafa339a3aa119a20a0a9a5e39a00a0a9a0a9a9a1e30e49a50e9a55aaaa00e1007a200e0a000a991e52e090a0e090a8a09a0d07d3e44e3ae474e9be74e30e2a19a74e920eda3a3a2111eda0e3a670f112e3a83e3a1d3fe7acacad3fe822eca673f7a1e8d3fe1187a28112eca82266ff1182112d00eba31ba3d4ad38afe8a8a366ef8add0d4a4a1e3aa11021100e4a0a7e36a113a6a3a6a3a6a3a3a6a0e3a6a14e3a86e3a08df118211278d1fe808df828866cf0e8cafe185a25a25a5a5353536adaa11aa0112339a0e38a08a03e36ad223343770a1e30a0e30a0a1e3d0b58a8a3534afe8a58a8a3ba11baba11ba43a66af3aba11ba3a23a20e3a23e4bba4ba668fba3a11ba27ace05afbaba125fe7a5e4225fe448244248669f85a25a2e25a25a25a25a21e25fe3e4bba48667fba825a5a24e10e7a117a7a5113611061107a19e41310e34461106110dd41142442331e40e2a0e32a02a00e2a02a02a2a4b4bba2a52a0e03e2a02a02a02a00e2a02a4e0baba616464620e56631e642e69a6dd0e04afe0b036631a11021109a0d0663e3baba6161a61626d2a660cfe1e2a63e3ccfe6350e2a1e6335e41663f13a3a1124e473a6a6a3a22be1be41662f1881127e4ba78cafeba8221e15e4d44660cfe1e456635e60e46464afe68a8a,0x71e81e1ce70a1e36e10e82e187a180e40e862fe14e81e7a115e4a0dee3411021100e4a05e3be47e38e40a7e3443a3a2e43a4401fe43a21a1a24e413e4880e487a283e40e800fe4825a5a24115eda6e4da21adada2cef2e416e4caca443eca6e4ca25acaca2cdf110010110a0a10e00e0a131e10e316aaa10010010e41e3a0e6a2e182e3a0c8f88162fe1842e84e1d4e415e38a1684f0e16a3a0c8fd18a16a4e1e3fe1e1e1fe0e1daa10122e1daa13218a38a323e3a2e23a23a214e3a111e21e3a13a28223e828112e2828214e8110e230300a1a11a21a681f1a73a3a1a111a1a07fe5d8f0e3a0e1a197f5a6e1a3edffe5a15a25a680f5a7885a115a5aabdffedffe5d7f0e80e5a196f67ff0a1adffe09909090ddd9a33000e90aa11021102e32e01e90e11efa0e12217a18fe17a0eca7a7a3e10e71e1877118818640f1871e83e1da6a6adada6a66af463af24463bfca2d1fecaca66cf669f40e7160fe12217a77a673f7a7a6e1ba1ba0e21639f7a10e70e6aa763e76672f666bf6664f662e13e7aa1671f558a908afe9aa158a95d90e169a9a5e1956965630e68a9668a998a663f12126a67af2635f60fe636f662f1122cafe679f2d410678f632f30baa1004afe677f48b00a90d9348bd9675f90a674f661f0adddd0b0b3e3aa11aa21120ad675f0a01ee392e40e644611464464a556660f668e40a64e4133e130e42e3ccfe,0x213a0e133441e38e40a5e11e35e414e00e13a0e43a689f13ace1882e48688f181e1d11d115e0a0bee3511aa511d1e0a5e32e27fe111eca6e41e1fe127fe27fe11282824acf822d1f0e811227fe8e7a112e2117a0e4a1e04a2d0f7a117a1e0a007a13e431e017a144aa11aa0e4a1e22e4a8a08a090904a2cff0e100109e400e18e022300300aa1100e300a0d0301135e01218827fe1e8127fe111eca811e1fe3e823a3a2e123a184211812aa10aee78ae162fe1e19e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 := dS 802 [0x243d9f4e0508ced1243057ced1243d9050808181243d9008181243d9060897e1812430508181243acd05085818143d90508124593d9050861d1243d905083c124d9057082a1243072a12430672a12430295082a12430e95082a1243b80508582a1430572a14309857124312d0572a124312d050808182a1243008182a12430608182a14309850818e3e1243050818124312d05082a124307b5082a1243d9050821d181243060821d1814309850821d124593050821d124307b50821d1243d9050821d2a2430571812435d3571812435d305081812430de5718124eb057181243eb05080817c2430717c243067f917c243050817c243029508e1e1243057081817c2430081817c24306081817c4309850817c24593050817c24307b50817c243d90508fa1812430608fa18143098508fa124307b508fa1243d90508fa7c24305718124483f3050818124383d050881d124366ae2f1243057124c5d366082c124062c12406681d781243572c781240571242b305714a45b30575a1245b305082c1279405787e124305799145b3057582c140560872d2430672d2430667872d24305772d663f2430672d2430213f672d962f2430570872d12430772d124306708db24306db24306678db243057db2794305758db430568e2fdb2430570b2fdb243057fadb24305708db124307db124306758db143057c8e12430570878189243008,0x781243d90508124d9b805758143d905730e1243d90508d2e1243d905081]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1674 1309 [0xa6abb12f1f25a697f0b000e62696fd1ae5fe0e090922092f0fd9090e09002a02a0e00e2a002a4caf2697fa2fe85a0b8f4c9f2696fd66a204c8fd0e04c7f2a00a2a6ad0d300694f30e0d006aaa10310013190a004c6f0a00a0e0136fdbe79e15e74b6f410f2ddf283f0cee1be70a35533e11fee421e14b5f22dcf205ee14b4f6a6a282f05ee402ee110ee44b3f40ff2dbf281f09ee450e15e510e40e5444b2f50e4114544544693f552e4692f6653e400ee76e59550dc51e1d2e45000e0a0e50e1068bf10d6c305d1100e14a3e43e14a2e1690f4a1e12e1b64a2e414434e41e38e40ace38e1d414a4a3e413e368af10e31e0a33113305ee14b1f55280fde0ace13e0a12ee41e3a1a05ee1d1107ee4801ee1d9e41e85a6e134412e30e42e1330e40a3e10e3925ee47e919905ee11e8b3302ee101ee91e4336e42e1990e40a1e31e191e19199e41e3a8e41e3a1ade1d1a1101ee41e81e1d15a9e41e85a3e110ee42e2fe6a6a206ee123ee42e6fe2104f25e13e24120e11e20e4211d021e1006602232e431140e230e4330e23d308a360e2306305ee11e0a5e10e0a0e9fe55007ee10e64163e160e463556ccfe668e1fb1001e4103e100e4035505e7f004e12202b3663aa11221100e2b0a662e36e42e2fe6a6a28e421a6a6a2de1ce42e6fe22d4f2ce425a2cc2de11e0ae9fe550110a0a559e10e4a2d2f8e430e18a08a8a0099018,0x21c1c6b0e0aa11221100e1c0e30067e0d04cef2a00a0a2a0e01fe6b9f446a0e46baf0e00fe446fe448caa138a7d410a1019fe19fe240a10a1400a19fe14ad1248b8c8c10a0ad8c4a0a048b44d6ad0a0a00a0a2e01e0a2e00e2575f26a6a221af2e2726b4f21a20e1205fe05fe111e23e07df107bf1e2574f222e2f2219f207bf1127a22110e2726b3f25a20e124c4c110e2eafa1100a6b1f0a5d11010e59a0a0a030a220573f05522006b0f00e8a1e20e022ea22eea0e2eaea222dff2ea0e2eaea20e8a0e2ddaa11aa2112eadead002a2aea1b1beadea2a02a0e02a02a0e02a2a0ea0ea0ea2aea6aeb6a26aef6a21a2f6f6aff1bb16a9f25a0cdf2f5f68a2daa10126adf3131ea00eaea9eaea6acfd20302f3f3110d1133002f2f0a090a0ad4a0a4cdf6a9f5ad46a6f446a3f64feadfe20b6aa1d6a5f12b6a2f2b26a1a2ffe34ccf412446a1f698f6a4726a4f776a0f2e4f32a48b6a7f42b2b2efe2b6ad3004e369ff69ef33003695f036ad0b006a5f366331e6a09a0d0206a4f0663e36adaa10d0120d010103e40e10e38e47113e36ad0d0b030034cbf332e6a0d0d09a02efe03033d002e30e0b02a9a00a9a9a02efe0d91a11a21a69df1a71e3a1a11aec5dcf3a3a1a1a199f1a1a5a6e1a3ee5fe5a15a25a69cf5a71e85a15a9c5dbf885a5a198f5a5a1ae5fe0990609090dd3399aa11021102e32e01e9eb6a6a69bf69af26,0x348b70a0a16b7f0a6ad550e4a54a4a1e54a4a550a550e4a1e54a4a51e43e50e044cff2f7f4419fe4e436bcf2a5def2a00a2efe0d096acf4a0a4a0a000a4a396bbf1e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 := dS 803 [0x4d143057124ace3057e23f124305708e2e124307e2e124306708113e24307113e24306718118d4305718106d43057124bcd305718124bcd30508262f12430571878124306081812438a05081887e12430508081812794300818127943060808881812430088818124306081812430b0508181243b80608580818143075818143067581817943050858881814305085818148d3057581812b30575899143057181248d30570818143098718143098671878143098508181794309850818140ad30570818d4d1430718d4d14306718143035e571856d14305708124593612459329571243e4d057124593e957881245930508124593b80508581245935768d1243057081812459370818124593008181245930608f91812459350818124593295081884e124593008181245930e9d08181243e4d050858181459357581814593050818991430571899145930508181459309850818d4d1459305084c2f12430575dd1245935718122b305718172e430570812437b67812437b5726e1243057081812437b758181437b578861d1243050812430ed05783e124305761d181243060861d1814309850861d12437b571812430ed05081814a43057083c1243073c12430673c88124057583c1430573c124303e050845e12430573c18124306083c124593050818124303e0508081243d9071243d906797e1243d905081243acdd90508,0x1292e430675841d14305708c2e124307c2e124306708a4d124307a4d124306758a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1726 1349 [0x6a24472e430a37a1001001001e47a0e50e012e20057cf4d8f4bbf0e0aa11220600a0d0330065e0e8fee8fe6ccfa1fe6a16a6a4d7f6a46a6b9f6a2e1e3fe6a26a69bf6ad1e6a16d0fa1fe28fe0e1216c5f6a6a6cff2afe11218c0a16a2e010016d3f6cbf46a14216aaa6d2f6caf1121402e46b8fdd000e10d2e0dd41126c3f2dd33114a0330e411021100e4a0113e3ddd01001d08caa13126aaa158a5d5e755118e70a95593e14102e46c2fd551e03e1013e02e4114e02e108a2e01102e18a0e18a9e79e15e74baf6a6a286f09ee1554150e1577111e03e14b9f08e7030633e11e4116a6a4d6f6a7a16a0e46a0e16a6aef6a69af6a3e100104410e03e14740be402e455448a08a0e09090e04d5f2fcf2e20057af002fbf50e0aa11221100a0d0900e15e06c4f21d1cefe1d19fe2aa1d1410e0d104412e00a007a40a00a0e06ad0e0a08a2e021e06b7f10e08a1e06a4e445fe6a7a46a3e46a44dada21a1a22e411e412fe4e441fe4dfe6e446fe44caca25a5a26ad51b1b550e0a1b50a0a50a1e51b50e0a4450a007a0e00a00a0e00e0a2e07a006a48b000a001221bea00eea0550e0aa11221100eea9900e0a5e0446fe44ca76a48b00a0076aaa1000a0010a10a1e46a2e46a6a2e40e01fe4e41a21a25e0f44d1f2f9f02ee47a46bff46fe5e47afe2e40e00fe4e45a25a25dff44d0f2f8f428c48b16b8f4a0ad2448b0e419fed0a,0xa555e16ad616aa6162608fe2a6692a6222a1e58e68a660e560e11e73118e70a1e33e13a23e13a23a23a21a2de1827e18282825a23e17e43a71e3a1e13a3a9e11e48e17a1844871e83e1881e1442e0a032e020e00e0a0e031e00e10a003e0a032e01101100e0a0e031e0ae40a3e18a08a090904e1f311f132e1004103e105e4014e0aafe6e1fcefe122e10a557a70a775578a1e3f3fe28fe1211d6a61fe2afe112101fe6d7f46a4401fe4400fe12fe446e0f400fe44daa10a014a270a10a1caca2e47afe4c8fe30af16d0f1e411224e413a2e17a28fe11e40e161fe60fe1cffe69fe0e16cff1e411220e4182e17a2afe1d4116dcf350a0a31d110550e40e155133440e05e4550e01100101e411006e41e53e02e13311331e4111e30e101fe01fe0e413a3a1f3fe1c6fec9feb4fe16daf7a1a1fe1e411226e100fe00fe0e40e188aafe11c0fed0feb1fe0e16d9f117a26c4f441122d4a1aa1d211d4aaa151dd0a0a110a0a8a8a004dcf306f1e11e8a0e416a16a0e1689f16a1e12e4880e1688f16d8f111e0a4e518a8a6ad150a0a8a8a0eaa1156c8f1151e0a8a8a1e38a8a1e7a6a6d7f6a41e7a1e43e7a1f1fe1e3fe4257ff21e7a4dbf4bcf2303f6a221cf1120ef1fe17aaef1fe0e10e7a117a0a0a51007a7a10a004daf302f6e41e22e46d6f4e49090457df4d9f2fef0e417a110e7a4411007a100d478cd430a3210a1138c1,0xee486e10e85a25a2110a0a4ebf5110a0a11000e0a2e10e40e3a6e41e3a1a9e14e40e8ae41e85a3e11e44eaf26e423a6a6a29e15e44e9f2ae42826e2f25e10a0a4e8f0110a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 := dS 782 [0x42b3071242b306789d12430571243e9e05788122b3057881242b30508122b3b805729e1242b3050852e124305752e1242b305085829e1243050808b0d124307b0d124306788b0d12430508b0d1243b8050812439ee057bceb0d124305081246cd3057b0d1246cd3050858bce12430508081a7d243071a7d243067d03f124305708ea12406ea1240660801d12430701d124306719e124305701d19e1243050801d1803f2430508081223e43071223e430677812439867ea781240571246d430575a124309850808127943987ea1279405701d1279430508d8e12430579914309857c1d12430985080881e12430781e124306708d6d124307d6d1243067124d5e3057121dd43063cd1243061d8a943057881d8a94305088811bd24305081b4da92430508e3d1a924305081a9439866add14305698e1243057303f1243057ff2f124305712bf2f30561291e305612491e3057091248a0570914a430575f2f124305709991430578de1243057080988124070988124067091240b05709881240b05080917e12405709881d84057091b4d240575809881405712447e3057f63f124305762d12436612496e30573f2f1243057124395d661201e4305714a43aa0575a1243aa05089be124305799143aa057c1d1243aa05080841d12430741d124306741d124173f305080ce124305741d0ce1243050841d15d2f2430508081292e4307,0x81248d43071248d430670812]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1763 1525 [0x11a49fe501901af4fe011909ee71e11e7a111e7a1e18e72bafe268fe2110e7a06ee11e0a5e10e0a2501f233af203ee11e4114fef58e431108a8a0099002ee4335533e17e455ae40a97a7a903ee11e313ee45e32e1326ee404fdf5501e109ee41e14e5095504fdf5508e40e5664faf51e41e5477221e4540e0a4e00e4004000a1e01e4006e403114e00e44a4a41e00e4007e403044e0330e00e44a4a1e42e06e4030a0a4e03e4bdfe9bfe1e46eaf0e438fe6e7f46a2e430fe46a04ee4befeb0fe446ecf46ebf1e46e9f0e434fe6e6f412fe2e431fe112fe441babad42eba44baba0aba0a3eba1e4ba664f7f333f0a0a77d48b445544a6e8f4e41b1b4a4a41e4a0e4661e4a448add54a4a5770a0a4a5d4a0e0a0e1b4a4a0a0a1e4a0a54a4a0e0add6e5f6baba0a0a664a4a669a9a60a1e63e7bffe5770a0a52fed1e50e0a0e50e0a3e7d70a0a00ee76e595504f5f50e12e7118e7335533e19e79e15e74f2f411f332f28af09ee19e750a14e595504f1f50e1be70a35533e125ee424f0f2331f21e1ae40a3e18a08a04eff32af909011fafa0e510a0afafa0a0a004eef329f30d1102e10e4a328f5e1ce4a09907e101e4a330304a327f0a0a4a4a0a0a4a311013e4114edf6a4e473e121a1a23e17e4114ecf326f8e473e125a5a2aa14a11212200eea0550e0aa11221100eea0900e8a5e05655096550556e43a6e10e3a1a21a23e1,0xf359e70753537d478a08a003e70070356ad515aa91595d50a22d5009090e09090e030e0500eba31ba35e71e3a1e17a11a1e70e127e1be71e81e17a15a1e70e12111e73300e92e70a0a02e32e01e9de1516f413f351f28ff1e1de719ee15e7515f412f350f28ef1e103ee710e6a11514f6a16a6e73e121a1a2de1513f349f9e73e125a5a0e2eaea0550e0aa11031100eea0900e8a5e05655096550556e72e3a113a3a1e10e3a1a21a27e10e711883e18285e781e18811881e12e85a25a20e11bfe1bfe7788117a7a71aafe181b6fec1fe226f3f17a6f7f17a770e11e7a6f6f7a1e7baba511f347faa7ba0e71eba72eba6f5f66ba1e711d06ee716dcf1222e1510f346f9290e2dd6c300238a8a011d8a116a117a771e171f3fe1dbfe7a0e1b2fec2fe6f0f7a2211d7a0e10eba0e7aa7ba0e71eba7baba6f1fbaba8a0eba50ef344fba6eff6ba1e76a1aa1151315e75550df5228e70a38a8a04e7a09901e4d3e4d1e44a1e454437a43440e092fec5fe224420448a8a22dd4a30050bf3112112212e3a10e1a11a5e71e3a1a11a00ee1f6fe1a110e7183e12e80e1258fe15a3e15a5e71e85a226e150af2114e723a6a6a203ee1509f2118e72826eef23e16ad616aa61626d2a660a2a6222a0e57e68a660e5622ee42506f2342f2be10e7a09ee42504f2341f209ee14413fe40bcbc5e40300440e0113e036e03abc44304438a474404,0x8e73a1e13a1e17a3a0e10e3a1a21a25e100ee71e810e87a80e10e85a25a28e76a5e11a6a6a251cf6a6e1ba3e12eba1e711baba77116eba15a25a251bf356f3e455445e3f451af353f1e43e4b1e44b4b1e4009907e75774e59550acfe59e45e2f433445544d0d40affed57510e7550e70a0e50a1e50a2e5d5330e54101dc0e200591f0550e0aa11031100a0d0900e15e00e59dc105aa10baba991ba912e7114e723a6a6a2ce12121122e72e10e25e72826faf23e15e1f36f8f0103d34a5500a6fb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 := dS 793 [0x20d5711bdd843057a3d1d84305713d1d843057081d8243071d8243067a0d1d82430508a3d124305708881d84307881d843067881d830e95788a0d1d843050849e881d8430508881d843020d5088811bdd84305083c881d840571d8430b0571d843096d5708881d8243008881d8243060888a0d124305081d82430b050808152d4306152d4306678152d430570888152d430788152d43067152d430b05708dcd124307dcd1243067081b4d243071b4d24306790e12430571623f2430576ae1243057dad1243b806086ae1243b80508123f1243057fae1243057fae1243b8050850e14305650e1243057cb2f1243057781243b806081248ab80575a1243b805081bad23b8057b6d123b805788d124b8057d0d1243b805080888124b80788124b80678812b80e9573c1243b806081243b803e050845e1243b8050808197d24307197d2430679d2f124305708e3d124307e3d124306774e124305740d1243b806081243b89ad06081243b8b4e050808c4d124307c4d12430673fd124305708120e24307120e2430670812411d30712411d3067413f12411d3050818e124305718e12411d305080882d12430782d12430671242de3057081a2e243071a2e243067581f1d2430508581279436758124f6d30508581d84305758881d8430508581b4d2430508e5d124305788e5d1243050858e3d12430508581411d30575882d143057,0x1d843066781d8430571d8430e957a0d1d84305749e1d8430571d843]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1794 1783 [0x37370e312fecaca47afe46a4723e44a0a4a1b0e530a0a330a3eda01ee4dada369f1a21a24e410e44eca2e4ca7a2ca00ee4caca368f5a25a0e22e4a2e0aa11221108a9a03300e8a009a5e00eda1a1a19df2111eda1a2771a70af110e1a5a3e1a11a1af4fe1eca5a5a19cff4fe115a2111eca5a2775a709f110e5add06600e606060600a060a1e32e98a80eca885b7708f10fe83fe10fe0ecad470e57575354eda2220f22114eda770eda707f111e23eda10d3f24eca221ff20d3f1127a221122eca25a20e722706f110e2dd4a4a0ea0ea4a2e0aa11021100e4a990a0a4e0ae43a2e10e3a1a21a25e10e4118281e44e187a284e482e12e85a25a20e17a7a16a1e40e16a46a7e11a6a6a2529f6a5e103ee47e15a25a2528f361f566aa10662200eea0550e0aa11223300eea0900e8a5e00e5668a3e4527f26e423a6a6a2be17e4526f2ae4282705f23e16ad616aa69626d2a660a2a6222a1e58e68a660e560e17a7a11a1a21a21a21a20e13e21a1a2ae122127e17a7a15a5a25a25a25a22e13e25a5a21e11e29922917a4e7161fe17a7a0e1a7feb5fe7a703f220e1ba1ba6f7f7a10e21d0e2992290e40e00a0a0e52e00e402e0a0300701f51e0334e050a8a3700f330702f36e5f51036fffba9917e46def4520f35af419afde4baba1e4009906e4f1e4d4150ba36fef91ba91e10a5110a5110051ff57e10a0a51ef0110a0a555e1,0x443714f413abc30e4dd51b1b55d50a1b5713f1b0e0a0e1b1e0a1b50e0ad0c5fd0c5fd13fe4dbcbc8bd44e4a440e342e341e3dd440a0d4a347e33e4d7e43e30a440d0e45e36eafda44710f46a2e43a16e9fca4412fe0e470ff0e481d4470a6d6f30a3248c40a30a3d48b440406e8f4a4278a7707311ee41e3a06ee124ee41e86e1311330e42e1330e40a3e11e30e43a3a2e41e3a2e43a4401fe42e3a6e414e4882e41e80e4870ef483e40e800fe42e844d2e4114ba4336e43ce45e323a3a4e23a23a774e3a111e21e3a13a28223e8112e2828774e8110e26e7fcb1a1121a3ccb1acbcb2e3a1a1170dfcb2e3a1a1a5a3e1a11a1a49fe86e6f5b1e49fe5a15a25a3b5b5a5b5b2e85a15a70cf49fe49fe5b2e85a5add06330e606060600a060a1e32e98a3e409e48a8a778e00e206c6c0550e0aa77227700e6c9900e75e0727da7f7fe70e53773373e14a05e19a339a309a33e15e755118e7995593e10e53553351e7a4402ee4a44acac224403e4a036ef4a040ba024402e4a042e0ce4044e08e4030a0a4e00e201e4a0e0aa112209a09a33033009a5e0727da2e7f7fe76ad54a4a0e50e4a54a4a1e54a4a3e54a4a1e59a77031e74a31e734a4a0e0a30e734a4a331e731e73532e470e30e4a31e0a332e70e50e75e54a4a51e730e73559a5503571e6ada441e3a772e3a80e3a773a3a0cff80e7812feca443e8772e81e73e4a1e41e,0xbc01fe6e42ebc8736f4480e00fe81ebc733f4472df4e00fe4481ebc84863ef00fe00fe84533f88374f0e872bf8726fdd4332e5343313fe45bcbc8b542e4a0e400a0a01e3ae4341e33e50e43e3de8fedde8fe8c8c5540408c400532f373f13fe4dbcbc8bd4000e8c430a0a34403300e401e40e52e06e403500701f55e01e4d1e400d1e48c1e454435448c0e403e43030e0531f372f72af725fdd0440e013fe40bcbc8b008c00e19fe03300447e0dd0d0e0300371f32e048b8b0d4400a0a00d0cdf003300a0a33e0dd0d00530f34e048b8b0d4400e0b8f03300115f33e07e401fe0e43a7a4723fce40e3a52ef370f3a441a1f1a21a28e4101ee400fe0e4801ee40e852df36ff8441a0f5a25a2d00400448b30a0a31220ea01e32e0aa11221102eea00308a8a30335e00e43a3a4722f71ff71dfda3a41e3a71af44dada3a1e42e3a85e3a43a3abc80e40e871cfca841e8bc448719f718f88712f40eca81e42e81e4330e0a4721f4540e34430e4340e3dd3abc0ad30a715f711f40a30a35413700f702fdd0a0e471bf40a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 := dS 769 [0x2430671f1d243029508d43f1243057b43f12430571f1d2460d3071f1d243080d71f1d2438a05081f1d4a243050890d7812460d3790d78124380d77825d12435790d08781243790d7812436708f3e124307f3e1243067081bad243071bad243067781bad23057243f1243057733f12430575a12430e950808b6d124307b6d12430671243333f057de2f124305778b6d12305708d0d124307d0d12430671243e5e057d0d1243e5e0508753f124305712474d3068bd124306127943296725d12305625d12435625d1243e95708127943e97127943e96725d124305708124316d07124316d067089914306991430669914302957991430e9578de9914305799143bed05799d6e1430570cd9914305799bdd14306991430edd608991243079912430671243bed057d6e124305799bdd1243079912430edd70814f4d30614f4d306654e1794f4d057bdd14f4d30614f4d30edd654e127940579914f4d305708c1d124307c1d1243067c1d124302950808124f6d307124f6d3067124f6d3029508a23f12430571923f2430570888781243008887812430608887812460d300888781243080d088814a243050812430b66cfd1243057e63f1243057088812430b0088812430b678812430b0608881de12430b0088812430b075e08cfd88124305081323f43056124396d66f82f124305788124396d671dde430561dde243057081d84306,0x5a12b2e430508081f1d243071f1d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1848 1850 [0x4b00d4b00308a8a30335e05e47e3be47e30e4aa7e11e4a7e35e10e4a77e304ee43a5e13a23a21e10e3a209ee17a07ee187a5e487e10e7a2828282820e821e44a3e41144a444a739f44e1b64a3e421127eaa0bee3aa0e17eaa5e30bee115ee3114a3e43e14a2e1739f4a1e12e1b64a2e418e4d444a4a443448e38e40a7e326f0f0e23a538f3a4e23a23a214e3a111e23e3a13a281e28537f2e8112e2828214e8110e2304a311011e21a21a221a1a221a1a1e21e1a225e1a22738f5a25a1e27a7a25a5a25a28825a5a2703f225a5a25a3e21e5a2d9290e292e232a2a9a1e3aa112e23e308a8a01e92206606060600a060a5e32e98a7737f17873a727736f10e754747517543701711355fe7a7a4e1bfe255fe4481bfe1bfe8441e1bfe2e47a7a4246ecf0e1bfe446e0f488442e24282535f82376f0e84423e4041e08e403114e0223001e30e0aa1100e300e6c0301135e01e42471af4883a3a55fe88440e86ebfca441e855fe44844caca0e8719f70ff8870ef42e823a3e424718f1e487424717f4841e7ba1716fba5404373773be19e39e107ee30aee78de19e71e81e1ce70a1e33e14e4882e41e841187a4840e8712f480e13e81e7a445e4a8e3440ba024400e4a009ee3be41e38e48ade31e4737f443a0e01fe4735f734f4730f472ef4e01fe443a3a4463ff01fe01fe3a4534f3a3a375f0e3a72cf3a727f00fece13fe1e3a4,0xe11eda2e3a7a116f3f1e4171d13a16e1f13a1e23a23a20e3a253ff3a2382f0e3a112211220e16a26a86a4e41786a6a81e2828253ef82381f0e828221e1276ad1e6a8d116a28820e1ca7acaca117a1bfe1caca7a1e17a7a0e122cac7fe7a738f09ee13232e2323232329e71e123321e75e32e151503ee341140e4a71e351151e35e7131e13e3113313a73ef13a1e14e3a10e71e181873df18781e1880e11e8d0e1d4e72e130e10e30e734e16e31e15e30e70a9e11e32e7dada0e72eda2e41dada23ada3a3ada37ff5e78e4ca2caca0e42eca0e41caca28ca88ca37efba11baba111eda3aba11ba3a23a253df3a237df3a27aba1dbfe1e4bba4ba28fe11ba3aba27ace060fbaba12cfe7a2e421122cfe1182111eca88282e2828253cf8237cf821e2cfe3e4bba482afe1828820e19efa11fafa1104a37bffa1107a19e47a7a11e352e3551107a0e14b4bba0e4a1e00e4004411024404a03044e0baba4114244200e4a4330304a37af2e40402200e34111e204a4b00d4b001e36afe33e21e0332253bf32e200e34112244040d01e3118f31e0331e405ee37a7a42cfe3e44e341eba4a4aba45e342cfeba41e7a125e4a0bee30e3a113a21121e4a5e30e1dbfe4e4128fe13a53af379f3a1120e7a4e471e10e21a1a27e1be412afe18539f378f81128e471e10e25a5a27e404e45e4a04a4a90904a377f1e4b033e0aa114b4b8a8a00a,0x3e58a8a558a1e21a21a21a21a21a21a1e21a21a1a1e25e1a25a25a2e25a25a25a25a25a25a25a1e25a25a5a0e2929290e23399aa112e22e3008a8a01e92201e606060600a060a1e32e98a3e21a21a22e1a21a21a21a1e20e1a21a1a1e288282e282822e828281e21e80e2929224a4a7922391f0229295522947a1e47a4743f7a417a771e187a7a1742f7a10e7a3d47a7ad17a7a0e4a1e5117a3e33e17a17a173ef7a0e11e78817a771e187a0e717a0e18873df7a1e13a3a21e13a23a23a21a202ee18825e18282825a23e19e71e3a2e10e3a9e10e71e181e79e181e71e84e12e8110e23322330e233770e231e731e72e32e71103e308a8a01e91106061e30e606060600a060a1e32e98a30319914e73a3a1a114e71e3a1ade1f6fe1a11ae7885a1158fe15a9e71e85a3e17e74e378a08a074e9110660330e606060600a060a1e32e98a1e70e233232e71e2771e21e76a6a114e721a7a7a200ee12121e123e72386f2e10e25e725a7a7a23e17e70759598a08a003e7000e7070711001e19104e41e50e01e1211221e11eda3a21]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 := dS 446 [0x473f124305712469e3057b52f1243057373f123056126ed30561246ed30570891d12430791d12430671d63f243057a1e124305791da1e1243050891d178e2430508a1e1243029508178e243029508081264d43071264d43067763f1243057ea2f1243029508124263f30295080858d12430758d12430671c2f1243057124063f30295080804d12430704d1243067892f04d12430508124dbd305704d124dbd30508c53f1243057124dbd30295080812438a0712438a0671553f24305725e12438a050812438a453f0508153f124305712460d38a0712438a080d70814a2430714a24306712439fd057f43f124305714a2460d30714a243080d7085a1243075a12430675a1243029508124392d0575a124392d050815d124305778124392d05085a12460d3075a1243080d75a12438a0508]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1635) (nx := stop_x_6) (dH stop_P_7 1860 886 [0x29fa20efa8e71e3a1abe100ee71e85a5e106600e606060a0a00a060a1e32e98a53535319e723a6a6a2ce12121122e70e10e25e7282752f23e10356ad515aa9159dbdb5599522db5008a08a0e09090e0d7300111e01e19104e41e50e01e1fa11fa608f0efa0e71e24e76a6a2e471a21a227558f39cf00ee71e7a3e720e77a7a2e7f7fe4e477a75a25a227557f39bf7e400e400e104405e40330119e0fa09744f4a4d47fa223efa00aa11030a0a337a7a0e30555e00e41e2ce4553e41a21a0e2556f398f9e70e20e77a7a1e755151557828227555f397f0e416a5e471e122554f396f221a21a28e17a17a4e41cefe2e10e7a4e471e10e7a1553f395f225a25a244aa77aa28a8a20078a78a8a08a0e09090552f394f1e4b1e0aa115e4b08a8a0555e05e459e42e522551f5221a21a2baba5baba5255ba5baba5ba52eba5ba1e5822550f5228281e2598f26a6a2226f2e27274ff21a20e12274bf111e23e079f1effe20d7f28226f6feffe3e2597f2238df2225f2effe1127a3e27274ef25a20e12274af110e23031100a74cf1ddaa77aa29926cd6cd0079798a08a0e09090e054ff393f0300a0054ff651fdd0d06f4fd2e0aaaa00e100200e1000a0d09114e032746f745f6c6c96c6c744f2e2596f079f079f255252e242d4488fe88fe1a1a2445225112e2826a1e2595f2552526a112e272d2820e1225110e2322392f70977d4a7,0x5e755009e797a7a2e0be754e76e59550561f57702e700ae7073552e015ee70dee305ee75dce71e508e70560f552e09e75de76e509550560f5501e755df6a5e73e121a1a23e11e70e1ca7711fa155cf3fcf1e1caca6e73e125a5a21109e400e16e00e206c6c0550e0aa11031100e6c0900e15e054a55094a55055fa04a1330a74cf1fa190efa8e73a4e10e3a1a21a25e100ee782e10e85a25a23e41e38e40a8e304a31101fa]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 := ((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11)))) ++ (((stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14)) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17))) ++ ((stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20)) ++ (stop_d_7_21 ++ (stop_d_7_22 ++ stop_d_7_23)))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 stop_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14)) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17))) (LevelN_append (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append stop_l_7_21 (LevelN_append stop_l_7_22 stop_l_7_23)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 2262 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[1,0,4,10,5,2,8,6,3,9,11,7,12,13,20,18],[15,16,21,17,25,14,33,34,32,30,27,29,24,19,26,23],[37,38,40,42,39,28,22,44,49,57,252,48,43,51,46,31],[55,45,54,52,58,50,92,56,76,60,90,53,85,61,62,64],[69,35,70,82,80,66,114,63,68,96,99,79,74,47,729,75],[264,65,726,67,107,77,106,100,103,72,108,86,84,121,122,73],[91,112,89,36,88,832,306,93,123,128,307,349,98,831,127,305],[87,111,125,2075,102,1024,451,1009,180,143,119,1947,1001,149,135,318],[302,869,97,751,728,1942,727,753,749,133,1013,1958,380,381,1996,277],[83,71,358,250,1948,1038,251,410,259,373,101,174,301,138,1464,378],[2295,2296,248,124,139,132,1939,194,249,1023,845,834,833,244,860,838],[1940,141,456,147,835,188,115,1291,841,104,498,725,701,193,1934,848],[1935,724,700,1367,2098,398,162,699,2297,840,243,247,836,185,1106,158],[1466,2127,1422,397,1450,1465,153,578,2076,2085,348,564,579,1407,2077,1492],[602,565,2074,580,603,311,1231,175,843,2049,361,1044,176,169,166,312],[842,262,137,186,2183,351,605,345,1043,1230,1358,1321,1945,136,363,1079],[1357,1338,1319,1946,155,1229,134,1228,1337,167,742,1479,898,308,1235,743],[1274,191,1273,171,1132,1232,362,2382,1851,1803,1135,126,145,310,117,110],[1941,1134,899,377,300,1141,140,1133,173,148,165,353,178,314,261,990],[309,156,347,130,352,129,1910,350,313,260]]
def stop_d_8_0 := dS 810 [0x91c92430508b13f12430571243fb5612430fb57191243fb571912430fb508383f12430579cd12430571243cb057191243cb05081e8d24305721d124305712405d305780e124305708ab124307ab124306778ab12430508ab127943050858ab143057ab1a12430508abc812430508ab71243050839ab12430508ab1242830508aba812430508ab191430571265d430571243094d571249c0561255d30561255d43057128b30561248b3057481243057081251d43071251d43067781251d43050828e124305712283f4305724e12430571261e43057c81251d4305080848124307481243067f9481243050848124302950878481243050890d48124305084812430e9508481279430508884812430508481243b8050858481430575848124305084814309857481a924305081848124305084818924305081a481243050849481243050848124305c50848c812430508684812430508481243e805087482430577481243050839481243050848124283050848a824305748a81243050848151d4305763d124305763d48124305085bd12430575bd4812430508124302bd5748124302bd50866d124305766d4812430508dc1243057dc48124305081243da057481243da050823d124305723d4812430508fa1243057fa48124305081240a3057481240a3050877d124305777d48124305081912430571948143057194812430508,0x1c9243057191c9243571]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 2262) (nx := stop_x_7) (dH stop_P_8 241 5110 [0xa1a0a0a12af0a101f0a0a0e1ad6a0c7fd0c7f6a5e91e0d6e9000a60a60a60a61e90d09ee04a0e010e030e015e93e0d0e02a8e0dd400660a0a0e0d03e0a60a60a60a61e3a129f00a0e02e0a4a1104111e3a001e0a0016fe0e02a0046fe0a0d9a4d9cfe9a9a9cfe9cfe6c46cd6c6060606060609a2aa24d2daa20eaa1e60020202020202dd02d0d2e24a9a1219a4a2341214326c6cd2dd1a2db7fe6002dd21e4d63e209a9cfe9cfe1e426c2d2d02b7fe63e24a11441121a2d20a20e0d220e0d9a2dfed2dfe9a9a2dfe2dfe3ad3ad3a4a0a0e2dfe0a4a9a30a1d10a3d1a0addd3ad0a1a1ad3a0e9a0d9a09ad03ad0d9a0b7fe0c9a0a2dfe0a9a0ad6d0a61e3a0e00a2a0ad0a0ad9a0ad00a2dfe0a9a0ad0ad1e3a10ff00a2a0a00a2ad2a0ad0ad00add01e0add0a10a4a0a10a40ad3a0a0a1a3a0a443a1e64e0ad1e0a2a1e0ad63e0a60a60a60a60a60a600e0ad60a100f02e0ad6a4d0bbf45e99e0ca2ca2ca2ca21e909ee04a0e010e030e015e93e0d2e01e4d02e206a6a0bbf0bbf1e4292d21e0d02e24a11441101a0d0e0d20d00d2004fe0e9c115e1a9e09e2a04ee072a2e72aea4a1e7da11e7d31e7d11e72e1a5e00e72a71e2ad7a4d0d6f7a7a0d6f0d6f1a41ad1a0cee070a20a20a20a21a20a1a1e02a2a8e7dd8e74e2add2a22a22a22a41e1a3e03e2a4a114a0a1121e1a1e00e2aea4a7dada177d477d1770e1a1e070e2a,0xe00fef200e2a1e06aebeb1e4292149f21e010cf03e20e00c222a02a0e0d11d115e1a9e02e2ad0dee00a0a1120a1121e1a1e0d2ad1e2a1e33e5331d0e51151e35dd51e133d1e32e51d1d0a1140ad1e30a40a40a40a41e0aea4a3311da14e31a330ad330a0330ad330add30a0e13170a2a0a70a1e1443a3ad43e0a42e0a114173f10a1342e3a0a40a40a0a11ea4a0adada10a0a61e3a0a0660ad0a0a2a2a0a0a72a72e109ee801ee19e8d6621e1de80e1d01e1dd4e1d3e1d166224e1d124e51e60e28e51d611d611d11d213210dee86e1d2e106e80dee172e12a2e1d10a40a40a40a44e13e411441411417112a0e1d17e0a40a4e130a0a1e1164f10a0a40a40a40a40a0a111e33e51e361151e36d651e12e39b0e121212125112311252d2d662e2ea4a3311da14e31a332d3320332d332d320e14422d4662e251123421d1252144f1e60e211ea4a2dada1220a21a2d1e62d223e1d54d8e5ab6545541ad6e1ad9e1a3a23a23a23a20e1ad1a1ad3a23ad23e1a4a3a1213a4a233a1213a321a143f1a03a35fe2d3a021ad1e1a4461a21e3a22e3a23a23a23a20e1a143f1e3a23a0e21a0e3a23a23a23a20e3a23a2d223e1ad55d0e50a0eab0a5530a0e50a3d5e1a143f1a1a5abab5d55ddd00a11df0a0d6e1ad05ee1a0aab0a50a50ad6e1ad1e1ad0ad0add3e1add0aab0a50a50a40e60a0a0dbe0ad2e0aab0a50a50ad1e1ad1a0a1,0x12a2a1e21321e12a2a4e13e41141e011e7117e40e074e1d0a0a1e1840a81e077114422d4252211219df2e2ea52dada1220252d20662162f222a2a0e20e5112332216df1228214ef202111f0e23e1222a223224401a23a3a223e3a22e3a23a23a23a21e1a14df1e3a23a0e21a0e3a23a23a23a20e3a23a2158f2202ee1add7175757471a1e0d4e1a0e52e71a0e02e0a80a7a0a80adcfe1e1a31fe1a0a1e1a1e0770e1ad28fedbddb28fe28fedbdb3ad3ad3a28fedbdb0d606d03ad0d600adb0a28fe0ad6d0a61e3a0ad60ad00adb0a28fe0a60a60aa0fe3a14cf3a3a0af6fe12bf610ff0a102f0e00ad28fe0addb0ad0ad1e3a0a5dfe99fe00a2a0a2a0a0add0add403a3ad0e0a7db728fe7d7d1e3a19bf07799fe0773e0adb0a7a0ae9fe0ab0fe1e3a0ad3fe00a0e02e0aea4a7dada1774111e3a001e0a0e7d0a71e4d02e206a6a1c1c1e426c214bf21e010ef03e20202020202020e00e200e2d2e02a21e00c20dd0a10a4a0a10a40ad3a0a0a1a3a66001e64e0a16fe2e03e0a60a60a60a63a3a0a5ad0e0a30fe00a0e02e0ad43fe4d63fe43fe43fe63fe63fe29fe429fed29fe60606060606043fe63fe63fe24d2dca229fe2ca1e6043fe63fe63fe1e41e29fe016fe99fe0d22a02ad2043fe63fe63fe1e4229fef8fe214af145f213bf02cfe210df107f61e02a02cfe22ad2a201e4020202020202d3e00e2004a111e401a0d,0xe41d022a0101aef6e01005112e484153f41e011af041e0d02d00a2e011dd1e51a0e01cbf2e1a001adf2e01a005885185f88c4fe1abbfe1a61e1a1e0119f03a0e01a1a4a11041101a0e0d202a2a0a3e0d21e0d0a1e0dd6165656401a0e560e1a01a664e1ad6060d621acf63a6600e1a5886184f886963a35fe6611df63a9660e1a990e6118f63a0e01a1ad11d7e5611561146d6551144112521b4f21abf19ff66192f25112317bf4116cf1325fdfe214ff146f66abfe2117f624e12a2a1e51e61d2717d21327153fe65fed24e10e1a1e1213e6226e1183f10a2e10e1a1e60e23e12e1a1e60e116ff211d0a11321e152fe0a1e11e2ad14d142a3cfede1a44a114a1e2a41141e1a0a40a471e2a441bcf441b8f40a40a41aaf0a40a191f40a40a42ad2a34174f443165f41e1a0a40ae3fe4116f0a40e2a11220e2aea12dada3e12121212d0e63e21e10e20e123320e1220e1a1e60e23221e1223222a2add22a2a200e21a9f64e24a112182f1120e1a213ff022114f61e20e4a11241120e1a22a0e2127f0e2d0e202272245fe220c22dd22a22a002a4a4a11041100e1a00e2a01a8f2e02a0e00fdf00d0e04a112181f1120e1a21e0113f00a3e00c2255fe00a0e02a2a0e40a7412e02e0a112e41e3a1e07711ea4a7dada17721e3a1e0765fe0a72a2a1771e171e1d0e121e519ef224e1180f125e5202112f0e28e51d011d611170f1,0x518a2e1000e58a11d8a8a3e03041e11e005ee10e1a005ee172e13e1a1e01e1189f6e15e1a0e100e1d8e1310e708ee10e1a0ea2e1da6e1331133113311330eee132e11e1a1e031e13311e2ad11d115e1a9e0de2a09ee010e04a0e010e0304e1a07e2a6e0d11d115e1a9e04a00e10e0300e10e02e1a0e009ee2a8e01a1a01ee03e2a3e100e101e12121213e2112203e25123e120e520e02d223e14114411451d6f1d1f511cdf11c6f3e511c2f11bff1e4541b6f41b3f1a1f4199f195f46efe73fe0e118bf1341e13455f1fe4157f148f84142f13dff3fe4126f10bff4fe404fe6efe73fe0e1da07eeea11eaea2e541141eda411451d5f1d0f52e11ccf11c5f3e511c1f11bef2eda2e4541b5f41b2f1a0f4198f194f468fe90fe0e118af14eda4341e13455fafe4156f147f84141f13cffefe4125f10affffe49c68fe90fe0e1441a1a1e42e1a1b1f441e5884344880e40e1a994124f41a0e4ea54dada5e5454d1a40e2a3e48443448443446e11a10e1a61103e11a1a3a3a1121b0f193f91fe4e1d13a3e1d12186f13a2e10e1a99b5fe123f91a91fe1a1a0e401e41aff61e41145112e484154f4140f04411bf64000e4ea4a4dada11e41a4d414d240e2a44d0e4d0e4d44344d443440e503e50e0ce53e08e50e020a0a2e0d21e0d0a1e09e5660e10563e1d1011d126604e1d663e1d664e51e60e011440110ea50dada10e4050d01,0x2aa2004e26a1c1c1e427baa2220ffaa221e01f3f03e20202020202022e02a00e22e00c21e02a2a0dd0a10a4a0a10a40ad3a0a0a1a3a0a403a3a00d5e3a3e02e0a7a3c3c0a21df0a218f0afa3a0a0a20ef3a0a0a19cf0a0a000a0a80fe03e0a4420b21e02e24a111e400e0b0e0d200e2a1e06aebeb1e4290b2220df0b221e01f1f020e05dfe220e02a02a62fe22002ad11d115e1a9e009ee7d18e706ee2a72a2a188f72a2a1e1d03ee11e1aea2e1da6e13311331133113307ee10e2a8e10e310e1a4d4d431e13311e2a8e14d0e14be1a6e1d2e101e141e1a0cee1471e145ffe0e144d42e1a4d4d41e2ad11d115e1a4a114ad11d1e1a2e2ad9e2a4a114ad11d1e1adddd1e2ad11d115e1a4a110d1100e1a0ce2a00104a010d3e1a1e03e2ad11d115e1a4a00e10e0d00e10e02e1a0e04a00e10e0300e10e02e1a0e00bee2a8e01a1a03ee03e2ad11d115e1a4a114ad11d1e1a2e2ad9e2a4a114ad11d1e1a1f4fd80fed1e2ad11d115e1a4a60e164a4a360e163d5e1a4a60e164a0d60e16d04e1a05e2ad06ee2a00104a010d1e1a000c60062fedd0d0d0d01e2aea0eda115e1ada11041100e1a02e2a3cfe9e2a72727272727216fe0075dfe073e2a4eda230a0e10a324e1a2000c246fe0a00771e2a0aee50e11eef0e11ecf09ee51e6a104fe3e118bf0dee11dee50e11edf0e11ebf11ee51eba19c3e118af3e109e51e00e52e00e1,0x5e01a0e7d577dab77dd77d5771e1a6e071a71a77d6a0d9fd0d9f6a03ee900ca6ca6ca6ca61e90d1e04a0e010e030e015e93e05efe0e02a10ee0d7accfedccfe7a7accfeccfe5ad5ad5a9e00a20a20a20a20a20a204ee02e7ea4a1e7da11e7d31e7d11e71a1a1e7dd2e07755fe2e7d6acafedcafe6a6acafecafeaadaadaa4a0e010e030e010e0aa0e0dbe0d2e0aa6aa6aa6aa61eaa000c02a1e0dde02a05ee0d7a0c9fd0c9f7a5e99e00a20a20a20a21e91e003ee7ea4a1e7da11e7d31e7d16e91e07745fe2e713ee522af4227f41222fae11b51e1217f51e120cf208f1e1205f1fcf4e1ea0cee126ee5229f4226f41221fae121ff2e121cf2e1fb51e1216f51e120bf207f1e1204f1fbf4e1da3e1441e544147e18b511215f511206f0111f9f60e14455140e11e40e5411d140e13e40e1344d442e101e5103e100e502e1d03e56e07e19511214f51100111f8f010e01e1d013e006ee11e1a5e13e1a228f2224f22e16e2a213f1a4e2a201f1f7f0e2a3cfe03ee171e12a2e10e750e70e5173e170e51e07d17ce12c511212f5110011200f0110e711b9f72e19b1222e5220e5123e120e5202d2d228e130e121af0e16b511211f511209f0111fff1f6f2e21320e12a5ffe20e12add403a3ad1e3a004e0a4a4a0a0e10a0a4111e3a004e0a7adbdb0a21ef0a219f0a93a0a0a210f3a0a0a000a0a1f4f01e0a16fe0a0a196f0a0a44,0xd05fe0e34d01fe0e32e5340cfe3d33551103403d33450d01e134d39b332e51d10ea4a0e34da13e341a334d3340334d33458fe3342a334711434d473347474747471140e142a33405fe01fe01fe0cfe5e005fe01fe01fe05fe0cfe29b0cfe1e0d05fe01fed01fe05fe0cfedd0cfe1e029b9b2ae079b7e7d05fe1e7d01fe1e70cfe0e724af5e00e70f2f7759febcfe2e7d7ad01fed01fed7ad5ad5a1e00a20a204fe5d9c9c1d577524dfd51e021123e014e7d577d12e7bcfe11e757249f1e0747110e7be19e0de105ee7ea11e7da11e759fe5e85e01e12e7d11d8e5110d11080d8e5181d107175717264f7d781e07220f170f6f0f1fea2e1da2e1d2e1d0aee82e1d2e101d2e101e800fee102e13102e1d2e81e01e10f5f1d55d7e58e0ae504ee0753e7d51e7d81e75cfebcfe7780e7248f5e00e70f6f0f1f2e704fe119c9c0e1d0e1dae55e05e17e010e75170e177317d14e70e51e070f5f10e72e37a7a117a1e39e06e12121e003ee7ea4a1e7da11e75cfe3771a0e7d5e00e753fe52fe2e7d55d57a5e1a5e0de1a04ee071a1a1e7ea4a1e7da11e7d31e7d11e71a4e00e71a2e7d55d1e51eab553d1e534b5e1a01a1a5abab0d550d4b00238f4b001a00cee1a00ab05050d8e1a01a1ad0e0d03e1add5abab5d555a4e04e1a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 817 [0x1242830508124283029508fe2f12430576b12430576b124283050812430b83f57124bb3057124bb283050838124056381243057381242805738124283050812439ad057124e2d2805778122830577812428305081242830e95081279283057881228305712283b8057124283b805081b12428305085812428305081242830985081a9242830508091242830508124283aa0508a6d124283050817a24305717a2428305081812283057181242830508124285b305081892283057491242830508c81242830508681242830508724283057391228305708a8124307a81243067f9a812430508a8124302950878a812430508a812430e95081ba81243050858a812430508a81243098508a81a9243050809a812430508a81243aa050818a812430508a81245b3050849a812430508a8c81243050868a824305768a812430508a8243e8057a824283057a812283057d1d1243057d1da812430508a83f124305712430f7d57a812430f7d508983f12430575ad1243057124330d057712430577a81230573b12430573ba812430508a812ecd43050839124305739a82430570819124307191243067f919124305081912430295087819124305081912430e9508191243b80508581912430508191a9243050818191243050849191243050819c81243050868191243050819724305719a8243057191b7d243071912430c7d71c924356,0xa812430570812428307124283067f9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 2262) (nx := stop_x_7) (dH stop_P_8 650 5846 [0x1a0e01b5015fe15fe800291f285f0026bf800991e0238f61e00e1a990e0237f0e01a0e00e11e210e62e25122e1284f122e10e1a1e623cfe223e12e1a1e60e1d2177211721e158fe27e10e2a204fe119c9c3e1215e62e270e170e25122e13122e10e1a1e60e23223e17172a2add21a21a1a20220298f01e20e0ac4a08c8c100290f283f0026af1000e1a0245f0e0236f00e200e4a112d1120e1a20200d225e00c225efe220e01e1770e50e010e75172e1280f175e51e07178e510011d03e1711eaf71dd2272710e7210e704fe529c9c1227752d20e02e21157fe5709fe09fe1773477264f17787252f1e02271e17dd0e0221e01a001a0e01b5003fe03fe80028af400269f8000e1a2e01a01a0e5a1125a1123e06e1ad7ab3fedb3fe7a7ab3feb3fe5ad5ad5a1e0d5e0d000a60a60a60a63a3a0a5a0d02ee03e72a01ee7251f4e00e716fe3e72a1e7d6ab4fedb4fe6a6ab4feb4fe0bd0bd0b9e0ca2ca2ca2ca2ca2ca205ee02a00ee0250f5e05dfe2e01e54e06e51e004fe04fe5d3e50e02e5ae0757e727bf270f1e7261f51e750e724cf5e00e7ea779c9c2e7d0e9c4e03bf115a9e06e121204ee0713e7ea9c7727af26ff1e7260f81e780e724bf5e00e7da2e705fe01fe01fe05fe05fe01fe01fe00cfe0d09b01fe9b05fe7c7c9b0cfe9bd9b0d05fe3d01fe30cfe3d303d3d9b9b3701fe705fe7d70cfe1e079b70f2f3280f73,0xe2190f2260feebeb2d2d1e92d0e00e201e26aebeb242d20e925e00e22cfe222a22ddca2ca2ca2ca20e920e022ca2ca9201e27e08bfe20e018ff204a1108a111e90e05efe0e25e008fe1e1c45e7b8e0aaaa2aa2aa2aa21e7b0cee010e04a0e010e0300e7b0e01a3e02a0e00c1e0d6a4d0bef45e98e06a6a0bef0bef242d21e90eee0998e02cfe02a0e01e52b3f116a56a2acf6e512a8f16a7a112a3f7a2a0f7a529ef6a6a7a297f6a1222f0e16efe73fe289f3279f278f11268f125ff137a55aafe7a257f24ff87a247f6aa9fe7a23cf6aa7fe7aea6efe73fe0e19c07ee04fe11dd04fe7a1104fe04fe6e59c11ba2b2f11ba5ba2abfae512a7f1ba3e9c3b112a2f3b29ff3b529dfbaba3b296fba1221f0e168fe90fed9cd5e9c3b288f3277f276f11267f125ef133b55a6fe3b256f24ef83b246fbaa2fe3b23bfbaa1fe3bda68fe90fe0e17e529cf295f0e540e51e03bf534275f5e5999dfe23af9445504fe559c9c5e56502e5772778324df0e587746e11a10e1a61102e1ad10e1a711229bf294f0e1a91fe0e52e1d1d3e1717287f1274f2e10e1a99241f239f91a91fe1a1add066029af000e60e056fe500afe0afe1003300265f10080254f3e60e004fe4a69c9c166001a6d4e6d065e0366d660e09e51010e0551e12e0d10e010e05100e100d102e11e0286f105e52e010e0dd64b656564b0060060e1a05e1a2e0d60299f1e,0xf5e02daf00d0072ccf4e070e34d32fe3393fe93fe32fe32fe90e3493fe32fe32fe040332e908a32fe8a93fe3ebb8a90d8a004044d0e3404042d3f04d0e0404ea4a0e34da13e341a334d33403341334d3342a334d3347330e4d32fe401e43e0493fe32fe32fe000e43e942d3f042c3f8a8a0e40bfe6a4fcfceb442e940e042caca2e4144be19e09e11e07e89e0de80e0d00e10e02a3e09e1d01ee86e132e102e101e800bee102e1d2e1d4e81e01e16a0bdf0bdf0e4d0bdf43e92e0442ca43e093e04511030e46e90e02c2f110e03e35e99e08a28a21e31e909ee0ea4a1e0da12e3001a91e0d94e0dd1e02a2a4e0d6a4d0d8f45e98e00b0b20b20b20b21e909ee04a0e010e030e011e92e0dd1e02a2a4e0d5b34fed34fe5b4a90e34fe0e930e911e90e34fe1e90bd08ee900b0b34fe0b5b0bd0bd0b0b2c9f90b0e90bd3e90b0034fe05b0d0d007b900e90d2e900d0e00b018cfbc0e4cdb7a5e91e0d6e9000adb0a7a0ad0ad1e90d1e05e7992e07e716fe7ea4a1e7da11e730e715e91e07745fe0e72a3e7d7a4d0dbf45e90a20a20a20a21e95e7995e799fe2e0d6e9002c1f4e005ee72a077d60feebdeb60fe60feebeb9d9d960feebeb06061e90ca0eebca2cad2dca29ca2ca92002ca0e0202020202022c1f02d022223f220fef260fe60fe1eeb4a23d121d3299d2dd1a2002a2caca1e0262fe22a22a20c2ddebeb2d920221e00,0xb0a8dfe2fef0acaca191fca44a114adcad3eca0ca031130e0baa0a0a2cdfca2c4f2ecaaa8dfe2e420bfe6a2fcfceb0e4292d202d1e2305f2664e24a11231121a22dff24cfe2e232202212201e2ddd0e920b92e2303f920e90e24a112bb1121a1a222def1e94e20b20b20b20b2920e91e200e2f8fe220222c9f221a22022ddcaebca6acadca4ca2e9d2eca990ca7cacadca22e90acaca4a1198a119dca1e9aaaa7e9caaaaa9aa9dd2d9201e21e00e24a1122f6f111e9218fe04e26aebeb242d20e92021e00e22cfe22d22ddcaebca6acadca4cad9ca3e9ca0dca991eca0e93e08bfeca2e0caca4a1108a111e90dca0e0ca2a2a0e0442201e21e00e251102f5f400e100802ddf001e20e06aebeb20092d21e0d05e20e01224dfe220e0440e20220221e00e20bfe6a2fcfceb220092d21e0d05e2588033002ecf800802dcf001e20e0321e04efe21e0d5b4d0ddf403ee900b0b20b2420b24e9054e9089e9021a01a24b4b24b1e42003e9d90d0e2f8fe20e921a91a20440e020202023e0991e02e25881e401a1a002dbf90e0221a1a0e06aebeb1e423e0d05e2007b7b221a01a0e0d6ab9fedb9fe6a5e05e90901ee00b0bb9fe0b6a0bd0bd1e0d09d1e91e055e082e01a8e01a00d6a4ffed4ffe6a5e96e0d903ee06a6a4ffe4ffe6d6d61e91e0d00ee0d7e0d7a4d4ffe7a7a4ffe4ffe5a45ad4be70a20a20a20a20a20a20aee02f4,0x7a7a0d2f0d2f5a45ad4be70a20a20a20a20a20a20eee0d00d1e02a4e030fe0e0745b33ef446a33af1e5b6a4333f32ef45b325f322f5b6a31cf317f6a1e46a30df4308f6a481fe6a82fe4302f2fbf6a297f6a46a195f43414143485bd5fe42e3f5b84bc81fe6a2d2f2c6f1412bfff4fe408fe82fe4fc08ee0bfe6a140bfe0bfe1efccb4cb33df40efcba4ba339f1ecbba1efc4332f32df4cb324f321fcbba31bf316fbaba4ba2e4ba30cf4307fba487feba88fe4301f2fafba296fba4ba194f44efc42f7f32f0f4142eef12ebf4348cbd0fe42e2fcb844c87feba2d1f2c5f1412beffffe41c88fe0e49940e0b323f3e94295f45881e43e942d0f1a1a0e40bfe6a4fcfceb440e940e942caca2e40443448440446aebeb6add990e44e90b20b20b0b72722e92f9f294f193f5119d2b1e9111e931197b0e92e1f2e92cff1a1a97b944000e43e045111e41e9414fe046110e40bfe6a4fcfceb442e94042caca2e4d446aebeb6add3e90e42e9ca2ca21e092e0665110dd03111e90e06110e0440b0b4ca1e40b0b442fff4ca44a112e40e0b40a4ca2a2a0e40bfe6a4fcfceb0e41e0b404dcaca4d44000e40442a42ad44002add41e231ff2313f2306f2660e2192f224a11231121a22e0f24afe22cef22112e26aebeb2ca292d202d4e2022121d22001caebca6add22d0b0bcaca91e0bdcaca01eca40b0bca31afca0ca0cacadca0e20b,0x77f236df0a04a0a1210a4a230a1210a321a0ad2d0a1a22a0a0c246fe0a00770a0a20a20a20a20a20a2345f000a2fdf070a0a70a0a70a2a0a70a2a0add73c7e5fe7d7d7d3a77d3a66001e60a60a0a3e7387f01e0a60a60a60a63a3a0a5a2a0a0a030fe00a1e077345f2e04e7d9ae4fede4fe9a9ae4fee4fe3ad3ad3a1e9a0d0d0d3a0d3a3a23a23ad2d3a2076f0e3a076f2d2a622a0d202020202020292fe18fe01e20e9a2dd2dd23ad2dd22a80fe2a622a030fe2002dd22d230fe29ad1e9a010d0dd001a966060606060600e6d962a6600d2e62e092fe2e00e9a6d6d65a6d62a663e00c1e600d062e09ad9a9a0a7a0ad0ad0ad3a0a0afa90a0104a0108a0d3a001a91e02a0a1e046fe0e600647fe2e60a99002a0a0a00d1e0a4e0d0a4e0d6ae2fede2fe6a6ae2fee2fe9d9d9be00a20a20a20a20a20a22a6e0d5e0d2e0d0aee0dd717571747dd77887400d000a0a1772200e785fe34cf3e077a3c3c7a0e5aaefed5ad7d0e06d6d060a0a6785fedd7170cef71747dd776b87400d000a0a1772200cef0cef785fe4e070efe7addcdc3cd7a0e5ab6fed5ad7d02bfe621e060a0a67ddd5a85a0d1f5a85a45ad0e5a1a5a5a41e05a0e03e3a0d1f0d1fd1e5a992e03a3a5a5a3c5a7a5ad5ad5a5a90e5a33fe05a0e02e3a5a5ad7a0c3fd0c3f7a4e95a6e7d97e0d6e91e070a60a60a60a6990a5a1e7d00d1e0be72a1e03e7d7a4d0d2f,0x9a9a3a59a3a8d83ad93a33fe61efa993ad1efa3a3a63a63a63a63ad2fe63ad91e3a1a3a3a1a0e3aecfe3a9a3a360f3a356f93a33fe63a9d90e3a0e92e3a9ad696969690e0805080d0e07b91e09900d900e9660606061e91e0ae63a3e03e92e0dd3a3a0a10a4a0a110a0a340a0ad3a0a0a1a3a0a443a3a443c9fce0a2fff0a0efe7a0adcdc3c0a0a61e3a0ad0a0a00a0a00a0a2a0a0a000a0ad65e0add6164a61636dd661a1a66dd0e6d1e63a4f11e639cf6638af2e64afe0e62224f67a3c3c60a65a6d6d6676676616600e6d2e6d7760a3c0a7add66d3a3a0a0afa1e3a0a10a4a00a0a2a0a0a2a0a0ad0e0a110a0ad30a0ad3a0a0aaa3a0ad0a60a0a00a0dd3a3a0aaa1e0a3b6f3a3a0a2a1e0a39bf0a0a389f378fae0a2fef0e0add6164a61636dd661a1a644d2e6d4e60efe7a6dcdc3c660a65a6d616676676630e6e8fe0e602e64cfe0e626d76ddd3a3a13a4a3a13abb3ad0e3a1a3a66dd3a3e6ce3a0e63a3a63a63a63a63a3a1a3a3a03a3a03a3a39af0e3ad2fe63a3a004e3add0a3c0a7a0ad0ad3a3a0a10a4a0a10a8a00a0aaa0a0aaa0a0ad0e0ad3a0a0aaa90addd0a60a0a00a93a3a0aaad2e0a9ce0a90add7174a7178a7d3a771a3a66001e60a60a1e70e0a388f00a4e00e760a60a60a61e3a0a55fe0a0a1e080fe00a03e7de5fe3cd3ce5fee5fe3c3c3ad3ad3a63c3c0606060600a0e3c0a20ad2d0a20a20a20a3,0x5a901e3a19fe5a5c5c15a19fe19fe35a1d15a3d775a1a5a7b4bfa5a00d5a1a3a1a5a39af3a1a5a0e75a1a5ad7a5cd5c7a775c0e717fe0e7d0e7d2e0407f4e073a5c3a7a3a63a63a1f2e7394f3a3a38cf1e05e7347f5e0772e3a5c3a7a3ad3ad0efa3a3ad1e01e3a1e7dd7a5c5c3ad3ad3a75c719fe7d7d3e7fa3a7406f2e03daf3a1e07e3a1e792e03a3a3c3a7a3ad3ad771a0e3a33fe03a0e02e3a1e7d7a092fd092f7a7710e74a0e710e7374efa5a5bfe7fade00a60a60a60a62a2e7d0e3a0a5a07ee02e7d7a096fd096f7a7780e750e780e7d74efa5ad7fa2e0405f4e071efa000a60a60a60a61a2e7393f0e3a0a5a038bf07ee03e7d9a4df7fe9a9af7fef7fe36fe436fed41e9a41dd16d46dd6d36fe9af7fef7fe6463bdf436fe63a7f2e60402e436fe40475fe14fe06404d9a4d9a400436fef5fe4dd4d74fed64162bfe4d0e6e8fe4dd44d42bfe49ad1e9a0d8003300dd008b86606006600660606e60e075fe2e00efe9a6dcdc9a66005a6d6d663e035e6d062e02e9ad00d665a08050e0861e0d6008800d300dd0088042fe0e61e09e63e0d64e0d6a4df0fe6a6af0fef0fe949d92e01de0d2e0d1e06a6af0fef0fe6a43cbf3bcf493aff3a6f92e0d0d0dee0d6aeffedeffe6a5efa1e050084e01efa03a3aeffe3a6a3a3caf3a3b7ffa3aef1efa1a0dee0d2e0fa2e0ddae0d9aecfedecfe9a6969d696d94efa3a0fa95,0x17d2bd31139427ffa419f1efadd6960d940bf3eaffafa72fe7b3a63a63a3a1a241f1a39df38ff368f7aefe7d0e972fe92f9f2e37a7a0e2f0e2f5a1e39e00a60a7a1e33a3a0a5a1e003ee7ea4a1e7da12e3771a1a1e7dd2e077dd1e72a2a4e71e1d00ee13f9f9e805ee176e81e01e1de80e131e13bfe50fe9e1310e70e1d097fd097fd71753e7c5fe7421f418f7788740af409f1e03dcf000a0a177396f38ef5e077a3c3c7a0e5a416fd5a37c5fe0e0674fe6d060a0a61e704ee1d882e71a882e13e08e80003ee11e006ee70e34d26fe333efe3efe26fe26fe2b0e34ea3efe0e34da10e347741a334d3343efe26fe26fe00e33f0f32b2b03d6f034133dfe338a8a26fe8a3efe0e33c0f1ebb8a2b34d31334037bf8a0747474474474747414733474747474d26fed26fed726fe73efe0e7c5fe1e7420f417f7740ff2b70efe7addcdc3cd7a0e5a415fd5a17d408f41e03dbf002bfe43e00a0a8a77395f0a60a638df9e07d17fe5cd5c17fe17fe5c5c03f8f03eff017fe5c5c17fe3d2f3cdf3bff3b9f037af36ef075c717fe7362f7358f347f007300f07225f7197f17fe5c5c17feddddfadd0ddddfa7770fed19fe5cd5c17fe17fefa0e5cfafa5adfafa5adfafa19fe19fe5c5c03f7f03eef0fa5a003d5ffa03a3a5c3a19fe3a3ccf3a3b8ffa5a3b0f3a3a8ffafa3a3a379f3a05a5c5a19fe5a361f5a357f75a70fe5a7fafa990,0xbfe0efceb45e99e0ca2ca2ca2ca21e99e099ce05dfe04a0e010e030e015e93e05efe0e02a3e045af1bfe454f1bfe37a1446f17a343df1bfe7a436f42af423f41cfb1fe7a1b1bfe411f1bfe40df9a6a9a3ecf6a1bfe3e5f6a3e0f9a6a7afe08fe6a3d4f3cff3c4f3bbf1bfe3b3f3adf1bfe13a3fa9fe7a17a3a0f398f6a392f9a9a36bf6a7a364f7a35af7a34ff7a1bfe7efebc7a7efe7a7afe6a302f2fbf6a7a227f7a199fdc06ee0efe2e7a0efe0efe1edc13fe459f13fe453f13fe5edc33b447f1445f444f13b440f343cf43bf13fe3b435f429f422f41bfbefe3bfb13fe410f13fe2edcba40cf3fafba3f3f3ebfba13fe3e4fba3dff3d7fba71fe1cba1edc3d3f3cef3c3f3baf13fe3b2f3acf13fe13a2fa2fe3b13b39ff397fba391f37cf372f36afba3edc3b363f3b359f3b34ef3b13fe8ffe4c3b8ffe3b71feba301f2fafba3b226f3b198fddfafa94fefa588548848428ffa41af1efa44fafa443a3a3b1ffa1a9dfe1a39ef390f369f0e94940efe7addcdc3cd7a0efa94fe8d87747783415f40f5fe64600460a0a6d77b6fe7a3c3c7add9994fefadfafa9511572b711416f1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 820 [0xc6812430508081243e8071243e806758e1243057d2d1243057d2d1243e8050812430a4e57124370d057124370de80508781243e805081243e80e9508c8d12430571234d43057581243e805081a9243e8050814b24305714b243e8050809124e8057181243e8050849243e8057491243e80508243e805c57c81243e8050868124e805708712430771243067f97124305087124302950878712305778712430508712430e95087127930578871230577123b80571b712430508587124305087124309850871a924305080971243050871243aa05081871230571871243050871245b30508718923057497124305087c812430508687243057687124305087243e8057714c24307712430ac71fc24305771fc2430508993f12430571243042d5771243042d508593f124305784d12430571243d3d0571c124305771c1243050871236d4305080839124307391243067f939124305083912430295083978124305083912430e9508391243b80508391b12430508583912430508391243098508391a92430508093912430508391243aa0508391812430508391245b3050849391243050839c812430508683912430508397243057397123057124293f3057e4e1243057e4e391243050812430093f57a9d1243057a9d391243050840d124305740d3912430508124357d0571242830571d9d243057e83f3912430508fa3912430508,0x6819a2430508d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 2262) (nx := stop_x_7) (dH stop_P_8 1115 5671 [0x40a1afe1afe20a20a20a20a271afe2e7d2e7d5e719bf0dee0ebfe00edfe5e0d3fe0e072f8f0071e36dfe6a6a6dfe6dfe2e2bea4a1e0da6dfe2e3001a0e0d07ee08a8a6dfe8a6a3ebb8a2b00d0d02a02a16ee009ee8de19e81e01e1de80e13bfe50fe7e14efe11442e02022e022020203e21e9a2026c2d2d02e2d2232205ee82e01a2e105ee003ee111ee02e39a9a0e1f0e1f9a1e360601e360608a28a22e8a28a1e6002020e320202d022bfe02e2ea4a0e32da14e31a332d3323dfe33d3322a3324dfe32442e020200221e02022bfe04e208fe9a21c1c9a22026c2d2d02e2d22122d9a4d0cbf44e7b9696969699099099a2aa242aa20eaa1e600202020292099d9233fe692e24a9a1219a4a2341214320e0fad6d22a22a235fe2992444e020202022e02233fe02e2921e9a1e4202d02e29221a22d6a6afed6afe6a006afe0e04a0e010e0304e7b6c07b05ee0aaaa6afeaa6aaadaad2a2e0d06cd0e7b6c15ee00efe0edc3c7a4efa5a7710e74a0e710e730e75bfefa72efa3e042fe2e01efa1e070a60a60a60a63a3a0a5a2a2e755fe0047fe07ee03e7d6a0a3fd0a3f6a6a0a3f0a3faadaadaa8e0aaaa2aa2aa2aa20eaa23e04a0e010e030e010e01a0e0d8e00c13ee0442aa2e0202020202023e01e21e9a1e427baa22daa221f3f00e2d220c221e42e02020202020230fe0e00e20222cfe21e9a1e426c2d210ef00e2d222a22,0xe60044aaaa4240e2483f0e408fe6a40e1c4421eaa4066aaaa420024a112e40eaa40a4aa2a2a0e42a2a0d420402a2a2dd41e2491f0e62e24a1123112aa2467f66221221abfe1e26a1c1c2aa26c2d1e64e2d22121022121aa1caa6add22d1eaa7b1eaa6aaaa01eaa40eaa48efaa0aaaa0e2482f0a0a8dfe444a114a0aa03eaadaa431131eaa0a0aaacaca4cae3feaa4ca8dfe2e4208fe6a20e1c0e426c2d5e64e24a11231121a2466f662e232212202231e2dddaa6aa2aaaa2e290e24a112bb1121a1a22464faa23a3a4e2aa2aa2aa2aa2aa202aa4e21a2202202235fe22ddaa1caa6aaadaa40e6aaaa9d4eaa0aaaa290a0a94a114a8a118a0aa03eaadaa20eaa90a0a1eaa999ad2d920220481f002e9a242d26c2d2020045bf223e02020202020247fe0e00e200e22e02a21e00c209ad9a9aaa6aaadaa4aad0eaa7baaaa01e64eaa4e045dfaa3e060606061eaa0e0aaaa1e00caa3e02eaa00442201e2047df2e01120e00e122020202e2006a1c1c2006c2d21e0477f05e23223e0101442200e23e008fe6a20e1c22006c2d21e0471f05e2020200220022020202e22e0121e0320440e02207b0e247cf01e20020202027b7b2207b2202e29226a1c1c1e421e02246af03e20e7b220221e7b22d6a1afed1afe6a5e900e1afe2e0d3e906a6a1afe1afe6d6d61e90d10ee0998e0f6fe02fcf0e0d7a1afed1afe7a7a1afe1afe5a45ad,0xa4a230a1210a321a0ad2d0a1a200a2a22a0a00770a2a0a0e70a2a0addd0e9d0a990a0a1e9001e72e0a48fe0a7ffe0ad0ad1e90a18fe00a0e00a4e716fe0a0ad7ffe77d48fe77d7d1e900770e0a2e72a0a7ddd0e90adb0a7a0ad0ad0ad90a0e90a0a18fe00a0e00ad0a990a0a3e9005e716fe0a771e0a4a4a70e1778a111e900745fe0e0a5e74f2fe4a8f446a9a49a6a9a6a44a0f49cf4f2fe497f494ff2fe6a9a9a6a1e46a46a4486f480f6a7afe6a82fe6a6a46a43414143486ae0fe4469f6a840efe7afe6a463f6a1416af3fe40bfe82fe41c06ee08fe6a1408fe08fe2e1c46bfe4a7f40e1cba4ba4a4f46bfeba4a2fba1e1c449ff49bf46bfe496f493f6bfeba48ff48bfba2e1c2e4ba4ba4485f47ffba71feba88febaba4ba44e1c4341414348bae7fe4468fba84dc71feba462fba141bafefe4fc88fe1e4aa40eaa495f7b90e45882e40e7bfafa4461faaaa0e408fe6a40e1c440e7b406642aaaa2e48443440443446a1c1c6add990e47b7b96969aa2aa2aaaa0202947ef72fe9511502b0112110d2b231130e7bfafa72fe460f1a1ab5fe99440042e008fe9a41c1c9a4400aa4d4042aaaa4470f443e040400e400e4040442fe0e04042e0141e03402e9ad00d666c0e61e02e62e0476f60484f2e06060e0161e0360e06600660604e6009ad69696969006001e6004e62e01e92e060606061e7b61e0fa60e0660e0fafa3,0xd0ad1e90d1e0bcbc7ad8ebc0a0a7a1e7992e07e71a7f2e74dcf0e755e91e0774b3f0e74a0e74c4c2e7d2e4c5e91e0d6e9001e4c0ad0ad1e90d1e05e7992e07e71a6f7ea4c774dbf0e715e91e0774b2f0e713e72e337fe37fe40fe40fe9490e3437fe40fe40fe040332e908a40fe8a37fe0e3d1ebb8a90d8a0ea4a0e34da13e341a334d33403341334d3341334747434474474747474747434147334dd9943e90a0ad0bc37fed4c4c40fed37fe3e9014fe041e0d0a0a4b4f779001e71a5f1e7d37fe77d40fe2e7d4fe3e90074b1f8a8a71d4fe0e70bee800de17e89e7ea11e7daae81e00e10e72a3e7ea2e1da0eee83e132e149fe104e103e800dee102e13108e81e01e1bc7ad4c4cdbd7add5e914fe4d6f3e0d3e90a4b5f0ad0a0ad03e79001e71a4f5570e1773d4fe7d6e90074b0f110e73e35e99e07a0ebf0a7a1e31e91e003ee7ea4a1e7da12e34e91e077dd1e72a2a4e7d7aeefedeefe7a5e99e00aeefe0a7a0ad0ad9d1e91e005ee7ea4a1e7da11e7d31e7d12e90e077dd1e72a2a4e7d5b44fed44fe5b4a5b0e44fe993a3993a104ee901a3a001a5b03a3a05b5b03a3a44fe3a5b3ad3ad1a3a4bbf3a1a6e93a03a44fe3a5b3ad3ad03a1a3a03a1a3a03a3a03a3a1e01e3ad7ffe48fed48fe7ffe7ffe48fe48fe9d9d960606061e900a20a20ad2d0a290a20a9200a20a000a20a20a20a20a20a21e070a0a70a0a4a0a121,0xafe1ffe1ffe20ad2d0a29920a92020202020503f24f1f02298f0e21a9f24edf2afe04e7f1ffe04e0f04d4f1e9022a02a0a247fe92fe02afe1ffe1ffe2dd2dd29d2dd2002d2d22d3fed2ddddd2afe1ffe1ffe0d0d1e90dd9900a0a1e90481f0092fe0e066ac4a08c8c1004e5f111e90e062a2a0e07adbdb7adddd0e95a0a0a4e0f6fe06312f0ddd0adb0a7a0ad0ad0ad90a0e90ad0e918fe0a0d0a991e0a0e93e0d0a002e0a4a4a00e1008a111e90318f0a000a0a2a2a0e0d6a0c6fd0c6f6a5e90a20a20a20a21e91e0d6e90018fe7e0995e01a8f0aee02a4e02a4e0dd400d0a0a200e77dfe4fcf747df01e719ef5570e1774117874c3f70e2110e77adbdb7a0e5ad6fed5a1e0d0d0d0a0ae9fe77dfe352f7ddd400d0a0a220eff777dfe774fbf001e719dfbc7ad4c4cdbd7a0e5ad8fed5a0ebfe020e02d0a0ab0fe7d57fe5709fe09fe1774117874c2f70e2110e735efd7d5b3ffed3ffe5b9e9d2e95ad3e93a3a3ffe3a5b3ad3ad2e9d1e91b56e95a8ce95a1a95a5a3ffe5a5b5ad5ad770e9d2e9d3a3a5aa0fe3a9fa5add41e01e3a5a3ffe5a5b5ad5ad1e00e5a47cf05a9902e3a1b55a03fe03fe85a5a4885a5a00e5a1e01e3a1e5adb5a7a5ad5ad0e5aedfe05a0e02e3a5a5afa5a5ad7ad9fedd9fe7a5e74e95a792e0d2e078e9000ad9fe0a7a0ad0ad1e7d75ad0e95a0d1e01b57e78771a5e71a5e02e71a771e9d6e9000a,0x7e01a6e0d3e900dd02ee01a1e0d5b95fed95fe5b1e9dae90e03a95fe3a5b3a573f3a55df9cefe5e9095fe05b0518f0510f99edfe8e9299f3a3a01acf3a1b56e908ae901a90fa90dd3a3a443a3a572f5e3a0a483f2e0a4a4a0a0e10a0a340a0e12e3a0a44e0abc7a0a4c4cdb0a0a4cfe1e3a0a000a0add1e0ad0a0a770e0a70a0a2a0a2ad0a0a772addddddd0a0a89fe54ff546f53ff52cf251ff2505f4f5f62626228f1abf619ff54a4eff0e14e9f4a8a118a1abffe4c5f1a224bdf64b6f0e14a9f0e67adbdb7a0a0a5ac0fed5a00dc1feddd04cfe89fed77e9fe778a14b5f1dd8a7710adb0a7add0a4afed3a3a0a0a91e3ad0ad0a0a00a0dd3a3a1e0a55cf3a3a0a53ef52bf0e0a71e0ad2e3a0a482f2e0a1aaf0a0a4a4a0a0e10a0ad0a0a2a0a0a2a0a0a70a0a4e6f30a0e12e3a0aca0a4bcf0a0a2a2a2e0add44dd0a89fed0a22bc7ad4c4cdbd7a0a0a5ac6fed5a0c7fec8fe2d0024afed504f4f4f6262667d7b0fe54a4eef0e14e8f4a31131acbfe4c4f1a226116364b4f11711d76766ddd9d9d1e9d1e3a920e94f2f3a3a92e3a54a9abab199bb1191acdfe0e91a9925e3adb3a7a3ad3ad3a3a9cefe920e91e3a73a3a7a0fe3a3a771a4bbf921a91a772dd0adb0a7a0ad0ad0a9d9d0a5e9d2e0a90e0a71e0ad0a0a0e92e0a4a4a0a0e10a0a8a110ad0a990a0a2a0a6e94e0ad2afe1ffed1ffe2afe2afe1ffe1ffe9d9d92,0xa580fcbba1e4c57df577f568f55ffcb553f54bfcbba542f52ff524f51cfba1e4c3b519f3b511f3b508f4fdf4f7f3bcb485f47ffba8ffe3b87feba29df3b229f3b1b2f1a0fd4cd5e4c3b34e1f13b14d7f33b8cbacfe3b4c6fcb83bfc87feba4c0f4b8f13b14aefa1fe3bdc8ffe3bdd999afe940e93a3a552f9541f1e949429cf1b1f5590e8994881e98444bff1a1a9fa9bc7ad4c4cdbd7a0e99afe9a3fe940e94d0a0ac6fed77d8fe7783948987747adbdb7add999afe9d0e9dd3e95a2f0e93ac0fe3ad3a3a540f97d6fe7d0e947ef9929bf1b0f5590e199d2b1e9111e93114e94bef1a1a9fa9d1dfe4d1efe1dfe1dfe1efe1efe949d41dfe1efe1efe1dfe4576f564f49551f548f91dfe1efe1efe2e49507f44f6f0429af0401aff44f0f1dfe94eaf1efe941914d6f2e94b7f94adf942fe75fe0d1dfe4d1efe41e9a3fe4dd4dd4dc7fe4d0e4ebfe4ddddd1dfe1efe1efe0e098fe3e90052ef520f990e075fe0e06656fe500afe0afe1004111e90e06110e0bc7ad4c4cdbd7a2e95a098fed0a0ac8fe1e0338f0d7adbdb7add3e914fe98fe0d2e90ac1fe0ad52df2e090484f1e0665500e10033bfd03111e90e06110e0d6a4d0c0f45e93e014fe3e906a6a0c0f0c0f6a4575f563f41e90d0dae0992e0d8e01aef8e018e049fe8e0d6aadfedadfe6a4e93a3aadfe3a6a3a574f3a55ef9550f1e96e0506f97e01adf01b57e08001a,0xe61fe065502e1a61fe2e1ad8e1a5c9f1e1a4a0a1210a4a230a1210a325e1a005c4f2d0a001e727272721e1a4f3f007304f0701ee1add761fe75757d71a1e061fe1ad1a1a3e75cef1e1a01a580a50a55d1e1a31fe1a0a1e1a1e0770e52e71a0e074e1a2e7d55d550aab0a5d0a50add5abab5d5507fe07fecdfe0a0ad07fe2e1ad7e1ad2e1a50a20a520a0e50a20e1a4f2f0a20a303f204ee1a31febe1a31fe1add0105050d01a1e0d1e1a00d00e1aec2e1a00e52e01a04f1f1e01a07a887ad88dd0d3e0d023e1a00d0d2e007ee864fe6e82e00aee506e86b5e8d07e81a9e8781e04e52e8774e864fe8782e01e53e86b72e80088d00e51a1a87ce87e01a004e8000ee80802ee007ee51e81e0dd08850886b06b1e00a0a500226b55083e080e0501b7ad21fe21fe8d7a000e80e6b81e0d1a1adcfe0e8d1b4d0e7f404ee071a21a21a21a21e71a21a21e71b77d9e0771a1e75a25a1e420e1a1e02d21a1a31fe21a1a75b2f5b5acf5b5a4f596f6a590f58bf5b5b586f6a581f5b6a57ef578f569f560f5b554f54cf5b6a543f530f525f51df6a7a51af7a512f7a509f4fef4f8f7a5b486f480f6a7efe7a81fe6a29ef7a22af7a1b3f1a1f34e2f17a14d8f37a85bdbfe7a4c7f5b87a0bfe81fe6a4c1f4b9f17a14affa7fe7a0efe7efe7a4c09eebc17addbc7a17abcbc1e4ccb5b1fcb5abfcb2e4cba5a3f595fba58ff58afcbcb585fb,0xefb555ccf5ba3e21fe3b0e53b5bef1e53b9bfe0efb54f7fbaba3b307fba3b0e53b1b5f3e35e2c9e07a887a1e32ca5fe1e2c1e01e733de7ea4a1e7da12e3772c4e00e7dd1e72a2a4e71e1d6e86e15f6f5e8005ee176e81e01e1de80e100e1d8e1310e70e188d3e80e73e8783e04e50e8784e780e0573e8372e80e0551a1a82e709ee82e103ee003ee11e006ee70e34db8fe334ea50e34da10e34774ce6b30e58800e35edf0e3403d3340e6b2e50e37c0e34d31a33455d3f0e6b505cbf5074742e372e3141a37334747474747474db8fedb8fed78750e750e71b5d21fe21fe8d5770e56b6b71e6b57e00a0a5775d9f5d55d7f5d2f6b55750e72e54e750e057dd08050d80034008b0082e050065d1f8b5582e0804f6f1e0501b7ad21fe21fe8d7a00d0d3e03040e8b0e8d1a1ad1fed0d2e09e50e0551e0d500e500d501e5055054e0be52e0d5052e050e050d6a0a1fd0a1f6a5e7b5e01e7b0aaaa6aa6aa6aa61e7b0dee010e04a0e010e0300e7b0e01a3e01a0e05c4f3e01a2e0d6a8cfed8cfe6a03ee9004a00e8cfe0e030e015e93e00b8cfe0b6a0b5e6f0b5e0f95d0f1e93e0d02a12ee07e8286bffe6d1a1a882e1a5ddf5d8f1a5cff1a1a885caf1a4e82884f5f306f1e1a1b4f3e8dd1e8775e808d81a8dd80e7887e5256cbfe6d7e51b5521fe21fe5e5771e535d7f3e5d1fe506e52554f4f305f5572e57dcfed561fed8e561f,0xdd4b1a1a21a1a21a1b5203fe03fe822d422d86e4b21a5a5a223e5a21a1e22e1a1e5a25a25a25a25b7f0e5a25a21e1abdfe222e1a44d1a23a3a223e3a20e3a23a23a23a231fe0e3a23a2bdfe221a1a2e3a23a23a23a214df0e3a23a0e23e1a37a1e835fef1e896fe1b1b5f8f886a5ebf6adbfe7ab1fe7a5e9f6a0e1b4e5aafe7a57a5dff5dbf85d6f0e1b555cdf56a7a1e85bff2e896fe0e1b84f8f6a6a7a308f6a7a0e57a1b6ffbbe1b81e6a1e57a7a87a7a881b1b6e21fe33b604f5602f553b601f35fdf5fcf5e59bfefbfb21fe55ba5f7f55ba5eafbaacfe3bbefe3b5e8fba0efb8e5a6fe3b53b5def5daf55d5f0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 814 [0x3057491a124357491a12430508124305c571243b3d0571200d30561200d43057491200d3057491200d4305081269305612469305749126930574912469305081e6d243057c8124305708124305c7124305c6737e1243057a3e12430571253e4305778124305c5081243b805c5081a03f24305718124305c5081a24305c574912435c5708c8124307c81243067c8124302950890dc812430508c812430e950888c812430508c81243b805081bc812435758c812430508c812439857c8124309850809c812430508c81243aa0508d4dc81243050818c812430508c81245b30508c81892430508c824305c57c812435c57c8124305c50850dc8124307c8124306c71a12430571ac81243571243ca057c81243ca0508bc1243057bcc8124305081243a3057c81243a305088c12430578cc812430508c8125fd43050849124305749c824305749c812430508086812430768124306768781243050890d68124305086812430e95086812794305086888124057586812430508681a92430508681812430508681892430508681a1243050849682430574968124305086824305c5768124305c50868c8124305081243a8d057681243a8d050853d124305753d6812430508124307bd5768124307bd508c3d1243057c3d681243050812c0d430576812c0d43050840d68124305081249b3057681249b305085ad681243050819a243057,0x491812430508491892430508491a24]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 2262) (nx := stop_x_7) (dH stop_P_8 1548 4913 [0x8848441e80e4885e5a445a1e83441e863cf81e5a45a45a114881e38e58851e30e6b558823387c4e5252588231e81e6b8d8fe2b6fe2e2ea4a3388da84e36b330332d332d3322a3320e844d6b22520e8228501f20e58823428d826b262ef261cf2e2881b5203fe03fe80e42d6b202d2e23e8d6a2ffed2ffe6a4e95a1e0d6e9004a00e2ffe0e030e015e93e03a2ffe3a6a3ad3ad0e95a0d3e0d02a10ee0dd41e05a5a52ffe2ffe5a4885a5a00e5a1e03e3a5a5b5bd4e5a1e95a5a0efa0e3a5a5a2ffe5a6a5ad5ad5a5a62df05a0e05afa3e3a5a5a440e4b0e490e2500f91e24b4b24b1e4200d02dafe65e2588448820e05a2e29220e0d9a27fed27fe9a4efa3a4a3a0e27fe3a4a9a33a1d13a3d93a5bfefa42ff3a1e03a0e9a0d9a09ad0fafa0fafa903adafe7b9a3a27fe3a9a3a63a61e3a1a3a60df3a1a3ad3a3ad9a3ad03a27fe3a9a3ad3ad0e3a9903a3efa1a3a93a46af03a9309f01e3add5a27fe5a19fe5a85a45a70fe5a5a005a5a44d5a05a5a223e3a19fe19fed1e5a991e5a1a1e5a30bf93a3a5a5a27fe5a9a5ad5ad0e00e5adafe65a61bf02e3a5a5a440e0221e09901e24b4b24b1e423e0d04e2588448802dbf90e0d201a1a2007b007b20d55d555e1a6ab656564b1ad9e1ad5e1ad1e1aea5d5ab2daabdab52d3dd52d5d5325e1a06d2d6021abdfe1a5a25a25a25a20e1a5b7f1a1a4fff5a25a30af23e1a158f9e1a,0xadd0021a1a200e21e51a0e2503f90e20e588248821a1a22d1a21a1a0e2d0e2d0e24a112650f11202634f022625f622615f222a2a2e260df22d22d2235fe22dd1e01a5588048804e1a00221e0991e01a00d00d1e4b1124b1123e0624f0201e1a0e0d22d220e01a1a4405a5a485e5a445a1b5403fe03fe80e41e5a1e04d240e1a4480e5a882e40e5a45a45a1140bee8d04ee522e864df4e864fe8630f261ef2e200ee8d97e81a3e81a1a2e80823e823e864fe8284fcf234cf2e21e864ff822e80e02623f2e25e81a0e8646f0e8d088dd4e28320e811a1a0e8112ee85a5a91e845a008ee502e82c3e84775a5a45a45a45a49e82e0848840e80e42e81e71e5a45a45a45a41e82c441e80e5a45a45a1148844002252255250e24fbf0e21b5203fe03fe822021a1a2263bf6b2202d2e21e51123322640f1220e02622f4e23221221a223221e384ea53384da83e34ce2c5a0e5884b2e3403d331e4b2e548841a4d3d31a31a3340e54b4bd54b5a45a448d1e34741a31a48741a3e5a45a45a45a0e41b5403fe03fe80e49e4b5a4d421a41a5a5a4d2e41a4485e5a445a5a884647f44834482e5a45a45a45a40bee801ee19e8d6fe2aefe21e19e811d01e1dd1e1d2e12a2e16b1188d823e8228502f0e21e8d822e8262ff261df2e25e8d88d088dd88d281a1a2886b28320eee86e1d2e105e85a0bee172e11a2e1d12e5a45a41e15e88e4b84,0x8ee12a37e13104e87dfe285fe22e5122e10e01e802d05e102e81d011dd3e10e8448848671f0e1b7e5667f5660f40e8441b1b896fe1b88509f4fef434ff30df42a0f1e54341e8341b96fe1b639f632fe0fe462cf621fd5fe4619f60bf1e5f1fe40e8fb09ee1b881b1b6e81e03fe48848670f0efbbe5666f565ff2e03fe440e844fbfb89bfefb88508f4fdf434ef30cf429ff1e544e03fe4341e834fb9bfefb638f631fe7fe462bf620fd0fe4618f60af1e5fafe40e80e4040e02e50e4507f90e4551b5403fe03fe81e48b544d8b45542552d0e4d4425112e404637f044628f6446110e4344d42d443420e83e02e81e0800505e83e01e58e80e021a1a0080e0800d21e0d5a1e05e8d1e81a88440e8066ff803e588d8088d820e8000e9551e8d85a3e8d821e80e06601e5880e4880e4b1b5403fe03fe80e41e4b8844d421a41a4b4b40e844994b1e4d44d1e44b4b882e40e04b44627f4b40044d44d4400e4b11488d6a79fed79fe1b1b5e0d001a79fe1a6a1a66ef1a668f0e01a3e01b00659f1e0506f6e01a0aee00e4b79fe4b6a4b648f4b63df2e061ff00617f4b1a1abbfe607f1a1a2e05bfe070fe0088d8821e821a2e8228505f21a1e26e82636f66221221fdfe229e808d228d288d288d20e81d20e8155d1a221a1a1b5203fe03fe7e52523e51a221a504f1e21e50e24a11231121a2635f662616f222e1a3221221223221a1,0xa21e0de701ee37302ee7d9b3e72a377d55d1e51e855333e6b1e530e50e36b6b58853553d2b0d6a7fd02b0e6bd6b2e57c557c1e568ffbb55d2b5d0e6b55d5d588531e56b1e51e6b563bf0e6b550df487f353f30ff2a1f551b7f335887ebb069dfbbbbd5ebb388d88722bbd538d81e31e83e36aef3697fbbbb5530e8d6a3d0a0f35e91e036e906a6a0a0f0a0f6a3dd31e90d09ee04a0e010e030e015e93e0d0e02a8e00e300d3d20331e0d6a33d0a0f330093d1e31e0689f3688f30351100e3080d00e2112e03dfe30d9a3d3afe9a9a3afe3afe11fe311fed11fe4a619a164a9a1e0163311fe6ddd611fe11fe60603606306d0d60339a9a3afe3afe636d611fe6d61668df616d66d66d003afe09a0686f030654f011fe0016064efed0471f6630ef0622cf063353afe3afe51e311fedd11fe33dd0e3d1210e20e300200e2d9a33d3afe1e311fe3d31e03e363687f3686f3d11d3e53113611531136d651e139b119b1311d2d121d2d1251123112525bbf250cf662222bf11162f24a8a1e14a25cfe328bf3119b9b1321a8ad2d8a1a206d2d6023325ffe22a21e10e38a1e28a28a2110e2d521d14ebb2d663322132218a8a11238a219b1e8a28a28a28a1e278e130e19b1e12121212311e21210e2114e25123e120e52d2d258fe2211e3221108ee8006ee108e81e01e1de80e149fe01e13bfe50fe9e131109ee801ee15e32e83e30,0x311816e2f1711432e1444a132e1d10e30e836b5f36a4f32e1314111e5d5227c0e51e2550e2552abab525521a1a226bff5299662693f227e5233227c3e5254e232268ff221a223229e5d110119b4e58a8a0e17112518a0e11e8ad8a8a3e138a8a0e5998a6a3f8a692f8a8a4e11e58a8a08a0e02e58a1158a8a000e58a1e000ee5008a8a2e038a0e02ad8a0e02add22dd20aaf201e2110e2ac528c8c12202526bef26b4f0226a1f622691f222a2a0e20e51123322d12282d214e232268df22d223228e1d5116b1e522119b1e51e108a8a0e1d1011d12518a0e11e8a0e58ad8a8a3e138a8a0668a690f8a8a4e1dd220e0551103301d10080d01220015e012fe4a206fe06fe122001a26bdf21e06a0f03e20e0322d220e01117ee8003ee132e1d131002e82e301e15e8de01e19b0e70e1212121202ee76ccf7a16c8f12d7d7826bbf20e02e21171e1d0e1dae85e09e12e04e81e02e5142e1d44001e81e03e15e35dd50e3d4e52522e3d5525bdf250ff2355f2e20e350e36baf0e36b0f0e3699f0e368bf30e50e353e36e57fe1e522509fe20e09fe2e33e81e31e09fe1e38dd81e1311d0e1212121209fe112330e1d8825bcf250ef2354f2e2ea09fe2e383326b9f3326aff332698f33268af20e13320e13e35e2c9e01e11e31e2c1e01e7301ee7ea4a1e7da12e3772e2c5e00e753fe52fe1e72a2a4e77a0dff0dff7a5e00a20a20a2,0x5e50e10e00e1050e01e1d0d3e0d024e58113e028ee81e03e72a778872e89e707ee801ee13e70e85e75e12a00ee17175e386faf6f3f80e36eef1e51816e5f16daf2e36d2f8845bff8512f435af42a3f1140e380e36c6f0e36b8f0e36acf0e3696f30e10e310e301ee57fed357fe309fe32e84083f0e341e09fe46fcf0e3486f9f6f2f81e13116edf1e51816e4f16d9f09fe114340e16d1f8845bef4511f4359f42a2f114d09fe1e3483346c5f3346b7f3346abf334695f30e13343e19e2b1103e1711231e5132e12c10e30e89936aaf33e133d13301e81101e5130e133000e831e00e138e8001e12e0d30be8440e10883e1011203e52e12e01e806603e1dd1e56b000e7c6e9f6b55053e01b56cff22fe22fe86cbf5001e6b1e06a6f069cf0694f55c4fe0e51103300d1006b0e0d200d13e0321e0dd1e0dd5885388300552e80807c7c52525508800202510f356f1b56cef15fe15fe86caf50099d3626a7f669df9921e6b6c1f6b6bcf9906b2f66a5f669bf061a1a6882e51151e7c9e9b0a1140e7c40a40a49b1141e3141e7c2e349b3e340e1ce9b2e3173e315cfe3341e11e21212110e25123e120e826b6f6622e13223e19b0e8a18a18a18a3e21d215e7c2e9b5511500ee7c9b9b1216e3f9b9b12511275e7c20a20a29b9b111b8f26cdf516c9f129bd3e7c26b1f269af23e9b324e1d0e1d2e1d88116b883113d1103111e30e1,0xe0da11e0300e15e90e08e11e900d012e0d02a8e09907ee0ce5ae806ee108e81e01e1de80e13bfedffe7e1685f11ce5109e808e10e00e86e06e81e1dffe01e150fe02e101d11d8e51156ffe11713f8dd8e5181d1d5115d11684f8656f5c0f8516fd74fed2a4f111bafd11d8e560e165536111e086ddd60e560e16506ffe60e16d086d0d6809e16161670af616d616d616d00105010683f0655f080036064dfed516f0477f674fe6310f0610609ee806ee1d8e8515f235bf21e1de80e149fedffe7e1684f1109ee8ae101e80202515f235bf26e81001d08e1683f11cee52e1ea2e1da7e159fe9e50e1d0e10ce52514f6621e1170f12a2e1311e38e51101e30e6b01e13119b0e121212100112330e10e02020e02e2ea4a3311da14e32e6b33203323dfe33258fe20e13320e17e82e1709f2e1707f6e803ee1333e16d2f2e87a47a47a410ee10aee86e1708f2e1706f1704f6e80fee1333e16d1f2e83b43b43b41e108ee8005ee58e87881e01e504ee8702f0e805e50e870e81a8d11d7e82e00e12e08e5180bee010e04a0e010e030e0702f0e01a3e02a0e06fff6e0d11d115e92e00e13e04a00e10e0300e15e90e08e11e93e0d02a8e09905ee03e1d5e801e10e00e101e1000e1080e05142e1d44001e83e11e09e8d063e09095e8088001e80e02e809e5000e82e080e02eee50e180e16fff0e109e172781e072e172e12a19e51e0,0x1e1d0e1210e2121e5221e1d125e5214e26e51723f01170ff64e2170af21e1d25e1003e1d105e500e10e00e54e06e51001170ef03e1001e1d011e0109ee8de15e32e84e309ee16d5f3111e85e02e12181e011ee7d10e77e8100170cf02e13376d4f7d7d0e1d4e81e08e13171e81e02e5173e170e81e07d172e18e81001171bf03e1716d0f7110ee88e06e88e16e81e03e73e870e89e71eee505714f1cee53571e5646f1e5517f488f35ff311f1e5d11d7e8d50d10724f111e98e5180d100105010685f0658f657f5c1f082e0101bbfd11d8e500e10e0d00e15e90e0ea4a1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 := dS 808 [0x124305081812430e9508181279430508881812430508181243b8050858181430575818124305081814309857181a9243050818d4d1430571245930571812459305085dd12430575dd1812430508124307b5718124307b50861d124305761d18124305083c12430573c18124305081243d9057181243d905081892430572a1243057182a1243050821d181243050817c2430571817c2430508fa1812430508081245b3071245b306781d1243057124c5d30572c124056781245b30508127945b3050858145b305772d24305672d1243057db243056db12430570818924307189243067f918924305081892430295087818924305081892430e9508581892430508189a9243050818945b3057f0d1243057f0d1892430508a93f12430571243076d57189243076d5081efe24305762e12430571243d5d0571812430571818943057181892430508b8d12430571293d43057081a1243071a12430671a12430295081a12430e95081a1243b80508581a124305081a1243098508091a124305081a1243aa0508181a124305081a1245b305081a12ad243071a124303ad7124324d0571a124324d050847d1243057124a5d30576a1430566a12430571a6a1430571a6a124305081b2d430561a1b2d430571a12b2d4305084908124307491243067497812430508491279430508498812430508491243b80508491b1243574912439857,0x18781243050890d18]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 2262) (nx := stop_x_7) (dH stop_P_8 1846 4970 [0x311300fe1103110cc06000fe0a0e10fe0a00fe230a78fe2d0a32cc0ad2d0acc200ad2d0a000a20a20a20a20a20a21e070a22df0a70a65fe0a4a0a0e10a4a230a2a22a0a321a0ad2d0a1a200ad2d0a00770a2a0a0e70a2a0a2e300fe00fe10fe10fecc0e3cc9e01e73be700fe10fe10fe00fe1e33a3a0acc1e01e7d00fe1e7d10fe2e377cc0e7d5e03e72adefe77333a10fe3a7a333a41e3a1e015e3a1153a1141e3a1e03e7d577d17721e3a1e01e7defe11e71e17d13d135e1a4a11031100e1a000ee2a00104a0730f106c7f31e1a1e01e2a1e30e5115a1e39e06e1d51d5a1e01e7301ee7d4a1e7d11e76c7f3771a0e7d5e00e753fedefe2e78e1d5112c511e09e51e00e18e75170e1779b170e51e0752fe17d16e79e8ce172ef8e851af4364f41e10cee80e172bf726f1e1721f718f9e137e19e86e173af2e808ee172df8e8519f4363f41e1de80e172af725f1e1720f717f9e132e140e100e101e8445142e1000e842e12e46e81724f0116ffe62e14410e011d1101e5103e100e802e1d01e10e00e84e06e810011713f011703f02e1014e8004e50088659f82e00e80d803e80e0d500e53e07e81e0712f00e51a1a808001e8d080e07e805e807e58088020288518f360f3e8991e8714f64e899088711f60e51a1a86b811ee50a20a207ee177e5be132e109ee83e10e82e1735f6e179e80a20a21e11bcf2e159fe9e8de19b11,0x2e16f0f0a0a9b10a0e80a765f0a75ef0a751f0a0a4e11e507fe5e52e3a0e5abab53a5221aa5fe3a3a1e59663a750f3a3a01ee5fcfe503e3a771a74cf3a0e51a7729e5d1104e5114e0a510a3e10ad0a0a3e170a0a0e5990a75df0a74ff0a0a4e1dddd4b4b011012e0ac4a08c8c100201a076bf2e074ef202a2a11e07a117a41148dd8116e074af02d0d0e08e1d5112c1e5101e51e10115e0d105103e100e50d11e02a2a5e074df100e2a1e01e54e06e51e033520fe3e50e03e505ee737750e776af5e00e7748f745f1e773ff4a1e720fe20fe2e71e37e89e05e13a3a181e01e7101ee7ea20fe0e37780e7769f5e00e7747f744f1e773ef14e7d83d1e51e853a331e833a0e83a30e833a003a58803880d3a00760f4b03a3a02c2c02e53a83a31a3a74cf3a1a3ad3e3ad3a03a83a53a0e83a303a1a3a03a1a3a03a3a03a3a1e01e3a3358852e33a4e02e3a86e7d577d80e371e86e07746f3a7773df577877d6a3d0b5f35e91e036e906a6a0b5f0b5f6a3dd31e909ee04a0e010e030e015e93e0d0e02a8e0d6a3d77fe6a6a77fe77fe4b34bd4b4a00e77fe0e030e010e01a0e0d4e035e0d1e06a6a77fe77fe636d64b6d60074af02a14ee0d00fe3d10fe00fe00fe10fe10fecc3ccdcc00fe10fe10fe030d0cc0d0710fe700fe772cf73765af7cc1e000fe10fe10fe00fe378fe751f3ccddcc0dd022df7765fed13d100fe00fe11cc,0xe1a3e2a0e02020202020218fe0247fe02e24a4a1e14a23d1e1324e1a20e2a00262fe272720c2d9a0c8fd0c8f9a4e91a02ee0d001a0dee00e9a2d2d20e91a3e2a2e0dd2a22a22a22a21e1a1e2a04a4a110d1100e1a02a9e04a112d1121e1a0e2a1e0d6a4d0daf6a6a0daf0dafaa4aadaa8e0aaaa2aa2aa2aa20eaa2ae065efde00fdf0e010e04a0e010e030e065cf0e01a02a9e02a0e00c1e0d7af9fedf9fe7a7af9fef9fe5ad5ad5a9e07710e74a0e710e730e7d0e71a5e070a20a20a20a20a20a21e02a2e755fe7e765df6e05e71bdf75e386a781f4e518177af16a372ef2e37a47a87a47a47a17a40e38337a76ff337a768f337a763f337a75cf753f0e37a743f10e37a10e3ae069f2e7a6fdf3069f7a20fe32e8341783f141e20fe341782f148ba780f82e177ff0e30e5181779f1ba20fe114172df1e34843b43b43b43b1146fef20fe1e34833476ef334767f334762f33475bf752f3311742f10e346e1d17e2b1103e1711411335132e16b10e30e8993761f375af13ae1d5e81010e0881e11e010e05100e1006fbf10100e82e0759f100e11e0dd58854884b0050880e2c0e05fcfe54b5586e01b5015fe15fe8006b0991e0760f61e00e2c990e075ff0e0758f600e1a1e011d1e10e81778f0e133445130e11e30e83766f66378fe138e10e8a18a18a18a10e47716eaf36e1d88112c0e81d1103e181777f2e0a12e0a4a10a,0x84fe1e06feba1ba6d9fba65ffba551cfbaba36af0eba1ba1befa1feba78afba787fbafffeba6e50e93e53499e599369f94786f412fe5506fe06fe4e599500e52028390e5802420026e1914e93e1a992e19d192e11e97a9f190e1994e1a902029368f9789f785f9dd60e011e0551104111e91e64e012fe4a606fe06fe164a2e91a1121120e11e09e51010e0551e1002e10d104e500e18e00e11e21223e17a8f122e10e1a2114bfe7e21e12e1a10011d61e1001e151fe2110e2005e10e21212fe1206fe06fe3e1212002211222e123120e1220e1a210e23221e12209e2d11d115e1abe2a9e02a4e00e1001a2e0d2a00ee02e2a6e00e34dfbfe33e50e3d0e511040332e901e14d0e32e5178df1001144732f0e34040451bf04367f0e0114ea4a0e34da13e341a334d3342a3341334d3342a334d3347334dfbfedfbfed9900220e055111e013e90e078df6e012fe4ad06fe06fe1d4a2e91a1e021120e11e0be19e09e109ee0de81e00e17e09e1d03ee86e132e102e101e8006ee1792f5e102e1d2e16d8f2e81e07e1d6e513e03e1002e1031013e00e50e0792f1ae03e35e99e01e11e31e91e0ea4a1e0da12e34e93e0dd0fee0d55d555e1a5e003ee1a07ee04a0e010e030e010e01a2e0ec1a7e0d55d0e590eab0e9390e504ee906e1a00eee1a00ab050506d7f0065cf905e900366f001e1aac0e8c115e1a4a11061100e1a02e2ad6,0x15e1a0e100e154fe8e1d0e170e10e34d5e10e34ea10e34da6e13311332e130e1341e1a31e13341e2a0e36e2a0e30e2a9e12e40e1a431147334522f4370f41e2ad11d14a4a114a7cdf117c9f2e1a7c6f5e1a4a114a772f116def521f489f36ff314f09ee1a3e56d5663366d5668b0e50e650e60e54e67c3f60667bbf64520f655611566060e56d662a662a6631e6d662a2a0e6d0068e1d51995102e5105103e100e50d103e51e10e0d01e13e07baf14e008ee1d1abe13e1a14bfe6e11e1a2e17b9f17b3f151ff66313f1e11e1a5e106e1d11d115e1a4a110d1102e1a001ee2ad4a7d17d1170e1a1e071e2ad11d115e1a5e01e1a0001ee2a7710e74a0e710e76ddf74e1a5e075e2aea4a1e7da11e7370e10e72e1a5e00e78e2ad11d115e1a4a114ad11d1e1a2e2ad9e2a4a114ad11d1e1a51efd110f8bfe1e2ad11d115e1a4a11041100e1a02e2ad9e2a4a00e104a2771f00e106dcf24e1a251ef045df036cf08bfe05e2a4a0a0e10a4a230a0e10a324e1a2000c246fe0a008e2a1e57b1f111e5b6e51176fe86fe7adf1137a4f1e136a55c9fe6a798f5b56a0e1ac76fe86fe6a116daf6a660f6a551df6a6a36bf0e6a111bffa7fe6a78bf6a788f6af4fe6a06fe04ee12fe6a11e6a112fe12fe6e52e06feba7b0f111ecbae51ba6cfe84fe7acf114e06feba7aaf37a3f7a2f1ba79ff179df13ba55c2feba797fcb5ba11ba8c6cfe,0xd1a1e90eec0e1aec2e1a9020221a537f380f5abab5d55d1e9d1a23e1a997f1f7ecf7dbf7d7f12fe0e06fe115e1a9e09e2a2e00e4a00e10e0300e10e02e1a0e01e2a0fee0d38fe4d2efe38fe38fe2efe2efe0b40bd0b38fe2efe2efe040d00b0d0b0b20b20bd2d0b20e0b2020b0020202020664f25c3f02536f045bf2373f37ff022a5f0e2127f238fe38fe1e2efe4a2341214320b0b662f2dd1a20536f02a22a2a1fdf1f5f025efe22a20e020ceafe2dd2d0cdf201e25c2f2237ef60e238fe2efe2efe2d1120b2d218fe020e2a5e238fe2efe2efe242d20b2d2ca2007ebf220eafe220e09ad2d4b20220535f002e9a2d2d25a2d20200d221e0ac4a08c8c100dd00d1001a1a00dd00236f00377f20e00c20d7a69fed69fe7a7a69fe69fe5ad5ad5a9e00a20a20a20a20a20a21e07710e74a0e710e730e7d0e71a5e00e72a0e745fe7e7663f3e05e71c0f1e7dd2d4b2022002020202020218fe022a2a04e202237df02e27a69fe69fe2d2d25a2d200e262fe0e27227d6f229ad2d0b8f20220534f622e9a242d26c2d66200eafe220d224a112d1121a2d2114f6201e20e0be17d0f51e11bae51ac9e55e17adf7e57c5f17bff2e17bdf17b5f1525f9a9a317f23ee17d3f2e17d1f2e17cff51e1fb00ee518cde55e17acfbe57c4f17bef2e17bcf17b4f1524f48bf372f316f5e1dde17cef2e13e1a09ee11e1a523f48af371f315f9e,0x82ff1161e1a2a2a2e07abf2ad2ad078f3e32e5341d14ea53314da13e345334d30e5115341d145dd51e12a3341e133d1e32e5145afe341fe3313341e6fe178cf51144734f0e34545c8f434d4733453df52af4386f376f42a6f114d9add9addac5d8c8c1d5225806fd566112a0dd2830f206df06df1dd22ad12d11791f22020253cf385f511582df1213425816f803f52e178cf791f47eef7ddf409ee8de19e8c1fe6621e1de80e154fe2e1d0e175e1212e21e1d124e5214e26e51d61d2e21326e1d07ee86e12a2e101d6e80dee172e1d2e16e1f2e8528f48df375f319f5e1d8e512a1106110112a0e1d3e50e1790f0110e253bf384f1e131e6fe1e1820f120e580e1790f7f2f7edf7dcf7d8f1e33e51e361151e36d650e121e30e1212121251120e3252d1fe2c7fec8fe2e8fe62e2ea4a0e32da14e31a332d33213351fe32d33273329ad2d090f662e251123421d1252802f214e2ac4a28c8c122e6fe21a2d20e1d3e20e1d55d554e1a92e9a5599d6e1adce1a25abab2fcfe5520e1a2cefe92d2fe9a2e2551219a523d1e5321aaffe1e1a992d2727235fe29ad9a1a21e1a1e21e9a2d5520e1aaffe1a20e1a4e24a112d1121a20e1a93e20e1ad55d1e51eab553d1e53d5e1aaffe1a1a5abab9d5598e1ad4e1ad6e1a1eecde1a5abab5775f556e0f7d662fd7ddd1a665f1e1a538f948cf381f374f91e1add5abab5d55d21e1a966,0x9ad5511e684bf92e652ef6ac568c8c1660656d0e681ef662a2a662200251163466829f16486810f2e640041e1622a62a3420e105e50e10e09e5113e06e500110e02a4e07c8fd09e5660e56562a1e682bf2e51e60066252df60e562a661e566366841f565e52e67fdf006dd500110ac508c8c10061e90e0853f84af99011008afe022a014e0511541140e982e13e0dd1e51a0e0852f0e1aec2e1a2e05885840f889ffe1a39fe1a64e1a3e04a110d1101a00eec1a00e1a3e01a1a09ad69656569000e52e61a661a1a1e6961a1a1e60066996588683ff886be1a6680ff1a61a1a1e67fcf006d11d4e5111a6115611d6d655112778f1121a25caf253ff52cf238af6251123834f833f1826f1321aa8fe280ef804f20e17fbf0e2abfe21e11e1a0e51a10d61d601e2132015afe8afed24e10e1a1e12121e15e21e183ef122e10e1a214e21e12e1a1d61182cf64e21321e141fe21e11e2ad11d112a4bfe2e1a2e2aec6e1a4a114a1e2a02ad11d1e1a4a114a1e2a777f735f116e3f6e2f1e1a53ef52bf48ef389f378f31af4a114a2ad2a3830f113821f3e1a0e2a7faf7f5f7eff7defe3fe7d9f4e1210e2ac128c8c3e1212112211224bfe5e20e123320e1220e1a210e23221e12233e2d11d115e1a0bee04e2ad0e1a3e02e2a4a4a116]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 := dS 793 [0x81243b8071243b8067dad1243057dad1243b805084b2f124305712430dce571243b80dce508124382e057781243b8050890d123b8057123b80e9571243b80e950888124b80573c1243b80508197d243057e3d124305740d1243b805081243b89ad0508c4d1243057081b1243071b1243067120e24305712411d305782d12430571a2e2430575808124307581243067587812430508581279430508588812430508581243b80508581b1430571243f8d0571248d43057581248d4305081242b3057581242b305081a9243057b0d124305758b0d124305081a7d243057581a7d24305080812430987124309867ea12405601d12430571223e4305778124309850812794309850881e1243057d6d1243057081a9243071a9243067881a924305081a9243b805081a94309857c9e1a9243071a9243056e7124338d0572a3f1243057124f1e3057581243057581a943057aed1243057121a3f43057080912430709124306709f9124057097812430508091279430508098812405758091430570ae12430575ae1243057081243aa071243aa06762d1243057124395d057781243aa0508127943aa050841d12430571292e4305758143aa057c2e1243057a4d124305708d4d124307d4d124306778d4d1243050812d93f430571243035e57e2e1243057113e2430570818124307181243067f91812430508181243029508]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 2262) (nx := stop_x_7) (dH stop_P_8 2143 4405 [0xa324e1a200a490f2d0a028e2abe55e1848fbe51e6a00ee50e112fe2e1867f0e1865f0fee108ee59e1847f01ee51eba08ee50e106fe2e1866f0e1864f0e155066000e60e066060606060600e60e060e5611566060e54e60e067aff6603ee10e310e1a0ea2e1da6e13311331133113312ee11e1a1e031e13311e2abe1be1a5e1032e102e1002e1a006ee2a846f5e100e100d2e11e1a1e01e2ad11d115e1a9e09e2a05ee02a2a3e010e04a0e010e0304e1a6e08e2ad11d115e1a5e01e1a0001ee2a7710e74a0e710e7374e1a5e074e2a01ee076e2a1e59a1185bf9a859f9a51855f184df1105ff55105ff5848f1e176fe86fe77af116e5f5667f5cdf5543f530f9a392f9a31cf2a8f111c2f844f383cf83bf1182af1827f139a55a4fe9a814f808f89a0e112fe76fe86fe800f7f7fa9fe9a7e5f7e0ff3fe9a8c06eeac9a11acac6e53e8c85ef1185af5858f856f52e1854f184cf1105ef55105ef5847f1e16cfe84fe1e8c779f116e4f5666f5ccf5542f52ff48ff391f37cf31bf2a7f111c1f5e8c383af1e13822f559efe817f813f807f550e106fe6cfe84fe7fff7f6fa2fe7f0f7e4f7dfffefe7daf5e51a1e5ec2e59541f390f1e534839f8e59949dfe7e3f4ac558c8c5e5650d552a2a55220528283806f0e583246e11a11a1a961192e1ad1e15e1a90112540f38ff1e1d1d3e1d12843f1838f2e13e1a997fef241f7e2fb5fe,0xfe97e1a39fe9e1abbfe0e1a39fe3e1a07ee81ad9e80e1a5cff1a1a54ff6623e1a2e82e1aa8fe5e1afdfe1a07ee85e1a07ee11e1a09ee11e1ac0fe6629e11e1a1100e1d3e1d0e170e128ee52c6fe662e2ea50e32da9e53355332e53327332be52e1877f2e1871f1e58ae187e186ef2e186cf1e5854cf494f3adf322f1bee1881f2e187efae56e1876f2e1870f1e5800ee18be186df2e186bf1e5854bf493f3acf321f5e1d1e12e1aae11e1a09ee11e1a54af492f3abf320f9e15e1a0e100e1d8e1d0e170e10e34d1334ea10e34da10e3403ee1a2e12e31e13341e1a1e2a0e30e2a2e30e2a01ee142e311473340e1a4549f43aaf41e2a9e5118a8a68a8a04e58a08a8a4548f3a7f518a0e11e8ad8a8a2a8a8a2a8a8a38a8a0e58a18ad8a8a2a2a0e8ad0a0a8a8e199112e94a193e19d11e92a0a5e95e10e9d912a90a9040493a6f9d0a9d11d115e1a6164a61693e1a2e2a86ff6e1a2e2a664a114a77cf116e8f1e1a547f963a5f690e2a64a4a1e14a63d1e1364e1a67e2a6dd767d490f6d11d115e1a5e01e1a004a00e10e0300e10e02e1a0e00bee2a0cee01e2ace18e1a6e1d6e1a9e186af2e1a546f491f3a4f31ff6e11a1aae1d11d115e1a9e001ee2a5e71a1a6e073e2a4a70e10e7370e10e72e1a5e00e78e2ad11d115e1a4a114a41141e1a2e2ad9e2a0a20a20a20a21e1a0a2545f0a20a31ef23e2a4a0a0e10a4a230a0e1,0x55d2d1e5232d3e50202cbfed27e561e52e62e54e61b5615fe15fe3e566365566363e50e652e6d66255df665065e1d00ee1300ee11e1a3e1d14e3111e3be10e310e1a455cf43b6f4110e319e502ee1331133113311338e5255bf6621e131e13302ee1da4e109ee502ee1ea4e133113311331133ce5255af6621e131e13311ee11a6e1d2e1011e1a15ee172e1d11e1a559f498f3b5f327f1e1a0bee500be103ee008ee51e00e10e02a8e025ee53318ee572e1d1558f66326f09ee11e1a7e10e1a2e14bfe9e11e1a4afe6621e13cfe6e15e1a0e100e154fe3e15ffe0e170e109ee88e3111e31e18e8289fe662110e3de12a4e12dee5556f23b4f20aee50e1d01e1dd9e131120ee55e014ee57e73e178e588bf0bee55d6f55554f497f3b3f325f00ee5a4fe0e5c9fe3e5aafe0e5f1fe0bee51107ee588af13ee55d5f55553f496f3b2f324f08ee59efe0e5c2fe3e5a6fe0e5fafe05ee51a1ade5552f495f3b1f323f00ee5bafe7e5a5fe1e53e1a1de1a0e13e1a2e51e65e55d1f551f60e5abab565561e5d560e5d661e5223a3a26e52e6554654341ad60e51a3420e59988991e5abab895598bafe998e581ad90e51a207fe07fe93aff923a27e59950041ad90e51a042884004d55d1e5abab5961e592e1a884f6e1a07fe07feab07fe507fe507fe6e9f550f07fe07fe3aef07fe91e1a5abab9dd55d90e1ad3e1a07fe07fecdfe9d07,0xffe0e26e18b7f882e11b1e82e18b5f2e18b0f2e18aaf2e86e10e82e184df1e18a4f2e18a2f2e16eef2e8569f49cf3c4f32ef1e11c6f1fee18b6f882e1fb1e86e18b4f2e18aff18aef6e8ae1898f110e82e184cf5e18a3f2e18a1f2e16edf2e8568f49bf3c3f32df1e11c5f1d11d14a4a114a8adf118a9f9e1a4a114a77ef116ecf567f49af3c2f32cf07ee1ad11d115e1a4a6164a4a60e168a8f1e1ade2a664a114a77df116ebf1e1a566f565f63bef632bf0e2a64a4a1e14a638a8f1e1364e1a67e2a6dd767d499f6d11d115e1a4a3e00e13e04a00e10e0300e10e02e1a0e0ce2a0e00e2a2e02e2a0cee01e2a1e133d0e13d88118b8831611011331e1338184bf1011413564f3bdf444a130e133d10e30e830e10e30a0e3d0a0a31e1d2e13d881198831d11030e14a130e133d10e30e833e1338184af13d31130a3011413563f3bcf3d0a344d11d115e1a9e0de2a1e74a771ce072a2a2e72aea4a1e7da11e731e759fe11e72e1a5e00e72a79e2ad11d115e1a4a114a41141e1ade2a4a0a20a4a20a0e10a20a20a2562f0a20a32af23e2a4a0a0e10a4a200a0e10a324e1a200a499f2d0a028e2a9e502ee1331133113311338e54560f43bbf41e131e133de1dde10e34e10e32e55e1898f8e1d4e1331133113311335e135e5455ff43baf41e131e13314e5666e51b5522fe22fe9e59ffe0e5055668f555ef3b7f050c4fe5e566,0xf5e86688d1ad1e1a22bffed27e800888caf8c9f801a88c1f008000e81dd80017e861e82e61e1a881aa8fe62e1a88660e1ad662573f61a63e8961e88cbf64e8990888c8f6881a88c0f00805ee11e1a5e11e1a572f43c9f44e13e1a2e2ad2a2ad07ee1897f112a1cee8088cbf0e80fee1a7e866af870e81e1a571f49ef3c8f331f1e1ad88d7e82e00e83e905500e80e030e02a5e90ce5180084ef4e05afe041fe002a10ee02e865e168a68a0e11e61851f61e197fe8a2e1570f68a668a161e10e8a18a0e18a8a0e154fe2e8a001d11d8e560e1655360e1638a86dbbd688616560e168a6ddd689e161616361651fe6682cf667aef651158a118a866df5e3f87d49df676dd56ff56ef63c6f6330f611600ee860e11e61138a2e1850f60e1d8a8a256df6161e10e8a18a100e8a2e11e8a18a06ee11e1a02ee1ea2e1da6e1331133113311339e10e1a24cfe6621e131e1331d11d8e5115bb11bbbbddbb1e19b119b0e121212125112bb1e1bbbb66cf25e2f5e1f256cf23c5f22a9f21116ff2551e14a23bb1e1321abb66af2dbb1a20d49df2dd0258fe21e1323e11e21211e8111caf228e82d6622e13223e19b0e8a18a18a18a1e10e20e1721d11d7e89e06e12181e07710e74a0e710e730e7d0e71a5e00e711e753fe52fe4e712e766bfae71c7f2e70e11e2122e12e8a28a28a28a22e178fe221e8111c9f223e10e8a18a18a18a0e15,0x805080d696969697b093d5f090060067b01e9004e63a93a3a3e01e91e0d5b4d0d3f404ee90b0b20b20b20b24e90020202028e93d8f922aaf0e21cef24a992199239921ce927b1e92d9922a9927b9254e10e32e500ee10e32e557ef43d4f49e50e18e7f0e18e5f3e18e0f0e18ddf05ee189ef0e15e56e136e508ee10e32e557df43d3f41e189ff8e50e18e6f0e18e4f3e18dff0e18dcf0e1d11d115e1a1e032e01e1a00de2a004a00e10e0300e10e02e1a0e05e2a10ee0d13d135e1a4a60e164a4a360e16335e1a6164a3616333e1a5e2a8d2f05ee2a4a114a31131e1a7d4a1f676dd57cf57bf63d0f6336f1e2ad13d135e1a4a114a31131e1a2e2a8d1f9e2a0a20a230a20a321e1a0a257af0a20a335f23e2a4a0a0e10a4a230a1200a324e1a200a4a1f2d0a028e2ad13d135e1a9e0de2a7710e74a0e711e75cfe3774e1a5e074e2a7e73771a1a6e076e2a9e8114e82e1855f1e15e8578f4a0f3cff333f1e11cdf10cee80e18d0f0e18cef3e18c3f0e18baf8e19e86e18daf2e85e14e82e1854f5e177ff6e8577f49ff3cef332f1e11ccf1de80e18cff0e18cdf3e18c2f0e18b9f4e13311e6161576f6445130e11e30e834e10e323d36e81e610e40018a7f30e1d1331e5130e11e30e831e10e81853f1197fe32e1575f3cbf32d3441e10e8a18a1018a18acf310e40014e8660e1a88884f2e1a852f0e1a66ef8574f3caf1a1cb,0xfbefe8ecf8e9fcb0efb5580fcb4a2f3dff3d7fcb2abf551d0f1e38e58852e340e8b2e50e340e8b2e65882e40e8b4a3fe94f5fe646554ea4a0e34da83e348b33833d3342a334d33473349ad686998662e96982e684e69669961b5615fe15fe866968668fff9683e6d0063e1ce96e807ee15e91e1de80e100e11a8e1d0e170e106ee87e18b1e12e90bee172e1d5e8996691e13e89969698b0e62e968fbf60e9698b69962e98e6066d9669961e354ea50e94da12e308ee940e59542e51a1e91e4b7e54d9d92a956e954b544b2e494d475e94b43ddf0e4b5549ad686969866996006984e684e60669961b5615fe15fe8660e9663668661e9866d96883e6d00607ee807e81e99e81e95e54e80e97e801a1e80d0007ee51a594e5900ee566fe0bee5d6e596695e53e8996969361e916990e699660e9d65e969690e65e966fe0e99e69066d96699669d1b0cffd0cff1b5e91b5e0d001e1a61a61a61a61a39fe1e90e01a11ee01a1ace09ad6965656939fe61a0e52e61a661a1a0e6961a1a0e69669965886d8861a6680ff1a61a1e6d006d55d5504ee95e528e959259921992390e599203ee1a92524b24b5523e923d9f92e292d27992d7ab2fedb2fe7a5e99e00ab2fe0a7a0a8d3f0a899f1e91e05e7993e05e71cff74a0e710e730e715e95e00e7d0e72a3e79ad6969696909969962e94e60e961e92e4b8864b8861e096fa3e6999ad0,0x39a1e835b1e88efe1b1b9a1e85b2e88efe0e1b4e5a4fe9a558f3f5b3e59a555b781f886f3f8f0f5be0fe9ab1fe9a8eaf5b0e1b8581f5b9a3e0f9a5b2acf551d1ffb0aee1b81b1b5e15fecb3908f1e53cb5e567fefbcb2e15fecb900f1e5cb2e567fe0efb8e59efe8f6f558f2fcb3e5856f55cb1e15fe780f556f2f8effcbe7fe8ed]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 := dS 787 [0xf91243029d7123de43057124a52f3057118d243057ded12430571613f2430570812430297124302967f91240295791d124305791d12430295081264d430571264d43029508106d24305758d124305758d124302950804d124305704d124302950808781243077812430677812430295087812460d307781243080d712438a0577812438a050814a2430577814a24305087812b2e4305085a1243057785a124305081f1d243057781f1d243050890d0812430790d124306790d7812305790d7812435790d781243050812430e9571243ee2f0571279430571103f243057f3e12430571bad2430570812430e9712430e96788d1243057781230e9577812430e950890d1243e957172e243057b6d1243057b6d12430e9508d0d1243057d0d12430e95080812794307127943067127943029508127930e957127943e9571279430e9508bdd127943071279430edd77812430577812794357124316d05790d124305790d1279305799143056991794305799124305799127943050814f4d30561794f4d305712794f4d30508c1d1243057124f6d3057088812430788124306788781243050890d88123057881230e9578812430e950812430b0578812430b0508cee12430571243096d57881243096d50817e12430571d8430561d8243057881d843057881d82430508152d4305688152d43057dcd12430571b4d243057]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 2262) (nx := stop_x_7) (dH stop_P_8 2315 4493 [0x7e05881e050e055990e091bf916f00910f53e0be19e09e107ee09e82e0d11e02a2a9e09e1d03ee86e132e102e101e800bee102e1d2e16f8f2e81e01e13e5d8e5002e5001e505006e57e0511035053e050e091af500e13e03e35e91e01e32e02e51e39bafe1e909ee0ea4a1e0da12e30e92e0dd1e02a2a9e0d02fe0dfed0dfe02fe4eec1a02fe0dfe0dfe0d0d00eec002fe0dfe0dfe02fedddd4eec1a1a000dfe002fe0737f06f7fecec01a583f003e2f0e0d0dd55d8e5abab065503e1a0dfe0e1a02fe0e1a8d8f0e1a89df8e1a0ec2e1a02551eab523d1e53200ee1a3e020202020202582f023e1f0e01a1a2021d4f272d2721d3f2d02fe0dfed0dfe02fe4e91a02fe5e0d001a3e002fe0dfe0dfe02fedddd1ad0e91a0e01a09ee002fe00e0dfe0e0d0e0d1e9002e1a7e0dd1e51a001a1a0dfe1a6a1a8d7f1a89cf1a886f1a1a991a1a1e00e1a05abab5d5589bf1a39fe1a68e1ace05abab0d5501a04e1a1e01a1a2e0d11d115e1a4a110d1100e1a000ee2a00104a0106f6f1e1a1e01e2ad55d8e53e00e5001a0e004ee1a09ee04a0e010e0d0e010e01a2e0ec1a7e0d6a4d0eaf45e7b8e0aaaa2aa2aa2aa21e7b9e07b7b01ee010e04a0e010e0300e7b0e01a01a9e02a0e01d3f1e0d7ac3fedc3fe7a5efa9e00ac3fe0a7a0a8d6f0a89affa885f1efa1e07710e74a0e710e730e75bfefa71efa6e00e72a0e7d6e7fafa8e05e7,0xe6a6ad7fed7fe939d38e06a6ad7fed7fe2328a5f392878f29e0300675f1e0587fbe010e04a0e010e030e0673f0e01a049fe9e02a0e01d8f1e0d7a3d83fe7a7a83fe83fe5a35ad37783fe0e74a0e710e730e7d0e71a03ee070a83fe0a7a38d9f0a33a3a0a5a2a2e7d2e05e7377674f9e02e71e8945f1e86a1b1b88efe1b3e5888bf0e1b556a859f556a6a886faf8671f0e1b8586f6a6a3e5f0e6a56a1d6f393df1e836a1b8efe1b0e8931f927f923f919f56a915f5912f5c9fe6a90ff6adbfe6a90df6ad5fe6afb0aee1b6a881b1b6e52e22feba944f1e5bafbfb567fecb8e588af0efb55ba858f55ba1e22feba5ba6f9fba670f0efb5585fbaba3e4f0eba5ba1d5f4e22feba940f393cf93bf5ba936f5934f53bafb67fecb55ba930f926f922f918f5ba914f5911f5c2feba90efbaacfeba90cfbad0febadd50e08080e066551e01b5d22fe22fe8d52e91e8d559ffe1e05880488060e092ff600913f13e088007ee51e801ee02e804e89e04e8001a7e01a9e01a1e024ee506e5066ffae58b5e566fe5921f1e52e000ee5052e05066fe507e58e051108b502e50e092ef500e13e00e34dcffe334ea50e34da80e34004ce8b30e58803300e3040e8b3005532e8b2e52e34d353345889f0e8b50857f5004044738f0e3404d403340404584f043e3f0e0404dcffedcffed1b5d22fe22fe8d54e9551e052e02e50055d589bf888f955,0x3e51e0da07cfe01e51e01e37e83e00e13e07cfe7cfe0e34e90e08e199183e095bf0955f0950f0110ee02e341e8b0e346110301e341e8b1e10e348b8b10e6100112e40e8b414fe0442fe0e0114ea4a0e34da13e342e8b33413351fe3342a3344dfe33473341e903ee06a6a68a6a1e90fee06e340302a3e341e0d55d1e50e8955390e50e91e53ae90e5be908e588cf956e9500805050300673f903e900e9003e8f0e0501daf02ee106e8009e107ee0de81e00e10e02a8e0be103e102e8009e105ee06e13e02aae0d0ffe3d1cfe0ffe0ffe1cfe1cfe939d90ffe1cfe1cfe030d1e9001cfe00ffe0739f030676f09589f003e7f000ffe1cfe1cfe0ffe397fe8a6f39dd908afe7c7f0d00d2e345e91e02e33e0d0ffe1e0d1cfe2e34e90eee06a6a1cfe8a6a0e341e91e02a0ddfe2e0d11d10ffe0ffe1198a118a0ffe1108a111e900ffe10e1cfe10ffe23197fe28a6f1329188df2879f192008afe27c7f10e020202020202588f023e6f0e0222ff2021d9f24a8a1e14a238a1e1321a8a88cf2d8a1a2002a2111e02d272721d8f2330110d500d10e31e90e06a1cfe8a6a0e341e94e0ddfe01ae0511541140e98002e13e0d13d135e1abe2a4a11031100e1a00e2a00104a01031e1a1e2a1e03e35e91e11e39d1e91e02e37e0d4a1e0d12e34e90e05afeddfe12ee08e1d5199510112e05103e100e5041fe10be56e0d0100ee0d6a3dd7f,0xe840e1431e142a11e33e840e12e41e13303e82e1300e31e85e1010498fe6645130e1330330e830e13d00300ee102e8009e10bee02a100ee009ee500ee182bf0aee50e130e12ace5258df6621e172e11dbf1d11d7e81e0975f5e08fcf08e5181e0712e712e767af3e05e71def7ea4a1e7da11e7370e10e71a0e7d5e00e7d0e72a3e79e8d1010e0885e12e00e80e00e5100e1004efe104e82e00e10e0d11d8e51104110808faf06e1212121001e1201e120679f25ecf020476f23edf022aef2111ddf2551e14a2001e13288677f2dd1a200323dfe69ff02d21e11dbf20e19e8440e10883e107e8663e10e05e806603e13e30e1969f10e5b6a0e38336a966f336a10e3118aaf1e518185bf16a11964f395af3954f314e36a46a458bf6a6a3ecf6a6a36a94df6a94af336a6a11432e7cfe1e6a1d37cfe6a0e11e6a1e1fe32e834196df14e1fe11ba340e1968f10ecbbade1fe1e348334965f3344e148daf0e30e518185af1ba14963f3959f3953f3133baba114473af0e34ba4ba458afba43ebfba43494cf4949f33baba1141e133d1391e34e931e5130e1338b1331e935e13962f311a31a3040493eaf394bf948f304ee12e32e1d11e33e80de1335e10ae81e01e19e81e039e0dd2e0be51811ee01e1d0e1dae80e100e3105e5100e100d10100e80ae100961f01e100ee01e5000e53e034e90ae53e095cf0956f0951f050cee01e3,0xe6406110e4d23fe44d24fe440025fe4d497af424d334403440e0d7a3d7bfe7a7a7bfe7bfe5a35ad39e00a7bfe0a7a38dbf0a33a3a0a5a1e07710e74a0e710e730e7d0e71a5e00e72a0e7d6e7377680f3e05e71e3f1e74400400402e4040414fe04411e0401e40443fbf0e00e4d7a44d7bfe1e45a4d404d0a0a44dfe0e41e3442e1983f8e8be15e81e6a1e10cee80e137e1981f0e197ff8e15e89e1982f8e809ee16fcf2e81eba1e1de80e137e1980f0e197ef0e115ee81e15e32e87e301ee197df1196cf3111e95e02e161603ee0d53d130e93116611306ee096bfd00d133d10e31132e131e00e804e16e05130e133000e832e131e06e8001e12e0967f300bee86e1333e103e800bee102e14efe6e81e01e11cee5051a1e5017ee567df504e51e01e51e37e83e00e83e0ea51e0da82e34e90ce5183e05afe041fe02a02a10ee008ee50be182e1003ee50e180e12a0e109e102081e01e172e11e0f1d11d7e58e0ae55e0500103ee010e04a0e010e030e067df0e01a8e02a0e01e0f1e0d11d7e51e0d5e08fdf0ae51e07710e750e710e730e7d0e755e00e710e7d2e75771ae05e77e81e10e33e1969f4e803ee1979f2e1974f6e8590f9a9a33af10ee10eee84e1333e1968f4e80dee1978f2e1973f1782f6e858ff4a4f3f3f339f1e10cee88fbf03ee56e867bf0e8994a3f3f2f91e504ee830e805e50e870e8677f81bee14975f9,0xe52e61e4545f5f40e56fe45a1f594f4404f64655433453349a2f3340afe0afe3353399cf3344a334993f33498af3341e33e80e341e0afe3985f1e348942f686e1612e60afe112e4845f4f45a0f593f4403f646114ea0afe1e3483349a1f33413399bf30e1334992f334989f334d55d1e51e855993e8b1e530e50e38b8b58858b1e598b8b99550e8b998fff98e588efbb55d2b5890f0e8b5585df5958852b552b72b67ffd7dd2b5682f0e8b559ff94a5f402f3f6f92b1f551e6f3358856e390ebb055664ebb4044bb59ef401fd533d81e31e53e355bbbb553991f3988f3d55d7e5616565636941f61e5230e535588ff287cf56681ef27cbf62551e152331e5325588ef2d8a2e5254fe62a233251123552525f1f259df592f23fef622231f221e5f272d2721e2f20e363ebb6bbbb1155ebb11bb03359cf6440bbbb4d533d14ebb311e310e311323987f21e1337e510e6100e51613359bf60110e45130e11e30e531351fe1313e3990f0a0a3d23fe3d24fe23fe23fe24fe24fe25fe325fed323fe24fe24fe03097af325fe08fef023fe24fe24fe2328abf225fe287bf2027caf002023320320681f25f0f0259af0470f23f4f3fdf022b0f0e21e4f223fe23fe1e24fe4a23312003225fe25fe67ff2dd1a2059af0123bfe50fe719f70df02d22a22a21e2f23320e402e45eff443fcf646423fe24fe24fe0e40025fe4d414fe0446ff,0xafe494fe41e13e82a01ee8d11d118b112e2b616560e162b1e8b62b6e1612e651152b112b0e8b2b5a9f9644ff696116551e14a602b8e8b2b1a6116d62a62a685ff6dd767d4a6f60e18e2b3e12e2b3e12b112b5a8f44ef0e12b07e2b0e11a1a2bd2bd2bd88d7e82e00e83e905500e80e0300e85e90ce5183e0d02a10ee00e15e2b1e91e12b92b2b990e198b2e2b2e98e12b2b102b944df9dd907ee11e1a6e14e1a2e1862f1e1ea2e1da2e101ee1a0e185ff0e109e10e1a25a7f6622b6f2e172e11e7f1d11d115e2c9e05e11e2c1e02e711e72c2c9e74a70e10e7378e2c5e00e7d0e72a3e70e19e2b112b9e12e2b1e16b6e2b992bd93e1d11d8e51152b112b0e6b2b1e17c117c0e1212121251122b1e13e6b25a6f244cf2e2551e14a202b8e6b2b1a20d4a6f2dd02d21e11e7f23e19e2b112b3e12b3e11e2b1e176e2b992bd93e12e3983f2e38945f9a4e51819a17b1f1e3845f8f85a4f596f440df9a42b3f1140e380e39a8f0e31339a0f30e10e399af0e398ff1e301ee56fe96ef356fe30afe32e84071f0e341e0afe3982f1e348944f900f81e10e38aef1e518185ef17b0f0afe114344704f44845f7f45a3f595f440cf3faf42b2f11496ff0afe1e3483349a7f33413399ff30e1334999f33498ef3344e10e31133611911333e101145a2f40bf5130e133910e30e830e11a1a3998f398df6e33e53986f1e345943f6550afe69,0x20ee59e85aff4457f45114ea7e83388338833883388338833822ee51e006ee502a0eee025ee53314ee572e5d596691e505ee87e1a2e85e1a863f1e1a5e81a01ee800e8d0e81abe85aef6621e1a1e9f1a88d870e81bee5de85adf2455f21e507ee8d01e8dd2e50e82a0e83881bee506ee85e05e5ae8ce79e819c0f2e19b8f6e805ee19b3f2e19aff6e85acf4a8f454f33ef10ee10cee82e19bff2e19b7f2e196df2e80dee19b2f2e19aef1783f6e85abf4a7f453f33df20ee19e89]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 := dS 24 [0x8f9124307f91243067f91243ebd07]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 2262) (nx := stop_x_7) (dH stop_P_8 2503 123 [0xeee55e85b2f445af451144e8338833883388338833883303ee8fb06ee80e308ee51e836e85b1f4459f451141b7e83388338833883388338833820ee59e85b0f4458f40e540e8da4e833883388338833883388338]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 := (((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7)))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 675 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[1,7,0,12,6,10,32,9,3,2,29,41,34,20,81,78],[30,115,38,52,83,46,58,40,37,57,71,43,70,82,80,126],[68,108,74,54,69,50,66,56,60,105,48,75,62,61,86,84],[597,849,846,754,391,242,804,598,904,504,355,562,392,360,573,659],[866,864,241,660,561,865,470,364,444,663,667,417,814,537,701,327],[524,707,321,424,255,439,249,245,257,441,471,333,474,521,261,367],[541,323,328,427,828,743,703,744,39,825,363,811,76,664]]
def stop_d_9 := dS 270 [0x81243061243066f9124305712430295778124305790d124305712430e9571279430578812430571243b80571b12430575812430571243098571a92430570912430571243aa057d4d12430571812430571245b30571892430571a1243057491243057124305c57c812430576812430571243e805771243057391243057124283057a81243057191243057ab12430571251d43057481243057]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 675) (nx := stop_x_8) (dH stop_P_9 241 3058 [0xdd04ba4bb4d4d4ddd471bff1bef002fe403fe0155f4139f410ef10df5a6dbbba44abadba64ddd4ddd417d4d7141b0f03fe0dd343d18fe41b4f02fe4d2b0cd0c2b2b0c0c8ad8ad8a2b0c0c0d0d08a0d02b0c0c2bdddd8add8a0dd000c02b0d0d0d08add0ac000fe00138f010cf2b00c0c2a02b2bd0ddd0dd8a0ddd08a8adac0d03d301cfedd00fe0d6bdbddb6b6bdbdb6ad6ad6a6b40edb46b6bd4ddd4dd6a4ddddd41a6ad6a6bdbdb0dd0dd06ad0dd0ac164f06bdbdb6bdddd6add6a3d27fe434dd0dddd04db46b4d4d4d46a02fe169f4d4d0173f172f04137f410bfdcbebdebcbcbebeb7d7d7cbebeb0d0d1e70cbebebcbdddd7dd70dd00eb0cb0d0d0ddd0703fe000fe0dd0154f0136f010af109fcbcb1eeb60ddd0ddd017d0d710dd0dd303d1dfe0dd0d2c9ad9a2c2c9a9a1d1d12c9a9a0d0d010d039a32c3d3d1e13d3049a42c4d4d4d41d004d03135f0e3bc08fe5a6d2c9a44a9ad9a64ddddd4ddddd411d4dd14d0d4d0d412dfbc08fe0e3d22d225e13a223ad22d1e12e3d9e33a223ad22d3e1dddd3d2e360e32a0e3d0e3d0e31a11e3d11e3dd1e3dd4e3d33d22d225e13a220d2200e10332a0e360e3d0e3d5e10e3d0e3d03ee30203a020d3e11e030f3f3e3108f3d62ad2a662a2a1d1d162a2a6dddd1dd132a363ddd3d1e13d3d62a2a6dddd1dd1ddddddbc08fe0e3d3661e2a66dddddddd11dddd11ddddddddddd0e3,0x7b050d01b0d0fb7b7bfb5dd51bdd1b0dd047b4fb26ef26df26cfdc404fe54225f41b1e0413bf4114f5a6dfb7b44a7bd7b64260f04fe51b1b16fe4dd14d029fe4d020fe4dddd34d3dd28fe426bfdc4d22d8e9229d22d8dd81e2d22d1e9282d2d9229ddd6c201fe0afe8224f223f1fcf1fbf81e3f1c2f18bf178f158f22113f622a22a262d6c21826fe2d812dddd0efe2dddd25fe2d2323224fe2d01fe0afe642a22a462d22d226c233f2e8d81423fe413e9220d022fe419fe4d0d22080d01e23221fe434d4e9282d204249dc23ef4d4d2243f242f241f4222f221f1faf481e0424112fd0b5d3b0b0b3b3bea5ead50b3b3b0b5dd5eaddea0b3b3b0bd5ddd5eaddeadddd0b3b3b0b04fe501fe0afedddea220f1f9fea1e2f1c1f18af177f157f13af125f111f5a6d0b3b54a3bd3b65dd5eaea13fe5dd15dd1ffe5dd0dfe5dd353d1efe5dddd0a3cd3c0a4e1a0a0a3c3c0adddd1d0e1a113c10a1d1d2e1d1d0a0a3c3c0a0adddddd1a1a1fc1a111e1f1e0f1c0f189f176f175f156f1e1110f0a0a1e3c0a0adddddddd1afc1add1bfeddd30feddd1e11afed0e1d0a4cd4c0a0a40e4c40a0ad4ddd4dd4e1a1fc1a1a0a4c4c0d0d0d00cfe411fe4d00e1a114c10a1d1d1115fe414dd1d0e1a11d100a44c40a0a4ddd4d1e14d0e1a11dff004174f040e1410ffdbbbadbabbbbbaba7d7d7bbbaba0dd0dd77d0d70bbbababbdddd7dd70dd,0x32f9f1e12e32c8f1e33a223ad2e3d328af271f2224bf24af1e11ebf1c8f196f17ef1e3118f3d25d8e922952251dd11e2159c2d3e122c7f229ff5a6d22a54a2ad2651e122bfe5d215d22cfe5d233fe5dd9922952251228f201f11eaf1c7f195f17df15af22117f28fe5d2d21efe5d99d991e1d1e1992efe2efe9d99d1d6e1dce192efe2efe9289f99249f0e11fef111e9f1c6f194f17cf3e12a0e160e1d0e1d3e114fe0e10ffe3e115fe0e11afe1d22d22332a0e360e3d0e3d8e133a223ad22dd2e3d2e12e3d9e13e33a223a288f22248fd2e3d2e11e8f1c5f193f17bf1e3d22d225e13a220d2203e19e32c6f2e300203a020247f1e11e01e360e32a0e3d0e3d5e10e32b9f2e3d0e3d0e3dca9bd9bcaca9b9b1d1d1ca9b9bcadddd1dd139b3ca3ddd3d32fe11332fe1d1e309fe05feca9b9bca287f270f257f246f1227f1fdf11e7f1e6f1c4f18ff18ef17af159f33116fcaca1e9bcacadddddddd11dddd110e3d09fe05fedd27feddd1cfedd22d225e1332a0e360e3d0e3d0e3d11e31a1333a223ad22d3e13295f3e3d6e15e329ef333a223a286f22245f1e1d3d2e3d3d31e5f1c3f18df179f1e3d8babdab8b8babab1d1d18babab0d0d1e703ab38b3d3d1e13009fe05fed338b8b1eab8b0ddd0ddd011d0d710330ddd0ab08b026ff0244f0226f011e4f0018cf0e030115f18fe0d0d01dfe0dfb5d7bfbfb7b7b1b51bd1bfb7b,0xd81231fe213e922906fe352f0bfeddd2357f356f355f8340f33ff326f325f81e23217fe232d4e92822cef22a1f9229dd0efe219fe2dd28df22250f822cf205f81f1f1ccf19df181f15df2211efd7a5d5b7a7a5b5b757d77a5b5b07c58c0ddd0e705a7ad7a5b04a5bd5b7a0dd5172ffe0d710dd07a5b5b7a5314f300f572ebf2e1f702cdf2acf030dddddd3d33fe005b07a0275f05022bf071f0f0019cf0020fe0d0d00dfe0013df011dfd0a5cd5c0a4e1a0e0a5c5c0a0dd0dd01a1a1cc70e15c10a1313f12fbf12eaf0e1a1102ccf11005c00a0274f024ff022af0e1a11eff0019bf0e01011cf0a0a1e5c60ddd0ddd01acc7110dddd10d1d10ffe0d00cfe0d030fe0d0a1cd1c0e0a1e1c0a7ddd7ddd74e1a1cc1a70a0a1c1c0a7dd7dd72e1d0e1a111c10a1312f12faf1114fed11d73e12cbf1170a1c1c0a28cf273f259f24efd71bfed11fedd70e1a11eef71cbf19af199f715cf1111bfd25d257e13a223a52251e11e3311fbe33a223a5272f2224df51e11edf1caf198f180f1e35a61e34a2a1e330bf4e10e3d0e3d3e3d0e3d0e3d22d8e9229d22d1dd11e2d0e129c222e9f12def1122caf2c9f2abf22a0f922928bf2224cf1229f202f11ecf1c9f197f17ff15bf13cf2211af119f622a22a2622e12dfe2d812dd17fe2dd10fe2d9c2dd21fe2dd24fe2332a0e363d22d2232f3f2e1d112e31a6e13a223ad2e3d3d22d1e18e,0xf35af0a344f330f0a31df317f306f2fdf0a2eff2e6f0a2dbf2d4f2b2f2a6f290f278f25ff254f0a230f20ef0a1f7f1d1f1aff186f162f140f12cf124f4a00ee5a65a5a1e4afa392ffa389ffa1e4a37df36ff364f359ffa343f32fffa1e4a31cf316f305f2fcffa2eef2e5ffa2daf2d3f2b1f2a5f1e4a28ff277f25ef253ffa22ff20dffa1f6f1d0f1aef185f161f13ff12bf123fd85d853e1a8ec1a1a9988958850e1a2e915818582edf0e1a112d2f12a4f988958850e1a81f5f1cff1adf184f160f11122f5a6d82a54a2ad8651e1aec8d812fe5d82ffe5d835382bfe5d816fe5d813fe5622a22a262d22d223e1a1ec1a1ad1e1a199229dd2afe231fe2dd37cf22358f0e1a11e2112dfe211d21221222e12d1f12a3f9229dd26fe223fe2dd28ef22252f0e1a11f4f1cef1acf183f15ff11121fdaa5d4baaaa4b4bda5dad5aa4b4baa36ef36df36cf06fe0bfe7c5da342f328fdaaa4b4baa5315f301f5da2ecf2e2fda2d9f2d0f2adf2a2faa4b4baa5276f25af5da22ef206fda1f3f1f2f1cdf19ff19ef182f15ef13ef12af120f5a6daa4b54a4bd4b65369f7c5dada12fe5dd1536bf06fe0bfedd353d2cfe5dd29fe5dd1ffe5d22d8e9220ddd07fe28c08341f0327f78e92802cff200209020251f022df082e02011ff622a02a260d07fe2182afe0d810d8c0d2303210fe0d022fe0d025fe0622a22a262d22d2207fe34ff2e8,0x393f0a38af0a37ef370f365]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 34 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[41,78,81]]
def stop_d_10 := dS 7 [0x1243056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 34) (nx := stop_x_9) (dH stop_P_10 241 62 [0xd12d211220d0d01221dddd0dd01221dddd0dd0dddd1221dddd0dd0dddddddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18421956339969805316
def wit : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [7, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 3) (p2 := 35) (p3 := 51) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128716__k13

theorem PEqualNP.Outside.V_meta_128716__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18421956339969805316 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18421956339969805316 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128716__k13.upper, PEqualNP.Outside.V_meta_128716__k13.lower⟩
