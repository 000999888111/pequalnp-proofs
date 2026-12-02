import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127907__k14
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
def WT : Nat := 0xffffffffffaaaaaafffffffffaff0000fffffffffafa00fafffffffff5f5f0f0ffffffffccccfefeffffffffafafaaaaffffffffaafa00faffffffffaaaaffaaffffffffaaaaa0a0ffffffffa0a0aaaaffffffff5555f0f0ffffffff51515050ffffffff44445454ffffffff22220000ffffffff0f0f0a0affffffff0c0c0e0effffffff0a0a0000ffffffff01010000ffffffff00fafafafffffafa55555050fffffafa00ff00fafffff0f0fffffafafffff0f0f5f5f0f0fffff0f0aaaaa0a0ffffaaaafafaaaaaffffaaaaaaffaaaaffff6666ffff6666ffff555555550000ffff5151ffff5050ffff3030ffff3030ffff0500ffff0500ffff00fffafa00faffff0000fa000000ffff0000f5f50000ffff0000aaff0000ffff00000505fafafffcfffcfffcfffcffee0000ffee0000ffddff00ffddff00ffc0ffc0ffc0ffc0ff3fff00ff3fff00ff330000ff330000ff30ff00ff30ff00ff22ff00ff22ff00ff110000ff110000ff0cff0cff0cff0cff00ff00fa000000ff00ff00aa000000ff00ff0005000500ff00ff0005000000ff00f000ff00fa00ff00aa00ff00aa00ff000000fffafafafefefefedcdcfefefefef000fefef000fefedcdcfefedcdcfef0fef0fef0fef0fcfcfcfcdcdcfefefcf0fcf0fcf0fcf0fbfbf3f3fbfbf0f0fafffafffaff0000fafafafafa000000fafafafaf8f8fafafafafafaf2f2f0f0fafafafaf0f0fafafafafafa50fa50fafafaf0f0fafafafafafaf0f0fafafaf0fafaf0f0fafa5050fafa0000fffaff00fafa0000fafafa00fafa0000fafaaaaafaf0faf0faf0f0f0faaafaaafaaa0000fa00fa00fa00f000fa00fa00fa000000fa00f000fa00f000f8fafafaf8fafafaf8faf8faf8fafafaf8f8f8f8f8f8f8f8f5f5fafaf5f5fafaf3f0f3f0f3f0f3f0f2faf2faf2faf0faf2faf0faf2faf0faf200f200f200f000f1f1f3f3f1f1f0f0f0fff0f0f0fff0f0f0ff0000f0ff0000f0f0ffffa0a0aaaaf0f0fafafafafafaf0f0fafa5050fafaf0f0f0f0fcfcfefef0f000f0fafa00faf050f050f050f050f000ff00fa00ff00f000f000f500ff00f000f000f000fa00efefaaaaefefaaaaefef0000efef0000eeeeff00eeeeff00eeeef0f0eeeef0f0eeeeeeaaeeeeeeaaeeeecccceeeecccceee0eee0eee0eee0eeaaeeaaeeaaeeaaee00ff00ee00ff00ececececececececeaeac0c0eaeac0c0ddddfefeddddfefeddddeeeeddddeeeedcdcdcdcdcdcdcdcdcdc1010dcdc1010d8d8fafad8d8fafad8d8d8d8d8d8fafad0d0f0f0d0d0f0f0cccfcccccccfccccccccffeeccccffeeccccfeeeccccfeeeccccccccdcdcfefecccccc00cccccc00cccc4444cccc4444ccc8ccc8ccc8ccc8ccc0ccccccc0cccccc44cc44cc44cc44cc00fe00cc00fe00c8fafafac8fafafac4c4c4c4c4c4c4c4c4c0c4c0c4c0c4c0c0c0c0f0c0c0c0f0bfbfbfaabfbfbfaabfbfaaaabfbfaaaabb11ff00bb11ff00baba0000baba0000b3b3b3a0b3b3b3a0b3b3a0a0b3b3a0a0b0b0f0a0b0b0f0a0b0b0b0b0b0b0b0b0afafafafafafaaaaafaaafaaafaaafaaafaa0500afaa0500aaffaaff00550000aafeaafeaafeaafeaafe00feaafe00feaafaaafaaafa00f0aaee00ccaaee00ccaabb0000aabb0000aaaeaaaeaaaeaaaeaaaaffffaaaafafaaaaaffeeaaaaffeeaaaaccccaaaaccccaaaaaaaaafafaaaaaaaaaaaaaaaaa0a0aaaaaaaaa0a0aaaaaaaaaaaa88888888aaaaaaaa22220000aaaaaaaa00000000aaaa8888aaaa8888aaa0aaa0aaa0aaa0aa22aa22aa22aa22aa02aa02aa02aa02aa005500aa005500a8a8aaaaa8a8aaaaa8a8a8a8a8a8aaaaa8a8a8a8a8a8a8a8a2a2a0a0a2a2a0a0a0f0a0f0a0f0a0f0a0a0ececa0a0ececa0a0e0e0a0a0e0e0a0a0a0a0aaaaa0a0a0a0a0a0a0a0aaaa9999aaaa9999aaaa99998888999988888c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88aaaaaa88aaaaaa88aa88aa88aaaaaa8888ffee8888ffee8888a8a88888a8a8808080aa808080aa7777eeee7777eeee77776060777760607777554477775544777744447777444477772222777722227777101077771010777700667777006677667766776677667272727272725050727250507272505070707070707050505f5f00005f5f000055ff55ff55ff00005555ffff5555f0f05555ffff5050fafa5555aa005555aa0055555555550000005555500055555000555500005555aaaa555500005555550055505050555050505505fa005505fa005500aa005500aa005454fefe5454fefe545454544444545450505050555550505000f0005000fa0044445454444454543f3f2a2a3f3f2a2a3f153f003f153f003a3a3a3a3a3a3a3a33cc33cc33cc33cc33bb00aa33bb00aa3333ffcc3333ffcc3333aaaa3333aaaa3333333323232222333320203333202033331111111100003333101033331010333300223333002233323332333233323322ffee3322ffee33110000331100003300010033000100323222223232222230301010303010103010f0003010f0002a2a2a2a2a2a2a2a2a2a2a002a2a2a00232323232323222222aa22aa22aa00aa22aa00aa22aa00aa22332222223322222200ff002200ff001313130013131300131300001313000011113300111133000f0f0f0f0c0c0e0e0f0f00000f0f0a0a0f0b0f000f0b0f000f0a0f0a0f0a0f0a0f000f00050005000f0000000f0000000e0e0e0e0c0c0e0e0c0c0c0c0c0c0e0e0808080808080a0a0505ffff050500000505fafa0505fafa0505afaf0505000005050a0a05050a0a05050000ff05ff0005050000afafaaaa0500ff000500ff000500050005000f0000ffffff00fafafa00f200f200f200f200f0f0f000fafafa00f000f0aafa00fa00f000f000f000fa00dc00fe00dc00fe00a800a800a800a800880088008800880055ff000055ff000054005400540054003300000033000000220022002200220000ffffaaaafafa0000ffffaaaa00000000ffff0000fa000000ffa00000ffa00000ff00fafafffa0000fafaff00fffa0000fafafa00fafa0000fafaaaaafafa0000faaa0000faaa0000eaea0000eaea0000abab0000aaaa0000aaaa5555aaaa000066660000666600000000fffffa0000000000ffff0a0a00000000fcfcfefe00000000fbfbfafa00000000fafa505000000000fafa00fa00000000faaafaaa00000000fa00ff0000000000fa00fa0000000000f5f5f0f000000000ccccfefe00000000bbaaaaaa00000000ababaaaa00000000aaaafafa0000000055555050000000005050fafa000000000c0c0e0e0000000000fafafafffffffffafa5050fffffffffa00fa00ffffffffaaff0000ffffffff55ff0000ffffffff5050fafaffffffff05ff0000ffffffff00aaaaaaffffffff0000ff00fffffa00fffffa00ffffaaaa00ff00aaffffa0a0ffffa0a0ffff8888ffff8888ffff5555fafa5050ffff2222ffff2222ffff00aaffff00aaffff0000ffffff00ffff0000fafa0000ffff0000f0f00000ffff000055ff0000ffff00000a0a0000ffff000000ff0000ffccff00ffccff00ff88ff88ff88ff88ff22ff22ff22ff22ff05ff00ff05ff00ff00ff00aa00aa00ff000500ff000500fefefefefefeccccfe00fe00fe00ff00fc00fe00fc00fe00fb03fb03fb03fa00fafaaaaafafaaaaafafa00fafafa00fafaaafaaafaaaff00faaaf000faaaff00fa00f000fa00ff00f800f800f800fa00f5f5f5f5f5f5f0f0f500f500f500ff00f4f4f4f4f4f4f4f4f1f1f1f1f1f1f0f0f0f0f0f0fffff0f0f0f0f0f0faf0faf0f0f0f0f05050fafaf0b0f000f0b0f000f050f000f050f000f030f030f030f030f000f000fa00ff00efef0f00efef0f00eeee0e0eeeee0e0eeeaaeeaaeeaaffaaeaeafafaeaeafafaddd0ddd0ddd0ddd0dcdcfcfcdcdcfefedc00fe00dc00fe00cfcfcccccfcfcccccfcf0f00cfcf0f00cceecceecceecceeccccff00ccccff00ccccfcfcccccfefeccccccccfefefefecc00ff00cc00ff00cc00ee00cc00ee00c8fac8fac8fafafac0c0c0c0c0c0c0c0bbbbffaabbbbffaabbaa0000bbaa0000bb33bb33bb33aa00b0b0f0f0b0b0f0f0afafaf00afafaf00afaf0f00afaf0f00afaf0000afaf0000aeae0000aeae0000abab0101abab0000abab0000abab0000aaffaaffaaff0000aaffaaaaaaffaaaaaaee0000aaee0000aaaaafaf00000000aaaaaaaaaa000000aaaa0000afaf0000aa88aa88aa88aa88a2a2a2a2a2a2a2a2a2a2a2a2a2a2a0a0a0f000f0aafa00fa999999999999aaaa989898989898989888cc88cc88cc88cc777766667777666666660000666600005f5f5f005f5f5f005f550f005f550f005555ffff5050f0f05555f0f05555f0f0555555555555505055555555505000005555555505050000555544445555444455115500551155005500fa005500fa0055005500f500ff003b3b3b3b3b3b0a0a33223322332233223311ff003311ff0033001100330011003232323232323232303000003030000023230000232300002222f2f22222f2f222223232222232322020f0f02020f0f01f1f00001f1f00000f0faaaa0f0faaaa0f0f0000050500000f070f000f070f000b0b0b0b0b0b0a0a070307030703050005ff000005ff000001010f0001010f0000ff0000aaff000000f800f800f800fa00f500f000f500f0000c000c000c000c0000ffff5555aaaa0000ffff00000a0a0000aaaaff00ffaa0000aaaaaa00aaaa00000000fffffafa00000000ffaaaaaa00000000f0f0fafa00000000aaaaa0a000000000aaaa00aa00000000a0a0aaaa000000005555aaaa0000000055005500000000000f0f00000000000000aaaaaaffffffff5555aaaaffffffff05000500ffffaa00ffffaa00ffff5555ffff5050ffff1010ffff1010ffff00ffaaaa00aaffaa0000ffaa0000ff303330ff303330ff00ff005500ff00ff00fa00ff00fa00fefefefedcdcccccfb01fb01fb01fa00fb00fb00fb00fa00faff0000faff0000fafafafaf0faf0fafafafafa5050fafafafafafa00fa00fafaaa0000faaa0000f5f5f5f5f5f50000f5f0f0f0f5f0f0f0f2f2f2f2f2f2f2f2f0fafafaf0fafafaf0f0f0f0fafa5050eeeefefeeeeefefeeeeaeeeaeeeaeeeaee00ee00ee00ee00eaea0000eaea0000ddddffccddddffccdd00ff00dd00ff00dcdcdcdcdcdcfefecccccececccccececccccccccccc0000c0c0f0f0c0c0f0f0c0c0ccccc0c0ccccbbbbeeeebbbbeeeebbbbbb00bbbbbb00babababababababaaafa00f0aafa00faaaaa2222aaaa2222aaaa0000aaaaaa00aaaa0000aaaa0a0aaa00aa00aa000000a0a0f0f0a0a0f0f09999000099990000888a888a888a888a888888aa888888aa8080f0f08080f0f077337733773355005555ffff5555aaaa5151fbfb5151fafa5151f3f35151f0f03333eeee3333eeee323200003232000011111100111111000f0f0f0f0a0a00000f0f0f0f0505000000fafafa00fafafa00f0f0f000f0f0f0005000fa005000fa0000ffff0000fafa0000ffee0000ffee0000ffe00000ffe00000f0f00000fafa0000bbbb0000aaaa0000aaaa0a0aaaaa00000a0a00000a0a00000000afafaaaa00000000aaaaffaafffffffffffff0f0fffffffffafaf0f0fffffffff5f50000ffffffffaaaa00aaffffffffaa00aa00ffffffff11110000fffff0f055555050ffffe0e0ffffe0e0ffff5500ffff5500ffff00eeffff00eeffff00005555aaaafffafffafffafffaffbbff00ffbbff00ffaa5500ffaa5500ffa0ffa0ffa0ffa0ff000000ffaaaaaafefefefefefefefefbfafbfafbfafafafafafafa50500000fafafafa0000fafafafaf0fafafaf0fafaaafa00faaafa00f3f0f3f0f3f0f0f0f2f2f0f0f2f2f0f0f0f0f0f0fafaf0f0f0f05050fafa5050f070f000f070f000f030f000f030f000eeeeee00eeeeee00eeeeaaaaeeeeaaaaddddddccddddddccdddd0000dddd0000dd00dd00dd00ff00ccccfcfcccccfcfccc00cc00cc00cc00aaafaaaaaaafaaaaaaaaffaaaaaaffaaaaaaff00aaaaff00aaaaaaaaffaaffaaaaaaaaaaa0a0a0a0aaaaaa00aaaaaa00aaaa0000ffaaff008888f8f88888f8f88888cccc8888cccc8800ff008800ff0055ff000055ff00005555ff005555ff0055550000ff55ff00550000005500000050505050fafa505044444444444444443f3f00003f3f00003333cccc3333cccc33333333bbbbaaaa33333333333330303311330033113300330033003300330032321010323210103030f0003030f0001010f0001010f0000c0c0c0c0c0c0c0c0a0a00000a0a000005050f0f0505000000ffffff00aaaaaa0000ffaa0000ffaa0000ff00aaaaffaa00000000fffff0f000000000fafaf0f000000000aa00aa00ffffffffff000000ffe0ffe0ffe0ffe0ffc0ccc0ffc0ccc0ffaaaaaaffaaaaaaff11ff00ff11ff00fefefefeccccfefefaf0fff0faf0fff0f0f0f0f0f0f0fafaf010f010f010f010eaeaeaeaeaeaeaeaccccccccccccfefeaaaaaaaaffffaaaaaaaaa0a0aaaaa0a01f1f1f001f1f1f001100ff001100ff000f0f0000afafaaaa0f030f000f030f000a0a0a0a0a0a000000f000fa00f000fa0000ffff0000f0f000000000cccceeee00000000aa00ff00ffffffffcccceeeeff00ff00fa00fa00ff00ff0055000000fcfcfefefcfcfefefc00fc00fc00ff00faaafaaafaaafaaaf0f05050f0f05050f0f00000fafa0000cc00cc00cc00ff00a0a0aaaaa0a0aaaa777777007777770055500000555000005050f0f05050fafa500050005000fa0033003300330000002222eeee2222eeee01010101010100000000000055550000000000000000fafaffffffff0000fafaffff0a0affff0a0affeeffeeffeeffeeff550000ff550000fefef0f0fefef0f0fcfcfcfcfcfcfcfcfa00ff00fa00ff00fa00fa00fa00ff00c8c8c8c8c8c8fafabbaabbaabbaaaaaaaaaf0000aaaf0000aaaaffff00000000aaaaaaaa0000aaaaaaaa00aaaaaa00aa505050505050f0f03f3f3f003f3f3f00333333331111000033332222333322221111eeee1111eeee11113333111100000f0f0a0a0f0f0a0a0c0c0e0e0c0c0e0efff0ff00fff0ff00fbfbfbfbfbfbfafafafafafafafa5050f5f50000f5f50000f5f0f5f0f5f0f5f0eeeeeeeecccceeeeaaeeaaeeaaeeaaeeaaaafafaaaaafafaaaaaaaaa0a0a00005555555550505050555555005555550032323232323200000f0f0f0f0a0a0a0a00cc00cc00cc00cc00aaaaaa00aaaaaa000f0000000f0000000000000a0a0a0affffffffffffaaaaffffffff0a0a0a0af2f2f2f2f2f2f0f0aaaaaaaa8888aaaa6666666666666666505050505050fafa33333333333322220f000f000f000f000505aaaa0505aaaa00fc00fc00fc00fc005500000055000000000000fafa0000ffffccccffffccccff005500ff005500fefefefedcdcdcdcf000fa00f000fa00ddddccccddddccccbbbbbbaabbbbbbaaaafaaafaaafa00faaaaaaaaa00aa00aaaaa0fff0aaa0fff0101010101010101000000000bbbbaaaaffff0000fffffafaff77ff00ff77ff00faaafaaafaaafa00f0f00000f0f000001111bbbb1111aaaa00ee00ee00ee00ee00cccccc00cccccc00aa00aa00aa00aaffffffff55005500fff0f0f0fff0f0f0fff00000fff00000ffeeff00ffeeff005555fafa5555fafaffffffffccccccccffffffff0000aaaaffff0000050500008888eeee8888eeee2222222222220000ffffffff55555050ffffeeeeffffeeeef8f8f8f8f8f8fafabbbbaaaabbbbaaaaafafaaaaafafaaaa5555ffff555500002222000022220000fffffffffafa0000ffccccccffccccccffaaffaaffaaffaaffaaffaaffaaff00a0a0a0a0a0a0a0a00500050005000500ffffffff0f0f0000e0e0e0e0e0e0e0e0cccccccccccceeeebbbb0000bbbb0000aaff0000aaff00000000000033330000fffffafafffffafaff00ff0055005500aaaaeeeeaaaaeeee5050f0f05050f0f05000fa005000fa0000f000f000f000f0aa00ff00aa00ff0055505550555055503333ff003333ff001111000011110000000000000000aaaaf000f000f000ff00555550505555505000f000f000fa00fa00000000ffffaaaaf5f5f0f0f5f5f0f0ababababababaaaaaafa00faaafa00fa1111ff001111ff000303030303030000fffffffffafafafa8888aaaa8888aaaa888888888888aaaa51515151515150503030f0f03030f0f01010f0f01010f0f0fafafafa50505050fffffffff0f0f0f0ff33ff00ff33ff00f0f0f0f05050505000ff000000ff0000ffff0000aaaa0000faf0faf0faf0faf0cccc0000cccc000033303330333033300000ffff0000aaaafffff0f0fffff0f033333300333333000000f0f00000f0f0f000ff00f000ff001111111111110000ff55ff00ff55ff000505050505050000ffccffccffccffccffaaff00ffaaff00f3f3f3f3f3f3f0f030303030303030300f0f0f0f0f0f00000505000005050000ffffffff050500000f0f0f000f0f0f00f000f000fa00fa0000000000ff00ff0000000000aaaa0000ffff0000ffffaaaadcdcfefedcdcfefebbbbbbbbbbbbaaaaf0f0f000f0f0f000ff00ff00ff0000000f0f00000f0f0000f0f0fafaf0f0fafa2222222222222222aa00aa00aa00aa00550055005500ff00ccc0ccc0ccc0ccc0ccccfefeccccfefe0000eeee0000eeee5555aaaa5555aaaaffffffffaaaa00007777000077770000fafafafafafa0000fafafafafafaf0f0ffff00005555000000000000ffff00000000fafa0000fafa8888888888888888fafa5050fafa50500000ff000000ff000a0a0a0a0a0a0a0affffffffaaaaaaaaeeee0000eeee0000ffffaaaaffffaaaa5050fafa5050fafafafa0000fafa00005500550055005500fafaf0f0fafaf0f000fa00fa00fa00fa5555555555550000ff000000ff0000005500ff005500ff0000000000fafafafa3333000033330000ffffffff55550000fff0fff0fff0fff0f0f0f0f0fafafafa5050505050505050cccceeeecccceeeeffffff00ffffff00aaaaaaaaaaaa0000eeeeeeeeeeeeeeee5555000055550000fa00fa00fa00fa000000aaaa0000aaaaffffffffffff000000000000aaaaaaaa3333333333330000aaaa0000aaaa0000fafafafafafafafaf0f0f0f0f0f0f0f0ffffffff00000000ccccccccccccccccff00ff00ff00ff00ffff0000ffff0000aaaaaaaaaaaaaaaa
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
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 := dS 3 [0x32]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,5],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,32]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 2 4 16 17 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 11429747308416114334
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(3689348814741910323,3,[0,2],false),(17361641481138401520,3,[0,1],true),(6148914691236517205,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_2
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[1,2,4,7],[0,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,128]
def s2_QM : List Nat := [1,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 7 4 3 8 585 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3,5,6,8]]
def s2_d_2 := dS 4 [0xbba8683]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 3 3 [0x220]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 25 [0xbba80340a0e35404d035403e1d54bb06854]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 1) (nx := s2_x_2) (dH s2_P 3 8 [0x30102d11]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 5 = s2_d_3.length := by decide +kernel
def s2_d_4 := dS 10 [0xbb0354036854]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 5) (nx := s2_x_3) (dH s2_P 3 30 [0x1e20d203002214d1d22dd011610e010e0]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 2 = s2_d_4.length := by decide +kernel
def s2_d_5 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 2) (nx := s2_x_4) (dH s2_P 3 12 [0xd220522101d0]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2,3,4,5],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 3 5 2 4 341 1023 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 1 2 [0x1e0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3182967604875373612
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,32]
def s4_QM : List Nat := [1,2,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 2 5 32 33 1023 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 1 2 [0x1e0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 772379121664133816
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(71777214294589695,3,[0,2,1],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7,9,11],[0,1,2,6,8,12,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128,512,2048]
def s5_QM : List Nat := [1,2,4,64,256,4096,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 4 4 127 5 7 128 270549121 34359738367 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,1,3,5]]
def s5_d_3 := dS 10 [0x41d05eb466e52eb4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 4 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := by decide +kernel
def s5_d_4 := dS 17 [0x41d035250352c85052eb4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (dH s5_P 4 9 [0x410d02d20]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := by decide +kernel
def s5_d_5 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (dH s5_P 4 13 [0xdd00e1d3e15e31e1]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,5],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,32]
def s6_QM : List Nat := [1,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 1880844493789993498
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16]
def s7_QM : List Nat := [1,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 2 5 32 33 1023 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 2 [0x1e0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 16918030148870662856
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[3,6,9],[0,1,2,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,512]
def s8_QM : List Nat := [1,2,4,1024,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 0 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 572528838726256626
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false),(1229782938247303441,3,[2,3],false),(14757395258967641292,4,[2,0,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,4,5,7,8,9,10],[0,3,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,16,32,128,256,512,1024]
def s9_QM : List Nat := [1,8,2048,4096,8192,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 63 7 6 64 69810262081 4398046511103 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,2,3]]
def s9_d_4 := dS 17 [0xe4d035250352c8535624]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 4 6 [0x2011]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := by decide +kernel
def s9_d_5 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (dH s9_P 4 13 [0xd1d13e0336e0d5e0]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 11140386617063807642
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,4,7],[0,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,16,128]
def s10_QM : List Nat := [1,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 2 [0x2e0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 11070016799127935392
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (1080880403494997760,3,[0,1],true) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(1080880403494997760,3,[0,1],true),(17361641481138401520,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[5,7,8,11,12],[1,3,4,6,9,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,128,256,2048,4096]
def s11_QM : List Nat := [2,8,16,64,512,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 127 5 7 128 270549121 34359738367 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,2]]
def s11_d_5 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 3 8 [0x3ee0221e01e1]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 12305466684730625216
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (217017207094444032,3,[0,3],true) := mkSlice (w := 16) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (289360691352306692,3,[3,4],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (71776119077928960,3,[0,2,1],true) := mkSlice (w := 16) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (14757170082422194176,4,[3,2,0],true) := mkSlice (w := 18) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,3,4,2],false) := mkSlice (w := 1) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (6148914691236517205,6,[1,2,4,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SliceProp true s12_R s12_T (18446462603027742720,6,[2,1,3,0],true) := mkSlice (w := 16) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SliceProp true s12_R s12_T (868068828377776128,3,[0,3],true) := mkSlice (w := 18) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SliceProp true s12_R s12_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SliceProp true s12_R s12_T (1085102592571150095,6,[3,0,1,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(217017207094444032,3,[0,3],true),(17294086455919964160,3,[0,1,4],false),(17361376567555522560,3,[0,1,3],false),(23925738098196565,3,[1,4,2],false),(289360691352306692,3,[3,4],false),(71776119077928960,3,[0,2,1],true),(14757170082422194176,4,[3,2,0],true),(12297829382473034410,4,[1,3,4,2],false),(6148914691236517205,6,[1,2,4,3],false),(18446462603027742720,6,[2,1,3,0],true),(868068828377776128,3,[0,3],true),(1080880403494997760,3,[0,1,4],false),(1085102592571150095,6,[3,0,1,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(1,0,1)]),(7,[]),(8,[(1,1,3),(0,0,4)]),(6,[]),(8,[(1,1,3)]),(9,[(1,2,3)]),(9,[(3,2,3)]),(10,[]),(9,[(1,0,2)]),(8,[(2,2,3)]),(8,[(1,2,3)]),(11,[]),(8,[]),(8,[(2,2,3),(1,1,3)]),(12,[]),(9,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,10,11,14,16,18,22,23,25,27,29,31],[0,1,2,3,4,8,9,12,13,17,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,1024,2048,16384,65536,262144,4194304,8388608,33554432,134217728,536870912,2147483648]
def s12_QM : List Nat := [1,2,4,8,16,256,512,4096,8192,131072,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 22 22 131071 13 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,16777344]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,4,1,3,2,5,14,7,9,6,20,10,18,21,8,12],[13,11,29,33,23,30,32,27,28,31,24,25,58,128,22,26],[34,37,40,44,47,51,53,55,56,57,59,66,70,78,103,142],[145,16,35,36,39,45,52,54,61,68]]
def s12_d_3 := dS 60 [0x7cd9a19475d0193ad4027d9a19483d5897dc84581972ec8458193adc845823adc847c5814d19448d589a194b4d5842dc8421d589a1945827d9a24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 22 2 [0x1e0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 12 = s12_d_3.length := by decide +kernel
def s12_d_4 := dS 350 [0x7cd319c8575d83d019c8575d01942dc8501972ec8150272ec81507cd9a215bc09a43d475d09a1940193adc815023adc815bc21d09a1521d09a191521d9a61e215027d319c85027d9a21558242d53d4583297d53d583d585297d558c5e3519583d5819c84581942dc845831997dc8558242dc847c5819c847c58192c85589a243d4589a19c84589a192c855814d3243d55814d319c857c5814d21548d58319c8548d589a2155814d35195583f9d194e8583f9d25b4d585242d5b4d58319c85ade58350c55fd583190c5583190c53d583d585190c5585190c42d558520c42d541d583190c5583190cc85e8583b1e259b31d35195583519f9e531d35a0d195e3e31d35157c58019c855809a243d55809a19c8521d58319c8521d589a2155827d32c857c14d021548d09a21509a51ec815]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 12) (nx := s12_x_3) (dH s12_P 22 92 [0x9a00ca008a9a0ca0e022dd0ea1daaafa1fad4b1103ba033ba8a0300ea0e030b3d1da0e130b3005b40e0d5e0400d41b00d5bd1bd4b2e3440bd4aa42aa0d4bd]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 60 = s12_d_4.length := by decide +kernel
def s12_d_5_0 := dS 658 [0x21d09a2c81621d09a3216027d32c816c52f02c8150eb2f2c81509a2fdd1509a32fdd16ea0319c850d0e2c815008e2c8157c02c81509a2c815027d3521621d09a52162bd09a2c816006d32c8167c08cd2c816562f052155fd583192558319253d5583519253d683d5851925585242d458519242d5583519297d6e4d583519558c5e3521641d5831925583243dc8558319c84583192c857c582c815589a2c8155814d32c81648d5832c8165835243d5583519c855835192c865814d35216e85832c855831d35195e85831d3526583f9d215b4d58351926b4d41d583216b4d5832c816b4de85835265835297d0c65835190c558351920c641d58320c1658320cc816e8583520c6e8abd583526583b1e2159b583519269b31d3521658352f9e165835a0d1926e3e583521631d35a0d216abd35a0d2165803243dc86580319c857c5802c8165809a2c81621d5832c81614d032c81648d032c81658035243d65803519c8614d03521603f9d2155803f9d21658035190c67c72c81579a2c815590d0e52167c5902c8165909a2c8165909a52160b1d8c352658b1d352503b1e21508c326d21608b2f326d21658326d21506e0326d2165835282e541d583232d16583232dc81609a621558356192631d356216b1d356216030d2f2c81609a682c81693d03c8150351ec81503ff2f215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 60) (nx := s12_x_4) (dH s12_P 22 612 [0x211dd1b0e4114100e100115e41e14424a2210022e06a3e2001e20e00e22e02e211e411413e00e1004a4a271220e01e1225e0131302af110063031e066432e00e31c393029f3041f1e46a6a1e303ef300e38b3040f00130ae10c3e13bc026f30e100302e3ec36a3131d36a33ac1bc135a5a03cf1dd14e30e60303303ffd3e013137b11630635e0664344eb4014cb4140e02b944db03d0d90cc44032f39bd30992e00e3fbdc3090e3d3139b9c31a1a1e4d4d1e1bb4110044d4400d0d0e04404a4a4031fddd01dd1b0044041e01104000e304042e06a1e0030f404400300801d0140e10010101e104e34ab4300e36bca35a002ef0144d434414d0e4339bd35a153d301105a5a3d7a44dd00dd337a7b9cd301d501ad0108c01103314d433416b39a1108d001d14770e41ca4fa30e1dd1138a1103baea33da442e30990223300d10b2dd4a5b42aaddd0d0d11004400e202311e40e3441140e13e00e1004a4a4121212120e51e1770e1440e300113e3111e74e31e01220e0121e143e10124b220e9211530e1d512311e41]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 := dS 198 [0x72f03253d1683d0253d150242d53d150db2f2c81504c2f2c81507cd32c816bc0343dc8575d0319c8583d019c81501942dc815bc0319c8583d02c8150242dc815bc7c0c8157c019c8157c0192c81605a2f32c81675d09a21509a243d15bc09ac81509a19c81509a192c81609a61e2c8167c09a2157c09a2c8160361e2c816bc21d03c81621d0319c8167c21d02c816d3e21d0321621d09a215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 60) (nx := s12_x_4) (dH s12_P 69 232 [0x1e011051c50e31e03e41e10141051f04cf002204bf200e20e02204af20050f04ff1e01e2dd0030003ef02e33c030d50049f530e05ec52e300223320e0332e00e304df0e01048f530e150c52e11e40044e2002b9ba0e940e0d220fb0d0004af020e020e022d2204bf025e014eb48a44aa400d0220e0047f2021e0d0200220e04400ddb4ea442c4221e0ddc1214b045f00114e03e10047f2cdafc04a4add5b4a224ad043faa0014a22]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 := (s12_d_5_0 ++ s12_d_5_1)
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append s12_l_5_0 s12_l_5_1)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 131 = s12_d_5.length := by decide +kernel
def s12_d_6_0 := dS 700 [0xbc03c815bc032c8160319c81503192c8167c02c8157c032c816d3e032c816032c8313f1609a2c81509a32c81621d032c816032c8fdd1675d035216035243d16bc035c81603519c816035192c817ea032c816e4d032c8167c052157c052c81609a521509a52c81621d03521621d0352c817e8032c81608c32c8162bd032c816036e2f21595d032c81695d2bd05216006d35216032ebc81608cd32c81608cd52eb1603df2f21503fc2f5216ead032c8160377d2c81658351925e4d583521641d5832155832c81558352c816e85835255831d35216b4d5835216583520c16abd58352169b58352165835a0d216580351926e4d5803521741d580321658032c816580352c81731d0352165831d03521703520c165803520c17035a0d21658035a0d217e4d73521641d73215732c8157352c816ea5903521741d590321659032c816590352c8175908c3521795d590352175958352160b1d35216abd03521659292f032160326d21503526d216590326d2165903526d2175906e035217b4d035216035282e160fe03521641d03232d1603232dc81608c35232d175835232d165935232d160356192179b03521602d0352160352fdd160362c81658356216593562168bd032c81603682c81693d0352160351e5216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 131) (nx := s12_x_5) (dH s12_P 22 2096 [0xf0e32e00e151ca2e10e32233e01166e16d66d631e1dd0101a61d441a51afa5099011d22d32230111e0dd110174410440d22712212e53e3ea1000e31132d2300110e3002e377011d100173210201120e5a6e210105a5a0200e21272207cd7c010177377221e11e2010e25e0121007e12e04120e01130011e0116135e1ae0de169e16e634e0d101d0101060e1a441e31e19e010e34e18e07e12d121020550e10e50033e1221130e11a315311dd11530e210e50032e101102211d1e2112208b007b08801211e51e1522722ac3e51101548c4500117720e04e5d33100112200110d571e500ffda52551510e51e3750e31132d230e030e10e3554e31150032e10e31a1323231e40e1622141d1213121dd1e1a332217222e11e42e21212e26e146e10e5321212254432e16b1133e211211d1011e27a7a2233e20011052e210100e2120e310109a7a4e311e3144121144004e24e1220033e1ca12120e18e20032e233e2101011fa325e32202e7ad7a0e3114141dd0e10101100e70e53773231e20e5312e31e2121412018a711e20e0121e14e20e01e10e011e4002111a222e12e43e22e1020e1412120e1440e20011e210e214e2d22e14120e1210e0d1e010e4141148e17d72e01e141213e21e1d72e120e120e00e1000e13e010101010111e9111e9121d10b211aa399d0e94e18822d210e80e18002be180e3d3180033e1d1314e84e1,0xd01e26e06e200e2d0e0d0e0120223112e40023e0111e311e84e1d1180eee13e40e21210e21e1446e1002e1ce0d04ee01029f2210e0ba01ee00e21e00e14e006cf221022011a1171221e1d0074e11a172e12211d1e211223e01e10052f012e01010104e100112e900e92203223e0991530e1d210e50e150011e04e120034e16ce188de14e00e22e0110e02200e10e01206af0e22e04e1068f100d1e01e16e01222e011e91e2991e05122110e2994e11e0d01222e01e11e03e313e200d101ce00e1604ee0332210e01e10e31e01e16e03315e00e11e00e11e0110010010011002e16e01011001100110113e01e10e03060f305ef005cf05bf055f054f33d0dd330080013d0dd882e0051f33c049f048f3133c2ad301c03ff00880e0d030442e11e0116441e074d41e0d8e00e1504df047f56e0168e011e6d3e6d6d50e0052f0e699d944d050901a1a6d44d504cf2c50990e00e4d4400d0d114e41e00e1847e011d4470441e0d7e0050f04bf045ffc2e00e10e0be1001155d1e5d55003011e50154d4500110335755041fec55a7adddd7a7a757759a7a75a714400110551e5a02a5ad5a5ad5ad774141ddd5a10107c7c0e57571e5d5330e57703cfac1e50154d450e058810e750d041e017d70041e154d0e40e088140144d2e4d450e0446e011dd1144001e32b3bb3300e31315e3131038a00883322ab121312200316177172011,0x6644d41e908bf922085f03e607ef22013f099065c66221e02505250e20e55c52e25221e522530e22e01101251d3e65c50e01e908af944084f03d0d9005cf62b2e6307df442e3099025d5266020022000e3089f083f30933d30d31505bf57e311e4d242dd0e105affb4402ef107cf22102bf221944106ef081f3b069f221e10e9111e9211081f3b1129069f92e190010e0224e11e00e22e007bf21e01e1006ef0014d6e40e01106ff110e2142e1d0e4d4d200dd4e006ff081f3b06bf220059feb00bc4a07af079f2074f24a02af224a04ad8e0dd122106bf222e00e1222e0078f073f04a1b001d1dd11ddddddb1a212122d00cb0e122301107e411e2d2122d2044d4d4421a0e211e200e22e02e20e00e1201771e27e00e640e043e0056f0cc00744100e21e00e28e02200215e210e2000e200072f00660e00e300440442e06a1e0055f0bb0e04400e2002230021218001054f00e20]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 := dS 177 [0x351e2f2160b6e35216bc03519265fd031921603253d150319253d16035253d1603519253d1783d0521583d051921605242d150519242d1603522ad16ea03519260d0e5215008e5215bce4d03516e4d03519160350e2f216eee0352160da2f3521641dbc0321641d0319216032c81575d032c81603243dc816]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 131) (nx := s12_x_5) (dH s12_P 147 481 [0x227e00e24e072215e5100112200110553e200225c223200e31e00e20e31e035e013004c03e311e0630630e01e420030066222e922032202e63d222e309900e200206643223e033097f30096f395066f54e39e02e28e07221022020e01224420e06a065f8e008df4e02e302ee0331e031e033090f32e0d300064f04e306e800300ee108cf11063f801ee1333e830e00e6a83308ff36a3131d36a1062f83e31211310102120e3101072e30022072f200221e06a003e2003e29e0071f02ee019b22102ee0070f00ee06e17e00e6220e04e20e011e3060f01e34e0160300e3224e047e07441220e02006220e00e15e370039e173310e2100e22e023e012510066e2000e25e0130005ef03e3100630630e06e634e006ff10106ef0101063e1a2233222e13e46c42e2087f200e422e0d021d12014d6e4092f42441e010e64344086f40101005df40c44cb441]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 := (s12_d_6_0 ++ s12_d_6_1)
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append s12_l_6_0 s12_l_6_1)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 126 = s12_d_6.length := by decide +kernel
def s12_d_7 := dS 157 [0xbc03521603519216ea035216e4d03521641d03215032c8150352c816e803521608c352162bd03521695d0352160352eb1608cd35216ead03521603577d21658352155803521673521559035216035232d1603562168bd03521603685216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 126) (nx := s12_x_6) (dH s12_P 22 867 [0xee01db221ae006df0e03b1e0d2e0d4e0fa0e012d200d32e0a124c23e01012e0051f045f000c33226e1d41e0d20e0a07cf0a4c2001e10013ba3d311d00d1e01010050ffc002b1dc17b2e13e0ad7e0a11d66ddd66dd0e0a060f6605ffdddddd05ef05cf059f058f04ff043f66fb1ad1ad1acb1a9c1a1b1a0b1ad20e04d4d200dd0e0d00e60e0a4c0a0ad3e0a3e0dd110011dd0010100a0a054f0a053f0a0a03c1c00eb1dd128a211cc2210a11a0aea0a0a1e19e0d00ee004df08e19e0110004ee19e0d0102ee8008802ee01bb18c16e01e801880034e1d3e105bf8e188ae12e810e00e10110a2e1dde1ae0d5e0dce01032f221de01ae010e0d0119e800de1d11ae8057f4e807ee1be0d7e0dde00e10a2e0dae01e317e010dde0d01ee0ae1ae0110011009e1be01100117e0d07ee008ee11e3ad3a1e0dd0dd0d0e3a0e8082e00e2adddd0dd008801e3ad3a0e01dd1dd11001001013e01002e2a031f0e2a6b2a2a102a2a1da10e010e8101e1dd8b7ddab711fa7dd1e01e1004e3a1e0dd0dd2e010101e13a2e2a6e11e5d5513d1dd1151d1d131e1d5e2a9a2e2a15b3e1d50305d30e10a1d1ba3dddd110d1e1032a9a3d20302d323231122121d2128a2122d2d2117a1d1102110312131e1d2e2a9a2a2ad1e2a7e1200dd10e00e1d0e1d7e1d0aee1d2e1d01ee19e0dce0ce19e0110011009e14e84e1d114e80e1d0e1d5e100ee806ee1,0x3a3a0056c51e0083f207ef2079f078f06bf202e80223e03e3a5225022008803a6c50e01206df2d21e01e800158b2d5126c4e3ad1e3a086f0e3a00082f307df0077f076f06af069f33b30ad00dddd3e030080013dd00dd883e0052f3a2c2e3a2e3ab313d31303ca00882e0d8e0068f04]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
theorem s12_n_7 : 23 = s12_d_7.length := by decide +kernel
def s12_d_8 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := levelStep_fast (nl := 23) (nx := s12_x_7) (dH s12_P 22 44 [0xd3a3add3a3a0add0add0ad3a3addddd0add0add3a3ad2ad2ad2a0a2ad2ad2ad2a]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)

def s13_T : Nat := 12310777428973234904
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,4,6,7,9],[0,1,2,5,8,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,64,128,512]
def s13_QM : List Nat := [1,2,4,32,256,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 5 6 64 17043521 1073741823 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 2 [0x5e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 10004336276307086038
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (868082074056920076,3,[0,3],true) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (4222189076152335,3,[0,1],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (71777214294589695,6,[1,2,0],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true),(868082074056920076,3,[0,3],true),(17361641481138401520,3,[3,0,1],true),(4222189076152335,3,[0,1],false),(71777214294589695,6,[1,2,0],false),(3689348814741910323,4,[0,3,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,0,1),(0,0,2)]),(5,[]),(4,[(3,1,2)]),(4,[(0,0,2),(1,1,3)]),(4,[(3,0,2)]),(5,[(1,0,1)]),(4,[(2,0,2),(1,1,3)]),(4,[(1,0,1),(3,1,2)]),(4,[(1,0,1),(0,2,3)]),(4,[(0,0,2)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(4,[(1,1,2)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,4,6,7,9,11,15],[0,3,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,64,128,512,2048,32768]
def s14_QM : List Nat := [1,8,32,256,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 20 20 255 8 8 256 72340172838076673 18446744073709551615 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,0,5,3,2,6,8,17,20,4,13,10,11,12,15,16],[19,21,22,7,9,14,18,29,30]]
def s14_d_3 := dS 5 [0xc4db9e904]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 20 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 46 [0xc4d892f03559dec4d0355c4d0aa2f355cdec4d0355b9662f0325c4db9034c4de9054b9e9077d25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (dH s14_P 20 19 [0x49040030840e082e0d11]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 8 = s14_d_4.length := by decide +kernel
def s14_d_5 := dS 97 [0xa82f03525c4d0354492f03525dfe03525b82f052409c2f524b9bb0325b90377d25b909b2f3526035cdd40fa2f3240309e2403509e250350ae4e90577d25b9e9035260358e2f25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 8) (nx := s14_x_4) (dH s14_P 20 157 [0x5e31e00e3500ee08a5e07a6e0dddd3a3a1e00e3a57e022e0331e00e35be01e10dee03e15e01e30011332e0dd2a2e01010e082a2a1010e040e0440102ae03e303ee01e15e01e1a5e2be11a1a45404016e07e19e06aa665e0d901e900108002021e0d00422e09a9a450428e040]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 17 = s14_d_5.length := by decide +kernel
def s14_d_6 := dS 72 [0xbb03525ead0352503577d25077e3525a803525b90352503562512d035258bd03525ca035250368525e903525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 17) (nx := s14_x_5) (dH s14_P 20 280 [0x5e33e06e30ea5e02e36e0d0e0101ee00eca33e00e2002200226e010022077d708e702ee00e7312e0d00da5e08a2e0227e03e34e03e37e0d01ce01e1016e02e33e0d2e0d02e1007e5d00d001e501e1001007a5e50e12d1e0240e00e5a0e12e301515a5a0300e100211e08e103e11e37e03e32e012e052e3d3ce05000e4a01e21e04e1003e12e4a0e1d01e2dd2e2110e03e67e01e62e012e03e6d6ce02004eba0e0502ee08e13e0105e0a1e20d001e0a1d10110e0102e0a0e200e2d2000e10e0]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 12 = s14_d_6.length := by decide +kernel
def s14_d_7 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 12) (nx := s14_x_6) (dH s14_P 20 17 [0x5e6adddd0e6a5dddddddd]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 10995706271387654296
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,4],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16]
def s15_QM : List Nat := [1,2,4,32,64]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 2 5 32 33 1023 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 1 2 [0x1e0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 10272304543006887566
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,7],[0,5,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,128]
def s16_QM : List Nat := [1,32,64]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 7 3 3 8 73 511 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9263482833078222990
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,3,[3,2,0],true),(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[1,2,3,15],[0,5,6,9,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32768]
def s17_QM : List Nat := [1,32,64,512,1024,2048,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 255 4 8 256 16843009 4294967295 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,6,8,9,4,10]]
def s17_d_2 := dS 4 [0x56e3c83]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 3 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := by decide +kernel
def s17_d_3 := dS 20 [0xb903c8456e352412d03c84035cdd4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 1) (nx := s17_x_2) (dH s17_P 3 2 [0xdd]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 4 = s17_d_3.length := by decide +kernel
def s17_d_4 := dS 23 [0x35c84b90352512d03525e903525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 4) (nx := s17_x_3) (dH s17_P 3 13 [0x117436350d1d0]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := by decide +kernel
def s17_d_5 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (dH s17_P 3 19 [0xe1d3e105041e12d2d200d]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 2893606913523066920
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[3,5],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32]
def s18_QM : List Nat := [2,4,16,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 2 4 16 17 255 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 := dS 4 [0x353]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 2 [0x1e0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 11020476447301081328
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s19_B s15_B s15_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false),(12297829382473034410,3,[1,2,3],false),(17361641481138401520,4,[3,0,1],true),(18374966859414961920,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,6,7,11,12],[3,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32,64,128,2048,4096]
def s19_QM : List Nat := [8,256,512,1024,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 63 5 6 64 17043521 1073741823 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,2,3,1]]
def s19_d_4 := dS 6 [0xe903525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 4 1 [0x0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 1 = s19_d_4.length := by decide +kernel
def s19_d_5 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 1) (nx := s19_x_4) (dH s19_P 4 12 [0x7e21e13e21e1300d]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 11019913488757594350
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,6,[0,1,3],false) := mkSlice (w := 4) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,6,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[1,2,5,11,12],[0,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,32,2048,4096]
def s20_QM : List Nat := [1,256,512,1024,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 5 6 64 17043521 1073741823 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 2 [0xdee0]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 11096475850671823358
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,6,[0,1,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,6,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[1,2,4,5,11,12,15],[0,10,13])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,16,32,2048,4096,32768]
def s21_QM : List Nat := [1,1024,8192]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 7 7 3 8 299593 2097151 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 2 [0xdee0]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 10995803397778108654
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (13511005043687472,3,[0,4],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (93823560602965,3,[2,1,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (6148914691236517205,6,[2,3,1,4],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (23925738098196565,4,[2,1,4],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (723401728380766730,3,[3,4,1],true) := mkSlice (w := 1) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (67555025218437360,6,[0,1,4],false) := mkSlice (w := 4) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (67553994426286080,3,[0,1],true) := mkSlice (w := 20) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (56294136361779,3,[2,0,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (3689348814741910323,6,[2,3,0,4],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (3472328296227680304,4,[3,0,4],false) := mkSlice (w := 4) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (14355442858917939,4,[2,0,4],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_14 : SliceProp true s22_R s22_T (17293822573129236480,3,[0,1],true) := mkSlice (w := 28) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_15 : SliceProp true s22_R s22_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_16 : SliceProp true s22_R s22_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_17 : SliceProp true s22_R s22_T (868082074056920076,3,[3,4,0],true) := mkSlice (w := 2) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_18 : SliceProp true s22_R s22_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_19 : SliceProp true s22_R s22_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_20 : SliceProp true s22_R s22_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_21 : SliceProp true s22_R s22_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(13511005043687472,3,[0,4],false),(93823560602965,3,[2,1,3],false),(6148914691236517205,6,[2,3,1,4],false),(23925738098196565,4,[2,1,4],false),(723401728380766730,3,[3,4,1],true),(14699973487531969536,3,[0,2,4],false),(18374686483949813760,4,[0,1,2],false),(67555025218437360,6,[0,1,4],false),(67553994426286080,3,[0,1],true),(56294136361779,3,[2,0,3],false),(12249977906276641280,3,[1,2,4],false),(3689348814741910323,6,[2,3,0,4],false),(3472328296227680304,4,[3,0,4],false),(14355442858917939,4,[2,0,4],false),(17293822573129236480,3,[0,1],true),(1085102592571150095,6,[0,1,4,3],false),(18374966859414961920,6,[0,1,2,4],false),(868082074056920076,3,[3,4,0],true),(5787213827046133840,4,[3,1,4],false),(71777214294589695,7,[0,1,2,4],false),(4222189076152335,4,[0,1,4],false),(17361641481138401520,7,[0,1,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_21
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,2,3),(1,1,3)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(1,0,1),(3,0,2),(3,1,2)]),(8,[]),(7,[(1,0,1),(2,2,3)]),(9,[]),(10,[]),(11,[(1,1,3),(2,2,3)]),(12,[]),(11,[(2,2,3)]),(2,[(1,2,3)]),(2,[(1,1,3)]),(2,[]),(2,[(1,1,3),(0,0,4)]),(7,[(1,0,1),(3,1,2)]),(7,[(1,0,1),(3,0,2)]),(13,[]),(7,[(1,0,1)]),(7,[(1,0,1),(0,2,3)]),(14,[]),(15,[(1,2,3)]),(3,[(0,0,2)]),(7,[(2,0,1),(0,0,2)]),(7,[(3,0,2),(2,0,1)]),(16,[(0,0,1)]),(7,[(3,1,2),(1,0,3)]),(17,[]),(15,[(0,0,2),(1,2,3)]),(2,[(1,1,3),(3,0,4)]),(7,[(3,0,2),(3,1,2)]),(15,[(0,1,2),(1,2,3)]),(7,[(3,1,2)]),(11,[(1,1,3),(0,0,4)]),(11,[(1,1,3)]),(7,[(0,0,1)]),(11,[]),(2,[(2,2,3)]),(18,[]),(19,[(1,0,1),(3,1,3)]),(15,[]),(20,[]),(7,[(2,0,1),(2,2,3)]),(15,[(0,0,1)]),(2,[(2,0,3),(1,1,3)]),(7,[(2,0,1)]),(7,[]),(7,[(3,0,2)]),(7,[(3,0,2),(1,1,3)]),(7,[(0,0,2)]),(16,[]),(7,[(1,0,1),(0,0,2)]),(21,[(1,0,1),(3,1,3)]),(15,[(0,0,2)]),(15,[(0,1,2)]),(11,[(1,2,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[],[0]],[1,2,3,5,6,7,12,13,14,15,19,20,23,27,28,31],[0,4,8,9,10,11,16,17,18,21,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,4096,8192,16384,32768,524288,1048576,8388608,134217728,268435456,2147483648]
def s22_QM : List Nat := [1,16,256,512,1024,2048,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,536870912,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 60 60 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,8,5,4,10,6,3,17,40,11,50,13,0,36,22,31],[44,16,21,54,25,42,38,23,24,14,9,39,115,30,29,49],[18,51,202,53,15,2,33,41,69,82,102,111,120,124,140,150],[34,43,83,101,104,113,114,116,119,121]]
def s22_d_3 := dS 25 [0xf7eccd1414e031e99470d0378e47a89de9541fd4a6854]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 60 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 5 = s22_d_3.length := by decide +kernel
def s22_d_4 := dS 503 [0x59d55e40d315c9e8e2d71d55c9e871dc0e557b744d31511d00b2f31511d0ccd515efe05e031510d0ccd18854c017e31510dcbd03885703f7e885d6d0ccd515fad70d0388514e70d03995fad70d0399570d031e99557b70d0399570d03990b5fad70d031570d031e51570d030b1500d70d03885039978e885fad03998850399103f885c9a6d035579da6d0355a6d0387d257a70d03557a00d038857a89d035589d0399557b4c768150bd11d0681511d67e6851511d0680b154ccbd685157a11d068557b78c6888578c680b88511d768588578c680b25bfd7685257b58d68140cd68518857ae2d685885c9f5e6851593d00de9215e72f6852157a16e521589de9685157ae9e1d5885382f6852151fde9685157a30e685257b4a6818854a680b18854a680b2157a482f685257ac94a68557a4a68588593d4a995254a68521ed54a68d9d2152fd4a685254a9952a7d5782f6852154a6852a2e5f72f6852154a68523ed54a6854ad15c9e2d68515e2d685188504de2d5215e2de1d5215c94ae2d6855c94a685b2d57a4aebd6855ebde2d6851554e4a68d3d154a680ddd3d157a4a685d3d5e2d685d3d154a680dd215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 5) (nx := s22_x_3) (dH s22_P 60 64 [0xcfebd11eb0e10b0b03ef03ff044f03ef0bd2903ef0b4003efd0b0003df2e1000e1007f55222a2002303dfd03cf2e2abb1e2a0e6d1e0bb2a2a02a]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 84 = s22_d_4.length := by decide +kernel
def s22_d_5_0 := dS 663 [0x85dc1503995dc5c9054d685160d7e685157b7368188673680b18864c7685188611d06851511d0685188673680b2164c76852163c7368588679cd6852167a73685886bfd06852167368d9d216b52f068521608c2f685216736854ad167ae876852678c68588578c68528863c78c6852678c6852b2d6c908d06851608d0685188604d08d0521608d0e1d521608d586852167b58d03150cd03518867be9681885e9680b1885e9680b5188658d6851885e9680b21558d6852153ce968518860cd685215e968566d15e96851ad15c82f6852157ac9e9685167ae96858857ae968518867ae2d685216c9e96851b2d6f5e685215e999685885e968533d1500de96821593de9995216e9685211ed6e968d9d2152fde9685216e99952a7d16d72f6852157a04de95216e968521a2e616e685215e9e1d68518867ae9e1d5216e9685213ed6e96854ad15c915d6851515d68518857a15d68521615d9968521630e68521515d30e685216ace15d68521615d68521d13f6e5e15d6852167b4a0318864a030b18864a030b216c94a6854c94a685154a68518854a685218863c4a6852167a4a685257a4a6852164a996852593d4a6852164a6852a7d1604d4a6852164ae1d685216e2d6852154ae2d6852164a68521b2d6e5e6852154aebd6851554e4a03d3d164a030ddd3d164a685d3d154a030dd2164a6852d3d164a00e68521600e035d3d16,0x40d6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 84) (nx := s22_x_4) (dH s22_P 60 542 [0x1e20e020223e010e2002020111c069f014f2a11ac0c0f6b1c1d0e010d000e40013f06ef11006df013f06cf0e10bff0067f10550c2a112a2a4bb0befbb09c2e2a9cdd11d0e0bb00bbf0e000cf0d55d0b9f00bb01a0ab92064f293e13e2a063f0e2a1e2064f20e2a058f2a22a24e2a2e26b057f6b26b2a0e6d22a3e21e0222a231e22a056f2a22a6622662e20e00e22a2a063f2ad1e3003301e20e02001e20e0200220e0200054f20048f2e205cf0e2bb2200bb062f08cbb0047fdfa00061f043fd0e2004e20e0200e24e00e21e03060f30030332dfb6022ad2a051f2a2050f2a22a2204ff02004df26304ef6230e2000e2305ef046f204bf2a04cf2a231a22d2e2002205cfd2d0eb62d004afd2049f2a22a1e024e63e21e02059f0726231a2e0d2e00e622e06231afa2a058f2a2a057f2a2a056f124e2a0044f0043f07e67a2e2a00054f043f0e0048f000e67a01e2add2a2a8c0660e0047f00e2ad2a2a1a1a042f03ef661a1a00abddd0abfb04ef661e00e1a0fa2e00e6d0dd1ad06dd02a1a046f0d0d2a0d6debdd00dd1e0d0fa0041f03df00fad0fa5e0fa02a2ad00e600e600d0602a040f2a2a03ff2a0e6002a2addd00e60d02a03cf2a22e2ad2a2a0e1a0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 := dS 678 [0x27e351612d44d35188602b2f351886d6d582f035166fed5e03516d6d06b2f3516cfed6d035164cd5e03516d6d2cd03516762f035150341e58857bcac5d3157b0b0e315caf5d351886b4e03518867bca5831886ca5830b1886ca5830b21659de88bd0dc16ca583a8e0c16ca583a8e216082f40e352167b0c1d318860c1d30b18860c1d30b2163c0c1d358861fe0c1d3edd160c1d3b8eedd160c1d3b8e21694e035113f167b9fd031503ecd0b1503ecd0b5167b4c068150368e518867aa6d035267ac901d035671d98685216034d2f5157b039988503990b88503990b588670d03588570d03995570d039958867b0399188603990b188670d0351570d035188603990b2570d039952603990b21603993d2f5263c039958860399566d5039958853c0399533d600d039988500d0399288600d0333d1500d03233d1600d0399588600d03533d16039987d88570d0399685670d0368516039951ad5a6d03525a6d0399526c903995b2d6a6d03521679d03995b2d6c900d03681600d0368188600d03996888600d79d03681600d036833d1603996887d886039987d2b2d6036887d33d167a039958867a00d0321693d00d032160399521ed60399d9d21689d03685167a03e1d588603e1d99588603e1d533d167a84e035260399523ed61fd0368516039954ad167ae871d685267abfd0685267ac9e806856c9e85868557ae85868526,0xaad58fbd3526aad58354d5264c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 84) (nx := s22_x_4) (dH s22_P 108 308 [0x31993b0d8f3b141aa14120110d8f1aa910d8f4421eea20e90e011224b21e01cf110e20e90e2a901bf101af22a2a120e2a220e122992aaaa10e23e11e91c991e2013f2002302b076ffa12207ff29922dadafcdada207ef2cecda22000b083f0b20b900082f081f224080f00d4f07ff07ef07af0bda2c42090b1aada07bfaa101e0b07df0b3c0b0d0f0b07bf011aa1132da23da233da2123131221e00e20e0ea07af440e0fc2c0eda300dadaec0b0da02b02b00221e0075f23dc076f076f20075f0cc0040cc040e010dc02bcc0e1004cc03003060f31224a231bc070f2205dfbc205cf070f210e2305af21234a09c06af0e8a0e0661e06600007f007f0007f0007ffa]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_2 := dS 342 [0x7b4c10e03167b044d3157b4c044d3160bde811d03167be8c5d031605cd30b154c05cd351659de855e031659d40d03dc1640d03fcddc163bdfbd050c1640d03fcd2163bdfbd0521640d348e521604b2f3515d82f35215037e30c15037e54d215c9e86bd055c9e871d54e8e2d71d5216e871dc0e5216c9e8071d557b4c70316744d3518860bd11d03154fecbd0351611d067e351611d030b154ccbd035160bd11d031886744d3521605e03515771d358857b708c3886708c30b88611d7035886708c30b266bd0c0e521610dc5d031886017e3188510d030c1510d054d2153810d0388510d09821510d70388510d703288610d03db15e840d06d5216e806d92d5216e8362f0525e8282f05216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_2 : LevelN true s22_T 5 s22_d_5_2 := levelStep_fast (nl := 84) (nx := s22_x_4) (dH s22_P 108 220 [0x29190e1994c1e20e3b991e2025f1122cb92a2a5e101af1e9009208ff91108ff211e20e3f2119930e09933e03e105e1008ef008df07e1ca1108ef008df2e14e02e10011d2a214c22a1087f4c0def0dcf11025fd0e3a13a0e10b0110def108bf41d3b1e1025fd3e3a0e106bf1100def01e12a130eea089f552e1442e1069f2085f0d9f020fac023f21067f6c0daf020f1920c21014088f0dbf11087f110d9faaaacb11e0ea3002e11e04e144086f011085f020f00eaea0e16122115a2211]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 := (s22_d_5_0 ++ (s22_d_5_1 ++ s22_d_5_2))
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 (LevelN_append s22_l_5_1 s22_l_5_2))
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 252 = s22_d_5.length := by decide +kernel
def s22_d_6_0 := dS 737 [0x952b2d60399521b2d779d0399685170368533d16039968533d1700d036821600d03996821703996887d2177a036852177a0399521793d03995217036852b03f1703685211ed70368d9d2162fd03685217036852213f17039952a7d177a04d03521704d0399521703685d2f52170368521a2e703e1d68518877a03e1d521703e1d99521784e0368521703685213ed7036854ad16c9e8068516e8068518867ae80685267ae80685217e809968526e858685216e80a7e68516e80685dc16e80985216e840d685216e892d685216c9e803685177ae803526e8039952603685dc16054d685216c903685189701d035216039952896b6d0685216c9736851673685188673685218873c736852177a736852177368521b2d793d73685217736852a7d1704d7368521773e1d685217e8768521678c685216e8068521608d068521603995232d17736852eb17bb03995217bb736852177be9031886e9030b1886e9030b5188758d0351886e9030b21658d0352163ce903518870cd035216e903566d16bce9685216c9e968515e96851885e9685218863ce9685216e968b3d521601de96852167ae9685216e968521b2d6e99968521693de9685216e96852a7d1604de9685216e9e1d68521615d685215c94a0355c94a035164a03518864a035218873c4a0352174a6852154aebd035164a035d3d164a0352d3d174a00e035217c9035cae5,0x39]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 252) (nx := s22_x_5) (dH s22_P 60 1763 [0x111e00e7a131134113011007af2a2aaa101081f2a2ad1e1afc1a30110122101133114011000e4b022c22e04b110311331e01e20e020e07a2031a1a1e204e2a00075fbc01e2a8cfb8e605ff667a04ee2ad2a22add2a07af2a02e2dc2b21c022a2063fd2e7a051f6e7a05ef7a7a660e0662021a21a22d2362267e2d23e6050f6622022a2ad03e31a04ff0e1a31a1a36224e31e1ad1a32e00e1a3006602d25e323e0331e02e20020e060e2d22e3220d022ddd23302200c062f04ef04df0efa05dffa22622631a1a3001efa047ffad02fa1e2d21e31e200e3d2abebab2ab00d0231e0206cfac006602d200d300e1a00fa004cf1e005cf0044f1e070662332d0e20e2a04bf6622602d033d320e1a222e622d2060e22e322d2e20e304af6d2622a2a231a22d22330e2049f1a21a02d1e23321a1ad1a22add32a1e3203d06632d233221a1a048f0e1a31e1a02d6d261a31a362232d2d1e21e3dddd044fd622631a1a33e8a40e601e8a8c8a62e2a1e4002ee607a2e2a1e41e00e4fb400e2a1144113e02e67a01e2add2a2a4000e4051f40660e0aa11441100110e61ad050f61222a2a04ff15001a1a0dd66dd601a1ad1a1a02a2a1a60ddebd06dd6d1a1ad0e6043f60040f03ef003df1a1a0dd0dd02a2a4000e4d41e605e2a1144112e05600e6002a2add4000e4d402e2a03cf2a2a44221e01e601add6600e2ad0e2ad00ae18e6005ee1,0x5f1e21e32189f22308df3322060f23100a2f000a1f0e0440e06611662e02e7c098f07c20220e11e20e02009cf20e012117a7a1e0115a5afafa3e2004c0a4f20a3f0a2f2100a0f4cdbdb08091f221e02028e00a1f0007f00e007f00a0f00551e0884e0771e07700120e00e20020e012e2062e00e211e2100200220520e009ff1e01e100113e00e155103e13e0220e020e060e209ff22e5a1e21e0220e02001e20700108a044010166199fca0e1fafa2155221e13302e1211e022010e00e209ef2030e010222e060e20512109ef02e21e5a0022001e420ca2009df0e200e31e0120e43327720011011e042e01105520e311221e0334e0223e012e20020e01211771e0110e02e4183f44660e42e6198f0e6409bf09af094f40e14092f44099f0e408bf4404194f193f2e4182f447a7a466ba5c2e5095f408af014f6094f1089f1a4093f014f092f414c3fa07310088f18dfab56090fba5618bf6181fbaba18af6d180f1a0e0d00553e017ff2e07711773e0d0dd0055d553e0db4e0fa00771e012e20022e01211771e0dd00ddddb88003e800e21221123131e58a782312312012104e2acb4b92080f29082f4b2a0e12a2a056f112a99224bae1b9207ff291e4b055f116baa11aa99221b07efaa11aaaa111e6d4b2a4b4b44009207df290e0110aa11aa411401101b4b1b4b323c23054f112a12213110e3220e67a0e2a41e6207bf26,0x20e30bef20bdf0baf230b3f00330bcf20bbf12310131000baf0b6f4a10e00e40226205202e2ea20a9f0022004422442206ef200e260b5f0b2f50e00e400b9f0b8f30b0f3030aff3da1e0440e3006df46e30b7f330b6f0b5f0b0f0e00e404a0b4f00b3f4a0b2f310e00e401e23fa007730b1f2150b0f10141022042620aff4a259506cf00aef0adfda116062500510062011610aef150834a06bf4a22520adf1e21e3218cf223090f332206af232255123069f602210273260e21121e033700e216234a2535ac23230c224a323da234a234a2012623221121e03370221100e2023739c0abf0aaf220acf21063f0abf0a8f1155a3062f34a04a4a5a5a30aaf4a0a9f34a00a7fda0a5f114a00a8f00624a011620114a10a7f6a10837061f0a6f22520a]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 := dS 730 [0x341e52160341ec9d5217e80dc2f521673c9d52167bca031886ca030b1886ca030b51887cac5d3518860b0e351886ca030b216cac5d352160b0e352163cca0351887caf5d35216b4e035216ca03566d16ca035dc16ca92d35216c9ca035194d7ca65e35216c9ca583516ca58351886ca5835218873cca5835217ca58352eb17cabb5835217ca5831d3516ca58350c16ca583520c17ca5840e35217e8182f05216c90c1d35160c1d3518860c1d35218873c0c1d352177fe03bcd5160c1d35edd160c1d352edd1794e03bcd5217e803bcd5260c1d3528960c1d35232d17bb03bcd5217e80352aae60368518867b0368188603680b188603680b518879fd035188603ecd518864c068518862cd3685188603680b2169fd03521603ecd52164c06852163c0368518870368e52160371e521609cd6852160368b3d518870368566d16c901d0351601d035188601d03ec2f51601d0351ad16092d3521601d054d5216c901d0368517036851ad167a0358857ac903685177a036858867a0368518877a01d035267a01d035217039952167a098685217b6d035216c9036851b2d7bc0399526c903995160399588503995188603995288603995218873c03995263c039952170399b3d52679d03995160399533d1603995233d1700d039921600d03995217039987d2160399685217c903996851703996858860399685188701d0399526]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 252) (nx := s22_x_5) (dH s22_P 142 1607 [0x1004060e2011210cbf02e21e31e04433222c20e002df11441e02e0b0d2f00b20220dbf208b00aa11223e03311050e21e00e20bff00121e3226e012212e3110e030222e01e30120e00ddf00109df199f0c0f60e2055220bff02e21e31e0443322ec2009ee1922bb05ee10ddf10a2f19ef075f200648a4e2120abf1e21e922dc29228b20b1f18ef2092f9220b1f218ef9092f2b002492552332233202430bef20def0ddf204015030bbf008b0230e0110552016a300e100220123e011e21a0fdb0070dcf3e11e0ae13e010bcf04bc12e08b2030e0100e200da0e002dfda00e14e44e08b0da0dbf02eda0dafda2da0d9f0d8f0d7f0d6f0d5f0c8f0c4fda0c2fda02e2420e4202e9091e044220dada0d4f0d3fda0ccfda00d2f0d1f0e0aaaa00e11e4200125e011e20d0f22eda20cff0eda22dada0c7fda3e20e922000eda0cef0b1221aadada0c9f31eda5a5a3322330cdf32233da0ccf01530b0bda3020cbf2331e0110011002200da0e002dfda00e14e46e08b0da502eda008b020c9f0e0dada00c6f0c3f00eea00220524e01e2dada000c5fea000c8f00c7f0002dfda440c6f0c5f4e44e0300eda0c4f30da0c3fdada3301000c2f0dada0e01100eea016ada3e43e010e26234a10e0337000bcf0b9f4a10e00e406e2da20aaf20c1f0b7f0b4f120b1f221e0221e4221c2020b1f20c0f0b8f4a11e01e42e0220bff23301022002,0x1131221011000e20021e01122110311221e00e20021e0111e25a5a11224e020e032203e411441420022111e2422e401000e41e00e67a02e60f2f0f1f661e40110e40e06ba0f0f61e5ba8a00e50e1a00660e40601130e61e01ebf0eef0e64401e530e0ba0edf61e50ecf0011223e01e8f0e04e2a1144110e0442e00e8aca01e8a00ebf0eaf0e8f01e8a0e0aa1144110e0440e018a1a0e9f8a12210e8f15001a0002df113e48e0502e6000e7f0e6f4e2a1e0f2a2a44220e0441e01a0e5f8a8a0002df0e4f00100e2015e010222e034e00e1221123112312121014e0111e63e2011218b021e4a22001e21e427a7a204a4a0e3f22111e211220daf0d4f20e0f2e2197f221dcf2e909bf9922080f2926e4a210e20e2f0e211220d9f0d3f2211aa0e2196f220e909af992207ff294a10e1f10d8f211aa211aa07ef0b0b0e3f20b1e28b020e120aa1122992dada220e2f20e1f22011218b02211aa2e219242217c7c0e0f2013f3e2113e9099f99220012117a7a0220e6221e12e21e099449927a7a204a232211220d0f0cef2150e2112e32192f2235c33223c230b232020e11e25520e31122332da2dada011022551e21132e219232217c25a2115e9095f9900e2121177022010ccfaa1190f094f07af0dff221ca27a9da0dff011012216a5e5a01212e310b20112102150e2112e32233013f211e20e30e011213093f33277204a1001,0xf7f0900110552016a300e10e0123e019334a934a10e40012e23e0301211771e0441e53e46a3443fa41e2a220f6f20ecb0f2fcb29221f1f22110e21e7f110e21b228e5b26b0f1f6b293e21e6f112aa110e24b25baa11aaaa110e60f6f201cf221e0221e1224b28a8a0f5f92a991e40110911aa41109921e915b25a20f0f6b23221e5f111e213110e21b262620e00e2111e24b28a98a9440110e45599131137110990e213030f030f1e4f1aa100f4f010f3f101cf0f4f1e41e51e302ff5a02ef0f3f5a5a3301101221]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_2 := dS 709 [0x4c7035188711d0351511d03518867030b2164c70352173c70358867039cd5217703b3d5886703566d167035dc16792d352163808c35886771d3521602a2f35216262f035216708c35886708c3528873c708c3527b6d7352166bd05215e80351886e8035dc16e8035db1670352ae16bc10d03216c910d031510d03188510d032188610d58032163810d0321610d032189610d703216c903dcd51603dcd51886e801d2f521673dcd5216462f03521673d10d0321607a2f3521673d58fbd3521773d58354d5217e8035297d6d52f035216e803529ae6e803ad2f21670398e216e8006d5216a52f0352160a6e352160a6e06d35217e80e7e5216706d3521603c2f521503a2f3521610d03232d1606a2f35216aad58352515e5835216e840d052eb17e8092d52eb17bbc5d0351887bb2cd0351887027e351886bb035dc16bb580351887bb0350c16bb054d5216bb0985216bb70351887bb035db16007e351886036d2f5216e52f0352160a0e35188603b2f352164c12d035188712d00c2f351887d6d03515d6d035188612d035dc1612d92d3521601b2f3521612d71d35216192f035216862f03521612d0352ae1603cc2f52167bd0351886e8972f035267bd03528967bd035f03f1605b2f35216062f035216e80352dae63de03515e8035cdd167035013f1603c9d518865fe035216dce03c9d5217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6_2 : LevelN true s22_T 6 s22_d_6_2 := levelStep_fast (nl := 252) (nx := s22_x_5) (dH s22_P 142 1660 [0x5522e4558e18e56e100ee69e135e102249e11e8a5eea005a334eaea0e1014e30e50e0110552013110711000e5440e0de10e512e3103f3102f3de5201f1e5652e651177366200f1fff8a1621fef8a13b7bca21fdf9922a209900e1aaaa1e1101f0e97e1942241e93e15a3a2210e20112e2421109909baa1ca2022a01eea2210e20111e233211e30034f23034f2210e20332122e34e10e28e127eba0020f7baa101022a00eeaba2210e20112e2421109906e107b10e07a10110e4227e01a1a31e0122131100120e00e303e10eba2be103302a2a9aaaa2a1e90114411ca4110aaaa1e20e00e2a40e011055201300e1007110e0440e013a0faf1ca20100f020fff01f5f14242201e12eca0e3a1441141e3a0eca444e3a0eaa0e3a13a0fef1f9f0fcf0fbf0e3a11eaa13a3a114211f6f110f9f445e10e21e109900e3a5a04eea1f4fea0552003a04222e01101e30225e01105520131107113e0be15511e30e1a32e11ade1022409ee15e0112e08a8a0552001a042201144011011455241240e11e401210e3135e10018a10e04e11e0445a000e42e03013e077000e16e02e3aaa42e01e3a1144018e012212e3112e03e1004e155103e12e01e100115e00e10e09e18e6005ee12e21e062055200311012e01132e544338a542e56a340a0a13e4114a4a3e9011910f7f091e4a012199444a4a1e41e01105520131122012e0190e308ba43,0x400213f505520020af5a03a3a10e4222e01e5111e0209f30e022002e1010cf102e12e02e12212f21e00e1116f0e10e41132e177330e11e51207f140e13e400ee12e41e144ae11e000ee13e0115f114f11113f010af020f0e01e14408bf42e020ff0206f023f1e0220e08b0055112f551109f5508af1205f251089f5133e15e02e10e015ee104111f05e11e08a10e02e12e010e211e211e01e3a11012e00e12e21e06203eea11012e00e5002e544008a502eea204fea01a1a10e42201e11e011ca0e1012e010100112e0ce2a0ca03ee8a1ca1140110110f110010cf0010af00eca020bfdeaa02e18a1e14eca131101109f1eaea11a16eaa14e0303008a10ea10efea0180e410df44e301110cf11005e18415a10bf5a0e0131a1a3e11e0115e0110e010af0109f1e0eaea44008a10ea108fea2e41e06a031a01a2e02a1108a8a0163e4006e8a900e9112e08b099110012192e00e40e012e23e01211773e01e5774e044000e25e011e20131122116e014e03045a5a0116a300e1a002e4501101140e516a340e14e40e521318a0203f01034f01202f0e02e20e07701e2010e03e11e06e103e12e01e100115e01551012e012e21e06105522e5a012e05532e544330a141e516a340e1a3e47e5221e87c511107f106f00e20011055201311224e030e0110552016a300e100122000e50e01336534a13550012e22e01e20122e05e52e4,0x120f1099f11af20cf1ca201011ff02ca00e1001e103a1141e03a1100eca098fca006e3a11ef1e3a0e10219f11cf00e3a1e111bf11e3a3e1420e1216f1101113fca097f001e1222e1aa1119f4e109902e1112f34e16b5c330e11e516a16b2e12a222a0e1095f125a1ca2100118f02ca01020f020f0e10e030f094f1030f030f1e12a2a1e10e410e030f11093f125a1a1a221a1a24e101100e1441001100110e404e1002e144007b102e16a100e10e42204e5002e54]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_3 := dS 520 [0x8fe0352167b4c03154c07b2f3518874c10e0351887044d3518864c044d351887032d2f518864c10e035217044d352164c044d352170f5d351886a4e035216a4e0f5d35217682f039cd5217852f035216e811d035167be8031886e8030b1886e8c5d035188705cd351886e803d7e516e8030b216e8c5d035217e80f5d35217e803566d16c9e8580356e80350c1659de803dc16e803fcddc163bd580350c17e803fcd2163bd58035217e80e0e351887e80348e521740e0350c16d4e035dc16e8035d03f1640d035dc1640d0352dc1740d0e0e3521701d31d0351601d035dc1601d40d35216e80351ad16c9092d3516092d351886e8054d521631d0354d516092d35dc1662d035dc1662d92d35216e8035c03f16e8035c2f21638c958355e86bd05216c980e351580e351885c909851509851885ffe0985216092f71d35216e871d5215c9071d3516071d351886e8071d5216c9b6d03516b6d0351886c9e8035896e865e05216092d352194d705cd35157b70318867030b1886]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6_3 : LevelN true s22_T 6 s22_d_6_3 := levelStep_fast (nl := 252) (nx := s22_x_5) (dH s22_P 142 1122 [0xa5a21eaf2523a21e5a0e212ef99222cf0b12df20307b7b0523a210e20e3a21e9f2523a2255221e3a21112cf3320b212bf201301102a2a00102df9101012af32eea33ea0e33eea2110e4221e32e00e20e01e3a012e010e211e211e00e155200311014e012ff12ef00cf0e0229f05a00209ff22e03a2215a110405521e0ba12cf227f021221122115a5a012af3113111e0303311440e9129f9000e209ef00625a5a11223e00e20e01e5a220128f0010e202e21e01215522e5a226e03b1104110e03b00199f0e06e3b900e9112e09110411090e090221e012e23e030125e01103113003300101033425e034f00e91e02e91104010e00e90220e01e21e02225f25a223f5a03a3a10e26e0222f31e20128f2e02e21e01215522e5a225e02e21e060e2223f22e5a22070e0222f0e04e11e407e17a7e1220f21df0e1221f5e1125f110e02e11e00e155101e12e0be18e601dee1ce7a09e1220f1be6017ee1212f9e17e7a2204e10e28e122eba01e13137e15511e30e1a30e1124f0aee188110e52e10123f0122f0121f18a7e106645e10e8a40fee191e102245e1116f191e1caca9411121f04ee100ee06e12e002ee12e0ae12e00e15e010e03e10ae15e031101300e1001109b11400e16e6400e16e6198f4e6011120f11115fcb1e1911cbcb09bf7b1cb992a222a9e110ffcb6e1114f1192e16b09af217f16b99aa16b2e1025f226b11,0x3e0ae11e0221e12a22ff11120f1f2f2a20e0f22a2a1e12112137f0e3f2136f135f205ee3a0e21137f2922093b3b136f93b3e90110911aa41100e911ff9100f20e9135f9220228a8a3e2011218b02211aa3e21e40e2910203b3b933011012212e31103118f3324e9022be191e142240e10e9110f4f911034f2320111e213110e201100e345a5a0e2338e11e0ae11e0caca444e01e3a134f41003a110112e02e122e10e2133f21eef22a221211cb992ce10e2121edf222ef22123e16b9926c133f24222df7a997a7a00e9b1e1132f11131f1140012e61e1422663e100e16695e120012e2000e2a1102e12e02e10e20e121ecf2120e155224e16b3326c244215633665a5a151a33baba33e100111e08a107e11e00e40a1f408a40e01e162e066001e6c06c06c12e212e21e08a2055200311012e00e12e2122130f20eff2522e112ff99223e3a1523a3a51e25]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6 := (s22_d_6_0 ++ (s22_d_6_1 ++ (s22_d_6_2 ++ s22_d_6_3)))
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append s22_l_6_0 (LevelN_append s22_l_6_1 (LevelN_append s22_l_6_2 s22_l_6_3)))
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 373 = s22_d_6.length := by decide +kernel
def s22_d_7_0 := dS 749 [0xb92f0352194d7e803521897e8052194d6e80352194d7bc7035217c9703516703518867035218873c7035217703b3d5217e870352173808c3521770352194d7708c3521773521896e8035216035db1510d0321503dcd521673de803521773d08c3521773d58352160352e03f16035219ae60398e215006d35216aad035216035282e16e8035232d1770352eb1715e035216e8052eb16e80352eb17735232d16bb0351886bbe8035217bb0352194d7bb5803521738bb035217bb03521897bb7035217007e3521603521a13f60a0e3521612d0351886e812d03521738077e3521712d0352194d712d08c352177bd03521603521dae6035cdd1503c9d5216bcca035217c9ca03516ca0351886ca035218873cca035217ca03b3d5217cae8035217ca0352194d7ca0352eb17cabb035217ca58352160c1d3521603521aae603685216bc03685217c9036851603685188603685218873c036852170368b3d521701d03521601d036852177a0352167a0368521703521b2d60368521b2d703995216039968521793d03685217036852a7d1704d0368521703e1d685217e80685216e80368521703685218977368521603685232d17bb03685217bce9035217c9e903516e90351886e9035218873ce9035217e903b3d5217e96852154a03521603521cae6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7_0 : LevelN true s22_T 7 s22_d_7_0 := levelStep_fast (nl := 373) (nx := s22_x_6) (dH s22_P 60 4656 [0x38f038f02e8007ef2207df21e5a0773c2012707707bf0007af072fc202c121ec01e211e5a822803e282800442e801e824a0e2076f0e234a4a27222b2012171e277231eaf320e71e9dc91e32b0213311283301131cc0315311e3bc02328081e01d9f0e3771e30e704070f61c06ef4ba06dfba4037f037fba64106cf106bf46506af5069f6acbaba067f0c0e49c464d405ffbaba40e71d9fbe71d8f7785e7262660e22e32211062f12252252282215226612e321d6f61e281e237330e20e3277234a234a0e212d2e20a1216a322832e23d33221e1a21a1e23321e4a2212171e273221a320e60e02055f22e02e1b11442e07a601b1a1a1e42e01015001017000e1b1e400e1b44e601e8a054f8a66046feb601003cf10e601b61011e8a1e607a0cee1bd1b4b1bdd1b058f1b08eca48e7a01eca8cca7a7ad7a1017a7a0044f01017a7a0aa7a1011eca1e7a0e60e04e1b1a4b4bd4b1e1b64eca7e62fb26d4b6110110e60043f116166520566110aa11696221bd0e1a01ababa0e1a051f1a3042f111a15516a1a1a111a1a0e35a1a2e1b6000e1a40eba00e1a11a1d1a02ff1011e07e1bd1b001a1e41e00e4050f42e015513116a6a001001007003002add2add2a2ad2ad2a2a1a6dddd6dd6d1a1ad041fae7d770dd66dd601a1ad1a1a02a2a1a6ae84ae701e8d82e700a6d6509a5dd106ad1e1a6a04e804e709e1d08ee1ae86e108ee70,0xe20bef22e32122075f231eaf321e10bdfce12cce11edfbe1fadb097ffa02ee181e1771e171e1881e120bcf0bbf0baf2330b9f0b8f21125c155108ef11089f082f081f221e1fdbdb1f7f1f6f3306cf0efadb04effadb22622634a4a30b7f0a4f5c881e1f7720b6f87706cf88322bf711ee10b5fde122af8e12e322ab2097f1e20b4f21e32b0e211209ff09ef1e211e3bc0e21e0f221e6f0e306bf332204df230b3f00b2fda0b1f0b0f0aff0aefdada0adf0acfda0abf01eda2b0a0f00ada0aafda509a50a9f0a8f106a6a0a7f0a6f100ada0a5fda6a4ec441e7f40da41d7fda060fdada4701474801ecf00cc00da0dda1d5fdada080108074400a4f020a3f0a2f0a1f2330a0f025c09ff09ef2da095f08ffda08dfdada088f224a609df209cf209bf609af3099f0e4a098f31097f5c080f0220e0702828081f5f4330e4843737474004cf404a233252095f4a225222e4a21dff1e2906af1e92204bf26094f2093f233092f320e4a2213e273322091f2090f4a0e22e3225208ff10e25224a22e321def61e23069f8a1e32204af234a234a0e208ef208df2e4a3226a3221ddf223ac3322049f234c208bf1e23321eba221a324a08af3089f3088f1e4a6a324a4a33087f3086f34a632085f2332210e5a1dcf1e5a28233067f7e3048f1a30084f7c083f2005a038f07c225a01082f081f12080f02525221e5a07ff0e00c07c2205a0,0x5af7000e4f8a0e3f0e2f01a0e1f1a02a2a1a8ade800a8a255f8a509a50dff0def106a252f1e1a6a00e801470251f000dbf008a00daf024ef1a1a02e802b0100c1f07010ee10b5f2e1810d8fbe16e71101ee700e4a0d7f2e4a362232b21097f120b7f0a4fce4a3064f8e8230e71d9f6e71e31e84e74a0e2011210b3f025e4a1e01e422055f26620d7f220e4a212152012153e273321e4a0c5f0bff10bcf10b4f0b2f0a3f5e4a084ffc8a1e9f1e5f8a1e4a0e61f9f1eef6dc070f60e4a62e8a66054f8a660d7f0cee4a0d6f4a24a0d5f0d4f4a0cbf4a0c7f0d3f212120d2f20c4f20bdf10bbf0baf120b1f0b0f0a2f0a1faa24a4a12aa08af0d1f0e2245f2083f2ca21e4fca24a2ca7a7a2246f0e90d0f91f8f97a91c7a94a4a7a1eca97a28cca7a7a660e25e4a220cff22e4a0cef221221220cdf0e211220aff0aef21225225224e4a0ccf1e280e21e3f3e2241f232270e906ef3e922fb264a0cbf4a1e311330adf0acf315316a33111e5a1e2f1e5a306df3e3051f1a34a36220e38b331330c9f3313188320c8f23370e323df0e34a0c7f334e4a6320c6f21e3011310abf0315313116a6a021331126a3300282300444e30050f4000c5f0b0c4f20030b00b22344202e24231e032202e32200b7f0a0f00a10c3f2509a50c2f2106a310136a2236f0c0f20c1f235f00bff20b9f0b8f220a0f02e21e31e044332204ff200a4f24a0,0x9a109f9a9a551e0a6556108f5527cf65561e0ade70e4a106f6e4a327af31104f13103f102fce4a303ee8276f3ba3100fba6e4a36e8021e024e02e5b11222e07a205a1a1a1e22e01015001017005b5b2a002a0f1f1e2a8a0eff5e608a2e60259f01016605b61016604a1e607a0cee5b0fff5b25b0fef0fdf5b0f7f5b01e20ca202ca2ca0fcf2e7a0eef5e7a0ca2e7a0270f21017a7a0258f01017a7a0aa7a1010e7a0d7f1e7a0e60e066202ba21a220faf25a62265e20f9f23e60edf66220262226df22110122720257f112122520522110aa11226625b0f7f01e5aba0ecf0eba1a331a256f115a15516a5a5a115a5a0e31e1a62260082281eba0f6fba5a775a5a15a5a0f5f5a5a1011e00eba5a0066020f4f20e5a00824e044e015513116a6a0010010070033e02e20022e060e20f3f20e5a1a1a22070e00f2f0e00dcf0010d8f12e25a5a112064f20e02b001000b5f00700881e20f1f21e5a1e202280f0f2ab22720448822236f22110122720250f420e12e25a5a110e24208a2060e21e5a62284e280ebf68a2622720882224ff1120a227205221100a225520e5a110e20e2a25a1a2280e280e20eafba2322021a2e280e270221a1a200d9f111e216a320a0a11e2824a221100a2272000eff60eef0edf0ba0ecfba001cf01cfba60e40640ebf40eafbaba40e60e9f600e8f0e7f00e6fbaba080e48001011e7053e71d9f772,0x80a222e13a3a11a1a126e12e1a21a27b127f37b7b3143310e3ea30eaf3ba30a132126f2316a330a0a0e38832125f2331101101550e311e301a336a321a336a026e1fa137e1fafa2eba07e18812124f20eba16a21e11a1a03ee12118111e30e131a333e16a124e10e311e309b123f039f0e9b14143113eaeaba05ff330a1ba2122f2ba16ababa0a0ababa382281101101551442eba7701a6aba21aba1a7029b9b1121f116a6a4eba1e6a101101eaea13e6a00a1ba1509a5baba1174eba17080eba295f03eeba01e10a07000ee10aee1aae1294f2e172e1ce2a11ef2a2a6a6a2e1a1e6abe1a310e1a11df1a1351a53100ee1a3ba3ba1e9ae1a4a31e0a1eaa2e111cf1111bf01101e0a6e7a0a0e13e7a28ff28ef7a7a119a10e7a0285f00e17a7a00a7a0aca0e7a27bf7a7a0110e011a003a3a0110e010ff0e010af0e03a102108f203a3a08402101f23e01e3a118f3a0131101170e0117f007700105f00116f0070011fa7e11eea11fa0e13eba07e18415a28af5a18831e1289ffa1e14ae1000e11a31105a0e1288f5a5a3e1710283f15a5e15511e5a4224110e0110e2a0060e2a112f2a016a300a0a100100118e08a10527cf5011a01e1a275f1a08800700286f00700110e3a110f4e3a2e18e8114284f0010ef002e3a1103e800e3a1509a3a10df7e3a00e801e17027af010cf0702e10a0e19a0cee110bf2e18110afae10aee7,0x2e502aff2a01a1a1001e8a2a9f8a088007002b6f0070010aeeea7700e7b4eea110140f013ff04e58e72aef701be500a50e9a5ce3a01e102ee81142b3f2e52adf1e50702e3a1100e802e10a8e19a9a03ee113df2e18113cfbe16e71103ee700a0a9a9a551e6a1e0a9e82b0f5513af1e0a1e6a1e84a4a9a9a0e4a5536553139f9e832adf35513137f136fce4a35e82aaf353134f630e5661e33e85530e19a9a09ee112ff104ee67e10a8e1881e1133f2a7f1e171e10a6ae511700a51170e54e10e516601e1011062e583eea11408ee602e5203e3a211e21e50e21e50e1010260f2526221e5226206225522131121173329eea60e511550e611662e52e6061f568a563e57500a661e512a6f5a60a0a1668222e69a9a22a2a555a60e9a662528a20e5221e5a12ef02ee62a5f6121662127272126a612166255e67252a4fbe58e3a6e52a3f2e55e3a8850e3a22111e3a0e51e3a11212df212cf208a1218a0e5223e3a212185211552e2118a8a2208228520a225203e10a2255223a3a1121169927e5110e71e12e66e56aeea5770e10a100ee71e0a4eaa0a0a112e211ca0a0a0e1ca0a12bf1112af127f11123f1e0aca22ca29ef20e10eaa296faa0e1aaaa2caca0a0e17a0eaa11efaa7a23a25a3a2212e2121882820a0e2128f2216a320a0a12211ba3321a0211a12e214211021a03e11e3a225e10a1e16a1e11e20e1210e2311ba2,0x2faa7a7a110a10e7a0ca0e7a2bbf7a7a05e161e1ba1e1164f5e1163f1141157f155662e10e61e11e51e606ef7b16160e13e50e12c1f162e1ca2261e1162f4e1156f039f132e10eba06df330e11e516ababa2e11a5a5a1a5e10e41161f10eba17bba0e1160f7e160e115ff3e10011002e103e10e4000e1eaea1016a101e16a6a003e172e4012e400551e055440c40e03a102151f2012c0f5a03a3a1008402145f23e0610515ef501039f1101170e015df0077002b008007001115cf0e1002e1000e15510114af103e18e07e11efa2d0ffa002cff0e09e15e43e1442e1442cef1e40e11e512bef140e13e410e4158f4157f156f2e455006105150f501148f039f0baba10012e055449c400700144f2e08a1052c5f5012bdf03af01a1a10080e42b9f4088007000b7f007000cee1155f00ee12c9f171100ee703a3a1153f7e1881188010e50e21141e02e3a1100e8064f1e800e3a1509a3a152f7e3a00e1702b00c1f07050a50a3eea6556151f552c5f6556122fbaba287fde714ff14ef8a14df14cf8a0e82e8a14bf14af149f148f8a142f131f8a1e8de6a0147f8a146f90031a01a31a32b010100b7f0135053106a310136a002ee802baf0e0144f030300e305e80e012e20014e061055203a3a11012e013ef00113cf10e2013bf3a03a3a10080e2135f21e0138f00700143f0072e02e500610550e2a142f2a00a0a10010e016e,0x8e15e47e14422af448e12e45e116df7e103e101100115e02cff1e00e155103e12e00aee116cf00ee13e8110e52e12e089e11e8124e14411442288120e155222e1ab216bf24e1002e144000e1551012c4f100e10e42201e17a4e101010e010e0115501e1701e1001109b114600e16e6070f607b602c3f9b66110a10e608a0e62bcf6600e17a01ee616af2e61169f0e1168f11162f11160f1167f11402d1f11158f0123f1147a0e10e7a00e16e7a1c7a7a2dbf2daf7a7a2c8f7a02c]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_1 := dS 322 [0xb6e3521603518857b031885030b1885030b518864c03518862cd0351886030b2154c0352163c03518860f5d3521603b3d5188603566d1503589e216bce8035217c9e803516e80351886e8035218873ce8035217e803b3d5217e858035217e80a7e35168dee8035217035dc15e8035dc16e80352dc17e80e0e35217d4ee8035217e840d03521701de8035217092d35216e8092d3521762de803521738c90351638035188638e80352173858352160352189680e352150985215071d35216c90351896035189886b6d035216b6d03521897]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7_1 : LevelN true s22_T 7 s22_d_7_1 := levelStep_fast (nl := 373) (nx := s22_x_6) (dH s22_P 99 1764 [0x2e0fa002b5f12df005a00207bf22e012215a11084023c23e0660018bf18af00189fbaba0ab0186f0e07000c1f2e02e20e022fdf0e2187f22e5a220186f00235f0e0ec003a0e2185f20e5a112182f20e070e0184f3b183f90033b03b993003bf16bf03b993b33b3b380101080135053106a310136a0730b5f013702f7f0e015df0303029af0e3117f330f2f01eaf30235f2b1e003bf002b4f12cf1e012215a1108400111e05a00207af22e02f6f3b09180f90033b3b016bf070e0235f0017ef2e02e21e060e217ff22e5a22070e017ef000dcf003a0e217df25a5a17cf5a03a3a122145f20e02b009e117bf1ae600dee12eef8a1e6177f2e7f2e610ee115cf9e1ae7a002ee12edfca1e7a176f2e6f2e7a3e100115e00e155103e12e07e184123c21e0159f01117bf0aee177110e52e11e4000ee12e8f2e5f0e12c9f2eff12ee10b5f2e18be17112e72e12e30301179f1178f7e19e8de71177f1176f7e13c112d0f1551175f112e9f2e8f00ee71172f1171f7e1170f2e815513113731e1dbdb110e53116a31e16a35e81f1f31e115bfdb110e5311299f30e13115f35e801ee116ff2e18a116df7e17b3e161e10266f0dc02eee116ef2e1cade12c8f3e17a2e19090116ff116ef7e101e1010e5211e5a2e1f0e0155f012215a110265f03bf2bc20801e180110e52116a5a1e16a00e1702b00c1f07001ee101e12e1f5e0800ae12e0,0xfc0e8a04e3a00e1600c5f0184f060153f01ee3a166f1a1f1e3a11a0f0e119ff2e120e1221ca0e1ca0211419ef112e029cf110263f42083f202dff312f19cf2caca0aa190f1e1aa00e17a00c4f0183f07a02e13e3a1e119bf3e121e10e210e211e522119af1101221262f28a22120e11e5226e169926e11a11e5a1261f5a1a1a0e11e53e16a1011ba335a3e10e422101199f11a1a2e14e3a0e1198f4e1001103e16e00e1eaea1016a102e18004e3a0012e0197f06c00e6c4400551e0554407ff40e03a102196f2015a1108402182f23e07b10530bf50131101170e02f7f0e08007007002b002e18a0e18a04e3a153f7e3a211e03a11025ef4207ef201220e8a04e3a00e19a3a152f2602fdf02f6f060e012e21e03a105203a3a11012e08a02152f203a110112e011550a50a3eea3e9a152f55ca9a553a128f3a3aca30bf5515ef1e9a29bf3a3a118fca0f3f076fca03a5153f200550195f3a22194f5a5ca552ca020e50e24241e0308f2205a3a3a025df4207df20eca00e3a2303f5a1e3a18df055218bf0187f0180f017ff03e52003a3a2122192f22e3a11e252211e21e50e2306f2203a22025cf2521e3a225201e3a1121118af9923a190f0011a11a3a3a2201101225e5a3a25bf5a5a018ff01a1a1e3a303f3a5a3a3a1016a302e1189f335a1e02212e21e03a0e218df2016a303a3a1012e01a003a0e218cf203a3a0112e01,0xe11e9a153f11ca1e0a1e9a2c8f117a1e0aca7a0d7f7a0a0a9a1aff2e9a1a0f112def324f2e9a315f11169f274f0fff0d6f05ef9a02ee0a2e11e9a19ff112ddfaa11aa1e9a314f11168faa11aa273f0fef0d5f05df1e0a15ee1aa1e11eaa2e1ca6e1aa1e11eaa2e17a1272f0fdf0d4f05cf3a3a9a1aff9a3a2e9a2e19a9a0e1ca221e1ca211ca1e9a313f11167f2a0f1111cf271fca20d1f23eca1e1153f2aa1aef1e1aa20e17a1adf0d3f21acf1abf7a2663e9a2e11e9a011012af11290f7a2e9a100e15e7a00d0f909a7a92c8f00e17a7a0aa90e17a7a0ca0e7a31ff7a7a00e10a0a9a9a4e0a0e9a1119bf112d9f15511e6a310f11164f15511e6a26ff0faf0cff05af3a3a9a9a7e3a1121e1ca0e9a6e3a30ff11163f5e3a26efca20ccf20eca5e3a3e9a7e3a20e171a9f0cef21a8f1a7f7207ee12d7f1aaae1162f1aa2e126cf0f7f0cbf058fbe1ca0e131bf0e17a0e11a6f0e17b7b11a6f7e1199f112d6f1551311373111eba110e53114e6a3831a5f1a4f0c9f38318f31e1ba10e5312e6a330f6fba23df3bace12e0a00ee12d5f12eaa2e1ca6e1160f12eaa2e17a4400c7f01e0a3e12e9a1198f112d4f1e9a1e0a30df1115ff1e9a1e0a269f0f4f0c6f056f21ee11a2f2e18ce16a6a3e1330303e100111e00e155103e12e011153f5e100113e0115500e15502e12f0f18a0e18a03a114197f0016df003a110264f40084f,0x23ee11b0f0e18ae12e30305510a0a3e9a2]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7 := (s22_d_7_0 ++ s22_d_7_1)
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := (LevelN_append s22_l_7_0 s22_l_7_1)
def s22_x_7 := toC16 s22_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_7 : 145 = s22_d_7.length := by decide +kernel
def s22_d_8 := dS 117 [0xbc035216c9035150351885035218863c03521603b3d5216e80352163803521603521896703521673d035216035232d16bb03521612d035216ca03521603685216e9035216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 145) (nx := s22_x_7) (dH s22_P 60 854 [0xf710a7719a7716a7710a771137f81e70a5f135f6e719a10a19a10a110a3f10a2f110a16a10a16a6e10a1f0a0f81fb18130f09ef11124f15512c11101f12ef121f12df12ef12df77091f77155110cf1170f4f7d709bf09af9b099f098f9b9b097f9b5c9b9bba6095f125f093f092f611cf082f6ecbaba100f1e7091f2e707ef6e7d77121f770a0a1e708ff9a1e711ff6a1e70a0a1e780e711ef3e70a0a9a9a3e0a65564c5508bf5e0a08af2e70abe711af0e7088f0e70a70a118f0a72e0a1e780e7117f1e71e9a085f9a9a5084f50a0a9a9a55701ee0a56083f55113f081f1e9a5865e0a111f110f5507ef71e0a674e0a70f3f7d70e0a07df0a0a6a6a7e0a3c807bf86e0a80a07affc2cec5e0a8061feb8107f0e6a075f0e6a5e0a881e0a70e6adc0e6a0e0a2b7e0acc102f070f1c5e0a6e71e0a3e70fff0e706df0e73e0a06cf0a71e0a7780e70fcf0e70e5b06af069f5bac067f5b5b0c5b9c5b5bba6064f8063f868062f8061fbaba8060fae783e70f0f0e705ef0e70a0e79a0e76a0e70a0e705df2e705cf05bf4a05af059f4a4a058f4a057f1e4a056f055f054f8cfb051f050f04ff4a4a9a04ef9a04df4a4a6a04cf1e4a6a04bf04af049f80d9f0d8f84a80d7f4ad4a4a80e70dbf0daf7048f047f74a7046f4a0d6f4a4a72e87703ef877dd1bdd1b1bd1bd1b1b1a69e89e71e8d877d0e7d0e70a0e79a0e76a0e70a1e82e7,0xa0e9a0a0a6e10bef1112cf5e0a14ff1109bf5e0a0fbf06af05cf044f0a9a9a0cbf9a9a5e0a189a9a515df18579a9a50ccf1751e0a0bdf13cf134f12bf1e0a14ef0abf0a3f09af1e0a0faf069f05bf043f0cbf04ee0a8b0a9a0a0c9f0c8f0a0c3f0a0c1f0c7f9a9a157f0bcf13bf133f12af07df0a0a104f158f9a9a0c6f14df0aaf0a2f099f10ef0a0a2b0f9fac05af042f0a0a2e9a8e0a2e9a0c5f9aae0a9a0c4f1e9a189a0bbf11129f0a1e9a4e0a155f1e9a179a14cf11098f0a1e9a4e0a0f8f067f059f041f0e0a0c3f0e0a2e6a2e10baf11128f15516a2e0a14bf11097f15516a2e0a0f7f0c058f040f5e0a2e6a180e6a153f6a8170e6a0c2f6a710a0a10c1f110e6a02ee0a0c0f0a3e6a10b9f11127f0e0a13e6a86a150f0e6a14af115c0e0a13e6a76a0bff0e6a0f6f9c057f03ff0bef0bdf3a0bcf0bbf3a3a0baf3a0b9f1e3a139f8809df09cf883a11bf8080f07ff3a3c3a3a80b8f0a9f09ef095f3a4c083f3a10bf3a3acc0f1f8064fdd1e80a3a0b7f3a9a0b6f0b5f9a0b4f0b3f3a3a6a0b2f1e3a6a0b1f138f09df09cf70b0f056f0aff0aef0adf70acf10abf10aaf7e10a9f11094f1551fc11bc0a8f01ee70a7]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_x_8 := toC16 s22_d_8
theorem s22_n_8 : 17 = s22_d_8.length := by decide +kernel
def s22_d_9 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_9 : LevelN true s22_T 9 s22_d_9 := levelStep_fast (nl := 17) (nx := s22_x_8) (dH s22_P 60 40 [0x4cf04bf0a04af049f0a0a048f0a047f1e0a046f056f055f054f0a8cfb0ad0a0a050f057feb044f043f0a042f041f0a051f0a0ad04ffddd]) s22_cfg s22_l_8 s22_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 10 := lowSearch s22_B s22_l_9 (by decide +kernel)

def s23_T : Nat := 12320910682756000508
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[2,4,9],[0,1,8,10])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,16,512]
def s23_QM : List Nat := [1,2,256,1024]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 15 3 4 16 273 4095 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 9850085635391654066
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (723401728380766730,3,[1,3],true) := mkSlice (w := 1) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s24_B s6_B s6_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,4,[0,2,1],false),(723401728380766730,3,[1,3],true),(17361641481138401520,3,[3,1,0],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,4,5,7,11,15],[0,3,6,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,16,32,128,2048,32768]
def s24_QM : List Nat := [1,8,64,512,1024,4096,8192,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 255 6 8 256 1103823438081 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,0,2,3,5,6,8,23,13,4,7,9,10,11,12,14],[15,16,19,24,25]]
def s24_d_2 := dS 8 [0x20eebc83038eeb3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 3 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 2 = s24_d_2.length := by decide +kernel
def s24_d_3 := dS 60 [0x20e32c8420e35247c0ebc8409aebc8409a5eb40338e24ca0ebc841ee0324e90ebc8473de95eb4031aec84e93a1e24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 2) (nx := s24_x_2) (dH s24_P 3 4 [0x9d3d]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 12 = s24_d_3.length := by decide +kernel
def s24_d_4 := dS 172 [0x7c032c8509a32c85a92f032c857c0352509a3525992f0352503ebc84035ebc8595d035eb566e035250352a03f5c4d0352573d035eb50cb2f352503e7e525ca032c8595dca0525ca052eb57de0352503520ae503a1e24ca03a1e25e9032c8595de90525e9052eb573de93525bde0352503521ae5cae93525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 12) (nx := s24_x_3) (dH s24_P 3 70 [0x24a01d03a100221d02a010200dd116500d0022040e0216d2d0e0202d20e030351910d40d1dd1]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 29 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 58 [0x41d0324032c840352c8595d035250352eb5ead0352503577d2573d03525ca03525e903525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 29) (nx := s24_x_4) (dH s24_P 3 167 [0x1e17e01ae0d22d0e1aa11020d1e107a01a01e11e02d22d19a0226e01e1716a617022011d00471202011d1d0e1d11080d8a15a0a020020e012d0e22e022d210220e0228e00e1d0e01053e0d8d4110ddd2e031dd11e0d0d1e030ddd00d1e03001dd14e0d]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 10 = s24_d_5.length := by decide +kernel
def s24_d_6 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 10) (nx := s24_x_5) (dH s24_P 3 23 [0x1d0dd11dd10dd00d012e0d0d]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 9836011886552844466
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,4,23,27],[0,3,6,12,17,19,20,21,22,25,26])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,16,8388608,134217728]
def s25_QM : List Nat := [1,8,64,4096,131072,524288,1048576,2097152,4194304,33554432,67108864]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 2047 4 11 2048 8594130945 17592186044415 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 2 [0x1dee0]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 623758066183571624
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[3,5,11],[1,2,4,9,13,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,32,2048]
def s26_QM : List Nat := [2,4,16,512,8192,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 63 3 6 64 4161 262143 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 0 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 12465028069888666876
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(18374966859414961920,3,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[2,3,4,5,6,10],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,64,1024]
def s27_QM : List Nat := [1,2,4096,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 15 6 4 16 1118481 16777215 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 1 1 [0x0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 12460524401540771052
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[2,5,6,10],[0,1,4,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,32,64,1024]
def s28_QM : List Nat := [1,2,16,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 31 4 5 32 33825 1048575 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 0 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 12304021926451391168
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s29_B s1_B s1_L (by decide +kernel)
def s29_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[6,7,9],[0,1,2,3,4,5,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [64,128,512]
def s29_QM : List Nat := [1,2,4,8,16,32,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 127 3 7 128 16513 2097151 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 := dS 5 [0x3524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s29_P 1 1 [0x0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 12304096693242097344
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (281470681808895,4,[1,3,0,2],false) := mkSlice (w := 0) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[1,3,0,2],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[7,9,10,14,22,27,31],[1,3,5,8,18,20,26,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [128,512,1024,16384,4194304,134217728,2147483648]
def s30_QM : List Nat := [2,8,32,256,262144,1048576,67108864,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 5 5 255 7 8 256 282578800148737 72057594037927935 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,4]]
def s30_d_4 := dS 12 [0x41d032155935215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s30_P 5 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 2 = s30_d_4.length := by decide +kernel
def s30_d_5 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 2) (nx := s30_x_4) (dH s30_P 5 10 [0x43d21e100d0]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 4347958603510386
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s31_B s9_B s9_L (by decide +kernel)
def s31_Z : List SliceD := [(71777214294589695,6,[0,1,4,2],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[5,6,9,12,16,17,18],[7,8,11,21,22,24,25,26])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [32,64,512,4096,65536,131072,262144]
def s31_QM : List Nat := [128,256,2048,2097152,4194304,16777216,33554432,67108864]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 255 7 8 256 282578800148737 72057594037927935 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s31_P 1 2 [0x21ee0]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 9847364009104825700
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (17361641481138401520,8,[0,1,3,4],false) := mkSlice (w := 4) s32_B s14_B s14_L (by decide +kernel)
def s32_Z : List SliceD := [(17361641481138401520,8,[0,1,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[2,5,8,11,19,21,23],[0,1,3,4,7,9,17,18,24,29])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,32,256,2048,524288,2097152,8388608]
def s32_QM : List Nat := [1,2,8,16,128,512,131072,262144,16777216,536870912]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 1023 7 10 1024 1154048505100108801 (ofL [1152921504606846975,1023]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_8 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 0) (nx := []) (dH s32_P 1 2 [0x1dee0]) s32_cfg (LevelN_nil true s32_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 12308326574604678606
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,8,[3,0,4,2],false) := mkSlice (w := 0) s33_B s14_B s14_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,8,[3,0,4,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[1,2,3,7,10,12,15,16,22,27,29],[0,4,5,11,20,24,28])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,128,1024,4096,32768,65536,4194304,134217728,536870912]
def s33_QM : List Nat := [1,16,32,2048,1048576,16777216,268435456]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 127 11 7 128 (ofL [72624976668147841,1032]) (ofL [1152921504606846975,131071]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_8 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 0) (nx := []) (dH s33_P 1 2 [0x19ee0]) s33_cfg (LevelN_nil true s33_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 13228421965348654
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
def s34_Z : List SliceD := [(217020518514230019,3,[0,3,4],false),(1095216660735,3,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[2,3,5,8,15,17,18],[0,4,6,7,16,22,24,25,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,8,32,256,32768,131072,262144]
def s34_QM : List Nat := [1,16,64,128,65536,4194304,16777216,33554432,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 2 2 511 7 9 512 18049651735527937 9223372036854775807 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1]]
def s34_d_5 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s34_P 2 8 [0x3e1001100]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 12307463449386738892
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,3,11),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s35_B s19_B s19_L (by decide +kernel)
def s35_Z : List SliceD := [(1085102592571150095,6,[0,4,1,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[3,10,13,14,15,22,25],[1,5,8,9,11,12,20,24,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,1024,8192,16384,32768,4194304,33554432]
def s35_QM : List Nat := [2,32,256,512,2048,4096,1048576,16777216,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_6 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s35_P 1 2 [0x21ee0]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 39312522864208520
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s36_B s5_B s5_L (by decide +kernel)
def s36_Z : List SliceD := [(1085102592571150095,6,[0,1,4,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[3,9,11,15,16,17,19,23],[0,1,8,14,18,20,21,24,27,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [8,512,2048,32768,65536,131072,524288,8388608]
def s36_QM : List Nat := [1,2,256,16384,262144,1048576,2097152,16777216,134217728,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_6 := dS 6 [0x35215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s36_P 1 2 [0x1fee0]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def stop_T : Nat := 18134677392923949568
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,8,12),(3,1,9),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (983040,3,[0,1],true) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4042260480,3,[1,3,0],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (216176080698999552,6,[4,5,0],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (13889313181676863488,3,[4,3,0],false) := mkSlice (w := 38) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3472328295419215872,3,[4,3,0],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (251658240,3,[0,1],true) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2449995581255328256,3,[4,5],true) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (56294136361779,6,[3,2,5,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (93823560581120,3,[1,2,3],true) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4294967295,9,[1,3,2,0,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (723401728380766730,5,[4,1,3,5],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1080880403494997760,8,[0,4,5,1],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (50529027,4,[3,4,0],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (11574427654092267680,5,[4,1,3,5],false) := mkSlice (w := 5) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4294901760,6,[2,3,0,1],true) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (720586935663331840,4,[5,1,4],true) := mkSlice (w := 9) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4278190080,4,[0,2,1],true) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689348814741910323,10,[4,5,3,2,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1431633920,3,[1,2,3],true) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3472275313511104512,3,[5,3,0],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (16492674420480,4,[0,1,5],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3311419785987,4,[3,5,0],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (217020518514230019,7,[4,5,3,0],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1229782938247303441,4,[3,4,5,2],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4222189076152335,7,[4,0,5,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (71777214294589695,8,[4,0,5,1,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (14355442858917939,6,[4,5,0,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (6148820866244280320,3,[1,2,3],true) := mkSlice (w := 48) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4222189075169280,3,[1,0,4],true) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (224300372118528,3,[2,0,5],false) := mkSlice (w := 10) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (11529390970613309440,4,[5,1,4],true) := mkSlice (w := 13) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (144680345676153346,4,[4,5,3],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (225176545447116,4,[3,2,0,5],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,3,2,0,5],false) := mkSlice (w := 2) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (14355442855575552,3,[2,0,4],true) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,3,1,5,0],true) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,4,3,5,1],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (18374966859414961920,9,[4,2,1,0,5],false) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (3472328296227680304,6,[4,5,3,0],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (18446744069414584320,6,[1,2,3,0,4],true) := mkSlice (w := 32) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (56075093029632,4,[2,0,5],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (14699973484109365248,3,[4,2,0],false) := mkSlice (w := 42) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (3435973836,4,[0,3,2,4],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (3458817291183992832,4,[0,4,5],true) := mkSlice (w := 12) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (17361641481138401520,7,[4,3,1,0,5],false) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (281470681808895,7,[3,2,1,0,5],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
def stop_Z : List SliceD := [(983040,3,[0,1],true),(4042260480,3,[1,3,0],false),(216176080698999552,6,[4,5,0],false),(13889313181676863488,3,[4,3,0],false),(3472328295419215872,3,[4,3,0],false),(251658240,3,[0,1],true),(2449995581255328256,3,[4,5],true),(56294136361779,6,[3,2,5,0],false),(93823560581120,3,[1,2,3],true),(4294967295,9,[1,3,2,0,4],false),(723401728380766730,5,[4,1,3,5],false),(1080880403494997760,8,[0,4,5,1],false),(50529027,4,[3,4,0],false),(11574427654092267680,5,[4,1,3,5],false),(4294901760,6,[2,3,0,1],true),(720586935663331840,4,[5,1,4],true),(4278190080,4,[0,2,1],true),(3689348814741910323,10,[4,5,3,2,0],false),(1431633920,3,[1,2,3],true),(3472275313511104512,3,[5,3,0],false),(168430090,3,[1,3,4],false),(16492674420480,4,[0,1,5],false),(3311419785987,4,[3,5,0],false),(217020518514230019,7,[4,5,3,0],false),(1229782938247303441,4,[3,4,5,2],false),(4222189076152335,7,[4,0,5,1],false),(71777214294589695,8,[4,0,5,1,2],false),(14355442858917939,6,[4,5,0,2],false),(6148820866244280320,3,[1,2,3],true),(4222189075169280,3,[1,0,4],true),(224300372118528,3,[2,0,5],false),(11529390970613309440,4,[5,1,4],true),(144680345676153346,4,[4,5,3],false),(225176545447116,4,[3,2,0,5],false),(14757395258967641292,6,[4,3,2,0,5],false),(14355442855575552,3,[2,0,4],true),(18446462603027742720,7,[2,3,1,5,0],true),(1085102592571150095,9,[0,4,3,5,1],false),(18374966859414961920,9,[4,2,1,0,5],false),(3472328296227680304,6,[4,5,3,0],false),(18446744069414584320,6,[1,2,3,0,4],true),(56075093029632,4,[2,0,5],false),(252645135,6,[0,1,3,4],false),(14699973484109365248,3,[4,2,0],false),(2694881440,3,[1,3,4],false),(3435973836,4,[0,3,2,4],false),(3458817291183992832,4,[0,4,5],true),(17361641481138401520,7,[4,3,1,0,5],false),(281470681808895,7,[3,2,1,0,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1),(2,2,3)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(1,1,3)]),(8,[]),(9,[(3,0,4),(1,2,3),(0,1,6),(0,3,4),(1,7,8)]),(9,[(3,0,4),(1,2,3),(3,1,6),(0,3,4),(1,7,8)]),(9,[(3,0,4),(1,2,3),(0,1,6),(0,3,4),(0,5,6)]),(9,[(3,0,4),(1,2,3),(3,1,6),(0,3,4),(3,5,6)]),(10,[]),(11,[(0,0,1),(2,0,2),(1,1,2),(3,3,6)]),(9,[(0,3,4),(2,2,3),(3,0,4),(1,3,7)]),(9,[(1,2,3),(0,3,4),(3,0,4),(3,3,7)]),(12,[]),(13,[]),(14,[(1,0,2)]),(11,[(0,0,1),(1,1,2),(3,3,5)]),(15,[]),(16,[]),(17,[(0,0,4),(1,0,1),(1,3,4),(0,2,7)]),(18,[]),(9,[(3,0,4),(1,2,3),(0,3,4),(3,5,6)]),(19,[]),(20,[]),(11,[(1,1,2),(0,0,4)]),(11,[(1,1,2),(3,3,4),(3,0,5)]),(21,[]),(7,[(1,1,3),(0,0,4)]),(22,[]),(11,[(2,0,1),(1,3,4)]),(22,[(0,0,2)]),(7,[(1,1,3),(3,0,4)]),(17,[(0,0,4),(1,3,4),(3,5,6),(0,2,7)]),(17,[(1,0,1),(0,0,4),(1,3,4),(3,6,7)]),(23,[(3,0,3),(0,2,4)]),(11,[(2,0,1),(1,3,4),(0,0,5)]),(17,[(0,0,4),(1,3,4),(3,5,6),(3,2,7)]),(17,[(3,0,4),(2,3,4),(1,5,6),(0,2,7)]),(24,[(1,1,2)]),(9,[(1,2,3),(0,1,5),(0,3,4),(1,6,7)]),(9,[(1,2,3),(0,3,4),(3,0,4),(1,1,6)]),(9,[(1,2,3),(3,1,5),(0,3,4),(1,6,7)]),(9,[(1,2,3),(0,3,4),(3,0,4),(2,1,6)]),(25,[]),(9,[(0,3,4),(2,2,3),(3,0,4)]),(11,[(1,1,2),(3,3,4)]),(9,[(1,2,3),(0,3,4),(3,0,4),(0,1,5)]),(9,[(0,3,4),(1,2,3),(0,1,6),(2,4,6)]),(9,[(1,2,3),(0,3,4),(3,0,4),(3,1,5)]),(9,[(1,2,3),(0,3,4),(3,0,4),(1,3,7)]),(9,[(1,2,3),(0,3,4),(3,0,4),(0,5,7)]),(11,[(0,0,1),(2,0,2),(1,1,2)]),(26,[(1,1,4),(2,0,1)]),(12,[(0,0,2)]),(11,[(2,0,2),(1,1,2),(3,3,5)]),(11,[(1,1,2),(3,3,4),(1,0,5)]),(9,[(3,0,4),(1,2,3),(0,4,6),(0,1,6)]),(9,[(3,0,4),(1,2,3),(0,1,6),(0,5,6)]),(27,[(1,2,3)]),(25,[(0,0,1)]),(9,[(3,0,4),(1,2,3),(3,1,6),(3,5,6)]),(9,[(1,2,3),(0,3,4),(2,1,6),(2,4,5)]),(17,[(1,3,4),(1,0,1),(0,0,1),(0,4,6)]),(17,[(1,3,4),(1,0,1),(0,0,1),(0,2,6)]),(9,[(3,0,4),(3,2,3),(0,3,4),(1,5,6)]),(9,[(1,2,3),(0,3,4),(3,0,4)]),(9,[(1,2,3),(3,0,4),(1,3,6)]),(9,[(1,2,3),(3,0,4),(3,3,6)]),(9,[(2,2,3),(3,0,4),(1,3,6)]),(28,[]),(29,[]),(30,[]),(9,[(0,3,4),(3,0,4),(1,2,5),(1,3,6)]),(9,[(0,3,4),(3,0,4),(1,3,6),(2,2,5)]),(9,[(0,3,4),(3,0,4),(1,1,5),(1,3,6)]),(31,[]),(9,[(0,3,4),(3,0,4),(1,3,6),(2,1,5)]),(9,[(0,3,4),(3,0,4),(1,3,6)]),(17,[(1,0,1),(3,1,4),(2,1,4),(1,0,7)]),(14,[(1,2,3)]),(9,[(3,0,4),(0,3,4),(1,3,5),(3,6,7)]),(32,[]),(9,[(0,3,4),(3,0,4),(1,2,6),(2,3,6)]),(9,[(0,3,4),(3,0,4),(2,3,6),(3,2,6)]),(9,[(3,0,4),(0,3,4),(2,3,5),(1,2,7)]),(9,[(3,0,4),(3,2,5),(0,3,4),(1,3,6)]),(33,[]),(17,[(3,0,4),(2,0,4),(1,1,6),(1,5,7)]),(7,[]),(9,[(3,0,4),(2,3,4),(1,3,5)]),(34,[(3,0,3)]),(9,[(1,2,3),(0,3,4),(0,1,5)]),(9,[(1,2,3),(0,3,4),(3,1,5)]),(35,[]),(36,[(3,3,4),(1,2,5)]),(17,[(0,0,1),(1,0,1),(0,4,6),(2,2,7)]),(17,[(0,0,1),(1,0,1),(1,3,6),(0,4,6)]),(17,[(0,0,1),(1,0,1),(0,4,6),(3,3,6)]),(17,[(0,0,1),(1,0,1),(1,3,6),(3,4,7)]),(17,[(0,0,1),(1,0,1),(3,3,6),(1,4,7)]),(34,[(2,2,3)]),(11,[(0,0,1)]),(13,[(2,0,1)]),(24,[]),(11,[(2,0,1)]),(11,[(0,0,1),(1,2,4)]),(37,[(0,0,1),(1,1,3),(2,0,3)]),(38,[(0,0,3),(1,0,4),(2,3,4)]),(9,[(1,2,3),(0,3,4),(3,2,4)]),(11,[(0,0,1),(1,1,2)]),(14,[]),(17,[(0,0,4),(1,0,1),(1,3,4),(3,1,7)]),(17,[(1,3,4),(0,0,4),(1,0,1),(3,3,7)]),(23,[(3,0,3)]),(17,[(3,0,4),(1,3,5)]),(17,[(1,3,4),(3,0,4)]),(17,[(3,0,4),(1,3,4),(0,2,6)]),(39,[]),(9,[(1,2,3)]),(37,[(2,0,3),(1,1,3),(3,4,6)]),(17,[(1,0,1),(0,4,5),(1,3,4),(0,2,7)]),(17,[(1,0,1),(1,3,4),(0,2,6)]),(9,[(3,0,4),(1,2,3),(0,4,6)]),(17,[(1,0,1),(1,3,4),(0,0,6)]),(40,[]),(9,[(1,2,3),(3,0,4)]),(17,[(1,3,4),(1,0,1),(0,4,6),(2,2,7)]),(34,[]),(9,[(3,0,4),(2,3,5),(1,2,6)]),(37,[(1,1,3),(3,4,5),(1,0,6)]),(37,[(1,1,3),(3,4,5),(3,0,6)]),(37,[(1,1,3),(3,4,5),(2,0,6)]),(9,[(3,0,4),(1,2,3),(3,5,6)]),(17,[(1,3,4),(0,0,4),(0,2,4),(1,0,1)]),(7,[(1,1,3),(2,0,3)]),(17,[(1,3,4),(0,0,4),(2,2,4),(1,0,1)]),(17,[(1,3,4),(1,0,1),(2,2,4),(2,6,7)]),(17,[(1,3,4),(2,2,4),(1,0,1),(0,4,7)]),(17,[(0,0,4),(1,3,4),(3,5,6)]),(25,[(2,1,2)]),(17,[(3,0,4),(2,3,4),(1,5,6)]),(9,[(1,2,3),(0,3,4),(1,1,6)]),(9,[(1,2,3),(0,3,4),(2,1,6)]),(41,[(1,0,1)]),(17,[(1,3,4),(3,1,5),(0,0,4),(2,2,7)]),(9,[(1,2,3),(0,3,4),(3,3,4)]),(9,[(2,2,3),(0,3,4)]),(11,[(1,1,2)]),(17,[(1,3,4),(0,0,4),(1,0,1),(3,2,5)]),(9,[(1,2,3),(0,3,4),(2,4,5)]),(17,[(1,3,4),(0,0,4),(1,0,1),(3,4,7)]),(17,[(0,0,4),(1,3,4),(1,0,1)]),(17,[(3,0,4),(1,3,4),(3,5,6)]),(2,[(0,0,2)]),(11,[(0,0,1),(2,0,2)]),(17,[(1,0,1),(0,0,4),(2,3,4),(1,6,7)]),(17,[(3,0,4),(1,3,4),(2,0,1),(0,2,6)]),(17,[(3,0,4),(1,3,4),(2,0,1),(3,2,6)]),(9,[(2,2,3),(3,3,4)]),(9,[(1,2,3),(3,3,4),(0,1,5)]),(9,[(1,2,3),(3,3,4),(3,1,5)]),(9,[(1,2,3),(3,3,4),(0,4,5)]),(26,[(1,1,4),(2,0,1),(1,2,6)]),(17,[(3,1,4),(1,3,4),(3,5,6)]),(11,[(0,0,2),(1,3,4)]),(42,[]),(11,[(2,0,2),(1,1,2)]),(9,[(2,2,3),(3,0,4)]),(11,[(0,0,2)]),(9,[(1,2,3),(0,4,5),(0,1,5)]),(9,[(1,2,3),(3,0,4),(0,1,5)]),(17,[(1,3,4),(0,2,5),(2,0,1),(2,4,7)]),(17,[(1,3,4),(3,2,5),(3,0,5)]),(17,[(1,3,4),(3,2,5),(1,0,1),(0,4,7)]),(9,[(1,2,3),(3,0,4),(3,1,5)]),(25,[(2,0,1),(1,2,4)]),(38,[(1,1,3),(3,0,4),(2,3,6)]),(38,[(1,1,3),(0,0,4),(2,3,6)]),(11,[(0,1,2),(2,0,4)]),(17,[(1,3,4),(1,0,1),(0,4,6),(2,5,7)]),(17,[(1,3,4),(1,0,1),(0,4,6),(1,2,7)]),(17,[(1,3,4),(1,0,1),(0,2,6),(0,4,6)]),(17,[(1,3,4),(1,0,1),(0,4,6)]),(17,[(1,3,4),(1,0,1),(0,2,6),(3,4,6)]),(17,[(1,3,4),(1,0,1),(0,0,1)]),(9,[(1,2,3),(3,0,4),(0,5,6)]),(11,[(1,1,2),(3,3,4),(2,0,5)]),(9,[(0,3,4),(3,0,4),(3,2,3)]),(9,[(3,0,4),(3,2,3),(1,5,6)]),(9,[(1,2,3),(0,3,4)]),(17,[(2,3,4),(1,0,1)]),(17,[(2,3,4),(1,0,1),(0,0,4)]),(9,[(1,2,3),(3,3,4)]),(17,[(2,3,4),(3,1,4),(1,0,1),(0,4,7)]),(17,[(2,3,4),(3,1,4),(1,0,1),(3,4,7)]),(17,[(2,3,4),(1,0,1),(3,1,4)]),(17,[(2,3,4),(1,0,1),(0,4,6)]),(17,[(2,3,4),(1,0,1),(0,0,1)]),(37,[(1,1,3),(3,4,5),(0,0,6)]),(17,[(2,3,4),(1,0,1),(1,4,6)]),(9,[(2,2,3),(3,0,4),(3,3,6)]),(17,[(0,0,4),(1,0,1),(0,2,4),(1,3,7)]),(17,[(0,2,4),(1,3,5),(1,0,1),(0,4,7)]),(17,[(0,0,4),(1,0,1),(2,2,4),(1,1,7)]),(17,[(2,2,4),(1,0,1),(0,4,6),(1,3,7)]),(38,[(1,0,4),(3,2,5),(2,3,6)]),(17,[(0,0,4),(1,0,1),(2,2,4)]),(36,[(1,2,4)]),(9,[(3,0,4),(3,3,5)]),(17,[(0,0,4),(1,0,1),(1,3,6)]),(9,[(0,3,4),(3,0,4),(1,2,5)]),(21,[(3,1,2)]),(9,[(0,3,4),(3,0,4),(2,2,5)]),(43,[]),(9,[(0,3,4),(3,0,4),(1,1,5)]),(9,[(0,3,4),(3,0,4),(2,1,5)]),(17,[(0,0,4),(1,0,4),(3,5,6),(0,2,7)]),(17,[(0,0,4),(1,0,4),(3,5,6),(2,2,7)]),(17,[(0,0,4),(1,0,4),(3,5,6),(1,1,7)]),(11,[(2,0,2)]),(17,[(0,0,4),(3,1,4),(1,3,6),(0,2,7)]),(17,[(0,0,4),(3,1,4),(1,3,6),(3,2,7)]),(44,[]),(17,[(0,0,4),(3,1,4),(1,0,1)]),(9,[(0,3,4),(3,0,4)]),(9,[(0,3,4),(3,2,4)]),(17,[(0,0,4),(3,1,4),(1,0,1),(3,3,7)]),(17,[(1,0,1),(0,0,4),(2,5,6)]),(17,[(0,0,4),(1,0,1),(0,4,6)]),(9,[(0,3,4),(3,0,4),(3,3,6)]),(17,[(1,0,1),(2,1,4),(1,0,6)]),(9,[(0,3,4),(3,0,4),(2,3,6)]),(9,[(0,3,4),(3,0,4),(1,2,6)]),(17,[(0,0,4),(1,0,1),(3,3,6)]),(9,[(0,3,4),(3,0,4),(3,2,6)]),(17,[(1,0,1),(0,0,4),(3,3,5),(2,2,7)]),(17,[(3,0,4),(1,3,5),(0,2,6)]),(17,[(3,0,4),(2,0,4),(1,3,5)]),(17,[(3,0,4),(2,0,4),(2,2,5)]),(17,[(3,0,4),(1,1,5),(0,1,5)]),(45,[]),(17,[(2,3,4),(1,0,1),(2,4,6)]),(17,[(3,0,4),(1,1,5)]),(17,[(3,0,4),(3,1,2),(2,0,4),(1,1,7)]),(17,[(3,0,4),(2,0,4),(1,1,6),(0,2,7)]),(17,[(3,0,4),(2,0,4),(1,1,6),(2,2,7)]),(17,[(3,1,2),(2,4,5),(2,0,4),(1,1,7)]),(26,[(2,0,1),(1,2,5)]),(17,[(1,0,1),(0,4,5),(2,0,4),(1,1,7)]),(9,[(3,3,4),(3,0,4),(1,3,6)]),(11,[(2,0,2),(2,1,4)]),(17,[(3,1,4),(2,0,5),(1,3,5),(0,2,7)]),(46,[]),(7,[(1,2,3)]),(17,[(3,1,4),(1,0,1),(0,4,6),(2,3,7)]),(9,[(3,0,4),(1,3,5)]),(38,[(3,0,4),(2,3,5),(1,1,6)]),(17,[(1,0,1),(0,4,5),(1,2,6),(1,3,6)]),(17,[(1,0,1),(0,4,5),(1,3,6),(2,2,6)]),(17,[(1,0,1),(0,4,5),(2,3,6)]),(17,[(1,0,1),(0,4,5),(1,2,6)]),(23,[(1,0,1)]),(17,[(1,0,1),(0,1,4)]),(17,[(1,0,1),(0,0,1),(0,4,5)]),(17,[(1,0,1),(3,4,5)]),(17,[(1,0,1),(0,0,1),(1,4,5)]),(17,[(1,0,1),(0,0,1),(3,4,5)]),(17,[(1,0,1),(0,0,1),(1,3,5)]),(17,[(1,0,1),(0,0,1),(3,3,5)]),(17,[(1,0,1),(0,0,1),(0,2,5)]),(9,[(3,0,4),(0,3,5),(1,2,6)]),(9,[(3,0,4),(1,2,5),(0,3,5)]),(17,[(1,0,1),(1,0,4),(3,1,6)]),(9,[(3,0,4),(1,2,5),(2,3,5)]),(9,[(3,0,4),(2,3,5),(3,2,5)]),(9,[(3,0,4),(1,2,5),(3,3,6)]),(9,[(3,0,4),(3,2,5),(1,3,6)]),(37,[(0,0,1),(2,0,3)]),(38,[(0,0,3),(2,3,4)]),(17,[(1,3,4),(0,0,4),(1,0,3)]),(17,[(1,3,4),(1,1,3),(0,0,4)]),(17,[(1,3,4),(0,0,4),(0,2,5)]),(47,[]),(25,[(1,1,2)]),(17,[(0,0,4),(1,3,4),(3,1,6)]),(48,[]),(9,[(1,2,3),(2,4,5)]),(17,[(1,3,4),(3,0,4),(1,0,3)]),(17,[(2,0,3),(1,3,4),(3,0,4)]),(17,[(3,0,4),(1,3,4),(2,0,1)]),(37,[(3,0,1),(1,3,5)]),(11,[(3,0,1),(1,2,4)]),(9,[(1,2,3),(0,1,5)]),(9,[(0,3,4),(1,2,5)]),(17,[(1,3,4),(3,1,4),(1,1,3)]),(17,[(3,1,4),(1,3,4),(0,2,6)]),(9,[(1,2,3),(0,4,5)]),(37,[(1,1,3),(2,0,3)]),(11,[(3,0,1)]),(11,[(1,0,1)]),(9,[(1,2,3),(3,2,4),(2,1,6)]),(9,[(1,2,3),(3,2,4)]),(17,[(2,0,1),(1,3,4),(0,2,6)]),(17,[(1,3,4),(3,0,5)]),(17,[(1,0,1),(1,3,4),(3,1,6)]),(17,[(1,0,1),(1,3,4),(0,5,6)]),(17,[(1,3,4),(2,0,1),(2,4,6)]),(17,[(0,2,4),(1,3,4),(0,0,4)]),(17,[(1,3,4),(0,2,4),(1,0,1)]),(11,[(2,1,2)]),(17,[(1,3,4),(2,2,4),(1,0,6)]),(17,[(1,3,4),(2,2,4),(1,1,6)]),(9,[(1,2,3),(2,1,3)]),(17,[(0,0,4),(1,3,4),(2,2,4)]),(17,[(1,3,4),(2,2,4),(1,0,1)]),(17,[(2,2,4),(1,3,4),(2,0,1)]),(17,[(1,3,4),(0,0,4),(2,2,6)]),(17,[(1,3,4),(0,0,4),(1,1,6)]),(11,[]),(17,[(1,3,4),(0,0,4),(3,2,5)]),(9,[(1,2,3),(3,1,5)]),(17,[(0,0,4),(1,3,4),(3,1,2)]),(17,[(1,3,4),(1,0,4),(3,1,6)]),(17,[(1,3,4),(3,0,4),(2,2,6)]),(17,[(1,3,4),(3,0,4),(1,1,6)]),(17,[(1,3,4),(1,0,1),(2,4,6)]),(17,[(1,3,4),(3,1,4)]),(17,[(1,3,4),(3,0,4),(3,2,5)]),(17,[(1,3,4),(3,1,2)]),(17,[(3,0,4),(1,3,4),(1,0,1)]),(17,[(1,3,4),(2,0,4),(1,1,6)]),(9,[(2,2,3)]),(17,[(1,3,4),(1,1,4),(3,0,6)]),(9,[(1,2,3),(3,1,3)]),(17,[(1,3,4),(3,1,4),(2,2,6)]),(17,[(1,3,4),(3,1,4),(1,0,6)]),(17,[(1,3,4),(3,1,4),(3,2,5)]),(17,[(3,1,4),(1,3,4),(0,0,6)]),(17,[(1,3,4),(3,1,4),(3,0,5)]),(17,[(1,3,4),(0,0,2),(3,1,4)]),(9,[(0,1,4),(1,2,3)]),(17,[(3,0,2),(1,3,4),(3,1,4)]),(17,[(1,3,4),(1,0,1),(3,1,4)]),(17,[(1,3,4),(1,0,1),(3,2,5)]),(17,[(1,3,4),(2,0,1),(3,2,5)]),(9,[(1,2,3),(2,1,5)]),(17,[(1,3,4),(0,0,5),(1,1,6)]),(17,[(1,3,4),(3,1,2),(0,0,5)]),(17,[(1,3,4),(3,0,5),(2,2,6)]),(17,[(1,3,4),(3,0,5),(1,1,6)]),(17,[(1,0,1),(1,3,4),(3,5,6)]),(17,[(1,3,4),(1,0,1),(3,0,5)]),(17,[(1,3,4),(2,0,1),(3,0,5)]),(9,[(1,2,3),(2,4,5),(2,1,6)]),(26,[(1,1,4),(2,0,5)]),(17,[(1,3,4),(3,1,5),(2,2,6)]),(17,[(1,3,4),(3,1,5),(1,0,6)]),(17,[(1,3,4),(0,0,2),(3,1,5)]),(17,[(1,3,4),(0,0,2),(2,4,6)]),(17,[(0,0,2),(1,3,4),(3,5,6)]),(17,[(1,3,4),(0,0,2),(1,1,6)]),(9,[(1,2,3),(3,1,4)]),(17,[(1,3,4),(3,0,2),(2,4,6)]),(17,[(3,0,2),(1,3,4),(3,5,6)]),(17,[(1,3,4),(3,0,2),(1,1,6)]),(9,[(1,2,3),(1,1,3)]),(17,[(1,3,4),(3,1,2),(2,4,6)]),(17,[(3,1,2),(1,3,4),(3,5,6)]),(17,[(1,3,4),(3,1,2),(1,0,6)]),(38,[(1,1,3),(3,0,4)]),(38,[(0,0,4),(1,1,3)]),(17,[(1,3,4),(1,0,1),(3,4,6)]),(17,[(1,3,4),(1,0,1)]),(17,[(1,3,4),(1,0,1),(0,2,6)]),(17,[(2,0,1),(1,3,4),(3,5,6)]),(9,[(3,2,3),(0,4,5)]),(9,[(3,2,3),(2,4,5)]),(17,[(0,0,4),(1,0,1),(3,3,4)]),(9,[(0,3,4),(3,2,3)]),(17,[(3,0,4),(3,3,5)]),(17,[(3,0,4),(2,0,1),(3,3,4)]),(9,[(3,3,4),(3,2,3)]),(17,[(3,3,4),(1,0,1),(0,4,6)]),(9,[(3,0,4),(3,2,3)]),(17,[(2,3,4),(0,0,4),(1,1,6)]),(17,[(2,3,4),(1,0,4),(3,1,6)]),(17,[(2,3,4),(3,0,4)]),(17,[(2,3,4),(3,0,4),(1,1,6)]),(17,[(2,3,4),(3,1,4)]),(17,[(2,3,4),(3,0,4),(1,0,1)]),(17,[(2,3,4),(3,0,4),(2,0,1)]),(17,[(2,3,4),(2,0,4),(1,1,6)]),(17,[(2,3,4),(1,1,4),(3,0,6)]),(17,[(2,3,4),(3,1,4),(1,0,6)]),(17,[(2,3,4),(1,0,1),(3,4,6)]),(17,[(2,3,4),(2,0,1),(2,4,6)]),(17,[(0,0,4),(0,2,4),(1,3,6)]),(17,[(3,0,4),(0,2,4),(1,3,6)]),(9,[(0,1,3),(1,2,5)]),(17,[(3,1,4),(0,2,4),(1,3,6)]),(17,[(1,0,1),(0,2,4),(1,3,6)]),(17,[(2,0,1),(0,2,4),(1,3,6)]),(17,[(0,0,4),(0,2,4),(1,0,6)]),(17,[(3,1,4),(0,2,4),(1,1,6)]),(17,[(0,0,4),(1,0,1),(0,2,4)]),(17,[(3,0,4),(3,2,5)]),(17,[(0,2,4),(1,0,1),(0,4,6)]),(26,[(1,1,2)]),(17,[(1,0,1),(2,2,4),(1,1,6)]),(7,[(2,0,3)]),(17,[(2,2,4),(0,0,4),(1,3,6)]),(17,[(2,2,4),(3,0,4)]),(17,[(2,2,4),(3,0,4),(1,3,6)]),(17,[(2,2,4),(3,1,4),(1,3,6)]),(17,[(1,0,1),(2,2,4),(2,5,6)]),(17,[(2,2,4),(1,0,1),(0,4,6)]),(9,[(0,3,4),(1,2,5),(2,1,5)]),(9,[(0,3,4),(1,1,5),(1,2,5)]),(17,[(0,0,4),(3,1,2),(1,3,5)]),(17,[(1,1,4),(0,0,4),(1,3,6)]),(17,[(3,1,4),(0,0,4),(1,3,6)]),(9,[(0,3,4),(2,2,5)]),(9,[(0,3,4),(1,1,5)]),(17,[(1,1,4),(0,0,4),(1,2,6)]),(9,[(0,3,4),(2,1,5)]),(17,[(1,1,4),(0,0,4),(2,2,6)]),(17,[(3,1,4),(0,0,4),(2,2,6)]),(9,[(0,3,4),(3,3,4)]),(17,[(3,0,4),(2,0,4),(1,1,6)]),(9,[(0,3,4)]),(17,[(3,1,4),(0,0,4),(1,1,6)]),(17,[(0,0,4),(1,0,4),(3,5,6)]),(17,[(0,0,4),(1,0,4),(3,1,6)]),(17,[(0,0,4),(3,1,4),(1,3,6)]),(17,[(0,0,4),(3,1,4),(1,0,6)]),(17,[(0,0,4),(3,1,4),(1,0,3)]),(17,[(0,0,4),(3,1,4),(2,0,3)]),(17,[(0,0,4),(3,1,4),(1,1,3)]),(9,[(3,3,4)]),(17,[(0,0,4),(3,1,2),(1,5,6)]),(17,[(0,0,4),(1,0,1),(3,4,6)]),(17,[(1,0,1),(0,0,4)]),(17,[(0,0,4),(1,0,1),(0,2,6)]),(17,[(1,0,4),(3,1,4),(1,3,6)]),(17,[(1,0,4),(3,1,2),(2,5,6)]),(17,[(3,0,4),(2,3,5)]),(17,[(3,0,4),(2,2,5)]),(17,[(3,0,4),(2,0,4)]),(17,[(2,0,3),(3,0,4)]),(17,[(3,0,4),(3,1,5)]),(17,[(3,0,4),(0,1,5)]),(17,[(3,0,4),(1,2,4)]),(17,[(3,0,4),(2,1,4)]),(17,[(3,1,4),(3,0,5)]),(17,[(3,1,2),(3,0,4)]),(17,[(3,0,4),(1,3,5),(2,2,5)]),(17,[(3,0,4),(1,3,5),(3,2,6)]),(17,[(1,1,4),(3,0,4),(1,3,6)]),(17,[(3,1,4),(3,0,4),(1,3,6)]),(17,[(3,1,2),(3,0,4),(1,3,6)]),(17,[(2,0,4),(3,0,4),(1,5,6)]),(17,[(3,1,4),(1,3,5)]),(17,[(3,0,4),(3,1,4),(1,3,6)]),(17,[(3,1,4),(2,3,5)]),(17,[(1,1,3),(3,1,4)]),(17,[(3,0,4),(1,0,1),(3,1,4)]),(17,[(3,0,4),(2,0,3),(1,1,6)]),(17,[(3,0,4),(3,1,2),(1,5,6)]),(17,[(3,1,4),(2,0,4),(1,1,6)]),(17,[(1,1,3),(2,0,4),(1,1,6)]),(17,[(3,1,2),(2,0,4),(1,1,6)]),(17,[(2,0,4),(1,1,5),(1,3,6)]),(17,[(2,0,4),(1,1,5),(3,3,6)]),(17,[(2,0,4),(1,1,5),(0,2,6)]),(17,[(2,0,4),(1,1,5),(2,2,6)]),(17,[(2,0,4),(3,1,4),(1,3,6)]),(17,[(2,0,4),(3,1,4),(1,0,1)]),(26,[(2,0,1)]),(17,[(2,0,4),(3,1,2),(1,5,6)]),(17,[(3,1,4),(1,1,4),(1,3,5)]),(17,[(3,1,4),(1,1,4),(3,0,6)]),(17,[(1,1,4),(2,0,3),(2,2,6)]),(17,[(3,1,4),(1,1,3),(1,3,5)]),(17,[(3,1,4),(1,3,5),(0,2,6)]),(17,[(3,1,4),(1,3,5),(0,2,5)]),(9,[(1,2,3),(0,1,3)]),(17,[(3,1,4),(1,3,5),(2,2,5)]),(17,[(3,1,4),(1,3,5),(0,0,5)]),(17,[(3,1,4),(1,3,5),(1,0,5)]),(17,[(3,1,4),(1,3,5),(3,0,5)]),(17,[(3,1,4),(2,0,5),(1,3,5)]),(17,[(3,1,4),(1,3,5),(3,2,6)]),(17,[(3,1,4),(1,3,5),(0,0,6)]),(17,[(3,1,4),(1,3,5),(3,0,6)]),(17,[(3,1,4),(1,3,5),(1,1,6)]),(17,[(1,0,1),(3,1,4),(1,3,6)]),(17,[(0,0,2),(3,1,4),(1,3,6)]),(17,[(3,0,2),(3,1,4),(1,3,6)]),(17,[(3,1,4),(2,3,5),(1,0,5)]),(17,[(3,1,4),(2,3,5),(3,0,5)]),(17,[(1,0,1),(3,1,4),(2,3,6)]),(17,[(3,1,4),(0,2,5),(1,3,6)]),(17,[(3,1,4),(2,2,5),(2,0,5)]),(17,[(3,1,4),(0,0,5),(1,3,6)]),(17,[(3,1,4),(0,0,5),(2,2,6)]),(17,[(1,0,1),(3,1,4),(1,0,6)]),(17,[(3,1,4),(3,0,5),(1,3,6)]),(17,[(3,1,4),(1,0,1),(2,0,5)]),(17,[(3,1,4),(1,0,1),(1,3,6)]),(17,[(2,0,3),(3,1,4),(1,5,6)]),(9,[(3,2,4),(2,1,5)]),(17,[(3,1,4),(2,0,3),(2,2,6)]),(17,[(3,1,4),(2,0,3),(1,1,6)]),(17,[(3,1,4),(1,1,3),(3,0,6)]),(17,[(0,0,2),(3,1,4),(1,5,6)]),(17,[(3,1,4),(0,0,2),(1,1,6)]),(9,[(3,1,4)]),(17,[(1,0,1),(3,1,4),(0,4,5)]),(17,[(1,0,1),(3,1,4),(3,4,5)]),(17,[(1,0,1),(3,1,4)]),(17,[(3,1,4),(1,0,1),(3,3,6)]),(17,[(1,0,3),(3,4,5),(1,1,6)]),(17,[(2,0,3),(1,1,5),(0,4,6)]),(17,[(0,0,2),(2,4,5),(1,3,6)]),(17,[(0,0,2),(1,1,5),(0,4,6)]),(17,[(3,0,2),(2,4,5),(1,3,6)]),(17,[(3,1,2),(2,4,5),(1,3,6)]),(9,[(3,1,3),(1,2,5)]),(38,[(3,0,4),(2,3,5)]),(17,[(3,1,2),(1,0,5),(0,4,6)]),(17,[(1,0,1),(0,4,5),(1,3,6)]),(17,[(1,0,1),(0,4,5),(2,2,6)]),(17,[(1,0,1),(0,4,5),(3,1,6)]),(17,[(1,0,1),(0,4,5),(3,4,5)]),(17,[(1,0,1),(0,4,5)]),(17,[(1,0,1),(0,4,5),(3,3,5)]),(17,[(1,0,1),(0,2,5),(0,4,5)]),(17,[(1,0,1),(3,4,5),(1,1,6)]),(17,[(1,0,1),(0,2,5),(3,4,5)]),(17,[(1,0,1),(0,0,1)]),(17,[(1,0,1),(2,4,5)]),(9,[(3,0,4),(0,3,5)]),(17,[(1,0,1),(1,4,5)]),(9,[(3,0,4),(2,3,5)]),(17,[(1,0,1),(1,3,5)]),(9,[(3,0,4),(1,2,5)]),(17,[(1,0,1),(3,3,5)]),(9,[(3,0,4),(3,2,5)]),(17,[(1,0,1),(3,3,5),(2,2,6)]),(17,[(2,0,1),(2,4,5)]),(9,[(1,2,3),(3,2,3)]),(17,[(1,3,4),(0,0,4)]),(11,[(1,0,2)]),(17,[(0,0,4),(1,3,5)]),(17,[(1,3,4),(0,2,5)]),(17,[(1,3,4),(0,0,5)]),(17,[(1,3,4),(3,1,5)]),(17,[(1,3,4),(2,0,1)]),(17,[(1,3,4),(0,2,4)]),(17,[(1,3,4),(2,2,4)]),(17,[(1,3,4),(2,0,4)]),(17,[(1,3,4),(1,0,4)]),(17,[(1,1,4),(1,3,4)]),(17,[(1,3,4),(3,2,5)]),(17,[(1,3,4),(0,0,2)]),(17,[(1,3,4),(3,0,2)]),(17,[(3,3,4),(1,0,5)]),(9,[(3,2,3)]),(17,[(3,3,4),(1,1,5)]),(17,[(0,0,4),(3,3,4)]),(17,[(3,3,4),(3,0,4)]),(17,[(3,3,4),(3,1,4)]),(17,[(1,0,1),(3,3,4)]),(17,[(3,3,4),(2,0,1)]),(17,[(2,3,4),(0,0,4)]),(17,[(2,3,4),(1,0,4)]),(17,[(2,3,4),(2,0,4)]),(17,[(2,3,4),(1,1,4)]),(17,[(2,3,4),(2,0,1)]),(17,[(0,2,4),(1,3,5)]),(17,[(0,2,4),(1,0,5)]),(17,[(0,2,4),(1,1,5)]),(9,[(0,1,3)]),(17,[(0,0,4),(0,2,4)]),(17,[(0,2,4),(1,0,4)]),(17,[(0,2,4),(3,0,4)]),(17,[(0,2,4),(2,0,4)]),(9,[(3,1,3)]),(17,[(1,1,4),(0,2,4)]),(17,[(0,2,4),(3,1,4)]),(17,[(1,0,1),(0,2,4)]),(17,[(0,2,4),(2,0,1)]),(17,[(2,2,4),(1,0,5)]),(17,[(2,2,4),(1,1,5)]),(9,[(2,1,3)]),(17,[(0,0,4),(2,2,4)]),(9,[(1,1,3)]),(17,[(2,2,4),(3,1,4)]),(17,[(1,0,1),(2,2,4)]),(17,[(2,2,4),(2,0,1)]),(17,[(0,0,4),(1,0,4)]),(17,[(0,0,4),(2,2,5)]),(17,[(0,0,4),(1,1,5)]),(17,[(1,1,4),(0,0,4)]),(17,[(0,0,4),(3,1,4)]),(17,[(1,0,3),(0,0,4)]),(17,[(1,1,3),(0,0,4)]),(17,[(0,0,4),(3,1,2)]),(17,[(3,0,4),(1,0,4)]),(17,[(1,0,4),(3,1,4)]),(17,[(1,1,3),(1,0,4)]),(17,[(1,0,4),(0,2,5)]),(17,[(3,1,2),(1,0,4)]),(17,[(1,0,4),(3,1,5)]),(17,[(3,0,4)]),(17,[(1,1,4),(3,0,4)]),(17,[(3,0,4),(3,1,4)]),(17,[(3,0,4),(1,0,3)]),(17,[(1,1,3),(3,0,4)]),(17,[(3,0,4),(1,0,1)]),(17,[(3,0,4),(2,0,1)]),(9,[(3,3,4),(1,2,5)]),(17,[(2,0,4),(1,1,5)]),(11,[(3,0,1),(2,2,4)]),(17,[(2,0,4),(3,1,4)]),(17,[(1,1,3),(2,0,4)]),(17,[(2,0,4),(3,1,2)]),(17,[(1,1,4),(3,1,4)]),(17,[(1,1,4),(1,0,3)]),(17,[(1,1,4),(2,0,3)]),(9,[(0,1,4)]),(17,[(1,1,4),(0,0,2)]),(17,[(1,1,4),(3,0,2)]),(17,[(1,1,4),(0,2,5)]),(17,[(1,1,4),(0,0,5)]),(17,[(1,1,4),(3,0,5)]),(17,[(3,1,4),(3,3,5)]),(17,[(3,1,4),(0,2,5)]),(17,[(3,1,4),(2,2,5)]),(17,[(3,1,4),(0,0,5)]),(17,[(3,1,4),(1,0,5)]),(17,[(3,1,4),(2,0,5)]),(17,[(1,0,3),(3,1,4)]),(17,[(2,0,3),(3,1,4)]),(9,[(3,2,4)]),(17,[(0,0,2),(3,1,4)]),(17,[(3,0,2),(3,1,4)]),(17,[(1,0,3),(0,4,5)]),(17,[(1,0,3),(3,4,5)]),(17,[(1,0,3),(3,1,5)]),(17,[(2,0,3),(1,4,5)]),(17,[(2,0,3),(2,4,5)]),(17,[(2,0,3),(2,2,5)]),(17,[(2,0,3),(1,1,5)]),(17,[(1,1,3),(0,4,5)]),(17,[(1,1,3),(3,4,5)]),(17,[(1,1,3),(3,0,5)]),(17,[(0,0,2),(1,4,5)]),(17,[(0,0,2),(2,4,5)]),(17,[(0,0,2),(1,1,5)]),(17,[(3,0,2),(1,4,5)]),(17,[(3,0,2),(2,4,5)]),(17,[(3,0,2),(1,1,5)]),(17,[(3,1,2),(1,4,5)]),(17,[(3,1,2),(2,4,5)]),(17,[(3,1,2),(1,0,5)]),(38,[(3,0,4)]),(17,[(1,0,1)]),(9,[(3,0,4)]),(17,[(1,0,1),(0,2,5)]),(17,[(2,0,1),(1,4,5)]),(17,[(1,3,4)]),(17,[(3,3,4)]),(17,[(2,3,4)]),(17,[(0,2,4)]),(17,[(2,2,4)]),(17,[(0,0,4)]),(17,[(2,0,4)]),(17,[(1,0,4)]),(9,[]),(17,[(1,1,4)]),(17,[(3,1,4)]),(17,[(1,0,3)]),(17,[(2,0,3)]),(17,[(1,1,3)]),(17,[(0,0,2)]),(17,[(3,0,2)]),(17,[(3,1,2)]),(17,[(2,0,1)]),(17,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,11,12,13,14,15,16,19,23,24,27,28,30,31,32,40,44,46,48,49,51,53,55,57,59,60,61,62,63],[0,1,2,3,4,5,6,7,8,10,17,18,20,21,22,25,26,29,33,34,35,36,37,39,41,42,43,45,47,50,52,54,58])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,2048,4096,8192,16384,32768,65536,524288,8388608,16777216,134217728,268435456,1073741824,2147483648,4294967296,1099511627776,17592186044416,70368744177664,281474976710656,562949953421312,2251799813685248,9007199254740992,36028797018963968,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,131072,262144,1048576,2097152,4194304,33554432,67108864,536870912,8589934592,17179869184,34359738368,68719476736,137438953472,549755813888,2199023255552,4398046511104,8796093022208,35184372088832,140737488355328,1125899906842624,4503599627370496,18014398509481984,288230376151711744]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 694 694 8589934591 29 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,16777216]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,144115188075855871]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,8,13,4,21,19,114,18,30,7,3,105,1,6,47,289],[22,223,27,128,286,121,92,85,28,5,122,24,26,63,107,108],[79,143,169,33,20,131,90,193,97,74,32,322,113,433,31,49],[296,442,109,151,75,196,302,297,294,556]]
def stop_d_4 := dS 42 [0x28d78add113d578c3dadd113d51808048d953908dfd045087032e45080e6e4845087099e45]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 694 3 [0x2f2a0]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 7 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 683 [0x36113d6087834d61467834df0e614608034d61462934d3614608032e1450804832e14628d7836113d6e4e28d78314628d783add146783c3d6113d6e4e783c3d146783c3dadd146fb783c3d1460878c3d614678f0ec3d614608048d1e64608069fc2504842e1d8518383908066183808048661c080d924618080d925f8080d92508048d94518080d9626180348d9286098d92d85098d928b5087087e24608709dd24608706b9e46080e6e62460870622e4608dfd06246a3d0806246087057d64639087047d4639087056d463908297646f839087066f7d08704846b5d08704846fb087048460870483a462973483a460829748646f808704866183908706618087048660870fc62670674d228608080d6146080d8a6146e92f80d36146087080d64608705dd6461c08790246087901b2461808790250879047d246f7d087902460879056d246b5d08790246f80879025f8087903267903b7e2286f808790626180879062651d79038b579f62f034540d02b481467902b28b551d40d2b614696d0879024651d7903d857902b2d857902bbc2f2460851d70646d62f02b4814609a2f2b6146080d2b6146080d986146f808597626180859762608d6e90d62460820df6e624678369e614608099e14508090d4814608dfd0524608706b8d4608790d62460820d762460870e0d64660d08704846f80870548618087054860870484946,0x8090d9457834d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 7) (nx := stop_x_4) (dH stop_P 694 142 [0x10000af0000af32a2a2b8f333a3a30a2bcfd2bbf002fd002f9e03a3a3300ef02baf002e12baf000ef2baf0d22e02b7f02a002b9f2a0e000cf2ad2b8ffafa2a2add00bf3e0fafa2a0e0fa2e000af0009f00115e010fa1fafa06efa00efa8e03a03a90090011e00e3a03a9001e3a9000e3a4efa2a2a03002b6f1e030a5e0d0e0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 244 [0x8057e9dd24608090d22e14620d30dc92f521620d25d52128660d25d78521625d785cb21618380890d5261838c0d080b8618380806bb86f3e0870a2d46087039ea2d4620d30d75246f3da3d0805260870559e461808704dd261808705b8d6180820d752618a3d080526180870e0d5618c0d0870b861808706bb861808706b56a3d08090546a3d0805db46a3d0861d0246a3d08049246087049e494608cfd0492460870e0d494634e0870246183808a81b26790982d85a3d08a80246181c08a872696d080d9246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 7) (nx := stop_x_4) (dH stop_P 701 19 [0x2a2a02a2a0e0011f911e0011f010f00ff01]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 135 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 746 [0x18e2b614640d2b6214640d02b621479b7902b246c4e7902b62477940d2b6214751d02b61460879702467929732467972d03246796a0324679032d85790324d8651d79580346795802b24651d702b14608797062477923d0324679080d314679080d3614751d7036428751d036145a7702b62428739702b6147702b48146702b486147dde702b61477018e2b61470902b61464fd702b614751d702b614738080d3614739709861477098486147090986146f80859062170859069624718085906217085976246f859736228708597062471859736228708062163d6080b1d624608ba762460806b8d1460890d6214608090d621470820d621460820d062147080e0d614678319e6146aa7832a6147783e0d6146aa032a61477803e0d6147f8f9080526f80805692660d08048146783482a1467803482a147f80805481608054869460802c61467832c614603fc21c2d6180805692618080548160542e21d86f838080526183808056270982c61460986a9e14609848c8d14638098528b6d4d0985246ea098d924609864d6146703e0d64287087047d52470870556d24760d087062470870cb6247fb08705247087053a247ab087062470829756247f80870526f80870562745e23d035460870548460870548647f870354828718087056271870354828708097056470923d0354608704962477034849428702b492146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 135) (nx := stop_x_5) (dH stop_P 694 716 [0x119e0fafa014e0100e025fd025f12e03a3a0e13e01001103e919e0993e02e41101e90e408e218a11044002cdf00e92ccf900e2112e09101102e1ae0d00e3a7e00e3a03a900d099d1e092e04c0e04c0e0022f4c0e00e4c0e024f4c1e0023f0e09b4c01fafa1e0fa0ab2caf003a3a0040993e02210e08040e048e040e04040e03a3a2c7f1e4d41e03a3a2e02c7f1e04c0023f0e03a2e0022f4c1e03a3a0e09b9b04c0d0a3a3a003a1e03a04c3ad0e03a990e0c92c7f1e03a0e04c4cd4c0e03a3a883a2c6f002c6f0e03a00d02c5f1512a05112a2c4f15fafa002c5f0ab00ab0053e0abfafa00abd22a2c4f0e051fadfa2fafa2e301e10110ab1e011001e10ab0113e0fa0e14e3002bdf004e32a2ad1e33a3a0e30a2bff1001032a2a2bcf030a4e2a3d2a2e31e0a01df01df32a2a2bbf0110030a5e3002baf00300100e10e01e300ead0eea0e0403001000e3005e1033002b9f1e030a00d033d0e02e30e0ea1e0ea0e02b8f02e32e030331e05e301e100300100e101e3100be12e02b7f02e32e00e8a037e10e6a0000ef02a0e02a0e02a6e03a0a0a2b11009ae101101102a2a00a2a002baf7001019f16a6a02ad2b9f2a0dab1dab12ad00106a0010e0dab0011e07e1000e00ef2b8f00ef0e00e1b441e02b7f1e0017f0ab02b6f00d02b8f06a0e07d22000ef2b7f00ef0e07d2011e0ab044144015ab2b6f5007d20e00e0a900a0a9,0xe0a1e03a0e03e0a1e0cd0c0c3a03a90090e0d01e92cbf0e09fa05e3a9027f027f2cff6e01e024f0e026fd002c7f03a3a0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 746 [0x3803d92d866a03d92463803d928b60fb2f48d91460986e8d1460986218b609867d61461bd098481461bd098482147098621d8609821e614638098628b6d4d09862463809862d866a098624658098d92469b098d924639098d914609848d9146d4d03d924670357d64287087078d624718d08706247087047d6247f7d087062470870656d247b5d087062471c0870624708701b624796d0870624708706fa247fb0870624708703a624729736fa24729733a6247082976246f8087062645e23d0364602d0870624739087064639087064287392973642873908706147f839703628739708a6147fb703484287703483a42870870486460870486428729734864287703483a1470870486147f8703486287708a48614708704862471808706261839703628718703486287703fc6228770674d2147396a361466a348614606203f214609033a61470809061460929361460908a6146080d3614287f8080d36147f9080d36147080d361413d7080d3614133f718080d361470809706460929736460923d03646096a036467080d364287080d36145a7080970624708706db467035dd64287035dd6145a7087902451879032286c4e7902b24651d02b145087906246f8790322867903b7e2147f8790362287790328b57903248b6e879034846032b481461879036228701c2f621469b51d79034602b4814502b486146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 135) (nx := stop_x_5) (dH stop_P 722 668 [0xe02b2b00a3a03a3e01e11e3a222f4f24e0dd2f3f019f2dcf2eff2a2dbf51dab2bcfd15abd2f2f2a2bbfd2daf2eef036f2d9f010f2dff512b1035f035f2defd010f2cef511e02edf5051dab0012ecf5501012ebf20152f1f2eaf110050e10e010112f0f2e9f2c5f100ef0e12d8f2d5f12e51e1000e40404400440051017ffafa2f0f034f034f2e8f0e034f2efa2a2add017f1eab2e1f2f1f034f2a0d3a00e2a002e4fd2fa22a03a2e3f2edf3a2033f0022ecf2ebf08a02e9f032fabab032f2e7f0e032f4e02caf2e0f00dddd2eaf032f003add3a1e0ea1e05c2d2021e03aab3e02e8f2e7f2c4f100ef0e12ddf2d4f0e1030f2e6f1511dfa2fa2a2d02002fafa0d2e5f00d00303a08e3a20e02e3002e32e01002e11e02e4f0ae40e02e3f0d3a402df03ad4d04a011b1102ef114e02e1f2caf00abab4400e102e41e0104044003e4d402df002df0e0ab00111b11bab2e0f1102cf11ab1fa0e1ab1fafa0e14d402bf0ea2e02ddf0dee01dd13e0d002af1e15e0202e02af2e010efa03a90090e0992e3a0903ee0026f024f024f029f7e0028f4efa2d8ffa2d5f5efa2e02d4f6e00e10e0dddd00d1d1e17e022e12d6f4e01d1012fafa0d0e20041101e90e408e218a11044002d3f00e92d0f900e2112e09101102e19e02e3a7e03e3ace04e3a2fafa0d220038e0d00e3a0e04d0404ee0028f9e02e3a0a3a2d1f5e03a01e0a3a0e00a0a,0x4e17e3a2fdf3a5e11e3a1004e17e3a2fcf3a1e10014ee3a0e0a9e3a52e1000a0e01e3a2fcf3a190e13a3a01e12e3a2fdf3a190e13a3a00e1d0e1011b1e1d14e2b02a2a1e2b3a3a1efa2a02a003a1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 735 [0x8d7836146783c3d614678348c3d6147fb78348146783483a1460878486146783c3d61428728d780361477803c3d6147fb7803481477803483a1470878048614729783486147f808048616f9080486460b9d486146afd08a48146080486964608a48691460348a8d3a1470348ee2f614708048a8d614778348a8d614702c2f4861460348d1e6428703483a2113d7b5d034821470348c9e2147f7d080482147b5d080482147f8080486217afd08a48214708048696247180806fa217182936fa217180878621618f9080626180806962618390806161808048616180804862170346d21a4603620ed4618080681d217080fc621603fc218b60369fc228603fc2152d60348fc113d6034874d1460674d21286069674d214704874d145048674d1461804874d14623d08a624639085806147395878361475803483a14708580486147587834861470642e21d86f9038dd2d86f908a62d8608a621d8603488dd1d86080621d86783621d8624d3621d86381c0806247f8380806263839080646380804864618380806261838390362871838034862870346d2113d6034846d146390d1d61460d1d4861468ee03d9246080d92451803d9228603d92d8503d924d86080d96246f803d9228603d928b503d9248b60a0348d9460348d942860348d91413d7e80348d9460348d994d461bd03481460348003f1461803d962287180348d9147,0x2903483a147082904861472]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 135) (nx := stop_x_5) (dH stop_P 766 772 [0x2a2e9f00330e01e3030e00e30017f0033033007e3a003303cf3300abab32a0e0017f33003a3a1e00e0a3a3a0e00e400403300308ffafa0eaea003a00a3a0020d22e03bf30e03af3a3a0ab01e31e102e10e04e3000e15531e01e3130e1307f3110e3305f2e8ffafa0e303affa332a0e303af03af304f2e7f00332e003af010e35e0307f03fafa031e01002e6f0e01001e30e01e31003e100e133d331e011e01e31be03e3aae07e3a3005e3000e30e02e5f3300300311ee03a33039fbe02e30330e00e31e03e30e02e33e03a3a002e3a0e1b5050e2a3ab2a3038f03003017f00302e3306f03303a3a33001e3001e23e0503a3a50e0955e3a530e591e021e02e3d332e022005e33e1004e34e1002e32e10e01303f2f5f2a2a00301f2a2e100e12a2a305f2a002b2a00ab2a2aab3e2a0304f0e02b2b300f2a0017f0e0305f304ffafa01302f2fff2e12e0d2037f202d22fef201e31102e35e030330012e2b8a552214e2b23e01100fa2a05302f0e500fafa0055101100fa2b02e2bd2b18a1d102af3e121e102e02af005e85e3a5e802ee4111e51153a151153e12a301f2a2a1e5ababfa2a2a300f02a552fff50e05515e2bd2b2b3e121e101e12a112e81555e3a5e802ee4111e51153a151153e1880020e08022e2a008002bd3e2b02002fef082b2b2a00881e3a82b1e40022003a1e09e3a80e40e2a0e82e3a21037f2fefd20d80e0,0x3002ebf0331e02eaf003017f1e0ddd5e0ea0e0ea0e002bfddd2e0eaea3e00e30e033f030bf0e3000e30e02e30e0ea1e02e3030e032f0e030af1e3deadd40e040e0300033f22043e0ea300032f00017f005c2200430e03303af03af]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 725 [0x3460870d924672d03d92460903d942860903d989460825e705247098da36d246090349b7d46c62f060ad214708058e6214708087e21460809dd214608037d62147080621623f60806b9e1466ce0806216080622e14608c72f021460806215ed6f3d0806216080acd61460806c2f214608057d6146a1d0806fa2172936fa21d870829621d86aa7834d361477836213be67811e6214678357d6146a1d087862164b08786216fbaa7836147aa7833a614708aa786146fb783622d1470878622d146011e6214678011e62147780357d6147fbaa036147aa033a614708aa06146aa2936146f8fb03fa217f80806fa217f80803a216f82936fa217f82933a216f808296216f8087862160362413f460806218b67836218b608067d614678367d6146f8f90806260ab2f8a214608a621b23f608a21e614608a7c2f2146b72f08a2146080696fa247293696fa24708296962460878696246f808069626080621d2e6080612e24639060ad14639016d61463908047d1463908056d1463908296146390829061477834d3614639087861467834d361428778034d361473908780614739297836147034d3614287f839080616f939080646390b9d6146390806964604860ad1469bd0348146016d48614603483a113d6b5d03481460348c9e1460f0e483a146f7d08048146b5d08048146fb08048146080483a146293483a1460829486146,0x8a8097046a8096a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 135) (nx := stop_x_5) (dH stop_P 786 750 [0x100104e31e1314e3002f9f001e311310102e301e3002f7f00334e16e31e1311e311310103e0a01e1000a0a1e100e0a114e3002f4f00043f3e32e11e0ea2e3002e1000a0a004e0a0fa000a2e30e02c1f1e31e1003311042f133114e31e102e11e0331041f00100eea0e02e100110002ef02ef113e0317f0101030bf011b2c1f002e11b1b111b1b1030af1e10e0111b0a0a002e0a000a300fa0e04041f0100eaea0e00e100110e002ef113e0315f0e0100e100102e15e0314f0e030e1004e37e101e31e10e01101e31e102e10e02e3003e31e1004e32e1002e301e100300100e133000e15530e01e0a03e3a0a0e00a0a993e3a0e2b3a001e301e10101e31e102e100e12e3130e13113e301e1000e3002e1002a0e3002a3002a2a002a0a003040f2b2f3f01e0a300a0a3e32a2a2f2f301df333a3a0e30a313f303bf2e2a32f1f2a1e3002a2f1f2a3ab2a02dfd00038f3b2e01e2a2e30e034f001e30e0317fdd314f02df0e032a2a034f2aab00315f22032a0314fd03efd02df02df0e2a2f0ffafa0e303af0e2a1e32a0033002a2aab2a3a0e31e01e2a32afafa2aab0e3ab3e00e30e02e80e082a01e2a00a2a002e30a0e30a30a30a40e30e41e2a1e320e0a302e3000e32a2a2eff333a3a30a1e3dd32bff1e303df2b2eef0a30a30a301e3002edf0e300300e31e01e3033002ecf003e31e01e302e3032ebf2e02e30032eaf2e033,0x2e100110319f14e010e0110551e10319f01ababfa10e00e2bd2b11551e12211508a1100e8110d00c0e01e1001e101011044f0e03901001000e0a002fbf006e3002faf0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 761 [0xd08705271808705cb27181c08705271808701b5271896d087052718c6d087052718085bd705271808705fa2718ab08705271829735fa27180870581d27180870cc26090e3b81467090e3b8147028eb821467028eb82147180870b82618c0d703b828718090e3b8147187036bb828738d0321a461808705b827187036b5287180809051636e03b81460809705cb470809701b5474bd0970546180809705636e703b8147a62f703b8147f4d097054609efd035461808097052708701b5db470872d05db461808705db60861d701b247180861d7026180804921670349e494287087049cf2f24708701b49247087049fa247cad087049247180870492609001e49146703e0d4942870870cb49247cad08705247ab08704924718087054927080d3da1460859035d214734e08021461cffd05214708ffd705247180859705270859704924708705263d618080b1d526087047e5247180809c21608709c24608a80215ed6f3d08a80216f3d08a801b217fed08a801b24708a8291b2147aa0346d14608a8781b2147181c08a802171808a801b21718c6d08a8021718085bda80217c6d08a80212871808a8292161808a87821605d0321a46a80320ed4608a8021d86381c08a802473808a801b247183808a8026a809821d8638a80982d86a86a0982463879032d8679580982461c08a87024708a8701b24796d08a8702471808a87026,0x870e0d546ab0870cb247082971b524708cfd05214718703e0d528718087078d5271818d08705271860]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 135) (nx := stop_x_5) (dH stop_P 795 409 [0x32af002baf0320f0d00ab051f051f110032af700efdd00efd131bf052f051fd90e051fd00ef03e1000e00ef11e06b6b4406b00a0a002e0a1e0fa00329f328f5e100ef1511d42a07d70113e000ef327f00ef07d401e100110088001050f050fd6e101e10000ef00ef110e00e6b06b6b6e101e100ef104ef04efd6a6a6e100e16a1100ef2e100ef5e104df04dfd4e10e00ef1e136e1322f321f104cf04cfd1dab01e100ef6e1320f1d10abdab0000ef00400440ac2a112a30031ff33fafa0d06a2c4f0e6a0051fa06ee1001003e11e0110be11efb10efb11fbfb10efb00efb049f10049f011001e1031bf10047f048f0131ef0c046f047f046f0c0c16e0502e10010e010e0500e1de0101e11e011e012dff31cf1031ef1011f2def101d00102ddf3e05012e3a16e3a14e3a11031df003a11e010e0211e00e100e12e01e931df90e10e090e1d0e11b5e031bf303f101011f100ff00ffd2b31af03e100ef302f100efd100ef00ef00045f00ef1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 748 [0x781b522d14708e6d781b2147032afa2113d77ad0802a216080692a246780357d2a147fbaa032a147aa033a2a14708aa02a1460802a22d1467803e0d2a14735e032a146180804dd2161808037d5217180805b8d161808090d5217180820d0521718080a2d21618080acd5161808035d21618080e0d5161808aa78516180878522d161808e6d782161808782a216c6d0878052171808aa051618aa293516180802a216180802c51618c0d080b816180806bb816c0d03b81a1287036bb81a1287036b81e146c0d0d1db81460d1d6bb8146fde03b81460b8ef2f2146180806b5163808090d5247380820d0524738080a2d24638080525ed6f3d3808052638d2d05cb2473808035d246183860d08052718380805cb2718381c08052718380801b5271838c6d0805271838085bd05271838080cc26036b1dd1461838080b8261838c0d03b82871838036bb828718380805b8270988f2f21460989f2f2146098ae2f21460984e2f2146c0d098b81460986bb814638f52f09852d876a09852d860983dd84d2147703559e428708704dd246087037d524708705b8d46087090d52470820d70524708cfd7052470870a2d24608705a2d24760d30d70524730d705cb24708705f8e247f3d0870526f3d08701b52744e08705247a3d0805246a3d0801b5247a3d08705247d2d705cb2470870acd546087035d2460870535d247087052e2f247,0x825d785216a1d60d7805217087890d52147a1d7805cb2170878a2d2146a1d08aa05161c08aa051471caa0351474b08aa051608]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 135) (nx := stop_x_5) (dH stop_P 816 459 [0x7e1338f337f1e10300c065fd011f103030064fd011f1e1333e100e31e11e011063f1e10e01101101101e1001e10e6a0eeb1101030e10e00e304e10e06b100eaea0e1002e13e0100e11b1b111b1b2e100e10e06b010e032ef00e30e01030e032df00e30e010336f302a32cf310e02a3307ee1032af00e3001e100101e1006a0e102e106e10010e012e050132e104e1062f3eb5e11e01e101eeb110e0110030e100e1008e1fafa335f329ffa0e3fbfb332a0efb334f328f00e31e0060f05ff02e30e030030330e030e02e3000e32e0327f02e300100336f2a05ef05efcb2a01002bef2a2a0bee10e07e106a1d32bf05df31ef052fca11000e11e010072e00a2a00335f334f5e11e0d0e7d776a0e00e2a02a2a002a2a01e3a002a00a2a0005bf11911032ff032ef002faf1ecb001002faf0032df002bdf1ecb00100059f2bcf2a032cf2bbf0102a331f0321f00dd11058f7e16a02a057f0056fd05e11e051f330f051f051f2a32bf053f31cf2f5f1e100dadad054f054f1053f053f326f325f324f323f110e09e1ac6e1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 249 [0x805e2f21460809e2f2146ebe08037d521708057e37d524708037d9dd2147dbe08090d5217cce08090d5247080d6e90d524708090d56d21470820d0521c23f70820d0f6e52470820d052b13f47f3e080a2d14608039ea2d14630d090d5214720d30d052147f3dfed080526d2d20d05214726e05214626e01b521470803e2f35d21470825d05fa21760d25d0521287a1d090d521287ab0820d02147a1d20d052128725d05cb21287082990d521470829a2d2146aa08a2f32a1477803e0d5113d77803569e147]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 135) (nx := stop_x_5) (dH stop_P 825 141 [0x301e103301e10e0103010033cf0300d00049f110a0a0049f002a0110c102c3fcbd068f068f0a301049f132c2f02af1100c2a0049f10032a2a333ffa31eeb3eb32a2a332f01e30d331f30a049f30e13000a04e11b1b1acac0338fcb011f0c0c3067f067f1001df01df03066f066f339f0337f0cd011f0c00e31e13032c1f006b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ (stop_d_6_4 ++ (stop_d_6_5 ++ stop_d_6_6))))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 (LevelN_append stop_l_6_5 stop_l_6_6))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 632 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 814 [0x718035486914081829d03621718d5d362161803621f1d718032c61471882d36214733e036214769d036214718d0d362147036214ed4753e0362147035481a1470356923b47f86c03521703548ac147580353a214080858056214085878356214080358dd21d87f90352d86035481d860354814d873808056247f838035228703521bae473803528b638035248b738d4d0352473803624f1d73882d3624638032c614738d0d3624618380356228080d1d56214738ea03d9247380364d614703dad92147f809852147098521450d709854814609854861470986214ec7ea0986214776d098621470986c8d2147389b098524738ea09862470985d92147098da62147b0d03569247d4d035246fb703524280870353a242808ab703624280808705624708705624280829735624280870353a2140808705621408f870352287f87035622808708a562140823d03524623d70352470a7035484770354842870a7035486408703548642808f87035481408d5d736214773cd362147703624f1d7782d362468ad7036247d0d7362461870356228081870354814086a35621474b0354814703548145a7703548145a0809703564280809703591d470970365c47090356145a087970325c47702b52147702b562140870349624280870348491470903496147790349214770985621408b908062147b978362147b9098621470362148ed7,0x1808056217180356922871803548128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 694 1914 [0x5f0e00e10711dadda1e01010ea0031010016a015511e0fa003311711d1073f1129e10023e1cbcb5e121037f2bdf71d206ef020096a6a095009b0095ae00e600e4005ee20e601e4d0774eda93e20e682b9f881e400e27722e94e1b111e9223e04c4c0e04c04e83e00e80020e024e073e0d04e017f2020e02bbf1e005ff8a8a080e02c02b7f008001e70e202bdf0877d20e0d00304038075e02e20103e10e044010e00e3a12e0551e01010e00e7016e074e10e09e70e9123e1070f110e04e16e06e2001100e401e26e09e91e4002e91290e72e02e1002e122150221e100ee3a51e41e22e82e423e801ee250e2106ff2bbf71d06ef0200d03040380079e02e80201ee0101e90776e0772e00e30e00e3030e044031e0774e3033de06e34e0330e032081e03008c0341106b1d40e082e092e4d00e8000e40113e9008844800442e06b6b00441e011b1b1100880e080e08025e00e20e05b5b02e989e02024e09fafa04b993e09cb90e00e90e09b9b092e02b6f00ecb0a0a9099fafa006af06af009b000a0a0211582b7f7115d25008d771e44c4c87002000e20330221e3b081a1a48030a0a30e0110100101101001004e983e01e81e3b6b88044e00e2005e808778002ce072e00e80e03b0010e07e9d90010020016a6a015009b001503e31e106e10fafa2e05e30e106e10eea3e310e0211e2a06e103a3a002e0a8e14110ce3127e100,0x4e2bd2b2b5e126e1024e12abe16e00e15e00a113108e41102112e02a1190e4004ee21e12e020e72eda2cffda088111e05e2a1011005ee12e01dada9e020077002eda2cefda0e19e2a001e14e02c71e12e03e29e01e207ee027e01e10e07010117e0872e01e92d2f90e12e06e200e500e4005ee25e024e5025226a6a071d0206ef27e06a03de06e33e010e06e10110118e0200c0e2b2cdf2b0e1021e040e0700e2b7047e03b72e0ba300a2ccf0a0074e022ae070e02000e80e03b0010e02201e8082a2a30770027e0126e04e18e051e2a12a3e12e06a13e05e0a3e118ee02d0f00ee0078f0eda0a0a2b5e06a2a06e2a2e01e0a02a2a3e02abe01104e2a0011004e10e02e2a000e15e0d009b9b2e0110110101e1004e2a30a0a2a2a000a2b0110100103a3a0ca2e2a10012a077f077f3a2a1011010019b9b3a2a3ad00e2ad02a9913a076f2a2a33933e0a075f2a3a0e2a10092b1100d04e2b1e09112ad0e2a004e1011011002a2cdf2a09118e2aae0d00554e0101e5000e2b00a2a2a902a2a0da3e0157e06a02a8e00e9b0e0d04e0a02a2a3e0100e100e107e11e01101be01100e4004ee21e100e4020e72eda3e12c6fda0108021012c5f8a01102c4f074f7070f00d2c00045f2c2f045f2c1f1e045f1eab6a2bff02bef5112eab11045f2bcf0e045f4eab1abab2bafab0e0ab12b8f100dcbdcbabddabd11d16a6a0d11ab2c3f04,0x160302d7f1303af03af6a332d6f031531307bf307bf107bf2d3f2bcf2e07bf1015e302e3100113113d337e121e104e33e072e03d3e3020e02bbf032020e04e3033037383e00e700e12150e1002e11e06e2010010e405e23e0101010101e10e40e01e3120b115e34e10023e101e30e13e31e1004e11e0881e311e02e20014e00e14e03e310330019e0ea2e311001e3002e1de0110110101e10e0556e3506e250030e44e300e32233553010143300e1001e314e3002321000e70010e30e04e1044002e315e022080337e03e4c7e8a3e11e01101103e100101e12e08e13e022be080830a307005e211032e0310016a1e03ab2e0333e030e0330e027e0115e062e30933d3308e433071e22e01e30e4005ee202ee602e2003084332e07ae4001e380030e4020e72e20005ee200ee0738e08e33e02e2002e22a2d4f2a2a2e06a02a9e0102d3f3e01001e2b02a2a0ab2a2e0ab]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 812 [0x4085903696242808a4d59036214085903621452d08185903621280859098621470a597362475973624287f85973621408597362145a087362ddd1470a59703624085970362428081859736214084b5903621408590362145a0870362ddd14080362163d2870b1d36242870362145be7ba033a62140808ba062147ba78362147ba08a62147ba098621470aba736247ba736242870362144be70560ad2147016d562147033a2a214703e0d61428708047d52147080556d214760d08062147080cb62147fb0805214708053a2147ab080621470829562147290353a21408082905621408aa7835614749d783621477832a62147ab783621470878562147aa780356140878032a621408fb7803521408ab7803621408087805621408297835621408f80805216f82935216f80805621740d08a52147f908056247f8f90352287f90352f2d470b9d562147f808a52147080569246080569242870805696247f8035692287035692e3d4708a56921470805481462935481467835481467803548147035483a14708054861477835486147780354861408f803548128703548f2d14708a5481460a03548694703548694287a4d03548147035481452d760e0362147eed036214776e0362460362b2e46ea08062147ea78362147e5d0362147032c614287ced0362147d0d96e36216d0d3621c2d6d0d36214c2d703621c2d6036214c2d7,0xc6e362147f8590362128085908a621470a59036962]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 728 1992 [0xf30011000a3012a310e3010a313e01e13e04e11e03e32e0f3307ef07ef33ababfa332dbf030e03112eab0e153132a0e01eab1015e311330e13d331125e121e104e35e1001101103e12e00e98e01e5099092a2a92a993e050aee02d6f5e02bff5e007dfce0d0e0330a30a16ee00e70bee209ee001ee07cf9e0eaea2e0d0030a0a3001e07cfde00e05ff030a0a38e01eea1e0770d030a0a305ee030e0735e06e38e0330032dcf336e02dbf036a36e032e03002bef2e03004e36e036e032e06e31e0ea0e033006a0030e040332e072e03d3e32020e02bdf032020e04e35e022080339e0830a302a082e02a18ee00ebace00eba0eda0a0a2b0031e0300e30e030e022e02e3022e2a331e074e0303d5e32020e31e032e00e300e3033e0774e30e0338e036e06e34e0300311774e06e10441e030a0a2e1771106e10441e00e913e06e2001100e401e200e102e22e06e90e41e0100101010110119e0226e53e207e50e403e26e58e211001e301e15e02daf005c5c2e01102e100e101010e01e3002e15e02d9f00eaea2e0110110101e1002e2a2e106e14a010e411e030a0a17e01e310011e030d01e9330171e1d3e11e02e2004e1be0110110101e100e11e08e201e50e401e202ee504ee253e85e4de21e385530e431e2506ee26e55e402ee31e503e2101e14e411e2dae21e315510e432e2115500ee28e15e42210001ee327e151e101,0x2a2e30a3e32dff0332a2a2c8f001e2a2e30a01101001d035c5cfa30084f2e31133dd5e35cfa0e3011010010fa301e3bb0e32a2a2c7f00d3d0e311e2a4e30a3e03002c6f00e30e09a9a330ca035e06a6a0301102e31e00e35e0ca038e00e51e3002c5f2e08e30e02e30033002c4f00335e0d005c5c1e00e30e1033003e39a330e02e3ce010032c3f5e0310e02e30011301e32e00e10016a002c3f01003ab3e0319e01102e082f5e012e5f0eea4e0eaea00e30e106e1d010eea1002e32e100e32def0301101001eaea305e3dea7e0330e02e3001e30e070f0ea7e0d00eaea1e07e30330e011e09a331e02e3ce00e30e045f0fa2e033004e30010e012e3feaea0eaea2ddf00eadea003032204031006a0e0300070f770ea0dea00301220110016a0300045f0100ab0fa0033110022040033031e031ae012d4f112c2f10fafa007bf01081f31100100a300e3010a319e9a3000e161e319e010010e4007ee21e10e4020e72e3122100e12e1f0302e0f1303af03affa332dcf031531307bf307bf0e2a2c1f2e07bf1015e302e31032b2b0e1b2bda0a0ada00a0a0900906a6a002b2bbaba2b2b0eda9932e1f332e06a039e00e33e03004e30ca32e0ab002e3d330e020e0325e01025e32e030220800990e050e32e017e06a03de06e33e010e04e0a00a00e2a8e054e0a5e00e10012a6e01eca3007ef2d7f0e07ef00fafa1e01eab0107f,0xe0eaea008cf08cf4e04a4a4e00eea00a034e0200501d22f2f15212a0e01e3a0e03a3a8e03e3a02b0a0a3a3a0012a2d205112a04012a0e10eaea11051d22f0f152fafa0e01e3a1e018e03e3a02b0a0a3a3a008801e83e00e82e0208026e0202f2f02c0d02e08bf8a8a8002c1e053e02cfafa0d480102a2a20808c8c0e50efa1e010e81880220e83b80efa220e3b0e8000e08af0fafa0e2d202f0f0e051fad4fa81e0fa04fafa11051155112201123b3b400227e05e3d330e06e13e021102c0d090e016e0122e1000e19e09e300e10050e11e01eea433110015c01e12edf110e019e0fafa11000a30ea0012e019e0ea030a0a110041003a0e01e3a9e09b0e3a03a00e3a3e019e09b0e3a03a110801e13e083e1010100441e021102c0d0089f0e04e10045e080e1ae0ce30127e1ae06a030e02e39e02e33e03ae06a02ade03e0a02a2a3e0100e12e01101001eaea305e30303315e05e31e0332e7f3300ba1e3707332e4f32e2f3002cbf00eb301101001030a0e31084f1e3088f2b2caf087f301014e0a309a33103310030ca1306a6a3300eeb1e32a2a2c9f3086f085f2e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 808 [0x4087034862428081870362287183970361408187034861408703623b47703fc621408397361894773486189476a362146b0d70362476a0362466a70362476a03621474b390361474b034861474b034862140803f1e214603f1e62147f8036215a739036145a703486145a7034862145a0818036215a7397036145a08703486145a0870362d86703624d870903614287f809036147090361450d7f90903614709036191d4718090361470903614a970903618947080d36146097036428709703691d47097036894709036145a77080d36147097036242808090362145a087036db42877035dd6147036db145a70a790324679032428618790321477903214a9779032894651d79031467902b21460a790362477903624287f879032147f87903621408790321450d79b79032467903291d467903481467903486147187903621408abe03621470362143be751d7903614702b621467902b621477970324287797032894779032145a77958032467909031464fd7970314751d7970314779702b214779703624280879703291d4739797031473979703614087970348147797034861408790362145a0879090361474fd797036140851d703614751d7970361408702b6214779702b62140838397361473873486147383970361408387034861408380903614770986214759033a62140808590621475978362147597803621408,0xa7034862]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 759 2247 [0x2e917e00e10100210e00e95e01e90113e04e1ae0112e01100e404e205e9dd8e9214e0440030cf00e930bf904e2308f22e04e96e090e02e9112ee01a7e080e044e042e023f85e0404405e8307f82e04c0e04c3e04cd3e4c1e04c4c30af4c0e03b03b3b4e05b4c2e09fafa0e092e00c90e09d990e09b9b0900e08ef93e0d0090e0909b90211fafa0d2008a900fa025512c305f9303f3e090e08223e0d090e04403e95e00e2020efa8fa0023efa022e023f83efa20200e21e80088307f8840880220200e3a302f8800306f3b41e04c0e026e00e20e05b5b02e4c3a3e01e4c301f4c0e0201e208020400e43b3a300f002091e0101fafa1e0200e518c8c304f30a4e09041e04e90042e0d306f9e01a2e04e92fdf90012e0440e04a00400400e3a2fcf004cd4c4cd441e4c0040040e04cd044001e4c3a003b480e3b000e44c00403b44c2fbf008449d3a3a0dd0d93add99009003a000e0c900a0a0e9d099b9b3a901e08ef93a9099fafa003a09b093add9002a2a2282a2200e800e85e2a0e2880020e0800e2b2a2200e4c1e082e02e202002faf283a2f9f2002004283a2f8f0e1010111e0d6e08801e92f7f90e11e01e15dd153e11e094e1d019b9b3a11e02b13a11e04eea332e02f6f002f5f5c02f4f0e02f3f02f1f011e050e02eff0e02eef00552e05c00efa005c00a31e0eaea008df08df0e01eea9e0ea33030a0a0fa1e040efa,0x2c1fafa0e14cd6e3a402bf02bf4c4c3e402bf4c32bf4c445b44c0e3b1e3a44c5e14111b11b411ea11b8cd2e92e1ea5e18c18103ee00e9104ee05e92e0204ee0d08e025f4e024e0329f5e00e025f10dee0d0e01102e16e01e19115e01e4b13e0500e100214e02e3a119104e18e0110000ee3a6e0be210fee02e024f6e030cf1e01e024f4c7e01e024f327f024f3e04a1aee0d2e09b9b5e030bf6e0090f08ef08ef090fce0d0e090e00e9b7efa1e01e97e010e013e0220e00e90026e02023efa325ffa323f5efa1e0d05e025f92020e031ef4e027e010e012e0d0e01102e18e01e19116e091d17e05010d011fafa0051447b30a091e00e51100214e05b11e00e3a119106e16e0112e01100e408e211e0440031cf00e9316f90103e9ddae92e2308f220002ee3a6e0ce21aee0dae022e05e3a05ee031bfd1e00e25e00e24e05b5e3a0028e05e20440e04a001e3a31af3a0022e0d011fafa051447b30a091e0551e30013e026e033090e3d30051e17e041e04a3e01104e30011005e18e0d042e02e024f4c0046e04a3e03e024f313f024f003b4e0307f306f2e04be00a0a3a090090e9b3a3ad0d00e0a090099b9b3a3ad02e08ef0a00a3a090090e3a01e075f3a93add3e0d03a2e01e9b1e0d09b01e08ef003a2e00e075fd1e09b2e00e9b0e0d003e94e0d090e01d3e11e01d1109114e0fafa02e919e00e100e101e102e1d110e044,0x10e413e2155ae1012000e2121e108e4023e92e11e080e30e83383883fa3e32a34434a4a8334c388331e0338a30e04a030e43e30080440e0442cee04e919efa03ae040e04a005e933d335e010115e30e10e3122e14e312e32a330e8ae3232ea3ea33060f060f0e8c33438c330200e4c3e343308c8c5e30e01e05ff3305ff05ff0043308c4110013e30e10e3125e1096f1e31122c80e060f2a88fa8c32ff205ff4c0e05ff04c4c0304f32bf1e47e21e91e42e20e1095f3e41e26e91e4130ef22e91294e45e23e925e1095f122126e130df20e15e0411d1001d03e901d1100092f3e17e033af011041092f092f0e17b7b339f7b3e1000e094f2e10884e1001103a3a11901e1001a18114a10440e04099040e0338f4e03e9d9001448e011003e981e4001a1e04a000e4011411b1e107b7b335f7b3e1001e4b10e0884e14e3a1193e1008110444e1001011004e13e00e40e002df8d84d402df4d4802df023fd1e023f2e3a02df8d2e80e4a0e093f84d402df42faf40e82e3a4a4a48114111bd11e91d3e1092f1104e12e081330f305f002c2c110e940081e4d492e01e4004410e4141e101d112e04400445e10111b11b2e910e0092f092f3e10e81108832ff304f8d44023f023f883b802df02df0e841e802df023fd0e023f307f306f1e023f84882faf8d40e02c0510041100411551e11b4111b2c32cfd11e9143e1091f112c184e1,0x82e0440e22c41d23e021345f344fd102af3e12f0f106ef2e1329f31ef0e121e1096f343f0e02af53e1d8a3fa4335f8a8afa2a838a3d8a307b48a8a1e08a33e8a51153e10e04e12e0d011fafa01159d0e03040012e2a8281e2341f2822001e400e83e08e3a2340f04c220e0401ee50e914d42d0de95e10440554e911e251e11e02e12e01e2150221e11e47e251151e401ee22e18e3a13e2112122e1331f410e41130ff21e92e11e97e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 798 [0x34861403d7180362103d70a03d924603d92428603d92147be71803d9214703d9214a975803d92460a03d9624703d9624287f803d9214703d921450d79b03d924603d9291d460348d91460348d961475ce03621470362147be71803d9621408385803d9247389b03d9247383903d9147380348d91475b098621470986192147f809862147098621450d79b09862147098696214702d09862147390986146098486146098486214719d098621470986214f8d7f4e09862147097e98621471bd0986214718098621470986214a97580986214762d09862147389b0986247383909861473809848614738580986247098684d2147098d92146098d962147f4d06214603621eae47b0d03696247d4d036246d4d03696247d4d0362147b0d39036147b0d0348614703d9289467a9d362467036fa242808fb70362428087033a624280808706246087062428729736246297362428772d70362477033a621408087062147297362147703e1e621408724d36214774cd3621471cd0362147f87036228770362e3d477036e8d147672f0362147703628b67036248b7708a6214783e703624723d03624623d7036247703652e14723d03621470a02d7036240802d703624280870ca2f36214080a397036473970364287397036142808f83970361408f939703614080a703486477034864287703486142808f87034861408f97034861408,0x390361403d70]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 840 2421 [0xa400331e1fafa3b1b111b3e15011002e10110e00a0a0051e13e3a4e02e14a0110e03a3a002efa3bfa11fa3b011006e1010e410022130a0a3e1211352f349fd1073f1121e12f2f106ef2e1325f323f0e121e151073f073f55e13e8a51153e10e04e1002e15e3a3e10e04e14a010e411e00e3a4e101e20101100e18e06e40e04a0110110011010100e1001e47e21e91e42e20e1099f3e41e26e91e41322f22e91294e45e23e921e121e1099f122126e1321f211e595351f348f950090e51e02b90e50e933bf099b9b3a91e0ba93a9001e25120e11e02e12e01e2150221e100ee3a51e45e253e44e21e1b51e3ad2e3a308f1e3a90e2550e2554421e1b5332f492e4308f22e953e1b3e90e23e54e3a50020222e0330224a01b1e41e00e3a33e51e42e210e21e9002501e23e0110ae44a01b7e931e21e04cfafa0e2d2005105fffafa3b100223b401e2a882a880efa82a0e84c2e82c822023f023f80e288223e822352f060fdd2e098f2d22060f060f345f0e060f888a8a2a82a80efa2a2a2c2c05ff1e2c330f88d3a2060f2a2a8a880033afd2a2a3fa4339f8a8a2a8832a320203a338f3a3ad882884c4c4e04c4c0e00e4c0005ff4c1e44c4c00e200221e4c2d22d349f05ff442c2cdd4e017f2d2205ff05ff344f0e05ff1e08a8a04c04c0e0305f32cf004c4c3add3a205ff008a30e09cd2a2a307b48a8a02002a3002000e3ad002,0x2f8f03a3a00e1d0e1011b3a3a36ef3a190e1d11be09b09b9b3a02b002b3a0e010013a0e001ee536df0e5010fa2a0011009cf0e5010fafa2e2b1e5d0e5110fafa0e00e51e4b1550110d13a1e510dfa2a2ad02a01103a3a1e5103a3a05e2b0a2a3a953a552e05519e010ee22e0110100144304e215e06e40011006e1001e2110030e102e10220e1333e47e251151e401ee22e11e3a36af5e3a994e21e10e4121e9122e192e1220e1991223e10e41104e21552e1911001e108e405214e91e1000e2a4e34e43002e2a6e34e43001e200200e32e25e01e20e02e31e255228e0110d09ee3a801ee211e06e2001100e401e26e09e91e4002e9129135ff35cf1e011350f35ef3a2099f5051d2c00134ff21535df35bf5018a002e045f359f0e045f5357f356fabab34ef347f045f045f346f2e045f12f3f2f1fabab2edf10eab1e1334f32efab32dfab132af326f312f309f1e5115dababddddd1dd109bfd09bf0e1ab11dd11d15355f34df35af1e1045f1e15110e06e12e099151e49e251151e41e21e1333f3e3a311f1e3a101ee2520e1411d211d15354f34cfd109af113a13a56e1000e150e10e010e01e8a90e1095f0e8a184e1310f8a1e12211219123e134bf150133efea002e1551151551353f34af1150e151e10e04e133df015c5cfa10e01e155110a32e10e415e21554e133cf010e411e00e3a1e11e50e10010e03b1523b014,0x200448ce3a30e283e08212e302e1220e10443e3ae141102e5ae310e00e51e100d1e209efd5120850055102e1d0e103a3a3e17e3a36ef3a1e1d1102e1d1e100e3a03e17e3a36df3a0e12a36af1e2a0e82a82280220e802e2a3e209df0e2b36cf2b2a3a2e840021e01e2b2a027e02e21e02bd0e2b36bf2b0080e00e0a000e16e05e0a1e1ae09b009b3a002b3a1e10e05e2a50e104e103a3a00e2a12a8e19b3a3a11d109e0a01e10e02e3a50e10050e1d2e1d019b9b3a4e0a1006e2a3e103a3a0011512a3a0e102e101e0a3a7e0078f03e0a09b3aae2a2e0a2a3a3a1e0a3a0a3a2a3a2a3a2f9f9b9b3a3a0a3a2b2e9b2a2a3a078f9b3a2b0a0a2e3a9e2a5e09b9b3a2e0a03a3a376f0a078f078f0a0a03a3a000a3a03a002f8f003e3a0a3a2b6e09b1e3a5e00e3a003a3a0375f3a03a3a06e3a00a0a55103306e103a3a0a0a3a3a10ae13a110155e0a001155333e10110a0a000aae00a0a3a3a03a013a3a02b1e00a6e02b2b3a3a2e4b0e013a00a0add2e0a0c0c3a3a01100e3a5500a103a3a0e0a3a3a13a3a112e0a51e1004e103a3a002e0a6e13a1109e0a1e104e3a54e11e09150e1d1e11e3a051002b0a0a1002e0a193e103a11d019b9b3a10090f0a13a0e13a3a00e1d14e2b03a3a36df3a19112ad0e2a1e2b2a2a3a2a2a0e9b2a003e2a36cf2a2a3a3a2a2f9f2a0e9b3a003a002a2a00e2b2a03a1e03e2a36bf2a2e03a3a0,0x4e2a8e32322a32a002a332a2a36e03e34e0303e3032030e013e31e10e025e14e0ae8001105e80e100e804e0c15be8550102ce5d2e508112e80d58e09ff10088082a2a823e538df0e5008800551e09ff0e10215510e81e14110e01101e2b113a51155e100e5d0e511551157e1811550e10441e00e52e4b2e101e22e14110e0553e3a151e103e411551151e451155e803ee2dd6e2153e3a1e2101102e8386f02a088002e0c0e02e5022122010220e8520e5252021e2a389f2a2a1e52c2c82a8385f00e2a550800e2bd7e2b525537ff50e02e5d1e50e1551155e1811550e104402e5113a12a4e101e22e1844113b12e03e3a156e411551151e451155e803ee2dd5e2153e3a1e2102ee503a36af05ee3a802ee22ad2ad2e2a0221a1a881e040040044044003ad0d80d08d82ad2a80440237ef202202080e02285e3a1e2a200e200e2803304e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 796 [0x1a287f0d03621a47180346d2147180d1d62147030f2f621470369623b473903613b470348613b471803623b2874b03623b471803662e1471803f1e21471803681d2128084b03681d2140818036f2f214703fc62128703fc2150d69b03fc21470369fc21470369fc6214080348fc1460348fc61470674d21461803fc2150d7183903fc147180348fc147180674d21470362192e47bad036214785d36214a97f86c03621708a6214a976c3903614739036ac1476c0348614703486ac147186c03621758033a621408085806214758783621475824d362147bbd0362147f95808a6247f923d0362475808a621473958036142808580348614280809d03621d87036d8d21d87c903621d87cbe03621d87038dd621d87f90362d86f903621d87036962d86390361d86034861d86293621d8603621d82875b03621d87f803621d87f903624d870369624d873903614d870348614d871803621d87380806246a3e0362147f8380362287380362f2d4738036e8d14703621bae473803628b638036248b738d4d03624738036218b7380367d61470a383903647383903642870a3803486473803486428718380362287183839036140818380348614083803621a473839583614738583486147380362d863803624d87386a0362473803621d87f0d39036147f0d034861470346d21460346d621470d1d621465b0362103d7f80362103d7,0x34861a1470348621a1408180362]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 912 2074 [0x2b3e10021e2a389f2a2e121e10112a4e1223e2a991002e1882e11e00e201011ae03b3b201e3a379f3a7e15e4110114e513e3a113151107e100ee3a1191e401ee22e11e3a388f3a37bf1e3a372f3a0e9de3a151153e104e1387f22e12201e12e3a1103e10e4136af211e3a371f3a1995e10e413e21551e191102e12e418211e9378f94e10e02010117e0822e01e9377f90e101efa002a2a81e2a80e2a220a1f2a2fafa2e2a1e2bd3e2b2a2fafa395f1efa2a0025e2a2c1e2a2c2a2a00a0f2a002a2a386f2a0e04c0e020e00a0f022e022e2a002a2a0d4e2b2a0200394f0e025e2a385f2a0e005ff021395f394fd102af3e1fafa0021e138df37ff2e121e1000e02af2e18ad8a309ef30a8a2a02a38a3d8a337ef30a8a0e038a01223e8a991002e1882e121e8220e05e2a341f22a4e3a0e2021e00e22e0340f20ce3a1191e401ee22e11e3a38cf3a37df1e3a370f3a0e9de3a151153e104e138bf22e12200e11e3a5e10e4137cf211e3a36ff3a7e10e413e21553e190e1202e12e418211e9374f91e1331e00e2a3ea333a0e3391f0e3eaea344a4a3301e32e03392f32e03a0e3390f30005ff05ffbe01101001eaea30501d101001030a2e35e10eea1e023130a0a1011010010eea33d030110100104309e32e05531ae011010010dfa3d001101001030a2e35e10fafa1e030a0a1000e3000e10044e0331e15e30e10025e10e00e1,0x9df11009bf11011b05101e10a310e513a6f3a3f54e1038f0110e050e139cf2e10eaea0510030a0a1002e3a12e5011000e139bf0e14e3a03e3a10110e027e101ee3a3e02b2b553a0f53a55000a0a002e95503a8f3a5222e02e1b22003a3a6e51e4251e3ad3a551e25203e3a590e05e3a91e539ff59551e3a05500ba0a0a0e3ad3a2d2a060f2a32c3add3a2d005ff0305ff444e34e104e145e3139bf113e41441b0e41550e1ae3a340442121001b1b0e412e400e41e811544111e43583122117e3121e10e24e10e43e31511220e10021003a1f02e239ef00e215311e42e3933d0e30e2006e2502e41e2d4e21e30e434e2559e28a3351e4991e3ad3a32e2553391e4200e2910e29553201e2008a1153e43e9d9535e47e21e10e41200ee9120e10a5f00ee218a33800ee3a35e20a4f0bee431e28a338a1e3ad0aee3a5e431e20a3f01ee21e14e4101ee21e315510e431e2505ee25e14110a6f7e3d11e90e3121e1d5e100444e34e10027e145e31d11221e17e3121e12e27e10e43e315117e4de30e2001e2502003e510e55e45e23e1213e325e10a5f14e22a338a8a33801ee30e20e32e20a4f3ce4220308a8a338a1e20e000ee46e32e2002e20a3f00e20015e32e10e24e10e410a2f2e315e5399f0e500398ffa2a397f05396f0e500fafa2e01100fa2b02e2bd2b15e538ef38af5509bf4e51efa0100ee0822030a0a1e103e2bd2b,0x882e4c4e8a1e04404081040e11e33e132e10a2f0e31e10e300e13b5f133b6f30e1095f0e11e31e1002e1d11550e10eaea2e023e31e13e31e1004e10fafa002e315e2a5e104400e5112a2a102e15e2a1e10e51151100e12a22838e2b0a2a2a33e8a0efa2a2a400be2a1e02a04e2b4e8a003e33e102e101e300e30e00e1d1e1001e13e31e1004e1088002e316e01000e1002e1911ae023e3100d4004fa013e34e106e14a01fafa412e023e311e02027e03b1f03fafa038e00e3d7e33adf33020e0343f0e010e07e22e028b21e02e3a2e210010e401e8b3001ee214e01003e100e1d2e10e0fafa04e311e0d6e00e1d2e14e050100110e0130a4e11e03011fafa0133030033993acf13ee0d7e03abf0d6e026e02003e3a233e00e22e01e24e020e0fabe3a333aaf3300e203e2008b00d7e02e300011f03a302e300d0e0a8f3a3d0d02e0a7f303303a03a342f0e3a0011f3a33011f011f1e06e31e011003e10e43e310e8a2e38e8a38a320e8a00323e31e08a34e02e33a9f33022002200e21e00e20e02e30e8a4e3d00e303a1e32e8a00303a3a2e33e011000ee3a3009e41101e10be3a135e16e3a13e01e2154e2152e102e13a2e50e3a09e0a1e3a5500333e3a5e4001e2a6e3a35e4332a338ae3a32a2ade4008e3a1e24e0ae3a00e2033033006ee3a2009e2154e2152e1002e153a5f105530e510115513a7f3a4f1153e11e050e13,0x8a334c8a8a228a8a032e8a004040]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 812 [0x39036964287a4d39036147390361452d7f939036914703487dd614707d034861470a034861287fb03481428703483a14603483a1428703483a6147080486146080486142872934861462934861428729034861428087834861467834861428778034861477803486142808f803486128703486f2d147034861e3d470af90348647f9034864287d7d034861470348614c7d708a486146f908a4861470a03486964703486964287a4d03486147034861452d7f90348691474de0348614703486713f14703486142be79ce03486147372f34861460a0348a8d614080348a8d61428083ce03486147ece034861470348d1e614703483a214703483a62140808048621477834862147780348621408f803486212808034862f2d140808a48621470a034869624080348696242808a4d03486214080348621452d080362142be718036fa212808180806216180806212871829362128718783621287180379e62140843e03621479ad036214718036215ad7186fd036214081885d362147183622ad147f2e0362147036bdd2147183fd03621718036218b7180367d61475ee036214718f903622871803621c7d71808a621471803652e14703621423f4718036962287180362152d71839036128718f939036140818390369614081803486128718f903486140818034869614081803486212808f903621a47fce0362147390361a147,0x390361e3d470af93903647f9390364287d7d390361473903614c7d73908a6146f93908a61470a390369647]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 951 2065 [0x1d2804400440433008c411de0ce306e1003bef3bdf0a6f0155113bbf533baf133b9f03af33b8f3b7f1396f11346f12f4f03af03af10e07bf153130a30a1e310a32e13b4f03af03af10abf3b3f0abf35510e30e103af33d5e31e13bcf1e1003339df7e11e0330e13d3e34e1022e14e31e13e3d335e10139cf2e14e31e17b5124a40055110e31e101e1009901441002e311e58a8a2e01101001044000e530a83022113e31e10e023e10e01e3007b5120100990e141fa7b1b1e1002e10e00e4b0056e15e3a2e13e03a3a0e3104e1044002e3ae104404e8a1130a2e1001e2154e2152e1003e15e32e10e24e10e433b2f2e31e13e31e1004e10e00e41e312e0101e2001e102e2de0110110101e1005e3d2e3233002323310e51121e301e32e5313e31e10e025e12e00e54e0a03a3a0e03a3a1e503a3a003e0a0e5344e30e201e250030e4003e3003e255301014330220e10e00e216e30e200e21000e2001e31131d331e10e30e121e33b1f3112e30e13e30e10e3122e10e33b0f1e3118a8a1e3d2e3233395f345f0e0aaf330aaf2322880e3fa1e32a338a330a8a2a02a38a338a382afa82a2a38a8a23e3430aaf0aafd4e3233394f344f0023224c4c0e301e30338a330a8a0e038a3328a38a2a002a2a320aaf41d205225e8a990020e01e310e512e5118a8a2e0110100104402e93022183382a80e28832e8a28830a4e8a25e88a8a8,0x4d030a0a300ddd07cfd0e30005ff0230e05ff009c2a2a23e3430aaf0aafd3e32320e2a349f0022e2a4e3033e2a228e2a004040882e4c2e8a1e0be2a1e02a04e2b4e8a003033000e30e04c0e020e03022e022e300330d5e32020e30e023e00e30e005ff0301e33e00adf32e03a0e3d30005ff05ff00e26e03e34e0303e3032034e02eba0e2a3cdf2a5e09b9b3a0e0a01ebad0eba0a0a03a3a000a3a03a00348f003e3a0a3a2b0e03a0e02a2a00e2b2a3a0e03e2a3cdf2a2e00e3a348f3a3a2e2a30e088330e04c33022000e204433223323e30adf5e2a00432c2cd5e32320e32a0e005ff2a3008833000e2a30e0442e302235e2a0e00adf0adf3e343308c8c5e31e0205ff305ff32a1e0221e00eba2a22e01e20e0babadba022004e3a4e41e0ae3a04224e002ee3a0e428e0202000acf3e32e03304e36e40e02e303300e36e42e02e30e02e302031e00dee3a5e4009ee204c88002034a42d233d3003c7f04a4ead3a2d08a33e40e35e8a0030e00e42e31e2006e3a226e01a205e3ad3a000e204cd220330220e03b3b4420e3b9e3a35e28e00eea036e04300d030a0dd0eaea03eea0ea304304339e03c1f003bff00e5c037e0fa03b7f00347f05c5c02e5c000a30dd00a37e00eea037e0ea05e07cf030a00eaea1e01eea0eaea01eea00440e044020aaf44d1e404081049e09b1e3a5e00e3a003a3a0d3a03a3a06e3a080e4202c4,0xe3d0e3eaea30e23344a4a5e2aae32322a32a002a332a2a3009e2a2e0a2a3a3a0a1e0b0f0a3a0a3a2a3a2a3a351f9b9b3a3a0a3a2b2e9b2a2a3aba9b3a2b0a0a2e3a2a6e2b3a3a0e9b2a005e2a0e3a351f3e9b3a380e30e82a883384e30e20e3223ce2ad3e32320e32a882a2c2c332c2e83383884e32a221e830e2a330e89e323232ea3ea32a0e8c33438c2a2a0e82a3a81e21e80e21e2a1e8be00e32e03303a33d331e0321e2a00aff2a3e05e2ad2a2e03a300ad0a0330e02e301e30e04c0020e01e30039e03e5f33003a1e3202333dcf33d6f300350f0adf2e3000e30ae2a5e0eaea04300adf0a0ad0e0a003d33d33030a003303a5f0034bf1e0233dbf3d5feaea3ccf030a0a35e023e32e033e4f1e3d3e33e3f33e1f333dbf33d5f30034ff007e2a0e32200200eaea43307e34e0205ff305ff2e0aef3d2f0e0aef2a2a3d1f2a2a3cef2a5e00e5c0aef3b8f0e0aef03a4f397f0034ef34af2e5c3caf02e3000a3d33d300a3030a30a5e0d1e3d3e31e0303e2f33e0f333daf33d4f30034df003a3e31e00fee3a5e400bee25e021e3d3e31e030d33003a3e305ff03d3f0334cf2e03add3a333d3f30034cf005ff0305ff0e09e2a5e00eeabe07cf33030a01e05ff3a3f0e05ff0e0d0eadd030a0a35e0d1e3d3e31e030d01e07cf3e3233d3f30e05ff0e0deaea1e07cf03303a3f0005ff2eea3c9f030a0a3033220020e04a0d0e,0x2a228300ee2b3e8a0efa2a2a40033002a3003e2a82a3e32232a2a6e3d5e32320e31efa30029e2a2c2a1e31e00e2a0e33a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 798 [0x6f8080621287f82936216f8293621287f87836212874ce03621472de0362147f8036215ad7f86fd036214088be0362147036303f2147f80362f2d287d7d0362f2d47f80b9d62147f80362e3d287a4d0362e3d4703621813f472ee03621479b080621479b783621476ee03621472ce036218b7036603f218b7c9036218b7036218b2875b036218b70367d614287f90806246f929362461de0362147f8f90362287f90362f2d470b9d621465b03621c7d7f803621c7d75b08a6214708a6192147f808a62147fbe08a6214708a6214333f7952f08a621470bb2f8a62147afd08a62147962f08a6214762d08a6214708a71e6214740d08a62147f908a71e62140808a6d9e21470f5d8a6214703621323f4703696fa242808aee03696247080696246080696242872936962462936962428778369624287080696214729369621470369e1e621408032f2f62147f8036962287036962e3d479ee032146036903f21452d08f80362152d785e3621452d7783621452d785e36962147783696214708a696214702d033a214702d0806214702d7836214702d7803621408036bf2f214703621d2e28703612e24287036214633f739037dd61473907d0361470a39036128739033a6147390806146390806142873929361463929361428739290361428083978361463978361428739780361473978036142808f839036128739036f2d147,0x362141be773e0362147f8036fa212808f8fb0321287f8033a21287f8080621]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 1010 2052 [0x100104401e9122000e140015e312110e3122e14e30e18e09e30154e105e1ea110ae3103e101e10100e203e13e02e3a3e12e05e2a3e1012a00e511512a2a2e102e15e2a3cdf02a0e50e903a3a009950e92a3a9950e00e502e35e00adf0330ea2e301e300357f003350e0401f0e0400f00550e007df001efa1e3004e30ea7e005ff03e30fafa0e04005fffafa9e09e3202005010e0227e07e3d330e0125e19e05e3d330e0125e1be09e3012110050e10e02a0e3882e32282e33a33d0e3002322a2a3002a330e2a33880023328221e83a32a0ad0a2a330efa002a44a7e2a1e830023881e32a2a37e2a325e3eaea23231eea0adf3ea4a3342e0b2f3f2f0e0b2f2a2a3f1f2a2a3eff2a0b2f3b9f0e0b2ffa3a7f398ffafa356f353f0efa2e32a30ad33d0e30a30a5efa07df2e5cfa0a330a5e2a5e33fbf33faf333f8f33f5f32a2a355f003a3e31efa001e2a02ee3a317ee431e25e2a5e3d1e33a1e3ea2a3f4f2a3354f1efa33400d3a333f4f32a2a354fea2a32cae2a1e0b1f0e0a2a2a2e31e060f3a6f0e060f0efa30a0a35eea05ff6eeadeaea5e2a5e3d31e0b1f1e3233f4f30e060f001eea0e0d0b1f0b1f2a332a3a6f2a2a060feaea30a0a3233222a2a20efa30a0a0e305ff5eea44ad4a4d0b1fd0e32a2a060f232a2a2c00d2a2a3e3d3e32320e2a352f0e0aaf330aaf2322883e32a2a32e2a8226e2a28830a2e8a25e82a2a8,0xe3000e10044e0331e15e30e10025e10e00e1003e0a09b6e05e0a01b3a3aae09b009b3a02b00ba3a001b3a0e056e0a3a3a003a3a1e503a3a4e0a0053e0a033002b0e0a1e503a3a2e0a0e1b3a3a0a0a4e53a03a00a59e0a55333a93a1b0a50049f049f0a0a000aae00ad0a0baba3a003a01b3a3a00e2b1e00a6e02b2b3a3a03a009b0e01b3a00a0a3cff3c0f0a1e90c0c3a1e0a03a9903a3a02e2b3a3a93a3a049f049f3e2b3a3a0a0e3a503a0ad0a3a0ba93a5502e3a3e2b3a4e0a1b0a3a2e0a03a99d099b9b3a0a0ad0a93a92b2e0a3a090090e3a03e0a1e3a991e3a0e0a3a4e2b1b3a0a0a3a00a0a0900903a3a2bd2b2b3a3a990e3a99be09b09b9b3a02b00ba3a001b3a0e0553a3a5e50e3a01e93aba6e02b2b9e023e09e33e400406f405f1e2a1e15990e181e1221120e190e12e07ef402f0e07ef333effab2a3cef3bff2e2a12a10e507ef3baf0e07ef12f5fabab10eab151109bf12e30a30a1e312a3110a30e1ab33d5e33e101404f1e1403f1e100e11e31e49e21e10e4155de3a107ee211433d5e33e100d33113a0e33e10105e3099f3e100d2e3123e105e155115153e2a3e1012a004e103e153112a32e10e41221502e20e102e40e04e3a5e1011003b33203311e2a5e104402e2a112a12a2a0e102e13e31131d33112110e30e122e3112e3113e2a1e10e51151100e1ae0110100104400e10210211012021210110,0x16f3311414f3e107e1551140cf53402f133f2f03af33d2f3c1f1399f11359f12f6f03af03af10e07bf153130a30a1e310a312e2a12a11e511081f081f1e30e103af33d1e3d3e3413f1e1412f1e10033410f7e10e03310e419e215510e4307ee21e10e41551e311e21e1411d21e3d3e3d33113a333e10024e14e31e15e3d331123e10140ff2e14e30e10e31104e10443e32e11e2a0e0110100104401e530a83022115e30e10023e102e307b7b5120051e3104e10443e3ae104404e2a112a2a2e100e13e33e131e11e31e10e300e1411f1330e1099f2e15e30e104e1012a3e31e16e33e101e12e300e300e1d1100e101103e4202e16e3a33e40012e41106e102211013e3a131e13302e31e10050e1410f11007ff1140ef015c5cfa12e01e30e103e32e10050e140ff2e140df010eea4e310e0442e30e10027e1010e26e313e44e32e104e145e312e411e41550e1ae3a38e414e41e811544111e435831226e14110b3f7e3d11e90e3121e1d3e100444e32e10027e145e32e15e01e310011e030d01e9330121e1d3e1002e540cf0e5003f1ffa33d1f053bbf0e500fafa1e00e3000a302e30a30a5e007ff5509bf6e532e08e200e300e4005ee25e024e502e21efa00ace0122030a0a012203e3d1e323233002323310e51125e32e535223e2a9920e01e310e511ae0110100103f0ffa33d0f001101001030a2e35e10fafa1e030a0a1,0x3e121109e33e10113e30e104e10e45e32e1418f417f415f0b3f0e1d1123e13e3001e100e11e34]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 800 [0x7703d92894703d92145a70903d9146b9016d52147bee080521470825e052147b9082952147b9aa7835147b97832a2147b90878521470805c1e214749d0805214718b9080521738b90805247b90d1d52147b9098da2147b908705247b96a352147b909034914765d09852147098521445d738035248ed73803da36d24738098536d247097035b7d47703492b7d47060ad21469bd0321469bd0362147016d62146fb036fa214080357d61428703ce2f3a621408033a6fa2140808078d6214718d0806214708047d62147f7d08062147080656d2147b5d080621470830d0621471c080621470801b62147d2d080621470806fa2147fb080621470803a62147a1d0806212872936fa21472933a62147082962146293621d828729036fa2140829033a6214080829062147aa7836146aa78362147783622d14650e7836214705d36214605d783214605d783621477836fa2147fb783621477833a621470878621464b783621287aa783614287783622d14287aa78036147aa78036214087803622d14705d03214605d036214705d7803214705d780362140878036fa21408fb780362140878033a62140808780621472978362147aa036142870de036214793e0362147031f2f6214770e0362147036214533f70362147ed7bed0362147033a6192140808061921472936192147783619214703af2f6214786e0362147036214523f7,0xa8097038947a80903145a7a870982147703d92428]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 1049 2293 [0xee5412f3e500403f103f8ffa33daf05425f0e5111e045f1422f0fa420ffa1e05d0e50100100a301e310a30e13e3d335e10139cf3e101e37e1d11d1001d01e082f04b01419f0e100092f092f117e03f7f0105e14eea1d11ea11b1b103d9fd11e0b8f14b1b143e10e01b1b6e101e4b6e1001e4b0e13f6f3d8f10ea00eea0eaea0eaea000eea0eaea3d7f1b6e12eea1e4b6e14aea1fafa1e4b0e19e01e0b7f04ee01e4b10bee02cefa1e02e0b7f4bbe030a0a322e0224e040e04a00109300ad0a00514e018e01e4b18e0fafa02e4b19e0510021fafa0e0fa05115ea3d8f4bd0e0fafa00ea0eaea003d6f355099f4441cf4015dea003d5f00ea41bfea002e15513f5f3d4f13bcf113e5110045f110fafa001e1552e1009bf1141af015c5cfa10e01e1510a3110a33e15513f4f3d3f52e122e10211419f010e411e030a0a1e139cf2e1550e10ea10130010a137e1d11d1001d01e082f04b01d1100082f0e10e0092f117e03f3f4e00b6f09ce02e901220e00b5f0102ee08800e91105e2a5e104400e511512a2a0e104e10b4f3b51151e03b011006e1010e411e030a0a8e12120e10ae310e00e53e106e12110ae312e55e100e143e31e1004e10e45e3100220e10fa30fa3be011001fa00fa35e11e00a3ae0ae3a5e1ce0ea00fa3001030a3e10e00e3ae04e31e010eea0015e0315e04a00440e0fafa030a0a6e12120e109e33e101,0x6ffa00fa303bef0035ff0fafa0e042df03300a301e302e33e5f0335535ef003350e3410f33007ff1355031d035c5cfa32e02e31e5416f330e502e33e4f01e35533103007ff130fa300e35535df2e00e5315e3113d3e311426f1e1001e3110baf110bcf1330e101eefa415ffafa405ffa00fa200bbf0bbf030a0042cf35cf0110210e01e5414f330e502e33e3f01e31233103021304305e35335bf55310053121e0ae5413f3e500404f103fbffa33e2f00e542bf5535af0e5110fa105131e0110100100a302e3110a5e1433d7e3d33113a0e3139cf4e103bdf035cf01200a6f0110210153e1f2135535bf0021350e120015513faf3e0f0e1553e135af110fafa0e050e139df11009bf11550e10fa1013000e10a313110a2e01101001ae082f4b0e10038f1003b10e00e4b15e03f9fd0ea3dff00e082f00eea6e0eaea0082f082f0eaea0e02eeaae0ea33030a0a0ea01e14eea11b111b11b1b11eea3defea00ee0b8f4b5e1ea082fea0efa0e4b1ea0012e017e0082f00fafa030a0a007eefa1e01e0b7f6e02e301ee0503ee01e0b7f02ee00efa01e4b107ee05befa1e02e0b7f4b8e01efa030a0a350e0d00eaea00551e0ea0e03dff000baf300ad0ade0ea00fa300b9f0b9f030a00ea0eaea0e01e51e302e33dcf01e30e099f424f421f0e00e340ff3301355031d030eea5e30e01100e33dbf0301101001eaea305e3423fea3e,0x6a6a009bfab3e1cbcb1d10e04e15e050e21214e07e143df0e11e01a82e4b12e82e15e052e0a1e15e05e2a112a5e14e8a10de14e0991e14e0110e01e943ef90e12e012a2e10e0d009112e0103e10043df01e100e12127e1d010e410e030a0a107ee50fa305e503ffffa33eef01e35e50fafa0d331b0e01e58e01104e800e104e81e4b103ee80e02e501106e83edf02a0c2a2a4b1e5000e5111e81e510440e0382a31e03e58e0110100103feffa2a3ecf00110100104b0a01e0a5e10fafa1e090a0a1418f00fa20b3f001eea7e05e31e03342ef33003a1e320233427f341df300369f0e033fa40e0fa0e34430e02e37e03e300368f05c0e01d002e34e0a00367f2e036e00ad0a03d30010ad0a0a01e33fdf0bef0e301101001030a1e3088f2b366f087f087f00a0a14e0a4e33e7f3c3f332a2a365f086f086f333a3a2e30a50e3d33007ff1355031d035c5cfa1e32ebf2eaf1e3d331533150300baf1305cfa33d02e33fcf03bf3e32a2a364f2e9f32e8f085f085f333a3a4e30a3e33e6f3c2f330bdf2b363f3068f2e0a30110100100a303310315e31e136e10fafa3d3110e312e34e0a047f39af362f086f086f0e10e0a133150e0ad0a0a009bf10a5500a10fafa0a0a33033114e3d331533150300baf130fa302e3046f2b361f085f085f0a0a1e13e314e0a1e10a10a0a0e135e1d015c5cfa0a0ad0a110a0a1defa417ffafa4,0xe1011d2e14e010440f106e1b113a03e100ee0100e100e11e04b4b4e10e09b9b00e4b13a15e0105100e8115d10c0e52e10551d1108115511441f012c2c84e0c3e1212110022e137cf11440f017e3a2e10215510e81e14110e0551511b1b113a51157e10e0cd03ee0c3e80e10811d110e01a81e4b102ee81e011ae052e0a00ee106a6a0084f3111e30c0f2b43ff085f30110100100a300e3000a32e1334e16e050100e3010e01e12e0082f014e030e100e12e055310559e101e14e05011e00e3de01e12e02e33e18e06a6a01050101e30e104e106a6a0081f3101e37e100116e050101e2b1e15e011ae052e312e04e143ef119e053e0a2e10bff110e09e10]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 788 [0x4080859705247185970352280859703492428085903492145a0803492ddd14708052163d67035263d287034921463d7080b1d5246180b1d3522870b1d3b8214703522edd861c08ba052140808047e52147ba7832a21471808ba0521708ba705247572f70352470809c21462939c21467839c214678039c214718039c21287039c21a147039c2ac147039c21d86039c214d870989c21460a7039c2477039c242874b039c2147039c2145a7a8016d214608a830d021471c08a80214708a801b2147d2d08a802147a1d08a80212871c08a80214280808a801b214280808a82902147a8aa7803147780346d214708a878021471808a802161808a802128718a829321618a82932128718a87832128718a80321a287f0da80321a4718a80d1d21471805d03214718a80323b2874ba80323b47189bd032147186ca80321708a85802147a80321d828718a80321d873808a802461838a803228738a80321a4738a8032d8638a80324d8738a86a0324738a80321d87a80d1d214618a8032103d719da80982147a8098214f8d718a80982147a8098214a97a858098214762da8098214738a85809824738795803247790982146f4da80214608a87024608a87024287a872d70324708a870214718a87032287a870323b47a86a32146b0da8703247a86a03246a86a703247a86a03214718a803215a7a87032d86a870324d87a8097034287,0x8ffd052147597832a21475978032a21408180859052170ba2f3521d8762d59098521]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 1093 1915 [0xd002af0e01e02af11e01024e10329f00202e02af00502e10220e11b0e8a13e0104e1090008ee3a03ee20e104e3a44df3a0883a30ef3a44bf5e3a101104e215e0106e1030df0021003a3a5e014e05e3a44cf3a2e1030ff02e10e011002e10802215e0100e107e3a44ef3a0e10914ee01e4b105ee052e01e14e01002e14e0501001e13e010116e02e10e011ce011005e17e011e01e1004b4b13e010114e01e4b10050115e01b1b111b1e11e03a17e010010e03e3a100e1d2e11e01b11b15e01ce0c0a0a0e103a110019b9b3a103a0e109cf0c13a0e1d0e11b8e3a0e1d1044af002100d00e93e00e18e01e944af91e130ff104ee0090fae0d5e01e4b108ee05be010ee2be00e213e02e030f446f0e030f00fafa1e10445f0eabfa1e01eab3e009bfabab38ef443fabab01100fafa01dd10c3fd0c3f12eab4e0be14e01105100c0c10e08a9e1220e8a110e01e818442f0e814e01e107e10e0fafa015e011051010011068f0c2f100d102af11212e02af1e1001e06ef106ef38df106ef212e02af3e1db06ef10e01105e15e0105114ee03a11b10cee04e13e0105100e100e15e01100e408e21e104e3a10bee21e10444f015e3a2e13a3a11005e237cf10e24e01100ae11e021211e0ce3a1de0512e00e1b1005efb3302e12e4b00dbfb15e3a1e48e21ae812801ee28838cf8be3abe1007e238bf1200d00c0e06e12e0114e010441f10,0x8f0e1085f087f087f45bf0ccf451f449f1e086f0a0a2e1068f068f1086f086f00068f1d1068f00c3f1068f0e0068f10fafa0085f068f0e086f0110d1d1e0cbf100d1e0cbf0fafa045af048f450f448f068f086f4e085f0334e1068f1068f085f085f2e1b111b0a0a0e1068f0caf0caf5e10010efa1e1433f0caf1086f11e01e11e010e0c11000c2f110c9f1e11e03a10c8f01100c000c2f100145ef45cf3a1456f5e10e00e1452f110ab11ce0512e01d0c11086f0e018e01e4b11e0414e0082f1045df1050e12e05536e1d010eea11e030a0a4e1455f110e01e101e15e0ab110e0fafa014e0510510101d1086f0c2f12e01144ff11446f10fafa01e07bf3e0081f07bf07bf10010fafa01dd12e07bf01e10fafa1e0081f07bf081ffbd1d13e0456f1e1455f1e13e0100c7f0c7f00452f5e11e0501d10e0110010e4011ee2101e14e3a10e0bc2bc23e0d00c6f003a03a0e17e03e10e050100d00c5f0023e13e0100e10e0504e15e8a33110e8a100bc8a0e13e01011453f2e10454f2e01e14e010114e01e4b1005010e01e16e00e1011d115e01e4b13e0507e13e0102e18a005013e01011d1e100501e51e155115003311811550e10881e4b12e00e50e1012e011e00e10110e0506e100e1452f110ab117e011e0111b1b1004e12e0d04e0c6e17e010e03a1211007e23e14e3a100bc212e044ff01ee057e01dd1be0ab0032af6e0,0x30046af039e03d331e016a310033d33e00d0f0d0f0e01eea6e0fafa2e0eafafa0e0469f010e02f4f466f00666e06a0eeb00a32efb2e6a0011e6a41eda001001608a411002eeda06a006af027f0e0469f1e011e02f3f02f1f0ab0468f0060e0467f6e01e6a00abacac0cbd0d22f0f6a26a6ad20051fa110511551fafa0110100110e8119e8fa0a30a3220020e122ac708ee065e0467f5e02eff01ee010a311e0d00cff0e004ee100ee011001011004e10cee0466f8e02eef3e06de011cbeb10ebdebebbe125eeb117e00e7012e00e7b4e01010106e11e60e42e0ceda8a1e60e400bee2ac086f0a011003bf0e09a339e02e300465f003bf030a3313e01e1ea0012e016e0553005510e0110e00e13e007bf0e0464f00e1000a37e10e0113e01002edf02e15e0ab0e0463f04e1acac10cbd0442e10e44e14411b10dee0464f5e0463f5e0501ee010a3111ee0ce4ae0121209ee01e0cef06ee00eea2e050030a0a10e01ce0501030a0a18e044011e04401030a0a11e01e3d337e14110e04e35e0442e17e0130a8e13e002ee3ace104ee401e310016e411003e4101202012202121100ee0be3011007e103e128ee050e3a13a1009e13e0103e16e0d00cdf0e0143e10be13e05e10e044011e0443e31e18e07e3012e05e114ee01e4b105ee05009e10fafa1e1b111b3342ff1087f106]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 798 [0x6a035247703524e2e7038d2f5145a723e7035247b0d703525a76a035245a709d70352d877035d8d2d875b70352d871870352d870809051460929035147180903512870903b8146180903b814718090351a97ab097035470809705460809705428709297035470972d03542870970354aed7180970352870970353b4709703b8147097035b81408b0d09703547097035455d786d09703547096a03546096a03589478fd09035147180903515a70809705247180970352280809703b821408096a03524708705db4608705db428772d035db4287187035db2877035db3b47703b8db147b0d7035db476a035db4618035db15a70861d702460861d702428761d72d03242871861d703228761d70323b47b0d61d70324761d6a032461861d03215a708049214624d0349214718034921287080549214770349fa242808cad703492428080870492460870492428772d0349242871cd03492147187034922877034923b47b0d703492476a03492467001e492147180349215a7090349149ed71809034914709034914a97ded0903491471809034921408180349db147cad7035242808ab7034924280808705492470870549242808b5e03492147a5e0349246187035492280809035149ed709034914ec7180903549140839d703da14770364dda1470903da14609098514609849214609854921471c08590521408d2d08590521408,0xefd70352475b6a035247186a03524723e6a0352476a03524e2e76a792f035247e62f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 1133 1771 [0xe10ae15011211e07731130a0a2e11e3d337e175e103e36e0caca031e03e56e00e300ca2e03304e30477f10c476f0c088d8051155110d7f0d7fabab0c0d6f475f0e0d6f1468fabab1abab109bf2b8f16eca1abcaca1e511acacababcb0ccbdcb1cbd10eca0e1ab11dd110c15de11e099151e811e5be103e188fa11fa9e10188410033130a0a2e171d102af9e106ef0e170e10e80e1cbcb6e1551157e11e07156e11e01e7151e141155e72eca4491e71e121212212212123e1b4417121911b4e177151e106e1474f010e6b11e030a0a1e11e34e174e1883e35e10e00e8cb1195e181100e1b11bae11e0092f6b2e4b10e0884e10111b1b1195e18116e043df001a8090e4bd4b0e13e0881e0881e1b11bce16b4418810e6b2e4b1e1471f0c0010800c470f0cd80e011006a6a05112eab1146ff0d6f000eab12b8f1ca1eab0ca10100c0ccb0d5fcbabcbdabd0eab10d11ab01e10010100e16e077e0101100110100e101e41e71e40eda51e41e70fee24e71d06ef205e100eeb1195e19e0110e0110e01102e15e011b12e06b6b2e080e041e0442e0441e00e4030a0a37e088d87e04c00700702e74e0770e01e71e01e6b030a0a313ee04e9128ee02f7f000eca110ee011010010fa2a00110100102b0a01e0a5e10fafa0e00e5190a0a107ee03e0a02a2a3e0150ac0d4f0acb0d3f0a46bf0fb0d2f006a06a6aacac1b111b06a0d0d1f,0xabca01100cbd01acd5eac4e0de14e0110991012e4333f43e18811e414e0440e0caca0909e1ae0d0cb9e1000e6b1d102af9e10006ff06ff83e1cbcb2e10e82e01101e10e01e4b1e100e11b11bbe10e0092f092f6b2e4b100dd0e6b1011b2e06b6b08040e09e12e0100e12e0d0cb5e1d4e104e11e01100e12e04eca00e10444f44331f0e4141e10011b0911b0e13e02e808014411085e011004e16e04e1b4e00e191bfb95e0402e1b11b4e102e14e4b00885e0481f00abab0ab32ef0eab01eca9e0106a06eac0d06ff0e86b6b0e046e04403e40442e04e8080122112202eab6efa0daf47ef0e0daf14eab32dfab16a0e16a1ab4eca16a6a19116a4eabfa1cbd10eca19efa5e147ff3e100e1009916a83e6ad1ca0e6abe10106b1d102af7e106ff2e141e106ff0e1cbcb6e16a6a116a5e102e4b1e11e6b11bbe17b6b1fa6b10e6b2e4b0e1416a4e100e1001e416a1e19e46a11908ee42e14e41911b14e1b11b4e142e11e0d9f2e4b112e0d8f47cf0e0d8f00fafa06eca1e07eab009bfab0caabca01100fafa01cbd10eca12eab4e0be14e01e109915e07e16e01101d102af7e1001e06ef0e106ef20e10ecb5e1db06ef10e01105e15e00e1004e13e00e100e100e15e01100e408e21e100e400eda10cee200e1b1005efb1102e12e4b1e1dbfb101ee50eca10fa30547bf3e50eca10fafa0e055310110100100a301e310a316b6b1b,0x4e10482f010e41020177211eda2e10eda0e18e04e15e0906a5e102166e12e4020177210918a14e68e104400770911b6e141101671100def119ce10447e00e0ddf01220010044001e10e017e00e0dcf7e1671cb6e129e1003ce03e31e030036ae17711b10e0711bde161e141107111b1b1196ce1441144ac6e1000e410e419cbcb6e1411e4110e42acac8a9cb93e45e8001144acce1610e419cbcb6e10e8ace12e4122177211918a4e1ae048bf3e00eca1e033df0fee01cbeb11e05e10033cf0100882e16e01414ae0ebdebeb7e1008110e04eeb6e0110100101101001fb6b6b4b5e10e01a0e6b16b15e7bd5e7b016b6b1e1b11b4e1fb7b3e1001e4b1000e7b004411b2e101e10e02e6b8801e80e00e6b04080e02e0dbf486f0e0dbf0445f01334f2baf06eca9e010ab0ab]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 802 [0x2147a5d0985214718098521a97098521d860985a0d214776d62d0521470985214a23f709821e51460983dd214609853dd21473809852d86385809852d87380985a0d24738098ac2f52476a0985246586a09852473862d05c8d21408380983dd214762d098584d2140862d09898d214739d098da14609864dda146dad098da214762d098da214709864d514676d098da214718f4d05216bce035246703e0d54287087078d524718d0870524760d0870524708705cb2470830d7052471c0870524708701b5247d2d0870524796d0870524708705fa247ab0870524760d0870524280808705cb2428081c0870524280808701b524280896d08705242808297035fa2408082970524772d7035fa24080872d70524708705cb2140808701b52140870302e2147ced70352474bd705246772f703524770352c2d6703524c2d7703524d23f7187035fa2280818ab70352280818087052618087052287182973522871872d703527180870521718d5d7352171870352f1d769d7035247272f703524718703581d2280818703cc228718033f2f2147703cc23b47c0d703b81477036bb814738d03214638d03b8214738d703214738d703b82140818703b8228718c0d703b81408187036bb814081838d032147703b821a47703b823b47703b881d21408187035b822808187036b514087ee6a3521476a357e2f2147f4d705246efd035246,0x985a9e14619d05c8d2147692f0985214718098521ec718098521f8d718098cc2147098b821460985b8214718098b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 1164 1940 [0x11606ee15e8ace10849bf499f8149af0e6f0e5fd06ff71e00ef469f00ef00ef1446f00ef1346f2bcf00ef486f481f00ef47ef00ef147cf00ef1475f46ff1661d00ef00efd00efdd00ef1dd10e3fd0e3f1498f00ef00ef1497f00ef1492f48df1662e1d1d100ef11dd1100ef1e10e4f7e1000e3f0e3fcaae1caca11d2201ee107e10e8a7e18a6e16611661165e148bf0103af03af6a1007bf01347bf32e166110a3ae100101e10770131066be10e0e2fae10022e1771cbcb1e10e04e14e01100e106ce17711b10e0d4006ef1d102af1106ef06ef9e10021e106ef0e02af4e11e36e1811550e10442e073e316e0110e07e10050100060f060f770e1f0e1f2a2a42a70e42a332a440efa2e730a0a32a2a7e6bdd6b405ff05ff3e6b0e0e0f700701e70330770e02e77b6b484f1e6b030a0a315ee0717108ee023e0774efa07000efb774b7e074e07a0e07b0010ba300ad0a001221e109e10e0fafa02e4b15e00e7101fafa006b0e00e6b484f4bd771491f48ffd102afde171e106ef0e02af53e1d8a3fa37ad8a8a42a2a38a3d8a3037b6b8a8a1e08a30e01e16e01e148ef115e01e4b13e0500e1773e8a11bbe171e1d8a2e13e8a5115be1000e10e07a01fa0e02106ff48cf71d206ef0d030306b8a0075e0119e03e2b13e03e8071e00e101e90e013e006ee21e10483f1e4020e720e003eeda1ae01100e4006ee21e1044105eda1e1,0xf0acac04eac1e0cb006a6a4a3f00367f1ecb2e0cb3e0ab0e0d0e01cbd1ecb01eab4a2f0eefab2c8f1ecb0cbcb0edf00ecb4b7f0ecb0110d0cb3eabcb1cbd1ecb10e01103eabcbcb4a1f0ecfd12c9f1ab2c7f489fabd0d5f0d5f1ab472f000c0d5f0e0cb0cb4b6f4aef0c0c110ebfae1006a6a0ab011dd5e1dd1cb2e1051f4a0f0e9facac449f362f1ecb0d3fcb0e1cbcb0e160cbcaca1cb006a6a00cbd0051fcb0eafcbcb11051fd051fd1e051f06a6a00d2c9f0051f49ff0e051f448f361fcbcb488f480f47df478fddd2b2b2e1cb1cb1e1ac5e1cbcbd0e1cb2e10d01abab6a10ab011dd0e13ecb149ef0e9f447f360f1eca0d3fca0e11ecb5eca006a6a00cbd01cb051f0ecb119e049bf006a6a0035ffac006a06a6a00477f00ac006a06a6a2e049af002c4f0fa0470f0e04a8f1e0d00abab3e02c6f010471f01090cb0e0c06a900ca10dab0c0cda10e8f012b900ca1051f4a7f051f051f0d3fda10e901499f1235cf8101e100e135af2c3f2e10e611caca11006a1012c6f11e00e1d911cb8a87e16a47ff6a0e102eca11006a101471f104e10e0e7f1eca100100fad331030c0c30a101001051f2beb03bf085f30d3f3e11e716a1e106e14a016a6a411e07731130a0a12e08e14e01100e12e006ee71e10487f3eab1e72e011006a6a04e71ecb7e10e71004e8a110e01e475e28a8a118a1e404ee2102ee81661166117e8a16,0xade03e0a02a2a3e015112e0a5ae10fafa002e0a101e0a002a8e03e0a2a2e01e0a2e107e16a112e00a116e01e0a660dada106a0a00e0a03e60eca106a6a044ef00a374f0a090a0a1be02e0a2a2a0eda2e02a4b0a33da0e0a00e0a02b0e0a990a0a5e16a1106e0a1337e122ee0373f3e090a0a12e2a112a12a2a16e2a0c2a0c2a112a12a2a10a2b0a2b1e0a5e106afacac100c152a190a0a10110100106a2a06e2a0c2a0c7e0a0100c0c2a2a16a11006af112e0d1102af06a6a0006af06af0110e06a6a044dfdada370f0eda1da19e6001eca60e10e06a6a1eda01b11b2e190e14c2f11000eda2a0e02a1e00eda0111e06af115e1b2eda0e1bae011006a6a0006af06af00e1006a6a044cfdada36ff0eda1da1e1006a6a0011bdada11b4e1912e60e1d11006a6a1eda01b11b11e00cda00c0c9ba1e2a12a9e14c1facac109cf2a11077f2a11990e10f2f06a06a6a00d1e0c112b3e10da110010e6a10e01109cf2a1dada0e112ee09b002b0a0a2b23ee00f0f0f0f00ee02ccf3e02b0a0a2b0e04e143ef110e06a6a01052e0a100e0a991993e100f1f110010e6a10e011077f1e0a0e114ee00f0f00ee02ccf3e02b0a0a2b5e02a000a0a2b1e0076f2a2aae04e4b11e006ee21100144304e22e10e4020e721e00e31ae01100e4004ee21e100e404eda0e15e04a9f02e0eff704a5f002cbf0e2f0e2f080e0473f0dbe04a4f00ab0368,0x26ee02d1f002b0a0a2b0e30e0300f5f300e33e00f4f32e12a2a10a0a5e106a6a0e011076f2a109000e12e04e100e100111e00a0a100335e1ca1e10e00e10f3f0a0e14e01005e15e052e0a1ce011010010dfa2ad00110100102b0a01e0a5e10fafa0e00e512b0a0a16e06a02]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := dS 784 [0x4703b825ae147180805b821718036b512871829d03b821718032cb814769d03b8214703b8214ed47035b821a12808036b51a1470d1d5b821470388d523b474b036b5147c3e035246c3e0352ac47f4d052ac46035e8dac147162f05214618bad035217186c03521a7186c03cc217186c03b8217085805cb21408085801b521408180858052170388e51d86f4d0521d86080521d867803521d8724d03521d870388e514d8703b821d866c0352d86bbd03521d870805a0d21473860d0805247380805cb247380830d05247381c0805247380801b524738d2d0805247380352c2d6183808052618380352f1d7183803cc22871803dd2f21473803cc21a4738c0d03b814738036bb8147031dd2146031ddb82147183803b822871838c0d03b814081838036bb8140818031dd21473803b821a471838035b82280809d380352d8738035d8d2d87380352c13fd87380352d8e2e75b380352d8718380352d876a017d35266a0352d866a03524d87386a0352d87cee0d1d521473803584d2d876a03584d247380398d2d866a0398d246e5d03da21471839d03da147180364dda14703da21d863803da2d866a03da24674e03da2460982c51460985cd2f2147d92f098521475b098521f8d73fe0985214725d09852147982f098521479fe0985214719d76d05214776d05214f8d79be098521470985214823f7392f098521477ce09852147,0xc0d03b813b47036bb813b474bc0d03b81474b036bb814703b862e14603c8e214603c8eb8214704e03b821]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 1222 2064 [0xe52e4b1e1773e8a11b5e188a4e126a6a071d22012e00f9fde14e00e0f9f1e14e00e44e02e0f8f03e47e042e04113e8a11903ee1004110e0711005bf11904ee10e00f7f01ee14e0906a1e12e00e8ace12e4020177210918a3e104e400e26e0101004ee404eda1e105e44e28a8a1191e404ee22e10e414eda16e41106117e8a119611609ee10e404eda166e10e4122177212eda4c2fda3e10e01e3000a0a3ae03e4b0e18a115e06a6a05e47e04be06a6a05e4102e41102111e08a8a118a0e4004ee21e12e024e60261ae01100e4004ee21e100e406eda0e14e012e0119e06a6a012e0201030a0a10e02e30030031e0334e0774e3be01e3003000e34e077331e02e3001e14112e0ce701e310010441e30611003e710120201220212141106e700e2f11904400e70110e01202012202121e12e024e607611e06e70011004400e700e1001202012202121e1004400e70911b0e10bee0ce2136ee02d2f3e090a0a16e06a02a5e012e02a0da2a2a102a0e4b0f4f1e12b8e10010e6a10e012ad2a10e010a0a2e16e03e16a13e00a0a1e13e0a002a9e0111e01dada0e14bbb4e10a0a6e106a6a0e012ad2a10910e01e12e00e10a0ade0d01090a0a12e02e12b1ae012e0d0106a0a0a10e01e3000e4b330e01e4b30e00e36e04b4b3004e30f6f0f6f1e16e0103e106ee0106e12a2a12b6e106a6a0e01caca2a1000a0a0e10e02e1ce02e1,0x17731030a0a100440faf4e101e1339bf36e160122102017731030a0a1e308ee04e307e7031e14118a1541be71e315510a4432e711553e712121221221212141102112e01e30e4004ee21e16e010105e41144ac6e107e10220033030a0a0e1be00e101e1b2e02e3004d5f002a03e2b05ef4e06a6a01e2a12ad11e0cbde00e2a4d4f2ad2a2a102a05e2b4d7f3e0ab0e04e1006a6a0e012ad2a0e10e2b12e2b7e14d3f053f451f39af0e12b2b10005ef1d105ef006a6a002a2a02b2b110d3f0d3fcbcbdada4b1f05ef0d3f0d12b1002b06a6a002a2a04d2f05df450f2b2b0d3f12e2b10e2b0eaf2b2b051f2bdada1e105efd0e12b0e10e010e6a10e012ad2a1e10d3f7e10411071e21e08a8a118a0e4004ee2102ee602612e06a6a044ff01396f2d3f006a6a00dd01dd15e6000e3f4e6006a6a04cff014cdf4caf0e01d1d1e100e0e2fbe102112e0110e2f3e0d002af1e03e126e102110e00e02af3e14e01005e1911ae073e310e022111e011b004e10e0901e102a1e2b2a742a2a0e6b2a001e2a448782e7ba32a0a4c5f0a2a372a0e6b40070e0700e2b0e75e0774cef707733e0ba300a4c4f0a007008ee8001109e85e10171e0771717101100e7077108877d0701103e7104403e2b0a2a2a36e714ccf4cbfd102af5e177e171e100e02af2e18ad8afbfb330a8a2a02a38a3d8afbfb330a8a0e038a00e511556e1811550e10881e,0x1e2a38e2b0a2a2a33e8a0efa2a2a400be2a1e02a04e2b4e8a00060f0e3831efb338a3fa3e32a37a0efb4dfffb3305ff0efb330e00e38a30e07b030e7a3e3ce011010017bd0e7b001101001030a2e35e10e7b1e093130a0a12aee020030a0a19efa03ae07a0e07b04e30ba33d335e012001e0d9f6e09a4e01010102e1ce011000fef0fef0101007e100103af03af6a334ddf031532efb114caf48df033fbfb3314e31e07bf331011e074e03d3e3040e048cf037330e04e30077110e3150e103e13e3ae10e00e6b1e312e0101e3001e102e7de01101101015e73355301014330330e1001e316e377303e703db108054e0778a8a0337e00a30a300e2f7e8a6e06a03de06e33e0332e05e12e00e30e00e3030e077331e07a7a03e3ce01100e4004ee21e104410221010a134e100e400e21130a6e14e0a3e104e4010ee20011010a3144304e26e18e0110130a8e19e00fee2be04e20e101e0a6e11e0a3e10e00e13e010e01e12e01e1002e11e7151e10e3152e102e103ab1b3310a310010fdf051f3051f01011b33e10e3f1106a6a00331e10a30e13e03080e31e08a8a336e01e38001e30030a005ee7431e14112e010ee201e3100144304e22e16a112e03116e05e60eca106a6a0452f0339df301e3100100a300e3010a30e10fcf10e61e1011339cf35e102110fbf010e41020]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 := dS 793 [0x214080878052a2140870e034f2f2147036dd2147ed7032a19214760e035f2f2147eed03ed2f214735ee5d035147e5d032a21470802c514678032c5147e5d032c51477fd0321c2d6d0d82d321461803e0d512871808078d52171818d08052171860d0805217180805cb217180830d05217181c0805217180801b521718d2d080521718c6d080521718085bd05217180805fa21718ab0805217c6d080521287182935fa2171829035fa21081808290521718ab7835217180878521618aa7835128718783522d128718e6d78321287187832a2128718ab780352108180878052171829783521718aa035128718032a2128718036dd214718080519217180391e2147186de035217180352b2e618ea080521718032c5128718032c51f1d7184bd052161895e35216185de03521a718080521a1703521a0ed4718ede03e9d14718037d2fe9d14703520ed4618080581d217032dd81d214703d8e21a14718080cc2160d1dcc214603bd2fb82147f6d03b821470ee03b8214785d03b821470c7eb8214618080b82169ad03b8214703b8bdd2147183fd03b821718039d2fb8147180c7eb821471803b8503f14718c0d03b8128718036bb8128703b821a128703b821a1d870fd03b821a470388db821a47c0d03b81a147036bb81a147036bb821a1408f0dc0d03b8147f0d036bb81470381e21460381eb821470d1db821460388db823b47,0x3692a242870802a214608052a214778032afa21408fb78032a2140878033a2a21408087802a21474b032a21287aa032a14287032a22d14287ab78032a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 1248 2123 [0x176e0772e17e0130a8e19e014cff11497f10fafa007bf01081f31100100a301e07bf3010a314e9a007bf9a30e00e312aee050030a0a13e2a7b02a011010010742a302a000a2a2a37e6b2e0ae17b011211e07731130a0a11e2a116b6b7b1e100f6b6b01105e6b0e2a0030a0a33e6b1108e10121e07731130a0a1be0aeba05e502b0a01e0a5e50100f100f0e01e52b0a0a2b1551153fbfb4e6ffbfb4e5ffb14cdf11492f1fb0d9f0d9f107bffb081f081f31153130a30a1e310a314e9a107bf9a35510e31558a8a0e0501101001044000e530a0a30228e104404e8a1130a4e11e7151e10e3152e103e13e3ae11e018a1e310054e0a550a000e0a1e50100f100f003e0a2e54e3773000e35003038a003e31e8a33d2e34334ccf491ffa31efb71e34e4f4e32a38a8a75efbd4e37334cbf48ff0371e34e3f4e30011db1e151514e4f4e3f11310a0a00ee11b46e8a130a02ee8a0e051e310e57e8a3e11e516e8ad8a8a778a8a2a30e8a37a340a30a4e8a2a2a4e0fef8a8a0fef0e8ad8a8a778a8a035e8a06b0e0fef2e0fff8e8a77a07a00fef11b1b03303000e2a3833ba0e34e1f0e3060f060f1efa3301e32e034e2f32e0ba0e34e0f30005ff05ff005ee83001104e82e30e104e81e023130a0a10110100108833d030110100104309e303310021ae011010010dfa3d001101001030a2e35e10fafa0e0553130a0a13e2a1e10e52e1,0xd0003af03af3e0304e303e3caebeb062f4ebf062fca457f39331e19333e15e0499f01e11e9a00499f2003bdf0101e100456f01100e3f11660e106a1003102e3110a116e00e5f0e5f0fa03004e304e3ae011e0e4f14eff06a4eef6a04edf034ecf31100100a300e3010a31be9a301e611e310e0ebdebeb114e9f3e100103e1002efa0d9fd0d9f0d9f3e104e102e100d0102f0023e13e0100e12e0500e11e3d335e106e100e5f03706b0330200e61100e4f1106a6a0455f0133bcf32e100e3f114eaf0103af03af6a1007bf0134e8f32e10a3110a34e10e02e1d2e14e9f0110201e166110e0a6e12e0ebdebeb11d5e11e00fbf110e04eeb1e0111e3d335e100e175e103e30e13e3ae10441e0773e31ae06e100a37e13e3ae10441e0773e32e101e0a0e10e00e16e61e22e03e60e400e202e6be22e10e4020e70e8a18a12e03e1004e7f0003af03af1e02e10106e10033d337e17110e04e30e01e30e1002e7114e0100333e005ee731100100a303e7316e9a0e731e00e319e010010e4007ee21e10e4020e72e310e01e0a7e195e16106a11036e13310a32e10e03e1101f3e19a9a3e106a11031130a6e102e30030031e0334e0774e3be01e3003000e34e077331e02e3000e12e0106a2e01033e0110130a1030a1e303e10e018a0453f033b5f3030a0a1ae0498f10016a003b4f3300a31e010e00e9a0ebeb9ace083009a030a0100,0xe10e05531e1550e11e0d6f114fcf01fa4fbffa10e01e153310a30e134e173e101e37e1d11d1001d01e106f04b06e17e05e14eea16b0eea11b1b1d1105f11100f14b1b6e100e1300770eaeadea1e03011001301e30d6f0d6f0fa001e1104f3b5115de1010e6b11e030a0a8e14110ae38e19e06b6b30030a6e177be1018a1e030a0a2e1779e10881e00e912e02e19e04f9f02e4b1004102aae1d010eea11e030a0a10aee04e7f3e00eca1e02daf05ee010a31013e02d9f01ae077012e0401030a0a12e02e18e077012e0401030a0a4e14118a15411e315510a4436e712121212127e742e311e2107ee015ee26e034f0f330e070e04a5f037330e04e3ce04a4f00d9f0300d9f0d9f009e31e04a3f00a0e033e007bf0e0d0e010ad2e0a01e0a3307bf4d5f4a2f07bf330a2e30a1001d0303af03af6a1e313d2e303e3110012eeb0e34d4f4a1fd33107bf330a4e30a3e300e35e106a6a007bf0e3d30e10e312e37e14d3f4a0f45bf0a0e13310e3f10a6600a106a6a0033032e0a0d4f0a11103f0a0a160300e3f1306a301e34d2f49ff45af30a0a111e310e3ca33051f32e10e0a0e131e1d0103af03af6a1007bf013d30e10a0a7e134d1f49df459f32e100100a300e3010a30e1062f062feb0e30d4f4e34d0f49cf458f3100100a300e3000a34e1101f0e3051f3e31ae049bf06a6a003bef3300a3004e9a0ebeb9a2e049af00e31e0,0x3e33e100500f2e32e10de5d3e500d10fa3054e8f3e5000d6f10fafa0e055310110100100a301e310a310e35e0ca03de00e3000d6f2e03304e30efa00ea0eaea003536b6b4fef6b015dea0030ea4fdfea002e15514ecf110e51]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 := dS 702 [0xdee016d52147bfe052146afe0805214708058e521470804dd214608882f05214708037d521470805b8d14608592f05214708090d521470820d0521470820d05cb214080846e0521470846e05cb2140808a72f30d02147080a2d21460805a2d21470830d0a2d214760d30d05214730d05cb21471c30d0521470805215ed60805f8e2147f3d0805216f3d0801b5217fed0801b524744e0805214730d01b52147d2d05cb2147d2d01b52147080acd514608035d2146080535d2147080e0d5146a1d0805fa2170825d0521287a1d60d052128708090d52142808ab080cb21470820d052142808a1d05cb21287080a2d214287a1d1c0521287a1d01b52128708035d21428760d08290521408082905cb21408082930d5214708291b52147082901b52140829035fa21d80808290521d87fb08290521408080529e21477803fe2f2147e6daa780314749daa0351477803519e1473ee78032a214087803de2f2a21408aa032a146aa032a2147aa78032a147aa78032a21408032a22d14678032a22d14750e032a2147aa0352a147aa780352a14087803e0d5147a1d08780521760d08780521408087805cb214080830d785214708781b52147087801b5214081c087805214084bab7803521084b08780521708aa0514608aa7805147aa290351474baa035128708780522d14708e6d7802147032afa21477ad032a21287]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 632) (nx := stop_x_6) (dH stop_P 1282 1909 [0x2e6f019e04011e07701030a0a11e0ea0e0ea001ea02eea3e01101001ae106f4b5e10e04a2e3f1e4b15e0d0ea00e106f010ea7e0eaea0106f106f0eaea00eaeaae0ea33030a0a01771b1b0e11e0082f2e5f6e1001e4b11e00eea000eea1e0ea1e14eea11b111b11b1b11eea1b111b11b1b10eee6b1b1b2e1ea0e1eaea6e1106fea1eaea1e4b0e1017e0106f00eaea030a0a11de01106e106f3e012e3f8e012e5f001eaea0d3e02e4f02e2fae07704faf2e040d030a0a30061e10113426f32e1508f04e150cf50af0e131191310bf11d1e110af1e1003030cb0fa03d330a06a1d13109f110300e30ab0fa086f33103d330ade10e00e3d3110e02e315e32b9a1e3000e3000e30e051feb504f503f30a0a1e3111e31310013051f2b051f45cf3051f051feb03bf085f30a2e10a0d3f0a0d4fac507fac086f0a1e101103303000e61e10113425f32e1505f02e13e33e11e0114ebf1ce04eaf5e00dbf1e041af06ee0d9e0eb507feb11e01e14eff110e01e100422f011505f112e01e0dbf111e04fcf015e06a6a10100eebdeb10e014e9f5e100419f010e00fbf2e16e01d14bce0ebdebeb5e1000fbf1102eeb9e6a14eef110e6a1e11efa420ffa1e13e6a110ab110e01efa4fbffa2e16a1d1ac108f2e14edf110e01e101e15e0ab110e0fafa016e0510510101d1086f107f100ee0ea300d030a00170e0113e3501f335e172e14e303,0x3ca2b2b051f2bda0eeb32a2a4b2f085f2e2a0e30a0110100106a6a0e30bbbb8e32e1334e1030e1ac1e0a113f4d7f4aefd0a0caf0a330c2e0a00e0a03311b1b10a0a3e10a6e1dd0e108ee04f2f5e04adf1e0430f3e002eebb12e2a112a12a2a13e2a313ac3d112f4f1f0e112f114d6f114acfac46dfacac10caf0caf15311e312a3130a30a1e310a310110100106a303e2a313ac30caf0e32a2a4abf010e0caf3315e308ee04f0f5e04a9f1e02e7f05ee030a30a4e0ac10042df1e300aceb111f02e9a518f9a000e1d1150df1e1ca3e110af1e1ca1e11e9517f513f10a1101015e050cf0cb05e3516fba33110f1e0cd1e0c00109f10010512f50bf3bad0333e03004a8f515f31e00e30a05c5c0e02e301e3d086f30baf0010cf01100ba514f7e0330050af00cd303ba3310ff00e3d35e11eeb3e3511f1e1509f3e100ba1e310eac2e12e0a1e3da1110ef5e100a0e1ebeb1193e34e1331da1110df1338e11e0d9f3e35e100ba2e30cbcb030a306a1d0c111e303ab013110cf3030a3110e00e3d34e11e30e12e300e300330fdf34a7f2b030334e10e3100130fdf2b4a7f45ef3051f3051f2b30a0a1e101242cf801102105e1011342bf310e0ca11660e106a1003102e3110a3032c6f011011006abe0101e12e02e3015e05018e0eaea011e07701030a0a10e018e01e4b11e0416e0082f10106f1000e15e0106f01e4b100401015e,0x3109a0d6e0ca0d5e0439f0d04f7f004bef0e0438f1ebb10a30e0a08ee04f6f5e04bdf5e02ecfbe02e30a30a2e1336e106a6a0e011084f3100e0a111e03bf085f09a118fd1e118f100d0ca1d06a6a00e085f33d04f5f118f4dcf4bcf085f32ebf32eaf33118f118fba0ebb51ff3ebb51ffbbbb0a01df01df4f4f117f4dbf4bbf086f32e9f32e8f0e117f9a9a1d0ca1d0e0d106a6a00068f068f1e086f33117f117fbaba068f086f51ef3351cf051cf1086f086f0068f068f0e3030d5f013030a02e1336e106a6a0e01bbbb3101e300a010e3086f03300a9e10fafa2e1084f3314e32e2a112a12a2a13e2a313d0bef3deb084f4f3f0e084f114daf114b9f1eb0bef0bef1087f087f15311e312a3130a30a1e310a310110100106a6a33004e2a313087f3eb0e32a2a4b8f010e087f3317e3ae11eeb103110e314eeb3116f2b4b7f087f0e3ba300e300a3e3d33eb1e3115f2b4b6f3d33087f0e3ba304e300a3ce1b111b1e351bf1bb5e9a0eca11e3caca32efb161101ca4d9f0eca1fbacacfb462ffb3432f311e310a3130a30a1e310a310110100106a30ac1e32a2a4b5f086f33086f086f2e2a4e30a12b2b12b2b32efb14d8f114b4f1fb0d9f0d9ffb461ffb3431f3110a3130a30a1e310a314e9a1e3100e161e312b51df2b33114f10eeb3fb2e2b4b3f460f30a0a111e3131e051f1e3d0e303306a302e305df45ff330d3f3e31b,0x4e04e4b8e00e2a001caca104ee008ee2ce00e73e2001e102e133ae012e0d010e00a33109a0ac6e0caacac5e00d9f00ac0e043bf0e30a313308ee04f8f5e04bff5e0439fbe02e30a30a1e100e1de0d0100e0a110a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ (stop_d_7_5 ++ (stop_d_7_6 ++ (stop_d_7_7 ++ (stop_d_7_8 ++ (stop_d_7_9 ++ (stop_d_7_10 ++ (stop_d_7_11 ++ (stop_d_7_12 ++ stop_d_7_13)))))))))))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 (LevelN_append stop_l_7_11 (LevelN_append stop_l_7_12 stop_l_7_13)))))))))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1387 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 868 [0x621473cd0362147ea0362142808036214f1d7032c614668d036214782d362146082d3621478ad0362147d0d362146d0d036214799d0362147180356212808180352150d7189b0352140818f9035621418180356921408180356962141818035481471803548614081803621ec718ea0362140818036215c408035621a14080356213b40865d18036214086c03562140803562ac1408f803521a9703569214a9080354814a975803562142818f85803521408f9580352475803548147035621d870356214d8080a3803562408380356242808f838035214083803521450d08389b035247380354814738035486140838036214ec0838ea03624738ea036214083803625c471838035621418385835621408f0d035621408035621403d0838035d9214083803da621408098562147380985621408b0d035621408f80352189408035692894703548189470a70356240870356242808703562142818f8703521408f87035621418703521450d08f970356214187035291d47703548147703548614087036214ec08ea7036247703625c477036215c408187035621418735621894084b03562140803562145a08703562145a18097035614087970352140879703562141870349621408387356214083870356214180ab903621408b9036214280818b90362140838b903621408b970362140803621445d70336d6214703621b7d47,0x35486142808f803548147f903548147035486914729d036214703626ae147d5d362146d5d03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 694 4827 [0x330e8a027710e08a3be02e8221e02e8021e03e56e023e0101e90770d0822040e04e8301104e833d033116e87e3002e810138834a030e431e023373173323e300e30200e84334e021263309a3316331000e8c833d0373321073323e31532e8cde30e02ea3ea33dbdb2e8c1012db8011616168d711211b0edb80882c2f8c08c3318d01108140d0411b11890e8d880e16e980040042e810108d0440e01a099882bcf84e9800e82e3b2e8000e43e090e0d4e02e90e025e0193e00e20e05b5b880e099012bbf04e983e080e02000e80e03b3e07e9d91e020e01e208077100204077000e43b110e9d0e8d711571257723e8d8771151e274e8113e987785525722e81e715330e8d881a1a0e8d78221e93553e08021e02e85e0900554e0106e92e82e0153e02e85e022010807720e010204007722827719d113e31106e1088002e3103e2a445e32e171021121077e14114a7e3d3311ba0e3121e1d3e10021171121177e10eaea002e31e13e32e10e20e124e1212160e2126e10e418b2e30e17111e21171e11e212a1e101e10211020e1012000e2124e12e411a21ba310ad0a1e17111e21171e13eda1e10e2124e14a410e4115b2130a0a4e120e120e1212160e21210e217712213e7151e2192e1ce4108eeba1e2192e312a2a10e430fee22e14e41de250e2d22174e45e207ee90eee214e52e0779e42e00ceeba1e209110010e400fee21,0x1e8100db8022122015771771e900e200221e82d20202ddb2dbfdb2daf1edb1e2c82d5f02d3f7d71712c2c5112e2c11dd9e09bf92d22dbdb2cbf0edb4e2c1018a8a08082c5f2c0e02c12bef10088211d1010088071121559d92db0e08a300ea00330e1d0e1711771e120fdb7e10b119a9a2e17b017a7a4107a01aaaa31030a0a2e1811660e10440011db7109cbcb100880e13e00b11611d1e209ef2d2f1e72119f2a37b402330e8a0277102002a31101e22e1844113b102216eda9e105e111ff010e4102017721030a0a1002080770e02040077220e10e9d00266223e005eeda5e4008ee20e60d4d42c4f1e4020e721e981e0d0d0007ee3b0001ee11df70022caf200220e0202e1a2211df3eda002c8f82c7f2c6f000e20e3b08e1a077aa72bdf7002e11df4cba80e0dd2d200e200e284484472727722774e44eda27720020222e1a2e20330220e00e3b1e400e23e70e230a0a3000e11e72e11e1a02116771102e711cf1191049fd1e1d1e1db3e11e08b111e71195e14a011a1a411e030a0a1001e1a6e741e91e1a2e70e1070f12e1a0e726e90e1a415b72e91791e7d7e70e24e93e7d77110e211a1a1e7d1e71a1a4504ee742e11bf2e71e1a4e7257d1e7224e1a3e721e1b50e22c3f0e1a885b72c1f70e987e58e80e1283e7210e7877885580082e712507022e03302e24a881a1a880e01e9300d1e211afd1e7119f8a37b402,0x1a70ba300a2edf0a0e12e06e700110044005ee7d3e71e00e20011e124f010022d20115e01a72f4f7124f2b2b2e8f2b0e91225e01103e701000e109115e0d005b5b2e0110110101e100e17e08701e92ecf90e10200e5773e004ee702e123f2e704405e7d02ee71e01a55000e22e01a74e50757d0116a6a01e708a3119f233130a8a0e0770038a5e03e8026e026e0101e90770e20207e26e02025e02c9f27e06a03de08e33e017e0ea30200700700200ba0e3d300eaea01ee08332021e09a336e06a031e07002007002be0ae30032033e015e00e2ae0d00554e0101e5000e8082a2a802a2a0028e0153e023e02208055002f2f001e0c0e2b2e7f2b0084e07023e06a075e070e02000e5b0e0d03e2b7790770024e019e0d70200ba300a2e6f0a007be02ad2ad2a00ca2a1e0ca2a3e9b6a2ad0d059b9b0d050d00e58e9b2b7f9b3e0a0dada02b0a0bb0aca2abb2a076f0a9b9bd9bd9b9b000a0a0da002baf8e9b2b7f0e9bdada0a0a2b3e2ad2a2a3e06a02a5e0d00554e05e2b02a2a00da4e018e02ad2a09b05500d05500dada02baf4e00e23e02e5f0206a020e0770e078e08e32e22e01ce0221e07a202001e70023e32e20e0203ee01100ae1122f113e07a117e077010912a12e2d226e01e10d25a1e4001ee2774eda5e400e5a10dee2122ee04eda2e0ba7e00e75e23e0de201102e82d6f02d4f5112e8114e98004e810102e80,0x21162e102e4021100e12117710eda1190a0a130a2e107e27a202e2d21e013ee40eda2e2ba3e0a0030e4020e76e2004ee211d1008807112d92d00db03db2e0330e12e8a127e10b119a9a1e11e41e2030a0a6e10e400177210918a1003e21161101ee00e600e4005ee21e6303f602eeda2205ee603e22d8f2621e003ee42eda080080e4020e73e20e003ee26c01e2302f301f22001a4e4deda0e2008a8a3385e4229a0e2d0e2d61e25a8220e127f2e4d40e72277227722775e402eeda2e29221e74e2bc8e21eecbe20308a8a3385e40e26122e01e29a11e2602160205a12127f127f422d07732217710e27732217711e21231323200ee32e2002e2bc00e20eec221012e06a02a9e010125f2a2a902a2a3e011e0884e081e0223e070070e0125f022e0202001e2a2fff2a2a2e06a02a1e070e078e02b2bd7e2b02a2a002002f6f3e010025e02c2a4e0db0e0d6e01105e10b009a9a6e07a00aaaa0e0ba300a2f1f0a3e15a119e05010912a14e08110b1100e100214e06a13e01001eda119107e1d18e0200770e0ba300a2f0f0a0e12e019eedadddeda218e020e72eda2e9fda08822e4f2d10fee001ee078f4e029e0078f3eda02ee01a2e0aa2e03e078f2eff078f1e01a5e00e24e06a22e070e0700e21e04eda0770e22e00e25e01a22e02001e700200ba300a2eef0a0021e01e78e0110e01101e7001101007e11e08b001e70559e,0xe10e40201773e310e00e30e26a6a0773308a31133230a8a0e0770038a011d116119a9a2e1044071e13110dc13012cf10a0a130ace180e130af0e10444e08b11611801aaaa7109cbcb10031e209ef316f8a307133123119f119f82a002a2a327716c00d0007ee7b0001ee12bf3001e2002002caf2e7a226c0e20a23228a30bf8a1e02c8f3006e7a0730e6c3002e12bf3ba3008a8a320e30e20204d437a44732271e32320e32326e31e200e7a5e8a0030e00e400e21e73323e300d0e7113e7a4100ee7412af0e733130a17a4431e7d01ee7221210e7a110e22e17a4410e8b1e310b0b0e12103e34e1000b0e1d0e17a7ad7a17a7a41166e31e1d6e1044002e3100711d11d111e733171e533e7a220e12dc1e316e30220d5e70033d331e733d315003044003e3008338080e28033404001101608a1e821268a8a0e05e8d08a5115155171328078323e8118e94e8a03e8101de02023e08b2a2a000e2ad2a2a06a02a5e070020070027e09e2b02a2a4e8a2e010113e30e10e34e17a4418b2e30e123e17a44162e318b112110e0309f020e01e23e06a025e070e073e06eda0771e23e019e08202e21e02001e70020030a0a00e203303302e4001100e200e212e01e22e8422308f07711271227721710e20e74e42117e92772002e21e82e4d9e4100eeda2e2130a10e4307ee2162aa2e22e10e4120e72e3129a2e20e101e22e14111e01e,0xae700110100104401e78b8b2e70e12d0f10120e0221210e27705770577097700e404a07a771eba0e790e719e01e31001e30d01e9330171e1d3e10e8b5e0320f009c9c2e0110110101e100e17705020501a0090090404a0404a6e015eeba101001030a2e321310f021d1131f313f0e131f112faf112cff10171e03171130f9d93eaa793e4a1a1a6eba2e9aa7790e4a97312f7130f72f8f794e4ababa799e0ae700110100104406e71009be7310f7705770500e27700e404a01a771eba0e790e719e002eeba99003e3a2292e02f9f012ff12ff2e01a2201a0e3a09ae0110108e20011010010e403e2d220522050e201a1a6e401a8e3a22090e2311f22102212f9f020e02cef9de3a0e290e211e57e0ceaa0011010010882e33e5112cdf10171e031719e5040404a08eba550955020e530cf2e5cccc451e802eeba58556e3ad58dd82ccf8cccc51e421a0e21a1e3a21e55e46e288e3a585581e43e230ef0e250e22f7f51e22ccf803ee3a20b51e2dd1e21a1e21a56e45e21a5e3a3e21e141151541ae74511515511e1a2e70e151157713e1a7e730cf7715121ae1a15b771eba0e790e718a8a232020e316030318f130aaf0aaf6a33317f03733170e31531312df312df33dae32332f6f2cbf2e12df1012322880e305e3006be419eda2e2130a10e4307ee211a27a2e10e4120e72e3129a0e1211336e16119a9a2e17b017a7a44e36,0x5e02021e033d0e332ef336e032af031e06a3070020070027e032e0d3300ba8e3020233d3d3002d3f2e03006c00d0040043e0aaae7a5eba0e0a00304407a0eaa322032202002d2f2e7a0eaa0e20a23222ad2a1e0329f3005e7adeba3002e7a30dee06eba7e00eaa3e027e06eba04ee0cebadba1e01a00e21e0d0d0e02ad2ad2a000e21e040040044004400aa5e1aaaaa3e1a1eaa3e1a04eeba804401a0eaa722316f202202081e06e1a6eba1e57e00aeeba01eaa5315f0e52e10170e0771714e507704a0404550aeba550d12024e8b0e50201a050776e0404a0499004eeaa007ee95e121d129900170e0771719e004eeba006e3a7e8b3e01a0e21a1e3aae00e21108e20011010010e401e28b8b314f8b21e8b00e2100e3a2d1f02ee3a150e201a1a0e20d90e20d56e44e211a5e3a2e219e0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 859 [0x291d4770362191d40802d70362140839703614770348614770348621408187036214087036214a908736218947703628947703621894084b03621470362145a770362145a0858703624709036146097036147097036214087036db1477903214679036214779703214779703621408387362147387036214080a5903621408590362142808f85903621408f9590362140859036962140818590362140859583621473859036214085973621475970362140803621463d70b1d362147036212ed470aba03621408ba0362142808f8ba03621408f9ba03621408ba036962140818ba0362140858ba36214738ba03621408ba7362147ba7036214080362146ed7dbd036214703621c2e470357dd62140807d0356214080a0356212808fb03521428080353a21470353a21428080353a621408ab03621428080805621470805621428082935621472935621428082903562142818783562147783562142808780356214087803562142818f803521287f80352f2d1408f803521e3d408f8035621280803562f2d1408035621e3d408035218b60352148b708a521460af903562408f90356242808f8f903521408d7d0356214080356214c7d0808a562147f908a5621408035692428703521452d70a0356962408035696242808f80356921408a4d035621408035621452d08f903569214080a0354814703548142870a0354861408,0xc9703621408f8703621408703621450d089b7036247f97036214087036]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 819 5399 [0x32cf0ba059b9bbaba05baba00e57e9b0eba1e0a01eba02b0a0bb0a2e133f0a9b1eba9b9b000a0a0da002d9f7e9bbaba0e9bdada0a0a2b3e0ba2a2a2e06a02a5e0ba00554e05e2b02a2a0da3e02a8e02a337f2a09b001eba055000eda2d9fdada0886e0122f5a10081102e8070077e03ecadd8eca1008800e5a1e3021021112cf318f0e12cf00881e01e2c0112cf3030a0a18810021008108001e800417e0730071be06eca0e9a1010010881e32e02160e9a0e12cf11003e8c0112cf3030a0a101100e83332bf030831e03112e80e15315e30e01e8101330221220100e23373172e32233232021e3339f3312cf12cf332c2c83332af00e2a33080e0733171e3112e2c0e1531dbe32320e32a0e01e2c100e1d110b119a9a2e10441172e1311aaaa1e2a112a12a2aae180e1d0e10444e00b1181101aaaa710912a2e18301104e833329f033116e86e33e810138830441e023373173323e30220e30200e84334e0212ea3309a3312cf12cf331000e8c833328f0373321073323e31532e8cde31e02ea3ea32a2e8c1013e00e25e0900554e0101e509e9025e0153e023e0222e07e9d9001220dee0de132f7e02d6f5e06c0030a0a305ee00e132f0e0ba0e020e02c8f0dee0aa4e01a00ee0d00bee07df00d022e0d0d00317f5e02d5f5e06c0030a0a3ae032bf03836e032e04e3002d4f2e036e0220033329f32e020070070023e30203,0xe0d9a134f2e9a31001030a1e30d9a22e9a112fff112dbf10fafa012df010b3030a0a15a5aaa1020818ce9a301e134f3100e16119a9a110b11aaaa3e1047e2a1130a8e10e9a1108111e0880011122f2a10912a2e10b0e021e09a9a00ee01100ae181101e9a114e051e2a12a11e02a2a232020e31340f030339f130aaf0aaffa3332ef03733170e31531312df312df33d9e32320e2a2daf2e12df1012322880e305e3038338080e280334043e2a33ff2a2a1e82120b2a2a0e05e832df02a5115155171328078323e8118e92e8a03e8101de02023e00b2a2a000e2a338f2a2a06a02a5e070020070027e09e2b02a2a4e8a2e01000e5a81e127f1e804eeba449277229a2122f5a2fdf0e5a81e4ec4eba29de5a080ce127f2e010eeba1e9a19010010441e3221611e029a9a12122f122f05a2fcf0e5a10120ec0eaa0e212107ee05e606a6a00baba05e62e9b0ba133fba075f075fbbbbd2e06a039e06e33e031e0834e081e0223e070071e3022e0202001e3340f332e06a031e070e078e033dae302020e33e030025e05a34e0db0e0d7e0baba0a00e20050b009a9a8e03eba300a33df0a001220e2ad2a2a8e04eba2a94e08010b2a2a9e06a03de08e33e017e0ea30200700700200ba0e3d300eaea00e202ee08332021e09a336e06a031e07002007002be0ae30032033e01be0babadbaba2a0baba2a0e02a337f2a0e9b6ababa6a2a,0x2e01e57e00e5300355f01e135f5e3352f00ea3002e2f2e06e2a0eea33332f01e322002043004e3532eea337332307332de33e04eea3eaea9e031e00e39a331e02e3003354f3300ba1e37073334df3348f3002e1f0027e0d009c9c1e07e30330e019e0081f081f345f081f343f3e081f0ca360341f0e033cfca33af2a2e5cfa6a3336f0331f02e081f050323f00e58e5c2b9f5c3081f319f0e081f0306f300f002e0f2dcf8e5c2b9f0e5c02e3000a00a30d3bb3d3bb35c5cd5cd5c5c330a30a9e0d331e033d3309a336e033bf0306a031e0d001e505c5cbe033353f3351f3334cf3347f3002dff2e0100ba8e3be0344f9a4e208e2335f00e72277227722775e42e23e0a0030e402e21e701ee206ce21a4e29e021e00e39a331e02e30e07002007002be033d3300da4e30ea0346f032def5e0310e0211d10016a0711dadda33346f3002def010ea03db3e031be09a39a0e30e02a2a1eea3334f0330f02edb050322f00e58eea2b8fea306ee0bafeaea01edb305f0edbd1eea1e01eeadead0eea030a0a39e031e00e39a331e02e30e0d001e50eaeabe010d01e0baf4e3023346f30edb0ea2e0330e011010011eea6a333f032ff51151552eea116e0bafea0330305f00db6eea2b8f31ea0130a0a3033220024aead1eea1e00eea73173d20130a0a300d00ea10016a0d11ead0bafd0e300db010230edb0ea003300b0b6e09a72e9a6,0x30a0a2e102100e3a2e14e40e144e1217a413146e10e40e00e3a2e15114e7a110e02000e3a04022e023e040e042e05b0e404048e0101e3ad3a001a10442001a001e4005000e101e40e102e40e02e3a141e10e413e01a1a3e140e140e12180e4115101e1a144142e12e3a4e14e40e144e1217a413146e14a010e411e00e3a1005114e7a111e006ee40011010016e40e0500501ee4101a03ee41000e4010112e013e040e042e05b0e404114e04a00440e01a401e3ad3a001a101a001e40050e0d0d8e0110410400e1a0e3b05e137f06e3a0e104413b2e1a41e00e4b150e050405052e3b0884404041501a1a41e13e3a0e1041104113b5e4144e14a010e411e00e3a4e140e140e12180e41410e4115101e1a1447a051e4092e01aee3a1e41900110100115ee411e008ee40011010010bee4150e4d4401a8e402125e97e41be51fee3a1e40911001de40201a444e5be418e06a03de083ae03070020070023e30ba33d3e31e0321e03ae06a02ade010136f2a2a902a2a7e01be0880200700700200ba300ad0a0338e03e803de08e31e082e010023e01e84e3003ae020076e0356f3300ba1e3233349f3002e3f03ea330e05a5a3305a035e06a6a05e3de0835a300231e082a1eea43001e12cf0e00e54eea073500aad73001e135f0e0a003030a0bb393bb391e300330307f002ddf0eea2e02eea0312cf3030a0a39e023308336e05a03,0x9f0e0368f00552e09c33030a0a0ea08ad117b40e201e3a0e4372f42210051121557e3a3e8a00378f2e44a01001e3a04e7a210acf22a2013e022000e3a00e20e028e07e3a222e01e40e04a00201e3ad3a001a203e2005001a00200dd113b4201e20dd0220e3b1e40e03e3a1e2842213e01a1a8251121550e12e1a10e25b5b2a4e3a0e28ad111b4e3a0e20436df42210051121557e3a3e8a0036cf2e44a010e01e3a000acf8a8a1e0038f038f441e038f06ee3a080080e406e201a4e4ae255e2051e4ce201a0e23e03e3a0220e018e07e3a222e01e40e04a001a201e3ad3a001a201a0e0d0d003b3b1a1a1e3b1a1a002d20220200e1a0e3b05e13df06e3a08d00e23b3e1a41e00e13df850e05005051e3b1a1a6e3bd3b3bdd111b4e3a2d200e201e413b3b5e3a0dd0220e3b1e41e01e3a0051121557e3a0e25bd0e205090509013cf00d0004ee7a1218b020121010017a7a0e4a09e13bf1010010442e30e7a1215021123e10120e022121990d3e0992e1a00110210200e1a0e4a001ee95990d0501e4a1a94e1a05b00e27e91e102102110120e02212121500e1a19e50003ee4a0e5202550201a522e55b5b0e4a0ae13af0e506e3a55201a523e51a5523e54420e02e3a2e01139f011361f110e019e088030a0a117e01010102e15004004009be0211d10019c0d0138f003a03a0141e1d3e1360f110e01004005004004a9e0eaea0,0xa0e140f95e4adae4a991bd0e1b111b0e9dde9092f0e1092f12e9d10e80e91092f0e9d3e9398f38df7e9383f918111b1e8d83b838bf3b1e913b3b83b10e1a88d8111b0e81443b883b3e90040040e3b883b010e08d0441e1a49901001e980051154e8223b1e91a1a2025100e4991d111e1a88414111b0e9440e1a44d401ee9091f0e1091f12e9412e1a18844141091f0e9d9914414a1a985b5b6e915b910d0d7e05e08ef990e5b00dd0399f90d090e5b00e08ef91e05b003a5f00e5b00d00e08efd08ef991e5b00d0d8e02ddd200d92200d020994e5b2d0d002ee08ef29902d200220e020904421e00e3a2950d0d0500e5b0502204e5b4404a4ad06e08efd08efd08ef1e91a200500990d3e09e901088000e100910e0d0e088000e9100e9d0e9d991d00e915b5b8e914e0900393f0e0d00d00e9d9080099001a1a5b99d01109120d0210d8d8d0d3e90020023e09d00e2d095b5b43e90e051150e950e23b3b1a4d4d3bd1e9d9d98205101e58e011090e5010d88d00cee98002e915e503b1e5084e501a1a50e122dd150e109115110881e00e91e10211d015b5b410e01e92e12113b4418811e9d9116e037af139f0e0374f036ff015e0900552e0139f33030a0a082e04a00441e020378f13ff13ff03a02236cf20090050028e04a0044e0200d37cf00379f9c0d05e13ef20200d0d376f0e0373f036ef011e0d0020050020050e036,0x1a1a4be11df3e3a05ff23ddf205ff05ff22386f384f3d9f221e1a4423b2e3a05ff05ff3d2f4c3ccf3c8f6c4c0e23a4f3a3f390f38ff4a3b38bf3b441c43b4f43b3b2e11df4c3a3a078f386f384fdd43b43b43b43b0e21a2e41150e450e41ae3a4490020023b0e423b445e1a0103d1f3cbf0220e3b3e40e3b0e00e3b4e1a011e3a0011d112111bdd1b111b5e136df1119f10b0e13caf2e13c0f7b17a7a4113b0f3a2f130a0a2e190e1d0e13b441096fd1e4b14e5110b1192e11e22e103ee3a51e1db1e10e212153e1443bff410e4113aff210e3a106ee5003b0e50e94e5001a0e50e914d42d003ee91e5d56e94002e93a3ad10ee3a6e42e20e156e44e22e1d4d43baf1e413aef239bf20e91558e14e417e212211551e100e211511012000e2122e1d1e13bef010e410e01e9102e90e511515511e315313d83dd6e9882e350e151e1836cf8810e80e91db1e914a4a98411a41e9dd6e9151e915121519119119141b4a1414a1b51151551233a1f12edbd0edb315313d8c3dd9e141f3315510a30a2e31e515edbd1edb2e136bf8c8c10e8c30a0a1e1211db10e91e14111b2111b11b11bdd5e950e1dbdb1e1db3e1371f18150e11e91e13b9f3b6f18c3b3f8c9939af38ef1e90e11e47e21e91e42e20e1095f3e41e26e91e41399f22e91292e2dd8e23e91e211a1a21092f9d092f092fdd092f9dd98e140f9092fdd092f9383fd90e1,0x5514414483b8500455043b01b80e00e50444a881a1a880e01e983e52e82258585152025100e411d0e1211223e8f3e3f1e120fdb5e1372f1119f10b0e13cef2e13c4f7b17a7a4113a9f3a8f130a0a2e190e1d0e13b441510e120f15111a1a0e15113a1f110b1192e11e22e11a1e4d44220e18e3a2d1f1e1db1e10e2121d3e1443c3f410e4113a7f210e3a0e11e47e21e91e42e20e1099f3e41e26e91e413a6f22e91292e2dd7e23e9222cef2211a1a215512293e7f3e2f9500255022e00e500e23c2f095b5b490e02e93e50e23b4453e9d90e52025101e3ad0fee3a6e45e2542ccf5e44e21e1b5d4d43bbf2e43a5f2393f21e9ae51a1e4d3e43e210e25e90080e2500e23e0330d29223c1f091e40e01e9300dd6e3a20020222e0330220e3b1e41e00e3a3005112155111df4e3a28225bd2060fd8dd82d2060f22d2286e143f2e3a060f23def2060f060f22387f385f3daf22882e3a060f060f3d3f83cdf3c9f144f80e25b5b392f391f3e143f3a85b387f385f5e1a8411df01ee1a3bdf3b8f1a84405ffd4cdd4c2d205ff22d224c43b43b443b443b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 847 [0x621408180361921408180362150d7189b0362140818f903621408180362191d4081803696214081802d036214081839036147180348614718034862140803621a1471803621a1408f0d1803621408036213b4718036213b4084b18036214081803681d214086ad180362140803fc621471803fc6214086c03621476c036214a9080362ac1470362ac14a908c9036214a90803619214a908f803621a97f9036214a90803696214a9083903614a970348614a971803621a975803621428085b5803621408c95803621408f85803621408f958036247f9580362140858036962473958036147580348614718580362140858017d36217e7d036214703621d86036214d875803621d8758036214d8080a3803624738036242875b3803621408380361921408f838036214083803621450d08389b036247389b0362140838036291d473803696214083802d036214083839036147380348614738034862140818380362140838036214a90838583621473858036247385803621408f0d036214703621403d73803684d2140803d9214603d9621473803d921473803d9621408098621463809862147b0d036214703621455d75b0362189408036192189408f80362189408f903628947036962894703696218940839036189470348618947180362189408583621894738036289470a7036247703624287703621428085b703621408,0xf903486214080348696214080362146be724e036214703621fae47180362128718c903]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 1019 4941 [0x5113d7f10120e0221219e500e404a5500e207a10e146f55095500e207a3e52e019ee3ad3a3a1e20ba292011010010e401e2bc08ee217e08e40011006e11e0d002002004a5e04e3a1e102ee05b3e07e425e90e10092e10e020e125e122122105e2511226e100e1122f111e2117a3e10e40e00e3a1001e512ee3a5e4005ee21e01a552e22e024e50254e4d5e405ee21e1d4d1e41553e3a6e40e21e9100ee21192e28e14e4111e52211503e21e1d112e4009e910e20e19113e00e510e2d0e2144f2e2a25b12ee3ace43daf0fee43e2d2206c2e02078f26ee3a5e408e23d9fbe20e125e12217e2511229e1200e1bc3e10e41e00e3a1be57e42e004ee200110100110010e405e2101a2255ce215510ee3a5e4004ee211e01a552e0d24e5020e511551153eef3ebf883e6f3e1f9e950e151374f36ff88361f10e80e915ae93b2f3abf2e91551db95515152123e9515121d251151210b3e912c55d51152d121ddb3faf0edb53edf3eaf2c2c3e5f3e0fdd03ee09bf9dd211211edb3dff2edb1373f36ef2c2c360f10e2c0e09bf1bcd1519115913bcf3b7f2c3b5f2c93b1f3aaf39cf394f0e91553e11e9114113b1551211d1515513e9f3e4fd13e9511551d1e1db1e150e151e11e0bc110911551e13c5f019c9cea10e01e93e1411441a3bdb11049f3e13b011004e14a011a1a411e030a0a6e151d2210e145f1d0e1d0e19114a11d11910,0x83e5993d8f9511cee3add00ee3a1e22e11e3a43df3a431f1e3a417f3a0e923d6f2d2e10e413e21551e10211911012000e212150e1d1e11e422101e94e12e418211e941cf91e13d4f11ae011010010dfa3d01e149f101001030a2e35e10fafa1e030a0a12e504a04040e5dd533e149fd149f0e50dbdb00ee500404a041e5d0e52e020434f121e5d0e5010010dfa3d02e148f55001101001030a2e3209121e5d0e52e10fafa1e030a0a1de0405b05b5b20147f00fafa00400100120e04e50e05004003b3b01e147f416f147f003b3b55d5d551a1a851e858d8438f81a1a3e85e09cf581a881e0c85dd5d8540bf53e1a851a1a80e09cf0c5d5d551a1a451e852ad2ad255d82255d5227e1ad1ad452ad2ad2a550e2ce1a80dee09cf2a982d258225227e1a822551a1a81e3a01ee5430f0e52e802e09cf0e501088082a2a82e5d1e510881e00e51e4b15e540bf5503b00e85507e09cf415f09cf0e5081e50110d12550210d82a8d02a01100e21e5104404e2b2a2a952553e04e50e23b44509cf0e2b414f2b55882e59bd9b59b55d5dd5d55ddd9b9bdd5dd5077f55077fd9b9bdd0e077f5dd5d55382f375f9b9b362f0e9b077fd077f077f01ee5d0e5010d9b2ad00110077f0e50109b9b2e2b2e5d1e5109b9b1e00e4b17e50d00e9b0e5dd55077f077f55382f3e57e020121e500411f1440df4240cf01e146f1010010442e321121e,0xb0e1446f2e17b442a43af2a1ba310a42bf0a3e1d11550e10440e0912a1000e511434f110b1151e101e22e15b4411d10e01103e3a1191505e101d3e12e41439f211e3a42af3a1e11cee3addde3a222f9f222e11e3a438f3a430f1e3a41af3a0e92410f2d2e10e4104e21551e19110e050e1d2e1d015b5b41001e9103e12e418211e9429f91e140ef10e50fee3a5e405e22f7fbe21e01a552e0437f24e502525e2a0e10211044005e91e13e0553e12113b4418812111e9428f91e1006e3a0e29e0078f4e3a05b28e01a201e3a427f3a00201a0e2ad2ad3e2a22a2a22a2a5e14bf2a2e3a2455f22a452f1e2387f385f5b5b2e3a5e5b2a4078f5b1e3a2e4144f2a44cf2a445f2a144f2a0e21a1a42ff2a3e14bf426f14bf419f2b3a3a1a387f385f3e5b42a2ad2ad1e2a2022022a2a1e04004005b5b4be078f3a3a04402454f20451f0e20386f384f006e3a6c044bf0444f06c0222a436f435f42ef2a4a00e404a03e078f425f078f418f2b3a011df386f384f7e02005b44021e040e040e08e3a4044002004421e0124e04a001e4004a001a401a001e4005001e3a424f3a004011d112115dd51155e1fafa000b0e1443f2e17b44143ff432f114af310a41ef0a3e1d11550e10440e01e4b10e5119110b1151e101e22e1ce3a119158e1200db3e12e4143ef211e3a41df3a0e102ee50e914d42d007ee910e4055e912e50220038f1e5,0xe299be2471f469f01ee211a5e91e28a8a8d800ee3a85e20a4f2452fae2144f144f1e2470f468f1e21ace3a0fee4228a8a4cd8a0dee3a6e41e20a3f4451fbe42e26c6c1e246ff467f1e211df06ee3a3e2114e3a3e11e21210b0e1466f1e19e3a6e10e410a2f210e3a11e5110e419e215511e41e21e11e41e2151558e46e20e15194e45e25e922114efbc1e22e14e41de21e315510e432e20e1500ee2114efbc0e94e45e25e92e21bc946df94d4d4d492d2d2dd2d94d44d40e14ef1e93e3a229d2466f2bcbc2450f44df23c7f91e4ecec0e3a2922151912ebc191d191444a1414a8a44d14bcbc51541227a1218b322d12bcbc31d52d14d44d4ae14ef1931553a3a442e3bcbc217a13e521d121ebc1144ff113c6f12121ecec22122e14e41de24e911e42e20e1bc198e44e21bcbc993c7f94e45e25e92e28e15e49e25e920e1551221e1bc0e11e21211ebc12e2113c6f11e41e21e90e12e0110045affa2a458f06e125f2a2a90e100fafa1e00e125f17e5442f43cf4e5991e53e021201125f125f5501026e56e023e5463f0e500459ffa2a457f0d58e14df100fafa2e2b524e5456f0e500fafa1e00e14df10b03ee5441f43bf4e50db511e00e105b001103e1000b0e0447f2e04a001a1a0e01a1a014cf300a42df0a0e17efa22090fa1e105004a00d005ce01105b005b23e95e1ae04008801e942cf90e102a2ad7e2a51153e1000,0x501a10e25502e150f5501a10e2551483f111e22e101ee3a155e10093e13e41e215131e18edb1511e41151541414a849912115215221215b9221a14486f44484f409ee950e1512112110e51211a121218822121e11e21e153e110ee3a152e17e42e54e416e3a4491e402e4d45210215e544114e3a31224e141101144d1121021193e10e4102ee3a5e1d14e3ad17ee3a10e4304ee211a2aa2e22e10e410b0b1e310b0b4e250222e53342206e214e3a51e200e200db251e215e53e4111e3ad3a530e21e11e22e11e43e2111e25111e2111a3e12e41216e3a3e17e27a2d2e2d28a338a10ee3a37e2144f144f12ee432e26c2d2e2d28a338a25ee3a5e433e26c6c00ee3ad15ee3a10e4304ee211a27a2e10e4114ff214ff1e310b0b6e1411038f211d155147af479fd13e95121e1d1e153e11e0db1150e146df11dbdb110eaea05101e910044112e3a4e1038f0110e00b0e146cf1e19e3a6e1414e3a1d11220e12114a11d113e411e40e00e4038f0e40e01e5476f5455401a0e491e401e943e544111e48585122025101a451122112e3a122e11e21210b0e146bf1e19e3a6e10e41210e3a15113e2117a1151103ee3a51e45e2501ee3a473f46af02ee3a224e51e4991e3ad3a53e2523f2f2d21e51e41e2910e21e90e502e22e01e5472f52551e40552103e923e53e43e9d9552e25103eff251e47e21e10e41200ee9120e10a5f3e41,0x3f492f48ef34a8a1e44a32e12bf33a31e6cd4338a47b47b0e27a4e410e451541ae3a44302201e4002121224a8f003d1f4a08a3e44a030e04a08a4e7a011e3a002ebc90e5912114efbc3e9151151551414a8499151159d3e9d92998a8ad88dd07ee950e1519453f0e91210b10e58a8a8810e80e90e1d110b0e1466f3e11b49e8a1130a9e8a0e14a6f0e191150e8a8810a2f8a1918a150e13e31e1000e1d1150e10fafa002e30e1443f1e17b443d3114af0e3d311db119100ee52e04550404a3e011022e5d0e500d10dfa2ad04e153f1e509110010fafa2e2b0e102550200b0e5113dcf1018a0e08a8a18a10b0e122e1d2e15417e8a511558e100e1911551149ef11018a000e8a18a1e13e30e10e30e190e1d1149af881096f2e315113caf1e1d7b17a7a433d2e311e5118ad111b7a4115155116e8a152f152f0a30ade8a00d7a4144a010e40e0152f152f8a3a0013e34e104e14a017a7a4102e310043e17a3d2e31151f114118b00d7e03e8bd8b2200d21e0dd2e0acffafa2d0d01e201a8b8b050905050904a00e404a007ee0a7f38b0ba8b98bd8b0a7f390020322002043dbf4421e01a0207a30503a3a238a38b021d12010010dfa33d030e27a7a0e315313438a4e314af33d0e30221e07a0250120e8a0030442e30e0ce5489f0e502102014487f42485f02e150f0e506e3a5483f0e502102110120e0221214e502204a00e45,0xf534b5f134b3f0aaf34b0f4adfdd3e15af315510a30a2e3d21121d11456f113dff1376f0aaf0aaf10e12df30a0a114ef46df466f11219194a7f1149ff19149bf0aaf0aaf114ff498f14ff31e15af312e51441447a7b5049f2e1b7a001e54411d22530a0a31221441e54a01b1e7a1e00e159f92e5d51d58a503e140b0e1d2e151417a7b2d21158f1130a3e1d11d0e104e10440911d11d119110e00e157f100d14ee3a10e431e2314f00ee211a27a2e10e41497f2490f1e310b0b0e12113e32e10e210b0e1d1e14d417a7a44e31311f5e10e43496f2e30e1d1155d552212554b2f4aff5049f0a5022022000b0e5d0e5227b4451114af350ad0a531221224acf58a2e50441e00e156f92e59514abf58a5010e2124e57a1e4d443e216e30e2030ef1e20033d3350030e4003e30011d1121e124b1f4aef0b0e1d2e17b4415112cf10a0a130a4e1119f4e190e14a2f0e13b441495f494f19115114a3f119110e155f0e18a30e43e31e20e0311215516c43e327a2e8a0030e4003e3000acf33144f8a3d38a2332332d2d1e154f0e0a30a2e3144f0e2144f144f8a2455f23def7a7a0e3a236e7a46c7a1e3a2e4228a4aaf8a44cf34a1f8a3d3f30acf0acf48ff32e154f33a3144f144f8a3e7a436c8a3d38a2332334d4d443438a47b47b7a7a4be12bf0e3a4436c0e26c6c8a2454f23ddf7a7a4e3a23228a4a9f8a44bf34a0f8a3d2f349,0x8e020e05b44021e040e040e08e3a404407e424e04a001e4004a00401a001e4005001e3ad3a001e4dd43b42a42a43b00200221a0e420dd0224a02a3e40e3b0041150e450e414e45501e1a1be3a44900ee47a051e4092e03e40aa1e42e4a0eee3a1e41900110100115ee415e09904ee40011010010bee4150e4d4401a40aa8e402125e97e41be58e40aa444e50eee3a1e4092e58e40cc1e40201a05ee40b0b10aaf11d155123123314ba]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 829 [0x29036214729036214280878362146783621428778036214778036214280803623ae147036218ae4703e1e6214724d036214704cd3621470362140be70379e62147f6d036214706cd3621470361921428080362145ad76fd036214785d036214703622ad147f803621287f8c903621408f803619214080362f2d147f80362f2d1408d7df80362140803621e3d47f803621e3d408a4df803621408f8036703f214081cef8036214083fd036214703627ae147036e8d146c903621450d080361921450d089b03621428085b9b03621408c99b03621408036218b60362148b70367d61460af9036247f9036242875bf903621408f90361921408f8f903621408f99b032147d7d0362147036214c7d7f9036d9e2140808a62146f908a62147f90f5d362140883e03621475b0362191d40803652e146036192191d4080a0369624703696242870369621428085b0369621408c90369621408f8036962140803692191d47a4d036214703621452d70369621452d084ee0369621408f903692147f90369621408036989e6214080a02d0362140802d0362142808036214d2e703612e214703621913f470a390361473903614287f839036147f93903614739036961470a034861470348614287f803486147f903486147034869614703486146be724e03486147034861fae470348a8d61470a0348621408034862142808f80348621408,0x33a62147033a62142808080621460806214287293621462936214287]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 1235 5630 [0x4e6cd0e6c0aad234ecf023ddd36c4f1f0e6c2a2a4edf2a2a4e7f2a404a0404a6e00e9cdd07ee07df33030a0dd2d44bf020dddd6c4b0f0e6c0479f457f003e5f3e4f2e9c4ddf030a0a36c2a2ad2a2aaa0e26c6c2eaa443432a42a47b7a7a9eba0eaa0e3a443223222a22a23e3f7a7a4e3a23222ad2a4ecf2ad2a4e6f36c6c34a2a1e44a32eba33a36c2a220e6c30d0d006eaa4e4faa1e04004005b5b9eba0eaa3a3a044024aff20220203e2f006e3a6c0d0d06c01eaa4e4faa4a00e404a03ebadbadba3a011df3e2f1e2078f2a2ad2ad2a2a0eaa20adf0eaa4e4faaaa226c2ad2ad2a6c2a1eaadaa43b42a442a443b1a1a0e44a2a443b3b04eeba2a3e3a24aef22a222a224c1a1a0e2078f2a2211df4c5e3a4a4a4d1e40d2e005ee41e4a09ee3a16ee431e07e42e4a01ee3a0dee46c0e4d4404a01ee3aae4d4406c2e04a4a0aee41e4a05ee3aae4d1e40201c05ee48add8a7e2d0e26c0e2d0e2d23e4a441e4a1e41a0aee3a2e45e21a8e43e2ae04d1f00e139f037e0803e132f030a003e1f0139f139f02e139f2e04a004004004a0e0204cff500400400900132f132f03a0203d1f5e04004a004004a7e040200d0d4d4f004d0f00e9c034005004004a9e0ea0d0be07df030a040200d0d4adf003e0f09c9c02e9c06cd4332a42a47b022027a4e410e451541ae3a4433e400212122d004cff4a02a3e44a03005054e7a011e3a1e4,0x550e06c03e30eaea02205090509015df00d00ae7a2e013eeba1010010442e30e7a1215021123e10120e022121990d006e1a05990d0502204e1a0ceaa0215020cee90e10210211012021500e1a100221219e50003ee4a014eeba0e506e3a55202550201a522e54420e02e3a0e144f51af144f144f3e2a50cf2a3506f81e382a2a2e32a332a845af2a2a3ebf1e830a0a31e139f32e86c6e139f8144f51af0e144f8d32323504f32e15cf33a3d2a2322a3d3f32e139f84351af4e144fd0e144f2a2350af323d3144f50ff0e144f2a2a50bf2a2a505f2addbe15bf0e0a2a2a2e3dd2d44cf323dddd144f4b3f0e144f2a47af459f2a2a3eaf3e9f0eea30a0a3ae9c2a2aea6c6e9cea144f2a2ad2a2aaa0e2144f144f03eeba3223222a22a23e8f7a7a0e3a234e7a2a2a4aa7a1e3a2e4222ad2a50af2ad2a504f3144f144f3eba33a3144f2a8e7a2a432ad2ad2a2a6eba502fdeba3a24b2f22a222a223e7f5b5b2e3a5e5b2a4aa5b1e3a2e4144f2ad2ad2a144f2a1eba502f4ebadbadba3a3a1a3e7f9e5b42a2ad2ad2a83eaa502faaaa22144f2ad2ad2a144f81ebad03eeba2a3a824b1f22a222a220e80e25b2a0e1a81e3a5e1a84aaae1a2e40e6c4fff6c6c3e2a4eef2a2a4e8f2a5e00e139f9e132f33030a003304c458f003e6f4c2e139f4def030a0a36c4fff0e6c0d023234e6f34a040404a02e132f03a3d023203d2f34fff,0x12a10e5dd8e07ff0e0a30a1e31e91dd21121d112cf4b5f0e12cf1379f2c2c10e2c1511db130a0a3e11e9114113b15511e2a15153e2a122f110911551e1012a001d1ce91d1e1526f5e105e140e10031a3b3e10440e012cf10a0a130a2e108e151d2219114a11d119100e15ff2e155145e2a0e50441a1a41490103e98443b80e04e52e822540e85851220e1d0e121e11eaa0b0e2a52af3e2a4410e2a112a12a2a2e1aa4e190e2ad1e2a4413e5110b11911912a2e10cee5d50bee91e108822102110121e027e90e511515511e315313504f834e6f4cff6e9882e34e18378f8810e80e9112cf1e914a841499156e91512122e91512151911911918c8c4a1414ad511515510e512e12cfd0e12cf315313503f8c34e5f4cef9e15ef3315510a30a2e38bd215121dbddb112cf4b4f0e12cf2e1377f8c8c10e8c30a0a1e121112cf10e91e14113b9e2a50e11e92e2a12a159e91d1e1d3e182e1ae2a0441a41490103e98443b81e04851154e82250e41e91222e53e00fee91e1090e5110880e0552e913e52e01a1a7e501a1e501109125020502f8aa84e4f0aa0e500e20448e9221e04e50e23b4451e9d9551222e11e21e120e11e2121522e12e411e517e9120e1882e20e11a11001e302e303eef3e0900550e06c03e30885e06e302032009005002be021e3d3e300e3d33003a3e320233d3d3003edf00d0020050020050e051ff0e051ef,0xa2e50440e0baba2a9002e59510b2a2a501ae0110100104400e10210211012005ee910e0de501200e952cf955ae01101001050affa34ecf01e162f101001030a2e35e10fafa1e030a0a12e504a040455012cf533e162fd162f0e50dbdb51201a202ee500404a041e5d0e52e0209121e5d0e5010010509ffa34ebf02e161f55001101001030a2e3209121e54b9f0e52e10fafa1e030a0a1ce04005b05b5b20160f00fafa0405b5b20e04e50e05004003b01e160f53cf160f003b442e59bd9b59b55dbadba5ba5ba525fba508f9bba4eaf4d2f5dd5133f5babad9b9bdd0e133f54b8f488f547bf553f4f37bf9b9b363f0e9bdddd02ee5ba2e50507f9b2a4e9f00e50133f2e509b9b2e2b1e547df2e509b9b1e02b1bd2b7e50d00e9b0e5525f55baba553f4f0e553bf2e522550e3a0e5200e21e5442001e3a2900200e22e03e53e41a251e3ad3a551a2527e57e005eeba1010010442e321121e5113f3f10120e0221219e500e404a08eba55095500e207a17e01a1e04a00110e06e3cc3e41e0d002002004a4e05e3042201e55e4a02eeba556e3a24b7f252523f0f3e4a2e3a3e01a1e04a7e05b3e0110e02e425e9083e420e051152e3506f834e8f4d1f51e9151e81500ee92e137af8810e8154e9112cf955151532125315121aa5e93112121e912c55d51152312112cf12cf52ef0e12cf33505f2c34e7f4d0f122fd151911592a2a,0xa409ee91e12112112151211a1212188221211e6c5e4a04eeba6e3a1e6c2461f23f8f3e4a2e3a42e51a1e44a2e411e401e3a44905e4d45210215e544114e3a31224e11a44114a101144d1121021193e10e4100110be3a105e106e1411166f3e302e3d11e90e3121e1d3e10012cf1150e1554f1112cf12cf11552f019c9cea4e310e0441103e32e1000b0e1553f2e14a011a1a44e3105e145e32e12114a11d113e4106e4001e5555f545544a441a1a44001e940e01e544111e4358312211a45122f9554f94d4d4d4902eeba1e93e3a22924bdf2122f245ff45cf23f6f91e4ecec0e3a2922151912e122f191d191444a1414a2a44d14122f122f5154118eeba1931553a3a442e3217a12151214bdf12122f122f1145ef113f5f12121ecec22121165f9d93eaa293e4a496eba1e93e3a44924bcf2165f245bf294a4a4e3a291e00e30050cffa34eef00e30030a2e303300fafa1e030a0a32e52e094e5994e53e023233164f164f55330202ee524e554ef0e50050bffa34edf0d58e163f30030a2e3d524e54baf0e500fafa1e030a0a3aace52e012cf4e50db1e55e03005b00049f0a04005b000b0e054bf6e01014cf300a549f0a001447efa22090fa01b2205004a00d00500ee04005b005b23e904005b27e050e05004003e9548f9001440e5d55022012211eba0a51e2000b0e554af0e5227b44511ba350a547f0a531220e2ad2a2,0x1551d23123d3154ef5352ef1350ff0aaf34f1f4d4fdd3e134f315510a30a2e3dd21121d11463f113faf137cf0aaf0aaf10e12df30a0a1aa554faa1121919561f1155ef192a2a12a15531e134f315110b0b155145e2a5049f447b7a001e54412a2a22530a0a31221441e50440e09049f2a9000e52a2ad2a2ad2a2a503e140b0e1d2e15104107a7b2d21158f1130a4e104e10440911d11d11911000e169f2e12e122f90e59121aaaa3e9151151551414a849915115954df0e91210b90e52a2a50ef884f0f4d3f07ee91e19462f0e91210b12158a8a8810e80e90e1d110b11aaaa3e17b4be2a1130a5e12a2a0e1560f0e191150e2a88151912a3e15e30e100e1d1150e1012a3e32e154af1e17b44112cf31ba0e3d311db117a7a0e19100ee52e04550404a3e01102550200b0e50052df1050dffa2a4eff04e168f1e509110010fafa2e2b0e102550200b0e5113f9f1018a0e08a8a18a10b0e122e1d2e15419e2a511556e100e1911551155df11012a00e2a12a3e15e311330e190e2ad0e2a883e32e152af2e2a44152e32e151e2a114115155116e2a25167f167f2a30a3442121003e2a7a4144a010e400167f167f2a3a00e7a17e32e104e14a017a7a43e32e143e12a1144f2e32e14111e57e006eeba0e506e3a54bef0e502102110120e0221214e502204a00e4550aeba5501a10e25508e12cf1511e41151541414a8499106eea,0xcf0acf0e4a41e172f13a11b1b6e3a1e151f1147ff0e13fdf14a4a0e0acf2e4a41e172f410e411a151915151910e4a2e0acf4e4a2e172f4b914a4a2e10cee3a11e42e211a22152215221903ee3a0e291171f171f5e3a3fcf9e3a3e21ce5007e4a0e52e020567f1255001101001139f139f0e4a02e170f550011010010882e3214c6f12556e14a0e139f81e030a0a11e52e1a1e4a82a2a4540e541e1a2e4a452a567f2ad2a55448e1a2e4a80e504ee16ff2a9844c7f4545484a0e1a44880e4550e1a81e3a1e14115154141151540e1a0e4a451151556e3a50e15110e5114a4a2e1a18844141514c6f1d151212e1a10e4a2e1a4e4a2e16ef4b914e508ee3a585581e43e2d0e250e250e21a03ee3a0e292e252256e48e2de016df7e0411d10019c00fa30d08e91d1e1d6e10e09905040501a0090090ae4a2e020563f121d0158f565f0e158f010019c9c0e4a09e16cf1010010e4a2e3214c0f121d0158f4c4f0e158f2e10e4a1e030a0a10efa93e4a5b5b494564f4fa945b4990e5b2e4a40e16bf1e93e3a9449944c3f4fa45b493e4a0e3a495fa563ffadfa5fa1e5b444e5b3e4a0e93e16bf995e4a1e13e4a414111b15b415b5b0e4a41b111e93e3a44914c2f148af1190e1915e4a41e16af41514c0f1d1511a1510e419e4a2e16af4b1e92e122d221522152211a13e4a1aee3a2e292e42e24c1f2e20e19ce3a0e210b0b10aaf11d,0x101001030a2e3db5581f1e5d55403f0e5110fa105130e010a131e14e4101ee2511515511e41e20ebc21ebc50e2151e3a404f3fff03ee3a150e2114efbc0e211a0e210b508ee3a2e26e1411d211d1551514f4f6fd1177f113a13a51511211581f0e14c9f113e50e1403f110fafa0e030a0a1db1150e146df11dbdb11550e10ea10130010a13003edbea5ea55575f0edb5559f55526f522f513feaea4f5f4d6f01ee0baf1edb480f0edbddeadeadddd1e0baf9e50ea2e5d6e5d2e5d55568f3e500533f10512fea34f4f0d5be0baf101001030a2e3bc5581f55d0e5111edb1d0eadea1e030a0a12e5115155151151551521f511feaea4f3f4d5f00ee0baf4b2edb151480f10e51db137ff37ef1eea364f10eea4e0baf12edb151210e511a14a4add411aeadea4a1dddd2e0baf4b91556e1ea11dd11d1551510f4f2fd11e0baf14b51d111e50e14c8f113e5110db110eaea0e030a0a12110911550e12edb11d019c9cea11e030a0a1001e16df0e50401a050de4a00e500110100121d02991176f176f0e4a009ee95e121d029910881e00e919e50003ee4a00110255020d11001175f175f0e4a0ce174f0e5010e4a2e2b0e10255021d2e14a0e175f4a1e00e174f12e144f6e4a1e144f0e3fa3530f4a3144f2e4a1e431a353935fa539fa2e144f5e4a306ee173f393433fa4fa43fef4a0e0acfae4a3a3a431e13e4a414111b11b410a,0x2e5335ea55578f1e12cf0e30e52a2a524f3519fea34fdf4d9f4fbf4d8f2e12cf353230e531a2a4a3eaea434ad55306ee135f3935335482f55401f381feaea366f4eea5323db591fdb583f30a0a35e5ea33d31e53356df330e502e34fcf032330933553312e12cf130ea30335a3f31e135f5e35a0f359cf33591f3583f355407f2e00e5313e081f5c55c55577f081f56cf0e081f555af551f55537f532f523f518f5c5c4faf4d7f081f4cbf0e081f5481f465f55406f400f380f5c5c365f0e5c081f081f178f50baf5178f178fd5c5cddddddddd9e505c2e5d6e5d2e5d5556bf3e500536f10517ffa34f9f059ff559bf2e5590f5582f554caf3e511405f10fafa1e00e0baf55d0e50100100a301e310a313ebc45454576fbc56af0ebc52550f54535f531f4516f444f8f42e177f556e3a0ebc46efbcbc404f3fffbcbc51e421a0e21a1e3a29e50455040d6e022e5d55569f3e500534f10515ffa34f7f0d5be177f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 := dS 853 [0x38a8580321408f0da8032147a80321403d7a8098214638a809821473879032147b0da8032147a80321455d718a8032189408a858321894738a803289470aa8703247a870324287a8703214280818a870321408a8703214a908a873218947a870328947a870321894084ba8032147a8032145a7a87032145a08a858703247a80970314738a873214738a870321408703d92147b907d035214080ab9035212808b908052147b908052142808b929352147b929352142808b978352147b978352142808b97803521408035c1e2147035c1e214280849d035214280818b9035212808b903521a1408b9035213b40818b903b8214086cb903521408b90352ac1408b903521d87b9035214d8080a38b9035240838b903524280838b9583521408f0db903521408b903521403d0838b903da21408b90985214738b9098521408b0db9035214080ab970352408b97035242808b973521894084bb903521408b90352145a08b90970351408b9703492140838b97352140865d380352140865d703521408b3e03521445d0803524ae1445d08180352145d73803521445d08703521445d08b3eb903521408b903524ae14080352148ed71803536d214083803536d247b90352148ed08001e5214670352b7d478ceb90352140818dad03521408035214723f7037dd6214707d03621470a9d3621470a03621287036fa2142808fb0362142808,0xa858017d3217e7da8032147a80321d86a803214d87a8580321d87a85803214d8080a38a80324738a803242871838a8032140838a803214a90838a8583214738a85803247]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 1458 3740 [0x7100810800804400417e07300710e020026e06eca0e9a1010010441e32217a10e00e9a0e17cf05a5bcf0e5a10120ec222b6f0e2120e16119a9a1e11e47e8a1130a02ee10e402117a110e01e201aaaa210918a13e00edad0feeda0cee215e0771e20aadad2edadda0886e141108e3120e10e07e2117112e0220e124e101202b6f0e212109ee05e606a6a007705e62e9b6eba66223e006eeda5e400aee21e10774d1e400e21aadad2eda1002e10112e02116e050e212100ee0102e10e0211e070e11e34e16119a9a2e17b017a7a410dc2e36e10440801773e315e06112e710021008108001e800417e00eeeba0e9a1010010881e32e021ea0e9a0e17bf11003e8c0eaa30317109ee5051cffa3501f0ce504a040455094e5003030a2e350ba595d517af8e50fafa1e02093255030a0a31e58e01101001051bffa2a500f0ae136f2a2a98e510fafa1e00e4b1ce504a04040e5dd553e136fd136f550e9519e0ce20011010010e401e28e50e200b504ee3a22099e540af5ce201ee50e91051af834fff02e5310010882e35e50e910881e00e911a8e54e92e51e916e01e53e049e05b3f005b0f56ff00539f9c00fa305a5f05e179f030a05a1f059df00593f0585f4ccf00409f0fafa0e05e5455d53320e356ef330e502e34fef035a4f1e33a1e323233592f3584f355408f0012cf3350e3554f3312cf12cf1355031d039c9cea5e30e0,0x5bdf100ca11e0ca1006a16ada00077f9b2b7f2a075f0aca1bb0a17ff14e010110e04e15baf116e052e2b15e02e9b0e0d000eda110ca101e9b16e02e10112e02116e050e212100ee0102e10e0211e0713e0de100e809819cbcb6e17711b0221002210021122e171d117df0e1b123e117ef110e0ae100211023e100880dbdb10e17df4e1ae01d3e10112e00e2115e050e21211e02e10e03e104e8092e34e14a010e410201773e315e021177e141106e32e1ea3e10114e021177e10880db2e32e18811b3e106e11a0e85bff82e4b11e00e40e1080e15b9f119981e4b15e01a113e80e17711b1e10e7173e10e8d811a1a41122130a0a4e180e15b8f111e8167111a72e4b10e8177111a177111e0101e10112e08116e052e2b102ee02101e813e0103e17e07a00770e0ba300ad0a3e15a116e052e2b11e077115a1101e17711bbe17b017a7a4107a017731030a0a2e1811660e10440db71e4b15e061770e10217e05e2a112a5e181ce010103e101e21e102e106e49e2a119130aae169e41ceda2e2130a10e430cee216262e22e10e412e29a2e3129a1100217e07e2a119109e117bf101e21be0200aaaa0e0ba300ad0a3e101e22e14110beda1e189e10e01e21185e111ff010e410201aaaa21030a0a3e100112e02116e050e2121de010100e107101e21004e102e400e21130a2e103e10211020e12e02211711012090e21211e2100,0x3e050109ee01e182f101001030a1e305e1d4eea03d30030a0a109a19a0e10e0111eea00dbea2b8f1e311e066211de0d01e182f330125e101e11e00e13e05010e00e1b6e10eea0012b8f31030a0a6e14a010e4102017731030a0a8e106a6a0dbea1e4b15e0211711ae02215a100710e05e417eeda17ee219e07119e05e3d3300da5e3be19e01e3d3300ba3308e12118e06a6a01052e32e133d335e10110211024e106a6a00b2e310022e14e39e1223e10411031130a4e10e08e12117110e03e80981918a102ee011004e10112e02113e07115e050e8a18a1e13e30e10e30e10b119a9a4e10e7a163117a3e36e17a44122e30e17111e7a117111e0100e100112e02116e050e2121de010102e7101e21004e102e402e200a0a130a6e103e10211020e12e02217711012090e2124e14e419e21e3130a10e432e20e1181f06ee2772216221622775e4114ef1e27722770e28e15e4de327e1181f05e2177112e0220771221163e10120bc0e21210e0116e05010e180f7e16e010100216e02b2bd2b2b0e03e100110211ae052e2b1002ae13e02e104e16e050e21216e02e15c0f1000e210e01011ae052e317e0200770e0ba0e3d300ea10711e02106ee01102e100111e0711211ce052e315e010110e04e15bbf11ae053e2b19e0200ba300a5c2f0a0e107101e5b10cee0110100102b0a002a2a05e13e9b02b7f2a0dada0a0a1015bef1,0x43ff1119f1180e1d0e10441e4b15e08b11811db119f0e101e22e17e3a8e1205e111ff015e3a1009e243ef121aee0d0be810bee05003ad00ee3a5e40be21e10d3ad3a5d5f5e3a10009ee240bf5d1f2200ee01100110011e00e2114e02122e1d1e10e05e3a1be051053e88e01104e800e104e81e4b104ee809888c1e814a880411a46e0c8810885b6f2e810021008108001e800417e09e184f1010010882e02e096fd0e096f2e108800e184f10bee8c0c0db8c8c1102112c10e81e14111b1b111b1b111b7e11e01e81e15d4f018c8c82e0c108e8185d0f885e3a1e48e21ae81282e3add8e3a1e211a802ee20c0c43df9e0cd7e0c01e10810e0d00e4b100e0cd8e0c881000ee801a03ee809885cff0e805ee080e005ee8105ee0502ee01a82e00e12e08113e01e4b11e02110e05b5b02e4b13e0510512e023e00c0e4bd4b00900885d0e511509ee0c7e81e12e8d4e8511a1a80e4b150e8d0e843df0e8d887e1a5e0c8815514e011ae0200770e0ba300ad0a0e1ae0501e4b12e071121107e1011ae052e310022e10110bee0183f5c5f0e183f115c4f115c1f13e5c02b9f30e0110100100a300e3010a31009a19a100ca11e0ca1001efa00178f5c2b9f30e0bb3d3d3bb1de05cbf1e15c8f3e10110ba33105c7f111e0115c6f119e050101e3108ee011010010e400fee7220e105e200bc3e21ce01e3d3300da3301ea2e10e011e00e1,0x8b0e05eff6e0188f0e4b5ecf4b0e103b0f00e1d115e01e4b1005010e08118b1100e100214e05e3a105e100217e010096f12e07e3a5ebf3a0e103aff03ee007ee811cee05def82e00dee3add8e3a0cee22e04e3a5e8f3a08825dcf2d2399f25e7f5e0110014e08111e0212100e1d11005e3a17e0516e07e3a5eaf3a1e15daf109be01e0f5f04ee01e4b105ee05de03e0f5fd0f5f1e0ea00589f15ee02e187f00ee08021e0d9e00e187f10dee05ce0dd0186f00186f0e9b00dd0d005d3f0e9b0186fd186f186f04ee9b0077f9b9b01ee0186fbe0d5e01e4b105ee0504ee0186f186f005d3f005e6f00ee02e090fbe0d5e01e4b109ee057e03aef8e03e090fd090f000e9001a00ee01e185fae023e05ddf2e0212105ee0504ee00e185f0e03a0e020e07a02ee0de3ad3a3a2e00c2f3a3aae028ee20e029e011004e10e02217e010110a2f111e04e3a10050116ee01e2001a22006e2113ee000ee3a6e015ee23e01aae02003aef5e01100e800e100e800e0c10de81000ee80988442f0e82c7e0c010021201100218b9e86e0dd8e0c3f10088021020096f096f5e0f0e096f008800e0c3f10a2fd1008110805d6f0e2c81e0c10e003ee2c0c0db2c2c441f5d2f2c82e01e87e0d01e0c03a011005e12e00a2f110811001e10e0eaea02e0c1be0105101b1bd0e1b111b096f2e1000e4b8b0e15d9f2e17b017a7a42e4b1003e119f1119f,0xe0110010e46e010100ae21e108ce3a221ec0a2f13ee2ce011010010e401aee2ecec0e8ce3a9e2000a2f85f9f81e127f1e80e18bf1e0c2e3a25f8f20a2f25f4f5f1f25d8f85e3a03eeec3a214efec0e2100812e0a2f080d080ce127f2e0ae18bf13a010010440217a11e021d120a2f0a2f115f3f115d7f1012021210deeec3a0bcec21e19e3a0e811e41e18ae210a2f0a2f885d8f8ce3a15ee28e1de3a9e11e0a2f02e2115d7f15e3a03ee204ee00e18af1de0501ee08003b2f7e018af18af2e0207ee0d08e189f4e024e05f6f5e00e189f105ee05008b09ee02c003b1f2e0d0e01100e1001e4b13e01]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 := dS 847 [0x7098521470859052147592935214759783521475978035214080c6e35214718590352128085903521a14085903b82147185903b821408590352ac14085903521d8759035214d8085903da214759098521470a597035240859703524280818597035214184b5903521408590352145a085970352145a18590349214759703492140870352ddd14080352163d2870352163da975803521463d08703521463d080b1d35242870352145be7180b1d35214080b1d35214a9080b1d35289475803522ed4708ba05214729ba352147ba78352147ba7803521408872f035214718ba035212808ba03521a1408ba03b8214718ba03b821408ba0352ac1408ba03521d87ba035214d808ba03da2147ba098521470aba70352408ba70352428084bba03521408ba0352145a08ba03492147ba703492140818035216ed770352146ed0818dbd0352140838dbd0352470352144be770352c2e470a039c2147039c21428718039c2147039c214a9758039c214738039c2147039c2189477039c2147a807d032147a80a9d321470aa8032128708a80214608a80214287a829032147a829032142808a878032147a87803214280818a80321287a80321a14718a80321a1408f0d18a80321408a803213b4718a803213b4084b18a803214086ca80321476ca803214a908a8032ac147a8032ac14a90818a80321a97a85803214280818a8580321408,0x7034925c471870354921418035492145a08090354914738090351473803492147380354921408703da21477035da21408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 1530 4009 [0x8f1010010eea01e096f0e10e0111eea01e4b100818c100211e0814aead4eea002e0c8f4b3a10e004eeea0dbdbeaea44afdeaea9e0d01e0c8f04b0111e011603f110e01e10021108116e02c110e0eaea0100e0c8f19e05105108b8b6e0dd4e0c7f10010fafa0dd21021d115f6f115e0f10fafa00e0c7f104ee12df00b12df12dfec5f9f5f8f1020818602f105fef0810fafa02e0c7f10e00b12df0bfb2e0a2f80e08021ecec3e815e041004de0c3e800e1085f5f0e81218b103e808a18a10cee8098811d118b0e15f8f3e1048a8a111b1b06ee8a11601f1108111e08808a18a100bc8a10e01e14e01011d114e01e4b1005015eff5e0188f0e4bd4b00096f10d008111ee04e18df2e03aae022e08b2e05dff2e08a18a10dee05008b0e022e0d6e011008e17e0101181100115fdf111e08a18a100501e1b0e15efb331180e1d110881e4b100dbfb15d9f1e17b017a7a42e4b100fbdfb100ee02e18cf7e05fbf1e026e0212105ee0504ee02e18cf0e0800e28e05fbf10214e05e3a104e18e010818e010100e11e02e096f0e08818c1002215e04100401ee0c88104400e102102111e02881012021210cee809821101e21e102e1002ee3a2e1006ee3ad05ee3a11e417ee21a27a2e14e3a18b8b10b20b29e0d00c003a03a08e1096f1100e15f9f1102c111e01b11b19e011e00e13a126e128b0e15f8f1e15e3abe24e14e3a12e0bc21,0xe411e0be42e0209ee042bee0ca2e09000e9abe020e00e6a0e9a3e00e5a5e035ff003141660aee402e196f15ee412e6d10e3b4e40e6b41e4b127ee0617f5e050030a0a105ee00e195f0e03a0e040e0615f23ee0d0be194fbe0d042e0d0d0061df5e0616f5e050030a0a1192f00d0006ee7b01e193f1010010441e3000e4102e15e7a303141441d10e01615f1001e4004a08b02e7a3002e193f33a10e047a1044101d11e01cee3a301101001be41042e1012020122021211e004ee40011010014e4000e10e02e4101202012202121192f01e4dd41001a06ee3a44110ee02e191f01ee049e050e414102ee01a2e01a2e03e191fd191f1e01ade021ee3a2e0be43e045e020021210d0d0006ee3b05e190f010440044000e100410e0405e1a0e414101d1d1004410e3b3e1a3e3b02e1a4002e190f4b3a11bee01e4b107ee03e18ffd18ff1e0807ee05003d0f19ee08b000ee3aae01bee210ee00e82e00e0c105ee05001a08e82e01e802ee00abf607f0e0abf05faf5f7f005e4f5e1fbe5c3e0178f5c5c0abf0abf0e0c2f00c2f0c2f1e5cdddd2e5c0dee060bf2e0608f00606f5e05e3f0cee05000e0c2f00d9e01dd102ee011010010e400a2f605f0a2f2e21107e201e2100e21ecec2100821008b000ee3a0aee20bc5e21be0d018ef003a03a011e00e1604f110e01e100ea1100e15f9f1102c116e018ef18ef10c9e05100ee01e0c,0x5057b7b0770e7a44702e7a0ba7b7b6b6b4ba07a7a0e11e6b1b3e17a7a0e10b119a9a4e1717a7a117a31130a0a6e17b017a7a410e01e4b1005114e7a7e19e0101049f049f1e15e00e11e0400660e0411e0613e080e461bf1e4044e16e4113e02002ebeb11da10016e4110008ee419a4416440606080220ec2e461af3e40fbf0fbf0e490e41109ee0ebeb11da011007e101e10e00e1610e04411e06009a0440065e0ec0e0619f0e03041129ee071e0400414102ee01a2e01a2e09006b6b0e06a26ee02e9b1e0362f01e4b101ee09b9b2e0618f2e0199f0e0bb0e06a6e0100361f01acac5e15e080e0617f0e09cbcb3e12e0103e11e040066e0d0198f0e0143e13e0100360f01198f198f7e100400666e02c0e0616f0e00e198f3e17e00e17e080e0615f0e030a0a4e10e044011e06b6b02e4b12e041161100e100ee01b11da012e01e12e00e1411e061be08c0e0614f0e030a0a112e004ee6b001101001044087785e1700e8740e0441414153b3b6b6b05080505080771a1a844701a7448093b3b6b6b490880e11e811b4e1881001a8116b3e13b011a1a410e01e4b4e180e16b0e17188111a711916b10e8115101a1181060bee40197f0e410100112ee41606112102e108e9a2e313e0400603ee0110101e10be10e041161105e10e044011e06b6b01030a0a16e06e16009a9abe0104e18e06b6b0109cbcb1006113e0411de008e,0xe87719df19df0020028771001a72ac708d0223b881a1a880e01e19df8005117155112e79cbcb78862ff876a6a0110100110e8119e86acb6a6a90020026e8188370f836afacac0e6a00e21e3b886a6a8805b887d72e19df84e05a1dee0d019cf4e00e9ace024e065e062df5e0369f0030a0a121011620e0110111e03e27e002eeda2e2011010010e407e211002ee2104ee0110010de10022116113e09a9a2e15e030a0a17e0d00ee011001100de10e06116a113e09a9a2e10e07a7a012e0d01030a0a10cee0d08eca12ee023e062af8e0368f000eca11e0625ee0ca2e09000e9abe022e060e9ace0367f0030a0a100d8e01106009a9a0e00e7b8e010ce1811ae0d0109cbcb18113e062e10021ce04eda11911e0211e0612e00e19bf8e010ce1ce003eeda11ee009ee208ee05e60e400bee21e6d620e6220ceda220dee0624f5e0623f002e5c1e0365f03ee05c5c2e0621f2e06a01ee0ebdeb100bb0d24ee08e4620f13ee40aee01e19af06ee02eea2e0d01e4b102ee061ff9e0663e01ae011e0364f02e4b18e044011e06b6b02e4b19e0ea0e061ef02e4b110411e06113ee010ee4110ee044007e43e0ebdebeb0043e10e00e1400666e012df0e061df0e030a0a1104110e06eeb2e14e0442e17e011b1b2e14e00e15e0611e0413e080e061cf0e09cbcb112e004ee6b0011010015e6b5e171e7a740e04414141507a09a056b6b0,0xe0bb0e09de037df000e1a2feb22e065e0ebdebeb002020e0632f010e0376f1e062af00666e030a0a06a02020e06eeb2e6a3e02201e85e0482e01e19df80e082e02e8a1e080066008811e0667e09cbcb082e07b7b7a7a1e7b7a7a00ae702e1a1f00da04409e77ade757707a0e7629f77057707a6e702e1a1f2e78a8afb111b7a2e8afb02207a771225117155112e730a0a3e8a00fb7a7a417b7b0100e8afb8ada00171f8a8a3e0224e00e4008eda80023e02e25e0611e06a82e05eda22008080fbf0fbf441e0fbf4400ceda8a80080e404e2005e4de2d2209a2205a80e20628f62e4ceda4e29e04411e0fbf0442e0ceda4e02e2000e202e26a8a1e0611e06022009a022005a00666e030a0a2229ee0de70aee02e1a0f1e715ee09b9b01ee09b9b5e0375f0019ffd19ff19ff0aee0076f0e0bb0e06a4e011e0374f036ffacac04e89e09cbcb00e6a8003e80020e02ce0d02e0d2f2020e0632f1e011e0373f036ef0d2f0d2f8a8a080e02c0631f3e060e062df6e00e0d2f01e6a0d036df0fb04076a8010072e06a6e010e036cfbe030a0a08000e80e044881e07702eeb80e6a0888e0417e0ebfbfbda0fb4e0fbfb0e010e036bf661e06a11e06009a9aae030a0a080208110e0371f08008c0630f6116616a1e03b3b1a1a1e3b1a1a005e704400e19ef0800804403e72020088de750e762cf770877057701a6e702e19ef7701e8d10,0x88772e85ce70eca580e73e80bee71e8d1e83e1a4e8557d5e7dc3642f6b119f119f110e2f0e2f0778877100dc6e84334e0733633083316e83073881071880e3116e8de300dcdc3dc033883312e00e8d8e81a4f0e8d8800feeca8806bd6b01e81e01a2e85bff82bcf8800eca90eee804ee05aae05a5a5e0383f000eca110ee01a2e063ff2e03eca63efca1e087e01e58e011071071e87001105a0e501088087782e571e510171e01e5771714e507703b00e85501a855701a70e503eca63dfca0e508513e00e2ae070e077e8087780770027e01e75e02e871e02201e8001e705500ba300a63cf0a00701e6be070e60e0d00d02e90e6010880077000e10072e60e0170088011a70771712e6100771d00e915b6a98005b090711a78e916e070e02000e80e03b3e0700665e088007700770e024e0121e01e73e0220e05b5b881e07010e23e01e704e933e6be0ca0e64e0110ca0e60106a6a004bcb00e10ca2e60e06a6a005d3f01382f2baf02eca12e62eca1d0ca06a19b6aca6a009b01ecaddcaca00076fcaca1bbcaca10fee0636f5e0633f05c5c5e0380f0062e062ef2e062bf2e06de06a8e00e5c3e0ebdebd00bb0d1aee08e27e08e210ee0620eee01e1a3f06ee03eea2e0d000e1a3feb08ee06a3e01a3f1a3f6e015e037ff037ef00e1a3feb8e01eea1e0770d00e1a3fdade00e1a3f01e6a0cee01e1a2f0dee04a03e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 := dS 846 [0x35228718703521280818703521ec0818ea7035240818703525c40818703521a408703523b4718703523b40818703581d2141818703cc21408703b821477035b82140818703b821408187035b821418a5d70352140818703521a9086a352146b0d703524770352455d75b703528940886d70352471870352894086a0352466a035289476a70352476a703528940886d7035214086a0352147032dd2146035803f2145a088fd0352145a0818035215a78fd703521408703525c45a08187035215a08703528945a085b587035240818587035240870352d86703524d877035a0d247090351428718090351470903514a970903518947097035428709703514ec080970355c4718097035140809703514a908097035894709035145a70970352428081809703521418097035214a918097035289408090352145a087035db4287187035db14087035db14a9087035db8947035db145a761d703242871861d7032140861d703214a90861d7032894761d032145a703492142875b03492147c9034921477ad0349214703be2f49214718034921470349214a97034921894799d034921470354921428087ad035214718035492140870349242875b7034921408703492149ed0818703492140870349214a9087034928947ded703492140803492145a709034914609034921470349db14670354924280870352149ed0870349214ec08,0xb5e703521408703524f1d77082d352478ad7035247703524aed7d0d7035247a5e70352471870]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 1607 4836 [0xd51157d171858113e8dd03eeca871171dcdc657f0edc1631f8812c81db2bef10eca1d5a158e5a812c2e5a1550e188111e81e1a6fbe13b011a1a811e030a0a6e15187719cbcb2e1813b3b11d1182e11e72e11e87718e0c9e1647f2e10e8651f816b6b8118c7130a0a2e1d117111b1b111b7e1dc0e1652f2e1650f64df16b64cf6b11119f119f130a0a2e180e1d0e13b8818811db72e4b13e511dc1182e11e72e18111b1e711b1b11911b9e153e16b6b64ff6b16b6b41122130a0a0e17d7711411501ee78eca4497e7221212212212122e1d73e5a4122e5a1550e177153e10e06e164ef016b6b811e030a0a4e15b8f110e811a7190e4bd4b1e11a118815171518118111e83b1813b1b511515517381718338117e89eca3315510a882e30e512edcd0edc1e18630f8818c81db3130a0a10e5a1a4f1a4f8d8ceca81a4fdd1a4f0e5a81a8d4a2bcf80eca983b83b5e8caca8983b83b2e83b3b883b3b07ee806eca2e892e86bd6b08003b3b1e83b3b1e01a880eca953b3b880502ee800eca0e890e870e8500e5a81e1a1e86b86b6e8ceca86bd6b1a5f0e5a3e1a6b6b1a1a80eca9887d76608800e813e807d7171885112e8cacadd9eca822645fdc00db8812bef10e2f801e81e2c881010011021162e141107716e0c9e105e1644f013e8c017731030a0a3e11e72e11e8771167708e0c9e1d111e71885e1643f011a1a811e030a0a108,0x223e06eda5e40be21e10d28e5a10009ee20720e810021008108001e800413e0deca1010010882e02e1a9fd0e1a9f2e108800eca10fee8c0db8c08e50e81e503b6e075507083083e50e5a0e830d5beca1010010882e3755070dc5565ff3e50e5a10880e0553130a0a12e50e8053e011012e1a0e3b01e1a6f1010010882e32e1003b3b0e1a81e01a3130a0a11e800e5080550837073802e1a6f391d17073b3b00bee800e509e82e5003b3b1e80e01e50eca94e5de8558855885707552e80e511515515be81e34e82e31e16e80eaa313171700ee81553eba881510e78811e03b3b06ee8775886b6bde807eeba8807ee6b878801ebadc55d0e5115155173173315311e6b1e1a8f3315510a30a2e350e7152e171717a717a313171771810e51813b0e2f1e6b3b18b88b371aa70b3812e1a8f3915517dc151e7182e14e6b44115154103ee71a7f1e7192e315510a4437e71572e121212212212121be59e6b2e000ee7104402eca1e7091100104407e73e5ae7121212e511515519e751155e81e72e1503ee7887715771ce1a1e78877880e719e07332e0883308334e05a5a031e07005007088003e56e033d3300ba8e30200dc30082e0332e87e057007057e01104e81e300e106e80eaa3031717de80055beba8811e02161dc36331733010010430733170e315311e6b9e302202e73312280030441e01e7336318331e73383e3001e855,0x1ff016b64ff6b100e1adf10081100e40d0d3e0d002c4f00aeca00e108845d5f443baf0e41411e5add8e5a18e02e80801440440e8100810081080081bd1b01644f13e008eeca2e02e1acfd0e1acf2e15d4f013b9f2c2f00eca1880081008008006e808010800ee0d02eca088040675f0088003b7f0808000e2c2e83e060e080e04e8080108080d0fb11af11af0064df48008800d2e0880408110044006b61104de0ca004405e4d080e42e87e04e808012209e80e088103ee03eca0882e0fb0088003b6f661e0411e060e08ae0308010808816e2c6a6bfa16b186a112e8dd03eeca8411411aaf1aaf66ff0e1aaf14e2c3b5f2c10eca1d5a16a2e5a812c8e5a16a5a0e1bd0e1b111b1b111b7e11aaf0e166af2e17b11af17a416b64cf6b2e4b2e180e1d0e111af4418416bd6b2e4b13e6a111aaf1182e11e42e17e411b1b11911b9e16a5e119bf414416b6b4111abf0d9f0d9f0e14d09ee42eca10ee42e1d45a448e5a147e5a181181181ae8c6a0e816b1b416b1886a116e808eeca80e6a12e1aafd0e1aaf1e15e8c3b3f8c10eca1886e0dd8eca100880210201a9f1a9f666f0e1a9f008800eca1d5a10de5a10e007ee2c0db2c05a2c81b1bd0e1b111b5e18b0e1662f2e17b017a7a42e4b1003e119f11dc1119f1180e1d0e10441e4b15e08b118118011db119f1e101e22e141103eda7e105e111ff010e4100eda1005e20e7122d,0xa10e60e18814e4b0e61e182e1d1120e1d1e14110711011b1b1196116de1d3e100441144acae168ff10e41049f0e01e1610e419cbcb9e11e8a00ee168ef12eda0e613e4122177211918a4e16114d4d7271e422eca4492772268ef21aff1e45d8fdada3c7f1eda2902ee5a81b0f5a5a1e4118a46d141aff1aff67717127621712e42ceca449277221121121d121aff1aff121215d7f223c6f0e21210cee5a16611e4227703eeda91e420e70dee209ee82820cee0d0beca7e0d2e01acf0068bf3e00e5a1e03c5f000eca10fee01acf00d001e7b3e01e1aef1010010e7b01acf1acf1688f102e10e7b3c0f7b1e4b102ee7b019bf688f1811e0813e7bd7bd7b002e1aef4b910e05e7b688f7b1008100811e02e11ff17e02e1adf191b0110100106b6b02e1acfd0e1acf2e111ff443bff0e414181b0081ae01eeb01440bee06eca2e09ae0881e00e5a00443bef0e41410fee0880d00682f3e0dddeca0d1067cf01acf1acf681f0e1acf05d6f013bcf2c5f00eca1d5a10de5a14e08008002e808010802c2c2e800682fbe0110109e1008811644f1105e100e0c643f3e0c13e01a1e80d3e08eca2e800e1b00e82c4f2e82c3f800eca94e81a9e8008ee81b1bd0e1b111b1b111b7e11acf0e1677f2e17b04b4b650f642f2e4b1000e11af1180e1d118804b4bdd2e4b15e01acf118110880e1081b1b67cf3e1b11011b1b11911b9e105e11,0x1661127e169bf7e11aff110e4020177210918a4e14d466271e422e1b3f44da27722d261e45dcfdada3d6f3eda6dd6d44d27720e1b3fda5a26e69e40beeda1e4007ee21e105a5a1e404eda15e61166111e422eca44927721e121215dbf223d5f0e212160e5a692f0e5a67af673f5a84466bf40e5a1663f25a277654f76eca5a5a1661b1b694f1bd0e1b44121e711eca1b18810e61223e12210e21122184e10679f010e41020177211eda102e100e404eda12119e00e60011001e15e06e10e044011e07701030a0a16e0220776e0101e100e1007710e077104e62e041e65a5a2e071e6023e01105a1e65a5a1044007706e620e60020e5a1000e82005def05daf25c0f23d8f2c9f3d4f2002eca2912e61005a5a0e602e21001e41e01e7002eca1b912e618e59a851e804eeba889877879a7575781e6b1a4eba7985e01e9a10e08801ee01b1b9a9a1b09a030aae1b330301e83309a1078e34e1b31e01101001d038c8c85e3066166e9a16617317331632efb1b2f0e9a3316610a30a2e3622e9a2e1fb0d9f0d9ffb5d9ffb33caf3130a0a10e61121818ce9a311e1b2f31660e1b110e81b0e701e70330e8678f883e8c881e7030a0a30e0110217660713b0788470119cbcb702213e06671e860216610e81e6404070705eca88e1b0e03e88c8c0e80e0113c117111b1b111b7e161e1677ffb10d9f66af0d9f1fb662ffb13652f31130a,0xe120e611661168e19a9a9e1811018a06b1f0e8a6a5f1e8a18a15e611d09a07a016a000e2f8a010406a4f2e01b1bd0e1b111b1b111b119f119f7e18b119a9a2e17b017a7a4107a013d31030a0a2e180e1d0e10440db119f1e4b15e08b118111edb0e5115155171157157716bd6b6bd6bce1b5f774b50e151710e50e71718711a0e7171519a19a15177168af7b67ff674f7a17a6b66df6b7b1dddd4edb12e1b5f4bba1551dbdb01100e700e71084743b0771150e750e711e6b111b5f1b5fcb779119f774b00206e710330227b6b67ef1e6b1e03e76710e119f3e77a0130a0a30011d117111bdd1b111b7e10b119a9a2e1689f7b10e7a1fbdfb10b0b31130a0a2e1d0e1d0e1d6b6b1119f119f1e4b14e5110b119a11d611611afd1e78a37b7a03317a330e8a119f119f110e08a31b1b111eda2202201e203302211ff01b1e400e21e7030a0a30e01100e200e2144200e27270e212e00e2771219eda5e161144688f410e4112217721130a0a10e69e107ee0ceca05e608800dd00eca92e60073e01e1b4f100440077221121001205ddf223d7f0e2121611693f1067df0466cf40664f07655f700e1b4f10e0223e0766001b4f1b4f6601022e6694f3e66e0bedaddada3e201100e400aee2d2d1e1067cf1e4020e72eda1be01103e169cf3e1be0906a5e1be01100e4004ee21e1067bf1e4020e72eda1000e7228e7227e7221e11e21,0x667e0880110100e102e76e070060070073e07eca10088007702102110e5f6b7f0e0e5f02e2c772cff0e71710aee5a14e004eedad01eedade22cef4e2105ee5a12e4f25a10e02e60074e01100e8007700e102e8772cdf0e717104ee811e6be8660100212011023e66e0776e0d60d5f3e6011008800cee716d1e10682f3e2c0e72e0c10e00e468eda61e4de22ccf5e203ee8662edadd02eeda222e62e468eda61e405ee2be8646f5e8661edad01eeda2e21e62206ff11d7d171037f037f06ff06ff06efddce0e3fd211213c1632f06ff06ff15e0f06ef13dff2cbf10e0e3f17cd1681f675f06ff66ff06ff1666f06ef1657f645f10e0e3f16615a5a68ef1121816b4f06ff06ff16b3f06ef16aaf6a3f12e0e3f12e6110b181e1661711661d10e3f0e1663e163e17c1e168bf010aaf0aaf6a1012df01365ff31030a0a10080e1881e181e1cbcb5e60e15e71b9f11049fd7e18b11772e17b017a7a4107a017731030a0a10083e106e10e0e2f8e104e1d1e1611b8f1b8f3e17a1e104408010e7109cbcb4e170e1d0e1612e7110e1b7fce1b7a01b70e022868a2e60440801b1e7091b0e2f93e68a8a68ef4e8a111b8e19a9a1e167e160e8a88180e8a6a6f8a11918a11e60e18116602be070e63e04e1b6f0e60106a6a000e2f0e2f00e10210211018a05dff8a8a3dcf0e8a18a14e6d1680f06a66ef6a0665f00e2f656f0e2f1e4b100,0x3e010be10e0fafa01000e0c647f3e0c103e80]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 := dS 821 [0x58017d3527e7d38035247380352d863803524d8738580352d87385803524d80838035a0d247586a035247386a03524738586a03524083803521d8738035a0d2140803e9d21460d1d521465b0352103d7180352103d7385803584d240838580398d2475b03da214703da19214763e03da214739d03da1460364dda1460364dda21471803da214703da214a975803da214768d03da214763e035214718035da214083839d03da147380364dda147385803da24738dad03da2140803da84d2147380364d514738ea03da2475b0985214709851921470985214ec7ea0985214719d098521470985214f8d7f4e09852147097e985214776d098521470985c8d214718098521470985214a97580985214762d0985214738ea09852473876d098521408380985c8d21408385809852473862d098521408098584d214709898d2146098da21460985da2147f4d05214603521eae47b0d03521ec7035214923f7032c518947180352155d71886d035214081803cc218940803b82189471803b82189408b0d03521a970352ac89470352189d873886d0352477035e8e24770a9d352477035fa242808ab7035247ab703524280808705246087052428729703524729703524280872d703524772d7035242808ab70352140808705214729703521408724d03521408704cd35214081cd035214771cd03521408d5d70352140873cd03521408,0x183803b8214081838035b82141838a5d03521408183803521a9085b38580352408183858035240838]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 1734 4215 [0x101bcf1bcf193e61166112e8aeca81aff6baf0e1aff8a8a8815e2f8a8a402f8a1918a15a5a81aff1aff01ee5a166e5a0e1818a178a7181eca191212e611e811d0e2f118d11eca1966e105a116611683f016a670f6a10667f010e2f659f0e2f2eca1003e5a1100810164bf10caca1911ae00e63e80080e7002e71e0770e0eaea881e01e7030a0a35e00e6077003b00883e07070201000e70e077104e62e0ca1e6caca2e0ca1e6caca2e066b9f0e60ca4e6006a6a05e1f01400f2dcf02e62eca168df0ca06a15c6aca6a005c01eca661f65efcaca0e04eca1e6caca106a6a00cbd01cbd1ca1bbca178fcaca3e16610e211663e160221100223fff24e168cf010e41020177211eda101e188111e6022110210e21012120e01e11e3b6a116a3e10110e3b3fdf3b1e10811660e160112108017d72e4b6e14a016a6a414a4a016b660f6b2e4b15e061181e12216a5e101202e2124e100223fcf26e14a010e41020177211eda10e06e6a05ee3b04e1bbf0e6a014e3b02e1003b3b0e6a2e3b3fbf3b00e1bbf101ee6a0411a6a6a81e070e6a00e6abb0e6a911e02162e11e86a116ade101884100770916a8e13b016a6a813b3b0e8658f8100e1bbf18e0106b8f2e14e02d1f04e10e044011e077011eda11e0880e0800668e08011010112fef12e0100e14e02d0f011e0700664e0800661e7076e10e06b6b011e07702e4b12e07116110e0,0x18a100be59e6b2e004ee702e1bff1e70ba1100104407e73e500ee70e175e17715e751177ce1bc3e1044000e8a18a100204e2112e0ceda2e210010e4009ee216202e21ae0101202e20e6222e106def25a9e4006eeda0e2010e5a10e400fee209a2207c2e11b0f669e42e008eeda1e209110010e402e211000e23e6ce2103ee004ee211e08e73e207ee0207ee67e71e602e810ee709ee8de01100e400e2066deda3e69e240af4e2105ee5a1d25a108ee06d3f02e1bef06a6a06ccf06bff006a6a00409f06caf080e06a06a6a0065df003e2c6e6b00e0edf0088007ee70e0e5f0687f3e2c0e72e0c8000e705a3e7006601e0edf8e72c773e00e64e06d2f05e0edf7000e5f6bef002e1f0e2f0e2f080e0fa064af5e0d002c2c2e00edf0edf0902e3f01064bf014e0e4f2eab0e4f6bdf0e0e4f6633fabab623f5e4fab5c1f406f2e0fab0e0e4f6686f676fab672fabca669fabca65bf649fca0e6caca1bdf6dababdabddabdddd1bdfd1bdfca660ab2e6d2e6d1e60ab6e06cbf1e600e4f666bcf0e6006a6a05e3f01405f2dff066c9f100ca1e60685f06a671f6a0668f0165af648f1e02eca0e6006a6a00dd01dd11bdfd1bdf161165e261161e41e21aff1aff8e42e2404f4e22e1684f1e4120e72eda1661e215a5a00eeda222e620e1411d7112d11bcf11da1da6161120e16bbf1e100e1403f2def8e101e16115a5a110081012e3f,0xca10caca1d1011c3fcaca1d0caca6a19b6acaca019b01ebbdd2ebbca0a076fca112ee02e8f002b11c4f1ce01c4f1c4f2e02e9f5e02e9b5e01eca8e017ff2b2b1e02a003e4b2b1e0076f2a2a7e03e4b13e02e9b0e06e0f0e0ba0e4b0ca2a01e9b2a7e01c4f2a2a3e06a02a5e02a0e0076f2b2b1e02a2a0e006af00186f2a2a102b6e9f2b7e01c1f2a09b0e0076f0e0ba2b0cbbe011006a6a0006af06af00e1006a6a05e8fdada417f0eda1da11e6d6d1006a6adada2e9fdadda01c3f1c3f1d1b1ce6001eca66dd61e11b0e4bd3e193e101c3f110010e6a10e012ad2a0e4b6e16e7facac16e6f0c10a6e2f0a11990e1076f1125ee08e6a2e01e6a4e09e6a2e01e6a3e0416f001c2fd1c2f1c2f1e0ae9b0e63e05e64e9b05e64e9b077f9b01c1fd1c1f1c1f04ee0d00d05e606a6a00076f076f05e606a6a09b0d077f2e6f0076fd076f076f09ee02e9b2e0d1bee0ca09b2e0d0076f00ee0ca09b2e05c2f02e6f0e02b0a0a2b07ee066dff5e669ff644205e5f22413f205e604405eda29ee01e1c0f0e6a2e0900ee022e04a3e00e6a0e044412f0e414109ee00e77e007ee70e212160bee02e70fee006eeba2e09ae014ee2122ee02eca2e09ae03e73e03e73e04141666e0bedaddada3e210010e4009ee215a9a9a2e10e4020e72e317e01e102e20e02be0104e18e0773e31007113e071120e0201ee01100100be10a2f115e070e8a,0x1e9b6e0caca00caca00caca00caca09ee00ebb100100106a0a00a707f0a700f0a05e106a6a05eef00a423f0a01c9f2b11c9f0a1bbbb5e61001e6a0e00a705f0ad0a2e0d12e1c5f1bbbe61e6a006a1006d0e62e0d1ebb1be03ebb108ebb706fbbbb0a01c8f1ebb1d166fdf0e62e106a6a05edf00a422f0a00f6f0ebb0a10fee09b9b07ee0421f001ebb0aee06a00d0e01c7f15ee02e9b0fee06a8e00e9b2e0420f01e4b2b00d0076f0aee00ad0ad0a0ba0a00ba2b02b0a000ebb2a0e00a0a006af004b2e9b02a2ebf2a02b6f4f0a17ff17ff2b02ad2ad2a00ca2a1e0ca2a3e9b00bbbb2a004bd4b2e17ff2a9e0bbbbdbbbb2a00ca2a1e0ca2a3e9b6a2ad0bbbe9b0bb9bbbbbdbbbb0a0ba0a00ba8ebb0e9b000a0a0cb00cb0e9b0186f2ebbdbb9b02a2eaf2a0bbbb0a076f076f2bce600d7e0601d10100106a0a00e0a06616f7f102e106a6a05ecf00a41ef0a4b4b0a0a166f7f5e61001e6a009b0d0a5bef0addd0a001c6f0aca1bb0a1c5f10e66f7f6e613e6a006a17e0d0a012f0f1be0bb0aca1bb1076f0a0110100106a0a00e0a02e6d0e62e106a6a05ebfdada41df0eda0a0a107ee03e60dada106a6a0006afcb03e61eca1006a6a005eafdada41cfda02eca13e6d63eca1001e6a0e0cacadadda00076fcaca1bbcaca1003e1b111b11b1b11e0a11b0a10a0c0a0caebbdbbbb0a0a4e1ac634facac15e9f0c0a41bf0a13e,0x7714f70700640f4a0eaa1e6b701eba0cee05b5b0aee00beeba0009ee6b070e01ebace60074e0d00d01e1cef101001030a1e3000e7102e101707a017a303171775e61001e6a008b08b071aa70b3002e1cef3910e076e612e6a1e717e004ee701cdf1e71930110100104407e70e62e1012020122021219e0ce700110100104400e7000e10e02e7100120e0201220021213e6d671e671000e6a5e75e977125ee0ce7107ee01a1e7007700770eee00e9a0aee00eaa00317104ee0beba0e0ea0e020e00e60e075e07a0e07b0060e078e08e30022001200330228e01e7333e01e73303e301ee02e1ccfbe075e05b001ccf1ccf72b0fee01a0e03e1ccf6e5f1ccf1e0641f16ee0be0f0f8e075e02f3f3e00f0f0f0f72b8e04a8e03e0f0f6e4f0f0f1e0640f3e06e70011004400e700e10012020122021211e6d69e701e0f1f718e024e60767d7613e010110e04e15bbf110e06a6a010501e919e08001e96e3f90e105b136ee01e6a4e09e6a2e06a6a073e04a001e1cbf0fee0be0f0f8e075e02f3f3e00f0f0f0f72b8e04a2e0aaae03e0f0f6e1f0f0f1e03b07ee004ee711e0ae7001e79e01a6e0700d12ee070cf06ee00e6a2e042df001caf0a0a104ee06a6a006a6a006a6a006a6a30ee01e6a03ee01e6a3e042cf000eca122ee0705f0bb04ee05bef02f0f1e06fefce02edf002b0a0a110ee00ecace00eca5e02ecf0090a0a18e0d0,0xa11961167e10e607e45eda00ee171df111e0227703eeda00e4020e70dee25e020e70e20e72eda6edfda088261165e261161e404ee22e10e414eda18811e6d61e4dd6e4deda2211e621ae0110044007700e1001205f2f2244ef0e21211e610044001e701e1d0f1b1be60719f00e4660717f26077711f760203e1d0f6ebf1d0f0e605a61223e100e404eda14e60e1d12e45eda103e10e4122177212eda6eafda1181665a5a665a5a1411041e65a5a0711071e6022e0ca1195a1e65a5a1044007704e60e21e5a101205f1f2244df0e21217c6609a6602200fbf00e4660ec26077713f760203eca6f6fca0e60861ae021e01e21e076e80082770e2080206e28e02201e7201e200770e0ba300a6f5f0a002ae0aeaa05e606a6a007705e606a701a6eba07ee05e606a6a0bbdbb05e606a6a05f0f05c3f448f2f5f01c9fbb1c9f1c9f0eee00e9a06ee00e6a2e0447f0030a0a1609ee6a2e0ce60077e060e9a101001030a1e3002112102e106a6a05eff03443f3030a0a166e9a2e61106e9a2e31de06a6a05e400d03e40e00f2f0f2f9e040d4be01100e4004ee211e6d600eeda218e024e60262d2610cee01e1cff06ee00e6a2e01a0030a0a105ee09006a6a006a6a0e0722ee003ee903ee06a6a072e04e9101ee0ceba0aee00eaa00317104ee03eba0e0d00e74e0deba07707715f70700641f1a6eba5e0aa4e5b7703ee00e5b01eeba0,0x11d117115dd51157e10b119a9a2e17b7a7afbdfb10b0b3111d1f310a6f9f0a3e1d11550e106b6b0e01e4b10e5119a110b11511d0116a6a01e78afbfb3307a33130a8a0e010038a2e00eda01e200221e00e26e00e2727be0200770e0ba300a6f8f0a00207202e22e06eda1165e13c112e412217721dada310a6f7f0a1e109e14e04e1721f11001049f9e169cf16e0906a5e12e02166e1720f12eda7e169bf112e4020177210918a10e02e104e400e22e017eeda211b0f6202ee62e026271ff261ae01100e4004ee2102ee602611b0f6deda210e66def60e4d4d7271e422e1b0f44da27722720f661e45f4fdada450f3edad6d671af446718f27712f720e1b0f6eff1b0f60e5a1e411060d0466077071060207022e08e1b0f660044007722110e021d1266001205f3f2244ff0e21210cee605a611e44e28a8a1191e404ee2164e4deda2e22e10e4120e72eda6eefda188471ef471cf1e41106117e8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 := dS 844 [0x92e470352192e4a908035214033f7f6d035214a908bad0352147bad035214a908035214733f785d035214a9086ca5d03521408a5d0352ac140803527ae14a9086c03521450d080352ac1450d08035e8d14a976cea035247035fd2f2147035214233f7032c514a97bbe035214703521023f470352ac5c47186c035217186c03521a908180352ac1a90818c903521a908180351921a90818a5d0352171803521a1a90818035213ba9081803581d21a9081803cc21a971803b821a9708580521475878035214085824d03521408bbd035214758bbd035214081858035212808185803cc214085803b82147185803b8214086c5803524709d03521d87035d8d21d87c903521d877fd03521d8703521d8433f7035215cd872903521d8703521d855d703521d8287035d8d214d8085b03521d877fd035214d80803521d8ec71803521d8703521d8a9709d5803521d80858035d8d21d8085b5803521d808185803521d80831d017d3521731d03521d8731d035214d808035a0d21428080ce035214718035a0d21408017d35a0d217035a0d21d87035a0d214d80838ab0352473808052463829035247a3e035214703e380352473803524f1d738ea032c54738082d352473874e03524738032c514738d0d03524718380352287183803521ec081838ea03524083803521a47183803521a408183803cc214083803b8214738035b821408,0x1803b8215c408035b821a1408f0d035b821408035b8213b4084b035b821408e7d6c035247f4d05214a970352ac455d713e0352ac14080352513f14a908035e9e2ac140803521]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 1836 4232 [0x1bdf4e6be01100e400e206606ee211b0f600eeda2205ee6026269ef26109ee02e1d7f0bee0464f000e1d7f10fee09006a6a0e080e0206ee004ee7103ee070e0ae72e0211ee07e1d6f7e023e0733f6e0772faf0e71710bee05a09ee000ee717e01e7001e75e01a01ee070eee001eedade22f9f7e204ee01a002205ee004ee210001eeda3e2de0710f7e0216ee05a01ee075e02f8f3e071718e01a2e0aaae03eca70ffca1e083e00feeda2f7f6eda21e6d602eeda2205ee602622d8f2621e070e63e0d6be1d5f0622e6106a6a05f6f01456f2f6f00e1d5f10b06ee603c611b0f6720f2e6106a6a0732f0172bf726f02e1d5f15e60b10e064e01107e18b00776e07a00770e01d4f300a6fef0a0e1002e1005e11e04e100d2e011010e07a08e14e077010910e2f1007112e02e60211b0f65a12e00e82e0710782e000eeca00e102111e08805f5f8a8a453f8a0918a11e6005a00ee60860e1720f1161776111b8e19a9a9e11e0880730f0e8a727f8a10918a10e0811661100d4e0110e07e18b009a9a6e07a0e0d0e01d3f300a6fcf0a3e1d116e0501e4b12e08118b110e01e58e01107107016bd6b7d02e1d2f0e50106b6b2e2b2e571e510170e0550e71714e507707b5507a0e5dd5570aa70e503e1d2f6fbf1d2f0e50db513e00e73e06a075e070e074e02e2b779077002004e78e08701e731e07a001e705500ba300a6faf0a0070,0xe7192e3100104400fee70e21216116114118a1661731712123132321d8f0e9a3316610a441e329a210e611720f1168ef121215f8f22466f0e2121221810e61810fbf8a0e49a9a1ec29a277d79a3212e1d8f39161e9a2212e62d261e215a282e19e4166104eeda1e2192e316610e437e216607ee41144ac6e1011691f11e40033030a0a6e1410e419cbcb2e173df11410e80e41660e10e42acac8a9cb906e4008690f840fbf44127f127f440600e417c8a4e40eb0d9f0d9f2e41144ac6e101168ff11e40033030a0a10027e1610e419cbcb2e12119a11d1121e10e8a8e161168ef11e41e2130a0a6e10e4122177211918a10e6111dee003ee48e0ae400447e04400e2002e841e0fbf3e81e43e020020ca1b1b91e813ee49a0e465e86e40200eca0e495e4026e04405ee04eca0be4660e04411e06009a0440069e03040122ae07333e02029e071e021e033d3300ba5e31e1b30082e039e01e28e011010010e400aee2170e810e05e4200aeba3e210e08a8a36021712010010230e2114e31e207e280030e400e27210e03e2774e30014ee80e4021e73e26e021e71e20e72eda00eee201e85e46227722770e265e422771e2778e22e30e830e4321e716ee27e85e42e07711e2602217711e210010230737e211ae300ee207ee007ee71e0ae72e0207ee0703ee06734f0e6006a6a05f7f05c4f465f300f00e6006a6a00dd0dddd9e60,0x3478f3031411e80606080127f9a0207070202e1def391741f12029a9a00808440e9a1e0fbf127f127f3e806060809a9a00e8a6e07020702002ee1ddfeb9006b6b0e8a004724f00690f80e40207c8a4460127f44477f0e40d9f4eb2e81e0fbf04ee80ca1b1b98e803e60e860fbf3e844476f0e41b498668866de86688668862026608a3384338a1e89a0e72eec6e6b21e3830a30a4430bee7231e876360e6bd6b71e127f43e732e1dcf2e71e26322167716182e14e6b74118a8841773e9a22123132321dbf1e7192e3130a10a4430fee70e21216886604ee82e071e80e73e622e01e381e68866003044011ee7231e11e416618e28a8a118a16611e41e29a2e21168e42e246ef4e216215a8210e7c66e4deda0e22e9a673ef662e16e4112e003eedaddada1e20ca292e310010e407e21004ee21882e61e5a6141e600fbf08112e071e60233116e0d68eca0e9a3310010881e3022e6d6e60e5a108805f9f0346df3030a0a147e01e9a1001e9a2e04406002005a0064e0be8a9a9a8a09a9a0030a00ee8a2e9a42e9a01ee127f01daf0e9a3310010441e302e1721f1168ff10fbf3e127f0346cf3031411a1e9a03e800e6080660207070202e1daf391d12029a9a0220308a8a33843304338a9a1771e39a1773325338a5e38e736e25a336331001d03127f127f45e31200221e711a05a067706082e14e6b04112e0664e9a7e01d9f1,0x220e164e16618a112311b11668e108e18a1e00e1b441161660e144323ebeb40a30a37e400e8a9a0e4141e9a8a00d9e41ceda2e2130a10e4309ee211a27a2e10e41771e3129a1d0e7111e411b41de71e3f0e733130a10a4433e72e121212212212121aa77a2e18a441221e3179a107ee06746f3e61eca106a6a05faf01481f306f03e6743f6ca1001bdfcaca1001e6a0e0caca173cf1b3e0110100106a6a00cbd01cbd1ca1bb1b178fcaca10e610e61e100e1480f305f4e102111e1f010e4102010e7109cbcb10e60e1742f2e106a6a0011b01b11b13e0446a0e106e447ff46e16012210201774109cbcb106a6a0e1741f1e15e401b11b12e00aeefa01e1e2f101001044006b6b05e11e1f3efa4447ef0e414166a6a01a13e811e081001e41e070e6a00e6abb0e6a914a1211e01e46a6e127e14e40916a0e1006a0e173df1e15e401b11b10e01e171d11e0f9e13c113c1106a6a0033030a0a10027e1cbcb0e01e10e8a1227e18b119a9a1e11e41e2030a0a6e10e4070e8a18a10e03e141151541be7511515516b44da2e70e10e52e71212122122121210b50e7173ff9a0e71db0e6b7717a7e712e1dff2e70e12e8a8e10b119a9a3e1b7a7a7733130a0a6e18a44120e8a18a11e511ae01100e4006ee211e673ef600eeda21ce010103e269ef2612e9a41e9a01ee127f01def0e9a3310010441e302e1725f11691f10fbf3e127f,0xe4107e102202017731030a0a13e00e0a03e21e00e26e00e2727be0200770e030a0a02e7202e21e03303302e40112e20e7200e0a30a32206e201100e200e212e00e27710e4200e27270e20e101e22e10e01e21162e106e408eda1190a0a130ace1309f100214e06a13e01004eda105e181ce010103e101e22e105e181e474ef2e402215eda1190a0a130ace19a9a1022101d11e041e217e004eeda1e21ba2011010010e407e21002ee2103ee001ee70e21211e0ae72e0205ee073cee01e7000eee70e21217e01a06ee003eedaddada2e0ba09ae011ee77a1077100811e02e717e081e71be01e5f1e719301101001e30030a03e7107e7300140314108ee011010010e400aee21ec626621e606e4deda22106ee61e04400433e06e737e00e3081e7883600304400fee7231e60e03300e25e040403e7330033e00e3080e62e8304400fee7231e070e63e01e4f0e6010440077221021101205fbf22483f0e2121223e00e7001e1e4f1010e26674bf0e611044074af07749f700e1e4f11e6110b100e20e141107eda168e16161e216131e10ae122166112e416eda10a0a130a8e169e100e4611e41b5e4110e611233230a0a3122103e1b0e618a2e144d11222e16141123ebeb1130a6e105e1001e45e20a30a30e4306ee26228e75e20e8a38a30e4320e73e38b8b262e2d1e10b11223e11b48a8a112311b1130a8e160e13e8a0e10e61,0x171e533e7a3e39a1e316e377303e700e3d331e7339a3150030e7a003e3000e8ad8a8a778a8a033404001101608a0818a713667a4e0888a8d08a511515517137a8a078a37a0e0e2f8a0e2f8a110a30a3cb8a8a98a0e2f0e2fde8a16e06a03de08e33e0336e08307a00700705500ba0e3d300dbdb00ee07033e07a2a2a000e2ad2a2a06a02a5e07005007007a7e09e2b02a2a4e8a2e0150db30110100108833d02e31532efb7e30e033fbfb331338a37b037a7a431e07a337317337a3e3ce01100e4004ee219e0101022e673ef6deda210e6751f6226dff20e6202e274ff2611e041e217e009ee21008eeda20110100144304e21662d2d1e108e4001eedaddada3e20110130a10e400fee26e16e0110130a8e13e06a1005eda1e100217e0211e06100ee08eda11910100ce13e0222e00e43e0400660e0411e06601ee00d9f1b1bda0d9fda0440e0be42e623ee800e608898bbbe80de619bf3e84448cf0e41b41b49e605ee41b441b0a30a31e406e426e611e041e217e004eeda1e2192011010010e400bee24e17e41b111b3e10e02e107e119bf0122102017731030a0a11aeefa74cfaefa4448bf0e41412e6a10081000e410044210e00e6a710090e6abb0e6a1e0215a174cf3e12e4111b1b111b5e107e10210031010a130e10e6a1022100811e041e217e004eeda1e2192011010010e400dee24e12e4111b1b1195e11e448af0,0x733]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 := dS 850 [0xd03521718d5d03521718ea0352128081803521f1d718ea03521f1d0818032c514718ea032c514081868d0352140818082d352140833e035214769d03521471869d035214081803521aed718d0d035214081899d03521408035214ed4718035214ed40853e03521471803521a2871803521a128081803521a1d8081803521a1ec081803521123f408f0d03521a471803e9d214718035e9d21408180d1d521471803523b28718035213bec08182fe035214084b03523b471803562e14718032dd2147180352dd214081803581d2128081804e0352140803581d21a14084b03581d214086ad03521a14081803525ae14081803d8e21471803cc2128703cc21a1471803cc21a1408f0d03cc214703cc213b471803cc213b4084b03cc214765d03521a140865d035213b408180352613f1408c903b8214703b81921470fd03b821470388db82147c0d03b8146036bb8146036bb821471803b82128718c903b8214081803b819214081803b82150d71864e03b821408180fd03b8214081803b821223f408180388db82140818fee03b82140818c0d03b814718036bb814718036bb82140803b821a1471803b821a1408f0d03b8214703b8213b471803b8213b4084b03b8214703b881d21471803b881d214086ad03b8214718035b82128081864e03521408180388d52140818036b514718036b5b814081803b821ec718ea03b821408,0x18783521287187803521280818f6d035214081806cd352140843e03521479ad0352147189ad03521408180351921280818035215ad71885d035214081803522ad1408f2e0352147035bdd214718035bdd214081829]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 1880 5060 [0x18a10b0e171e19a9a2e15517e8a51155ce1bc0e11e9a11018a000e8a18a100db0e9a0e511515511e3153fbfbdfbfbdfb1e315510a30a2e350e152e1fb0d9f0d9f18fb193130a0a19a9a1bc9a1d7b9a9a7a17a7a1e9add9a32e1ebf9a9a15512e09a7a7a1e7b7a7a0050707a050d05057b7b09a9a02e8a00fb7a7a0e7b5e7a002ee1eaf7bbafbfb8a8afb2e8a006a4f7a7a0e7b4e7a51e07a0e8a0d9f8aeb8a9a111b7a5115155117e8a9a0a30ade8a009a1e7a9a010e7a00e8a9a8a9ace011010017a7a0e7b01e9f0e9a1010010e7a2e35e17b1e7a1e07a3130a0a19a9a0d05059a9a07a9a1e7a32e1e8f9a9a0151f9a18a8a733020e310010aaf0aaf6a3375bf03733170e31532efb33dae3233726f6a3f033fbfb33171e3756f0e30e12df4e30013311336e16119a9a2e17b017a7a44e38e10880801773e310e01e171e136119a9a2e10440019a9a31012cf1130aae180e1753f0e10880801aaaa714e07a116119cbcb1006c00d0007ee7b00be1e7f30030a000e73007006a2f7a036c1e6b7030a73778a755f8a1e0752f30e7a0730e6c6e7a002e1e7f3ba3008a8a370e371e300fb70e371e37a37a37a7a31e7a337a6e3de8a0031e7a337333e7a2e300d0e7114e7a101ee71e6f0e733130a10e7a30cee710e7a2e72e13e7a1e3179a1133103e36e10b119a9a0e17a7ad7a10e7a1166e38e10e7a002e31007119a11d110e7,0x2e59a517a57a501733174e57a1e6bd6b6b3e316e377303e700e3757f335003038a003e3001171e10efb7a119a9a2e17b7a7a15112cf1130aae176ff0e1766f10efb6b6b18fb17a115117a119a110e1f0f0e18a0e37a3e30e73002e315516c7a3e35e8a0030e7a003e3007a33144f8a3d38a73370e3fb3fb1e1eff0e0a30a2e3144f0e7144f144f8a772af76a9f7a737a7730a737e7a6c7e7a778a76ef8a76bf3765f8a763f30e7a32e1eff3ba3144f144f8a4e7a36c8a3d38a73370e3fb3fb6b8a36b37a6b7b6b7b0e7abe1e7f0e0a30a36c0e76c6c8a7729f76a8f7a76c6c3e6b30a73778a76df8a76af3764f8a762f33e7a0e6b8a7b32e1e7f3ba31e6cfb7a338a7a7b7a7b7735e7a10e6b51551337aebebfb0a7a7afbfb6b0a30a307701e6b7a7a71717776cf00fb7b08a3e7a7b03ae7a2eebba002ebcd1ebc19a9a73ff9ad1519a9a1511515517a17b1b7a1b7b151151d55d1717a8a557a8a8ad0fef8add07ee1eef50e1511727f116a6f1710b10e58a8a18a188a190e8a18a119a9a110b119a9a3e11b7a9e8a1130aae10e9a0e19a1150e8a18a180e8a18a1511ae011010010dfa3d050e9a101001030a2e35e10fafa0e0553130a0a12e507b5507a0e5dd533e1edfd1edf0e50dbdb01ee52e07a1e507b3e01107550707a0e500d10dfa2ad04e1ecf1e50ba110010fafa2e2b0e107550700b0e5116a5f1018a0e0550e8a,0x5e50e7a2e2b5e57b1e7a0e01e52b1b6b2b4e501e7a55d57075502e1f5f0e5d5707552e02e7a050e7a5509a09a0507a7a0550011010017a7a0e7b070dfa77b7b000ee1f4ffa3e100f5e10e7a071d177b7b1e01a0e6b16b100ee571e501eeba01eaa5e501b7006eba4e507707b5507a550aa54ebadba0e50db50e75e5115155171157157eaa519a19a1517717b2a7a17a2a7b15507eeba6e1717187190e715171db171711e144fdeba1eaa1e144f772ff76b0f1a6eba5e7aaa7e7a1e6c5eaa6b7b6b7a6b7b6b7b7a7a02eeba1e6c772ef76aff7a0eaa3e6b1eba1e07a7b7b7a7a7b7b7a7a7b7b7a7a7b7b05eaa78e7a09a056b6b05057b7b0770e7a0deeba0aee6b0e7a01eba0b0b2e9a1551731733153fbfb774ffbfb773ffbd9a1f3f2e9a315510a30a2e39a72e9a1172bf116aaf1fb0aaf0aaf114fffb0b0b3130a0a173ff5e9a772f7e9a112df9a31e1f3f312e57a7a516b6b7a7b5fb2e1b7a03e51efb33530a0a4e1b1e57b01b1e7a0e01eeb2b2e59a51d58a502e17a7a0b119a9a1e16efb3ebeb1130a00ee12e7b119a11d119a11001eeb100dae6b41ae71f2f0e733130a10a4433e72e1212122122121217a77a2e18a441221e3179a1133113e36e10b119a9a1e16bd6b10e7a4e38e18a18a182e30e1758f11557712efb5fb0770057a559a9a0e5337b7a7a5111d1f350ad0a53177177770f58a2e506b6b1e00e1f1fba,0xe04e16009a9a2e09a8e0104e1811ae075ef0109cbcb1004113e06114e00fbf8a8a008a5e07a8a2e08800660e0411e066de01faf1faf8aeb0d9f8a09cb02ee8a06ee09a030a0e09a0100180049af9a9a8a8a0e07a7a09a00e6a1e0d02eeb9a5e09a9a2e1ae01130ace13e06a10e080e0783f0e09cbcb11009a9a006009a9a01ee0110100ce12e08116113e04115e075df0109cbcb100192f0e9a0006ee7b0192f0e9a1010010e7a1e3000e7102e12e7a017a303171771d10e09a9a100ee7a3002e1f9f9a9a10e08b8b6e012df0e9a7e0d9a1f8f2e9a31001030a01e12df309a22e9a11732f116b3f10fafa014ff010b3030a0a1ec9a9a10208187e9a012df9a31e1f8f310e0800e9a80e08021ec9a3e815e04100417ee0c9e800e108730f0e81218b105e80190e8a18a119a9a118b119a9a3e1047e8a1130a0e8a9e10e9a1108111e0880bc0e8a18a10cee00e9a0eee050030a0a1be0760f0e03e1f7fd1f7f1e0ea2aee04e1f6f2e0da02ee022e08b2e06b1f5e050e8a18a18b0e021e09a9a00ee01100100be181101e9a111e050e8a18a10001ee88e01109e8300e106e80193030a0a19a1e814a880411a41e0c769f5e0c881004e1773e10411031130a00ee11e0880bc8a1918a102ee011008e18115e050e8a18a1e19a9a116119a9a3e1047e8a1130ade19a1108116117a114e0880801aaaa710918a13e03e7aae57a7a0e7b,0x2e01100e633171e8a301014330331e13e377304e70e36337313e080030880833774e30060e9a12e0106a2e01033e0110130a1030a1e303e10e018a0601f034a6f3030a0a10e6786fdde6301aff00ee60074e0d00d060e9a101001030a1e3000e7102e101707a017a303171775e61001e6a001a07a071aa77a3002e1fef9a9a13e60e075e07a0e07b0060e078e08e30e03001200330338e01e7333e01e73303e300ee60e9a7e060e9a101001030a1e30669a9a102e106a6a0600f034a4f3030a0a19a9a5e61001e6a00781f01e9a767f754f9a3001c9f9a9a1bb9a9a15e604ee02e631001030a1e305e6000b1018a05fef0349ff3030a0a14e67e9a301e1fdf311e60e0201ee01100ae107e101e18a6e06e160e02be0104e18e0773e31007113e071108ee01101001030a1e305e1018a05fdf0349ef3030a0a19a9a6d69e9a2e310e01acf0e9a006e7b0e9a7e01acf0e9a101001030a1e301acf1acf9a9a102e12e7b0349df3030a0a19a9a1811e081be7b761f7b9a3002e1fcf3910e0dc0e9a0e5115155173173315311e6bdc0e9a3315510a30a2e350e7152e171717a717a313171771810e50e9a784f9a8189a9a11a87a371aa77a3812e1fbf3911edc36331733010010430733170e315311e6b9e377302e73313380030881e01e7336318331e73383e306ee0ebdebeb0e030a0040e06b4f10016a0049bf0fbf08a0e0aeeb8,0x7a071aa7759f31e01e6b002e203f3919e06e1202f0e0d4e07a0e0104e14e077011e01e31007113e07112e01e13e013160e078e07a00660e03072e18e07702e4b12e07116117e0120e024e07a3e07a4e0101e11e00e2311f0e22e18e077010918a1122f110cee00e9a0cee0310f00317102ee01a2e062e090e0bb0e0ea0dee01e201f05ee06b6f5e030ff00317107ee01a9e0bb0e090e020e065e06e160e028e07a4e0104e16e00e3758f3e3100711666e0776e0d6200f2e631001030a01e7d0aee71ec00ee9a0e72e312e62210eda1e2002e230ef220a26029a9a120126602e42e27a2230a0a2e21e60e400e21e70eda8aba5e616164e13311760e174e104407a011dc3103176e104408010e72e4b1de6023ec618ee87300731a8002e62e00e308393bb7e81e30be66e80330df3030a736339a9a33663010143303e37a30112e39e8a0e31e6003088080e3757f4e300ee60078e01104e81e300e106e80330cf3031716de8001a880715a883009881bb88100e9ad2e9a11b1b13110e8a3138a38a2e9a3130a10a30a2e32e9a110b1668a8a18a1602f8a34a7f3130a0a15a0e18167e9a3190e391660e13c2e1661106a00e2f116311031d11fff0e1661130ace18114e6118110e08808011772f756f109cbcb1e19a9a1662e11b45e8a1130aae10e9a0e181160e8a88180e8a771f8a11918a2e18b11773e1045e8a1130aae185e1,0x8987e68a8a6fb3e8a011010010440033030a0a33e8a1e6088080e8a77af1e8a1b8a1b8e0208f8e0ebdebeb0e030aae18110e08eeb0e60067e070077e0207f0e9a101001030a1e3002112102e12e7b034c4f3030a0a15a9a9a11210081008106e9a301e207f313e6a16a1e14efa4c2ffa4b4b16119a9a4e101207a013d31030a0a6e10444a4a016b77df6b2e4b15e06116a1e120e127e12204e8a11224e11e0224c1f0e24e10e00e4020177210918a10aee6a0e9a0aeefa034c0f3030a0a100ee6a001a06a071aa76a30096a6a1bb391002ee6a12100411e081004148abe0710078a001e206f6e6a0bb1e6a8a91efa05e1018a2e0216fafa8a8a4bff0e8a18a2e160e124e104404e8a1130a00ee1018a1e0fa0e8a779f1e8a18a13e070e63e0100106a6a007701e101708b77315f0e7171663e00e7001e205f1012023e1018a08b8a8a75af0e8a18a11e611d12e007eeda6b8f6eda314f6eda1e20d602eeda1e22e10e4020e70e8a18a10e00b20b12e00e3d337e18b1e078ff000aaf0aaf3e0102e17110e04e33e160067e070067e0204f0e9a331001030a1e309a22e9a11733f116b7f1017012df03313f3031715a9a9a100e7187e9a00e79a301e204f315e01e36e161e078ef000aaf0aaf3e0103e7112e0771e30071100711202f00d00700701ee01e203f101001e30030a000e7102e17a03312f3001703171771811e0810e,0x8e6d0e67e0d6209f2e631001030a1e306798f111e3c1d06ad6a0d03d3030a0a103ee9a2e311e61e1d1d1209f11d113e61103c1106a6a0603f0134c8f31030a0a120e12e3c11d010aaf0aaf6a1012df013d31030a0a0e1742f7e1209f209f4e61e11e7b61e11e02e16119a9a4e17b0112107a013d31030a0a6e14a01884108016b77ff6b2e4b1de61eda01101000e1202e20a230e22e03e21e60e400e21e72eda2e00aee8001104e81e305e17b3e8034c6f3030a0a1685e615a5e8001a88071aa883009881bb8814e605ee00e608e800e606e88a8a4c5f0e8a1b8a1b3e600aee8bb0e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 := dS 829 [0x829035fa2140808290521472903521d82808fb29035214281803529e2142808aa78035147aa78035214087803522d14750e7803521408e6d7803214749d7803521408032a214678032a2147780352a2140878035fa21408ab780352140808780521472978035214084b78035212808aa03514287aa780351428087803522d142808e6d78032142808032a2142870352a214280878032a2142808780352a214281893e035214703521e13f47172f035214770e03521470302e214624d0302e21470352147ed7f6d0352147ed08036dd2146f6d036dd2147bed0352147bed06cd35214080805192147290351921408780351921408472f035214786e03521470352141be70391e214685d0391e214773e035214760e035214704a2f352147eed035214703521f13f4776e0352460352b2e46ea08052147ea7803521408f92f035214701a2f35214775e035214775e035214f1d08e5d0352147e5d035214f1d08eae5d03521408032c514287032c514f1d7035214e23f768d032c5147ced0352147082d32191d47082d32c51474bd05214695e03521470a2f0352147082d3215c47d0d096e3521703521c2d6035214c2d7d0d03521c2d7d0d035214c2d089bd0d032147ead0d032147035215cc2d7035214f23f718035fa21280818ab03521718ab035212808180805216180805212871829352128718290352171829035212808,0x805fa2147ab08052147a1d08052128760d080521428080805cb21428080830d0521428081c080521428080801b52142808d2d080521428]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 1953 4589 [0x4e26c1f126602e400e1ecec2230a0a2001e14e41511515511e42e1504ee210ecc59e26e89e27b2f2211a0e2ae0110100104402e1004ee71e607e724e023e70e01010022d20111a200100216886604ee82e071e80e73e622e01e381e68866003044014ee76e611e04700417e02e71be0bb1e719301101001088012ee7104ee0eb7a6febeb0e030a07a3f07a2f0e06bff06a6a004ccf0fbf9a9a0e08eeb4e066e6b00a003030a006ee7300e63e7006601e20cf3302320e0e2f0030e6b012df0e73e30077302333e00e64e07a5f01e20cf3307007a0f079af06bef033e0d000aaf0aaf05e3030173e304e303300103af66794f790f661e03af07bf746f734f666bdf6b9f636f03af03af624f607f07bf5c5f4cbf319f07bf0e3f620bf20bfd03af03afd07bfdd07bfdddd78af669a785f03af03af9a782f07bf9a77bf75cf9a0e6d9ad9a66003af2e6d2e6d1e6007bf6e067a1f2e679ff6799f0e6116bcf106a6a0606f034caf300e3f0e3f3100100a300e3010a31743f6e9a66ce9a3009a9ad1e9a12e600d3e020026e02e631001030a1e306798f66bbf0e61106a10031010a1303ee9a2e3100116615e216611e41e2168e42605fce210b600eeda1e22e10e4120e70e8a18a13e60e1411d7112d120af11da1da11211798f11660e16bbf1106a6a0604f0134c9f31030a0a0e13c11660e106a10031010a130029e120af20af2e6,0x11e0814aead9eea071aa7d70094bbb1bb4b91be05e2a002a0114e9a5e12e7118e0eaea011e0aaaa01030a0a16e04e18e088011e07701030a0a15e07b4f00eaea3e010100e100e10e0210e077121ee0d0becabe072e0d0078ff3e00e5a1e0320f3e030a0a124ee0debabe072e0d0078ef3e00e5a000eaa3e0317123ee01e7ce012ee7120ee04e71e04e71de01a001eaa9e077007700770eee00e9a00ee023e06c5f3e02231ff0e212102ee01a8e09a9a0e090e020e061dee01a4e012ff12ff0be27b2f224e09e229ee01a0e01a01ee00eba0e098e07001eaa771e07e708ee0678df5e66c4f62e5c08eeba08ee011010010e400e20678cf62e21107e20221eaa4e2100e21ec621e621e606e46e211a223eba0e20bee0110100106a6a00e701e60e105e70771eaa4e71ce610040e7001a779eba0e7911dee01aae01ace07b2f029e09e702e61e22e01e60e400e2002ee6020be231ef5e22e621e606e47e28b5eda0e2ec622e68681e127f1e8d1eec27661e4220df9a9ada8668127f44da277229a662735f626c2f81e4ecdada31bf3eda200ee604400410069a9a04662e09a7300711a9a0060207026e0bb1e9a19361e9a66010010441e300e611e029a9a122e6116c1f10120ec2231af0e21211e85e471e2779eda8a1e81e46e26be231df5e266886c2f8220eec66e44e21eec5eda4e26e64e46777e215eda65e202e231cf221e6,0x71f3030a0a10e6a94e4a900eeba2e90e4a9aa7797793f76a76a791e4a1a4eba7916eefa6b6b91e190e1918e4a1916b18e6a171919e4a2e20ff6a0e93e6a7e070078e6a0e9a1010010441e3221128efa22570f0e2121221811e081001e41e00e730099a9a6a6a391000e21611e6be070e64e0110100106a6a0077000e10110e01101708b77327f0e7171ce61004148a000e8b071aa7d70098abb1bb8a910bee011010010e400e200e62be61e422109eda22191e2110211000ee214e8bbe070074e01101001088007700e1081008101708b77326f0e7171007a1210081000e71001e8000e8b071aa7d7002eca8a912e07a2214e02210083e42e23e008eeda2e29110010e409e21008be219e00eca004403e8b2044208bdada325f1eda29be5a0e0808020804ee62e07e6044007706791f5e644208bdada324f3eda0bee0790f3e00eca5e0323f01ee010a318e07b6f001e5c6e0caca00caca00caca00caca5e010e01e11e0322f015e07110e088011e07701030a0a15e07b5f00eaea3e010100e100e10e0211e07123ee0de7107ee01a2e063e70077007725ee01e5a8e01a008eba0e09ae023e01eaa7e209ee011010010e400e2009a08ee2100e215a5a210082100606e4deda0e2be05e2a002a011e00e19a5e1ea110e05a5a1105a11ae01713be070077e01e20ef1010010eea0077000e9a3e12eea77321f0e71710e715a1002,0x15ee008eeda2e096e07e23e0be2108ee011010010e400e2000e1011000ee214e621e610e05e4deda2214e60004ee3b04e215f0e6014e3b000e10111e03b3b0e214f2e3b57cf3b1e4b12e6100215e3b3e214f3e3b071aa3bd3b0094bbb1bb4b914e6a5e4a05eeba1e4a1eaa213f213f76a76a76c6f1e4a1a6eba05ee6a1e4a1e212f8efa6b6b4b1e6a3e14a4a0e6a4e4a0e6b16b1ce6a14a4e6a4e4a2e212f6a6a14a4a18ce6014ee8c0bb1e9a19360e9a1010010881e304e60e9a0e62e119bf3e8c0357af3030a0a101ee81b111b64e10e02e11e081163e119bf013e8c0137bcf31030a0a13e51a1a851e800eeba585581e1a87787795f757573e1a6eba09ee851159e82e10e5114a4a5e811a0e6b16b150e8d7e814a886e1a0e82e211f8815514e60044e60077e060e9a1010010441e3221123e12e7b22579f0e2121225e61001e41e00e730099a9a1bb3917e6441eda3e201000e1202e20a23221e03e21e60e405eda0e01e221ee0794f3e00eca3e01e6a3e0577fce01e6a4e01cbeb100ee06a6a6e10e06a112110e0576f0100882e19e01e6a114e0141402ee0106a6a5e01e6a110e0575f018e088011e01e6a114e0d0109cbcb11bee006ee212e05a7e067e0deda1e209ee01e210f0eee0573f01e4b1de04a2e062e01a2e0aa2e090e0bb0e003ee6a00217e073007de6a1e9a19301101001030a1e32e0215a0e9aaefa035,0x6e60e00e4f1006a6a00608f05c8f1590f34cf582f347f00e67d2f5e615e0e4f17d1f07d0f06a15c6a7cdf6a005c07ccf05c6f17c8f7c7f7c3f7bef001e6d0e60100106a6a00dd0d17d4fdd1ca1bbd21af21afbb12e61798f110e61e100e1581f346f2e122e102117cff010e4102010e7100e219f102e1742f2e1660e106a101349f10219f219f14b1e01e1d1d1218f0e11e61e1011358ff30e1661108117cef010e81080137c2f31030a0a0e1742f5e1218f218f12ee0d0be217f7e07cff2e01acf00797f5e01acf1e0580f000e217f11bee0d01e217f04b0111e01179ef110e01e10058ef01d0e1d112e02e1acf111e07c1f0100e217f18e06a6a105e19eead11e108f14b6a111e6a1179df110e6a1e11eea58dfea141108113e6a1102c110e01eea7c0fea100b8f0d9f0d9f1be0d01e107f04b0111e01179cf110e01e10021108116e02c110e0eaea0100e107f1be05105109e50ea1e50d6e072e535cf55d3e500d10ea30d5be216f101001030a2e3755070dc55796f3e500dc10eaea0e0553130a0a19e02334eea3308336e05a031e070050070eaeabe033d3300ba8e30700ea300dc2e0336e1ea11dd11d1551d11e216f14b5111e51179bf110e51e10e0553170e1d11550e12edc11d01eadea11e030a0a100349f0eea1001d11ead216f0e301e3730edc0ea0010eee05a0dee057ef000eca107ee01a2e0aa2e02eca0e08,0xf58cf34bf1e4b12e1acf1001e1f11e03b14a07e9f07e8f17e4f7ddf7e2f7dcf004e217f1ce00e217f0100ea001eea9e0217f217f0eaea5e0eaea2e0599f058bf5e03eea4e07e3f07e1f00e217febde00e217f010e03e6a01e103eeea1e108f16a16a6a15eea1e1aaf0e10e6a117eea598fea58afea1e4b141818c16a1410e6a1814aea1acf4eea7e0fea7dffea412e108f4b100f16a6a1015e0597f018e0eaea011e07def02e4b17e01acf00ea0e0d02e4b06a1041ae01e107f1010010eea01e1a9f0e10e0111eea01e4b100818c100211e0814aead4eea002e107f4bda10e008eeea0dbdbeaea0dcdceaea1b0e10e011334ff36e1d013eea01731030a0a8e1d01eaea6a10dcea1e4b13e03edcea5ea557bbf07eeba1eaadcdc75757dc1e6b1a6eba2e5115155151151551deaead00ee216f4b1edc0e10e511638f637feaea625f1eaea51db34efdb34af1e4b12edc151712edc1ddddeaeadeadead11eea2e216f4bba15510110100106a6a051151552eea116e216fea335e02eea5c9f3134ef334af103377007dead8eea731ea0130a0a303ee021cf21cf06a6a5e03e6a0e0593f0585f8e01e6a1e03e6a4e07cbf07c6f0eb0d9f0d9feb9e021bf21bf7a0f079af3e00e5f1e034df0348f007d3f2e03e0e5f0e01eea1e07707bff030a0a37e0d00eaea2e021bf21bf04b0e0349f0e010e02349f1e07104e604ee0679ff6799f,0x100a3037fcf37f8f3017f6f0a7f5f31178f9a9a121ff67e9ad1e9a104ee07f3f337d9f3006d1f03ba33d331e02e30a109f338e06a6a01e313d1be0ca334e5c3309a339e0d01e5c0e00e37f2f337d8f3006d0fd33103ba33d331e04e30a5e11eeb1e37f1f1e17d7f5e1178f11011011ca110119a9a4e106a6a000e3d31e11c9f3e312e30a0a0d3f0d3f0e0acb1e0d9f1e0a10cf0a0a7d4f0a0d4f0d3f6cff60df0ada0a0ad1e0a0e133121af0a0a00a0a9a9a0a0a01bdf10a0e00a106a6a003303311332b2b0e32b1eeb1e3ca33033033178f3309a33103310030178f1306a301e37f0f37eff337d6f37d5f3103f2b6cef60cf30a0ada33d1e3111e3135e11e0d9f1e0a7e10baf3e0a0e1310cf1109a0e103e10010e6a10e013d30e10a0a103ee021ef21ef06a6a07a3f07a2f2e06ccf0e06a012020e05a1f059df0e00fbf07eef006ccf5e06a6a011e01e6a014e0eb0d9f0d9feb09ee0667a1f5e60016cbf1006a6a0060bf05cbf159ff353f59bf351f03e6743f67edf1001bdf66cbf5e61000e6a10e01356f7ecf7ebf13e0110100106a6a00dd0d110cfdd110cf10cfbb11e10cf5e1411d7112d14e21df161120e13e61e1011359ef31742f110e05a11660e10810031010a131e1dda0e303349f032e3f011352f011006abe07113e02119e071e021e3d3300ba5e3be19e0ae217f01e1acf0e10e01160af05caf4b59af350,0x29ee07a6f5e06d3f3e01e6a3e05a5f0e07fef6e00e6a0e01e6a4e0eb0d9feb0d9f0eee07a5f5e06d2f5e0354fce0337faf0e30a30ade0d001e5c7e0356f0e05c6f0e0ca0e0bb02e600d00ee01e67daf0e60eca106a6a060ef035a2f309931]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 := dS 118 [0xb62f0352147f82f0352147037f2f2146016d52146e82f03521470ea2f35214703e0d51428708078d5214718d0805214760d080521470805cb21470830d0521471c080521470801b52147d2d08052147]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1387) (nx := stop_x_7) (dH stop_P 2048 812 [0xbb3226f30ba300ba0a00a3003ebb80ef1ebb0a009a39a300ca2a1e0ca3d0bb7e5cbbbbd0ebbdbbbb300ee09a39a300ca31e0ca2a03ee5c00bbbb3225f7adf0e225f0748f73af006d9f6c8f0fafa0dd5cdf3359f3dd5c03357f30225f225f3224f30ba300ba0a00a33e0bb30bb380df30a3804f0a2e1b111b12b2b11e32b2b313087f3eb223f7acf0e223f11739f116d8f1eb0d1f0d1f1612f087f35a9f31019a19a101ca10101ca10eb6a16aeb015c0d35cdf3ddd301bbbb11e32b2b313bb3bb3d3d3bb80cfbbbb805f3bb1805f222f30d3f0a0acb1e0d9f0eaccb2e0a086f0acb0aac0a086f0d4f7abf1e0d4fcb738f0d3f0d3f6d7fac63bfacac627f611f086f0a5a8f0a086fbbbb0a10cf0a0adaaebbd2ebb0a60bb0a9a0ad9abb0a00a1bdfcabbbb00a60bbbbca0a0bb6a0a6abb00a0bbbb0ad0a00a222f1ebb0a2b33051f1eeb03bf2b2beb1e31e2b3085f3eb03d9ad32e222f3ca360d2b2e222f2b036aeb6a30eb03d3359f303103f7aaf0e103f051f747f737f2b2b6d6f6c7feb03bf03bfeb610f085f35a7f3085f0ebb103f103f3222f33da2b2b222f222f2b3bb3bb1e3805f220f3d3bbbb803fbbbb2e1b111b11b1b11e0a11b0a10aac0a0caf221f7a9f0e221f11736f116d5fac63afacac160ff0caf0a5a6f0a1cebbd3ebbdbbbb019a19a101ca10101ca1d0bbbb6a15c6abbbb015c01ebbddbb0a01220f1ebb0a,0x2ee61e22e05e60e4002ee21eaa5e2601e2ec621e621e606e47e21a223eba0e20bee01104e800aee71ce610040e7001a1e715a3e78877881ce0aeaa05e606a6a007705e606a701a4eba791e605ee05e606a6a0bbdbb05e606a6a0613f05cef5b4f35df0caca229f229f13ee00aee7107ee01a2e063e70077007726ee067e01a8e01a007ebadba01eba9ae23e01eaa7e221ee07fff0be228fbe072e07dbf007b1f5e06ddf1e035bf3e030a0a325ee07b0f5e06dcf000e5c2e05aff1e0d0d9e0bb6e06a6a33bb3bb08ee07aff5e06dbf5e05aefce06ebb0a01ee05c5c2e0d2e0d0e0d0e06a3e004ee5c0227f7aef0e227f0cb73bf006dafcb2e5c03358f30bb]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 := (stop_d_8_0 ++ (stop_d_8_1 ++ (stop_d_8_2 ++ (stop_d_8_3 ++ (stop_d_8_4 ++ (stop_d_8_5 ++ (stop_d_8_6 ++ (stop_d_8_7 ++ (stop_d_8_8 ++ (stop_d_8_9 ++ (stop_d_8_10 ++ stop_d_8_11)))))))))))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 (LevelN_append stop_l_8_10 stop_l_8_11)))))))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 1115 = stop_d_8.length := by decide +kernel
def stop_d_9_0 := dS 835 [0x349214603549214770349214770354921408387352147387035214080a590352140859035214280818590352140859035214a9085958035214083859035214085903521894085970352140803521463d70b1d352147035212ed470aba03521408ba035214280818ba03521408ba035214a90858ba0352140838ba03521408ba0352189408ba7035214080352146ed7dbd035214703521c2e47039c21460aa8032147a80321428718a8032147a803214a97a85803214738a8032147a803218947a870321470ab903521408b9035214280818b903521408b9035214a908b9580352140838b903521408b90352189408b970352140865d035214703521445d7b903521445d0803536d2147b903536d21408ded035214703521b7d47b903521b7d408dad03521470a03621470362142875b0362147c90362147036192147f8036214703621450d79b0362147f903621470362191d4703696214702d03621473903614603486146034862147180362147036214a9758036214738036214703621894770362147590362147ba03621470a03562140803562142808f80352147f803562140803521450d79b0352147f90352147f90356214080352191d470356921470356962140803548146035486147036214ec7ea0362147036215c47180356214080356214a9085803562140838035621408035621894087035621408b90362147]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 1115) (nx := stop_x_8) (dH stop_P 694 7334 [0x7a7a20b0e20b0b8a22e2f22c8f8e7a2bbf0e7a220a23228ad8a2e0f3d8a2c6f34e7a30e8b30e7a2aa7d30e0b1e7a22e14af3ba30b0b8a27a2d2e2d28a338ade460e21a0e2aa0e21a2e2d9a21e0b61e260e2d20efc2e4d422aa0e21a0e2aa0e21a1e72277227722775e410eeda221e76e20b0b3e25efc9e28a8d85e422d0e260e2d61e25a8220ecc2e4d40e72277227722775e402eeda2e29221e74e2bc22e1f3e27ecc9e20b0b1e2dd1e21a4e40e21a0e25a0e260e21a0e21a0e2aa0e2aa0e21a5eda3e20d0d8e02ad2ad200d5a220060205a2a2e5b46a2d0d055b5b0d050dd7055d59e5b2baf5b20aee077f5b5b22d20d0e202bff2bef8e5b2baf0e5b2eda0b0d0d00b02204a00e404a01a1ad2a0e5b0aa750aa7d01a2503e077fd077fd2bba01a2bff2bef22d2200b2e025b9e42e022d0e2005a0e2622062201a2e26020e0d5a220e12ff41e2d00e72277220aa2201a220aa2201a1e722775e410eeda221e7be22c7f225e12ff9e2dbd8dd81e1a1e862ddd2dbdb5a8226dd6227e1ad1ad4db0e1ad1a1a2d91e1add9e1a2b9f1a20aee22bf1a1a2db2d2dbdb222bff2befd22ae1a2b9f0e1a0eda29dbdbd8dd0b80e24a1ad5e1a85b5bdd0e1a2aa797aa1ad1e1a22e22bf9ba85bdd22afdd22af44a44a44a44a05eeba4a444a1eaa2d222af4d4d1e41a1a2eba0b0eaad0eaad0eaadaaaa74a20e1aaaaa41a5ebaaaaa71a1a2,0xe6044007702e6cc2e62cff62e12ff6eba0e5ad5a81e1a1e860e5ad2e5a88e1a82e5a7e1a6822df5a1a05eeca5a5a80e1a812cf302f2f5f12cf0e5a2d8f5a3e1a865a4e1a22ff1a80eca92ad2ad2a81e1a1e8aaaadaaaa212cf2eaa31df0eaa225e1a316f1aaa40b2ad2ad2a0b80e24e1a86aadaaaa1a1aaaaa1a1aaaaa90e1a0eaa8e1a2eaa91e1a1eaa1e1a0eeeba81a1eaa1a1a22301f22a222a2281e4880e25b2a4e1aaaaa0e1a0eba296cdd6c03ee4aaa1ade22efaa1a6c300f2f4f6c2f0f2e8f2d7f2cef2e4a1aaa22efaa1a0e22efba6cdd6caaaadaaaa26c0eaad0eaadaa5e4a0e1aaaaa4a4aaaaa4a4aaaaa4a4aaaaa4a4aaaaa6e4adebaaa2e4a1eaa4a4a222fff26c22e7f22cdf7e4aaaaa0e4a2eba1a1aaad2eaadaa1e0b1aaaaa71a74aaa1a4a1a4a1a4a1a4a1eaa70e0b4eaa760beeba4a1a1a4a1eaadaad3eaad70b2fef1e0b72e6f72ccf71a74a1a1a2eba131f9d91a4a1a4a1a4a1a91eaa76ceba2e94a1a1a9aa77972fdf7131f72e5f2e4f72cbf971a74a1a1a0eba790b0eaadaaaa70e4ad4aaa1e1c1a0eaa7076fceba0eaad1eaadd3eaadaaaa70b2e51a1a554a1a51aaaaa71a74aaa1a554a7eaa722df3eaa575a07eeba4a1a1a4a1eaa72fcf75daad3eaad772e3f572caf2c9f71a74a1a1a2eba0b8a3d38a5e7a0b6227a3d9a2263d26d62dd5e7ad7ad43e0bd0b1e7ad0e7ad8e7a2bbf7a20aee14af,0xaf0e0324f5a321f2a2e9cea6a331bf0319f0aad701a520aa51e9c202e0b050310f00e58e9c2bcf9c3dd14ee178f9c9c0dd2d2e0f020dddd0b306f0e0b02f3f2ecf002d5f2d4f8e9c2bcf0e9c030a0a30e0bd0b0b5e7a0bce7a6e230fba5e7a0e0b2f6f0b0b2f2f2ebf2d9f2d3f3e7aaa0b7a7a0e230fba0eaa5ad69a6d5a9a8e7aaaaa0e0b0e7a3e230fba9a0b0b7a7a2e0b2a2ad2a2a5e7a3eaa20b0b0eaa329f0eaa320faa5e7a318f7a1eaa0e7a0eaa0e7aaaaa7a7aaaaa7e7a08eeba37a1eaa7a7a0e23222a22a22d2f7e7aaaaa0e7a220a23222ad2a328f2ad2a31ff34e7a30e0b30e7a5eaa1e7a5eba30b2a2e7a3aa7aaa6aa5a2625aaa1e0b1aaa1aaaaa21a24aaa7efcaaaa22e0b0ceeba2770e8b20b305f1e0b22eaf22d1f2efc6eba0e5a81ecc1e872725a5a00eeba44927722304f2122f5a2e9f0e5a82ecc4eba290b61e5add3e5a84a4a5a41a21a1a9eba5a5a212ff5a202ee6aa2e62e02e133f2e606a6a00aaaa01e62f1f2e62e5b0aa133faa00e133fba7e604a6601a6601a0e60076faa0e603e133fd133f0e601a6601a6600d0d7e0aaaadaaaa206eaa31dfaa0e5b6a0eaa2317f0aa055b5baaaa050eaa705aaaa58e5b10eeba22303f20220202d0f7e5baaaa0e5b2eba0b0d0d00b02204a00e404a01aaa31dfaa0e5b5eaa01a254ebadbadbaba01a2d0f2e5b0be62e01a61a1e604a64a2e03eaa3e6deba2,0x1a21a44a21c2aa2aa21a22e234f9ba2235f383f25d5d555bd5b55b55d5dd5dd5d5ddd5b5bdd01ee077f5dd5ddd382f5361f360f358f5b5b34bf0e5b1e077f0b5d5d50b5235f382f54ad1e5b4a5dddd3e077fd077fd077fba522bf361f360f0b5d5d20b2e5382f077f54d451a44a21a24a4454d2d25aa21a2aa21c22d54dd4d44d4ae235f556e3a2d25383f234f2d2d5370f36ff36ef1e412ff12ff2e3adbd9dd91ad1adb1ad1a9dbdddbd9ddd9dd1a1add00ee22bf9dbdbdddbdb36af9361f360fddd357f356f1a1a34af349f0e1a0e22bf9dbdbd9dd0b9234fd9d4add1a1a1c1ad1a4a9dddd2e22bf9ba9077fdd13cfdd13cf4a4a1c1c1e4a1c1c4a4a2d213cf2d2d1c1c0e4a44e233f6e3a2d213cfd2d2dd1c1c1e4a41a1a2e3a0b0e4ad0e4ad0e4ad2e4a1c1c2aa20e1a22e233f4a4a21a1a21e9fdd1e9f5e4a4d41e9f4d4d1c1c0e4a44e232f6e3a4d41e9fd4d4dd4a2e1c0e1a2e3a0b0e4ad0e4ad0e4ad2e4a40e1a42e232f4a4a3a1a1a40e0b343f0b0b8e09a39a300836032bf0e05a8322f82e139f88331cf031af02e0b050900e58e139f2bdf139f308ee231f390033082edf002d6f88e139f2bdf0e139f030a0a30b343f0e0b04a040404a06d005a28362005a31ff831a250aa790aa7501a2902e231f0ba3d023202c6f3343f4e0bd0e0b0404a0404a6e0aad2360328f06023ddd30b0b334f0b331f3e0b05a36032,0xf1e412ff12ff2e3a12cfd9dd91ad1a12cf1ad1a9aadaa12cfaaaa3faf3f9fd0eaa3eef1a1a3e9f3e0f12cf12cfd9dd0b9aaaa94ad1e1a4a9133fdd06ee22ff9ba912cf3d5f3bef12cf3b4f93a1f388f387f935bf1a1a34ef2e1a077f3a1f1cd22bf90e22ff915dfdd15df5e4a5eaa1a02eeba0eaa3a3a23d4f215df43a0f4376f1e41a1a2e3a0b0eaad0eaad0eaadaaaa222ef4a7ebaaaaa20e1a2144fdd144faadaa144faadaad4e237f2eba144f3d3f3bdf144f3b3f39ff386f375f0e1a0e237fba4e1c1a22ef6e1c1a6cdd6caadaa6caadaad6c4ad4ad4ad4a0e1c00ee22ef4a6c3d2f3bcf6c3b2f39ef385f374f2e1cd4a0e22efba6cdd6c1c4a4a1c1c4a4a1c1c4a4a1c1c0e4a4d46caadaadaa1e1c1a1aaa40b0e4ad0e4ad0e4ad0e4aaaaa41a1a40aee22ef4a4a3a43d1f46c439df4373f4a1e1c4a4a6e1c4a4a2e3a0e0bd3e0b7ad7ad0e0bd0b0bdddddd7a7add01ee14af0e0b3bbf0e0b3b1f39cf384f372f35af7a7a34df0e7a1e14af0b3bbf0bdd397fddd36dfd4ad1e7a4ad14ffd14ffd5e14af0e0b3bbf0b0bdd3aff238df2dd1e0b1a44a21a24a41e0b4d4daa21a22e0bd1e0b4d4d4d44d4ce236f6e3a2e0bd1e0b439bf4371f1e4fcfc2e3abc9d94d4bc4d492d2bc2dd2d94d44d40e234f1e93e3a229bc2d2bcbc39af399f398f383f236af9359f0e434cf4cccc0e3a290bbcdbcd2dddd0b222bf36af94a4,0xd0e4ad3e4ad0e4aaa0e4a2e14cf0e4ad0e4ad0e4a1e52e1c3e4a542af41df5419f55401f1c1c1e4ade239f53dbf3c2f53b8f5537df4a0e1c4a4a0e1a1e239f0b0e4ad4a4a51a2e4ad4aaa5aa4a4a52e239f0e4ad0e4ad4a4a5158f9d94e4a1c1c1a1a0b0e4ad4a4a91a2e4a158f429f41cf158f9412f406f91c1c3e4ad4aaa4a4a906ee238f9158f3daf3c1f158f93a7f38bf93e4ad4ad4a4a90e1a0e238f90e0bd3e0b7ad7ad0b0eaa0e0baa411faa400faa3f0f7aaa3ebf3e2f8e230f7a7a2eba0e0b3c0f0b0b3b7f3a6f38af37cf35df7a7a350f0e7a0e230fba0eaadd40ffddd3fefd4ad1e7a4ad0e0b3e230fbaba0b0b7a7a1e0baa0baad2eaadaa1e0b1caa1a2eaadaa4a41e0b4d4d3eaa0b0b0aeeba2e3a1eaa313faa312f20b3d9f1e0b43a5f437bf1e4fcfc2e3a122f9d94d4122f4d491eba410fceba1e93e3a22923d8f2122f23a4f3a3f237af91e4cccc0e3a290b0b1eaadd0eaa222ffaa9d4aaa41a21c1a9eba0eaa30cf30bfaa25d5d555bd5b55b55daadaa5d1eaa3faf3f9faa3eff5baa3eaf3e1f8e133f5b5b2eba53d7f3bff53b6f3b5f5389f5379f35cf5b5b34ff0e5b0e133fba0b5d5d50b5aaaa54ad1e5b4a522ff3faf3f9f3e133fd133fd133fba522bf379f1a51cd077f5aaaadaaaa20b2e5aa133f54d451caa1a2eaadaa4a4454d8eba3fff04eeba556e3a23d6f25309faa308f223a2f54378f377,0xaaa5e422b8f1e2aaaa22aaaa0e210e5a81ecc1e860e5ad2e5a84a41a21a5a5a2aa2aa25a82aa81e425a262aa03eeca5a5a22aaaa22d217cf5ad0e5a81e45a21a2620eccdada2b7f1eda291e14e418b0e2d22174e422116eeba18ee2aaaa222eaa0e215a86e4160e22b7f1e2aaaa0e290e2107ee05e606a6a007705e62e5b6eba7e604a6601a660076faa60076f2ebadba0e601ade62e01a1e604a6e0aa1e601a0aa0e63e02e23af1e60ba2e604400aaaa066205a1e601a2e6d62e12ffdada2b6f1eda2ba22d2208b2e0779e42e010eeba110010e4013ee210aaaa221005a1e24eaa2e40e2022b6f1e2aaaa22aaaa10e00e5a81e1a1e8ceba90e5a81e1a87787d717bf5a5a73e1a4eba7960e5ad2e5a84a1a5a5e1a722df5eba5a5a75b5a70e0b448f3e0b595590e0b59415f55405f93f7f3f2f139f139f3edf3e4fce231f90e0b593aaf55381f935ff139f139f352f0e139f0e231f90b448f0e0b54a51a91a54a9d5aa9aa53fef92e231f5ba9d53aff9d536df9448f4e0bd0e0b59c9c4a51a54ad0e0b59c55430faad40ff5aa5dd0b42bf0e0b541bf414f55404f403f3f6f3f1f9c9c3ecf3e3fdd0aee178f0bafdddd397f538df5dddd0b3dcf0e0b53baf3a9f55380f37ff35ef9c9c351f0e9c0e178f0baf1e0b1c7e4a1e0b41af413f408f402f1c1c1e4a01ee14cf1e0b3b9f3a8f38cf37ef4a0e1c4a4a0e1a1e14cf1a4a4a,0x2e23ff21d1f17a7a0e21d146bf1d1462f18e7a271aa7d3212e23ff3ba18b8b167618e7a127a2d1e21d2e1ce4104eeda1e21ba2e3130a10e437e218b03ee218b1e2772216221622775e410b1e27722770e22e14e4102eeda11e42e20e1181f446cf8e48e2123bf8b1e2dd0e211a4e4deda4e2772216221622775e41234f1e27722770e2112ff2210d0dbe070073e05e23ef01044007700e10d0e2145ef13e5b22baf20221210145df1458f100452f5a210060205a1006a16a200077f5b2baf22e23ef2ca10e08b0d0d08b02208e5b070aa7d0203e23efd23efd2bba01a45ef11a75a14e5b1670022d2208b2e025b9e42e008eeda1e20ba110010e40ce2463fde2107722100cc1e210e0771e40e200235f1e277227710011d1d111e1a88417112712771e425e23df1b11e1a277217ef0e117ef12145ef1d215e1a22b9f28221218b1d1d18b12214a1ad9e1a271aa7d7212e23df4bba15bd16145cf1457f1615a8216144ff6216e1a122bf1a2b9f22e23df2911e1a82166712e1a8718b9a9a8b5e7a03eeba1e7a1eaa77a78b7d7d2e7a6ebafcaaaa5aaa676aa5a77aaa1a71aaaaa70b5ebaaaaa78b2eaa6d5a2625ad8b9a9a8bdefcaa21a2aa262aaaa2aaaa2aa2aa1e42ce23cfbafc44ba2aaaa2621a22e23bfd0e23bf8b2d2d2efcdada2b8f1eda2ba772d1e21d2e1ce410ceeba2e312a2a10e4313ee2161e24eaa0e2aaaa22a,0xbeefc3a20bfc20a2f8d81ecc1e80e244f1e0c2e3a2d20a2f49ff49ef49df494f2487f85e3a14ff0a2fd0a2fd2dddd8b21a487f84a41a21a44a22e244f3a0c2f212ff494f203eecc3a2234f4ecc21a20d0d7e07e186f0e5b00dd0ddd493f0485f484f0e5b01e186f04ee5b0077f5b5b8b0d0d08b012ff493f04a01a01a04a03e186fd186fd186f0c2f01a485f484f365f5bd08b0d0d08b2e0493f5b2e01a04a01a04a2e0ae243f003a04402d20494fcc2d2d048df48cf48bf5e3a0bee12ff3a0235f12ff2096fd8dd81e1a1e85e242f0c81e1a096fdd096f487f8485f484fddd1e1a0e242f0c096f096fd8dd8b8ccd84a1ad5e1a82e242f0c0c2f85bdd04ee1a822bf1a1a394fd1a823bf23bf0481f08b05ee011010010881e302e146ef11465f13e139f02bdf30030a0a1009a19a100811e081001e8000b0b2bdf32e241f3910e09c481f08b8b04a040404a0207070202e241f0ba1d02121462f167005a28162005a781481f4e23bfd0e23bf0404a0404a6e07020702ae0ddbe240f101001030a1e30dd2146bf021ddd123bf476f0e23bf1146df11464f13e9c02bcf30030a0a1dd2160706020aad71009a19a1005a11e05a1001eea000b0b2bcf32e240f3ca10e023bf11d113e7a41731712123132321e23ff33130a17a441e38b8b0e218b2e14e7a2bbf7a7a221210b6217a1459f9a2161453f1616144df14e7a10b7a2bbf2,0x1215e0ccae012ff12ff2e44c2f3e4004400440e0d0d0006ee1a05e24bf014e1a000e100410e0403b7e1a34af1a349f401e24bf4101d1d1004410e3bce1ad1ad8002e24bf4b232f10e063b3b04cdf0605a840604c9f63e3b1a1a2e3b4c1f3b3b0802e24bf4901e1a84166002e1a8004a7a0605a0605a2e016ee4a0de249f4e4a0601a42e24afd0e24af0400d4a0efc0e4a44348f401e249f1e03e4a0e5aae00eca080084e4a44d405ad0e5a82e4a44347f40caca4965a5a0d0601e4a01a065a5a01a5a5a0aa5eca5a5a41a5a5a4601a44e62e019ee4a02e248f1e60ba2e64e4a00e605a1e601a2e6d64a0e12ff0e4a44346f401e248f192fdd192f05ee4a4e247fba5e4a192fdd192fdddd5e1c4a4a0e247fba14ff14ff04bef08b6e00e14ff0800808800e14ff084a3f00492f808800e246f0c04ee139f00b139f139f9c4bef08b8b04a01a01a04a02e246f00c2f8d04a8f8d048af82e139f01a04bef4e14ffd0e14ff01a04a01a04a6e0dd03ee0c2f0eaea0dd49cf0496f0dd14ff4b7f0e14ff04abf4a2f00491f490f0eaea01e0c2f0cee9c00b9c9c0e14ffd14ff8b5e7a7e188f1e7a0e14ff4acf14ff8b8b4aaf4a1f495f48ff1e7a1e188f05ee7a0b7a7a14ff4acf14ffdd49cfddd48afd5e7a5e188f0e8b0b7a0b7a4acf14ff14ffdd4a8f2496f2dd0e14ff8bdefcce245f2e3a2e14ffd0e14ff8b3a4a0f3a48ef5e3a0,0xd4e7a355f7a01e255f5a5a0d3e05a5abe1a3e05eca084e1a065a5a0d0601e4a1a5aae1a5eca5a5a80dd05a80d05e1a354f1a00eca91a8600e1a89e60011ee4a0e63e0ae254f2e64e4a00e601a1e601a6d2e64e4a353f4a01e254f24ee04d4f002e139f1e0352f000e253f101ee0139f139f2e04c8f2e02e253f0e0807ee00e253f0e0232f0e040e04d2f060e05a0e060e05a25ee0d0be252fbe0d042e0d0d004ddf5e04d3f002e9c1e0351f000e252f1d0e060e060e04a04ee09c9c2e04c7f2e02e252f0e06a0024af00d0006ee7a01e251f1010014e7a000e4102e17b4e7a4434df0e41410b6407a04cef9a40604ccf06062e7b7a7a2e7b4c6f7b7b7a7a02e251f7b7b07a7a0e41d10e014d2f10e7bce7ad7ad7a002e251f4b232f10e060608e7a047a1044101d11e004ee418e020020250f1e41232f401101001be41000ee40e212124ff441609a440644060619bf19bf022fcfc2e44c5f3e419bf19bf0e4da0e4104ee020020011010014e4000e10e000ee434cf442024ef24ef442161e1f1e1f440644060608022cccc2e44c4f3e41e1f1e1f0e490e4124af01e4dd41001ace42002e24ef4410e012ff4410dee02e24df01ee043e02e5b004434bf0e41415e04cbf2e064e05b5b2e04c3f2e02e24df0e06aae04a2e01a2e01a2e0d2e03e24dfd24df1e01a001a0e060e01a0e0627ee02e24cf2e0232f2e0be43e0ae40e2,0xe020e04f2f060e05a0e060e05a01ee04a0e01a14ee0d0be25afbe0d022e0d0d004fef5e04f4f09c9c5e035ef000e25afebd0e060e060e04a0e062e04ecf2e04e8f2e06de02e25af0e06a00256f00d007b7b7a7a1e7b7a7a0070077e04e259f00da0440077001e2002004f3f7a7a1e7b7a7adada35af3eda609a07a0604e6f06062e7b5e7a02e259f7b7b07a7a0e28ad8a1e04f2ffb2e7a3e7b1e7a077d7d7002e259f8adada0e00acf7b258f8a27a202e2d21e01a29e19bf441e19bf440013eeda0e408e204e4de21a0e24a2001a0e262000b60e204ebf9a1e24e5f22061e4ceda3e21e01e1f1e1f441e1e1f4400ceda080080e405e20e04e47eda359f3eda1e2256f01e2dd22001a224a01e21a400eeda0e20e060e24eaf2205a80e204e3f62e4ceda3e21a0e262001a0e25a211ee02e19ff01ee022e05b5b3e0dada358f3eda0aee02e19ff0e06ace01a2e04a0e01a2e0d2e03e19ffd19ff1e01a001a07ee01a4e04a6e00eeeda6e07e23e0200de25e01a0e060e060e05a0e04e4f2e063e0ceda1e20e0d0d003b3b1a1a1e3b1a1a3e070073e05e257f080440077002d200220e0201a1a1e3b2e1a357f1a356f201e257fdada00d8dd000e20e3b9e1a077d7d7002e257f19dfda80e063b3b04e9f060806062e3b3e1a0802e257fda908825bd3b3b4a4a0605a0605a0256f00d000dee7a7e001ee255fbe7a0e256f09ad9a0d0,0xdc5ad5a1ad1adc1ad1a5aaadaadc5a1aaa5aaa1a1ad6e22df1a1a2ebadcdddc5a508fd5a4eff1a1a4d0f1a1aaa1caad0e22dfbadc8d81e1a1e8aaaadaaaa7685a7ae1aaaaa1a1aaaaa1a1a85a1a1aaaaa7e1a06eeba81a1eaa1a1a87d7dc7507f73e1a7672e1a1eaa1a1a2eba0e5ad5a88d8dc1e8dc8d85a8850df3e800eeca8dcdddc2e5ad5a4eef1a1a4cff1a8d22bf2c0f80eca9dc0e5ad3e5add5a81a1ad1a0e5a81a1a4eca0e5a508f5a5a0e8d7e860e8d0e85a8770e1aae8dc0e8d0e85a2e8dae80deeca0e87d7dc2e873e87671a2e845ff82c0f887caca79dc0e8d3e8d88be1a8ceca0e8507f881e6be05a0e63e000eeca005ee5a805ee601a1a3e6be05a0e63e000eeca02e61000e5a1e60e01e800485f0484f045ef1361f2bff360f2bef003eca912e61001c3f5a5a1d00e5a15b6a5a8005b01ecadd6eca5a5a14e6025cf6603b00e86601a81e6dd0e603ecadca0e627ee04f5f0139f139f5e035ff000e25bfeb5e05a2e06de02e25bf0e085e04a2e01aae00e25bf0e0da0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 := dS 849 [0x71803b8214718035b8214086c03521476c035214a908e7d035214a908035214a955d080352ac1470352ac14a90813e035214a908035e9e214a908c9035214a90803519214a908a5d0352147a5d035214a908035214a950d08ea035214a908035215c4a9081803521a975803521428085b5803521408c9580352140858035214ec0858035215c40818580352140858035214a90858017d35217e7d035214703521d86035214d875803521d8758035214d8085831d03521408035a0d214758035a0d214080a3803524738035242875b380352140838035192140838035214ec0838ea03524738ea035214083803525c4718380352140838035214a90838583521473858035247385803521408f0d035214703521403d73803584d21408380398d214703da2146035da21473803da214738035da21408098521463809852147b0d035214703521455d75b0352189408035403f218940803519218940803521894ec0886d035214786d0352189408ea035218940818035218940803521894a908583521894758035218940838035289470a7035247703524287703521428085b703521408c97035214087035214ec08ea7035247703525c477035215c408187035214087035214a908735218947703528947703521894084b03521470352145a770352145a0858703524709035146097035147097035214087035db14761d7032147,0x1803581d214086ad18035214081803cc214765d180352140803b82146035b8214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 1115) (nx := stop_x_8) (dH stop_P 1320 7093 [0x1a1a0e5a8daa6eca5a5a862e5a665a5a665a5a65a665a68c8c4a9a1a9a4ad69a9a65a665aaad1a9aaa9a8c8c69a9a65a662e8c08ee25efca1e62e3cd0e3c65a665a4f1f8c8c4d1f489f8c461f36cf2c5f8c0e25efca4e5a813c3c4e5a83c3c11e83b1813b1b61161661d1b8150ff18861165a88d3e80aeeca80e612e3cd0e3c15a10e6d14f0f881488f8136bf2c4f10eca12e69e5a537f532f5a88c8c52df8c0e5a1528f8c1eca514f50bf6eca5a5a16614d41aff7271e422eca44927722d21aff1e4487fdada36af1eda2902ee5a81c3f3ecadd7ecad3eca5a225cf5a21a5a5a81acf5ad5a4e4a1a0e25df1eca5a0e4a1a1acfdd1acf5a509fd5a0e4a369f4a1a0e25dfca03ee4a0e5ad5a1acf1acf8d80ecadceca81acfdd1acf2e5ad5a486f8460f368f2c3f80eca91acf0e5ad2e5a84a1a1eca513f50af6eca0e5a509f5a5a83b83b5e8caca8983b83b0e1a1e8d0e83b3b883b3b09ee808eca2e891e800dd0880e0d03b1e83b3b1e8367f800eca900e8d3e82e1a80e5a881a1a2e8512f86eca0e80e063b3b880602ee800eca0e8900e1a0e8601a881e5ad5a8de1a3e85eca5a84e1a81aafdd1aaf2e5ad5a4e1a366f1a80eca91aaf0e5ad2e5a84a1a5a4e1a511f1a6eca5a5a85b2e5ad5a81e1a9eca5a81e1a1a9fdd1a9f2e5ad5a1e1a0eca98b0e5ad2e5a84a1a5a2e1a6eca5a5a85b5a5a05ee1a822bf1a822df5a1a8,0xe6081e61e81e63e8007700e6081e688774e63e8772c9f0e71b793e600cc8867764a887e1a88077aa76eca0e80e01e3cd3cd0e611616613c61d16d16d609ef09ef11af11af119f02ee260f4b3c3c155bf161545f10e6555f14f3f11af11af148ff119f4b372f2c8f1e4b10e3c19a154bf9a548f1617c545f1540f7b53af535f7a17a11af530f11af7b17a119f52bf119f44df1522f51cf518f50cf7a12e260f4b1d1f16613c55bf15a8d166d6d1813bd1e11af3b11a119fd119f45cf1dddd812e260f4b917e615e3c55bf3c1615a282558f2613e3c11843b1813b461161661d2812d1f1826112712761e4202ee25ff44da27722e3cd0e3c1210e60e212148ef22371f0e21212e619a19a16122153ff19bf539f534f41fc452ff419bf1fc252af277521f7517f7213e25ffda1ae60cee002eeca01e6d603ee5a86d6d664d461e46274d442cff2e428e25cf44da27722d265a5a2e448cfdada36ff3eda65a547f6dddd538f533f452ef45a529f27516f71eca5a04ee62e081e603b441e65a5a2e6d1e608771e6022e02eca1e60915a1e65a5a1044007702e61001e5a621e60e00e820048df048bf2463f2370f2c7f36ef2002eca2915e6d65a122153ef05a04112ff45a40012ff05a077520f76eca5a5a103e5a0e69a861e869a9a6e8ceca869a9a686684f2f884d2f48af8462f36df2c6f80eca93c1e5a84a4a5a81a81a1a0e5a8,0xe3c6dd656df62c0e3c2e2cdd03ee1bdfcadd6558f63c3c56af0e3c64f4f2c2c4d3f491f2c464f380f2d5f2c0e1bdfca7cdd665a3c3c65a653df536f2c531f2c5a52cf2cca51bf510f1eca5a7e63e5a60e81e603b2e05a1e65a5a6d1e6082e05a1e65a5a2e0d60eeeca0d1e603c66569f0e605a4e600880490f0137ff2d4f00eca17c65a105a5a68664e5a1541f00e5a19c6a5a8009c01eca527f51ef6eca5a5a10e01e3c0e60e80603ee1a07e263f014e1a01e1546f10e0557f03b5e1a37ef1a00e263f1009a19a100cc546f10e3bce1a526f1a51af8003e263f14cf10e01e800e6080663e1a0802e263f0e3bd0e3bd3b3b05a81e3b00dd6a15a8001e60bee800e6080e66e800e6082e603b5e837df800eca92e62e864a887e1a2e8525f86eca0e87e6de8668866886688660cc2e80605a78756df760801e3c004e1a6e01e608068070073e0de262f0108800770d145cf12d1f1d03c568f0e3c0710e0702e1a772ccf0e71718b0d05a781aa750ff15a080e09a19a1007714a1a53cf9e1a071aa750ef7002e262f0cba10e01e1a7872e80eca91e1a87787567f70e5f2e1a772cbf77caca792e5a3e1a7e5a85b2e5ad0e5a3e1a3eca3e5ad3e5a70e1a876d6d661a1a861e868765a1a2e85e261f681e1a87787566f76d762cff63e1a772caf77261f261f7ca68549f6ccd853bf7e1a50df1a1a1eca8de608ee82e01e5a4e82e00,0x14cf01ee0cc3e0557f000e6a0e04438cf0e41410e0d003e60e04a04ee06a6a006a6a006a6a0e0206ee03e600ee01a1bee08e267f7e01e4008e43e003ee40e212119ee05b11ee05eca2e097e01e6a8e0881e00e5a3e06a6a021e04438bf0e414100e60e0aa00e60e08b2e0d2e00b33ee0ae266f2e0ba6e003ee73e07e70e212100ee06deba04400772258df202586f012ff556f550f2e12ff6eba6aaaa0d0601a00e601a04a01a01a8ebaaaaa71a05a212ff01a29e0586fbe0be66e08eda2e0ba6e07e23e0ce215e01a06ee07700775e2ae05b07ee03e6de02eca2e096e07e73e07e70e21215e05b3e0d001e12ff6e077007e700b2e6dae62e07a1e607b3e600766d1e607a6e04e265f1e601d1f110010440077000e21e67c3e6555f10120495f22384f0e21212217c67c5e61001e40012ff0d077d7d7002e265f8ada10e020e62005a20e62000b21e6d60e200b1e6202e2d25e603ee42e01eeeda110010e407e2101e23e6ce217e60cee09e6044007701e5a601a6de5a24e62e01c3f669e42e008eeda1e209110010e400e206e6025a5a62e40e20da494f2eda383f5eda0e2913e6d6210025cf64e4deda22101ee6d0e63e02e264f2e6044007702e61c3f0e420493fdada382f3eda1e01a01ee6025cf664e3c2e88eca80e3c64f5f884d4f492f8465f381f2d6f80eca9605ee5a80e63c6ecad3eca3e5ad3e5a80b3e5a62c66d,0x3e0395f001e1c2f9e61e0660e01a0e04a2e05adf2e03e1c2f597f1c2f1e03b3e600ae5b0e63e02e1c1f2e64e5b02e6d2e64e5b077f5b01e1c1f7e604a6601a660076f5b603e1c1f596f1c1f0e601a3e65bd5b65b66daadaa6aa665baad5baadd6e076f5b5b2eba6dd6d66506f4f7f5b5b4d6f5b5baa1caad0e076fba9e0aaaadaaaa0601a00e601aaaaa01a1aaa01a04a4aaa065b5baaaa06aaaa00e67e5b0eeeba07d70700505f5b5b701a01a72e5b1eaa5b5b2eba01ee65abf0e60e0d00d000ee076f02e6d2e606a6a05b0d077f2ddf01e076f7e60d00e5b6605b5b603e076f595f076f1e6506f6605ee05b001e60e02e5b2e0d8e0d001e6de00aee076f5e078e05a05b2e0469f02ddf0e0076f076f72b8e0ae5b04e60e03e076f594f076f1e6505f3e69bd9b69b66d69bd6d662e9b6dd626af66076fd9b9bd9bdd9b6dd6d66504f4f6f9b9b4d5f49af9b468f390f2dcf9b26afd26af26af01ee6d0e63e00e6026af2e606a6a00dd02e6d2e606a6a0499f0467f38ff2dbf026afd26af26af7e60d00e9b660d9b1e6dd0e60076f076f66504f00ee600591f7e000ee269f00e6589f3e6559f606a6a0497f0466f38ef2daf01e269f9e601a6604a660aa6601a00e269f660ba6605a6607a3e62e01a1e604a6e0aa1e601aae0d6222f1e60076f6ba6e60440077067c6658ef5e6558f64420496fdada38df3eda27ee04e268f2e0,0xeca5a7fca1e080012ff004ee65b2e02e26df2e606a6a007702e6d3e62e5b772e3f7026df26df7075f1e01a4e62e01a9e601a3e6dce6d66d0e63e002ee26cf00e65d2f1e65d0f1e6106a6a04a1f04b39cf2e2f1e4b10b2e65c0f4e607b6607a6607a7a1e65b7f5b2f0e603e26cf5a0f26cf0e603c0e65d2f6d6d5e61001e6a005b0d045df1dddd002e26cf4bca13e605a69a10b60b2e65d2f61005cef29e60e6a4006a17e0d2012eaf13e070e63e0ae26bf0e601044007702e6d2e621e6101204a0f2239bf0e21213c3c6e6022019bf00e4660fc260775b6f760203e26bf59ff26bf0e603c6107ee0ceca003ee5a805ee6055af5a664d466271e422e1c3f44da27722d261e449efdada399f3edad6d4dddd1e4222e9f2d221e1c3fda24e65bff4465bef275aff720e1c3f599f1c3f60e5a554fddd4e62e041e65a5a2e071e6023e01105a1e65a5a1044007706e6021e5a1000e820049ff049df246cf239af2e1f398f2002eca2913e6d63e5a1000e6a40e00ecad5eca5a5a17e602201e1f00e4660cc260775b5f760203eca59efca0e600e5a54ff5a6107ee000ee1c9f05e606a6a049cf046bf397f2e0f01e1c9f2e604a6601a6601a1a0e60daa0e603e1c9fd1c9f0e603c03ee604a01a1e6d6e601a0aa66ae006ee0f6f0605a60b1e6d5e606a6a049bf046af396f2dff01e0f6f2aee02e1c2f7e01e6a4e02e6ad4e6a2e01e6a,0xe9f5eca5a5a1661ae87e0200200eca01e87e420005ee461e1f1e1f44065e86e40200eca0e495e40d01e5add5e5a1e45a5a5e45eca4420e01a0e4271f8d81ecc1e8aaaadaaaa7621a762675aaaaa41a21a44a272725a7275a0aeeba227722d2271f25c9f5c4f2542f82ecc21a2620ecc6eba1e85e46227722770e265e4223e7ceda91e81e421e78e280bee2d271f1e8dd1e8542f84e40e21a1e23e5a5eda3e29e08e270f00e6006a6a04a3f046ef3aaf2edf00e270fca04ee605a7e65e4f6600270f270f2e65cef01ee6d0e67e0d603ee26ff06d4e65ddf0e6006a6a04a2f046df3a9f2ecf01e26ff0b0eee603c6610ee04e1caf01ee05d1f3e00e6a2e03a8f000e1caf10b2e05c1f5e04a2e01a2e01a2e05bdf2e03e1caf5aaf1caf1e01a06ee06a6a006a6a006a6a006a6a0e060e04a0e0d00662bee05a7e01e6a8e05a5a7e01e6a3e03a7f000eca102ee012ff0e01a2e05bcf2e03eca5a9fca1e084e05e4f00e61eee0ae26efce045df02eaf1e05dcf2e077e0772e6f0e71718b00e60e0aa00e605ee01a2e0aa2e03e26ef5a8f26ef1e01abe00e1c4f00e5b0077075dbf702e5b772e5f701c4f1c4f7ca0d0d00d0e5b006601e1c4f0772e9f7d771e04e5b005abf01a00e1c4f59cf1c4f00e5a12ffd03ee06e6ae05a1e05a5abe07001e5a3e0772e4f0e71718e0d001e5b6e05a5a005a5a005a5a005a5a03ee01a2e0aa2e03,0xe21810e61811e1f8a1e41e1f1cc2d277d7d7212e274f8a913e6127c2d261e215a282e14e426116166104eeda1e2192611616611e47e21626602ee210b2215a2212e62210b60e215f6f9a0e213c4e4deda2e211e87661e422eca44927722e7c44627720eca65a5cff1e5a81e44a9fdada3b0f1eda297c7c265a5a85f1f40e273f5a5a28b0eca5ebf5eca5a5a2272f7c5a5a5e69a461e862727661e426eca449277229a265a5cef0e5a81e44a8fdada3aff1eda29272f7c1e5a84a41a21a5a5a21a5a5a2aa5eca5a5a26627c5a5fcf5a127fd127fd127fd127f5adecdec5a127fd1e127fecce272fcad5f7fd7c5a5cdf5c5f587f544f5a4f9f127f127f4d8f4a7fec470f3aef2effec0e272fca0e5a665a5a2e7c65a6d65a6127f127f4a9a1a9a4ad7c6d9a127f7c7c65a665aaad1a9aaa9aecec7c6ec7cd7c7c65a661e127fec0aee272fca7c7c7a9a661e7cd7cd7c7c65a5ccf66543f5a4f8f127f127f4d7f4a6fec46ff3adf2eefec0e272fca0e5a88d8d1e872727271e426eca449277225f2f27c5a5cbf1e5a81e44a5fdada3acf1eda297c7c5a5a544f5a5a85f0f40e127f5a5a2ec0eca5eaf5eca0e5a587f01ee5a181441e1f1411e1f8a46d147c7c6166177217122762171221661e4204eeca44927720e7c10e6121d127c7c15a5caf1e5a121214a4f223abf0e21212e7c67e5a543f5a5a15eff40e127f5a5a1ec0eca5,0x6026b6bd6b71efc40e706602e279f9e71e600d20e60e7d79e602e7d7661e02203ee6b2e0be73e622e0ae278f1e60da6600304407e7300bee723dd458ef4d2e4d4dd77305f0e7271e428e277f44da27720b0b445d2f455bf1e44acfdada3bbf3eda0b0b7a9ad9ad9ad449ad27d720e277f9a0e0b9e6041e601e1f6e071e602ae0d60aeeca022e6d66609f3e61e5a108804abf013baf2f3f00eca13c65a4e65fcf65a1003c5a5a1000e6a80e00eca5eef5eca5a5a15e60e40601eecc01e276f101001044006b6b00e1005d1f001546f11e1f3ecc443b9f0e41410e7c09a15faf9a5f3f1001a546f1aecc4003e276f14cf10e01e800e6080660207070202e276f6a91d12021e1f1e1f05a21e1e1f00dd6a15a200cee800e608e803e61e861e1f3e8443b8f0e41b493e6602f63e86001a1e85a5a5e85eca8847e6de86688668862026601a86622067706082e04e6b6e01e6020626e0275f1e719001101001044000ee700be70e21218b7705a721aa7715a0200b00e715f8f9a71001a7107711a5e72002e275f7715e604ee82e03e73e622e00e6081e6882e60440ce76003ee73e65fff676001a7761a5e840e05a5a1e77eca7720e07c66d0e611616617617121661e428e274f44da277260e210e65d0f661545f121214aaf223b1f0e21210e7c19a15f7f9a5f2f1613c545f17b47a17a47b17a2304f25ecf27a12e274fda1d1f1660,0x11616614119bf049f4419bf1625f281622f18261127127617122772e420aee27ef44da27722e3c617f0e3c12112110e610e3c121214adf223c3f0e21219a9a1022101d11e0fc442214a27e00aeeda2011010010e407e21002ee211a0e9a4ebf9a22d22061e4ceda220258f1e47b402e4d41e0444a20efc44209a443e01a0e4609a440644060619bf19bf0eee40204e27df3e0d9f00da2e19bf2e4da9e400dee4616f7e61e0840084002e641e605eefc02e27cf4ca1b5e6044006b6b02e6616f5e619bf3efc443c2f0e41b41bdd0e6200d2ae601efc60266070202e27cf0e6d6202660615f7a1008100811e08400813e0400e646add6a15a200d21e19bf00609a09a060440663efc1be07020702008ee27bf6ada006b6b02e27af615f0e27af2e10e4021d1219bf19bf0fc443c1f0e41410e23bf8b7efc07eeba277223bf614f0e23bf8b25d3f255cf2efc6eba6aaaa7fc2675a267625a74a21a41a8ebaaaaa71a2620b21a2614f223bf2d2e2d28a338a00eefc0e2aa4e2778eda2e2ba3e0a30a30e438e28b03ee21a1e2770e260e2622775e42e27722776e21a0e9a2f6f0e9a305f9a9a162e2d2d1e21d2e1fc4e4d01ee410e2aa22efc1e705eeda1e21ba2e3130a10e430e28b8b2e23e9a04ee77a7d70771005a7811e081e717e02e712e066266022e0279f1e71930110100104407e71005ee7d7005a772d2005a77167709a0,0xbaaa7a1eaa7a7aaa1e0b75d6f755ff1e7a1a7672e7a1eaa7a7a2eba0e0bd3e0b7ad7ad0b0b9ad9a7adddddd7a7add01ee1d1f0e0b60ff0e0b606f5d5f58af55ef4fbf7a7a4daf7a7a1e0b1e1d1f0b60ff9addd9addd9add1e7ad9a1e7a3e1d1fba9a1e0b8a3d38a6e7a6739a9a305f9a7363d36fb63dfb5e7ad7ad7a0b0b739a9ad9a1e7ad0e7ad8e7a9a7a30aee1d1f7a7a30b0e70b0b8a75d4f755df2e7a7632e7a7473f30b7a7a730a73778ad8ad3d8ad3ce7a3aa79a1e7a32e1d1f3ba30b0b8a01ee6620f0e63e000ee27ff06619f1e6605f2e606a6a04b0f0472f3c6f2f8f01e27ff7e604a6601a6601a660aa6602e27ff6601a6600b0e6619f618f61634f29e60e6a4006a17e0626f201623f13e070e63e0ae27ff0e601044007702e6618f0e6021021101204aff223c5f0e21213c3c6e6022019bf00e4660200e70202e27ff6603c10e26609a9a2d262215a282e14e426116166104eeda1e2192e316610e437e21604ee2160e9a5f6f9a213c4e4deda22162215a226589f66258ef23e6200e2632f2611e06e41e217e00beedaddada1e2027ef7eda2011010010e400e207c6e21004ee218e3c2e5a83c3c861e81a84a81a5a5a80e3c60e5a61af0e5a81a8aa81a2e808eeca80e3c65a86588f681e60b5a1a84faf884d9f4aef8471f3c4f2f7f80eca9617f3c1615a282d26110e9a4e610e9a16122184631f18462ff46,0x256f00d0e09a7a7a1e7b7a7a00609a07a060d06067b7b09a9a05ee7a002ee282f7b7b00e7a0256f256f8a611f8a08a8a00562f7a7a0e7b4e7a607a8a8a3caf0e8a0d9f8aeb19bf611f8ad8a1e0d9a3e7a4a09a8e7a643f7a642f7a004e282f9a0e024af0e9a0006ee7a024af0e9a1010010e7a1e3024af24af9a9a102e17b3e7a033c9f3030a0a19a9a1d10e09a9a14a09aae7a641f7a9a3002e281f9a9a109a9a4cef9a9a0d06069a9a07a9a4e7ad7a9a7a7a02e281f9a9a024ff24ff9a10e7a114ff8b9ad9a8b05ee7a7e1d3f7e7a14ff14ff8b610f9a8b8b608f5d8f58cf561f4e7a0b7a7a1e1d3ffc610f9addd9addd9a5e7a0b7a0b7a4e1d3f9a0e8b23bf0e9a1105ee7a23bf0e9a33130a10e7a2e39a71e9a2e12e7a732f9f3131710e9ad0e9ad9a9a18e7a3aa79a7a7a12e280f9a9a18b9a9a459f9a9a1d16169a9a14e7a10b7a9a32e280f9a9a18b8b9a10e7a15e0b7ad7ad0b0baa7aaadaadaad7aaadd6e1d1f7a7a2eba1e0b607f5d7f58bf560f4fcf7a7a4dbf7a7a1e0b0e1d1fba1e0b8e7aaaaa76aa5a76aa675aaaaa71a1aaaaa1a74a7a0eaa7a7aaaaa7a7aaaaa7a7aaaaa7e7a06ee]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 := dS 473 [0x35e8e214707d03521470a9d3521470a03521287035fa2142808ab0352147ab035214280808052146080521428729035214729035214280878035214778035214280803523ae147035218ae4724d035214704cd3521470352140be7f6d035214706cd3521470351921428080352145ad785d035214703522ad14729d035214703526ae147d5d03521473cd0352147ea035214280803e0352147035214f1d7ea035214f1d08032c5146ea032c514768d0352147ea68d03521408082d352147ea082d35214088ad0352147035214aed7ea03215c47d0d0352147d0d035215c40899d035214799d035215c408180352128718c9035214081803519214081803521ec718ea0352140818035215c40803521a1471803521a1408f0d1803521408035213b4718035213b4084b1803521408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 1115) (nx := stop_x_8) (dH stop_P 1646 3912 [0x4a81a5a5a80e7c62e5a81a8aa81a2e806eeca80e7c65a5daf2e5a80b5a0e684fdf884dcf4b6f8475f3d0f2fbf80eca91e7cd7cd2e7c19a9a5f7f9ad1619a9a1611616617a17b1b7a1b7b17c61d16166163ff17a8ad8a7a0e2f0e2f8a0e2f8a08ee285f8a7c7c1613f16115d9f11565f17c10b10e68a8a18a14b5f8a8a3cff0e8a18a17c613f1678f69a6615a89a10e68a66bf8a8188a669f1665f8664f8a65ff8a649f638f648f8a812e285f8a9101ee60e9a7e060e9a101001030a1e30669a9a102e106a6a04b4f033cef3030a0a19a9a6d69a3e61001e6a00663f01e9a647f637f9a3002e1c9f9a9a10e65c0f2e607b6607a6607a7a1e6dd0e603e1c9fd1c9f0e603c3c615a9a01ee62e01a1e604a6e0aa1e601a6e008ee284f00e605a1e600b2e6564f606a6a04b3f0474f3cdf2faf01e284f0b2e658ef6e6d3e62e07a1e607b5e6d66d1e607a6e008ee284f0661612f1007c1e600b0e611563f1018a04b2f8a8a3ccf0e8a18a16612f15a67c4e6671f69a1000e6a8a00662f0661f8a65ef8a646f636f645f8a004e284f10e03c0e9a0e611616613c0e9a331632efb3c0e9a3316610a30a2e33c3c9a9a162e1fb0d9f0d9ffb4b1ffb33cbf3130a0a19a9a15a89a166d69a9a66af9a8189a9a1660f81e9a644f635f9a3812e283f39169a9a54bf9a9a17c9a1d7b9a9a7a17a7a0e9a17a7a1e9add9a37a12e283f9a9a14e61,0x2dfdd01ee20bf12dfddd658ef6dd609f5ddf6656af569f4fef0aaf0aaf4ddf4b7f12df476f3dcf306f12df0e20bf0e3f272f5fcf5f7f9a658ef65a9a5a67df67cf6674f65a9a66df0aaf0aaf9a666f12df9a655f640f9a2e20bf9a4e6003e7a1e6de7a01e28af3e64e7a00e6616f4e67b5e7a3dbf7a00e28af1b4e601e7a63e7a6602e28af0e6d0e6d1e6616f6e60e7bce7a65cf7a654f7a002e28afebca1b4e6d69a6d6d1e6027af00d002e7a060e7a00b67b09a0d9a7b0607a7a06605ee7a002ee289f7b7b00e7a027af27af1615f102e13e7bd7bd7b7b00e7a3daf7a00e289f1fc615f1811e0818e7b0d6a9a6ad6ad15a09a03e7a65bf7a653f7a002e289feb910e0d8b7683f78b5e7a0b7e7a7e1d4f2e7a778b8bd77305f78b775dcf7568f2e7a772fef771e1d4f1e7a7305f71a9a67af9a673f9a5e7a63bf0e7a0e1d4f9a1e288f00d00de7a667a7a2e01e287f1010010e7a1e3000e710115dbf11567f12e7a032fdf3031710e288f09a0d9ad0600e7ad7ad5e7a06602e287f01d1f7d7304f7d744df0e71811e0818e7a071aa763af3002e287f3910e05a763ff1d09a0d0d05a79a10b2e6d6e600be7a3e60070e67a662e7a2e04e286f1e601d1f660030e7a1e3000e70e6d2e6d2e6566f62e7a032fcf3030a73776d6d6e6d69a5e638e7a073aa7639f3002e286f3ba30e02e7c5a0e60e5a8272f7c3e5a87c7c861e81a8,0xe5b2e01a8e01a001eaa3e700770077ae0d001e5b6e077001e5a70e05a5a70012ff4e0be12ff06aff3e00e28ef05a005a0440077060d061ef0601a065e1f000ee12ff0aa06d01a02e28ef0baba2687f205a25e1f005a56ff5a2e12ff0aaaa30cfaa30bf1eda2ba5a5a224ee05b2e01a8e01a009eba0e095e00e5a073e01eaa7e79e0d001e12ff2e06aff1e077007705b1e03e5a700ce600aa7e05e608800aaaa05e656ef62e139f0aa30afaa00e28dfba9e601a6604a6605a6601a00e28df660ba0e661cf0e667ef3e62e01a1e604a6e0cebadbaba1e60076fbaba6e606a6a00770d2e6d66683f5e656df62e9c6eba12ee608801e66a8f4e60e5a60870baba791e01a600ee5a7d771e69ecc6a8f1ecc1e420e28cf68668cc44ba27722682f26265def66256cf82ecc2aaaa309faa308f1eda2ba0b6d661cf2dddd621a56cf802eeccd3ecc22e28cfdaba25e604ee82e01e7d773e622e00e6081e6882e604400e706e61e70e608e71eaa5e73e6d676001a7761a671e67e841e05a1e721a773eba7724e61a1a861e86876e80e28bf686681e1a87787681f7671e67e1a307f7728bf28bf7ba6667ef8d7665a702ee1a722df1a51ff1a1a72e28bf7ba85e604ee82e03e73e672e00e6081e67e806e78e608e71eaa5e73e600cc770e602ee1a771eaa3e788778870e00b0b60aaf60aafd0aaf66696fdd6683f612df68df661e0aaf1,0x4403e8b68ef1e8b0204573f44208b0aaaa313faa312f1eda2ba8b8b01a01a8b8b060d5a8b060d68b05a04a01a01a4e8baaaa01a8b8b02e293fdaba0aaaa207ee02e292f00ba06b6b05e8b70706b572f6b6b708b00eaa311f70292f292f7ba601a01a0605a060605a04a01a01a04a01a8b8b0600b8b8b01a02e292f7ba0aaaa723ee0d0becabe072e0d0068df3e00e5a5e0310f0030a0a18bbe06b9f001e9c6e05a5a005a5a005a5a005a5a09ee09a9a080080880077009a705a5e4f0e5a82e139f4eba799c1e5a04a4a5a01a01a1a9eba0e5ad0e5ad2e5a0601a0601a005a005a01a04a01a04a6e0aa01a00e60aa00aa7e09e291f9a05a005a0eaea00aaaa0dd686f061ef0dd288f68cf0e288f05a5e3f00570f5a2e9c0aa30ffaa00e291fba1fee005eebabe072e0d0068bf3e00e5a3e00eaa00317161e03e5a3e06b8f001e9c6e05a5a005a5a005a5a005a5a0202f5ad5abe4a0e1aaaaa1a0e290f1eca5a5e4a202f68af61df202f5a5dff58ff5a0e4a30ef3e4a0e290fba5e05a1a5a5a01a6e04eba08008077008807689f705a5e2f0e5a84a0eaa700870baba79202f0e5ad5a5a01a0eaa5a01a1a4eba0e5a6b6f0e5a6b3f5a5a707ee00e28ff05a005a0e5b007707688f705a7005a5a2e5b00eaa30df7028ff28ff7ba60686f0d0601a06060ae5b060076faa5b4f01a02e28ff7ba05a5a721ee00e5a073e01eaa4e715e,0x22e29bf2bada1e258f26a26a2576f4e4adada435f3eda4a4a2ce60016ee4a02e29af8e64e4a066699f662cf8e64a0e139f2e4a434f4a01e29af1e604ee1a80e299f686684e1a8669bf62bf681e684a4a6e1a432f1a80e299f16ef66699f8dd665a82e1a80e4abe1ad1ad1a1a83e299fba84e64a4a461e862727661e420e298f686681e4a277262dd62cf2665a20e621a84e4a41a2aa2aa21a22e298f2bada269af2620e6284e4adada431f3eda6620fee0208f1cee0d0beca8e01e6a4e0d2e0d00696f3e00e5a3e01e6a3e0430f000eca15a5a0601a0601a005a005a0ae4a2e0aa01a0aa01aae09e297f9a05a005a4e4a0d0692f6a628f6ad027af695f0e27af05a005a4e4a42ff4a00e297fca0e6a5a03ee4a0e296f6a5a6a6a5a5e4a6a694f627f6a5a5a6a6a5a5a6e4a42df4a4a0e296fca66a692f6ad6a66a5a5a66a66a5a5abe4ad4ad0e4a3e296fba6a0e5a0e6a5a66ad6a628f266a1a266a625a5a3e4a12ff12ff6e4a472727272aa21a2aa21a1e42ae295f2bada1e4a27722693f26a5a26a25a5a7e4adada42cf3eda1e6be0aa0e63e05e606a6a00aaaa0668ff5e606a6a08b0aa315faa00e294fba7e604a6601a6601a00eaa6602e294f0e8bd0e8bd4e8b0e601a01a2e5a6e01a04a01a5a5a2e05a00aa000e60aa01a2e0aeca5a5a008804e8b03e5ad5ad5a5a008808b0aa314faa00eca99e02e8b6e02e293f00ba,0x7c69ff1e7c6265e6f66457ef578f502f0e44e1f44bbfda47efda441f33bf43ff3eda7c7c65a2272f7c5fef7c621a57ef578f2e7c65a24a41a21a44a21a2aa2aa21a22e10cfdaba2ce6041e60d6e071e602ae0d60aee10cf05e66e7f666a0f669ef6e600157df1006a6a004baf047df1440f33af43ef339f00e10cf13c66e7f4e65fcf6d1003c657df5e61000e6a10e01342fdd1005e10cf0e03e3cea6ea666cff0e3c66c1f662eea00ee21afea2e3c660df1e63c501f500feaea4e0f4dff4b9fea47cf47af43df338f43bf336fea0e21af0baf3e3c665a60df3e3c4a4addeaea1aeadea4ad1aeadeaaaddaaddeaea3e21af0baf0bafce60ea2e6d6e6d1e60eaae0d60aee21af06e7f7e669df669cf6e60e03c1006a6a004b8f047bf143cf337f43af335f00e21af17c6d1005a6d5e616e3c1d0d06a19c6ad6a009c0d0477f1dddd003e21afca10e01e208f0e601a01a060de4a00e62e02e5a01a0aa01a2e0ceca5a5a84e4a00e208f03e5ad5ad5a5a84e4a439f4a00eca99e60019ee4a0ce29df2e64e4a01e6d2e6d2e64a0e29ef2e4a438f4a01e29df1e6a05ee4a7e29cf5e4a2e24ff6a60cf6a6a577f4a4a0e0acf3e4a436f4a4a1e29cf66a1a6a1a6a66a5a6a66a66a5a6a0e4a2e0acf6e4ad4ad0e4a3e29cfba6a0e4a1e6a5e4a72727271e422e29bf6a6ada1e4a2772621a6a1a266a5a266a625a6a4e4a41a2aa2aa21a,0xcee601a6604a9e60aeeba607705e6585f60870d2e6d6139f6eba1e605ee0ce229f09e606a6a04c0f0482f44af344f00e229fcace604a6601a6601a1a0e60daa0e603e229fd229f0e605a6607ee05e604400770be600b1e601a6604a660aa6601a00e2a2f660baae6584f644204bffdada449f3eda5a5a0e604ee06deca03e60e5a608804bef0481f448f343f00eca91a6ce5a2e61e5a6be03e6ce01a21ee0701f0be2a1f8e01e6a4e06f8f2e06eaf006a5f5e0583f3e01e6a3e0447f00eb0d9f0d9feb1e07e9caaaa0e00e64e9c9eba00770288f6a4f0e288f075e8f00582f57af2e9c6eba605a09c0601a00e601a04a4aaa01a01a1a9eba0eaad0eaadaaaa703ee0be606ee0700f0be226fbe072e06e9f006a3f5e0581f5e033ef0030a0a31a02ee0d001e9c5e00e226f0e0ca0e0342f0e0477f03e2a0f5c65c666d1f0e2a0f66c2f662e5c2a0f6a2f0e2a0f660ef5e7f66580f579f503f5c5c4e2f4bdf5c480f443f33df5c2a0f2a0f29ff6178f629ff29ffd5c5cd5cdd5cdddd9e605c2e6d6e6d1e605cae06f7f2e66e8f666a1f5e657ff606a6a04bcf047ff442f33cf00e178f66d5e606a6a00dd0dddd3e7c464666d0f62727661e426e10cf44da27727c]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 := (stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2))
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 257 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 158 [0xa03521470352142875b0352147c90352147035192147035214ec7ea0352147035215c47180352147035214a9758035214738035214703521894770352147590352147ba0352147a8032146b90352147036214603562147]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 257) (nx := stop_x_9) (dH stop_P 694 1388 [0x2ff06ee2aaf12ff6dd6333f2a9f332fddd6325f324f323f30df12ff12ff302f2f6f12ff2eef2d0f2b8f12ff0e2aaf235f3cd5add5a1ad1a3c1ad1a5a3c1ad1ad5a1add2e1a00ee2a8f1a3cdd3c31ff5a315f314fddd30cf1a1a301f2f5f1a2edf2cff2b7f1a0e2a8fca3c3cd5add0b5a2a9fd5ad4add1a1a1c1ad1a4a5a1c1ad1a2e4f5adddd1a1a2e2a8fca076f5a26afdd256fdd256f4a4a1c1c1e4a1c1c6e4a2e1a4e2a7f257f4e4a1a256fdd256fdddd1c1c5e4a2cef4a1a0e2a7f257f0b0e4ad0e4ad0e4ad9e4a1a1a2e2a7f0e4a0e1a24afdd24af04ee4a1a4e2a6f232f4e4a1a24afdd24afdddd4a2e1c1e4a2cdf4a1a0e2a6f232f0b0e4ad0e4ad0e4ad2e4a1c1c2e4ad0e4a1a1a2e2a6f0e4a0e1a14ffdd14ff1a4a1a4a1a4a1a4a4e2a5f0c2f4a1a1a4a14ffdd14ffdddd4a1a1a4a0e2a5f0c2f04ee1c1a2a3f1c1c23bfdd23bf1a4a1a4a1a4a1a4aaa1aaa1aaa1aaa2e1a4e2a4fba4a1a1a4a1aaaaa1a23bfdd23bfdddd3e1c1a2b6faa1a1a0e2a4fba23bf23bfdaadd0baadddaadddaa4a4a1e1a4aaa2a3f1c2b6faa2e2a4fba076faa0e1a0bdd0b1cd1c0b1cd1cd0bdd0bdddddd1c1cddce2a3f22ef0bdd0bddddd1c1cd0e1c0e2a3f22ef0bdd0b1a4a1a4a1a4a1a4a0baadddaa0b0bdaadddaadd2e1c0e1ad4ad4a0b0e1cd0e1cd0e1cd8e1c2b6f1caa08ee2a3f1c1c1a0bdd0bdddd8e1cd0e1c1a0e2a3fba,0xd7e1c38efaa2e2affba076f5add2c7f5add2e4f5a0b6d6d60b2e606ee1c38ef1c1cd1e1c3e1aae2aef66ba4a1a1a4a1aaaaa1a6384f367f6dd2e7f62c4f6dd361f34ef66329f328f2e1c1aaa2bdfaa1a0e2aefba0e2abfd1e2abf7a0b7ad7ad0e2abfd2abf7ad7ad2e7a00ee2adf7a0e2abf366f2abf0b0b360f34df335f327f311f7a7a306f2faf7a2f2f2d4f2bcf7a0e2adf1d1f2abf366f2abfdd348fddd322fd4ad1e7a4ad1c7ad7a2ecfddddd7a7a3e2adf1d1f1d1f0e2abf366f2abf2abfdd35dfd33dfddd0e2abf0bfcfc4adfcfc4ad2abf2abffc0bfcdfcdddfcfc2c8fdfcfc0e2abffcdfcd2efc06ee2acffc2e2abfd0e2abf0b35ff34cf334f326f310ffcfc305f2f9ffc2f1f2d3f2bbffc0e2acf27ef7c5ad5accdcc7cccdcc5a7cccdcc5accd2eccce2a9fca7cdd7c34bf34af349f333f332f31ff5a30ffcccc304f2f8fcc2f0f2d2f2bafcc0e2a9fca2abf7cd7cd5adddd0b5a2a8f31ff5a4ad1ecc4a5acccc2c7f5add1a5a2e2a9fca076f5a2aaf333f332f6d6d665bd5b65b66d65bd6dd6d62e5b00ee26af5b6dd6ddd331f6315f314f30ef5b5b303f2f7f5b2eff2d1f2b9f5b0e26af076f0b6d6d60b62aaf331f64ad1e5b4a61c5bd5b2e7f6dddd1a63e26afd26afd26af076f62a8f315f314f0b6d6d60b2e6331f26af612ffd12ff612ff12ff4a61a64ad12ff66d612ffd6dd1a62c4f612ff12ffd662e1,0xe139fce2b4fca0e2abf65a355f66330f5a313f139f139f308f2fcf139f2f4f2e3f2ccf139f0e2b4fca2abf3b3f60b0b64a61a5a1a64a5a1a6399f5ad61a5a2e2b4f6076f5ad635df5ad6322f5a3b3f4e2abfd0e2abf69c9c4a61a64ad2abf2abf9c69c663a2fdd1a638ff69c9c0e2abf639af662e9cdd0aee29ff9cdd348f633df6dd2abf389f0e2abf6365f354f6632ff32ef312f9c9c307f2fbf9c2f3f2e2f2cbf9c0e29ff178f0e2abf0b1c06ee4a1a6e2b3f14cf4e4a1a0e2abf0b364f353f33cf32df4a0e1c2e4a2e1f4a1a0e2b3f14cf1a4a4ad0e4ad9e4a1a1a2e2b3f0e4ad0e4ad0e4a1e62e1c02ee4a1a2e2b2f66239f4e4a1a6388f36df6363f6632cf4a0e1c2e4a2e0f4a1a0e2b2f239f0b0e4ad4a4a61a8e4a1a62e2b2f0e4ad0e4ad4a4a627af5ad5a4e4a1c1c1a1a0b0e4ad4a4a5a1a06ee4a1a1a00ee2b1f3e4a1a27af387f36cf27af5a352f33af5a3e4ad4ad3e4a2dff4a1a0e2b1fca1a1a8bd8b399faa38ffaad8b0e2abf0b1a1a4aaa1a1a4a4a1a4a1a4a1a4a1a4a1e0b1e1c1a1aaa1aaa2e1ace2b0fba4a1a1a4a1aaaaa8bd8b2ecfaa2c8faad8b2abf386f0e2abf0b362f351f339f32bf2e1c1aaa2bffaa1a0e2b0fba288f5ad5aae1c1a1a38efaa3e1a0e2aff1eca5a4a1a1a4a1aaaaa1a288f385f368f288f5a350f34ff336f32af5a2e1c1aaa2befaa1a0e2affba288f288fd5add0b5a0e1cd1c,0xe2abf3b3f2e2abf139f65a665a0e2abf65a662]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 20 = stop_d_10.length := by decide +kernel
def stop_d_11 := dS 7 [0x352146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 20) (nx := stop_x_10) (dH stop_P 694 45 [0x2abfdd2abf1cd1c2abf1cd1cd2abf1cd1cd1cd2e1cce2b5f1c2abfdd2abfddddd1c1cdd1cddd1c0e2b5f2a3f]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 18134677392923949568
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [15, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [17, 11]⟩, ⟨.or, [18, 16]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 16) (p1 := 20) (p2 := 28) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127907__k14

theorem PEqualNP.Outside.V_meta_127907__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18134677392923949568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18134677392923949568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127907__k14.upper, PEqualNP.Outside.V_meta_127907__k14.lower⟩
