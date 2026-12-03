import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127314__k13
open PEqualNP.CircuitLowerBounds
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
def w0:=0xaaaaaaaaaaaaaaaa
def w1:=0xff00ff00ff00ff00
def w2:=0xcccccccccccccccc
def w3:=0xf0f0f0f0f0f0f0f0
def w4:=0xffff0000ffff0000
def w5:=0xf000f000f000f0
def w6:=0xffff00f0ffff00f0
def w7:=0xffffff00ffffff00
def w8:=0xcc00cc00cc00cc
def w9:=0xc0c0c0c0c0c0c0c0
def w10:=0xff0f0000ff0f0000
def w11:=0xf0f00000f0f0
def w12:=0xf0f00000f0f00000
def w13:=0xff000000ff00
def w14:=0xff000000ff0000
def w15:=0xffccffccffccffcc
def w16:=0xeeeeeeeeeeeeeeee
def w17:=0xfffff0f0fffff0f0
def w18:=0xff000000ff000000
def w19:=0x4444444444444444
def w20:=0xf000f000f000f000
def w21:=0xffc0ffc0ffc0ffc0
def w22:=0xff00f000ff00f0
def w23:=0xaaeeaaeeaaeeaaee
def w24:=0xf0f0f000f0f0f0
def w25:=0xffaaffaaffaaffaa
def w26:=0xf0f0f000f0f0f000
def w27:=0x3030303030303030
def w28:=0xf0f00000f0f0000
def w29:=0xc000c000c000c0
def w30:=0xf030f030f030f030
def w31:=0xcc0ccc0ccc0ccc0c
def w32:=0xfff0fff0fff0fff0
def w33:=0xfff0ff00fff0ff00
def w34:=0x3300330033003300
def w35:=0xf0c0f0c0f0c0f0c0
def w36:=0xcc00cc00cc00cc00
def w37:=0xee00ee00ee00ee
def w38:=0xccfcccfcccfcccfc
def w39:=0xf000f000f000f00
def w40:=0xaa22aa22aa22aa22
def w41:=0x5050505050505050
def w42:=0xf0f000f0f0f000f0
def w43:=0xcccc0000cccc
def w44:=0xe0e0e0e0e0e0e0e0
def w45:=0xffffccccffffcccc
def w46:=0xf0fff000f0fff00
def w47:=0x5500550055005500
def w48:=0xf0000000f0
def w49:=0xfcfcfcfcfcfcfcfc
def w50:=0xff0fff00ff0fff00
def w51:=0xb0b0b0b0b0b0b0b0
def w52:=0xa0a0a0a0a0a0a0a
def w53:=0xff44ff44ff44ff44
def w54:=0x2222222222222222
def w55:=0xcccccc00cccccc00
def w56:=0x30003000300030
def w57:=0xc0c0c0c0c0c0c0c
def w58:=0xccc0ccc0ccc0ccc
def w59:=0xaa00aa00aa00aa00
def w60:=0xff30ff30ff30ff30
def w61:=0xcccccc00cccccc
def w62:=0xf0a0f0a0f0a0f0a0
def w63:=0x30f030f030f030f0
def w64:=0xbbaabbaabbaabbaa
def w65:=0xff330000ff330000
def w66:=0xfffff000fffff000
def w67:=0x3f003f003f003f00
def w68:=0x8888888888888888
def w69:=0xfafafafafafafafa
def w70:=0xffffc0c0ffffc0c0
def w71:=0xff00f000ff00f000
def w72:=0xffff00ccffff00cc
def w73:=0xa0a0a0a0a0a0a0a0
def w74:=0xffff0f00ffff0f00
def w75:=0xffffaaaaffffaaaa
def w76:=0xaa00aa00aa00aa
def w77:=0xc0f0f000c0f0f0
def w78:=0xffff0000ffff00
def w79:=0xaaeaaaeaaaeaaaea
def w80:=0xf0000000f00000
def w81:=0x3333330033333300
def w82:=0xee00ee00ee00ee00
def w83:=0xf0fcf0fcf0fcf0fc
def w84:=0xff00ffccff00ffcc
def w85:=0xff50ff50ff50ff50
def w86:=0xa0f0a0f0a0f0a0f0
def w87:=0xccc0ccc0ccc0ccc0
def w88:=0xcccc00cccccc00cc
def w89:=0xfcccfcccfcccfccc
def w90:=0xffff00c0ffff00c0
def w91:=0x50005000500050
def w92:=0x33cc33cc33cc33cc
def w93:=0xc0ccccc0c0ccccc
def w94:=0xc0f0c0f0c0f0c0f0
def w95:=0xccccc0c0ccccc0c0
def w96:=0xf0f03030f0f03030
def w97:=0xf0f0c0c0f0f0c0c0
def w98:=0xf0ff0000f0ff0000
def w99:=0xff0cff0cff0cff0c
def w100:=0xfaaafaaafaaafaaa
def w101:=0xff3f0030ff3f0030
def w102:=0xff00aa00ff00aa
def w103:=0xfff0f000fff0f0
def w104:=0xff00ff00ff00ff0
def w105:=0xaa2aaa2aaa2aaa2a
def w106:=0xaafaaafaaafaaafa
def w107:=0xcf00cf00cf00cf00
def w108:=0xffffcc00ffffcc00
def w109:=0xeeee0000eeee
def w110:=0xf0000000f000
def w111:=0xfff00000fff00000
def w112:=0xfff0f0f0fff0f0f0
def w113:=0xfa00fa00fa00fa
def w114:=0xaeaeaeaeaeaeaeae
def w115:=0xcc8ccc8ccc8ccc8c
def w116:=0xccdcccdcccdcccdc
def w117:=0xfcf0fcf0fcf0fcf0
def w118:=0xff00cc00ff00cc
def w119:=0x3f3f3f003f3f3f00
def w120:=0xa2a2a2a2a2a2a2a2
def w121:=0xf000f0f0f000f0f0
def w122:=0xf8f8f8f8f8f8f8f8
def w123:=0xf00ff000f00ff00
def w124:=0x3232323232323232
def w125:=0x3f3f00003f3f0000
def w126:=0x4c4c4c4c4c4c4c4c
def w127:=0xc8c8c8c8c8c8c8c8
def w128:=0xcccc0000cccc0000
def w129:=0xecececececececec
def w130:=0xf300f300f300f300
def w131:=0xfa00fa00fa00fa00
def w132:=0xff003300ff003300
def w133:=0xffccff00ffccff00
def w134:=0xaaa0aaa0aaa0aaa
def w135:=0xe0e0e0e0e0e0e0e
def w136:=0xf0c0f0c0f0c0f0c
def w137:=0x22aa22aa22aa22aa
def w138:=0x3330333033303330
def w139:=0x5544554455445544
def w140:=0x5550555055505550
def w141:=0x5f005f005f005f00
def w142:=0x7070707070707070
def w143:=0x7700770077007700
def w144:=0x88cc88cc88cc88cc
def w145:=0x8a8a8a8a8a8a8a8a
def w146:=0xaa88aa88aa88aa88
def w147:=0xaaa0aaa0aaa0aaa0
def w148:=0xbabababababababa
def w149:=0xc0c0f0c0c0c0f0c0
def w150:=0xcc44cc44cc44cc44
def w151:=0xcccc00c0cccc00c0
def w152:=0xcceecceecceeccee
def w153:=0xddccddccddccddcc
def w154:=0xeeaaeeaaeeaaeeaa
def w155:=0xf050f050f050f050
def w156:=0xf0faf0faf0faf0fa
def w157:=0xf5f0f5f0f5f0f5f0
def w158:=0xff88ff88ff88ff88
def w159:=0xffa0ffa0ffa0ffa0
def w160:=0xffff3300ffff3300
def w161:=0xffaa0000ffaa
def w162:=0xffcc0000ffcc
def w163:=0xf0f0a0a0f0f0a0a0
def w164:=0xffcf00c0ffcf00c0
def w165:=0xfff3f0f0fff3f0f0
def w166:=0xffff4444ffff4444
def w167:=0x3333000033330000
def w168:=0xc0ccc0ccc0ccc0cc
def w169:=0xccccffccccccffcc
def w170:=0xf0f0f030f0f0f030
def w171:=0xffaaaaaaffaaaaaa
def w172:=0xffccccccffcccccc
def w173:=0xf0f0f000f0f0f00
def w174:=0xff3f0000ff3f0000
def w175:=0xc0cccc00c0cccc
def w176:=0xff00c000ff00c0
def w177:=0xfff00000fff0000
def w178:=0xc0c0f0f0c0c0f0f0
def w179:=0xeeeeaaeeeeeeaaee
def w180:=0xff00aa00ff00aa00
def w181:=0xff00cc00ff00cc00
def w182:=0xff33ff00ff33ff00
def w183:=0x3030f0303030f030
def w184:=0xaf00af00af00af00
def w185:=0xbb00bb00bb00bb00
def w186:=0xee0eee0eee0eee0e
def w187:=0xeeeeaaaaeeeeaaaa
def w188:=0xf0f000c0f0f000c0
def w189:=0xffff5500ffff5500
def w190:=0xb000b000b000b0
def w191:=0xc000f000c000f0
def w192:=0xe000e000e000e0
def w193:=0xf0003000f00030
def w194:=0x3333003033330030
def w195:=0x44f444f444f444f4
def w196:=0x5555550055555500
def w197:=0xc0c0ccccc0c0cccc
def w198:=0xf0fc00ccf0fc00cc
def w199:=0xffff0030ffff0030
def w200:=0xcc000000cc
def w201:=0xfff00000fff0
def w202:=0xf000c000f000c0
def w203:=0xaaaaffaaaaaaffaa
def w204:=0xc0c0ffc0c0c0ffc0
def w205:=0xcc3ccc3ccc3ccc3c
def w206:=0xeeeeaaeaeeeeaaea
def w207:=0xeeeeee00eeeeee00
def w208:=0xfcfcccccfcfccccc
def w209:=0xff00fff0ff00fff0
def w210:=0xffc000c0ffc000c0
def w211:=0xffcc00ccffcc00cc
def w212:=0xffff0050ffff0050
def w213:=0xffff3030ffff3030
def w214:=0xffc00000ffc0
def w215:=0xc0c0c000c0c0c0
def w216:=0xcc00c000cc00c0
def w217:=0xccffcc00ccffcc
def w218:=0xf0ccfc00f0ccfc
def w219:=0xfc00fc00fc00fc
def w220:=0xaeeeaeeeaeeeaeee
def w221:=0xf0f0c000f0f0c000
def w222:=0xff3fff00ff3fff00
def w223:=0xffc0c0c0ffc0c0c0
def w224:=0xffc0ffccffc0ffcc
def w225:=0xffff5050ffff5050
def w226:=0xffffffc0ffffffc0
def w227:=0x33003000330030
def w228:=0x55005000550050
def w229:=0xaaaaaa00aaaaaa
def w230:=0xe0eeeee0e0eeeee
def w231:=0xf0cffcc0f0cffcc
def w232:=0xf0ff0f00f0ff0f0
def w233:=0x5555000055550000
def w234:=0x5555005055550050
def w235:=0xa0a0f0a0a0a0f0a0
def w236:=0xaaeeaaeaaaeeaaea
def w237:=0xbbbbbb00bbbbbb00
def w238:=0xc0c0c0f0c0c0c0f0
def w239:=0xcccccc0ccccccc0c
def w240:=0xff0cffccff0cffcc
def w241:=0xff33f030ff33f030
def w242:=0xff3ff030ff3ff030
def w243:=0xffff0ff0ffff0ff0
def w244:=0xffff3f00ffff3f00
def w245:=0xffffffccffffffcc
def w246:=0xf0300000f030
def w247:=0xc0f0c000c0f0c0
def w248:=0xf000a000f000a0
def w249:=0xf0c0f000f0c0f0
def w250:=0xff003000ff0030
def w251:=0xc0c0ccc0c0c0ccc
def w252:=0xc0ccc0c0c0ccc0c
def w253:=0x3f3f30303f3f3030
def w254:=0x4444ff444444ff44
def w255:=0xbb22bb22bb22bb22
def w256:=0xbbbbb0b0bbbbb0b0
def w257:=0xe0e0eeeee0e0eeee
def w258:=0xee2eee2eee2eee2e
def w259:=0xf0fc0000f0fc0000
def w260:=0xf4f44444f4f44444
def w261:=0xfcf0cc00fcf0cc00
def w262:=0xff0fcc0cff0fcc0c
def w263:=0xff0ff000ff0ff000
def w264:=0xff444444ff444444
def w265:=0xff5f0050ff5f0050
def w266:=0xffaf00a0ffaf00a0
def w267:=0xfff000f0fff000f0
def w268:=0xfff0ffc0fff0ffc0
def w269:=0xc0c00000c0c0
def w270:=0xcc0c0000cc0c
def w271:=0xf0c00000f0c0
def w272:=0x3000f0003000f0
def w273:=0x30f0300030f030
def w274:=0x44004400440044
def w275:=0xeeeeee00eeeeee
def w276:=0x202020202020202
def w277:=0x300030003000300
def w278:=0xa000a000a000a00
def w279:=0x2200220022002200
def w280:=0x2e2e2e2e2e2e2e2e
def w281:=0x3300ff003300ff00
def w282:=0x3333cccc3333cccc
def w283:=0x33f033f033f033f0
def w284:=0x33f300f033f300f0
def w285:=0x4040404040404040
def w286:=0xc0c000c0c0c000c0
def w287:=0xccc0cc00ccc0cc00
def w288:=0xcfcfcf00cfcfcf00
def w289:=0xeeeee0e0eeeee0e0
def w290:=0xf0303030f0303030
def w291:=0xf0c0f000f0c0f000
def w292:=0xf0f00030f0f00030
def w293:=0xf0f04040f0f04040
def w294:=0xf0f0f0a0f0f0f0a0
def w295:=0xf0f0fcfcf0f0fcfc
def w296:=0xffccffc0ffccffc0
def w297:=0xffcfccccffcfcccc
def w298:=0xffff00b0ffff00b0
def w299:=0xffff00e0ffff00e0
def w300:=0xffffc0f0ffffc0f0
def w301:=0xfffff0c0fffff0c0
def w302:=0x3f0000003f0000
def w303:=0xa000f000a000f0
def w304:=0xa0f0a000a0f0a0
def w305:=0xb0b0b000b0b0b0
def w306:=0xee00e000ee00e0
def w307:=0xff005000ff0050
def w308:=0xf0affaa0f0affaa
def w309:=0x303030f0303030f0
def w310:=0x3333303033333030
def w311:=0x3333332233333322
def w312:=0x33ff000033ff0000
def w313:=0x3c3c3c3c3c3c3c3c
def w314:=0x3f0c3f0c3f0c3f0c
def w315:=0x40f040f040f040f0
def w316:=0x55aa55aa55aa55aa
def w317:=0x5a5a5a5a5a5a5a5a
def w318:=0x6666666666666666
def w319:=0xaaaaaaeeaaaaaaee
def w320:=0xaaeea0e0aaeea0e0
def w321:=0xafafaf00afafaf00
def w322:=0xc0c0c000c0c0c000
def w323:=0xcc00cccccc00cccc
def w324:=0xcccccc88cccccc88
def w325:=0xccf0ccf0ccf0ccf0
def w326:=0xcfcccfcccfcccfcc
def w327:=0xee22ee22ee22ee22
def w328:=0xf0300000f0300000
def w329:=0xf030f000f030f000
def w330:=0xf040f040f040f040
def w331:=0xf0c00000f0c00000
def w332:=0xf0f00050f0f00050
def w333:=0xf0fff000f0fff000
def w334:=0xf333f000f333f000
def w335:=0xf3f3f0f0f3f3f0f0
def w336:=0xfafaaaaafafaaaaa
def w337:=0xff0f00f0ff0f00f0
def w338:=0xff55ff00ff55ff00
def w339:=0xffaaf0a0ffaaf0a0
def w340:=0xffc00000ffc00000
def w341:=0xffffffaaffffffaa
def w342:=0xee000000ee
def w343:=0xc0f00000c0f0
def w344:=0xf0fc0000f0fc
def w345:=0xc00cc000c00cc
def w346:=0x30303000303030
def w347:=0x3ff030003ff030
def w348:=0xc000cc00c000cc
def w349:=0xc0ffcc00c0ffcc
def w350:=0xccf0fc00ccf0fc
def w351:=0xe0eeee00e0eeee
def w352:=0xf000fc00f000fc
def w353:=0xf030f000f030f0
def w354:=0xf050f000f050f0
def w355:=0xf0f00000f0f000
def w356:=0xfc00cc00fc00cc
def w357:=0xc0cff0c0c0cff0c
def w358:=0xcc00cc00cc00cc0
def w359:=0xf3f00000f3f0000
def w360:=0x2222aaaa2222aaaa
def w361:=0x3030003030300030
def w362:=0x3030f0f03030f0f0
def w363:=0x30c030c030c030c0
def w364:=0x3303330033033300
def w365:=0x3333ff003333ff00
def w366:=0x3f0f00003f0f0000
def w367:=0x5555445455554454
def w368:=0x5555505055555050
def w369:=0x55f055f055f055f0
def w370:=0xa0a0f0f0a0a0f0f0
def w371:=0xa8a8a8a8a8a8a8a8
def w372:=0xafaaafaaafaaafaa
def w373:=0xbbbb00b0bbbb00b0
def w374:=0xc000c000c000c000
def w375:=0xc000f000c000f000
def w376:=0xc0c0c0ccc0c0c0cc
def w377:=0xc0ffc0c0c0ffc0c0
def w378:=0xcc0ccc00cc0ccc00
def w379:=0xcc0ccccccc0ccccc
def w380:=0xccccc000ccccc000
def w381:=0xccccccc0ccccccc0
def w382:=0xccccccfcccccccfc
def w383:=0xccccff00ccccff00
def w384:=0xccfc00f0ccfc00f0
def w385:=0xeaeaeaeaeaeaeaea
def w386:=0xee00eeeeee00eeee
def w387:=0xeee0eee0eee0eee0
def w388:=0xf0ccf0ccf0ccf0cc
def w389:=0xf0f000ccf0f000cc
def w390:=0xf0f01010f0f01010
def w391:=0xf0f03000f0f03000
def w392:=0xf0f0ccccf0f0cccc
def w393:=0xf0f0ff00f0f0ff00
def w394:=0xf0f0fff0f0f0fff0
def w395:=0xf2f2f2f2f2f2f2f2
def w396:=0xf3f03300f3f03300
def w397:=0xf3f3f300f3f3f300
def w398:=0xf444f444f444f444
def w399:=0xfc00fc00fc00fc00
def w400:=0xfcccf000fcccf000
def w401:=0xfcfc00fcfcfc00fc
def w402:=0xfcfcccfcfcfcccfc
def w403:=0xff00c000ff00c000
def w404:=0xff00ffeeff00ffee
def w405:=0xff0f0f00ff0f0f00
def w406:=0xff0faa0aff0faa0a
def w407:=0xff1f0000ff1f0000
def w408:=0xff333300ff333300
def w409:=0xff33cc00ff33cc00
def w410:=0xff4f0000ff4f0000
def w411:=0xffafaaaaffafaaaa
def w412:=0xffb0ffb0ffb0ffb0
def w413:=0xffc0ff00ffc0ff00
def w414:=0xffcc00c0ffcc00c0
def w415:=0xffcc3300ffcc3300
def w416:=0xffcfffccffcfffcc
def w417:=0xffffaafaffffaafa
def w418:=0xffffcc0cffffcc0c
def w419:=0xffffccfcffffccfc
def w420:=0xffffff50ffffff50
def w421:=0xfffffff0fffffff0
def w422:=0xc0000000c0
def w423:=0xfa000000fa
def w424:=0xfc000000fc
def w425:=0x303000003030
def w426:=0x30f0000030f0
def w427:=0xa0f00000a0f0
def w428:=0xaafa0000aafa
def w429:=0xb0b00000b0b0
def w430:=0xcc000000cc00
def w431:=0xccfc0000ccfc
def w432:=0xe0e00000e0e0
def w433:=0xf0a00000f0a0
def w434:=0xfafa0000fafa
def w435:=0xfcfc0000fcfc
def w436:=0xff0c0000ff0c
def w437:=0xff300000ff30
def w438:=0xff440000ff44
def w439:=0x30f0f00030f0f0
def w440:=0x33330000333300
def w441:=0xaf00aa00af00aa
def w442:=0xbb00b000bb00b0
def w443:=0xc0ffc000c0ffc0
def w444:=0xcc44cc00cc44cc
def w445:=0xcccc0000cccc00
def w446:=0xcf00cc00cf00cc
def w447:=0xe0e0e000e0e0e0
def w448:=0xea00ea00ea00ea
def w449:=0xfa00aa00fa00aa
def w450:=0xff004400ff0044
def w451:=0x2aa02aa02aa02aa
def w452:=0x30c030c030c030c
def w453:=0x330033003300330
def w454:=0xc4c0c4c0c4c0c4c
def w455:=0xe0c0e0c0e0c0e0c
def w456:=0xeee0eee0eee0eee
def w457:=0xf003f000f003f00
def w458:=0xf0f00f00f0f00f0
def w459:=0xf0f0ff00f0f0ff0
def w460:=0xf0ff0000f0ff000
def w461:=0xf0fffcc0f0fffcc
def w462:=0xf300f300f300f30
def w463:=0xfc00fc00fc00fc0
def w464:=0xfcc0fcc0fcc0fcc
def w465:=0xfcf00cc0fcf00cc
def w466:=0x2a2a2a2a2a2a2a2a
def w467:=0x3030300030303000
def w468:=0x3030ff303030ff30
def w469:=0x3070307030703070
def w470:=0x30f0000030f00000
def w471:=0x30f000f030f000f0
def w472:=0x30f0303030f03030
def w473:=0x30fc30fc30fc30fc
def w474:=0x3230323032303230
def w475:=0x3323332233233322
def w476:=0x3330330033303300
def w477:=0x3333300033333000
def w478:=0x3333333033333330
def w479:=0x333333cc333333cc
def w480:=0x33333f0033333f00
def w481:=0x333f3300333f3300
def w482:=0x33ff330033ff3300
def w483:=0x3f0f33003f0f3300
def w484:=0x3f333f003f333f00
def w485:=0x3f3f00303f3f0030
def w486:=0x40cc40cc40cc40cc
def w487:=0x5050005050500050
def w488:=0x50f000f050f000f0
def w489:=0x5454545454545454
def w490:=0x5505550055055500
def w491:=0x5540554055405540
def w492:=0x55f500f055f500f0
def w493:=0x5700570057005700
def w494:=0x80aa80aa80aa80aa
def w495:=0x8822882288228822
def w496:=0x88aa88aa88aa88aa
def w497:=0x88c888c888c888c8
def w498:=0x8a888a888a888a88
def w499:=0x8c8c8c8c8c8c8c8c
def w500:=0x8c8ccc8c8c8ccc8c
def w501:=0xa0a0a0f0a0a0a0f0
def w502:=0xa0aaa0aaa0aaa0aa
def w503:=0xa0e0a0e0a0e0a0e0
def w504:=0xa2a0a2a0a2a0a2a0
def w505:=0xaaaaaafaaaaaaafa
def w506:=0xaaeaaaeeaaeaaaee
def w507:=0xaaeeeeeeaaeeeeee
def w508:=0xafaf0000afaf0000
def w509:=0xbbbb0000bbbb0000
def w510:=0xc000ff00c000ff00
def w511:=0xc00cc00cc00cc00c
def w512:=0xc030c030c030c030
def w513:=0xc0c0ccc0c0c0ccc0
def w514:=0xc0cc00ccc0cc00cc
def w515:=0xc0f00000c0f00000
def w516:=0xc0f000f0c0f000f0
def w517:=0xc0fcc0fcc0fcc0fc
def w518:=0xcc40cc40cc40cc40
def w519:=0xcc88cc88cc88cc88
def w520:=0xcc8ccc88cc8ccc88
def w521:=0xcccc0ccccccc0ccc
def w522:=0xccccffc0ccccffc0
def w523:=0xccf0cc00ccf0cc00
def w524:=0xccffcc00ccffcc00
def w525:=0xce00ce00ce00ce00
def w526:=0xcececececececece
def w527:=0xcf0fcc00cf0fcc00
def w528:=0xcfcf0000cfcf0000
def w529:=0xd0d0d0d0d0d0d0d0
def w530:=0xdcdcccdcdcdcccdc
def w531:=0xdd00dd00dd00dd00
def w532:=0xeaeaaaeaeaeaaaea
def w533:=0xeceeeceeeceeecee
def w534:=0xeeaeeeaeeeaeeeae
def w535:=0xeecceecceecceecc
def w536:=0xeeee0000eeee0000
def w537:=0xeeee00e0eeee00e0
def w538:=0xeeee00eeeeee00ee
def w539:=0xeeeeeaeaeeeeeaea
def w540:=0xf000c000f000c000
def w541:=0xf00f0000f00f0000
def w542:=0xf0c0ffccf0c0ffcc
def w543:=0xf0f030f0f0f030f0
def w544:=0xf0f05000f0f05000
def w545:=0xf0f0f0c0f0f0f0c0
def w546:=0xf0fcc0ccf0fcc0cc
def w547:=0xf200f200f200f200
def w548:=0xf3003300f3003300
def w549:=0xf3f0f3f0f3f0f3f0
def w550:=0xf3f30000f3f30000
def w551:=0xf3f3c0c0f3f3c0c0
def w552:=0xf4f4f4f4f4f4f4f4
def w553:=0xf500f500f500f500
def w554:=0xf5f05500f5f05500
def w555:=0xf8faf8faf8faf8fa
def w556:=0xfa00aa00fa00aa00
def w557:=0xfabafabafabafaba
def w558:=0xfaf0faf0faf0faf0
def w559:=0xfafa0000fafa0000
def w560:=0xfafaaafafafaaafa
def w561:=0xfafafa00fafafa00
def w562:=0xfc00cc00fc00cc00
def w563:=0xfcf00000fcf00000
def w564:=0xfcfc0000fcfc0000
def w565:=0xfcfcfc00fcfcfc00
def w566:=0xfcfcfcccfcfcfccc
def w567:=0xfdccfdccfdccfdcc
def w568:=0xfdf0fdf0fdf0fdf0
def w569:=0xff00ffc0ff00ffc0
def w570:=0xff0f3300ff0f3300
def w571:=0xff0f5500ff0f5500
def w572:=0xff0fcc00ff0fcc00
def w573:=0xff22ff22ff22ff22
def w574:=0xff330030ff330030
def w575:=0xff4f4444ff4f4444
def w576:=0xff500050ff500050
def w577:=0xff8cff8cff8cff8c
def w578:=0xffaa0000ffaa0000
def w579:=0xffaa00a0ffaa00a0
def w580:=0xffaff0a0ffaff0a0
def w581:=0xffafffaaffafffaa
def w582:=0xffcc0000ffcc0000
def w583:=0xffccf0c0ffccf0c0
def w584:=0xffcf0000ffcf0000
def w585:=0xffcfff00ffcfff00
def w586:=0xffe0ffe0ffe0ffe0
def w587:=0xfff03330fff03330
def w588:=0xfff0ccc0fff0ccc0
def w589:=0xfffcffccfffcffcc
def w590:=0xffff00eeffff00ee
def w591:=0xffff00fcffff00fc
def w592:=0xffff0c0cffff0c0c
def w593:=0xffff30f0ffff30f0
def w594:=0xffff40f0ffff40f0
def w595:=0xffffaf00ffffaf00
def w596:=0xffffbb00ffffbb00
def w597:=0xffffc000ffffc000
def w598:=0xffffc0ccffffc0cc
def w599:=0xffffcf00ffffcf00
def w600:=0xffffee00ffffee00
def w601:=0xffffff0cffffff0c
def w602:=0xffffff44ffffff44
def w603:=0x3f0000003f00
def w604:=0x505000005050
def w605:=0xc0cc0000c0cc
def w606:=0xff500000ff50
def w607:=0xa000a000a000a
def w608:=0xc000c000c000c
def w609:=0xcffcc000cffcc
def w610:=0xe000e000e000e
def w611:=0xe00ee000e00ee
def w612:=0xeeeee000eeeee
def w613:=0xf000a000f000a
def w614:=0xf000c000f000c
def w615:=0xf00aa000f00aa
def w616:=0xfff00000fff00
def w617:=0x22002200220022
def w618:=0x2288aa002288aa
def w619:=0x22aa220022aa22
def w620:=0x2e002e002e002e
def w621:=0x3300cc003300cc
def w622:=0x33ff000033ff00
def w623:=0x33ff300033ff30
def w624:=0x3ff0f0003ff0f0
def w625:=0x3fff00003fff00
def w626:=0x3fffc0003fffc0
def w627:=0x50505000505050
def w628:=0x55550000555500
def w629:=0x55ff500055ff50
def w630:=0x5a005a005a005a
def w631:=0x66006600660066
def w632:=0x88008800880088
def w633:=0xa000a000a000a0
def w634:=0xa0ffaa00a0ffaa
def w635:=0xaaffaa00aaffaa
def w636:=0xaf000000af0000
def w637:=0xbb000000bb0000
def w638:=0xc030f000c030f0
def w639:=0xcc000000cc0000
def w640:=0xcc0ccc00cc0ccc
def w641:=0xccc0cc00ccc0cc
def w642:=0xcceeee00cceeee
def w643:=0xccff0000ccff00
def w644:=0xccffc000ccffc0
def w645:=0xce00ce00ce00ce
def w646:=0xe000ee00e000ee
def w647:=0xee000000ee0000
def w648:=0xee00ea00ee00ea
def w649:=0xeeaaea00eeaaea
def w650:=0xf0001000f00010
def w651:=0xf0004000f00040
def w652:=0xf000aa00f000aa
def w653:=0xf000cc00f000cc
def w654:=0xf0eefe00f0eefe
def w655:=0xf0ff0000f0ff00
def w656:=0xf200f200f200f2
def w657:=0xf300c000f300c0
def w658:=0xf4004400f40044
def w659:=0xfcccfc00fcccfc
def w660:=0xfe00fe00fe00fe
def w661:=0xff00b000ff00b0
def w662:=0xffcccc00ffcccc
def w663:=0x303330003033300
def w664:=0x303ff000303ff00
def w665:=0x404040404040404
def w666:=0x4cc44cc04cc44cc
def w667:=0x500050005000500
def w668:=0x505550005055500
def w669:=0x550055005500550
def w670:=0x606060606060606
def w671:=0x808080808080808
def w672:=0x8cc08cc08cc08cc
def w673:=0xa0e0a0e0a0e0a0e
def w674:=0xa8a0a8a0a8a0a8a
def w675:=0xaa00aa00aa00aa0
def w676:=0xafa0afa0afa0afa
def w677:=0xc000c000c000c00
def w678:=0xc00cc000c00cc00
def w679:=0xc00cccc0c00cccc
def w680:=0xc0c0cfc0c0c0cfc
def w681:=0xc0ccc000c0ccc00
def w682:=0xc0cff000c0cff00
def w683:=0xccc4ccc0ccc4ccc
def w684:=0xccccccc0ccccccc
def w685:=0xcee0cee0cee0cee
def w686:=0xcfcccfc0cfcccfc
def w687:=0xe0e0eee0e0e0eee
def w688:=0xe0eee0e0e0eee0e
def w689:=0xeae0eae0eae0eae
def w690:=0xf00cfcc0f00cfcc
def w691:=0xf040f040f040f04
def w692:=0xf0a0f0a0f0a0f0a
def w693:=0xf0e0f0e0f0e0f0e
def w694:=0xf0f000c0f0f000c
def w695:=0xf0f03000f0f0300
def w696:=0xf0f04040f0f0404
def w697:=0xf0f05000f0f0500
def w698:=0xf0f0c000f0f0c00
def w699:=0xf0f0f0a0f0f0f0a
def w700:=0xf0f0faa0f0f0faa
def w701:=0xf0f33000f0f3300
def w702:=0xf0f3f000f0f3f00
def w703:=0xf0fcccc0f0fcccc
def w704:=0xf0ff0c00f0ff0c0
def w705:=0xf0fff500f0fff50
def w706:=0xf0fffaa0f0fffaa
def w707:=0xf0fffc00f0fffc0
def w708:=0xf3ff0c00f3ff0c0
def w709:=0xf3ff0f00f3ff0f0
def w710:=0xff03fc00ff03fc0
def w711:=0xfff0aaa0fff0aaa
def w712:=0xfff0ccc0fff0ccc
def w713:=0x1010101010101010
def w714:=0x101010f0101010f0
def w715:=0x10f0101010f01010
def w716:=0x10f010f010f010f0
def w717:=0x1100110011001100
def w718:=0x1144114411441144
def w719:=0x1212121212121212
def w720:=0x2020202020202020
def w721:=0x20f020f020f020f0
def w722:=0x2222aa222222aa22
def w723:=0x2222aa2a2222aa2a
def w724:=0x2232223222322232
def w725:=0x2288228822882288
def w726:=0x22a222a222a222a2
def w727:=0x22ee22ee22ee22ee
def w728:=0x2323332223233322
def w729:=0x2aaa2aaa2aaa2aaa
def w730:=0x3000300030003000
def w731:=0x30c0f0f030c0f0f0
def w732:=0x30f0300030f03000
def w733:=0x30f0f0f030f0f0f0
def w734:=0x30fa30fa30fa30fa
def w735:=0x30ff303030ff3030
def w736:=0x32ba32ba32ba32ba
def w737:=0x33003f0033003f00
def w738:=0x3310331033103310
def w739:=0x3322332233223322
def w740:=0x3332333233323332
def w741:=0x333300f0333300f0
def w742:=0x333c33cc333c33cc
def w743:=0x33c333cc33c333cc
def w744:=0x33cc000033cc0000
def w745:=0x33f0330033f03300
def w746:=0x33f3330033f33300
def w747:=0x33ff30f033ff30f0
def w748:=0x3c3c3ccc3c3c3ccc
def w749:=0x3c3ccc3c3c3ccc3c
def w750:=0x3f000f003f000f00
def w751:=0x3f00ff003f00ff00
def w752:=0x3f0fc0f03f0fc0f0
def w753:=0x3f3ff0303f3ff030
def w754:=0x3f3fff003f3fff00
def w755:=0x404040f0404040f0
def w756:=0x40f0404040f04040
def w757:=0x4400440044004400
def w758:=0x444444f4444444f4
def w759:=0x4455445444554454
def w760:=0x44cc44cc44cc44cc
def w761:=0x44f4444444f44444
def w762:=0x44ff444444ff4444
def w763:=0x4544454445444544
def w764:=0x4848484848484848
def w765:=0x4c444c444c444c44
def w766:=0x4ccc4ccc4ccc4ccc
def w767:=0x4e4e4e4e4e4e4e4e
def w768:=0x4f004f004f004f00
def w769:=0x4f444f444f444f44
def w770:=0x4f4f44444f4f4444
def w771:=0x5000500050005000
def w772:=0x5050500050505000
def w773:=0x5050ff505050ff50
def w774:=0x50f050f050f050f0
def w775:=0x50ff505050ff5050
def w776:=0x5150515051505150
def w777:=0x5550550055505500
def w778:=0x5554555455545554
def w779:=0x5555500055555000
def w780:=0x5555555055555550
def w781:=0x555555f0555555f0
def w782:=0x55f0550055f05500
def w783:=0x5a005a005a005a00
def w784:=0x5d4c5d4c5d4c5d4c
def w785:=0x5f0c5f0c5f0c5f0c
def w786:=0x5f0f55005f0f5500
def w787:=0x5f505f505f505f50
def w788:=0x6060606060606060
def w789:=0x6600660066006600
def w790:=0x7050705070507050
def w791:=0x70f070f070f070f0
def w792:=0x7272727272727272
def w793:=0x7300730073007300
def w794:=0x7570757075707570
def w795:=0x7730773077307730
def w796:=0x7744774477447744
def w797:=0x7f007f007f007f00
def w798:=0x8080808080808080
def w799:=0x80a280a280a280a2
def w800:=0x8282828282828282
def w801:=0x8800880088008800
def w802:=0x8844884488448844
def w803:=0x88ee88ee88ee88ee
def w804:=0x8aaa8aaa8aaa8aaa
def w805:=0x8c8ccc888c8ccc88
def w806:=0x8ccc8ccc8ccc8ccc
def w807:=0x8e8e8e8e8e8e8e8e
def w808:=0xa000a000a000a000
def w809:=0xa050a050a050a050
def w810:=0xa0e0e0e0a0e0e0e0
def w811:=0xa0f00000a0f00000
def w812:=0xa0f0a000a0f0a000
def w813:=0xa0faa0faa0faa0fa
def w814:=0xa222a222a222a222
def w815:=0xa2aaa2aaa2aaa2aa
def w816:=0xaa00ff00aa00ff00
def w817:=0xaa0aaa0aaa0aaa0a
def w818:=0xaa0aaafaaa0aaafa
def w819:=0xaa80aa80aa80aa80
def w820:=0xaa8aaa8aaa8aaa8a
def w821:=0xaaa2aaa2aaa2aaa2
def w822:=0xaaa8aaa8aaa8aaa8
def w823:=0xaaaa00f0aaaa00f0
def w824:=0xaaaaff00aaaaff00
def w825:=0xaaaeaaaeaaaeaaae
def w826:=0xaaaeaaeeaaaeaaee
def w827:=0xaabaaabaaabaaaba
def w828:=0xaaccaaccaaccaacc
def w829:=0xaaeeaeeeaaeeaeee
def w830:=0xaaf0aa00aaf0aa00
def w831:=0xaaf0aaf0aaf0aaf0
def w832:=0xaafaaa0aaafaaa0a
def w833:=0xaaff0000aaff0000
def w834:=0xaaffa0f0aaffa0f0
def w835:=0xaaffaaaaaaffaaaa
def w836:=0xaaffaafaaaffaafa
def w837:=0xacacacacacacacac
def w838:=0xaeaaaeaaaeaaaeaa
def w839:=0xaeaeaeeeaeaeaeee
def w840:=0xafaf00a0afaf00a0
def w841:=0xafafffaaafafffaa
def w842:=0xb000b000b000b000
def w843:=0xb0b00000b0b00000
def w844:=0xb0b000b0b0b000b0
def w845:=0xb0b0b000b0b0b000
def w846:=0xb0f0b0f0b0f0b0f0
def w847:=0xb2b2b2b2b2b2b2b2
def w848:=0xb8b8b8b8b8b8b8b8
def w849:=0xbaaabaaabaaabaaa
def w850:=0xbb0bbb00bb0bbb00
def w851:=0xbbaab0a0bbaab0a0
def w852:=0xbbaabfaabbaabfaa
def w853:=0xbbb0bb00bbb0bb00
def w854:=0xbbb0bbb0bbb0bbb0
def w855:=0xbbbbb000bbbbb000
def w856:=0xbebebebebebebebe
def w857:=0xbf0f0000bf0f0000
def w858:=0xbf0fbb00bf0fbb00
def w859:=0xbfaabfaabfaabfaa
def w860:=0xc0c00000c0c00000
def w861:=0xc0c000ccc0c000cc
def w862:=0xc0eec0eec0eec0ee
def w863:=0xc0f0c000c0f0c000
def w864:=0xc0ff00f0c0ff00f0
def w865:=0xc300c300c300c300
def w866:=0xc4c4c4c4c4c4c4c4
def w867:=0xc8c0c8c0c8c0c8c0
def w868:=0xc8ccc8ccc8ccc8cc
def w869:=0xcacacacacacacaca
def w870:=0xcc000000cc000000
def w871:=0xcc00cc0ccc00cc0c
def w872:=0xcc00ff00cc00ff00
def w873:=0xcc0cccfccc0cccfc
def w874:=0xcc330000cc330000
def w875:=0xcc4ccc4ccc4ccc4c
def w876:=0xccaaccaaccaaccaa
def w877:=0xccc4ccc4ccc4ccc4
def w878:=0xccc8ccc8ccc8ccc8
def w879:=0xcccc00f0cccc00f0
def w880:=0xcccc0c0ccccc0c0c
def w881:=0xccccccf0ccccccf0
def w882:=0xccceccceccceccce
def w883:=0xccecccecccecccec
def w884:=0xccfccc0cccfccc0c
def w885:=0xccff0000ccff0000
def w886:=0xccffc0f0ccffc0f0
def w887:=0xccffccccccffcccc
def w888:=0xccffccfcccffccfc
def w889:=0xcdcccdcccdcccdcc
def w890:=0xcf0ccf0ccf0ccf0c
def w891:=0xcfc0cfc0cfc0cfc0
def w892:=0xcfcf00c0cfcf00c0
def w893:=0xcfcfff00cfcfff00
def w894:=0xcfcfffcccfcfffcc
def w895:=0xcffccffccffccffc
def w896:=0xdcccdcccdcccdccc
def w897:=0xdcdcdcdcdcdcdcdc
def w898:=0xdd44dd44dd44dd44
def w899:=0xdd88dd88dd88dd88
def w900:=0xddeeddeeddeeddee
def w901:=0xdf00df00df00df00
def w902:=0xe000e000e000e000
def w903:=0xe020e020e020e020
def w904:=0xe0c0e0c0e0c0e0c0
def w905:=0xe0e00000e0e00000
def w906:=0xe0e000e0e0e000e0
def w907:=0xe0e0e000e0e0e000
def w908:=0xe0ece0ece0ece0ec
def w909:=0xe0eee0eee0eee0ee
def w910:=0xe0f0e0f0e0f0e0f0
def w911:=0xe2e2e2e2e2e2e2e2
def w912:=0xe8e8e8e8e8e8e8e8
def w913:=0xea00ea00ea00ea00
def w914:=0xeaaaeaaaeaaaeaaa
def w915:=0xeaeaaaeeeaeaaaee
def w916:=0xeaeeeaeeeaeeeaee
def w917:=0xeccceccceccceccc
def w918:=0xece0ece0ece0ece0
def w919:=0xee0eee00ee0eee00
def w920:=0xee0eeeeeee0eeeee
def w921:=0xee44ee44ee44ee44
def w922:=0xee88ee88ee88ee88
def w923:=0xeea0eea0eea0eea0
def w924:=0xeee0ee00eee0ee00
def w925:=0xeeeea0e0eeeea0e0
def w926:=0xeeeee000eeeee000
def w927:=0xeeeeee0eeeeeee0e
def w928:=0xef00ef00ef00ef00
def w929:=0xef0fee00ef0fee00
def w930:=0xf0000000f0000000
def w931:=0xf0003000f0003000
def w932:=0xf000a000f000a000
def w933:=0xf000f030f000f030
def w934:=0xf000f050f000f050
def w935:=0xf000f0c0f000f0c0
def w936:=0xf000fcccf000fccc
def w937:=0xf000ff00f000ff00
def w938:=0xf010f010f010f010
def w939:=0xf0300030f0300030
def w940:=0xf030c000f030c000
def w941:=0xf050f000f050f000
def w942:=0xf070f070f070f070
def w943:=0xf0a00000f0a00000
def w944:=0xf0a000a0f0a000a0
def w945:=0xf0a0ffaaf0a0ffaa
def w946:=0xf0aaf0aaf0aaf0aa
def w947:=0xf0c000c0f0c000c0
def w948:=0xf0c0f030f0c0f030
def w949:=0xf0d0f0d0f0d0f0d0
def w950:=0xf0e0f0e0f0e0f0e0
def w951:=0xf0f000b0f0f000b0
def w952:=0xf0f000e0f0f000e0
def w953:=0xf0f000eef0f000ee
def w954:=0xf0f0a0f0f0f0a0f0
def w955:=0xf0f0b000f0f0b000
def w956:=0xf0f0c0f0f0f0c0f0
def w957:=0xf0f0cc00f0f0cc00
def w958:=0xf0f0e000f0f0e000
def w959:=0xf0f0f010f0f0f010
def w960:=0xf0f0f040f0f0f040
def w961:=0xf0f0f0ccf0f0f0cc
def w962:=0xf0f0f0fcf0f0f0fc
def w963:=0xf0f0fefef0f0fefe
def w964:=0xf0f0ffc0f0f0ffc0
def w965:=0xf0f0fffaf0f0fffa
def w966:=0xf0f0fffcf0f0fffc
def w967:=0xf0f2f0f2f0f2f0f2
def w968:=0xf0f8f0f8f0f8f0f8
def w969:=0xf0ffa0aaf0ffa0aa
def w970:=0xf0ffc0ccf0ffc0cc
def w971:=0xf1f0f1f0f1f0f1f0
def w972:=0xf330f330f330f330
def w973:=0xf3c0f3c0f3c0f3c0
def w974:=0xf3fcf3fcf3fcf3fc
def w975:=0xf4f0f4f0f4f0f4f0
def w976:=0xf4f444f4f4f444f4
def w977:=0xf4f4f444f4f4f444
def w978:=0xf550f550f550f550
def w979:=0xf555f000f555f000
def w980:=0xf5a0f5a0f5a0f5a0
def w981:=0xf5faf5faf5faf5fa
def w982:=0xf700f700f700f700
def w983:=0xf8c8f8c8f8c8f8c8
def w984:=0xf8f0f8f0f8f0f8f0
def w985:=0xfa50fa50fa50fa50
def w986:=0xfa88fa88fa88fa88
def w987:=0xfaa0faa0faa0faa0
def w988:=0xfafa00fafafa00fa
def w989:=0xfafafaaafafafaaa
def w990:=0xfaffaaaafaffaaaa
def w991:=0xfb00fb00fb00fb00
def w992:=0xfbf0bb00fbf0bb00
def w993:=0xfc0cfc0cfc0cfc0c
def w994:=0xfc0cfcccfc0cfccc
def w995:=0xfc30fc30fc30fc30
def w996:=0xfcc0fcc0fcc0fcc0
def w997:=0xfcecfcecfcecfcec
def w998:=0xfcf3f0f0fcf3f0f0
def w999:=0xfcf8fcf8fcf8fcf8
def w1000:=0xfcfc0cccfcfc0ccc
def w1001:=0xfcfccc0cfcfccc0c
def w1002:=0xfcffccccfcffcccc
def w1003:=0xfe00fe00fe00fe00
def w1004:=0xfeaafeaafeaafeaa
def w1005:=0xfef0ee00fef0ee00
def w1006:=0xfefefefefefefefe
def w1007:=0xff0000f0ff0000f0
def w1008:=0xff000f00ff000f00
def w1009:=0xff00ccccff00cccc
def w1010:=0xff04ff04ff04ff04
def w1011:=0xff08ff08ff08ff08
def w1012:=0xff0aff0aff0aff0a
def w1013:=0xff0effeeff0effee
def w1014:=0xff0f0030ff0f0030
def w1015:=0xff0f0050ff0f0050
def w1016:=0xff0f00c0ff0f00c0
def w1017:=0xff0f3000ff0f3000
def w1018:=0xff0f4404ff0f4404
def w1019:=0xff0f5000ff0f5000
def w1020:=0xff0faa00ff0faa00
def w1021:=0xff0fc000ff0fc000
def w1022:=0xff0fccccff0fcccc
def w1023:=0xff0fffccff0fffcc
def w1024:=0xff10ff10ff10ff10
def w1025:=0xff110010ff110010
def w1026:=0xff1f0010ff1f0010
def w1027:=0xff20ff20ff20ff20
def w1028:=0xff300000ff300000
def w1029:=0xff300030ff300030
def w1030:=0xff303030ff303030
def w1031:=0xff33ff30ff33ff30
def w1032:=0xff33ffccff33ffcc
def w1033:=0xff3cff3cff3cff3c
def w1034:=0xff3f0f30ff3f0f30
def w1035:=0xff3f3f00ff3f3f00
def w1036:=0xff4f0040ff4f0040
def w1037:=0xff4fff44ff4fff44
def w1038:=0xff505050ff505050
def w1039:=0xff550050ff550050
def w1040:=0xff55ff50ff55ff50
def w1041:=0xff80ff80ff80ff80
def w1042:=0xffa8ffa8ffa8ffa8
def w1043:=0xffaa00aaffaa00aa
def w1044:=0xffaafaaaffaafaaa
def w1045:=0xffaf0000ffaf0000
def w1046:=0xffafff00ffafff00
def w1047:=0xffbbff00ffbbff00
def w1048:=0xffbf00b0ffbf00b0
def w1049:=0xffbfb0b0ffbfb0b0
def w1050:=0xffccfcccffccfccc
def w1051:=0xffccff0cffccff0c
def w1052:=0xffcf00ccffcf00cc
def w1053:=0xffcfcf00ffcfcf00
def w1054:=0xffcff0c0ffcff0c0
def w1055:=0xffeeff00ffeeff00
def w1056:=0xffeeffeeffeeffee
def w1057:=0xffef00e0ffef00e0
def w1058:=0xfff00030fff00030
def w1059:=0xfff00050fff00050
def w1060:=0xfff000c0fff000c0
def w1061:=0xfff01110fff01110
def w1062:=0xfff03300fff03300
def w1063:=0xfff03f00fff03f00
def w1064:=0xfff04440fff04440
def w1065:=0xfff05500fff05500
def w1066:=0xfff0aa00fff0aa00
def w1067:=0xfff0aaa0fff0aaa0
def w1068:=0xfff0af00fff0af00
def w1069:=0xfff0cc00fff0cc00
def w1070:=0xfff0ccf0fff0ccf0
def w1071:=0xfff0cf00fff0cf00
def w1072:=0xfff0ff10fff0ff10
def w1073:=0xfff0ff30fff0ff30
def w1074:=0xfff0ff40fff0ff40
def w1075:=0xfff0ffa0fff0ffa0
def w1076:=0xfff0ffccfff0ffcc
def w1077:=0xfff0fffcfff0fffc
def w1078:=0xfff3ff00fff3ff00
def w1079:=0xfff3ffc0fff3ffc0
def w1080:=0xfff44444fff44444
def w1081:=0xfff4ff44fff4ff44
def w1082:=0xfff4fff4fff4fff4
def w1083:=0xfffaff00fffaff00
def w1084:=0xfffaffaafffaffaa
def w1085:=0xfffafffafffafffa
def w1086:=0xfffcff00fffcff00
def w1087:=0xfffcfffcfffcfffc
def w1088:=0xffff00faffff00fa
def w1089:=0xffff0cccffff0ccc
def w1090:=0xffff50f0ffff50f0
def w1091:=0xffffa0f0ffffa0f0
def w1092:=0xffffafaaffffafaa
def w1093:=0xffffb0b0ffffb0b0
def w1094:=0xffffccc0ffffccc0
def w1095:=0xffffcfccffffcfcc
def w1096:=0xffffe0e0ffffe0e0
def w1097:=0xfffff030fffff030
def w1098:=0xfffff0a0fffff0a0
def w1099:=0xfffff300fffff300
def w1100:=0xfffffa00fffffa00
def w1101:=0xfffffc00fffffc00
def w1102:=0xffffff30ffffff30
def w1103:=0xffffffff00000000

def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2:=[[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2:=[[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 10272304543006887566
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,128]
def s2_QM : List Nat := [1,16,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3:=[[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1736164148113840152
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16]
def s3_QM : List Nat := [1,2,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14]]
def s3_d_2:=[[w52,w41,w2],[w57,w27,w0],[w466,w2,w3],[w124,w0,w3],[w126,w0,w3],[w489,w2,w3],[w68,w16,w3],[w371,w2,w3],[w0,w51,w2],[w0,w127,w3],[w0,w2,w529],[w0,w2,w395],[w0,w2,w552],[w0,w129,w3],[w2,w385,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 15 = s3_d_2.length := rfl
def s3_d_3:=[[w52,w0,w2,w3],[w57,w0,w2,w3],[w54,w0,w2,w3],[w27,w0,w2,w3],[w19,w0,w2,w3],[w41,w0,w2,w3],[w68,w0,w2,w3],[w73,w0,w2,w3],[w0,w9,w2,w3],[w0,w2,w16,w3],[w0,w2,w3,w69],[w0,w2,w3,w49]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 15) (nx := s3_x_2) (decHints s3_P 18 [0x3b52b2081b1a0b10,0x674923]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 12 = s3_d_3.length := rfl
def s3_d_4:=[[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 12) (nx := s3_x_3) (decHints s3_P 12 [0x410b860a75392]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 184087443720241806
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,7,9],[0,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,128,512]
def s4_QM : List Nat := [1,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,4,2,5,6,7,8,9,10]]
def s4_d_2:=[[w8,w120,w3],[w8,w0,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3:=[[w8,w57,w0,w3],[w8,w54,w0,w3],[w8,w68,w0,w3],[w8,w0,w3,w49],[w219,w0,w2,w3],[w120,w2,w3,w1],[w0,w2,w3,w573],[w0,w2,w122,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [0x3232]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 8 = s4_d_3.length := rfl
def s4_d_4:=[[w8,w0,w2,w3],[w52,w0,w2,w3,w1],[w57,w0,w2,w3,w1],[w54,w0,w2,w3,w1],[w68,w0,w2,w3,w1],[w0,w2,w3,w49,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 8) (nx := s4_x_3) (decHints s4_P 19 [0x54a3092811263500,0x706]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 6 = s4_d_4.length := rfl
def s4_d_5:=[[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 6) (nx := s4_x_4) (decHints s4_P 19 [0x45841e013141617,0x2e021e]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 776882790012029640
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,64,128,512,2048]
def s5_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_3:=[[w8,w0,w3,w1],[w52,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4:=[[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 4 [0x2130]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 12948046500200494
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 4095 4 12 4096 68736258049 281474976710655 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3:=[[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 252205427482166144
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [128,256,512]
def s7_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 8191 3 13 8192 67117057 549755813887 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5:=[[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0xcfe0]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 162132060524249664
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[6,9],[0,1,2,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,512]
def s8_QM : List Nat := [1,2,4,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 16383 2 14 16384 16385 268435455 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[518,0,1,4,22,53,20,135,158,159,28,59,85,113,117,122],[123,129,143,145,161,2,3,5,7,14,23,64,95,100,106,124],[131,136,138,153,154,163,167,6,17,21,34,36,38,62,63,70],[71,74,87,90,93,99,103,107,110,115,128,132,140,155,170,178],[190,354,8,9,10,11,12,13,15,16,19,25,26,27,32,35],[42,43,44,48,50,56,57,60,66,69,75,80,84,89,91,92],[96,98,104,147,169,177,214,234,244,268,300,335,341,365,374,391],[18,24,29,31,37,46,47,49,51,54,58,61,65,67,68,72],[73,76,78,81,83,97,105,116,118,119,120,121,125,127,130,133],[134,137,139,144,146,148,151,157,160,162,166,171,186,187,189,191],[198,204,279,398,414,421,435,440,447,464,468,480,485,491,498,501],[506,509,513,515,521,524,526,528,533,537,539,543,551,556,563,576],[590,596,606,620,30,33,39,40,41,45,52,55,79,82,86,88],[94,101,102,108,109,111,112,114,126,141,142,150,152,156,165,168],[172,183,185,188,194,196,220,221,223,224,227,228,237,240,253,256],[276,281,293,323,324,355,367,368,370,77,149,164,173,174,175,176],[184,195,199,200,201,203,206,216,222,229,231]]
def s8_d_2:=[[w274,w279,w3],[w91,w278,w2],[w630,w52,w2],[w631,w54,w3],[w29,w277,w0],[w8,w452,w0],[w8,w725,w3],[w8,w504,w3],[w8,w0,w555],[w448,w0,w49],[w37,w137,w3],[w37,w120,w3],[w37,w0,w122],[w37,w0,w117],[w5,w453,w0],[w5,w675,w2],[w5,w498,w2],[w5,w0,w533],[w113,w134,w2],[w113,w145,w2],[w113,w0,w129],[w113,w0,w89],[w276,w285,w1],[w451,w9,w1],[w669,w39,w2],[w670,w19,w1],[w52,w764,w1],[w52,w518,w1],[w52,w2,w577],[w134,w127,w1],[w134,w87,w1],[w134,w2,w99],[w454,w59,w3],[w358,w39,w0],[w58,w136,w0],[w58,w146,w3],[w58,w147,w3],[w58,w0,w156],[w685,w0,w3],[w455,w2,w25],[w135,w126,w1],[w135,w150,w1],[w135,w2,w158],[w135,w2,w159],[w689,w2,w1],[w39,w497,w0],[w39,w2,w534],[w136,w144,w0],[w136,w2,w154],[w136,w2,w100],[w718,w34,w3],[w719,w41,w1],[w54,w788,w1],[w54,w330,w1],[w54,w3,w412],[w137,w44,w1],[w137,w35,w1],[w137,w3,w60],[w469,w59,w2],[w363,w34,w0],[w63,w138,w0],[w63,w146,w2],[w63,w147,w2],[w63,w0,w152],[w734,w0,w2],[w474,w3,w25],[w124,w142,w1],[w124,w155,w1],[w124,w3,w158],[w124,w3,w159],[w736,w3,w1],[w34,w503,w0],[w34,w3,w557],[w138,w86,w0],[w138,w154,w3],[w138,w3,w100],[w19,w789,w3],[w19,w3,w547],[w19,w568,w1],[w126,w82,w3],[w126,w3,w131],[w126,w157,w1],[w41,w783,w2],[w41,w2,w525],[w41,w567,w1],[w491,w49,w1],[w139,w143,w3],[w139,w3,w130],[w139,w122,w1],[w139,w117,w1],[w140,w141,w2],[w140,w2,w107],[w140,w129,w1],[w140,w89,w1],[w493,w0,w9],[w784,w3,w1],[w141,w0,w127],[w141,w0,w87],[w141,w114,w2],[w785,w0,w2],[w142,w2,w82],[w142,w2,w131],[w142,w153,w1],[w794,w2,w1],[w143,w0,w44],[w143,w0,w35],[w143,w148,w3],[w795,w0,w3],[w800,w9,w1],[w802,w59,w3],[w144,w146,w3],[w144,w147,w3],[w144,w0,w156],[w803,w0,w3],[w145,w127,w1],[w145,w87,w1],[w145,w2,w99],[w807,w2,w1],[w809,w59,w2],[w86,w146,w2],[w86,w147,w2],[w86,w0,w152],[w813,w0,w2],[w120,w44,w1],[w120,w35,w1],[w120,w3,w60],[w0,w9,w865],[w0,w127,w107],[w0,w87,w107],[w0,w2,w890],[w0,w44,w130],[w0,w912,w1],[w0,w918,w1],[w0,w129,w99],[w0,w35,w130],[w0,w3,w972],[w0,w983,w1],[w0,w122,w60],[w0,w996,w1],[w0,w89,w99],[w0,w117,w60],[w0,w49,w1033],[w114,w2,w107],[w114,w129,w1],[w114,w89,w1],[w847,w3,w1],[w148,w3,w130],[w148,w122,w1],[w148,w117,w1],[w856,w49,w1],[w150,w82,w3],[w150,w3,w131],[w150,w157,w1],[w2,w82,w155],[w2,w922,w3],[w2,w923,w3],[w2,w154,w156],[w2,w155,w131],[w2,w3,w986],[w2,w3,w987],[w2,w156,w100],[w2,w978,w1],[w2,w157,w158],[w2,w157,w159],[w2,w981,w25],[w152,w154,w3],[w152,w3,w100],[w898,w3,w1],[w153,w155,w1],[w153,w3,w158],[w153,w3,w159],[w900,w3,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 172 = s8_d_2.length := by decide +kernel
def s8_d_3_0:=[[w274,w54,w3,w1],[w274,w34,w0,w3],[w274,w59,w2,w3],[w91,w52,w2,w1],[w91,w39,w0,w2],[w91,w59,w2,w3],[w76,w8,w54,w3],[w76,w5,w52,w2],[w76,w58,w0,w3],[w76,w135,w2,w1],[w76,w63,w0,w2],[w76,w124,w3,w1],[w76,w144,w0,w3],[w76,w86,w0,w2],[w76,w2,w82,w3],[w76,w2,w154,w3],[w76,w2,w3,w131],[w76,w2,w3,w100],[w76,w2,w157,w1],[w76,w153,w3,w1],[w29,w39,w0,w2],[w29,w34,w0,w3],[w29,w0,w49,w1],[w8,w277,w0,w3],[w8,w57,w39,w0],[w8,w136,w0,w2],[w8,w279,w0,w3],[w8,w137,w3,w1],[w8,w34,w0,w3],[w8,w138,w0,w3],[w8,w92,w0,w3],[w8,w143,w0,w3],[w8,w68,w59,w3],[w8,w496,w0,w3],[w8,w120,w3,w1],[w8,w146,w2,w3],[w8,w147,w2,w3],[w8,w0,w2,w156],[w8,w0,w152,w3],[w8,w0,w3,w130],[w8,w0,w3,w549],[w8,w0,w122,w1],[w8,w0,w117,w1],[w8,w0,w49,w32],[w645,w0,w2,w3],[w448,w0,w2,w3],[w37,w57,w0,w3],[w37,w135,w0,w2],[w37,w54,w0,w3],[w37,w34,w0,w3],[w37,w68,w0,w3],[w37,w0,w36,w3],[w37,w0,w2,w44],[w37,w0,w2,w3],[w37,w0,w152,w3],[w37,w0,w3,w49],[w5,w277,w0,w2],[w5,w278,w0,w2],[w5,w134,w2,w1],[w5,w39,w0,w2],[w5,w136,w0,w2],[w5,w104,w0,w2],[w5,w27,w34,w0],[w5,w138,w0,w3],[w5,w141,w0,w2],[w5,w145,w2,w1],[w5,w73,w59,w2],[w5,w502,w0,w2],[w5,w146,w2,w3],[w5,w147,w2,w3],[w5,w0,w2,w107],[w5,w0,w2,w326],[w5,w0,w2,w156],[w5,w0,w152,w3],[w5,w0,w129,w1],[w5,w0,w89,w1],[w5,w0,w49,w15],[w656,w0,w2,w3],[w113,w52,w0,w2],[w113,w39,w0,w2],[w113,w27,w0,w2],[w113,w124,w0,w3],[w113,w73,w0,w2],[w113,w0,w127,w3],[w113,w0,w2,w20],[w113,w0,w2,w3],[w113,w0,w2,w156],[w113,w0,w2,w49],[w660,w0,w2,w3],[w276,w19,w3,w1],[w276,w41,w2,w1],[w276,w0,w9,w1],[w451,w2,w3,w1],[w277,w0,w9,w1],[w672,w0,w3,w1],[w278,w41,w2,w1],[w278,w2,w3,w25],[w52,w57,w19,w1],[w52,w285,w2,w1],[w52,w126,w3,w1],[w52,w41,w2,w1],[w52,w140,w2,w1],[w52,w317,w2,w1],[w52,w142,w2,w1],[w52,w68,w9,w1],[w52,w499,w2,w1],[w52,w0,w127,w1],[w52,w0,w87,w1],[w52,w0,w2,w99],[w52,w114,w2,w1],[w52,w150,w3,w1],[w52,w2,w155,w1],[w52,w2,w3,w158],[w52,w2,w3,w159],[w52,w2,w1,w85],[w52,w2,w25,w32],[w673,w0,w2,w1],[w674,w2,w3,w1],[w134,w57,w2,w1],[w134,w58,w3,w1],[w134,w41,w2,w1],[w134,w9,w2,w1],[w134,w2,w155,w1],[w134,w2,w3,w1],[w134,w2,w69,w1],[w134,w2,w1,w32],[w134,w3,w89,w1],[w676,w0,w2,w1],[w57,w139,w3,w1],[w57,w141,w0,w2],[w57,w145,w2,w1],[w57,w0,w2,w107],[w57,w0,w44,w1],[w57,w0,w129,w1],[w57,w0,w35,w1],[w57,w0,w3,w60],[w57,w0,w89,w1],[w57,w148,w3,w1],[w454,w0,w3,w1],[w58,w39,w0,w3],[w58,w34,w0,w3],[w58,w59,w0,w3],[w58,w0,w3,w130],[w58,w0,w3,w1],[w58,w0,w3,w15],[w58,w0,w3,w32],[w58,w3,w100,w1],[w455,w0,w2,w1],[w135,w19,w2,w1],[w135,w41,w2,w1],[w135,w68,w2,w1],[w135,w73,w2,w1],[w135,w0,w2,w82],[w135,w0,w2,w1],[w135,w114,w2,w1],[w135,w2,w1,w25],[w39,w104,w0,w2],[w39,w63,w0,w2],[w39,w41,w47,w2],[w39,w140,w2,w1],[w39,w144,w0,w3],[w39,w86,w0,w2],[w39,w0,w106,w2],[w39,w0,w9,w36],[w39,w0,w127,w1],[w39,w0,w31,w2],[w39,w0,w87,w1],[w39,w0,w2,w99],[w39,w114,w2,w1],[w39,w2,w154,w3],[w39,w2,w3,w100],[w39,w2,w69,w25],[w691,w0,w2,w1],[w136,w47,w0,w2],[w136,w139,w2,w1],[w136,w146,w2,w1],[w136,w0,w36,w2],[w136,w0,w2,w20],[w136,w0,w2,w1],[w136,w0,w2,w99],[w136,w0,w2,w25],[w693,w0,w2,w1],[w464,w0,w2,w3],[w104,w0,w2,w3],[w104,w0,w2,w1],[w721,w0,w2,w1],[w279,w19,w3,w1],[w279,w2,w3,w25],[w54,w27,w41,w1],[w54,w285,w3,w1],[w54,w19,w3,w1],[w54,w126,w3,w1],[w54,w139,w3,w1],[w54,w318,w3,w1],[w54,w142,w2,w1],[w54,w73,w9,w1],[w54,w0,w44,w1],[w54,w0,w35,w1],[w54,w0,w3,w60],[w54,w51,w3,w1],[w54,w148,w3,w1],[w54,w150,w3,w1],[w54,w2,w155,w1],[w54,w2,w3,w158],[w54,w2,w3,w159],[w54,w3,w1,w53],[w54,w3,w25,w15],[w724,w0,w3,w1],[w726,w2,w3,w1],[w137,w27,w3,w1],[w137,w63,w2,w1],[w137,w19,w3,w1],[w137,w9,w3,w1],[w137,w150,w3,w1],[w137,w2,w3,w1],[w137,w2,w117,w1],[w137,w16,w3,w1],[w137,w3,w1,w15],[w727,w0,w3,w1],[w729,w2,w3,w1],[w27,w140,w2,w1],[w27,w143,w0,w3],[w27,w120,w3,w1],[w27,w0,w127,w1],[w27,w0,w87,w1],[w27,w0,w2,w99],[w27,w0,w3,w130],[w27,w0,w122,w1],[w27,w0,w117,w1],[w27,w114,w2,w1],[w469,w0,w2,w1],[w63,w34,w0,w2],[w63,w59,w0,w2],[w63,w0,w2,w107],[w63,w0,w2,w1],[w63,w0,w2,w15],[w63,w0,w2,w32],[w63,w2,w154,w1],[w474,w0,w3,w1],[w124,w19,w3,w1],[w124,w41,w3,w1],[w124,w68,w3,w1],[w124,w73,w3,w1],[w124,w0,w3,w131],[w124,w0,w3,w1],[w124,w148,w3,w1],[w124,w3,w1,w25],[w34,w92,w0,w3],[w34,w19,w47,w3],[w34,w139,w3,w1],[w34,w144,w0,w3],[w34,w86,w0,w2],[w34,w0,w23,w3],[w34,w0,w9,w20],[w34,w0,w44,w1],[w34,w0,w30,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3_0 : LevelN true s8_T 3 s8_d_3_0 := levelStep_fast (nl := 172) (nx := s8_x_2) (decHints s8_P 170 [0x8f71f93f1d0e20e1,0xbb9f2b24f4d3d0cd,0xf2af3af8c0af05f4,0x9b1afd5ff5fc5fb5,0xf2bcbcc11e34afbc,0xf2ba0f1d80fdb770,0xbebd0f23c0f90fb0,0x64bf0f0ce0f6bdc4,0x1f4223fb0e4ec53f,0x3f71f21f9ba3bab1,0x7d1c98f9b53f73f8,0xb6bf9fc4f3b62fad,0x5f55f4c45f7b35f5,0x31f95f8b75f85f71,0x51f3bb8f0d7fc41f,0x8f4ba8f63f61fc8f,0x81f6bb3fada3f6be,0xf8bbbf8f411fcc3f,0x90f09fb1f4d5bce3,0x8b3ccd32fbda1fbc,0xc4ffded25fc9f15f,0xfa5f65f82f795f6b,0xd04f6bf3ff9f3b10,0xf8b34fd1f14fc1f2,0x44f75d2b0b91fe1]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_d_3_1:=[[w34,w0,w35,w1],[w34,w0,w3,w60],[w34,w148,w3,w1],[w34,w2,w154,w3],[w34,w2,w3,w100],[w34,w16,w3,w25],[w738,w0,w3,w1],[w138,w47,w0,w3],[w138,w140,w3,w1],[w138,w147,w3,w1],[w138,w0,w36,w3],[w138,w0,w20,w3],[w138,w0,w3,w1],[w138,w0,w3,w60],[w138,w0,w3,w25],[w740,w0,w3,w1],[w92,w0,w2,w3],[w92,w0,w3,w1],[w283,w0,w2,w3],[w313,w0,w9,w1],[w313,w0,w2,w1],[w313,w0,w3,w1],[w313,w0,w49,w1],[w285,w0,w49,w1],[w19,w318,w3,w1],[w19,w143,w0,w3],[w19,w120,w3,w1],[w19,w59,w36,w3],[w19,w0,w3,w130],[w19,w0,w122,w1],[w19,w0,w117,w1],[w19,w2,w82,w3],[w19,w2,w3,w131],[w19,w2,w157,w1],[w19,w531,w3,w1],[w19,w153,w3,w1],[w19,w3,w395,w1],[w19,w69,w49,w1],[w763,w2,w3,w1],[w765,w0,w3,w1],[w126,w47,w3,w1],[w126,w141,w0,w3],[w126,w120,w3,w1],[w126,w59,w3,w1],[w126,w0,w3,w1],[w126,w0,w3,w159],[w126,w16,w3,w1],[w126,w3,w69,w1],[w766,w0,w3,w1],[w767,w2,w3,w1],[w768,w0,w2,w3],[w41,w317,w2,w1],[w41,w141,w0,w2],[w41,w145,w2,w1],[w41,w59,w2,w20],[w41,w0,w2,w107],[w41,w0,w129,w1],[w41,w0,w89,w1],[w41,w2,w526,w1],[w41,w2,w82,w3],[w41,w2,w3,w131],[w41,w2,w553,w1],[w41,w2,w157,w1],[w41,w153,w3,w1],[w41,w16,w49,w1],[w776,w2,w3,w1],[w47,w142,w2,w1],[w47,w146,w2,w3],[w47,w147,w2,w3],[w47,w0,w2,w156],[w47,w0,w152,w3],[w47,w150,w3,w1],[w47,w2,w155,w1],[w47,w2,w3,w158],[w47,w2,w3,w159],[w491,w2,w3,w1],[w139,w68,w3,w1],[w139,w36,w3,w1],[w139,w2,w35,w1],[w139,w2,w3,w1],[w139,w153,w3,w1],[w139,w3,w49,w1],[w140,w73,w2,w1],[w140,w87,w3,w1],[w140,w2,w20,w1],[w140,w2,w3,w1],[w140,w2,w157,w1],[w140,w2,w49,w1],[w778,w2,w3,w1],[w316,w59,w2,w3],[w316,w0,w2,w3],[w316,w2,w3,w1],[w316,w2,w3,w25],[w493,w0,w2,w3],[w317,w0,w2,w1],[w317,w2,w3,w1],[w141,w86,w0,w2],[w141,w0,w9,w2],[w141,w0,w2,w3],[w141,w0,w2,w69],[w141,w0,w2,w32],[w141,w0,w129,w3],[w787,w0,w2,w1],[w318,w0,w3,w1],[w318,w2,w3,w1],[w790,w0,w2,w1],[w142,w143,w0,w2],[w142,w145,w2,w1],[w142,w59,w2,w1],[w142,w0,w2,w1],[w142,w0,w2,w158],[w142,w2,w16,w1],[w142,w2,w69,w1],[w791,w0,w2,w1],[w792,w2,w3,w1],[w793,w0,w2,w3],[w143,w144,w0,w3],[w143,w0,w9,w3],[w143,w0,w2,w3],[w143,w0,w2,w122],[w143,w0,w16,w3],[w143,w0,w3,w15],[w796,w0,w3,w1],[w797,w0,w2,w3],[w68,w0,w44,w1],[w68,w0,w35,w1],[w68,w0,w3,w60],[w68,w148,w3,w1],[w68,w2,w82,w3],[w68,w2,w3,w131],[w68,w2,w157,w1],[w68,w153,w3,w1],[w497,w0,w3,w1],[w144,w86,w0,w1],[w144,w59,w0,w3],[w144,w0,w3,w1],[w144,w0,w3,w15],[w144,w0,w3,w32],[w144,w0,w157,w1],[w498,w2,w3,w1],[w145,w9,w2,w1],[w145,w2,w107,w3],[w145,w2,w3,w1],[w145,w2,w3,w60],[w145,w2,w69,w1],[w145,w2,w1,w32],[w804,w2,w3,w1],[w806,w0,w3,w1],[w73,w0,w127,w1],[w73,w0,w87,w1],[w73,w0,w2,w99],[w73,w114,w2,w1],[w73,w2,w82,w3],[w73,w2,w3,w131],[w73,w2,w157,w1],[w73,w153,w3,w1],[w503,w0,w2,w1],[w86,w59,w0,w2],[w86,w0,w2,w1],[w86,w0,w2,w15],[w86,w0,w2,w32],[w86,w0,w153,w1],[w504,w2,w3,w1],[w120,w9,w3,w1],[w120,w2,w3,w130],[w120,w2,w3,w1],[w120,w2,w3,w99],[w120,w16,w3,w1],[w120,w3,w1,w15],[w815,w2,w3,w1],[w371,w0,w9,w1],[w59,w150,w3,w1],[w59,w519,w2,w3],[w59,w2,w154,w3],[w59,w2,w155,w1],[w59,w2,w62,w3],[w59,w2,w3,w100],[w59,w2,w3,w158],[w59,w2,w3,w159],[w59,w2,w3,w25],[w819,w2,w3,w1],[w146,w36,w2,w3],[w146,w2,w20,w3],[w146,w2,w35,w1],[w146,w2,w3,w1],[w146,w2,w3,w158],[w146,w2,w3,w25],[w820,w2,w3,w1],[w147,w36,w2,w3],[w147,w87,w3,w1],[w147,w2,w20,w3],[w147,w2,w3,w1],[w147,w2,w3,w159],[w147,w2,w3,w25],[w821,w2,w3,w1],[w822,w2,w3,w1],[w0,w828,w2,w3],[w0,w831,w2,w3],[w0,w837,w2,w1],[w0,w846,w2,w1],[w0,w848,w3,w1],[w0,w9,w2,w107],[w0,w9,w129,w1],[w0,w9,w3,w130],[w0,w9,w122,w1],[w0,w9,w399,w1],[w0,w9,w89,w1],[w0,w9,w117,w1],[w0,w9,w49,w1],[w0,w867,w3,w1],[w0,w127,w20,w1],[w0,w127,w3,w131],[w0,w127,w3,w1],[w0,w127,w122,w1],[w0,w127,w49,w1],[w0,w868,w3,w1],[w0,w869,w2,w1],[w0,w36,w2,w156],[w0,w36,w152,w3],[w0,w36,w44,w1],[w0,w36,w35,w1],[w0,w36,w3,w60],[w0,w518,w3,w1],[w0,w150,w155,w1],[w0,w150,w3,w1],[w0,w150,w156,w1],[w0,w875,w3,w1],[w0,w876,w2,w3],[w0,w87,w20,w1],[w0,w87,w3,w1],[w0,w87,w117,w1],[w0,w87,w49,w1],[w0,w877,w3,w1],[w0,w878,w3,w1],[w0,w2,w525,w3],[w0,w2,w107,w3],[w0,w2,w107,w69],[w0,w2,w107,w32],[w0,w2,w891,w1],[w0,w2,w901,w3],[w0,w2,w904,w1],[w0,w2,w44,w82],[w0,w2,w44,w1],[w0,w2,w910,w1],[w0,w2,w913,w3],[w0,w2,w82,w3],[w0,w2,w928,w3],[w0,w2,w20,w156],[w0,w2,w20,w99],[w0,w2,w330,w1],[w0,w2,w155,w1],[w0,w2,w942,w1],[w0,w2,w946,w3],[w0,w2,w35,w1],[w0,w2,w949,w1],[w0,w2,w950,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3_1 : LevelN true s8_T 3 s8_d_3_1 := levelStep_fast (nl := 172) (nx := s8_x_2) (decHints s8_P 166 [0x9ff1f7c1f6d54fcd,0x4f01f4e9ffbfd9f8,0x84f1cebf8b74fbc6,0x9fd3f02f8b19fc8f,0x79fbd12f9b94f3b2,0x4bb9ff4fa9fe4fdd,0xf9b4af1afbc05f2b,0xf49f1bac30fe5f92,0x9d9b8d42f22fbc39,0xb59f0cf06fd4f99f,0xd1f2c3ba4f8d52f4,0x5cb4f39f72f2b69f,0x82fcd65fb4f6c72f,0xfe5fbd869f2c9c3c,0xfcdb3fdde8f92f79,0xcedbdf0fc9fe0fa9,0xbad45fa4f00f52f5,0x4f902f20f19f62f7,0xfe4fad5d30f1cac8,0x4c1ca0f5bdb54ff4,0x9c31f9f3f9c59f5c,0xb0d92d20f41f804f,0x3af0c2af6c73f7cf,0xb1f7ca1f00f09f3d,0x5f94f7c98f21f10f,0x3f93fd5ffd32f0c2,0x575f8]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_d_3_2:=[[w0,w2,w3,w547],[w0,w2,w3,w130],[w0,w2,w3,w982],[w0,w2,w3,w131],[w0,w2,w3,w991],[w0,w2,w3,w1003],[w0,w2,w3,w1],[w0,w2,w3,w1010],[w0,w2,w3,w1011],[w0,w2,w3,w99],[w0,w2,w3,w1024],[w0,w2,w3,w1027],[w0,w2,w3,w60],[w0,w2,w3,w1041],[w0,w2,w3,w158],[w0,w2,w3,w577],[w0,w2,w3,w159],[w0,w2,w3,w1042],[w0,w2,w3,w412],[w0,w2,w967,w1],[w0,w2,w968,w1],[w0,w2,w156,w1],[w0,w2,w156,w25],[w0,w2,w971,w1],[w0,w2,w975,w1],[w0,w2,w157,w1],[w0,w2,w984,w1],[w0,w2,w122,w1],[w0,w2,w122,w158],[w0,w2,w555,w1],[w0,w2,w993,w1],[w0,w2,w117,w1],[w0,w2,w999,w1],[w0,w2,w49,w99],[w0,w2,w568,w1],[w0,w882,w3,w1],[w0,w883,w3,w1],[w0,w152,w20,w3],[w0,w152,w155,w1],[w0,w152,w3,w1],[w0,w152,w3,w25],[w0,w152,w156,w1],[w0,w889,w3,w1],[w0,w896,w3,w1],[w0,w153,w3,w1],[w0,w153,w157,w1],[w0,w44,w129,w1],[w0,w44,w49,w1],[w0,w911,w3,w1],[w0,w385,w49,w1],[w0,w917,w3,w1],[w0,w129,w3,w1],[w0,w129,w3,w159],[w0,w129,w69,w1],[w0,w129,w1,w32],[w0,w533,w3,w1],[w0,w16,w3,w130],[w0,w16,w122,w1],[w0,w16,w117,w1],[w0,w35,w89,w1],[w0,w35,w49,w1],[w0,w3,w130,w15],[w0,w3,w973,w1],[w0,w3,w995,w1],[w0,w3,w89,w1],[w0,w3,w997,w1],[w0,w3,w49,w60],[w0,w3,w567,w1],[w0,w122,w1,w15],[w0,w69,w89,w1],[w0,w89,w1,w32],[w0,w117,w1,w15],[w0,w49,w1,w21],[w825,w2,w3,w1],[w827,w2,w3,w1],[w838,w2,w3,w1],[w114,w2,w20,w1],[w114,w2,w3,w130],[w114,w2,w3,w1],[w114,w2,w3,w99],[w114,w2,w49,w1],[w849,w2,w3,w1],[w148,w36,w3,w1],[w148,w2,w107,w3],[w148,w2,w3,w1],[w148,w2,w3,w60],[w148,w3,w49,w1],[w150,w16,w3,w1],[w150,w3,w69,w1],[w2,w899,w3,w1],[w2,w914,w3,w1],[w2,w82,w154,w3],[w2,w82,w3,w25],[w2,w921,w3,w1],[w2,w154,w3,w1],[w2,w154,w3,w15],[w2,w154,w3,w32],[w2,w154,w117,w1],[w2,w534,w3,w1],[w2,w535,w3,w25],[w2,w16,w155,w1],[w2,w16,w3,w158],[w2,w16,w3,w159],[w2,w155,w69,w1],[w2,w3,w980,w1],[w2,w3,w131,w100],[w2,w3,w131,w25],[w2,w3,w985,w1],[w2,w3,w100,w1],[w2,w3,w100,w15],[w2,w3,w100,w32],[w2,w3,w557,w1],[w2,w3,w558,w25],[w2,w3,w69,w158],[w2,w3,w69,w159],[w2,w3,w1004,w1],[w2,w157,w1,w25],[w153,w3,w1,w25],[w3,w100,w89,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3_2 : LevelN true s8_T 3 s8_d_3_2 := levelStep_fast (nl := 172) (nx := s8_x_2) (decHints s8_P 67 [0xf5f74f70fe3faebf,0xf42f65c80f5c1d,0xf00fb0f5c1d35fdc,0xc6c49f12f55f7dc0,0x7c1b7c22f7c9dec6,0xafd8fa5f4d85f71f,0x20f6d81f9cb5f4d0,0x51f8c71f9cb8fa3f,0x3fc5f24f20f61f9c,0x34f914f44f9f1f8c,0x9e1f8]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_d_3 : List (List Nat) := (s8_d_3_0 ++ (s8_d_3_1 ++ s8_d_3_2))
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := (LevelN_append s8_l_3_0 (LevelN_append s8_l_3_1 s8_l_3_2))
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 631 = s8_d_3.length := by decide +kernel
def s8_d_4_0:=[[w607,w0,w2,w3,w1],[w608,w0,w2,w3,w1],[w617,w0,w2,w3,w1],[w56,w0,w2,w3,w1],[w274,w0,w2,w3,w1],[w91,w0,w2,w3,w1],[w632,w0,w2,w3,w1],[w633,w0,w2,w3,w1],[w76,w8,w0,w2,w3],[w76,w5,w0,w2,w3],[w76,w52,w2,w3,w1],[w76,w54,w2,w3,w1],[w76,w47,w0,w2,w3],[w76,w47,w2,w3,w1],[w76,w59,w2,w3,w1],[w76,w0,w36,w2,w3],[w76,w0,w150,w3,w1],[w76,w0,w2,w20,w3],[w76,w0,w2,w155,w1],[w76,w0,w2,w3,w1],[w76,w0,w2,w3,w25],[w76,w0,w2,w156,w1],[w76,w0,w152,w3,w1],[w76,w2,w16,w3,w1],[w76,w2,w3,w69,w1],[w29,w0,w2,w3,w1],[w8,w57,w0,w3,w1],[w8,w39,w0,w2,w3],[w8,w54,w0,w3,w1],[w8,w34,w0,w2,w3],[w8,w34,w0,w3],[w8,w34,w0,w3,w1],[w8,w68,w0,w3,w1],[w8,w59,w0,w2,w3],[w8,w0,w36,w3,w1],[w8,w0,w2,w3,w1],[w8,w0,w2,w3,w15],[w8,w0,w2,w3,w32],[w8,w0,w3,w49,w1],[w37,w0,w2,w16,w3],[w37,w0,w2,w3],[w37,w0,w2,w3,w1],[w5,w52,w0,w2,w1],[w5,w39,w0,w2],[w5,w39,w0,w2,w3],[w5,w39,w0,w2,w1],[w5,w27,w0,w2,w1],[w5,w34,w0,w2,w3],[w5,w73,w0,w2,w1],[w5,w59,w0,w2,w3],[w5,w0,w2,w20,w1],[w5,w0,w2,w3,w1],[w5,w0,w2,w3,w15],[w5,w0,w2,w3,w32],[w5,w0,w2,w49,w1],[w113,w0,w2,w3],[w113,w0,w2,w3,w69],[w113,w0,w2,w3,w1],[w219,w0,w2,w3,w1],[w276,w0,w2,w3,w1],[w277,w0,w2,w3,w1],[w665,w0,w2,w3,w1],[w667,w0,w2,w3,w1],[w671,w0,w2,w3,w1],[w278,w0,w2,w3,w1],[w52,w57,w0,w2,w1],[w52,w19,w2,w3,w1],[w52,w41,w0,w2,w1],[w52,w41,w2,w3,w1],[w52,w41,w2,w1],[w52,w68,w2,w3,w1],[w52,w73,w2,w3,w1],[w52,w0,w9,w2,w1],[w52,w0,w2,w3,w1],[w52,w0,w2,w69,w1],[w52,w0,w2,w1,w32],[w52,w2,w3,w1,w25],[w134,w0,w2,w3,w1],[w134,w2,w20,w3,w1],[w134,w2,w3,w1],[w677,w0,w2,w3,w1],[w57,w39,w0,w2,w1],[w57,w27,w0,w2,w1],[w57,w27,w0,w3,w1],[w57,w19,w0,w3,w1],[w57,w73,w0,w2,w1],[w57,w120,w2,w3,w1],[w57,w0,w9,w3,w1],[w57,w0,w2,w20,w1],[w57,w0,w2,w3,w130],[w57,w0,w2,w3,w1],[w57,w0,w2,w3,w99],[w57,w0,w2,w49,w1],[w57,w0,w16,w3,w1],[w57,w0,w3,w1,w15],[w57,w114,w2,w3,w1],[w58,w0,w2,w3,w1],[w58,w0,w20,w3,w1],[w58,w0,w3,w1],[w135,w0,w2,w16,w1],[w135,w0,w2,w3,w1],[w135,w0,w2,w1],[w39,w41,w0,w2,w1],[w39,w47,w0,w2,w3],[w39,w0,w9,w2,w1],[w39,w0,w36,w2,w3],[w39,w0,w2,w20,w3],[w39,w0,w2,w3,w1],[w39,w0,w2,w3,w25],[w39,w0,w2,w69,w1],[w39,w0,w2,w1,w32],[w692,w0,w2,w3,w1],[w136,w0,w2,w3,w1],[w136,w0,w2,w1],[w136,w0,w2,w1,w15],[w713,w0,w2,w3,w1],[w717,w0,w2,w3,w1],[w720,w0,w2,w3,w1],[w279,w0,w2,w3,w1],[w54,w27,w0,w3,w1],[w54,w19,w0,w3,w1],[w54,w19,w2,w3,w1],[w54,w19,w3,w1],[w54,w41,w2,w3,w1],[w54,w68,w2,w3,w1],[w54,w73,w2,w3,w1],[w54,w0,w9,w3,w1],[w54,w0,w2,w3,w1],[w54,w0,w16,w3,w1],[w54,w0,w3,w1,w15],[w54,w2,w3,w1,w25],[w137,w0,w2,w3,w1],[w137,w36,w2,w3,w1],[w137,w2,w3,w1],[w466,w0,w2,w3,w1],[w730,w0,w2,w3,w1],[w27,w34,w0,w3,w1],[w27,w41,w0,w2,w1],[w27,w68,w0,w3,w1],[w27,w145,w2,w3,w1],[w27,w0,w9,w2,w1],[w27,w0,w36,w3,w1],[w27,w0,w2,w107,w3],[w27,w0,w2,w3,w1],[w27,w0,w2,w3,w60],[w27,w0,w2,w69,w1],[w27,w0,w2,w1,w32],[w27,w0,w3,w49,w1],[w27,w148,w2,w3,w1],[w63,w0,w36,w2,w1],[w63,w0,w2,w3,w1],[w63,w0,w2,w1],[w124,w0,w2,w3,w1],[w124,w0,w3,w69,w1],[w124,w0,w3,w1],[w34,w19,w0,w3,w1],[w34,w47,w0,w2,w3],[w34,w0,w9,w3,w1],[w34,w0,w36,w2,w3],[w34,w0,w2,w20,w3],[w34,w0,w2,w3,w1],[w34,w0,w2,w3,w25],[w34,w0,w16,w3,w1],[w34,w0,w3,w1,w15],[w739,w0,w2,w3,w1],[w138,w0,w2,w3,w1],[w138,w0,w3,w1],[w138,w0,w3,w1,w32],[w67,w0,w2,w3,w1],[w285,w0,w2,w3,w1],[w757,w0,w2,w3,w1],[w19,w47,w2,w3,w1],[w19,w68,w0,w3,w1],[w19,w59,w2,w3,w1],[w19,w0,w36,w3,w1],[w19,w0,w2,w3,w1],[w19,w0,w3,w49,w1],[w19,w2,w16,w3,w1],[w19,w2,w3,w69,w1],[w760,w0,w2,w3,w1],[w126,w73,w0,w3,w1],[w126,w0,w2,w3,w1],[w126,w0,w3,w1],[w771,w0,w2,w3,w1],[w41,w47,w2,w3,w1],[w41,w73,w0,w2,w1],[w41,w59,w2,w3,w1],[w41,w0,w2,w20,w1],[w41,w0,w2,w3,w1],[w41,w0,w2,w49,w1],[w41,w2,w16,w3,w1],[w41,w2,w3,w69,w1],[w774,w0,w2,w3,w1],[w489,w0,w2,w3,w1],[w47,w68,w2,w3,w1],[w47,w144,w0,w3,w1],[w47,w73,w2,w3,w1],[w47,w86,w0,w2,w1],[w47,w59,w0,w2,w3],[w47,w0,w2,w3,w1],[w47,w0,w2,w3,w15],[w47,w0,w2,w3,w32],[w47,w0,w2,w157,w1],[w47,w0,w153,w3,w1],[w47,w2,w3,w1,w25],[w139,w0,w2,w3,w1],[w139,w2,w3,w1],[w139,w2,w3,w1,w15],[w140,w0,w2,w3,w1],[w140,w2,w3,w1],[w140,w2,w3,w1,w32],[w141,w73,w0,w2,w3],[w141,w0,w2,w3],[w141,w0,w2,w3,w1],[w142,w68,w0,w2,w1],[w142,w0,w2,w3,w1],[w142,w0,w2,w1],[w143,w68,w0,w2,w3],[w143,w0,w2,w3],[w143,w0,w2,w3,w1],[w798,w0,w2,w3,w1],[w801,w0,w2,w3,w1],[w68,w59,w2,w3,w1],[w68,w0,w9,w3,w1],[w68,w0,w2,w3,w1],[w68,w0,w2,w3,w158],[w68,w0,w2,w122,w1],[w68,w0,w16,w3,w1],[w68,w0,w3,w1,w15],[w68,w2,w16,w3,w1],[w68,w2,w3,w69,w1],[w496,w0,w2,w3,w1],[w144,w0,w2,w3,w1],[w144,w0,w3,w1],[w145,w0,w2,w3,w1],[w145,w2,w3,w1],[w499,w0,w2,w3,w1],[w808,w0,w2,w3,w1],[w73,w59,w2,w3,w1],[w73,w0,w9,w2,w1],[w73,w0,w2,w3,w1],[w73,w0,w2,w3,w159],[w73,w0,w2,w69,w1],[w73,w0,w2,w1,w32],[w73,w0,w129,w3,w1],[w73,w2,w16,w3,w1],[w73,w2,w3,w69,w1],[w502,w0,w2,w3,w1],[w86,w0,w2,w3,w1],[w86,w0,w2,w1],[w120,w0,w2,w3,w1],[w120,w2,w3,w1],[w371,w0,w2,w3,w1],[w59,w0,w36,w2,w3],[w59,w0,w2,w20,w3],[w59,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 631) (nx := s8_x_3) (decHints s8_P 1009 [0xd7f8e1df322dfd6f,0x97f17f2c1df942df,0xef1df312df18fc6f,0xa7f67fbb1dfa42df,0x12df07f3cbbb2ab1,0xdf422dfb7fbf1df4,0xc93f1d5c7f57f2e1,0xfdd5bdb44f54f1bc,0xcac0df9cfb2fdba9,0x541df641dfa51dfc,0x741dfb51dfc0fb0f,0xa1df053ff0f841df,0xdf3e1dfb6fea1dfb,0xdf90fd0f9d1dfad1,0xfd1df1e1df18fba1,0xc7f1dfcf1df522df,0xdf622dfea1df70fd,0xfd7f07f18fd7ffd1,0x612df822dfb6f57,0x2df57f1e1df922df,0xf622df922df07f61,0xdfd52df752df822d,0x2df852dfeb80f462,0xec4e0fa0fb62df76,0x6b0df63fb8ffc7b6,0xc11f1ad0df63ffb6,0xdf7f0df98f011dfc,0x8f11fff0dfec2cf0,0x8f43f111dffbc8fa,0x1fab4c1df31f83fd,0x1f0aa51f21f031f1,0x73f61f0da7f01fa4,0x1f47ffb61ff32df4,0x91fd3fe3fb3ff8f8,0xfd3f18fa3f09f81f,0xf04fdbb1fbb25fc3,0x24fb1f3af63e5f2a,0x4fc2f5cf6afa1f5d,0xda1fec211df2d4d1,0x5c1dfd1f0c6d96f2,0xbf1ff3f0d1fb1fcb,0xc1f64f34f97f0b0,0x64fe12df40b3de1f,0xd74f29f12f39fa1f,0x74f84f94f87f02f7,0x2f8d22f19f12fd7f,0xdff6f58fa1ffb9d3,0x1dfa22df402df702,0xdff7fa6f87fe7f7d,0xb1f52f1c202df802,0x131dfa4f89f99f8c,0xdfe51dfa4f62f22f,0xa31df331df79ff51,0xfb4f62fd31df1c8d,0x72fb9fbd86fbbc9,0x2f32f8d1df2b2cad,0x7f74f3c2c02c72f6,0x862df52fcd69fede,0xf88ff4f4c57fbbed,0xf05f4b4cf3fe4fd9,0x1dfb42dff3f15fd4,0xbc4af40f77f08f9a,0x5f1e0dfecf5bf63f,0x2e0dfdcf511df5c3,0x11dfa11dff2f765f,0xdf791df6c1dfa4fc,0x3a1df58f6b45f691,0x3a1df4a1df6a1df,0x2dfc42dfbc1dfe6f,0x42df6cd4f8f1dfe1,0x8f97fbc1df4a1dfd,0xff42df77f97fa6f5,0x52df77f122df6a1d,0xf7a1df122df0e6f0,0xfa3f00f832df032d,0xfde32dfd32df8a1d,0xf42df052dfa6f55f,0x8f10f85f77fd42df,0xf9f85f75fe4f95f4,0x5f37f75f8b70fe9f,0xfbfb5f58fb3f1afa,0xf20fa5f0afb5f9c,0xd5f60f831c661df8,0x27fac69dee1df89b,0xb75f30f0acc5f92f,0xf306fcf1df52f0b0,0xf5f9019f0cf06fd7,0x3b0dfc1fa2f97f0b,0x1f4cf1cf4b0dfa2f,0x68f01f2cf3cf67f0,0x28f6f1dfa02df37f,0x86f47f3f1df712df,0x16ffe1dfb02df38f,0xf56f8cfd2f11f26f,0xc0df861df761df8a,0x6f22f421df811df1,0xc0df7cf36f221df1,0xf08af36f8ddbf1d,0x66f46fa6facf9af5,0xcf36f32f032df6cf,0x8f81faaf50f050f6,0x6f5c0df0c0dfbcf2,0xccf07f1bcf952df2,0x7d0df21f78f3d0df,0xdf5d0dfccf2d0df,0xf21f9d0df1d0df4d,0xf27f48f291df152d,0x3f2d101df201dfe2,0xdf8af731df531df2,0xfafe71dff71df8c1,0xf81dfc81df68fcaf,0xdfe6f0c81dfd81df,0x1dff32df252df9c1,0xf352df0bf1d0dfdd,0xf68f9c1dfa7fd81d,0x1df552df27fa7f86,0xf091df27f242dff8,0xf02fdafce1df8d1d,0xafee1dfde1df191d,0x2df0e6f652dfeafb,0xf552df652df86f24,0xf2d0df1bf08f352d,0xdfc5fce0df27ffc,0xf90f8e0df9e0dfce,0xf1f0df68ffcfbe0d,0xf3f0df2bff6ffe0d,0xf0df1f0df5f0df84,0x71dfa0f6f0df2bf2,0xdf33f8f0df216fa,0x32df8f0dfbf0dfaf,0xfa301df03bfec9de,0x3bf10f401df77ffc,0xf2501df3e1df26fa,0xc3fef0df501df18,0x1dfa7fa4bf9f0df,0xdfa01dfd01df73fa,0xf3db01df701dfe01,0x6f3d801df901df17,0x2df43f78f76f62f3,0xf321df03f7c1df81,0x1df50f08f0df121d,0xf16fabd52df6bfd1,0x11df3d0df07fb11d,0xc1df76f50fe11dfb,0xdfa5f50f022f7bf8,0xdffe0df7bf68ff11,0x1dfd21dfad38f021,0x1df46fe21dfa6f92,0xdfadf21dfa21dfe2,0xb22df88f821dfb21,0xf31df13f96f391df,0xdf831df2c08e31df,0x31df1ccbb62df431,0x31df631dff4f57f6,0x41df6c1df76f2c9,0x1dffbf041df58f8d,0x2dfc31df2c2bf0b3,0x41df281df381df95,0xdfa81df28f941df2,0x1df862df681df581,0x41df821dfa91dfb9,0xdf581df1a1dfe7fa,0x91df681dfb6f0d91,0x1df96fe7f43f28fd,0xf8bf4c1dff91df88,0xc1df0a1df981df1c,0xdf472df701df9bf5,0x572df96fa81dfd22,0x2df1a1dfd22df43f,0xdf28f0b6f472df57,0x1df051df0c0dfc41,0xdfd41dffd151dfc4,0xe41df9f0dfc6f9f0,0xdf69f251dfe7f2cf,0xbaf751df251df651,0xdf351dfd6f9451df,0x21df561dfc7f9801,0x61df461df431df9,0xf6b161df431dfabf,0xf9aff7f0c461df96,0xdcbf86fa61dfe61d,0xf9afbbfb61dfcbfb,0xf6bfb7f241dfc61d,0xdf971dfa61df771d,0x571df6bf871df471,0x2f83f971df43fcaf,0x2fb71dfd02df23ff,0x6f33f171dfa12dfb,0x6f31f1b1dfc61dfc,0x7f72f571dfcc1dff,0x2dfacf33fb7f23ff,0xfd11df33fe61dfc1,0x61df771dfc12df23,0xc71df871df932df7,0x1df971df442df91f,0x61dfd71dfc41dfa7,0x81df0af562dfbbf8,0xf0df172dfdbfcbf0,0xdfd12df18f181df1,0x81df33fa8f33f961,0x471df881dfaf0df8,0xd5f981dfb0f681df,0x1df531df091df23f,0xf35fc81dfb61df09,0x2df23f58f14f191d,0x32df5bb4f371dff0,0x21dfd6f60f031df2,0xc1df37fd1f2b1dfb,0xff2f38f6cf161dfa,0x21df432df2b60fc7,0xbfe51df532df60fd,0xdf632df29f491dfa,0x1df251df661df461,0xf432df831dff2f59,0xdf131dfe21df561d,0xf21df891dfb5f662,0xf2f0df272dff51df,0x7f721df732df991d,0xb0a1df60f24f60fd,0xd91df061df0a1df9,0xf2fbf0dff91dfc0f,0xf7a1dfa11df7a1df,0xa1dfdcf3a1dfa21d,0xdf112dff7f38ffc8,0xda1df47faa1dfd51,0x1df87f8e0dfb11df,0xb6fe9f631df0b]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1:=[[w59,w0,w2,w3,w25],[w59,w2,w3,w1,w25],[w59,w2,w3,w25],[w817,w0,w2,w3,w1],[w40,w0,w2,w3,w1],[w146,w0,w2,w3,w1],[w146,w2,w3,w1],[w146,w2,w3,w1,w15],[w147,w0,w2,w3,w1],[w147,w2,w3,w1],[w147,w2,w3,w1,w32],[w0,w23,w2,w3,w1],[w0,w106,w2,w3,w1],[w0,w114,w2,w3,w1],[w0,w184,w2,w3,w1],[w0,w372,w2,w3,w1],[w0,w51,w2,w3,w1],[w0,w148,w2,w3,w1],[w0,w185,w2,w3,w1],[w0,w64,w2,w3,w1],[w0,w374,w2,w3,w1],[w0,w9,w36,w3,w1],[w0,w9,w2,w20,w1],[w0,w9,w2,w3,w1],[w0,w9,w2,w49,w1],[w0,w9,w3,w49,w1],[w0,w9,w49,w1],[w0,w168,w2,w3,w1],[w0,w94,w2,w3,w1],[w0,w866,w2,w3,w1],[w0,w127,w2,w3,w1],[w0,w127,w3,w69,w1],[w0,w127,w3,w1],[w0,w36,w2,w3,w1],[w0,w36,w2,w3,w15],[w0,w36,w2,w3,w32],[w0,w36,w2,w117,w1],[w0,w36,w16,w3,w1],[w0,w36,w3,w1,w15],[w0,w31,w2,w3,w1],[w0,w150,w2,w3,w1],[w0,w150,w3,w1],[w0,w519,w2,w3,w1],[w0,w87,w2,w3,w1],[w0,w87,w3,w1],[w0,w87,w3,w1,w32],[w0,w2,w152,w3,w1],[w0,w2,w38,w3,w1],[w0,w2,w526,w3,w1],[w0,w2,w107,w3],[w0,w2,w107,w3,w1],[w0,w2,w326,w3,w1],[w0,w2,w529,w3,w1],[w0,w2,w897,w3,w1],[w0,w2,w531,w3,w1],[w0,w2,w153,w3,w1],[w0,w2,w44,w16,w1],[w0,w2,w44,w3,w1],[w0,w2,w44,w1],[w0,w2,w385,w3,w1],[w0,w2,w129,w3,w1],[w0,w2,w82,w16,w3],[w0,w2,w82,w3],[w0,w2,w82,w3,w1],[w0,w2,w154,w3,w1],[w0,w2,w535,w3,w1],[w0,w2,w16,w3,w1],[w0,w2,w20,w3,w1],[w0,w2,w20,w3,w15],[w0,w2,w20,w3,w32],[w0,w2,w20,w69,w1],[w0,w2,w20,w1,w32],[w0,w2,w30,w3,w1],[w0,w2,w155,w3,w1],[w0,w2,w155,w1],[w0,w2,w62,w3,w1],[w0,w2,w35,w3,w1],[w0,w2,w35,w1],[w0,w2,w35,w1,w15],[w0,w2,w3,w156,w1],[w0,w2,w3,w83,w1],[w0,w2,w3,w395,w1],[w0,w2,w3,w130],[w0,w2,w3,w130,w1],[w0,w2,w3,w549,w1],[w0,w2,w3,w552,w1],[w0,w2,w3,w553,w1],[w0,w2,w3,w157,w1],[w0,w2,w3,w122,w1],[w0,w2,w3,w131],[w0,w2,w3,w131,w69],[w0,w2,w3,w131,w1],[w0,w2,w3,w100,w1],[w0,w2,w3,w558,w1],[w0,w2,w3,w69,w1],[w0,w2,w3,w399,w1],[w0,w2,w3,w89,w1],[w0,w2,w3,w117,w1],[w0,w2,w3,w49,w1],[w0,w2,w3,w1006,w1],[w0,w2,w3,w1,w1012],[w0,w2,w3,w1,w99],[w0,w2,w3,w1,w573],[w0,w2,w3,w1,w60],[w0,w2,w3,w1,w53],[w0,w2,w3,w1,w85],[w0,w2,w3,w1,w158],[w0,w2,w3,w1,w159],[w0,w2,w3,w1,w25],[w0,w2,w3,w1,w21],[w0,w2,w3,w1,w15],[w0,w2,w3,w1,w1056],[w0,w2,w3,w1,w32],[w0,w2,w3,w1,w1085],[w0,w2,w3,w1,w1087],[w0,w2,w3,w99],[w0,w2,w3,w60],[w0,w2,w3,w158],[w0,w2,w3,w159],[w0,w2,w3,w25,w15],[w0,w2,w3,w25,w32],[w0,w2,w156,w1],[w0,w2,w157,w1],[w0,w2,w122,w1],[w0,w2,w69,w49,w1],[w0,w2,w117,w1],[w0,w2,w49,w1,w32],[w0,w152,w3,w1],[w0,w153,w3,w1],[w0,w129,w3,w1],[w0,w16,w3,w49,w1],[w0,w20,w3,w89,w1],[w0,w3,w89,w1],[w0,w3,w49,w1,w15],[w114,w2,w3,w1],[w148,w2,w3,w1],[w36,w2,w154,w3,w1],[w2,w154,w3,w1],[w2,w16,w3,w1,w25],[w2,w20,w3,w100,w1],[w2,w3,w100,w1],[w2,w3,w69,w1,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 631) (nx := s8_x_3) (decHints s8_P 551 [0xf362dfb51dfa51df,0xf951df52f072df26,0xfa1dfabca1dfc51d,0x1df8bfab1dfb7fcb,0x1df41f5b1df8bf9b,0x3cf7b1df03f34f6b,0xdf9bf1c1dfc7f41f,0x1df0dcb1df9bf0c1,0x1dfdb1df13fe1feb,0xc4fc91df43fe1f90,0xfc0df481dfcf0df5,0x99f791dfe5f1b96f,0x212dff2f7cf68f8c,0xd2f8cff71df231df,0xfc2f7bbd0dfa52df,0x5facfc1df17f4d0d,0xfe6f3bfec1df67f0,0xf76f132df511df5b,0x11df311df32faa1d,0x7f9ddc1df4842df6,0xdf3cd2fdaf6d1dff,0x1df3c491df94f3d1,0x78f0cf2d1dfdaf5d,0xdff52dfc2f08fb2f,0x4cf011dfbe0df5b1,0xfce0dfcb1df062df,0xdf162dfa01df211d,0xd0dfccfc2f51f7d0,0xdfd3fbd1dfa32dfa,0x1df742dfd41df9d0,0xd0df262dfcd1df11,0x2dfb2f3af97fc2f0,0xf5d0df752df9cf75,0x741dfba1dfdd852d,0xdf022dfca1df78f,0xeaf7e1df08fb7f6e,0xfeaf6e1dfcd591df,0x51dfdb1dff5f4e1d,0xf51dad1dff5fe2f3,0x1fae1df8ca31df86,0x9c1df731dfce1df7,0xfc2f9e0dfde1df5c,0x621dfb81df4dde1d,0xb2f221df5d27f40f,0x381df7af222df28f,0x1df8caaf03f321df,0xff22df38ff8f1f,0xfe22dfaafc71df,0x2dff6fef0dfbd1df,0x1dfe8f4f1df37f13,0xdf5f11df37f45fac,0xf11df081df1af1f1,0x31df891dfebb52df,0xda1dfebc52df78fb,0xdf362dfc6f47fd0f,0x7f8c37f47f82f0f1,0x62df7b48f5b88f54,0x2f6b0df85f6b1dfd,0x1df8beb1dfe62dfa,0xd1df542df4c6afb0,0xf451df15f12f25f2,0x62df5cf4e1df642d,0xf5ba7fff0df7b3bf,0xc0df462dfa9f762d,0x1dfea1df4b762dfa,0xc142dffa1df88f84,0xf55fc32df48fc7f7,0x5fb32df5c0dfd71d,0xdf7b1df4bfcd1df5,0x4f7f1df40f4bfe41,0xdfd2fa6f421df1b4,0xc11df832dfebf002,0xfd32df2e0dfbc1df,0xa1dfb8fd32df7bf9,0xf77fc8fe2f141df2,0x7f59f342df5bd31d,0xdf13fe31dfa91dfe,0xdf181dff6ffafcc1,0x2dfc31df991df021,0xf3d1dfc31dfe0f96,0xfa62df88f1b3f0d,0xdfd6f87fdc0b1dfe,0x87fee0df1d1df072,0x372df1b87fd2ff6f,0xdf08f48fdc1df42f,0xbffc1df67f6cec1,0x502df8cd2fe6f17f,0x1df40fbc8f1df49f,0xfdc0dfe2f101dfdd,0xc9f5af9f1df07f03,0x57f601dfed1df13f,0x1dfc6f941df1b1df,0x1dfb6fd6fa41df2b,0xf17f842dfb41df4b,0x3f40f67f03fc6f67,0xfd6f55b0dfff1df0,0x9e1df13fe2f17f13,0x51df3c1df1bf01df,0xf89f691df40fe2f8,0xdf8f1df1e0df122d,0x242df56fe71df3b0,0x562dfd01dfdd1df7,0x9b1dfb9f172dfacf,0x2df66f662df941df,0xcfa41df0c1df2b27,0xedb7f4b0dfab1dfb,0x2dfc7fe01df1c1df,0xf93f9d1df541df61,0x21df281df39f7f1d,0x472df651dfa91df1,0x1dfd11df932df53f,0x7bfd8f442dffaf5d,0xfa32df7df7f6d1df,0x42df0bf6e1dfe11d,0xe1df61f751df51f7,0xdf641df822df08f7,0xdf54f522dfe3fad1,0x1dfb91df051df381,0xf532dff0f572dff3,0x32df45fe22df831d,0x38ff22df041df6d6,0x7bf1fd9f672df09f,0xcb32df931df542df,0x4f151dff1f642df6,0x9c791df48fc32df6,0x4afc42dfecf052df,0xf652df5f0dff71df,0xfb2f201df252df65,0x52df301df1bf162d,0xdfd0fb52df301dff,0xdf20f501df92f062,0x5b95f672df78fc52,0x2df401dfd62df30f,0xf0dfdc962df30fe6,0x88fa62df06f6]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4 : List (List Nat) := (s8_d_4_0 ++ s8_d_4_1)
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append s8_l_4_0 s8_l_4_1)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 398 = s8_d_4.length := by decide +kernel
def s8_d_5:=[[w76,w0,w2,w3,w1],[w8,w0,w2,w3,w1],[w5,w0,w2,w3,w1],[w52,w0,w2,w3,w1],[w57,w0,w2,w3,w1],[w39,w0,w2,w3,w1],[w54,w0,w2,w3,w1],[w27,w0,w2,w3,w1],[w34,w0,w2,w3,w1],[w19,w0,w2,w3,w1],[w41,w0,w2,w3,w1],[w47,w0,w2,w3,w1],[w68,w0,w2,w3,w1],[w73,w0,w2,w3,w1],[w59,w0,w2,w3,w1],[w0,w9,w2,w3,w1],[w0,w36,w2,w3,w1],[w0,w2,w16,w3,w1],[w0,w2,w20,w3,w1],[w0,w2,w3,w69,w1],[w0,w2,w3,w49,w1],[w0,w2,w3,w1,w25],[w0,w2,w3,w1,w15],[w0,w2,w3,w1,w32]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 398) (nx := s8_x_4) (decHints s8_P 684 [0xfe21df4ccff0dfeb,0xdf821dfe0fabf71d,0x1971df03fecdb921,0xdf6a41df941df53f,0xeb90f63fa0ffbc61,0xfdc70fd0fc0fb0f6,0xc401df3b01dfcc80,0xf2051df01f121dff,0xfa31fe61df0d841d,0x3f0dfc11f1d70fa8,0xfdb21f93f98f83f7,0x21df01f301dfcbe2,0xf58bf91f721dfbbf,0x3f80fc3f51f81fcb,0x1f591fb3ff8fa3fe,0xdf3d2bf5d61fe8f7,0x51df6dd11df0b031,0x4d651df1461df0ce,0xe1f34f24f6d5dd1f,0xff1f14f44f90f64f,0x681dfd01df1c3d51,0xbf0dfaf0df39f04f,0x2f02f60f42f76f7d,0xf22f2371df561df3,0x1b12f9d251df351d,0x9f94f29f42f7d14f,0x1df0c84f49f11f5,0x331df02f7f0df2df,0xf3ccbfddb11dfc1f,0x72fbd89f79f99f8b,0x71fdd3c21fb4f84f,0x1dffdeaf4c61fe8f,0x431df0b151df3b24,0xc631dfab661dfd4f,0x5b15f4b05ff4ffd4,0xba6be4fd9fa0f35f,0x5fed43f111dfa5f3,0xf60f82fbe0dfc2f7,0xdf761df85f776f10,0x1df231dff9fbb471,0xf10f65f8be4f7c13,0x95f6ce9f94f29f82,0xcfc4f311dfd4fa3f,0x1f451df7e61dfacf,0xfe5f121df8c11dfc,0xfac86cc5f2af9b20,0xfa2fb3f998f83f73,0x13f92feaf5af241d,0x861df30f011df04f,0xff4fa2f5af211df3,0x6f1cfd1f40f4b05,0xf46f20f2cf12f4cf,0xdfed531df92fe51d,0x61df6af2bf7afce0,0x7af5b50fe01dfcb9,0xf16fe1f34f24f46f,0x6f79f26f65f36f5c,0x31dfacf30fc61df6,0xe0df6cfc4f081df7,0xdfac0df6af9e0df8,0xf5c0df2da71df751,0xf0df56f9f0df8f0d,0x56f5cfaaf06f9aff,0xf2af8cfc0fb0f66f,0xf3cf5af25f4cbd9c,0x71df851df2e0dfba,0xafccf7d0dfb2f3db,0x571dfa61df1e0dfc,0xd0dfbd0df9d0dfcc,0xe0df5af4cecffafa,0xbf7cdaf9afdcf4d6,0xfd2fbaf54f5d31f0,0x4b0df3b181dfc31d,0x8af7af6b0df5b0df,0x33fb61df1f0df1bf,0xd0df5d0df3d0dfdb,0xdf2f0df15f5f0df4,0xaafee0df7af5d6f0,0xb81f3f0df1bfe0df,0xfd4f141dfcaff0fe,0xdf0cd51df1bf3b0d,0xf1cfdcf7cf56f0c0,0xf101df4bf16fee0d,0xfa8f3bf56feb201d,0xfb31dfbafc3fef0d,0xfe0dfd9fdaf92f55,0xf5bf7b10f8d7d44f,0x6bf811df4af01f23,0xf511df10f7da11df,0x1dfcaf72f611dfc5,0xf5c981df881df04,0x3bf2cf7bf30f45f0,0x421df5bf41ffcd0f,0xfbf02fd71df161df,0xf511dfd5f8b5f0af,0xf8fc621df221dfe9,0xffdecffafb4f321d,0x50f5f0dfa2f3cfa2,0x81dffd25ffba81df,0xdf831dfe5f7bf9d2,0xf2cadabfa31df931,0xdff31dfd31dfed69,0xfc8fd8fb8fbbfe31,0xfb81dfc51df1bfc4,0x6af19f74febfc81d,0xfdcef0df26f641df,0x81df381df061df5b,0x611df762fa4f52f4,0xd3cd3f91f99bf49f,0x3c91f741df541dfc,0xdf2f0df40f6e0df,0x1df46f8af46f6d6f,0x11df8bc71df63fd8,0x4fabf021dff11dfe,0x1df6d54f9c8c1af0,0xfb51dfa51df99f64,0xfb1fa1f171df951d,0x71df4cf281df2d09,0xdf0babfcf0df36fc,0xa11df6bf811df1c0,0x581df82f7b82f42f,0xfe3fe71df42f8d1d,0x1dfc1ff3fdbff51d,0x4bf64fd81df35fa8,0xcf66f6201df101df,0xa21df9b771df66f7,0xf89f871df0cf3bbf,0xfa9fcb171dfb41d,0xf8cf771df6b0bf6f,0xbf601df701df501d,0xbcffc0dfdc0dfabb,0x1df221df59f581df,0x8f9bfacd5fac0d62,0xd41dfe41dfc41dff,0x41f2bc9fb9fbbdbf,0xf871dff1f3f0df0d,0x1dfa01df801df9c,0xd0df0d0df1171df9,0xdf95fe71df1d0df2,0xd21dfb21df93f321,0xff5fbc3af2dbff2f,0xddcddd5741df541d,0x5d3f]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 24 = s8_d_5.length := rfl
def s8_d_6:=[[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 24) (nx := s8_x_5) (decHints s8_P 24 [0xf0fc0f80fccdcb0f,0xd0fa0f1eceb90fbb,0xb53f70f24e0fdb36,0xcbabf]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 550010496986777506
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,32,128,256,512,1024]
def s9_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5:=[[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0xafe0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 13141500417191968
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (9838263505978427528,5,[2,3,4],false) := mkSlice (w := 3) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (264913582878960,4,[0,3,1],false) := mkSlice (w := 4) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (11574427654092267680,3,[4,1,3],true) := mkSlice (w := 5) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_11 : SliceProp true s10_R s10_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_12 : SliceProp true s10_R s10_T (47851476196393130,3,[4,2,1],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_13 : SliceProp true s10_R s10_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(12297829382473034410,6,[2,1,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[0,3,1,4],false),(3689348814741910323,5,[0,2,3,4],false),(71777214294589695,5,[0,4,1,2],false),(9838263505978427528,5,[2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(264913582878960,4,[0,3,1],false),(2459565876494606882,3,[2,4,3],false),(11574427654092267680,3,[4,1,3],true),(3472328296227680304,3,[0,3,4],false),(47851476196393130,3,[4,2,1],false),(71776119077928960,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_13
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(5,[]),(4,[]),(3,[]),(2,[]),(7,[]),(1,[]),(13,[]),(6,[]),(10,[]),(0,[]),(12,[]),(11,[]),(9,[]),(3,[(2,1,3)]),(4,[(2,1,3)]),(3,[(1,1,2)]),(1,[(2,0,2)]),(5,[(2,1,3)]),(2,[(2,1,2)]),(1,[(0,0,3)]),(0,[(2,1,2),(1,4,3)]),(0,[(2,1,2)]),(2,[(0,1,3)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(0,[(2,1,2),(3,4,3)]),(0,[(0,1,3)]),(1,[(2,0,2),(1,4,3)]),(1,[(2,0,2),(3,4,3)]),(2,[(1,2,3)]),(2,[(2,1,3)]),(2,[(2,1,2),(1,4,3)]),(2,[(2,1,2),(3,4,3)]),(2,[(2,2,3)]),(3,[(2,1,3),(1,1,2)]),(1,[(2,0,3)]),(0,[(3,2,3)]),(0,[(2,1,3)]),(1,[(3,2,3)]),(0,[(2,0,2)]),(2,[(0,1,2)]),(6,[(2,0,1)]),(2,[(3,1,3)]),(2,[(1,1,2)]),(2,[(1,1,3)]),(0,[(2,2,3)]),(6,[(1,1,2)]),(0,[(0,1,2)]),(2,[(0,2,3)]),(0,[(0,2,3)]),(3,[(2,1,2)]),(2,[(3,2,3)]),(6,[(2,0,2)]),(0,[(0,0,1)]),(0,[(0,2,3),(2,1,4)]),(6,[(3,1,2)]),(6,[(0,0,1)]),(6,[(0,0,2)]),(0,[(3,1,3)]),(6,[(0,1,2)]),(6,[(2,1,2)]),(0,[(1,1,3),(3,2,4)]),(6,[(1,0,1)]),(0,[(1,1,2)]),(0,[(0,1,3),(1,4,2)]),(0,[(1,2,3),(0,1,4)]),(0,[(0,0,1),(1,4,2)]),(2,[(0,1,3),(1,4,2)]),(2,[(0,2,3),(2,1,4)]),(6,[(1,0,2)]),(6,[(0,1,2),(2,0,3)]),(6,[(2,0,1),(1,3,2)]),(0,[(0,2,3),(2,0,4)]),(0,[(1,1,3)]),(0,[(2,0,3)]),(2,[(3,1,2)]),(0,[(1,0,2)]),(0,[(0,2,3),(1,1,4)]),(6,[(2,0,1),(3,3,2)]),(0,[(0,0,3)]),(0,[(3,1,2),(1,4,3)]),(0,[(3,1,2),(3,4,3)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,1,3),(0,2,4)]),(0,[(0,0,2)]),(2,[(1,1,3),(3,2,4)]),(2,[(1,2,3),(0,1,4)]),(0,[(3,1,2)]),(0,[(3,0,1)]),(0,[(2,2,3),(3,2,3)]),(0,[(3,0,2)]),(6,[(3,0,2)]),(0,[(2,0,3),(3,4,1)]),(0,[(1,0,3)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(0,1,3)]),(0,[(2,0,2),(3,4,1)]),(0,[(2,1,2),(3,4,0)]),(3,[(1,2,1),(2,4,3)]),(3,[(2,1,3),(2,0,1)]),(0,[(0,0,1),(1,4,3)]),(0,[(2,0,3),(1,4,2)]),(0,[(0,1,3),(3,4,2)]),(0,[(2,2,3),(3,4,1)]),(0,[(3,1,3),(1,4,2)]),(2,[(2,2,3),(3,2,3)]),(0,[(0,1,2),(3,4,1),(3,5,3)]),(0,[(0,1,3),(1,2,3),(3,4,5)]),(0,[(0,0,2),(1,4,3)]),(0,[(0,0,2),(3,4,1)]),(0,[(2,0,2),(0,0,1)]),(0,[(2,1,2),(1,4,0)]),(0,[(2,1,3),(0,0,1)]),(0,[(2,1,2),(1,4,3),(3,2,5)]),(0,[(0,1,3),(2,0,4)]),(0,[(3,1,2),(3,4,0)]),(0,[(0,2,3),(1,2,3),(3,4,5)]),(0,[(2,0,2),(2,1,2),(1,5,3)]),(3,[(2,0,1)]),(0,[(0,0,1),(2,4,2)]),(0,[(0,0,1),(3,4,2)]),(0,[(1,2,3),(2,0,2)]),(0,[(2,0,2),(2,1,2)]),(0,[(2,1,2),(0,4,3)]),(0,[(2,1,2),(3,2,3)]),(5,[(2,0,2)]),(6,[(3,0,1)]),(0,[(0,0,1),(3,4,3)]),(0,[(0,1,2),(2,0,4)]),(0,[(1,2,3),(0,2,3)]),(0,[(2,0,3),(3,4,2)]),(0,[(2,1,2),(0,1,2)]),(0,[(2,1,2),(2,4,3)]),(0,[(2,2,3),(3,4,0)]),(2,[(0,1,3),(3,4,2)]),(2,[(0,2,3),(1,1,4)]),(2,[(2,1,3),(3,1,3)]),(0,[(2,1,2),(1,4,3),(0,2,3)]),(0,[(2,1,2),(3,4,3),(2,1,5)]),(3,[(2,0,2)]),(0,[(0,1,2),(1,4,3)]),(0,[(1,1,3),(0,0,1)]),(0,[(1,2,3),(2,2,3)]),(0,[(2,0,2),(1,4,3)]),(0,[(2,1,2),(0,2,3)]),(0,[(2,1,3),(2,1,2)]),(0,[(2,1,3),(3,1,3)]),(0,[(2,2,3),(3,1,3)]),(0,[(3,2,3),(0,1,3)]),(0,[(1,1,3),(2,2,3),(3,2,4)]),(0,[(2,0,1)]),(0,[(0,0,3),(1,4,2)]),(0,[(1,1,2),(0,4,3)]),(0,[(1,1,3),(0,1,3)]),(0,[(1,1,3),(2,1,2)]),(0,[(1,1,3),(2,2,3)]),(0,[(1,2,3),(3,0,4)]),(2,[(1,1,2),(0,1,2)]),(2,[(1,2,3),(3,1,4)]),(2,[(3,1,2),(1,4,3)]),(3,[(2,1,3),(2,1,2)]),(0,[(2,1,2),(3,4,3),(1,1,3)]),(0,[(2,1,3),(2,1,2),(3,2,3)]),(4,[(2,0,2)]),(0,[(0,1,2),(3,4,3)]),(0,[(1,2,3),(2,1,3)]),(0,[(2,1,2),(3,1,2)]),(0,[(3,2,3),(0,1,2)]),(6,[(1,0,2),(3,1,3)]),(6,[(1,1,2),(0,0,3)]),(0,[(0,1,2),(1,1,2),(3,4,5)]),(0,[(0,1,3),(1,1,3),(3,4,5)]),(0,[(1,1,3),(0,2,3),(3,2,4)]),(0,[(1,1,3),(0,2,3),(2,1,5),(3,2,4)]),(0,[(0,2,3),(3,1,3)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,2),(0,1,2)]),(0,[(1,1,3),(0,2,3)]),(0,[(1,2,3),(3,1,4)]),(0,[(1,2,3),(3,2,3)]),(0,[(2,0,1),(1,4,2)]),(0,[(2,0,2),(3,4,3)]),(0,[(3,1,3),(3,4,0)]),(6,[(0,1,2),(1,0,3)]),(0,[(0,2,3),(2,1,4),(1,2,3)]),(0,[(2,0,2),(3,4,3),(2,1,5)]),(0,[(2,1,2),(1,1,3),(0,2,5)]),(0,[(2,1,2),(3,1,2),(1,5,3)]),(0,[(0,0,2),(3,4,3)]),(0,[(0,1,3),(1,0,4)]),(0,[(0,2,3),(1,0,4)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,1,2),(2,4,3)]),(0,[(1,2,3),(1,1,2)]),(0,[(2,0,2),(0,0,2)]),(0,[(2,0,3),(2,0,2)]),(0,[(2,1,3),(0,1,3)]),(0,[(2,1,3),(1,1,2)]),(0,[(2,1,3),(1,4,2)]),(0,[(2,1,3),(3,2,3)]),(0,[(3,2,3),(3,4,1)]),(2,[(1,1,3),(0,2,4)]),(2,[(3,1,2),(3,4,3)]),(6,[(2,0,2),(3,0,2)]),(0,[(0,0,1),(0,4,3),(1,5,2)]),(0,[(0,0,1),(1,4,2),(1,1,3)]),(0,[(0,0,1),(1,4,2),(2,1,3)]),(0,[(0,0,1),(2,4,2),(1,5,3)]),(0,[(0,0,1),(3,4,3),(2,1,3)]),(0,[(0,2,3),(2,0,4),(2,1,4)]),(0,[(1,1,3),(0,2,3),(2,1,5)]),(0,[(1,1,3),(0,2,3),(3,5,4)]),(0,[(2,0,2),(2,4,3),(3,5,1)]),(0,[(2,1,2),(1,4,0),(1,4,3)]),(0,[(2,1,2),(3,1,2),(1,4,5)]),(0,[(2,1,2),(3,4,0),(1,4,3)]),(0,[(3,1,3),(0,2,3),(2,1,5)]),(3,[(0,0,1)]),(0,[(0,1,2),(2,4,3)]),(0,[(1,0,2),(0,0,1)]),(0,[(2,0,2),(0,1,2)]),(0,[(2,0,2),(1,4,1)]),(0,[(2,0,2),(2,4,3)]),(0,[(2,0,3),(1,4,1)]),(0,[(2,2,3),(2,0,2)]),(6,[(0,0,2),(1,3,1)]),(0,[(0,0,2),(1,0,2),(3,4,5)]),(0,[(1,1,2),(1,2,3),(0,1,5)]),(0,[(2,0,2),(3,4,3),(1,1,5)]),(0,[(2,1,2),(0,2,3),(1,4,5)]),(0,[(2,1,2),(1,4,0),(3,4,3)]),(0,[(2,1,2),(1,4,3),(3,2,3)]),(0,[(2,1,2),(3,4,0),(3,4,3)]),(0,[(2,1,2),(3,4,3),(3,1,2)]),(0,[(2,2,3),(3,2,3),(1,4,5)]),(0,[(3,1,3),(3,4,0),(1,5,2)]),(0,[(0,0,1),(0,4,2)]),(0,[(0,0,1),(0,4,3)]),(0,[(0,0,1),(2,4,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(0,0,2),(2,4,3)]),(0,[(0,0,3),(0,0,1)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,0,3),(3,4,2)]),(0,[(0,1,2),(0,0,1)]),(0,[(0,1,2),(0,4,3)]),(0,[(0,1,3),(0,1,2)]),(0,[(0,2,3),(0,1,2)]),(0,[(1,0,3),(0,1,4)]),(0,[(2,0,1),(0,0,1)]),(0,[(2,0,1),(3,4,3)]),(0,[(2,0,2),(0,4,3)]),(0,[(2,0,2),(3,0,1)]),(0,[(2,1,3),(2,0,1)]),(0,[(2,1,3),(3,4,0)]),(0,[(2,1,3),(3,4,2)]),(0,[(2,2,3),(0,2,3)]),(0,[(3,1,3),(3,4,2)]),(0,[(3,2,3),(0,2,3)]),(0,[(3,2,3),(3,4,0)]),(0,[(0,0,1),(1,4,2),(0,1,2)]),(0,[(0,0,1),(2,4,2),(3,5,3)]),(0,[(0,1,2),(3,2,3),(1,5,4)]),(0,[(0,2,3),(2,0,4),(1,1,4)]),(0,[(0,2,3),(2,1,4),(3,4,3)]),(0,[(1,1,2),(1,2,3),(0,4,3)]),(0,[(2,0,1),(3,4,3),(1,5,2)]),(0,[(2,0,2),(2,0,3),(3,5,2)]),(0,[(2,0,2),(3,4,3),(1,2,3)]),(0,[(2,1,2),(1,1,3),(3,4,5)]),(0,[(2,1,2),(1,4,0),(0,2,3)]),(0,[(2,1,2),(1,4,0),(3,2,3)]),(0,[(2,1,2),(3,4,3),(2,1,3)]),(0,[(2,1,3),(3,1,3),(3,5,0)]),(0,[(3,1,3),(1,4,2),(0,2,3)]),(0,[(3,1,3),(1,4,2),(3,0,5)]),(0,[(2,1,2),(3,4,3),(1,1,3),(0,2,6)]),(0,[(2,1,2),(3,4,3),(3,1,2),(1,6,5)]),(0,[(0,1,3),(3,0,1)]),(0,[(1,0,2),(2,4,3)]),(0,[(1,0,3),(3,1,3)]),(0,[(1,1,2),(2,1,2)]),(0,[(1,1,2),(3,0,1)]),(0,[(1,1,2),(3,0,4)]),(0,[(1,1,3),(3,0,4)]),(0,[(1,2,3),(0,0,2)]),(0,[(1,2,3),(1,1,4)]),(0,[(1,2,3),(3,1,2)]),(0,[(2,0,1),(1,4,3)]),(0,[(2,0,3),(0,0,3)]),(0,[(2,0,3),(0,1,3)]),(0,[(2,0,3),(2,2,3)]),(0,[(2,1,2),(0,0,2)]),(0,[(2,1,2),(3,0,1)]),(0,[(2,2,3),(0,0,3)]),(0,[(2,2,3),(1,1,2)]),(0,[(2,2,3),(1,4,1)]),(0,[(3,0,1),(1,4,2)]),(0,[(3,0,2),(3,4,1)]),(0,[(3,0,3),(0,0,1)]),(0,[(3,1,3),(1,4,0)]),(0,[(3,1,3),(3,0,1)]),(3,[(2,0,1),(1,4,3)]),(6,[(1,0,2),(0,1,3)]),(6,[(2,1,2),(3,1,2)]),(6,[(3,0,1),(1,3,2)]),(6,[(3,0,1),(3,3,2)]),(0,[(0,0,1),(0,4,2),(1,5,3)]),(0,[(0,0,1),(1,1,3),(3,0,5)]),(0,[(0,0,1),(1,1,3),(3,4,5)]),(0,[(0,0,1),(1,4,3),(2,0,2)]),(0,[(0,0,1),(2,4,3),(1,5,2)]),(0,[(0,0,1),(3,0,3),(1,5,2)]),(0,[(0,0,1),(3,4,0),(1,4,3)]),(0,[(0,0,1),(3,4,0),(3,4,2)]),(0,[(0,0,2),(2,1,2),(1,5,3)]),(0,[(0,0,2),(2,4,3),(3,5,1)]),(0,[(0,0,2),(3,4,0),(1,4,3)]),(0,[(0,0,2),(3,4,0),(3,4,1)]),(0,[(0,0,3),(1,4,2),(0,1,5)]),(0,[(0,1,2),(0,1,3),(1,5,2)]),(0,[(0,1,2),(1,4,3),(0,1,3)]),(0,[(0,1,2),(1,4,3),(1,1,2)]),(0,[(0,1,3),(1,4,2),(1,1,3)]),(0,[(0,1,3),(2,0,4),(1,1,3)]),(0,[(0,1,3),(2,0,4),(3,4,1)]),(0,[(0,1,3),(3,4,1),(1,4,2)]),(0,[(0,2,3),(1,1,4),(1,2,3)]),(0,[(0,2,3),(2,0,4),(1,2,3)]),(0,[(1,1,2),(2,1,2),(1,5,3)]),(0,[(1,1,3),(2,2,3),(3,5,1)]),(0,[(1,2,3),(1,1,4),(0,0,5)]),(0,[(1,2,3),(2,0,4),(1,5,1)]),(0,[(1,2,3),(2,1,3),(1,1,2)]),(0,[(2,0,2),(0,1,2),(0,0,1)]),(0,[(2,0,2),(1,2,3),(0,1,5)]),(0,[(2,0,2),(1,2,3),(3,0,5)]),(0,[(2,0,2),(2,0,3),(3,5,1)]),(0,[(2,0,2),(2,1,2),(1,5,0)]),(0,[(2,0,2),(2,1,2),(3,0,1)]),(0,[(2,0,2),(3,4,3),(2,0,3)]),(0,[(2,0,3),(1,4,2),(2,2,3)]),(0,[(2,1,2),(0,2,3),(2,0,5)]),(0,[(2,1,2),(1,4,3),(3,1,2)]),(0,[(2,1,2),(3,4,0),(1,1,3)]),(0,[(2,1,2),(3,4,0),(2,1,3)]),(0,[(2,1,3),(1,2,3),(3,1,5)]),(0,[(2,2,3),(3,4,1),(1,0,5)]),(0,[(2,2,3),(3,4,1),(3,2,3)]),(0,[(3,0,1),(0,1,3),(1,5,2)]),(0,[(3,0,1),(2,1,2),(3,5,3)]),(0,[(3,1,2),(3,4,0),(1,2,3)]),(0,[(3,1,2),(3,4,3),(1,2,3)]),(0,[(3,2,3),(3,4,0),(3,5,1)]),(0,[(0,0,1),(1,4,2),(1,1,3),(3,0,6)]),(0,[(0,1,2),(1,1,2),(3,4,5),(1,6,3)]),(0,[(0,1,2),(1,1,2),(3,4,5),(3,6,3)]),(0,[(2,1,2),(1,4,3),(0,2,3),(2,0,6)]),(0,[(2,1,2),(1,4,3),(3,1,2),(1,4,6)]),(0,[(2,1,2),(3,4,3),(3,1,2),(1,4,6)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,12,13,15,17,18,19,21],[1,2,4,7,8,11,14,16,20,22,23,25,26,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,4096,8192,32768,131072,262144,524288,2097152]
def s10_QM : List Nat := [2,4,16,128,256,2048,16384,65536,1048576,4194304,8388608,33554432,67108864,134217728,268435456,536870912,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 361 361 131071 8 17 131072 (ofL [2251816993685505,576465150383489280]) (ofL [1152921504606846975,1152921504606846975,65535]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,7,5,4,6,9,8,11,12,10,3,14,16,15],[17,21,13,20,19,18,23,26,24,25,28,31,29,30,32,27],[33,34,42,35,36,37,39,41,40,47,43,49,44,46,62,51],[53,55,48,56,52,54,57,61,63,38,58,45,60,50,65,66],[22,68,67,59,976,69,70,402,64,72,81,71,73,75,78,82],[83,84,376,723,79,99,597,638,87,720,85,86,365,373,382,76],[80,98,380,391,90,518,92,372,416,644,93,361,369,1890,95,96],[97,108,432,619,677,701,101,102,116,120,363,366,371,375,427,498],[527,603,657,103,104,105,106,111,117,364,370,377,389,405,431,482],[499,540,642,704,716,869,74,109,110,112,113,135,362,368,383,387],[396,397,399,410,415,418,426,429,430,448,452,465,488,500,506,516],[517,543,554,572,588,595,599,602,608,622,643,700,702,706,712,746],[1088,1904,1935,2016,2079,114,115,118,374,384,388,392,413,414,422,435],[443,451,454,455,456,460,467,486,507,508,515,519,525,529,531,557],[558,566,583,585,618,623,632,636,637,645,646,647,649,652,664,674],[676,683,713,718,719,727,847,848,1075,1187,1441,1556,1708,1960,1981,121],[122,123,124,125,133,171,378,379,386,390,395]]
def s10_d_3:=[[w11,w0,w207,w21],[w13,w347,w0,w2],[w347,w0,w2,w1],[w347,w0,w2,w21],[w247,w22,w0,w2],[w77,w8,w14,w64],[w649,w2,w3,w6],[w24,w22,w236,w2],[w24,w22,w23,w2],[w24,w320,w2,w1],[w14,w255,w3,w65],[w103,w0,w9,w53],[w103,w23,w9,w1],[w0,w149,w864,w2],[w0,w2,w71,w101],[w0,w2,w1,w1034],[w255,w1,w165,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 17 = s10_d_3.length := rfl
def s10_d_4_0:=[[w109,w77,w8,w0,w1],[w110,w29,w22,w0,w2],[w110,w22,w0,w31,w2],[w110,w485,w0,w2,w1],[w110,w0,w2,w1,w101],[w110,w0,w2,w21,w6],[w271,w22,w0,w2,w35],[w11,w8,w119,w0,w1],[w11,w37,w0,w9,w7],[w11,w5,w14,w0,w115],[w11,w5,w14,w0,w116],[w11,w5,w14,w79,w2],[w11,w5,w14,w23,w2],[w11,w14,w0,w9,w53],[w11,w14,w23,w9,w1],[w11,w176,w0,w9,w15],[w11,w176,w0,w2,w35],[w11,w176,w0,w2,w21],[w11,w280,w0,w1,w70],[w11,w81,w0,w21,w7],[w11,w481,w0,w2,w1],[w11,w119,w0,w2,w1],[w11,w119,w0,w1,w15],[w11,w19,w0,w21,w7],[w11,w0,w9,w207,w1],[w11,w0,w55,w21,w7],[w11,w0,w2,w1,w101],[w11,w0,w2,w222,w21],[w11,w0,w2,w21,w6],[w11,w0,w2,w21,w66],[w11,w0,w2,w21,w7],[w11,w0,w2,w224,w7],[w11,w0,w258,w1,w4],[w11,w0,w16,w21,w7],[w11,w23,w9,w1,w7],[w13,w306,w0,w2,w3],[w13,w37,w0,w9,w17],[w13,w22,w0,w149,w2],[w13,w22,w0,w2,w35],[w13,w22,w236,w2,w3],[w13,w22,w23,w2,w3],[w13,w22,w2,w179,w3],[w13,w67,w253,w0,w2],[w13,w753,w0,w2,w1],[w13,w19,w0,w21,w17],[w13,w0,w2,w1,w242],[w13,w0,w2,w210,w17],[w13,w0,w16,w21,w17],[w13,w320,w2,w3,w1],[w13,w23,w9,w1,w17],[w13,w9,w179,w1,w17],[w13,w2,w925,w3,w1],[w56,w0,w2,w71,w10],[w56,w0,w2,w1,w405],[w273,w28,w0,w2,w1],[w273,w0,w2,w1,w10],[w273,w0,w2,w21,w4],[w439,w0,w2,w21,w7],[w227,w24,w22,w0,w2],[w623,w22,w0,w2,w3],[w624,w0,w2,w1,w21],[w625,w0,w2,w3,w21],[w626,w0,w2,w3,w1],[w228,w24,w22,w0,w2],[w629,w22,w0,w2,w3],[w304,w28,w0,w2,w1],[w304,w0,w2,w1,w10],[w635,w22,w0,w2,w3],[w305,w28,w0,w2,w1],[w305,w0,w2,w1,w10],[w29,w103,w0,w2,w1],[w29,w0,w2,w71,w6],[w29,w0,w2,w1,w243],[w215,w24,w23,w1,w4],[w175,w23,w3,w1,w10],[w247,w0,w2,w1,w101],[w247,w0,w2,w1,w6],[w247,w0,w2,w1,w17],[w77,w8,w14,w34,w0],[w77,w8,w0,w1,w160],[w77,w8,w64,w1,w4],[w77,w14,w40,w2,w1],[w77,w14,w23,w2,w1],[w77,w92,w0,w1,w4],[w77,w40,w2,w1,w7],[w77,w23,w2,w1,w7],[w443,w0,w2,w1,w17],[w349,w0,w2,w1,w17],[w216,w24,w22,w0,w2],[w8,w24,w22,w0,w2],[w8,w14,w255,w3,w4],[w8,w14,w64,w12,w3],[w8,w14,w64,w3,w65],[w8,w103,w0,w9,w1],[w8,w0,w51,w1,w10],[w8,w64,w1,w165,w4],[w61,w0,w3,w15,w6],[w644,w22,w0,w2,w3],[w217,w22,w0,w2,w3],[w217,w0,w9,w1,w17],[w351,w24,w0,w2,w1],[w306,w0,w2,w3,w6],[w37,w46,w0,w2,w3],[w37,w0,w9,w3,w6],[w37,w0,w2,w3,w6],[w275,w0,w2,w3,w6],[w5,w103,w0,w2,w25],[w24,w22,w19,w0,w2],[w24,w22,w0,w2,w16],[w24,w22,w0,w2,w25],[w24,w22,w0,w2,w15],[w24,w28,w23,w2,w1],[w24,w119,w0,w2,w1],[w24,w0,w115,w1,w10],[w24,w0,w2,w288,w1],[w24,w0,w2,w257,w1],[w24,w0,w2,w289,w1],[w24,w0,w2,w1,w101],[w24,w0,w2,w1,w1035],[w24,w0,w2,w1,w265],[w24,w0,w2,w1,w164],[w24,w0,w2,w1,w1053],[w24,w0,w116,w1,w10],[w24,w79,w2,w1,w10],[w24,w23,w9,w1,w4],[w24,w23,w2,w1,w10],[w24,w23,w2,w1,w17],[w14,w34,w40,w3,w65],[w14,w0,w2,w35,w42],[w250,w0,w2,w42,w3],[w102,w46,w0,w2,w3],[w22,w254,w0,w2,w3],[w22,w0,w373,w2,w3],[w22,w0,w149,w2,w4],[w22,w0,w149,w2,w6],[w22,w0,w115,w3,w6],[w22,w0,w2,w331,w35],[w22,w0,w2,w35,w18],[w22,w0,w2,w35,w6],[w22,w0,w2,w3,w574],[w22,w0,w2,w3,w101],[w22,w0,w2,w3,w264],[w22,w0,w2,w3,w1039],[w22,w0,w2,w3,w579],[w22,w0,w2,w3,w1043],[w22,w0,w2,w3,w266],[w22,w0,w2,w3,w414],[w22,w0,w2,w3,w211],[w22,w0,w2,w3,w164],[w22,w0,w116,w3,w6],[w22,w79,w2,w3,w6],[w22,w236,w2,w3,w18],[w22,w236,w2,w3,w6],[w22,w23,w2,w3,w18],[w22,w23,w2,w3,w6],[w22,w2,w206,w3,w6],[w103,w19,w0,w9,w1],[w103,w0,w9,w16,w1],[w103,w0,w9,w1,w15],[w103,w0,w31,w2,w1],[w103,w0,w2,w44,w1],[w103,w0,w2,w35,w1],[w103,w0,w2,w3,w53],[w103,w0,w2,w1,w21],[w103,w23,w2,w3,w1],[w78,w23,w2,w3,w4],[w78,w2,w179,w3,w4],[w358,w0,w2,w1,w243],[w58,w27,w0,w1,w10],[w230,w0,w30,w1,w4],[w39,w0,w2,w1,w101],[w173,w0,w2,w292,w1],[w704,w0,w2,w3,w1],[w232,w23,w2,w1,w4],[w46,w728,w0,w3,w1],[w46,w183,w0,w2,w1],[w46,w311,w0,w3,w1],[w46,w805,w0,w3,w1],[w46,w235,w0,w2,w1],[w46,w0,w51,w2,w1],[w46,w0,w324,w3,w1],[w46,w0,w2,w30,w1],[w46,w0,w2,w62,w1],[w46,w0,w2,w170,w1],[w46,w0,w2,w294,w1],[w46,w0,w2,w3,w84],[w46,w319,w2,w3,w1],[w46,w23,w2,w3,w1],[w46,w2,w915,w3,w1],[w46,w2,w179,w3,w1],[w705,w0,w2,w3,w1],[w707,w0,w2,w3,w1],[w461,w0,w55,w3,w1],[w462,w0,w2,w1,w10],[w708,w0,w2,w3,w1],[w709,w0,w2,w35,w1],[w463,w0,w2,w1,w6],[w710,w0,w2,w3,w4],[w183,w0,w2,w1,w10],[w731,w92,w0,w1,w4],[w34,w40,w1,w165,w4],[w475,w0,w3,w1,w10],[w282,w0,w948,w1,w4],[w742,w0,w3,w1,w4],[w743,w0,w3,w1,w4],[w92,w0,w998,w1,w4],[w92,w0,w1,w165,w4],[w748,w0,w3,w1,w4],[w749,w0,w3,w1,w4],[w750,w0,w149,w2,w6],[w752,w0,w2,w3,w1],[w19,w0,w30,w1,w10],[w19,w0,w3,w1,w101],[w19,w0,w3,w1,w164],[w19,w0,w3,w21,w6],[w195,w0,w3,w21,w4],[w367,w2,w3,w1,w10],[w500,w0,w3,w1,w6],[w235,w0,w2,w1,w10],[w40,w94,w83,w1,w4],[w40,w517,w3,w1,w4],[w40,w2,w30,w1,w10],[w40,w2,w83,w1,w10],[w40,w97,w83,w1,w4],[w40,w3,w259,w1,w45],[w40,w3,w546,w1,w4],[w40,w3,w1,w65,w160],[w40,w3,w1,w408,w4],[w40,w1,w165,w4,w45],[w105,w31,w3,w1,w10],[w105,w31,w3,w1,w6],[w105,w205,w3,w1,w4],[w105,w2,w30,w1,w10],[w105,w2,w3,w1,w10],[w105,w2,w3,w1,w101],[w105,w2,w3,w1,w164],[w105,w2,w3,w1,w6],[w105,w2,w3,w10,w21],[w105,w2,w3,w21,w6],[w105,w38,w3,w1,w174],[w105,w38,w3,w1,w90],[w105,w38,w3,w21,w4],[w0,w51,w2,w1,w10],[w0,w256,w2,w1,w10],[w0,w256,w1,w21,w4],[w0,w237,w3,w21,w4],[w0,w511,w2,w1,w243],[w0,w9,w18,w53,w17],[w0,w9,w1,w264,w17],[w0,w9,w1,w211,w17],[w0,w238,w2,w71,w4],[w0,w238,w2,w1,w74],[w0,w149,w31,w1,w6],[w0,w149,w2,w18,w6],[w0,w149,w2,w1,w6],[w0,w149,w2,w21,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 17) (nx := s10_x_3) (decHints s10_P 52 [0x3f22fc2f1e8c12f,0x12f071f24f16f03f,0x12f71f8c24f8cf3f,0xa0df26f04f04f12f,0xf14f14fea0df13fe,0xf4f0e12f05f22f04,0xf0e12f8c8c14f13f,0x8c22fc2fc2f13f26,0x61dfd8f05f71f71f,0x8cc2f3]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1:=[[w0,w31,w2,w71,w6],[w0,w31,w2,w1,w243],[w0,w31,w30,w1,w10],[w0,w31,w35,w1,w6],[w0,w31,w3,w1,w101],[w0,w31,w3,w1,w164],[w0,w31,w3,w21,w6],[w0,w205,w3,w1,w10],[w0,w205,w3,w1,w174],[w0,w205,w3,w1,w90],[w0,w205,w3,w1,w6],[w0,w520,w3,w1,w10],[w0,w115,w3,w18,w6],[w0,w115,w3,w1,w10],[w0,w115,w3,w1,w6],[w0,w115,w1,w10,w17],[w0,w2,w38,w71,w10],[w0,w2,w38,w1,w405],[w0,w2,w20,w1,w101],[w0,w2,w20,w10,w60],[w0,w2,w20,w21,w6],[w0,w2,w30,w1,w10],[w0,w2,w30,w1,w101],[w0,w2,w30,w10,w21],[w0,w2,w30,w21,w6],[w0,w2,w62,w1,w10],[w0,w2,w35,w18,w6],[w0,w2,w35,w1,w6],[w0,w2,w35,w21,w6],[w0,w2,w953,w3,w1],[w0,w2,w170,w1,w10],[w0,w2,w3,w1,w1014],[w0,w2,w3,w1,w1015],[w0,w2,w3,w1,w1016],[w0,w2,w3,w1,w1026],[w0,w2,w3,w1,w101],[w0,w2,w3,w1,w1036],[w0,w2,w3,w1,w265],[w0,w2,w3,w1,w266],[w0,w2,w3,w1,w1048],[w0,w2,w3,w1,w164],[w0,w2,w3,w1,w1057],[w0,w2,w3,w1025,w6],[w0,w2,w3,w576,w6],[w0,w2,w3,w210,w6],[w0,w2,w3,w21,w164],[w0,w2,w18,w1,w242],[w0,w2,w1,w10,w241],[w0,w2,w1,w10,w242],[w0,w2,w1,w10,w339],[w0,w2,w1,w10,w580],[w0,w2,w1,w10,w1049],[w0,w2,w1,w101,w17],[w0,w2,w1,w242,w6],[w0,w2,w1,w210,w17],[w0,w2,w210,w21,w17],[w0,w116,w3,w18,w6],[w0,w116,w3,w1,w10],[w0,w116,w3,w1,w6],[w0,w116,w1,w10,w17],[w0,w38,w30,w1,w10],[w0,w38,w30,w1,w174],[w0,w38,w3,w1,w101],[w0,w38,w3,w1,w164],[w0,w38,w3,w210,w4],[w0,w38,w3,w21,w90],[w0,w38,w3,w21,w6],[w0,w530,w3,w1,w6],[w0,w44,w1,w241,w4],[w0,w186,w30,w1,w4],[w0,w186,w3,w21,w4],[w0,w327,w1,w165,w4],[w0,w258,w3,w1,w10],[w0,w258,w3,w1,w6],[w0,w258,w1,w4,w17],[w0,w207,w3,w21,w4],[w0,w16,w30,w1,w10],[w0,w16,w3,w1,w101],[w0,w16,w3,w1,w164],[w0,w16,w3,w21,w6],[w0,w16,w1,w242,w4],[w0,w3,w53,w223,w4],[w79,w2,w30,w1,w10],[w79,w2,w3,w18,w6],[w79,w2,w3,w1,w10],[w79,w2,w3,w1,w101],[w79,w2,w3,w1,w164],[w79,w2,w3,w1,w6],[w79,w2,w3,w21,w6],[w79,w2,w1,w10,w17],[w506,w2,w3,w1,w10],[w320,w2,w3,w18,w1],[w236,w2,w3,w1,w6],[w23,w9,w121,w1,w4],[w23,w9,w3,w1,w10],[w23,w9,w3,w1,w6],[w23,w9,w18,w1,w17],[w23,w2,w30,w1,w10],[w23,w2,w3,w18,w6],[w23,w2,w3,w1,w10],[w23,w2,w3,w1,w6],[w23,w2,w83,w1,w10],[w23,w2,w1,w10,w17],[w23,w3,w1,w223,w4],[w220,w2,w3,w1,w10],[w220,w2,w3,w1,w6],[w255,w3,w83,w1,w4],[w255,w3,w1,w65,w4],[w9,w206,w3,w1,w6],[w2,w532,w3,w1,w6],[w2,w206,w3,w18,w6],[w2,w206,w3,w1,w10],[w2,w206,w3,w1,w6],[w2,w179,w3,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 17) (nx := s10_x_3) (decHints s10_P 12 [0x3fe4ff3f24ff3f8c,0x14f05fc8f22ff4f0,0xf61df]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ s10_d_4_1)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 s10_l_4_1)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 370 = s10_d_4.length := by decide +kernel
def s10_d_5_0:=[[w422,w0,w2,w3,w1,w10],[w200,w46,w0,w2,w3,w1],[w200,w0,w2,w3,w1,w10],[w342,w0,w2,w12,w3,w1],[w48,w11,w0,w2,w21,w4],[w48,w37,w0,w2,w3,w4],[w48,w46,w0,w2,w3,w1],[w48,w0,w115,w3,w1,w4],[w48,w0,w2,w35,w1,w4],[w48,w0,w2,w26,w1,w10],[w48,w0,w2,w3,w1,w337],[w48,w0,w2,w3,w85,w4],[w48,w0,w2,w3,w21,w4],[w48,w0,w116,w3,w1,w4],[w48,w79,w2,w3,w1,w4],[w48,w23,w2,w3,w1,w4],[w425,w77,w8,w0,w1,w4],[w428,w0,w2,w3,w1,w10],[w343,w366,w0,w2,w3,w1],[w270,w0,w2,w3,w1,w10],[w270,w0,w2,w3,w1,w262],[w43,w618,w3,w1,w415,w4],[w43,w8,w0,w3,w1,w10],[w43,w46,w0,w2,w3,w1],[w43,w0,w2,w3,w1,w1022],[w43,w0,w3,w1,w10,w15],[w43,w0,w3,w15,w33,w4],[w431,w0,w2,w3,w1,w10],[w109,w8,w0,w12,w3,w1],[w109,w8,w0,w3,w1,w65],[w109,w5,w0,w2,w3,w18],[w109,w24,w0,w2,w3,w1],[w109,w24,w0,w2,w1],[w109,w0,w2,w42,w3,w1],[w109,w0,w2,w3,w1,w10],[w109,w0,w2,w3,w1,w111],[w110,w11,w0,w2,w21,w4],[w110,w29,w0,w2,w1,w6],[w110,w5,w22,w0,w2],[w110,w0,w9,w2,w1,w6],[w110,w0,w31,w2,w1,w6],[w110,w0,w2,w3,w21,w4],[w246,w77,w0,w2,w1,w4],[w246,w40,w2,w3,w1,w4],[w246,w23,w2,w3,w1,w4],[w271,w359,w0,w2,w3,w1],[w271,w0,w2,w35,w1,w17],[w11,w13,w0,w2,w21,w4],[w11,w56,w5,w14,w0,w2],[w11,w56,w0,w2,w1,w10],[w11,w302,w0,w2,w1,w21],[w11,w91,w5,w14,w0,w2],[w11,w29,w5,w14,w0,w2],[w11,w29,w14,w0,w2,w1],[w11,w29,w0,w2,w1,w6],[w11,w29,w0,w2,w1,w7],[w11,w29,w0,w16,w1,w4],[w11,w8,w5,w14,w0,w2],[w11,w8,w14,w0,w9,w1],[w11,w8,w0,w9,w1,w7],[w11,w8,w0,w44,w1,w4],[w11,w192,w0,w2,w1,w4],[w11,w37,w5,w0,w2,w4],[w11,w37,w0,w9,w1,w4],[w11,w37,w0,w2,w3,w7],[w11,w5,w14,w19,w0,w2],[w11,w5,w14,w0,w106,w2],[w11,w5,w14,w0,w31,w2],[w11,w5,w14,w0,w2,w38],[w11,w5,w14,w0,w2,w16],[w11,w5,w14,w0,w2,w25],[w11,w5,w14,w0,w2,w15],[w11,w5,w0,w115,w1,w4],[w11,w5,w0,w2,w60,w4],[w11,w5,w0,w2,w85,w4],[w11,w5,w0,w2,w21,w4],[w11,w5,w0,w116,w1,w4],[w11,w5,w79,w2,w1,w4],[w11,w5,w23,w2,w1,w4],[w11,w14,w19,w0,w9,w1],[w11,w14,w0,w9,w16,w1],[w11,w14,w0,w9,w1,w15],[w11,w14,w0,w31,w2,w1],[w11,w14,w0,w2,w44,w1],[w11,w14,w0,w2,w35,w1],[w11,w14,w0,w2,w3,w53],[w11,w14,w0,w2,w1,w21],[w11,w14,w23,w2,w3,w1],[w11,w176,w0,w9,w2,w1],[w11,w251,w0,w2,w1,w7],[w11,w93,w0,w2,w1,w7],[w11,w93,w0,w1,w15,w4],[w11,w230,w0,w2,w1,w4],[w11,w231,w0,w2,w1,w4],[w11,w28,w23,w2,w1,w4],[w11,w173,w81,w0,w2,w1],[w11,w359,w0,w2,w35,w1],[w11,w280,w0,w9,w1,w4],[w11,w81,w0,w9,w1,w7],[w11,w67,w125,w0,w2,w1],[w11,w67,w0,w9,w2,w7],[w11,w314,w0,w9,w1,w4],[w11,w366,w0,w94,w2,w1],[w11,w125,w0,w9,w16,w1],[w11,w125,w0,w9,w1,w15],[w11,w125,w0,w2,w1,w21],[w11,w119,w0,w9,w2,w1],[w11,w119,w0,w2,w3,w1],[w11,w119,w0,w2,w1],[w11,w119,w0,w2,w1,w4],[w11,w119,w0,w2,w1,w7],[w11,w19,w0,w9,w1,w7],[w11,w19,w0,w1,w21,w4],[w11,w0,w321,w2,w3,w1],[w11,w0,w322,w2,w1,w7],[w11,w0,w9,w377,w2,w1],[w11,w0,w9,w55,w1,w7],[w11,w0,w9,w2,w1,w222],[w11,w0,w9,w2,w1,w6],[w11,w0,w9,w2,w1,w244],[w11,w0,w9,w2,w1,w66],[w11,w0,w9,w2,w1,w7],[w11,w0,w9,w2,w1,w226],[w11,w0,w9,w2,w21,w7],[w11,w0,w9,w16,w1,w70],[w11,w0,w9,w16,w1,w7],[w11,w0,w9,w1,w53,w4],[w11,w0,w9,w1,w15,w70],[w11,w0,w9,w1,w15,w7],[w11,w0,w376,w2,w1,w7],[w11,w0,w238,w2,w1,w7],[w11,w0,w197,w2,w1,w7],[w11,w0,w197,w16,w1,w4],[w11,w0,w197,w1,w15,w4],[w11,w0,w204,w2,w1,w4],[w11,w0,w31,w2,w1,w6],[w11,w0,w31,w2,w1,w7],[w11,w0,w31,w1,w15,w4],[w11,w0,w87,w2,w1,w7],[w11,w0,w87,w16,w1,w4],[w11,w0,w87,w1,w15,w4],[w11,w0,w2,w38,w1,w10],[w11,w0,w2,w44,w1,w7],[w11,w0,w2,w257,w1,w4],[w11,w0,w2,w186,w1,w4],[w11,w0,w2,w387,w1,w4],[w11,w0,w2,w207,w3,w1],[w11,w0,w2,w20,w21,w4],[w11,w0,w2,w35,w1,w301],[w11,w0,w2,w35,w1,w7],[w11,w0,w2,w542,w1,w4],[w11,w0,w2,w3,w85,w7],[w11,w0,w2,w3,w21,w7],[w11,w0,w2,w397,w1,w7],[w11,w0,w2,w1,w99,w7],[w11,w0,w2,w1,w240,w4],[w11,w0,w2,w1,w222],[w11,w0,w2,w1,w21,w4],[w11,w0,w2,w1,w21,w70],[w11,w0,w2,w1,w21,w7],[w11,w0,w2,w1,w21,w226],[w11,w0,w2,w1,w224,w4],[w11,w0,w2,w1,w586,w4],[w11,w0,w2,w53,w32,w4],[w11,w0,w2,w21,w4,w7],[w11,w0,w2,w21,w7],[w11,w0,w2,w15,w33,w4],[w11,w0,w2,w15,w32,w7],[w11,w0,w16,w1,w21,w4],[w11,w23,w9,w3,w1,w4],[w11,w23,w9,w1,w4],[w11,w23,w2,w12,w1,w4],[w11,w23,w2,w3,w1,w7],[w11,w23,w2,w1,w32,w4],[w344,w40,w2,w3,w1,w4],[w344,w23,w2,w3,w1,w4],[w13,w227,w22,w0,w2,w3],[w13,w302,w0,w2,w3,w21],[w13,w228,w22,w0,w2,w3],[w13,w29,w0,w2,w1,w17],[w13,w216,w22,w0,w2,w3],[w13,w8,w22,w0,w2,w3],[w13,w8,w0,w9,w1,w17],[w13,w37,w28,w0,w2,w3],[w13,w37,w0,w9,w3,w4],[w13,w37,w0,w2,w3,w17],[w13,w14,w0,w9,w3,w15],[w13,w14,w0,w2,w35,w3],[w13,w14,w0,w2,w3,w21],[w13,w14,w23,w2,w3,w4],[w13,w14,w2,w179,w3,w4],[w13,w250,w0,w2,w3],[w13,w102,w28,w0,w2,w3],[w13,w22,w19,w0,w2,w3],[w13,w22,w0,w203,w2,w3],[w13,w22,w0,w88,w2,w3],[w13,w22,w0,w2,w169,w3],[w13,w22,w0,w2,w16,w3],[w13,w22,w0,w2,w3,w25],[w13,w22,w0,w2,w3,w15],[w13,w252,w0,w2,w1,w17],[w13,w28,w183,w0,w2,w1],[w13,w28,w235,w0,w2,w1],[w13,w28,w0,w51,w2,w1],[w13,w28,w0,w2,w30,w1],[w13,w28,w0,w2,w62,w1],[w13,w28,w0,w2,w3,w84],[w13,w28,w23,w2,w3,w1],[w13,w28,w2,w179,w3,w1],[w13,w67,w125,w0,w2,w3],[w13,w67,w0,w9,w2,w17],[w13,w125,w0,w2,w3,w21],[w13,w253,w0,w9,w2,w1],[w13,w119,w0,w2,w3,w1],[w13,w754,w0,w2,w3,w1],[w13,w19,w0,w9,w1,w17],[w13,w19,w0,w3,w21,w4],[w13,w0,w286,w2,w1,w17],[w13,w0,w9,w88,w1,w17],[w13,w0,w9,w2,w21,w17],[w13,w0,w9,w169,w1,w17],[w13,w0,w9,w16,w1,w17],[w13,w0,w9,w1,w15,w17],[w13,w0,w149,w2,w1,w17],[w13,w0,w178,w2,w1,w7],[w13,w0,w204,w2,w1,w17],[w13,w0,w31,w2,w1,w17],[w13,w0,w2,w288,w3,w1],[w13,w0,w2,w893,w3,w1],[w13,w0,w2,w44,w1,w17],[w13,w0,w2,w257,w3,w1],[w13,w0,w2,w289,w3,w1],[w13,w0,w2,w35,w1,w17],[w13,w0,w2,w3,w1,w222],[w13,w0,w2,w3,w1,w585],[w13,w0,w2,w3,w210,w4],[w13,w0,w2,w3,w21,w4],[w13,w0,w2,w3,w21,w70],[w13,w0,w2,w3,w21,w7],[w13,w0,w2,w3,w21,w226],[w13,w0,w2,w3,w224,w4],[w13,w0,w2,w335,w1,w7],[w13,w0,w2,w1,w21,w17],[w13,w0,w2,w21,w4,w17],[w13,w0,w2,w21,w17],[w13,w0,w16,w3,w21,w4],[w13,w23,w9,w3,w1,w4],[w13,w23,w2,w3,w1,w17],[w13,w9,w179,w3,w1,w4],[w13,w2,w179,w3,w1,w17],[w438,w28,w0,w2,w3,w1],[w161,w5,w14,w0,w2,w3],[w161,w22,w0,w2,w3],[w161,w0,w95,w3,w1],[w161,w0,w2,w3,w1,w10],[w161,w0,w2,w3,w1,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 370) (nx := s10_x_4) (decHints s10_P 402 [0x22dfa82df0bfcb1c,0xc222df022df063f3,0x15f0faf0bf0cb1,0xe0e2f05772df007f,0xf3a2dfe5f68c0fb1,0xb32df01fadc2df85,0x551df0222dfab0e0,0x8c0ecf2e32e003f,0xe016f12f04f5b1df,0xbe4f04f3cf3f16f4,0xb22df4b4ba8cf3f2,0x82f8cf61df980df5,0x8f5a1df46f003300,0xf0330f4f14f0330f,0x5f0035f0a3a0dfc2,0x981df082f0a46f1,0x24f79f03a0df22f3,0xf13f04b0026ffcf0,0xf90303b9f30a3013,0xc2f914f9015f00f4,0xaf0a2fd8f57f22f9,0x2df902df0802df0,0xfc02dfd8fb02df0a,0xcf0022f24f1af082,0xdf32f4b612df71fb,0x2f72fccf4b005c22,0xf4b01d0dfcc0df03,0x6f36f2e0f8f05d82,0xf0e8ffc0dfe8f002,0x15f032ff8fdcf032,0xcf32f0a0df0980df,0xf32f32f82f980dfe,0x181df13fa81df0cc,0xf32f09f36f71fd8f,0x980df09f32f0462d,0xd71df82fa00211df,0x5f00ecf0181df70,0xbcf4b082f7e082f,0xa81df2e009f0bcf0,0xf82f0e072fdcfe8f,0x5d77887a81dffc0d,0xcf7224ffcf4b4b5d,0x9f76f04a1df224bf,0xf8cfb1df9a1df8c3,0xdf091dfac1df691d,0xdf191dfbc1df690,0x66ffc1df86fa9f69,0xc9e1df366f56f07f,0xdf43454fe02df8c8,0xf4ce1dfbe1dfae1,0x356f0e81df690dfc,0x12df076fe9f9f1df,0xdf65fb12df491df8,0x222df67f691dfe12,0xdf8c20622df422df,0xf25f391df08c391,0xb91df491df8c25f7,0x2df262df66f891df,0x56f8c00e81df8c76,0xc791df0076f8ce2f,0x1dff92df08c28c28,0x891df8c8c0a2df79,0xf891df70f3e8c25f,0xf86f991dfdc2df86,0xdfad2dfb91df191d,0x40043c0fc91dfb91,7]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1:=[[w214,w302,w0,w2,w3,w1],[w214,w125,w0,w2,w3,w1],[w214,w0,w9,w2,w1,w17],[w214,w0,w2,w3,w21,w7],[w214,w0,w2,w1,w21,w17],[w162,w5,w14,w0,w2,w3],[w162,w22,w0,w2,w3],[w162,w173,w0,w2,w3,w1],[w162,w0,w2,w3,w1,w10],[w162,w0,w2,w3,w1,w50],[w201,w0,w2,w35,w1,w4],[w201,w23,w2,w3,w1,w4],[w345,w476,w0,w3,w1,w4],[w609,w0,w2,w3,w1,w4],[w611,w0,w2,w3,w1,w4],[w612,w0,w2,w3,w1,w4],[w615,w0,w2,w3,w1,w4],[w616,w0,w2,w3,w1,w7],[w619,w2,w3,w1,w211,w4],[w620,w0,w9,w3,w1,w4],[w56,w5,w0,w2,w71,w4],[w56,w5,w0,w2,w1,w74],[w56,w24,w0,w2,w1,w10],[w56,w24,w0,w2,w1,w4],[w56,w14,w0,w2,w3,w6],[w56,w22,w0,w2,w3,w6],[w56,w39,w0,w2,w1,w10],[w56,w104,w0,w2,w1,w4],[w56,w0,w31,w3,w1,w10],[w56,w0,w31,w3,w1,w6],[w56,w0,w379,w3,w1,w4],[w56,w0,w239,w3,w1,w4],[w56,w0,w2,w20,w1,w10],[w56,w0,w2,w26,w1,w4],[w56,w0,w2,w3,w18,w6],[w56,w0,w2,w3,w1,w10],[w56,w0,w2,w3,w1,w6],[w56,w0,w2,w3,w267,w4],[w56,w0,w2,w3,w33,w4],[w56,w0,w2,w1,w10,w17],[w56,w0,w2,w1,w263,w4],[w272,w0,w2,w291,w1,w4],[w272,w0,w2,w3,w1,w6],[w346,w8,w24,w0,w1,w4],[w346,w24,w0,w2,w1,w7],[w273,w24,w0,w2,w1,w4],[w273,w0,w2,w3,w1,w4],[w439,w0,w2,w1,w21,w4],[w227,w22,w0,w2,w3,w18],[w227,w22,w0,w2,w3,w6],[w227,w0,w2,w3,w1,w6],[w621,w282,w0,w3,w1,w4],[w440,w78,w0,w2,w3,w1],[w440,w78,w0,w2,w3,w4],[w622,w0,w2,w3,w1,w7],[w91,w24,w0,w2,w1,w10],[w91,w22,w0,w2,w3,w6],[w91,w0,w2,w3,w18,w6],[w91,w0,w2,w3,w1,w10],[w91,w0,w2,w3,w1,w6],[w91,w0,w2,w1,w10,w17],[w228,w22,w0,w2,w3,w18],[w228,w22,w0,w2,w3,w6],[w228,w0,w2,w3,w1,w6],[w628,w78,w0,w2,w3,w4],[w303,w0,w2,w3,w1,w6],[w304,w24,w0,w2,w1,w4],[w304,w0,w2,w3,w1,w4],[w634,w0,w2,w3,w1,w10],[w441,w5,w0,w2,w3,w10],[w441,w0,w2,w3,w1,w10],[w190,w14,w0,w2,w3,w4],[w190,w0,w2,w3,w18,w4],[w190,w0,w2,w3,w1,w10],[w190,w0,w2,w3,w1,w410],[w190,w0,w2,w3,w1,w298],[w190,w0,w2,w3,w1,w6],[w305,w24,w0,w2,w1,w4],[w305,w0,w2,w3,w1,w4],[w442,w22,w0,w2,w3,w4],[w442,w0,w2,w3,w1,w4],[w29,w5,w0,w2,w71,w4],[w29,w5,w0,w2,w1,w74],[w29,w24,w0,w2,w1,w10],[w29,w24,w0,w2,w1,w4],[w29,w14,w0,w38,w3,w4],[w29,w22,w0,w2,w3,w6],[w29,w39,w0,w2,w1,w6],[w29,w104,w0,w2,w1,w4],[w29,w19,w0,w3,w1,w10],[w29,w19,w0,w3,w1,w6],[w29,w195,w0,w3,w1,w4],[w29,w105,w2,w3,w1,w10],[w29,w105,w2,w3,w1,w6],[w29,w105,w38,w3,w1,w4],[w29,w0,w31,w3,w1,w10],[w29,w0,w31,w3,w1,w6],[w29,w0,w205,w3,w1,w4],[w29,w0,w2,w20,w1,w6],[w29,w0,w2,w121,w1,w4],[w29,w0,w2,w30,w1,w10],[w29,w0,w2,w30,w1,w6],[w29,w0,w2,w3,w18,w6],[w29,w0,w2,w3,w1,w10],[w29,w0,w2,w3,w1,w101],[w29,w0,w2,w3,w1,w164],[w29,w0,w2,w3,w1,w6],[w29,w0,w2,w3,w10,w21],[w29,w0,w2,w3,w21,w6],[w29,w0,w2,w18,w1,w17],[w29,w0,w2,w1,w10,w17],[w29,w0,w2,w1,w6,w17],[w29,w0,w38,w30,w1,w4],[w29,w0,w38,w3,w18,w4],[w29,w0,w38,w3,w1,w10],[w29,w0,w38,w3,w1,w174],[w29,w0,w38,w3,w1,w90],[w29,w0,w38,w3,w1,w6],[w29,w0,w38,w3,w21,w4],[w29,w0,w186,w3,w1,w4],[w29,w0,w16,w3,w1,w10],[w29,w0,w16,w3,w1,w6],[w29,w0,w16,w1,w4,w17],[w29,w79,w2,w3,w1,w10],[w29,w79,w2,w3,w1,w6],[w348,w364,w0,w3,w1,w4],[w348,w0,w2,w3,w1,w10],[w191,w0,w375,w2,w1,w4],[w191,w0,w178,w2,w1,w6],[w191,w0,w2,w20,w1,w4],[w191,w0,w2,w329,w1,w4],[w191,w0,w2,w3,w1,w6],[w191,w0,w2,w334,w1,w4],[w638,w8,w0,w3,w1,w4],[w215,w8,w24,w0,w1,w4],[w215,w24,w19,w0,w1,w4],[w215,w24,w0,w2,w1,w70],[w215,w24,w0,w2,w1,w7],[w215,w24,w0,w16,w1,w4],[w215,w24,w0,w1,w15,w4],[w175,w8,w0,w3,w1,w10],[w175,w19,w0,w3,w1,w10],[w175,w0,w31,w3,w1,w10],[w175,w0,w2,w3,w1,w6],[w175,w0,w38,w3,w1,w10],[w175,w0,w38,w3,w1,w4],[w175,w0,w16,w3,w1,w10],[w175,w0,w3,w1,w10,w15],[w247,w24,w0,w2,w1,w4],[w247,w0,w2,w3,w1,w4],[w77,w8,w14,w0,w2,w1],[w77,w8,w27,w0,w1,w4],[w77,w8,w34,w0,w1,w4],[w77,w8,w0,w2,w1,w7],[w77,w8,w0,w16,w1,w4],[w77,w8,w0,w1,w4,w45],[w77,w40,w2,w3,w1,w4],[w77,w40,w2,w1,w65,w4],[w77,w40,w2,w1,w4],[w77,w0,w2,w30,w1,w4],[w77,w0,w2,w1,w60,w4],[w77,w0,w2,w1,w4,w72],[w77,w0,w2,w1,w7],[w77,w23,w2,w3,w1,w4],[w77,w23,w2,w1,w65,w4],[w77,w23,w2,w1,w4],[w443,w0,w2,w3,w1,w4],[w349,w0,w2,w3,w1,w10],[w349,w0,w2,w3,w1,w4],[w216,w22,w0,w2,w3,w18],[w216,w22,w0,w2,w3,w6],[w216,w22,w0,w16,w3,w4],[w216,w0,w2,w3,w1,w6],[w8,w642,w0,w3,w1,w4],[w8,w5,w0,w51,w1,w4],[w8,w218,w0,w3,w1,w4],[w8,w24,w28,w0,w2,w1],[w8,w24,w27,w0,w1,w4],[w8,w24,w40,w2,w1,w4],[w8,w24,w0,w9,w1,w4],[w8,w24,w0,w2,w1,w10],[w8,w24,w0,w2,w1,w17],[w8,w24,w23,w2,w1,w4],[w8,w14,w34,w40,w3,w4],[w8,w14,w34,w0,w12,w3],[w8,w14,w34,w0,w3,w65],[w8,w14,w92,w0,w3,w4],[w8,w14,w0,w94,w3,w4],[w8,w14,w64,w3,w4],[w8,w22,w0,w2,w3,w18],[w8,w22,w0,w2,w3,w6],[w8,w22,w0,w16,w3,w4],[w8,w103,w0,w2,w3,w1],[w8,w78,w0,w2,w3,w4],[w8,w230,w0,w3,w1,w4],[w8,w28,w64,w3,w1,w4],[w8,w232,w0,w2,w1,w4],[w8,w46,w0,w2,w3,w1],[w8,w27,w0,w26,w1,w4],[w8,w27,w0,w3,w1,w10],[w8,w27,w0,w3,w1,w6],[w8,w363,w0,w3,w1,w4],[w8,w34,w0,w1,w165,w4],[w8,w92,w495,w3,w1,w4],[w8,w483,w0,w3,w1,w4],[w8,w119,w0,w3,w1,w4],[w8,w19,w0,w3,w1,w10],[w8,w19,w0,w3,w1,w6],[w8,w195,w0,w3,w1,w4],[w8,w40,w94,w3,w1,w4],[w8,w40,w2,w3,w1,w10],[w8,w40,w2,w3,w1,w6],[w8,w40,w97,w3,w1,w4],[w8,w40,w3,w1,w4,w160],[w8,w0,w51,w12,w1,w4],[w8,w0,w185,w12,w3,w4],[w8,w0,w237,w3,w1,w4],[w8,w0,w512,w3,w1,w4],[w8,w0,w9,w121,w1,w4],[w8,w0,w9,w3,w1,w10],[w8,w0,w9,w3,w1,w6],[w8,w0,w9,w18,w1,w17],[w8,w0,w94,w30,w1,w4],[w8,w0,w94,w83,w1,w4],[w8,w0,w517,w3,w1,w4],[w8,w0,w31,w3,w1,w10],[w8,w0,w31,w3,w1,w6],[w8,w0,w2,w30,w1,w10],[w8,w0,w2,w3,w18,w50],[w8,w0,w2,w3,w18,w6],[w8,w0,w2,w3,w1,w10],[w8,w0,w2,w3,w1,w6],[w8,w0,w2,w83,w1,w10],[w8,w0,w2,w1,w10,w17],[w8,w0,w38,w3,w1,w10],[w8,w0,w38,w3,w1,w6],[w8,w0,w903,w3,w1,w4],[w8,w0,w44,w30,w1,w4],[w8,w0,w44,w83,w1,w4],[w8,w0,w44,w1,w4,w17],[w8,w0,w257,w3,w1,w4],[w8,w0,w908,w3,w1,w4],[w8,w0,w186,w3,w1,w4],[w8,w0,w387,w3,w1,w4],[w8,w0,w289,w3,w1,w4],[w8,w0,w207,w3,w1,w4],[w8,w0,w16,w3,w1,w10],[w8,w0,w16,w3,w1,w6],[w8,w0,w16,w1,w165,w4],[w8,w0,w940,w3,w1,w4],[w8,w0,w30,w97,w1,w4],[w8,w0,w12,w3,w132,w4],[w8,w0,w12,w3,w1,w160],[w8,w0,w12,w3,w1,w70],[w8,w0,w12,w3,w1,w108],[w8,w0,w390,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 370) (nx := s10_x_4) (decHints s10_P 574 [0xfa1f400438c7a1df,0xd0cd62432df0412d,0x1df29f03a19f03ad,0x77fdf1df55f403ed,0x2df072df0329f3af,0xe7fc62df372dfd6,0x7f42b72dfcafc1f4,0xdf0074fe2f2bf8cf,0x301f3003aa19fd92,0xa6f96f0d2f03045f,0x5f03a1df27f44f00,0x4f332df0e2f0d9f5,0xe1dfad1df3e1df3,0xf0f1dfef1df460df,0x92df572df1a2df37,0xe82dfcb672df4bf4,0x82df6b772df3a2df,0xf1dfb92dfbaf5bff,0x4f0308f1df8a1df7,0xf744fb0034fb6f03,0xd6f03d82df04092d,0x33bbb0df9404c6f0,0xdf033bcb0df973f0,0xb80df4e1dfd2f1b1,0xc011df036d91e1df,0x6f5f1dfa8fff1df8,0xf91b1df3af8c4af1,0xfcbcb1b1df033bac,0xf32df6b6be32df87,0x1c042dfe5f8d32df,0xf652df152dfe42df,0x7fb7ff42dffb452d,0xdf952dfc7f052dfa,0xfe7f83f0e42df852,0xf7cd62dfaaf0f42d,0x2f172df272df052d,0xbb2df00b72dfdafe,0xf0082df083f152df,0x80df08ff72df182d,0x74fc1fcb1c592dfa,0xf72dfd62dfa7f18f,0xdfe7f452dffb2df0,0x2df2bf8c6bfb0692,0x2df0692df082df65,0xdf0182dfaafb7f1c,0xdf28f35f792dff92,0xfd92df8c992df2a0,0xa2dfe90df73fe92d,0x7e0df9a2dff01df6,0x2df8a2df93f072df,0x52df6a2df172df85,0x6d0dfaa2df272df9,0xc7f7a2df6bf372df,0xdf562faa2dfe90df,0xf1b2dfcbfa2dfea2,0x2b2df6b7b2df5b2d,0xf3b2df6b2df8b2df,0xfb2dfbb2dfcb9b2d,0xf532df18f1c2df6b,0x19e0c1f0cb1c411d,0xfd1df306d02b1df3,0xc0e0cb0049fab030,0xb1df06b1df035c48,0x1f7b1dfab1df59f6,0xb1df9b1dfcb1dfa0,0xdb1dfeb1df7b1df8,0xbaa2001f03fab0df,0x1df4bab0df4ba4b4,0x221e0aa20ab1dfdb,0x1f4b4b01f7a01f4b,0xeb1df4b0e01f4ba0,0xe6f0e6ffb1df059f,0x1dfd9fda0df002df,0xb3d27fa8f102df1c,0x451df89f1111f6bf,0xf9d0df8d1df96f01,0xfd2f0305e1df9301,0xd0df7e1dfb80dfc9,0x6f69f17f6d2c1df3,0x357b1df5c1df17ff,0x5c1df369f8d5538d,0x2df3f6f38d1138d,0xf02c1dfe9fda0df2,0xdf1af3d27f0a8ff9,0xe02df379f035f4d0,0xfab212dfb8f54d4f,0x3f422dfca0df612d,0x91faa0dfe12df06,0x32df732df87c1e0f,0x87fab26fab8899f1,0x351df1c8f33ab89f,0xf7af1c442df542df,0x842dfa42dffb642d,0x1151df2297fb42df,0xb007c2df06c2dfbd,0x79f262df7bf038fa,0xe0df542df442dfbd,0xac2df08d0df83f09,0xbc2df311df0642df,0xf0cb1c3cc8fa80df,0xfc1f7af8bf6bfbc1,0x7e0df3bf02a0df9b,0xa2dfbdbd6d0df93f,0xfea2df562fd3f98d,0xf36b5b2dfcb33f51,0xbd0b2df5e0d]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2:=[[w8,w0,w391,w3,w1,w4],[w8,w0,w293,w3,w1,w4],[w8,w0,w221,w3,w1,w4],[w8,w0,w97,w83,w1,w4],[w8,w0,w392,w3,w1,w4],[w8,w0,w3,w259,w1,w45],[w8,w0,w3,w546,w1,w4],[w8,w0,w3,w396,w1,w4],[w8,w0,w3,w260,w1,w4],[w8,w0,w3,w261,w1,w4],[w8,w0,w3,w1,w10,w297],[w8,w0,w3,w1,w10,w45],[w8,w0,w3,w1,w262,w4],[w8,w0,w3,w1,w65,w160],[w8,w0,w3,w1,w408,w4],[w8,w0,w3,w1,w223,w4],[w8,w0,w3,w1,w588,w4],[w8,w0,w1,w165,w4,w45],[w8,w23,w2,w3,w1,w10],[w8,w23,w2,w3,w1,w6],[w8,w255,w3,w1,w4],[w8,w64,w30,w3,w1,w4],[w8,w64,w12,w3,w1,w4],[w8,w64,w3,w83,w1,w4],[w8,w64,w3,w1,w65,w4],[w444,w0,w12,w3,w1,w4],[w445,w78,w0,w2,w3,w1],[w445,w78,w0,w2,w3,w4],[w61,w5,w0,w3,w1,w6],[w61,w5,w0,w3,w15,w4],[w61,w659,w0,w3,w1,w4],[w61,w810,w0,w3,w1,w4],[w61,w0,w2,w3,w1,w6],[w61,w0,w44,w3,w1,w4],[w61,w0,w62,w3,w1,w4],[w61,w0,w35,w3,w1,w4],[w61,w0,w3,w1,w408,w4],[w61,w0,w3,w1,w6],[w61,w0,w3,w15,w4,w7],[w350,w40,w2,w3,w1,w4],[w350,w23,w2,w3,w1,w4],[w643,w0,w2,w3,w1,w7],[w217,w28,w0,w2,w3,w1],[w217,w40,w2,w3,w1,w4],[w217,w0,w9,w3,w1,w4],[w217,w0,w2,w3,w1,w17],[w446,w5,w0,w2,w3,w10],[w446,w0,w2,w3,w1,w10],[w192,w0,w2,w3,w1,w10],[w192,w0,w2,w3,w1,w407],[w192,w0,w2,w3,w1,w299],[w192,w0,w2,w3,w1,w6],[w192,w0,w2,w1,w4,w17],[w646,w0,w2,w3,w1,w4],[w447,w24,w0,w2,w1,w4],[w447,w0,w2,w3,w1,w4],[w351,w0,w2,w3,w1,w10],[w351,w0,w2,w3,w1,w4],[w306,w22,w0,w2,w3,w4],[w306,w0,w2,w3,w1,w4],[w648,w0,w95,w3,w1,w4],[w37,w5,w0,w9,w3,w4],[w37,w5,w0,w2,w3,w10],[w37,w5,w0,w2,w3,w6],[w37,w5,w0,w2,w4,w17],[w37,w22,w0,w2,w3,w4],[w37,w67,w0,w9,w3,w4],[w37,w0,w9,w20,w3,w4],[w37,w0,w9,w3,w21,w4],[w37,w0,w9,w3,w4,w7],[w37,w0,w9,w1,w4,w17],[w37,w0,w197,w3,w1,w4],[w37,w0,w87,w3,w1,w4],[w37,w0,w95,w3,w1,w4],[w37,w0,w2,w12,w3,w7],[w37,w0,w2,w42,w3,w4],[w37,w0,w2,w26,w3,w4],[w37,w0,w2,w3,w1,w10],[w37,w0,w2,w3,w1,w407],[w37,w0,w2,w3,w1,w299],[w37,w0,w2,w3,w1,w6],[w37,w0,w2,w3,w50,w4],[w37,w0,w2,w3,w33,w4],[w37,w0,w2,w3,w4,w6],[w37,w0,w2,w3,w4,w66],[w37,w0,w2,w3,w6],[w275,w5,w0,w2,w3,w4],[w275,w0,w9,w3,w1,w4],[w275,w0,w2,w3,w4,w7],[w80,w0,w51,w2,w1,w4],[w80,w0,w115,w3,w1,w4],[w80,w0,w2,w30,w1,w4],[w80,w0,w2,w62,w1,w4],[w80,w0,w2,w3,w1,w199],[w80,w0,w2,w3,w1,w212],[w80,w0,w2,w3,w1,w90],[w80,w0,w116,w3,w1,w4],[w80,w79,w2,w3,w1,w4],[w80,w23,w2,w3,w1,w4],[w80,w64,w2,w3,w1,w4],[w650,w0,w2,w3,w1,w4],[w193,w0,w2,w170,w1,w4],[w193,w0,w2,w3,w1,w10],[w193,w0,w2,w3,w1,w4],[w193,w0,w2,w3,w1,w199],[w193,w0,w2,w3,w1,w6],[w651,w0,w2,w3,w1,w4],[w248,w0,w2,w3,w1,w10],[w248,w0,w2,w3,w1,w6],[w652,w0,w2,w3,w1,w4],[w202,w457,w0,w2,w3,w4],[w202,w0,w2,w3,w1,w10],[w202,w0,w2,w3,w1,w90],[w202,w0,w2,w3,w1,w6],[w202,w0,w2,w3,w268,w4],[w653,w0,w2,w3,w1,w4],[w5,w24,w0,w2,w1,w50],[w5,w24,w0,w2,w1,w6],[w5,w14,w0,w51,w2,w4],[w5,w14,w0,w115,w3,w4],[w5,w14,w0,w2,w30,w4],[w5,w14,w0,w2,w62,w4],[w5,w14,w0,w2,w35,w4],[w5,w14,w0,w2,w3,w199],[w5,w14,w0,w2,w3,w212],[w5,w14,w0,w2,w3,w90],[w5,w14,w0,w2,w3,w72],[w5,w14,w0,w2,w3,w166],[w5,w14,w0,w116,w3,w4],[w5,w14,w79,w2,w3,w4],[w5,w14,w23,w2,w3,w4],[w5,w14,w64,w2,w3,w4],[w5,w250,w0,w2,w3,w4],[w5,w250,w0,w2,w3,w199],[w5,w450,w0,w2,w3,w4],[w5,w307,w0,w2,w3,w4],[w5,w307,w0,w2,w3,w212],[w5,w102,w0,w2,w3,w10],[w5,w102,w0,w2,w3,w6],[w5,w176,w0,w2,w3,w4],[w5,w176,w0,w2,w3,w90],[w5,w118,w0,w2,w3,w10],[w5,w118,w0,w2,w3,w6],[w5,w103,w0,w2,w1],[w5,w58,w27,w0,w1,w4],[w5,w462,w0,w2,w1,w4],[w5,w463,w0,w2,w1,w4],[w5,w104,w0,w2,w541,w1],[w5,w104,w0,w2,w1,w10],[w5,w104,w0,w2,w1,w6],[w5,w104,w0,w2,w1,w243],[w5,w183,w0,w2,w1,w4],[w5,w183,w0,w2,w1,w6],[w5,w362,w0,w2,w1,w6],[w5,w67,w0,w2,w3,w10],[w5,w67,w0,w2,w3,w6],[w5,w19,w0,w30,w1,w4],[w5,w19,w0,w3,w21,w4],[w5,w367,w2,w3,w1,w6],[w5,w235,w0,w2,w1,w6],[w5,w370,w0,w2,w1,w6],[w5,w40,w2,w30,w1,w4],[w5,w40,w2,w83,w1,w4],[w5,w105,w31,w3,w1,w4],[w5,w105,w2,w30,w1,w4],[w5,w105,w2,w3,w1,w174],[w5,w105,w2,w3,w1,w90],[w5,w105,w2,w3,w21,w4],[w5,w0,w184,w2,w3,w10],[w5,w0,w184,w2,w3,w6],[w5,w0,w51,w2,w18,w4],[w5,w0,w51,w2,w1,w10],[w5,w0,w51,w2,w1,w6],[w5,w0,w256,w2,w1,w4],[w5,w0,w149,w2,w1,w6],[w5,w0,w178,w2,w1,w6],[w5,w0,w31,w2,w71,w4],[w5,w0,w31,w2,w1,w74],[w5,w0,w31,w30,w1,w4],[w5,w0,w31,w35,w1,w4],[w5,w0,w31,w3,w21,w4],[w5,w0,w205,w3,w1,w4],[w5,w0,w115,w3,w18,w4],[w5,w0,w115,w3,w1,w10],[w5,w0,w115,w3,w1,w6],[w5,w0,w115,w1,w4,w17],[w5,w0,w2,w38,w71,w4],[w5,w0,w2,w38,w1,w74],[w5,w0,w2,w107,w3,w10],[w5,w0,w2,w107,w3,w6],[w5,w0,w2,w82,w3,w10],[w5,w0,w2,w82,w3,w6],[w5,w0,w2,w386,w3,w4],[w5,w0,w2,w20,w1,w174],[w5,w0,w2,w20,w1,w584],[w5,w0,w2,w20,w60,w4],[w5,w0,w2,w20,w21,w4],[w5,w0,w2,w20,w33,w4],[w5,w0,w2,w329,w1,w4],[w5,w0,w2,w30,w18,w4],[w5,w0,w2,w30,w1,w10],[w5,w0,w2,w30,w1,w174],[w5,w0,w2,w30,w1,w4],[w5,w0,w2,w30,w1,w90],[w5,w0,w2,w30,w1,w6],[w5,w0,w2,w30,w21,w4],[w5,w0,w2,w62,w18,w4],[w5,w0,w2,w62,w1,w10],[w5,w0,w2,w62,w1,w6],[w5,w0,w2,w291,w1,w4],[w5,w0,w2,w35,w18,w4],[w5,w0,w2,w35,w1,w10],[w5,w0,w2,w35,w1,w6],[w5,w0,w2,w35,w21,w4],[w5,w0,w2,w26,w1,w10],[w5,w0,w2,w26,w1,w4],[w5,w0,w2,w26,w1,w6],[w5,w0,w2,w26,w33,w4],[w5,w0,w2,w170,w1,w4],[w5,w0,w2,w3,w18,w199],[w5,w0,w2,w3,w18,w212],[w5,w0,w2,w3,w18,w90],[w5,w0,w2,w3,w1007,w6],[w5,w0,w2,w3,w132,w10],[w5,w0,w2,w3,w132,w6],[w5,w0,w2,w3,w180,w10],[w5,w0,w2,w3,w180,w6],[w5,w0,w2,w3,w181,w10],[w5,w0,w2,w3,w181,w6],[w5,w0,w2,w3,w1,w337],[w5,w0,w2,w3,w1,w101],[w5,w0,w2,w3,w1,w265],[w5,w0,w2,w3,w1,w266],[w5,w0,w2,w3,w1,w164],[w5,w0,w2,w3,w1,w298],[w5,w0,w2,w3,w1,w90],[w5,w0,w2,w3,w1,w299],[w5,w0,w2,w3,w569,w4],[w5,w0,w2,w3,w84,w10],[w5,w0,w2,w3,w84,w4],[w5,w0,w2,w3,w84,w6],[w5,w0,w2,w3,w404,w4],[w5,w0,w2,w3,w10,w60],[w5,w0,w2,w3,w10,w85],[w5,w0,w2,w3,w10,w21],[w5,w0,w2,w3,w10,w224],[w5,w0,w2,w3,w1029,w4],[w5,w0,w2,w3,w60,w6],[w5,w0,w2,w3,w174,w21],[w5,w0,w2,w3,w576,w4],[w5,w0,w2,w3,w85,w6],[w5,w0,w2,w3,w210,w4],[w5,w0,w2,w3,w21,w90],[w5,w0,w2,w3,w21,w6],[w5,w0,w2,w3,w1070,w4],[w5,w0,w2,w3,w33,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 370) (nx := s10_x_4) (decHints s10_P 419 [0x1fa42df8af842df2,0x197f8b1dfb42df09,0xdf8bfcbd42df0e1f,0x7b887b81f886bac2,0xd69fe70df884d2df,0xf99f4d2df81ff6fb,0x1df005c1df519b1d,0xf339c1df9c1df49c,0x24b24b4b20e0661d,0xc1dfa9f6b1dfa9f3,0xc292df1cc1f05c0b,0x290b82dffb0fb41,0xc1df0470dc1df003,0x7f00d1df0256f42e,0x807f04709c8ffb00,0x266f713f0ddf41df,0xf051df07ffc1df0e,0xfbc8ffbfb1c1cd1,0x1dfc8ffb0c8ffb0e,0xfbc8ffb3c392dfec,0xd1df3c0d1dfc8ffb,0xf4c1f2672df64f22,0x6a82df1bf882df75,0x5ab95fa3f4bfe5f,0x402a82df00550bf4,0xe0882df025af01bf,0x4343433b33f4f737,0xf714f011df734343,0x3443403322f7c2,0xf02b003430040343,0xf13b9f5e0802df35,0xe34af0377f02a,0x2df0f22df0e03033,0x2df042df87f300f2,0x200342df0142dff3,0x42df7c7af2642df2,0x2df152df22e42dff,0x952df252dfb1f285,0xb7f2c7f252dfb1f2,0xdfa64f3ab73652df,0xf962df0562df0c52,0x2dfaafc62df83f9a,0x2df7572df072df37,0x972df9baf672df77,0xf0e0331a0dfa72df,0xdf083f93fa0dafca,0xc1f2c1f0c1f026a2,0xf182df2e90dfc1f0,0x5f00b60df1c7082d,0x2dfe2f05c3bf7f07,0xa1f00bf1e0eaf0c6,0x7a2df000e400a070,0x6b6b00b72dfd62df,0xe7f8a2df00cbcb00,0xcaf5c300404046e0,0xf08c0e08c08c0fb0,0x41dffb0492df6e0d,0x2df0592df9a2df0a,0xdafaaf6bf8c22aa,0]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_3:=[[w5,w0,w2,w3,w268,w4],[w5,w0,w2,w334,w1,w4],[w5,w0,w2,w400,w1,w4],[w5,w0,w2,w18,w25,w17],[w5,w0,w2,w71,w10],[w5,w0,w2,w71,w6],[w5,w0,w2,w1,w10,w263],[w5,w0,w2,w1,w10,w66],[w5,w0,w2,w1,w405],[w5,w0,w2,w1,w263,w6],[w5,w0,w2,w1,w241,w4],[w5,w0,w2,w1,w242,w4],[w5,w0,w2,w1,w339,w4],[w5,w0,w2,w1,w580,w4],[w5,w0,w2,w1,w583,w4],[w5,w0,w2,w1,w1054,w4],[w5,w0,w2,w1,w243],[w5,w0,w116,w3,w18,w4],[w5,w0,w116,w3,w1,w10],[w5,w0,w116,w3,w1,w6],[w5,w0,w116,w1,w4,w17],[w5,w0,w38,w30,w1,w4],[w5,w0,w38,w3,w21,w4],[w5,w0,w258,w3,w1,w4],[w5,w0,w16,w30,w1,w4],[w5,w0,w16,w3,w21,w4],[w5,w0,w3,w1,w172,w6],[w5,w79,w2,w30,w1,w4],[w5,w79,w2,w3,w18,w4],[w5,w79,w2,w3,w1,w10],[w5,w79,w2,w3,w1,w174],[w5,w79,w2,w3,w1,w90],[w5,w79,w2,w3,w1,w6],[w5,w79,w2,w3,w21,w4],[w5,w79,w2,w1,w4,w17],[w5,w23,w9,w3,w1,w4],[w5,w23,w2,w30,w1,w4],[w5,w23,w2,w3,w18,w4],[w5,w23,w2,w3,w1,w10],[w5,w23,w2,w3,w1,w6],[w5,w23,w2,w83,w1,w4],[w5,w23,w2,w1,w4,w17],[w5,w64,w2,w3,w1,w10],[w5,w64,w2,w3,w1,w6],[w5,w2,w187,w3,w1,w6],[w5,w2,w206,w3,w1,w6],[w5,w2,w3,w1,w171,w6],[w352,w0,w2,w3,w132,w4],[w352,w0,w2,w3,w84,w4],[w353,w0,w2,w3,w1,w10],[w353,w0,w2,w3,w1,w593],[w354,w0,w2,w3,w1,w10],[w354,w0,w2,w3,w1,w1090],[w249,w0,w2,w96,w1,w4],[w249,w0,w2,w3,w1,w10],[w249,w0,w2,w3,w1,w300],[w249,w0,w2,w295,w1,w4],[w218,w0,w2,w3,w1,w10],[w218,w0,w2,w3,w1,w4],[w218,w0,w2,w3,w1,w6],[w218,w0,w3,w1,w15,w4],[w654,w0,w2,w3,w1,w4],[w355,w24,w0,w2,w1,w7],[w355,w78,w0,w2,w3,w1],[w355,w0,w2,w3,w1,w7],[w24,w22,w0,w2],[w24,w22,w0,w2,w1],[w24,w28,w19,w0,w2,w1],[w24,w28,w0,w2,w16,w1],[w24,w28,w0,w2,w1,w25],[w24,w28,w0,w2,w1,w15],[w24,w27,w0,w2,w1,w7],[w24,w81,w0,w2,w1,w7],[w24,w19,w0,w9,w1,w4],[w24,w19,w0,w2,w1,w10],[w24,w19,w0,w2,w1,w17],[w24,w0,w106,w2,w1,w10],[w24,w0,w51,w2,w1,w4],[w24,w0,w9,w2,w1,w70],[w24,w0,w9,w2,w1,w7],[w24,w0,w9,w16,w1,w4],[w24,w0,w9,w1,w15,w4],[w24,w0,w31,w2,w1,w10],[w24,w0,w31,w2,w1,w4],[w24,w0,w55,w2,w1,w4],[w24,w0,w55,w2,w1,w7],[w24,w0,w2,w38,w1,w10],[w24,w0,w2,w38,w1,w4],[w24,w0,w2,w44,w1,w4],[w24,w0,w2,w16,w1,w10],[w24,w0,w2,w16,w1,w17],[w24,w0,w2,w30,w1,w4],[w24,w0,w2,w62,w1,w4],[w24,w0,w2,w35,w1,w4],[w24,w0,w2,w26,w1,w7],[w24,w0,w2,w1,w10,w25],[w24,w0,w2,w1,w10,w15],[w24,w0,w2,w1,w50],[w24,w0,w2,w1,w60,w4],[w24,w0,w2,w1,w25,w17],[w24,w0,w2,w1,w21,w4],[w24,w0,w2,w1,w15,w17],[w24,w0,w2,w1,w6],[w24,w0,w2,w1,w213],[w24,w0,w2,w1,w225],[w24,w0,w2,w1,w70],[w24,w23,w2,w3,w1,w4],[w24,w23,w2,w1,w4],[w655,w0,w2,w3,w1,w7],[w657,w0,w9,w3,w1,w4],[w658,w0,w2,w3,w1,w4],[w449,w0,w2,w3,w33,w4],[w356,w123,w0,w2,w3,w4],[w356,w0,w2,w3,w33,w4],[w219,w0,w2,w26,w1,w4],[w14,w78,w0,w2,w3,w15],[w14,w308,w0,w2,w3,w1],[w14,w231,w0,w2,w3,w1],[w14,w315,w0,w2,w3,w4],[w14,w254,w0,w2,w3,w4],[w14,w195,w0,w2,w3,w4],[w14,w40,w2,w3,w1,w65],[w14,w40,w2,w3,w1,w72],[w14,w0,w51,w2,w12,w1],[w14,w0,w185,w2,w12,w3],[w14,w0,w237,w2,w3,w4],[w14,w0,w9,w3,w53,w4],[w14,w0,w2,w38,w3,w6],[w14,w0,w2,w44,w20,w4],[w14,w0,w2,w30,w12,w1],[w14,w0,w2,w330,w3,w4],[w14,w0,w2,w62,w12,w1],[w14,w0,w2,w12,w3,w53],[w14,w0,w2,w292,w3,w1],[w14,w0,w2,w332,w3,w1],[w14,w0,w2,w188,w3,w1],[w14,w0,w2,w42,w3,w15],[w14,w0,w2,w293,w3,w1],[w14,w0,w2,w3,w198,w1],[w14,w0,w2,w3,w398,w4],[w14,w0,w2,w3,w260,w1],[w14,w0,w2,w3,w15,w6],[w14,w23,w9,w3,w1,w4],[w14,w23,w2,w20,w3,w4],[w14,w23,w2,w12,w3,w1],[w14,w23,w2,w3,w1,w65],[w14,w23,w2,w3,w1,w72],[w14,w23,w2,w3,w4,w7],[w14,w220,w2,w20,w3,w4],[w14,w64,w2,w12,w3,w1],[w250,w0,w2,w12,w3,w1],[w307,w0,w2,w12,w3,w1],[w102,w0,w2,w12,w3,w7],[w102,w0,w2,w42,w3,w4],[w102,w0,w2,w26,w3,w4],[w102,w0,w2,w3,w1,w10],[w102,w0,w2,w3,w50,w4],[w102,w0,w2,w3,w33,w4],[w102,w0,w2,w3,w6],[w661,w0,w2,w3,w4],[w176,w0,w9,w3,w15,w4],[w176,w0,w2,w35,w3,w4],[w176,w0,w2,w12,w3,w1],[w176,w0,w2,w3,w21,w4],[w118,w0,w2,w12,w3,w7],[w118,w0,w2,w42,w3,w4],[w118,w0,w2,w26,w3,w4],[w118,w0,w2,w3,w1,w10],[w118,w0,w2,w3,w50,w4],[w118,w0,w2,w3,w33,w4],[w22,w194,w0,w2,w3,w4],[w22,w194,w0,w2,w3,w6],[w22,w81,w0,w2,w3,w4],[w22,w19,w0,w2,w3,w18],[w22,w19,w0,w2,w3,w6],[w22,w759,w2,w3,w4],[w22,w234,w0,w2,w3,w6],[w22,w0,w106,w2,w3,w6],[w22,w0,w31,w2,w3,w6],[w22,w0,w151,w2,w3,w6],[w22,w0,w2,w38,w3,w6],[w22,w0,w2,w16,w3,w18],[w22,w0,w2,w16,w3,w6],[w22,w0,w2,w35,w1,w4],[w22,w0,w2,w35,w4],[w22,w0,w2,w26,w4],[w22,w0,w2,w3,w18,w25],[w22,w0,w2,w3,w18,w15],[w22,w0,w2,w3,w53,w4],[w22,w0,w2,w3,w25,w6],[w22,w0,w2,w3,w15,w6],[w22,w0,w2,w3,w199],[w22,w0,w2,w3,w212],[w22,w0,w2,w3,w90],[w22,w0,w2,w3,w72],[w22,w0,w2,w3,w166],[w22,w236,w2,w3,w1,w4],[w22,w236,w2,w3,w4],[w22,w23,w2,w3,w1,w4],[w22,w23,w2,w3,w4],[w22,w64,w2,w3,w4],[w103,w19,w0,w2,w3,w1],[w103,w0,w9,w2,w1],[w103,w0,w2,w16,w3,w1],[w103,w0,w2,w3,w1,w25],[w103,w0,w2,w3,w1,w15],[w78,w27,w0,w2,w3,w1],[w78,w81,w0,w2,w3,w1],[w78,w81,w0,w2,w3,w4],[w78,w19,w0,w2,w3,w4],[w78,w196,w0,w2,w3,w4],[w78,w0,w203,w2,w3,w4],[w78,w0,w9,w2,w3,w1],[w78,w0,w88,w2,w3,w4],[w78,w0,w55,w2,w3,w1],[w78,w0,w55,w2,w3,w4],[w78,w0,w2,w169,w3,w4],[w78,w0,w2,w16,w3,w4],[w78,w0,w2,w26,w3,w1],[w78,w0,w2,w3,w25,w4],[w78,w0,w2,w3,w15,w4],[w663,w46,w0,w2,w3,w1],[w664,w0,w2,w3,w1,w7],[w452,w92,w0,w3,w1,w4],[w453,w104,w0,w2,w1,w4],[w666,w0,w12,w3,w1,w4],[w668,w46,w0,w2,w3,w1],[w251,w467,w0,w3,w1,w4],[w251,w27,w0,w26,w1,w4],[w251,w81,w0,w3,w1,w4],[w680,w0,w2,w26,w1,w4],[w681,w46,w0,w2,w3,w1],[w252,w361,w0,w3,w1,w4],[w252,w0,w2,w3,w1,w6],[w252,w0,w169,w3,w1,w4],[w93,w123,w0,w3,w15,w4],[w93,w46,w0,w2,w3,w1],[w93,w0,w2,w3,w1,w6],[w93,w0,w30,w12,w1,w4],[w93,w0,w35,w3,w1,w4],[w93,w0,w3,w15,w33,w4],[w93,w0,w1,w15,w4,w17],[w682,w0,w2,w3,w1,w7],[w357,w0,w2,w3,w1,w7],[w358,w104,w0,w2,w1,w4],[w58,w27,w0,w12,w1,w4],[w58,w0,w2,w3,w1,w10],[w58,w0,w2,w3,w1,w6],[w58,w0,w44,w3,w1,w4],[w58,w0,w97,w3,w1,w4],[w683,w0,w163,w3,w1,w4],[w686,w0,w2,w3,w1,w4],[w687,w0,w2,w3,w1,w4],[w688,w0,w2,w3,w1,w4],[w230,w0,w9,w3,w1,w4],[w230,w0,w2,w1,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_3 : LevelN true s10_T 5 s10_d_5_3 := levelStep_fast (nl := 370) (nx := s10_x_4) (decHints s10_P 418 [0xf511df511dfb9f00,0xdf73f030019f972d,0xf611df1e032e0962,0x30029fa72df611d,0xdfe92dfa03bf0a30,0xb92df0a92df0992,0x1df1e09af1b1df0e,0xf7e0df1c71a2dff0,0xbf4bf6d0dffb3a2d,0x2df62f7b6bf93f95,0xb2dfea2df1b2df2b,0x8b2dffa2df70f5,0x85f85f708fbb2df2,0x1c2df2a3fa3ffb1c,0x2df27c2df38f928f,0xdc2df76cfbc2dfac,0xdf0ab399bf8bf95f,0xdfee042e04008d2,0xf31c1df38a1df3ea,0xf5d1dfea0df33a1d,0x1df35e04d1dfea0d,0xdf7d1df33ea0df6d,0x6fcd1df0c6f032c1,0xd6f06d0bd1df300b,0x1df300364f04d1df,0xdfdc1df00301309d,0x3c1f05d1df0dd1,0x4e034f0e0300375f,0xf06b1df036d1df03,0x9003300338e07d1d,0x300330033003301f,0xdf01f5e1df95f823,0x1f2b1df8d1df7e1,0xe31e01e9c9f7e1df,0x3d8f1ab1df17f220,0xdf7439e1df8c2e37,0xf6f1259f2724f6c2,0x730e4004be1df1e3,0xf20e90df305f71f4,0xdf04ee1df00300bc,0xf44d1df06f1dffe1,0x47ff3f3772e3de1d,0x2f3ec1df5d1dfa8f,0x2f44f55f76f44fe,0xff61df1f1df9a0df,0x4f7d1dfca1df6d1d,0x8f1df0400bc1df4,0x4a1f0e0d9f55f0,0x7341e34a004a0047,0x1df002df5c2df47a,0xf1e7002df102df09,0x9f191df202dfdc2d,0x37371e31e7202dff,0xfa2f5e057f3b02df,0xf0af35fc02df0057,0xfb9f30902dfa2f79,0x4f54f4040a02df0a,0x2df033e0df840b4d,0x2df4d90dfaa0df83,0x2df0303bacf90093,0x2afc1fcb1d2df201,0x5d1f206b2d2df]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_4:=[[w456,w0,w9,w3,w1,w4],[w39,w0,w31,w2,w1,w6],[w39,w0,w2,w38,w1,w10],[w123,w0,w9,w3,w15,w4],[w123,w0,w2,w35,w3,w4],[w123,w0,w2,w3,w240,w4],[w123,w0,w2,w3,w21,w4],[w308,w0,w2,w3,w1,w7],[w231,w0,w9,w3,w1,w4],[w231,w0,w2,w3,w1,w7],[w231,w0,w2,w1,w4,w17],[w28,w92,w0,w3,w1,w4],[w28,w254,w0,w2,w3,w1],[w28,w0,w51,w2,w18,w1],[w28,w0,w2,w30,w18,w1],[w28,w0,w2,w62,w18,w1],[w28,w0,w2,w3,w18,w53],[w28,w0,w2,w3,w1,w264],[w28,w0,w2,w3,w1,w211],[w28,w0,w2,w3,w1,w590],[w28,w0,w16,w30,w1,w4],[w28,w23,w2,w3,w18,w1],[w458,w0,w2,w26,w1,w4],[w458,w0,w2,w3,w1,w6],[w173,w0,w238,w2,w1,w4],[w173,w0,w2,w42,w1,w7],[w700,w0,w2,w3,w1,w4],[w459,w0,w2,w26,w1,w4],[w459,w0,w2,w1,w4],[w701,w0,w2,w12,w3,w1],[w702,w0,w2,w3,w1,w4],[w460,w0,w2,w42,w1,w4],[w460,w0,w2,w3,w1,w66],[w232,w19,w0,w2,w1,w4],[w232,w0,w2,w16,w1,w4],[w232,w0,w2,w1,w25,w4],[w232,w0,w2,w1,w15,w4],[w46,w81,w0,w2,w3,w1],[w46,w19,w0,w2,w3,w1],[w46,w196,w0,w2,w3,w1],[w46,w0,w203,w2,w3,w1],[w46,w0,w841,w2,w3,w1],[w46,w0,w861,w2,w3,w1],[w46,w0,w88,w2,w3,w1],[w46,w0,w55,w2,w3,w1],[w46,w0,w2,w169,w3,w1],[w46,w0,w2,w894,w3,w1],[w46,w0,w2,w16,w3,w1],[w46,w0,w2,w26,w3,w1],[w46,w0,w2,w3,w336,w1],[w46,w0,w2,w3,w208,w1],[w46,w0,w2,w3,w1,w25],[w46,w0,w2,w3,w1,w15],[w46,w0,w2,w3,w1,w33],[w46,w0,w2,w3,w1,w75],[w46,w0,w2,w3,w1,w45],[w46,w0,w2,w3,w1,w7],[w46,w0,w2,w3,w1,w341],[w46,w0,w2,w3,w1,w245],[w706,w0,w2,w3,w1,w7],[w461,w0,w2,w3,w1,w7],[w465,w0,w16,w3,w1,w4],[w104,w0,w511,w2,w1,w4],[w104,w0,w31,w2,w1,w4],[w104,w0,w2,w38,w1,w4],[w104,w0,w2,w895,w1,w4],[w104,w0,w2,w541,w1],[w104,w0,w2,w1,w10],[w104,w0,w2,w1,w6],[w104,w0,w2,w1,w243],[w177,w23,w2,w3,w1,w4],[w177,w220,w2,w3,w1,w4],[w714,w0,w2,w3,w1,w4],[w715,w0,w2,w3,w1,w4],[w723,w151,w2,w3,w1,w6],[w280,w67,w0,w3,w1,w4],[w280,w0,w3,w1,w4,w70],[w361,w0,w2,w3,w1,w6],[w27,w40,w3,w1,w65,w4],[w27,w0,w31,w3,w1,w10],[w27,w0,w31,w3,w1,w6],[w27,w0,w151,w3,w1,w6],[w27,w0,w55,w26,w1,w4],[w27,w0,w2,w20,w1,w10],[w27,w0,w2,w20,w33,w4],[w27,w0,w2,w26,w1,w4],[w27,w0,w291,w1,w133,w4],[w27,w0,w3,w198,w1,w4],[w27,w0,w3,w1,w240,w4],[w309,w0,w2,w26,w1,w4],[w309,w0,w3,w1,w15,w4],[w183,w0,w2,w12,w1,w4],[w183,w0,w2,w42,w1,w4],[w183,w0,w2,w3,w1,w6],[w183,w0,w16,w3,w1,w4],[w363,w92,w0,w3,w1,w4],[w471,w0,w2,w3,w1,w6],[w732,w0,w2,w3,w1,w4],[w472,w0,w3,w1,w15,w4],[w63,w0,w2,w221,w1,w4],[w63,w0,w2,w26,w1,w4],[w63,w0,w2,w3,w1,w10],[w63,w0,w2,w3,w1,w6],[w473,w40,w3,w1,w4],[w34,w40,w3,w83,w1,w4],[w34,w40,w3,w1,w65,w4],[w34,w0,w2,w26,w32,w4],[w34,w0,w2,w3,w33,w4],[w364,w0,w2,w3,w1,w10],[w475,w0,w3,w1,w50,w4],[w167,w0,w9,w3,w1,w244],[w194,w0,w9,w3,w1,w6],[w194,w0,w31,w3,w1,w6],[w194,w0,w2,w3,w18,w6],[w194,w0,w2,w3,w1,w10],[w194,w0,w2,w3,w1,w6],[w741,w0,w2,w3,w1,w6],[w477,w0,w2,w3,w71,w4],[w310,w0,w26,w1,w4],[w81,w0,w376,w3,w1,w4],[w81,w0,w381,w3,w1,w4],[w81,w0,w2,w3,w1,w6],[w81,w0,w2,w3,w1,w74],[w81,w0,w170,w3,w1,w4],[w81,w0,w170,w1,w4],[w81,w0,w3,w21,w4,w7],[w311,w0,w12,w3,w1,w7],[w311,w0,w26,w3,w1,w4],[w478,w0,w26,w1,w4],[w479,w0,w55,w3,w1,w4],[w479,w0,w3,w1,w4],[w480,w0,w95,w3,w1,w4],[w480,w0,w2,w3,w1,w4],[w282,w0,w3,w1,w1032,w4],[w481,w0,w2,w3,w1,w4],[w744,w92,w0,w3,w1,w4],[w92,w495,w3,w1,w4],[w92,w40,w3,w1,w4],[w92,w0,w512,w3,w1,w4],[w92,w0,w874,w3,w1,w4],[w92,w0,w30,w3,w1,w4],[w92,w0,w12,w3,w1,w4],[w92,w0,w3,w83,w1,w4],[w92,w0,w3,w974,w1,w4],[w92,w0,w3,w1,w65,w4],[w745,w0,w2,w3,w1,w4],[w283,w0,w2,w3,w1,w10],[w283,w0,w2,w3,w1,w6],[w284,w0,w375,w2,w1,w4],[w284,w0,w2,w20,w1,w4],[w284,w0,w2,w3,w1,w6],[w746,w0,w2,w3,w1,w4],[w482,w0,w2,w12,w3,w1],[w67,w253,w0,w2,w1,w4],[w67,w0,w9,w2,w3,w6],[w67,w0,w9,w3,w182,w4],[w67,w0,w2,w12,w3,w7],[w67,w0,w2,w26,w3,w4],[w67,w0,w2,w3,w222,w4],[w67,w0,w2,w3,w33,w4],[w67,w0,w2,w3,w6],[w314,w799,w9,w3,w1,w4],[w314,w0,w3,w1,w21,w4],[w484,w0,w9,w3,w1,w4],[w484,w0,w168,w3,w1,w4],[w125,w0,w2,w3,w1,w244],[w485,w0,w2,w3,w1,w6],[w253,w0,w9,w2,w18,w1],[w253,w0,w2,w1,w4,w70],[w119,w0,w2,w12,w3,w1],[w119,w0,w2,w3,w18,w1],[w119,w0,w2,w3,w1,w4],[w119,w0,w2,w1,w4,w17],[w119,w0,w3,w1,w15,w4],[w755,w0,w2,w3,w1,w4],[w486,w0,w12,w3,w1,w4],[w756,w0,w2,w3,w1,w4],[w315,w0,w857,w2,w3,w1],[w315,w0,w2,w3,w1,w594],[w19,w0,w9,w121,w1,w4],[w19,w0,w9,w3,w1,w10],[w19,w0,w9,w3,w1,w6],[w19,w0,w9,w18,w1,w17],[w19,w0,w204,w3,w1,w4],[w19,w0,w151,w3,w1,w6],[w19,w0,w2,w3,w18,w6],[w19,w0,w2,w3,w1,w10],[w19,w0,w2,w3,w1,w6],[w19,w0,w2,w1,w10,w17],[w19,w0,w20,w3,w21,w4],[w19,w0,w30,w12,w1,w4],[w19,w0,w3,w1,w223,w4],[w19,w0,w3,w21,w4,w7],[w19,w0,w1,w21,w4,w17],[w758,w0,w2,w3,w1,w4],[w254,w0,w9,w3,w1,w4],[w254,w0,w2,w3,w1,w17],[w761,w0,w2,w3,w1,w4],[w195,w0,w9,w3,w1,w4],[w195,w0,w2,w3,w18,w4],[w195,w0,w2,w3,w1,w10],[w195,w0,w2,w3,w1,w6],[w487,w0,w2,w3,w1,w6],[w488,w0,w2,w3,w1,w6],[w490,w0,w2,w3,w1,w10],[w234,w0,w2,w3,w18,w6],[w234,w0,w2,w3,w1,w10],[w234,w0,w2,w3,w1,w6],[w367,w2,w3,w1,w6],[w196,w0,w2,w3,w1,w6],[w781,w0,w2,w3,w1,w4],[w782,w0,w2,w3,w1,w4],[w369,w0,w2,w3,w1,w10],[w369,w0,w2,w3,w1,w6],[w494,w2,w3,w1,w21,w4],[w500,w0,w42,w3,w1,w4],[w501,w0,w2,w26,w1,w4],[w235,w0,w2,w42,w1,w4],[w235,w0,w2,w3,w1,w6],[w812,w0,w2,w3,w1,w4],[w86,w0,w2,w26,w1,w4],[w818,w0,w2,w3,w1,w4],[w40,w2,w328,w3,w1,w4],[w40,w2,w30,w12,w1,w4],[w40,w2,w388,w3,w1,w4],[w40,w2,w12,w83,w1,w4],[w40,w2,w188,w3,w1,w4],[w40,w2,w3,w259,w1,w4],[w40,w2,w3,w198,w1,w4],[w40,w2,w3,w1,w65,w7],[w40,w2,w3,w1,w211,w4],[w40,w2,w3,w1,w72,w7],[w40,w2,w1,w65,w165,w4],[w40,w2,w1,w165,w4],[w40,w3,w83,w1,w4,w45],[w40,w3,w1,w65,w4,w45],[w40,w3,w1,w409,w4],[w823,w0,w2,w3,w1,w6],[w0,w505,w2,w3,w1,w6],[w0,w203,w2,w3,w1,w6],[w0,w507,w290,w3,w1,w4],[w0,w830,w2,w3,w1,w4],[w0,w832,w2,w3,w1,w4],[w0,w106,w2,w3,w18,w6],[w0,w106,w2,w3,w1,w10],[w0,w106,w2,w3,w1,w6],[w0,w106,w2,w1,w10,w17],[w0,w184,w2,w12,w3,w7],[w0,w184,w2,w26,w3,w4],[w0,w184,w2,w3,w33,w4],[w0,w184,w2,w3,w6],[w0,w840,w2,w3,w1,w6],[w0,w321,w2,w12,w3,w1],[w0,w844,w2,w3,w1,w4],[w0,w845,w2,w3,w1,w4],[w0,w51,w2,w12,w1,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_4 : LevelN true s10_T 5 s10_d_5_4 := levelStep_fast (nl := 370) (nx := s10_x_4) (decHints s10_P 313 [0xf64f8c3a72df9af2,0x75f96fc1f792dfc6,0xb2dffaf96fc6fb6f,0x40462df8d1df95f9,0x65f04040ca0df040,0x712dfa12df0b12df,0x22df460df00b12df,0x2df08c812df063f5,0xc1dfab812df63f62,0xdfabbe1dfab067ff,0xdf0122df912dfd12,0xf0b922df063f0be1,0x561dfab039aff52d,0x303861dfab0e0300,0xf52df012df761df,0x1df85fb461df3003,0x2df5ccf8a31df0b3,0xcafc1f2e0f00ea76,0xc3e0df80b02022af,0x2df442df81f88007,0xfb42df97f4d2df54,0xf30f4e0df17f132d,0x62df30232df6411d,0x62df02bf0662df05,0x2df0e0aa362df007,0xf0e0912df72f4446,0xfbd3e83e0df8d71d,0x732df11bd032df6a,0xdf0631df0e0cb1df,0x330fab931df8c391,0x3c0a0dfdd833001e,0xd1df32f0e0e4f8c0,0x136f32ff90df32f9,0xb0cb1e03ab402104,0x7fd7f162dff32df6,0xfc52df064f0440b5,0xfe52df0b0ab2df70,0xf25fec0dfd52dfe8,0xcb7042dfe5fce1d,0xe0fb242dfca2df6b,0xdf01e4336b342df0,0x84b1e24b280e0242,0xb6db1df288af822,0xe0df4baad42df228,0xd42dfaa132df3ea5,0xa42df8af842df0ea,0x60fab008822d42df,0xfe0f001e3e0ffb33,0x65f4460df0e0]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_5:=[[w0,w51,w2,w42,w1,w4],[w0,w51,w2,w26,w1,w4],[w0,w51,w2,w3,w1,w10],[w0,w51,w2,w3,w1,w410],[w0,w51,w2,w3,w1,w298],[w0,w51,w2,w3,w1,w6],[w0,w51,w2,w1,w10],[w0,w51,w2,w1,w10,w4],[w0,w51,w2,w1,w50,w4],[w0,w51,w2,w1,w111,w4],[w0,w51,w2,w1,w33,w4],[w0,w185,w2,w3,w111,w4],[w0,w185,w2,w3,w33,w4],[w0,w850,w2,w3,w1,w4],[w0,w853,w2,w3,w1,w4],[w0,w373,w2,w3,w1,w4],[w0,w373,w2,w3,w1,w6],[w0,w855,w2,w3,w1,w4],[w0,w256,w9,w1,w4],[w0,w256,w2,w12,w1,w4],[w0,w237,w9,w3,w1,w4],[w0,w237,w2,w3,w18,w4],[w0,w858,w2,w3,w1,w4],[w0,w510,w2,w3,w21,w4],[w0,w286,w2,w3,w1,w6],[w0,w286,w3,w402,w1,w4],[w0,w322,w3,w566,w1,w4],[w0,w9,w862,w3,w1,w4],[w0,w9,w31,w3,w1,w10],[w0,w9,w31,w3,w1,w6],[w0,w9,w151,w3,w1,w6],[w0,w9,w2,w20,w1,w6],[w0,w9,w2,w3,w21,w6],[w0,w9,w38,w3,w1,w10],[w0,w9,w38,w3,w1,w6],[w0,w9,w186,w3,w1,w4],[w0,w9,w538,w3,w1,w4],[w0,w9,w207,w3,w1,w4],[w0,w9,w16,w121,w1,w4],[w0,w9,w16,w3,w1,w10],[w0,w9,w16,w3,w1,w6],[w0,w9,w16,w18,w1,w17],[w0,w9,w121,w1,w15,w4],[w0,w9,w3,w198,w1,w4],[w0,w9,w3,w398,w1,w4],[w0,w9,w3,w260,w1,w4],[w0,w9,w3,w18,w53,w4],[w0,w9,w3,w403,w15,w4],[w0,w9,w3,w1,w10,w15],[w0,w9,w3,w1,w264,w4],[w0,w9,w3,w1,w211,w4],[w0,w9,w3,w1,w15,w6],[w0,w9,w3,w1,w1079,w4],[w0,w9,w3,w182,w21,w4],[w0,w9,w3,w15,w33,w4],[w0,w9,w18,w1,w15,w17],[w0,w9,w1,w241,w4],[w0,w9,w1,w53,w4,w17],[w0,w238,w2,w26,w1,w4],[w0,w238,w2,w1,w4,w66],[w0,w513,w169,w3,w1,w4],[w0,w149,w2,w42,w1,w4],[w0,w149,w2,w3,w1,w6],[w0,w149,w2,w394,w1,w4],[w0,w149,w2,w1,w4,w6],[w0,w149,w2,w1,w6],[w0,w178,w2,w1,w6],[w0,w204,w2,w3,w1,w4],[w0,w204,w2,w1,w4,w17],[w0,w204,w16,w3,w1,w4],[w0,w514,w3,w208,w1,w4],[w0,w168,w3,w15,w4,w7],[w0,w515,w2,w3,w1,w300],[w0,w516,w2,w3,w1,w6],[w0,w863,w2,w3,w1,w4],[w0,w94,w2,w26,w1,w4],[w0,w94,w2,w3,w1,w10],[w0,w94,w2,w3,w1,w6],[w0,w94,w2,w3,w33,w4],[w0,w36,w3,w15,w33,w4],[w0,w378,w2,w3,w1,w10],[w0,w378,w3,w1,w416,w4],[w0,w31,w205,w3,w1,w4],[w0,w31,w151,w3,w1,w6],[w0,w31,w2,w20,w1,w6],[w0,w31,w2,w121,w1,w4],[w0,w31,w2,w3,w18,w6],[w0,w31,w2,w3,w1,w10],[w0,w31,w2,w3,w1,w6],[w0,w31,w2,w18,w1,w17],[w0,w31,w2,w1,w10,w17],[w0,w31,w2,w1,w6,w17],[w0,w31,w35,w3,w1,w4],[w0,w31,w3,w1,w10,w15],[w0,w31,w3,w1,w10,w297],[w0,w31,w3,w1,w15,w6],[w0,w31,w1,w15,w4,w17],[w0,w379,w2,w3,w1,w6],[w0,w873,w2,w3,w1,w4],[w0,w205,w3,w1,w4],[w0,w520,w3,w1,w50,w4],[w0,w115,w3,w1,w10],[w0,w115,w3,w1,w10,w4],[w0,w115,w3,w1,w4,w6],[w0,w115,w3,w1,w6],[w0,w287,w3,w208,w1,w4],[w0,w287,w3,w1,w589,w4],[w0,w287,w3,w15,w33,w4],[w0,w151,w2,w3,w18,w6],[w0,w151,w2,w3,w1,w10],[w0,w151,w2,w3,w1,w6],[w0,w151,w38,w3,w1,w4],[w0,w151,w38,w3,w1,w6],[w0,w151,w16,w3,w1,w6],[w0,w88,w2,w3,w1,w10],[w0,w88,w2,w3,w1,w6],[w0,w88,w44,w3,w1,w4],[w0,w88,w97,w3,w1,w4],[w0,w879,w2,w3,w1,w6],[w0,w521,w2,w3,w1,w6],[w0,w380,w3,w89,w1,w4],[w0,w95,w522,w3,w1,w4],[w0,w55,w2,w3,w1,w10],[w0,w55,w2,w3,w1,w6],[w0,w55,w35,w3,w1,w4],[w0,w55,w12,w3,w1,w45],[w0,w55,w12,w3,w1,w245],[w0,w55,w97,w3,w1,w4],[w0,w55,w545,w3,w1,w4],[w0,w55,w3,w21,w4,w7],[w0,w239,w2,w3,w1,w10],[w0,w239,w2,w3,w1,w6],[w0,w324,w12,w3,w1,w7],[w0,w324,w26,w3,w1,w4],[w0,w2,w881,w3,w1,w4],[w0,w2,w382,w26,w1,w4],[w0,w2,w382,w3,w1,w6],[w0,w2,w522,w3,w1,w4],[w0,w2,w169,w3,w1,w6],[w0,w2,w523,w3,w1,w4],[w0,w2,w523,w3,w33,w4],[w0,w2,w325,w3,w1,w10],[w0,w2,w325,w3,w1,w6],[w0,w2,w384,w3,w1,w6],[w0,w2,w884,w3,w1,w4],[w0,w2,w38,w20,w1,w10],[w0,w2,w38,w26,w1,w4],[w0,w2,w38,w3,w18,w6],[w0,w2,w38,w3,w1,w10],[w0,w2,w38,w3,w1,w6],[w0,w2,w38,w3,w267,w4],[w0,w2,w38,w3,w33,w4],[w0,w2,w38,w1,w10,w17],[w0,w2,w38,w1,w263,w4],[w0,w2,w524,w12,w3,w1],[w0,w2,w892,w3,w1,w6],[w0,w2,w288,w3,w18,w1],[w0,w2,w906,w3,w1,w4],[w0,w2,w907,w3,w1,w4],[w0,w2,w44,w121,w1,w4],[w0,w2,w44,w26,w1,w4],[w0,w2,w44,w3,w1,w10],[w0,w2,w44,w3,w1,w407],[w0,w2,w44,w3,w1,w299],[w0,w2,w44,w3,w1,w6],[w0,w2,w44,w18,w1,w17],[w0,w2,w44,w71,w4],[w0,w2,w44,w1,w4,w74],[w0,w2,w44,w1,w4,w66],[w0,w2,w44,w1,w74],[w0,w2,w257,w3,w18,w1],[w0,w2,w82,w12,w3,w7],[w0,w2,w82,w26,w3,w4],[w0,w2,w82,w3,w50,w4],[w0,w2,w82,w3,w33,w4],[w0,w2,w82,w3,w6],[w0,w2,w386,w12,w3,w1],[w0,w2,w919,w3,w1,w4],[w0,w2,w186,w3,w1,w10],[w0,w2,w186,w3,w1,w6],[w0,w2,w186,w1,w4,w17],[w0,w2,w920,w3,w1,w4],[w0,w2,w924,w3,w1,w4],[w0,w2,w537,w3,w1,w4],[w0,w2,w537,w3,w1,w6],[w0,w2,w926,w3,w1,w4],[w0,w2,w289,w3,w18,w1],[w0,w2,w207,w12,w3,w1],[w0,w2,w927,w3,w1,w4],[w0,w2,w16,w3,w18,w6],[w0,w2,w16,w3,w1,w10],[w0,w2,w16,w3,w1,w6],[w0,w2,w16,w1,w10,w17],[w0,w2,w929,w3,w1,w4],[w0,w2,w540,w3,w268,w4],[w0,w2,w20,w12,w60,w4],[w0,w2,w20,w3,w268,w4],[w0,w2,w121,w35,w1,w4],[w0,w2,w121,w1,w21,w4],[w0,w2,w939,w3,w1,w4],[w0,w2,w30,w12,w1,w4],[w0,w2,w30,w12,w1,w7],[w0,w2,w30,w188,w1,w4],[w0,w2,w30,w42,w1,w4],[w0,w2,w30,w26,w1,w4],[w0,w2,w30,w3,w1,w10],[w0,w2,w30,w3,w1,w6],[w0,w2,w30,w1,w10],[w0,w2,w30,w1,w10,w4],[w0,w2,w30,w1,w50,w4],[w0,w2,w30,w1,w111,w4],[w0,w2,w30,w1,w33,w4],[w0,w2,w944,w3,w1,w4],[w0,w2,w62,w12,w1,w7],[w0,w2,w62,w42,w1,w4],[w0,w2,w62,w26,w1,w4],[w0,w2,w62,w3,w1,w10],[w0,w2,w62,w3,w1,w6],[w0,w2,w62,w1,w10],[w0,w2,w62,w1,w10,w4],[w0,w2,w62,w1,w50,w4],[w0,w2,w62,w1,w111,w4],[w0,w2,w62,w1,w33,w4],[w0,w2,w331,w35,w1,w17],[w0,w2,w331,w3,w1,w301],[w0,w2,w947,w3,w1,w4],[w0,w2,w35,w42,w1,w4],[w0,w2,w35,w3,w1,w10],[w0,w2,w35,w3,w1,w174],[w0,w2,w35,w3,w1,w90],[w0,w2,w35,w3,w1,w6],[w0,w2,w35,w3,w413,w4],[w0,w2,w35,w3,w33,w4],[w0,w2,w35,w18,w1,w17],[w0,w2,w35,w1,w209,w4],[w0,w2,w35,w1,w4,w6],[w0,w2,w35,w1,w6],[w0,w2,w12,w170,w1,w4],[w0,w2,w12,w170,w1,w7],[w0,w2,w12,w294,w1,w7],[w0,w2,w12,w3,w180,w7],[w0,w2,w12,w3,w181,w7],[w0,w2,w12,w3,w1,w404],[w0,w2,w12,w3,w1,w90],[w0,w2,w12,w3,w1,w244],[w0,w2,w12,w3,w1,w595],[w0,w2,w12,w3,w1,w596],[w0,w2,w12,w3,w1,w597],[w0,w2,w12,w3,w1,w300],[w0,w2,w12,w3,w1,w108],[w0,w2,w12,w3,w1,w599],[w0,w2,w12,w3,w1,w600],[w0,w2,w12,w3,w1,w301],[w0,w2,w12,w3,w1,w420],[w0,w2,w12,w3,w1,w226],[w0,w2,w12,w3,w84,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_5 : LevelN true s10_T 5 s10_d_5_5 := levelStep_fast (nl := 370) (nx := s10_x_4) (decHints s10_P 255 [0xdff51df1c91f1c21,0x64f389f91fd6fc92,0xdf4212e0dfe51df3,0xf00531df7a0e7de1,0x1e52dfd90dfad52d,0x2dfc51df08c6bfb0,0xd2dfaaf00832df93,0xdf56bf3dafe2f305,0xdf181df4b2df2fa2,0xeb0dfa2f0d1df8b2,0xfb0dfd7f7ab2df8,0x3262df3018162df,0xd7faa001ea0afa9f,0x8c762df0362df1e0,0xe0f3cee1df662df0,0xf662dfa32df862df,0xdf30eb0df1e0fe1d,0x8d0df532df300b32,0xc62df962df802df0,0xaf9ad1dfbaf472df,0xf1df572df7572dfb,0xca80dfabf432df00,0x9d2df3cf22df0cb1,0xb1c36b6d0dfe5f6b,0xf6bfb6bfbf22df0c,0xdf00d12dfdcf922d,0xdf972df1a0df0762,0x9799902df5042bd1,0x30fabcd1df979976,0x260f936bcb5001e3,0xf0dd1dfec1df0fb4,0xf25005af07f32d1d,0xf87f5b2df200e12d,0x4033c1f3ad2f992d,0x5f334fb92df4067f,0xdf1f1dfc22df8c37,0xe1dfe2f0200b6b22,0xa02df6b1df8c8c29,0xeafe0f3c3bf7f44f,0x2df022df55ff7f8c,0xf512df0ab3abab12,0x222df822df722d]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_6:=[[w0,w2,w12,w3,w85,w7],[w0,w2,w12,w3,w21,w7],[w0,w2,w12,w1,w241,w4],[w0,w2,w12,w1,w339,w4],[w0,w2,w292,w3,w1,w7],[w0,w2,w332,w3,w1,w7],[w0,w2,w951,w3,w1,w4],[w0,w2,w188,w3,w1,w4],[w0,w2,w188,w3,w1,w90],[w0,w2,w188,w3,w1,w7],[w0,w2,w188,w83,w1,w4],[w0,w2,w389,w3,w1,w4],[w0,w2,w389,w3,w1,w72],[w0,w2,w389,w3,w1,w7],[w0,w2,w952,w3,w1,w4],[w0,w2,w42,w26,w1,w4],[w0,w2,w42,w26,w1,w7],[w0,w2,w42,w3,w1,w199],[w0,w2,w42,w3,w1,w212],[w0,w2,w42,w3,w1,w90],[w0,w2,w42,w3,w1,w213],[w0,w2,w42,w3,w1,w225],[w0,w2,w42,w3,w1,w70],[w0,w2,w42,w3,w84,w4],[w0,w2,w42,w3,w85,w4],[w0,w2,w42,w3,w21,w4],[w0,w2,w96,w26,w1,w4],[w0,w2,w96,w3,w1,w6],[w0,w2,w96,w71,w4],[w0,w2,w96,w1,w74],[w0,w2,w543,w3,w1,w6],[w0,w2,w293,w3,w1,w7],[w0,w2,w163,w26,w1,w4],[w0,w2,w163,w3,w1,w6],[w0,w2,w163,w71,w4],[w0,w2,w163,w1,w74],[w0,w2,w954,w3,w1,w6],[w0,w2,w955,w3,w1,w4],[w0,w2,w221,w3,w1,w4],[w0,w2,w221,w117,w1,w4],[w0,w2,w97,w3,w1,w90],[w0,w2,w97,w3,w1,w6],[w0,w2,w97,w3,w1,w244],[w0,w2,w956,w3,w1,w6],[w0,w2,w957,w3,w1,w4],[w0,w2,w958,w3,w1,w4],[w0,w2,w26,w170,w1,w4],[w0,w2,w26,w3,w132,w4],[w0,w2,w26,w3,w180,w4],[w0,w2,w26,w3,w181,w4],[w0,w2,w26,w3,w1,w6],[w0,w2,w26,w3,w84,w4],[w0,w2,w26,w3,w85,w4],[w0,w2,w26,w3,w21,w4],[w0,w2,w26,w1,w60,w4],[w0,w2,w26,w15,w32,w4],[w0,w2,w959,w3,w1,w4],[w0,w2,w170,w1,w33,w4],[w0,w2,w960,w3,w1,w4],[w0,w2,w294,w1,w33,w4],[w0,w2,w961,w3,w1,w4],[w0,w2,w3,w964,w1,w4],[w0,w2,w3,w259,w1,w72],[w0,w2,w3,w198,w1,w4],[w0,w2,w3,w198,w1,w7],[w0,w2,w3,w98,w53],[w0,w2,w3,w98,w53,w4],[w0,w2,w3,w98,w15,w7],[w0,w2,w3,w333,w89,w4],[w0,w2,w3,w333,w15,w4],[w0,w2,w3,w548,w33,w4],[w0,w2,w3,w260,w1,w7],[w0,w2,w3,w976,w1,w4],[w0,w2,w3,w977,w1,w4],[w0,w2,w3,w556,w33,w4],[w0,w2,w3,w100,w1,w10],[w0,w2,w3,w100,w1,w6],[w0,w2,w3,w560,w1,w6],[w0,w2,w3,w992,w1,w4],[w0,w2,w3,w562,w33,w4],[w0,w2,w3,w994,w1,w4],[w0,w2,w3,w89,w1,w10],[w0,w2,w3,w89,w1,w6],[w0,w2,w3,w563,w1,w108],[w0,w2,w3,w261,w1,w4],[w0,w2,w3,w401,w1,w7],[w0,w2,w3,w1000,w1,w4],[w0,w2,w3,w1001,w1,w4],[w0,w2,w3,w402,w1,w6],[w0,w2,w3,w1005,w1,w4],[w0,w2,w3,w18,w53,w17],[w0,w2,w3,w18,w25,w6],[w0,w2,w3,w18,w15,w6],[w0,w2,w3,w132,w50,w4],[w0,w2,w3,w132,w33,w4],[w0,w2,w3,w132,w6],[w0,w2,w3,w180,w50,w4],[w0,w2,w3,w180,w33,w4],[w0,w2,w3,w180,w6],[w0,w2,w3,w403,w21,w4],[w0,w2,w3,w181,w50,w4],[w0,w2,w3,w181,w33,w4],[w0,w2,w3,w181,w6],[w0,w2,w3,w1,w84,w10],[w0,w2,w3,w1,w1013,w4],[w0,w2,w3,w1,w10,w570],[w0,w2,w3,w1,w10,w571],[w0,w2,w3,w1,w10,w572],[w0,w2,w3,w1,w10,w262],[w0,w2,w3,w1,w10,w60],[w0,w2,w3,w1,w10,w101],[w0,w2,w3,w1,w10,w53],[w0,w2,w3,w1,w10,w575],[w0,w2,w3,w1,w10,w85],[w0,w2,w3,w1,w10,w265],[w0,w2,w3,w1,w10,w25],[w0,w2,w3,w1,w10,w581],[w0,w2,w3,w1,w10,w21],[w0,w2,w3,w1,w10,w224],[w0,w2,w3,w1,w10,w15],[w0,w2,w3,w1,w10,w164],[w0,w2,w3,w1,w10,w1052],[w0,w2,w3,w1,w10,w416],[w0,w2,w3,w1,w10,w199],[w0,w2,w3,w1,w10,w212],[w0,w2,w3,w1,w10,w90],[w0,w2,w3,w1,w10,w72],[w0,w2,w3,w1,w10,w160],[w0,w2,w3,w1,w10,w166],[w0,w2,w3,w1,w10,w189],[w0,w2,w3,w1,w10,w417],[w0,w2,w3,w1,w10,w108],[w0,w2,w3,w1,w10,w418],[w0,w2,w3,w1,w10,w419],[w0,w2,w3,w1,w337],[w0,w2,w3,w1,w337,w6],[w0,w2,w3,w1,w1017,w4],[w0,w2,w3,w1,w570,w4],[w0,w2,w3,w1,w1018,w4],[w0,w2,w3,w1,w1019,w4],[w0,w2,w3,w1,w571,w4],[w0,w2,w3,w1,w1020,w4],[w0,w2,w3,w1,w406,w6],[w0,w2,w3,w1,w1021,w4],[w0,w2,w3,w1,w572,w4],[w0,w2,w3,w1,w262,w6],[w0,w2,w3,w1,w50,w72],[w0,w2,w3,w1,w50,w166],[w0,w2,w3,w1,w1023,w4],[w0,w2,w3,w1,w60,w6],[w0,w2,w3,w1,w574,w6],[w0,w2,w3,w1,w182,w6],[w0,w2,w3,w1,w1031,w6],[w0,w2,w3,w1,w101],[w0,w2,w3,w1,w101,w4],[w0,w2,w3,w1,w101,w6],[w0,w2,w3,w1,w264,w17],[w0,w2,w3,w1,w53,w410],[w0,w2,w3,w1,w53,w298],[w0,w2,w3,w1,w53,w6],[w0,w2,w3,w1,w575,w4],[w0,w2,w3,w1,w1037,w4],[w0,w2,w3,w1,w85,w6],[w0,w2,w3,w1,w338,w6],[w0,w2,w3,w1,w1040,w6],[w0,w2,w3,w1,w265],[w0,w2,w3,w1,w265,w4],[w0,w2,w3,w1,w579,w6],[w0,w2,w3,w1,w25,w6],[w0,w2,w3,w1,w266],[w0,w2,w3,w1,w266,w4],[w0,w2,w3,w1,w266,w6],[w0,w2,w3,w1,w411,w6],[w0,w2,w3,w1,w340,w226],[w0,w2,w3,w1,w210,w4],[w0,w2,w3,w1,w21,w6],[w0,w2,w3,w1,w414,w4],[w0,w2,w3,w1,w414,w6],[w0,w2,w3,w1,w211,w17],[w0,w2,w3,w1,w133,w6],[w0,w2,w3,w1,w296,w6],[w0,w2,w3,w1,w15,w6],[w0,w2,w3,w1,w164],[w0,w2,w3,w1,w164,w4],[w0,w2,w3,w1,w164,w6],[w0,w2,w3,w1,w297,w6],[w0,w2,w3,w1,w111,w160],[w0,w2,w3,w1,w111,w189],[w0,w2,w3,w1,w111,w108],[w0,w2,w3,w1,w1058,w4],[w0,w2,w3,w1,w1059,w4],[w0,w2,w3,w1,w1060,w4],[w0,w2,w3,w1,w1061,w4],[w0,w2,w3,w1,w1062,w4],[w0,w2,w3,w1,w1063,w4],[w0,w2,w3,w1,w1064,w4],[w0,w2,w3,w1,w1065,w4],[w0,w2,w3,w1,w1066,w4],[w0,w2,w3,w1,w1068,w4],[w0,w2,w3,w1,w1069,w4],[w0,w2,w3,w1,w1071,w4],[w0,w2,w3,w1,w33,w6],[w0,w2,w3,w1,w1072,w4],[w0,w2,w3,w1,w1074,w4],[w0,w2,w3,w1,w1076,w4],[w0,w2,w3,w1,w1080,w4],[w0,w2,w3,w1,w1081,w4],[w0,w2,w3,w1,w298],[w0,w2,w3,w1,w299],[w0,w2,w3,w1,w594],[w0,w2,w3,w84,w50,w4],[w0,w2,w3,w84,w33,w4],[w0,w2,w3,w84,w6],[w0,w2,w3,w209,w53,w4],[w0,w2,w3,w240,w33,w4],[w0,w2,w3,w222,w21,w4],[w0,w2,w3,w53,w111,w4],[w0,w2,w3,w53,w33,w4],[w0,w2,w3,w85,w33,w4],[w0,w2,w3,w85,w4,w6],[w0,w2,w3,w85,w4,w66],[w0,w2,w3,w85,w6],[w0,w2,w3,w340,w21,w7],[w0,w2,w3,w210,w21,w4],[w0,w2,w3,w21,w33,w4],[w0,w2,w3,w21,w4,w6],[w0,w2,w3,w21,w4,w66],[w0,w2,w3,w21,w4,w7],[w0,w2,w3,w21,w6],[w0,w2,w3,w224,w4,w7],[w0,w2,w3,w15,w267,w4],[w0,w2,w3,w15,w33,w4],[w0,w2,w18,w1,w21,w17],[w0,w2,w1,w240,w4,w17],[w0,w2,w1,w10,w25,w17],[w0,w2,w1,w10,w15,w17],[w0,w2,w1,w263,w6],[w0,w2,w1,w242,w4],[w0,w2,w1,w340,w21,w17],[w0,w2,w1,w165,w4,w72],[w0,w2,w53,w112,w4],[w0,w2,w21,w4,w17,w7],[w0,w2,w15,w112,w4,w7],[w0,w2,w15,w33,w4,w17],[w0,w2,w15,w32,w4,w66],[w0,w116,w3,w1,w10],[w0,w116,w3,w1,w10,w4],[w0,w116,w3,w1,w4,w6],[w0,w116,w3,w1,w6],[w0,w527,w3,w1,w15,w4],[w0,w530,w42,w3,w1,w4],[w0,w327,w3,w83,w1,w4],[w0,w327,w3,w1,w65,w4],[w0,w258,w3,w1,w4],[w0,w539,w3,w1,w296,w4],[w0,w16,w20,w3,w21,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_6 : LevelN true s10_T 5 s10_d_5_6 := levelStep_fast (nl := 370) (nx := s10_x_4) (decHints s10_P 343 [0xa1f0aa8c82f460df,0x1df2e040204b0240,0x328cfb4ae1df00ae,0xdf74ab33001e3003,0x3231df7330033031,0xf230f01e7033003,0xd7f60f0e2f01c1c6,0x7f8c9c1df6bb02df,0xfb60f00441e330ff,0x44330e0334433e0f,0xdfc1fcaf0eab51e0,0x1dfd6f00ed1dfd92,0xf472df075f34f00e,0x2f01e1df075f232d,0x1010030303d2f0d,0x1e0312e0142dfcb1,0xb1df0e0ab0040e04,0xf6b2df0fb6b27f05,0x92df3afb72dfd32d,0x5046fd92df4b1dfd,0x8c012fd92df5b1df,0x6f1df162df5f1df,0xdf0408f1df03041e,0x7a1dfcbfb437f460,0x8cdaf2f92df000b6,0xf0306bfb2300b63c,0xf03c00e9f262dfd9,0x20e32df7b2df0e2,0x230405074f4df1df,0x4334433e0ffb4420,0x1e070f8f0244001e,0x39fa6f460df492df,0xc020a2df1a1df70f,0x2df082f0ecf015f8,0x4f8c8ceaff32df8b,0xf8c0009f8c592df0,0xa92df0c02dffb1d,0x4ea9b2df3003e6f0,0xdf8caa691df792df,0xf0e08c82f01e75a1,0x1a2df5bf93e1df5b,0x51df6ef1df1a2df7,0xb2df57b57bca2dfc,0xf7b7b62f7b62f220,0xf33981df3b2df62,0x501df7]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_7:=[[w0,w16,w290,w3,w1,w4],[w0,w16,w30,w12,w1,w4],[w0,w16,w30,w1,w32,w4],[w0,w16,w3,w1,w241,w4],[w0,w16,w3,w1,w223,w4],[w0,w16,w3,w1,w224,w4],[w0,w16,w3,w1,w296,w4],[w0,w16,w3,w21,w4,w7],[w0,w16,w1,w21,w4,w17],[w0,w290,w3,w1,w15,w4],[w0,w30,w12,w208,w1,w4],[w0,w30,w3,w1,w409,w4],[w0,w12,w3,w1,w15,w70],[w0,w12,w3,w1,w15,w108],[w0,w96,w3,w1,w415,w4],[w0,w221,w3,w1,w15,w4],[w0,w3,w551,w1,w21,w4],[w0,w3,w261,w1,w15,w4],[w0,w3,w1,w223,w15,w4],[w0,w3,w1,w172,w6],[w0,w3,w1,w15,w587,w4],[w319,w2,w12,w3,w1,w7],[w319,w2,w26,w3,w1,w4],[w826,w2,w3,w1,w33,w4],[w79,w2,w3,w1,w10],[w79,w2,w3,w1,w10,w4],[w79,w2,w3,w1,w4,w6],[w79,w2,w3,w1,w6],[w506,w2,w3,w1,w50,w4],[w320,w2,w3,w1,w4],[w23,w9,w20,w3,w1,w4],[w23,w9,w12,w3,w1,w4],[w23,w9,w3,w18,w1,w4],[w23,w9,w3,w1,w4,w7],[w23,w9,w1,w4,w17],[w23,w2,w121,w3,w1,w4],[w23,w2,w328,w3,w1,w4],[w23,w2,w30,w12,w1,w4],[w23,w2,w12,w3,w1,w7],[w23,w2,w12,w83,w1,w4],[w23,w2,w12,w1,w4,w17],[w23,w2,w188,w3,w1,w4],[w23,w2,w42,w3,w1,w4],[w23,w2,w26,w3,w1,w4],[w23,w2,w3,w259,w1,w4],[w23,w2,w3,w198,w1,w4],[w23,w2,w3,w98,w1],[w23,w2,w3,w98,w1,w4],[w23,w2,w3,w18,w1,w17],[w23,w2,w3,w18,w4,w7],[w23,w2,w3,w71,w4],[w23,w2,w3,w1,w209,w4],[w23,w2,w3,w1,w10],[w23,w2,w3,w1,w10,w4],[w23,w2,w3,w1,w50,w4],[w23,w2,w3,w1,w65,w7],[w23,w2,w3,w1,w111,w4],[w23,w2,w3,w1,w33,w4],[w23,w2,w3,w1,w4,w6],[w23,w2,w3,w1,w4,w74],[w23,w2,w3,w1,w4,w66],[w23,w2,w3,w1,w72,w7],[w23,w2,w3,w1,w6],[w23,w2,w3,w1,w74],[w23,w2,w1,w65,w165,w4],[w23,w2,w1,w112,w4],[w23,w2,w1,w165,w4],[w829,w2,w3,w71,w4],[w839,w2,w26,w3,w1,w4],[w220,w9,w20,w3,w1,w4],[w220,w2,w3,w1,w4,w66],[w851,w2,w3,w1,w4],[w64,w95,w3,w1,w4],[w64,w2,w12,w3,w1,w7],[w64,w2,w26,w3,w1,w4],[w64,w2,w3,w1,w10],[w64,w2,w3,w1,w10,w4],[w64,w2,w3,w1,w50,w4],[w64,w2,w3,w1,w111,w4],[w64,w2,w3,w1,w33,w4],[w64,w2,w3,w1,w6],[w852,w95,w3,w1,w4],[w151,w2,w206,w3,w1,w6],[w2,w532,w42,w3,w1,w4],[w2,w187,w3,w1,w6],[w2,w206,w3,w1,w4,w6],[w2,w206,w3,w1,w6],[w2,w179,w42,w3,w1,w4],[w2,w3,w1,w171,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_7 : LevelN true s10_T 5 s10_d_5_7 := levelStep_fast (nl := 370) (nx := s10_x_4) (decHints s10_P 158 [0xf0da2df0b212df00,0xdf4b2df70f33ce0d,0x130891dfec0dfa81,0x8f322df3003c300a,0x8f708f28f94e1df2,0xdf1e73c2dfff1df0,0x1fc4f84b991df4c2,0x77fcf7bf5e1df72e,0x2df74b7786f7bf7a,0x2df4b422df24b26c,0x1e7aa0dfdc2df261,0x1af7e1df7bf4c2df,0x2e7e02df5cf202df,0xf49f91f91f7c2df9,0xdf95f9bf928c9f9b,0xfbfb277bc2df7eb1,0xe7f9fbc2dfe0f38f,0xf7aa0df9ce74ba92,0x1c1cab0e373e37b0,0x360f1ab31ab3abab,0xb006d2df6b0e373e,0xf5d2df7abf00fbf,0xad2df47fabffbfbe,0xfb3]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := (((s10_d_5_0 ++ s10_d_5_1) ++ (s10_d_5_2 ++ s10_d_5_3)) ++ ((s10_d_5_4 ++ s10_d_5_5) ++ (s10_d_5_6 ++ s10_d_5_7)))
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append (LevelN_append (LevelN_append s10_l_5_0 s10_l_5_1) (LevelN_append s10_l_5_2 s10_l_5_3)) (LevelN_append (LevelN_append s10_l_5_4 s10_l_5_5) (LevelN_append s10_l_5_6 s10_l_5_7)))
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1881 = s10_d_5.length := by decide +kernel
def s10_d_6_0:=[[w422,w5,w0,w2,w3,w1,w4],[w200,w5,w0,w2,w3,w1,w4],[w200,w81,w0,w3,w1,w4],[w200,w0,w2,w12,w3,w1,w4],[w200,w0,w2,w12,w3,w1,w7],[w200,w0,w2,w26,w3,w1,w4],[w342,w37,w0,w2,w3,w1,w4],[w342,w0,w2,w3,w1,w4],[w48,w11,w0,w9,w2,w1,w4],[w48,w56,w0,w2,w3,w1,w4],[w48,w91,w0,w2,w3,w1,w4],[w48,w29,w0,w2,w3,w1,w4],[w48,w8,w0,w2,w3,w1,w4],[w48,w5,w0,w2,w26,w1,w4],[w48,w5,w0,w2,w3,w1,w10],[w48,w5,w0,w2,w3,w1,w4],[w48,w5,w0,w2,w3,w1,w6],[w48,w22,w0,w2,w3,w4],[w48,w173,w0,w2,w1,w4],[w48,w27,w0,w2,w3,w1,w4],[w48,w81,w0,w2,w3,w1,w4],[w48,w19,w0,w2,w3,w1,w4],[w48,w41,w0,w2,w3,w1,w4],[w48,w196,w0,w2,w3,w1,w4],[w48,w0,w505,w2,w3,w1,w4],[w48,w0,w106,w2,w3,w1,w4],[w48,w0,w9,w2,w3,w1,w4],[w48,w0,w31,w2,w3,w1,w4],[w48,w0,w55,w2,w3,w1,w4],[w48,w0,w239,w2,w3,w1,w4],[w48,w0,w2,w382,w3,w1,w4],[w48,w0,w2,w38,w3,w1,w4],[w48,w0,w2,w16,w3,w1,w4],[w48,w0,w2,w12,w3,w1,w7],[w48,w0,w2,w42,w3,w1,w4],[w48,w0,w2,w26,w3,w1,w4],[w48,w0,w2,w26,w1,w4],[w48,w0,w2,w3,w1,w10],[w48,w0,w2,w3,w1,w25,w4],[w48,w0,w2,w3,w1,w15,w4],[w48,w0,w2,w3,w1,w33,w4],[w48,w0,w2,w3,w1,w4],[w48,w0,w2,w3,w1,w6],[w423,w113,w0,w2,w3,w1,w4],[w423,w0,w2,w3,w1,w4],[w424,w219,w0,w2,w3,w1,w4],[w424,w0,w2,w3,w1,w4],[w426,w63,w0,w2,w3,w1,w4],[w426,w0,w2,w3,w1,w4],[w603,w0,w9,w2,w3,w1,w4],[w427,w86,w0,w2,w3,w1,w4],[w427,w0,w2,w3,w1,w4],[w428,w5,w0,w2,w3,w1,w4],[w429,w0,w51,w2,w3,w1,w4],[w429,w0,w2,w3,w1,w4],[w269,w5,w0,w2,w3,w1,w4],[w269,w0,w2,w97,w3,w1,w4],[w269,w0,w3,w1,w15,w4],[w605,w0,w2,w3,w1,w74],[w343,w0,w94,w2,w3,w1,w4],[w343,w0,w2,w3,w1,w4],[w430,w0,w2,w12,w3,w1,w4],[w270,w5,w0,w2,w3,w1,w4],[w270,w5,w0,w2,w3,w1,w6],[w270,w0,w2,w3,w1,w6],[w43,w13,w28,w0,w2,w3,w1],[w43,w8,w5,w0,w3,w1,w4],[w43,w8,w0,w12,w3,w1,w4],[w43,w193,w0,w2,w3,w1,w4],[w43,w5,w0,w2,w3,w132,w4],[w43,w5,w0,w2,w3,w1,w10],[w43,w5,w0,w2,w3,w1,w4],[w43,w5,w0,w2,w3,w1,w6],[w43,w5,w0,w2,w3,w84,w4],[w43,w5,w0,w3,w1,w15,w4],[w43,w352,w0,w2,w3,w1,w4],[w43,w249,w0,w2,w3,w1,w4],[w43,w218,w0,w2,w3,w1,w4],[w43,w24,w0,w2,w1,w4],[w43,w22,w0,w2,w3,w4],[w43,w28,w0,w3,w1,w15,w4],[w43,w282,w0,w3,w1,w4],[w43,w0,w2,w12,w3,w1,w7],[w43,w0,w2,w42,w3,w1,w4],[w43,w0,w2,w392,w3,w1,w4],[w43,w0,w2,w26,w3,w1,w4],[w43,w0,w2,w3,w98,w1],[w43,w0,w2,w3,w71,w4],[w43,w0,w2,w3,w1,w10],[w43,w0,w2,w3,w1,w50,w4],[w43,w0,w2,w3,w1,w33,w4],[w43,w0,w2,w3,w1,w6],[w43,w0,w2,w3,w1,w74],[w43,w0,w2,w1,w112,w4],[w43,w0,w12,w3,w1,w15,w4],[w43,w0,w96,w3,w1,w15,w4],[w43,w0,w3,w295,w1,w15,w4],[w43,w0,w3,w1,w182,w4],[w43,w0,w3,w1,w415,w4],[w43,w0,w3,w1,w133,w4],[w43,w0,w3,w1,w15,w32,w4],[w431,w5,w0,w2,w3,w1,w4],[w432,w0,w2,w44,w3,w1,w4],[w432,w0,w2,w3,w1,w4],[w109,w11,w0,w2,w3,w1],[w109,w13,w0,w2,w3,w1],[w109,w8,w0,w3,w1,w4],[w109,w5,w0,w2,w3,w1,w4],[w109,w28,w0,w2,w3,w1,w4],[w109,w0,w2,w12,w3,w1],[w109,w0,w2,w12,w3,w1,w4],[w109,w0,w2,w390,w3,w1,w4],[w109,w0,w2,w3,w963,w1,w4],[w109,w0,w2,w3,w18,w1],[w109,w0,w2,w3,w1,w32,w4],[w110,w11,w0,w9,w2,w1,w4],[w110,w5,w0,w2,w3,w1,w6],[w110,w5,w0,w2,w1,w6],[w110,w27,w0,w2,w3,w1,w4],[w110,w0,w9,w2,w3,w1,w4],[w110,w0,w2,w26,w3,w1,w4],[w110,w0,w2,w26,w3,w1,w7],[w110,w0,w2,w3,w1,w6],[w246,w8,w0,w2,w3,w1,w4],[w246,w0,w2,w30,w3,w1,w4],[w246,w0,w2,w3,w1,w4],[w433,w0,w2,w62,w3,w1,w4],[w433,w0,w2,w3,w1,w4],[w271,w0,w2,w35,w3,w1,w4],[w271,w0,w2,w3,w1,w4],[w11,w13,w0,w9,w2,w1,w4],[w11,w56,w5,w0,w2,w1,w4],[w11,w91,w5,w0,w2,w1,w4],[w11,w29,w5,w0,w2,w1,w4],[w11,w29,w0,w2,w3,w1,w4],[w11,w29,w0,w2,w1,w4],[w11,w8,w5,w0,w2,w1,w4],[w11,w8,w14,w0,w2,w3,w1],[w11,w8,w28,w0,w2,w1,w4],[w11,w8,w27,w0,w3,w1,w4],[w11,w8,w19,w0,w3,w1,w4],[w11,w8,w40,w2,w3,w1,w4],[w11,w8,w0,w9,w3,w1,w4],[w11,w8,w0,w9,w1,w4],[w11,w8,w0,w2,w12,w1,w4],[w11,w8,w0,w2,w3,w1,w4],[w11,w8,w0,w2,w3,w1,w7],[w11,w8,w0,w2,w1,w32,w4],[w11,w8,w0,w16,w3,w1,w4],[w11,w8,w23,w2,w3,w1,w4],[w11,w37,w0,w2,w3,w1,w4],[w11,w5,w14,w0,w2],[w11,w5,w14,w0,w2,w1],[w11,w5,w27,w0,w2,w1,w4],[w11,w5,w19,w0,w2,w1,w4],[w11,w5,w41,w0,w2,w1,w4],[w11,w5,w0,w106,w2,w1,w4],[w11,w5,w0,w9,w2,w1,w4],[w11,w5,w0,w31,w2,w1,w4],[w11,w5,w0,w2,w38,w1,w4],[w11,w5,w0,w2,w16,w1,w4],[w11,w5,w0,w2,w3,w1,w6],[w11,w5,w0,w2,w3,w1,w7],[w11,w5,w0,w2,w1,w10],[w11,w5,w0,w2,w1,w25,w4],[w11,w5,w0,w2,w1,w15,w4],[w11,w5,w0,w2,w1,w4],[w11,w5,w0,w2,w1,w6],[w11,w5,w0,w2,w1,w7],[w11,w14,w19,w0,w2,w3,w1],[w11,w14,w0,w9,w2,w1],[w11,w14,w0,w2,w16,w3,w1],[w11,w14,w0,w2,w3,w1,w25],[w11,w14,w0,w2,w3,w1,w15],[w11,w57,w0,w2,w1,w7],[w11,w93,w0,w2,w1,w4],[w11,w58,w0,w2,w3,w1,w4],[w11,w28,w19,w0,w2,w1,w4],[w11,w28,w0,w2,w16,w1,w4],[w11,w28,w0,w2,w1,w25,w4],[w11,w28,w0,w2,w1,w15,w4],[w11,w28,w0,w2,w1,w45],[w11,w28,w0,w2,w1,w7],[w11,w173,w0,w2,w1,w7],[w11,w27,w0,w2,w3,w1,w7],[w11,w63,w0,w2,w3,w1,w4],[w11,w63,w0,w2,w1,w4],[w11,w81,w0,w2,w3,w1,w7],[w11,w67,w0,w9,w2,w1,w4],[w11,w125,w0,w9,w2,w1],[w11,w125,w0,w2,w1],[w11,w19,w0,w9,w3,w1,w4],[w11,w19,w0,w9,w1,w4],[w11,w19,w0,w2,w12,w1,w4],[w11,w19,w0,w2,w3,w1,w7],[w11,w19,w0,w2,w1,w32,w4],[w11,w41,w0,w2,w3,w1,w7],[w11,w196,w0,w2,w3,w1,w7],[w11,w86,w0,w2,w3,w1,w4],[w11,w86,w0,w2,w1,w4],[w11,w0,w51,w2,w3,w1,w4],[w11,w0,w9,w2,w20,w1,w4],[w11,w0,w9,w2,w3,w1,w70],[w11,w0,w9,w2,w3,w1,w7],[w11,w0,w9,w2,w1,w21,w4],[w11,w0,w9,w2,w1,w4],[w11,w0,w9,w2,w1,w4,w70],[w11,w0,w9,w2,w1,w4,w7],[w11,w0,w9,w2,w1,w70],[w11,w0,w9,w2,w1,w7],[w11,w0,w9,w16,w3,w1,w4],[w11,w0,w9,w16,w1,w4],[w11,w0,w9,w3,w1,w15,w4],[w11,w0,w9,w1,w15,w4],[w11,w0,w197,w2,w1,w4],[w11,w0,w94,w2,w3,w1,w4],[w11,w0,w94,w2,w1,w4],[w11,w0,w31,w2,w3,w1,w4],[w11,w0,w31,w2,w1,w4],[w11,w0,w87,w2,w1,w4],[w11,w0,w88,w2,w3,w1,w4],[w11,w0,w521,w2,w3,w1,w4],[w11,w0,w55,w2,w3,w1,w4],[w11,w0,w55,w2,w3,w1,w7],[w11,w0,w239,w2,w3,w1,w4],[w11,w0,w2,w44,w3,w1,w4],[w11,w0,w2,w44,w1,w4],[w11,w0,w2,w16,w12,w1,w4],[w11,w0,w2,w16,w3,w1,w7],[w11,w0,w2,w16,w1,w32,w4],[w11,w0,w2,w30,w3,w1,w4],[w11,w0,w2,w62,w3,w1,w4],[w11,w0,w2,w35,w3,w1,w4],[w11,w0,w2,w35,w1,w4],[w11,w0,w2,w12,w1,w25,w4],[w11,w0,w2,w12,w1,w15,w4],[w11,w0,w2,w12,w1,w7],[w11,w0,w2,w42,w1,w4],[w11,w0,w2,w96,w1,w4],[w11,w0,w2,w163,w1,w4],[w11,w0,w2,w97,w1,w4],[w11,w0,w2,w26,w3,w1,w7],[w11,w0,w2,w26,w1,w4],[w11,w0,w2,w26,w1,w7],[w11,w0,w2,w3,w1,w60,w4],[w11,w0,w2,w3,w1,w53,w4],[w11,w0,w2,w3,w1,w85,w4],[w11,w0,w2,w3,w1,w25,w7],[w11,w0,w2,w3,w1,w21,w4],[w11,w0,w2,w3,w1,w15,w7],[w11,w0,w2,w3,w1,w6],[w11,w0,w2,w3,w1,w213],[w11,w0,w2,w3,w1,w160],[w11,w0,w2,w3,w1,w225],[w11,w0,w2,w3,w1,w189],[w11,w0,w2,w3,w1,w70]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 1881) (nx := s10_x_5) (decHints s10_P 2744 [0x54df344df6b5b90f,0x90f00203f4454df6,0x4854df344df06b5b,0xec0e4be5df2c4f3f,0x5df4e5df0e4d90df,0x477df4c8b1e4345e,0xdf43fe78df657df0,0x6f867df757df0677,0xf05a7df40ff78df1,0xbbcdc60c97df797d,0x25520b40e244994e,0x4e4f44341a7df004,0xfd1df4b0c4b0c43,0xf882df502050012f,0x40413fd82dfa82d,0x2f26fd8f5bf6b604,0x24f81f29b050204c,0xbf2505020422f9cf,0x40144df009cf71fc,0x4e44df0f34df0f4f,0x144df0042b058f0,0xf04a402f43d4742e,0xf041e0402b04225d,0x4f90df3b0df4585d,0xdf255225002b0400,0xdf22e5df54a2beb5,0x6640b4426df24b26,0xf44b36df3c2f2b0b,0x6df756df0b44a36d,0xf2b252552e56dfb5,0x6df1c6dfbc6df322,0xe6df4254e6df42fe,0xdf1f6df0f6df254c,0xb6ef6dfbf6df9f6,0x4f3827df527df554,0x77df0e0f61df0010,0x40f4b97df0042b08,0xccb00443e040f6df,0xe6df5c5c03fcb1c1,0xfe7df014f0e0f4fb,0x25118df04040b600,0xf0e013fe18df0502,0x425520b4644238d,0xc46b4fb4002b040e,0x3e0b97df4ce6df43,0xe025520b46404004,0x464040bd4df2e043,0xe040e042e025520b,0x20b464a4cc5df1,0x34b4b44100178f42,0x60748b0051cfad83,0xc4410018b4255204,0xbcf410046b0335d9,0xb4200205507748b0,0xb4b335d9c4414318,0x90f1123447441e34,0x2282bb0e041654df,0x4740022320c211bb,0x431687df044e0f0f,0xf4bb030e04033041,0x1bb405500b464cc,0xbf23f597df334410,0xdf2b4a4df72f410e,0x6df46b4fb472f944,0x2b344787df0047d,0x43c4433448c7df34,0xf0e8fab732dffc0e,0xd63df036f312813d,0x54df2205ebf463df,0x3df72f2a4df03f48,0xbf24844df754dffc,0xdf4041854df90f2e,0xdf954df2d3df44a4,0x5a4df4012209b944,0xdf90f1ebf2dcf312,0xebf0040894df994,0xf04e94df1a4df90f,0x1006d3932e055c90,0x300300e31e03133,0x33043e03d4743434,0x82820e0bb1e04004,0xe020330232321e0,0xb2fc2e8fbb867df4,0xb2fc120041087dfb,0x97dfc97df387df0b,0x1331033e041f3738,0xe061f47400330050,0x33041431587df044,0xe0cb1c1ccb30e040,0x1dfabf3f0d7dfab3,0x8df0e0536fdcf018,0xdf2df7df16c7dfb3,0x17c7dfc38df002f7,0xb446fa28df2538df,0x44487df004006b4f,0x548c7df344d38df3,0x4744045543354544,0x431687df044e0f0f,0x7330e050332e0501,0x3031e013310031f3,0xdf22346ffc1e0303,0x83051e300bb3a778,0x25223778df2823e0,0xf26e02e23e032f85,0x8f41002ebf03d78d,0xb405500220748b0f,0x450e05334414318,0xc0c348b455464340,0x6443400545451e30,0xe34a81df440e544,0x31863df3223613df,0xcf3554c0df855113,0x46a4df40e315f83e,0x3fcf41a54dfdc3df,0x57df007748b8b82f,0x34415fbb5566e4fb,0x48b04458b4404473,0x535636361e30058b,0xf3981df309f1e353,0x56f3928df000e482,0xe01e1df4b0c4b0c4,0x2b2b32b2e066f2b0,0xdf1e3fc4dfed3df3,0x2e3ab32b191dfe81,0x1512b0425512176f,0x77df02b041c0f252,0xb40e0977df0e0108,0x2b40e6df43c46b4f,0x4004332b091df2e0,0x91df25f5102b4300,0xaa44b337df00e4b4,0x55068f410010b464,0x344a44334b4b440,0x8b4255201107748b,0x4744335d5d440430,0x791df691df4bb034,0x220bb401100b464,0x1df2b034a1f43344,0x891df45f4b0c4bfe,0x2b1df4b082df30e0,0x1df930991df86f03,0x91df0349f1b1df5b,0x290df6b1dfa3f30c,0x219f96f4b034b1df,0x4b04b0a04ed9c040,0x4b4b0a2f2e4baa0,0x3029fd2f4b1a1df0,0x4b290df7b1df04b1,0xdfe6f923df30a6f,0xa6f33a1df029f8c,0x90df89f4b0d23df4,0xa34b5d250034b043,0x91df093df234b332,0xdf52000e4b9c8224,0x5504b04b0a300212,0xb004b4b3af5d4baa,0xdf4a1df1e4b000c4,0x5c0df412df1403a1,0xbed9c5204024b4b0,0xa0df512df1404b04,0x12df304a1df0d2f6,0x538dc4b04b6c0df6,0xdf235a1df1a1dfed,0x40e4bed82225f193,0x39f9c04f96dc040,0xa1df7a1df8a1df40,0xdf0e01bbe011e09,0xf3a0dfc91df34f3a,0xca1df991dfc6f19,0xf3a0dfd6f3a0df5e,0x108f3df0e010e0b6,0xe059f29f001b2e01,0x73f333a0df35f330,0x2b1df04b31e03a6f,0x9f300b6f4b309003,0x4b34b0034f900334,0x4df0034b1dffd1df,0xdfca1df0f1df4bcb,0xdf9c6f6f1df4b0c4,0xa1df39f1df39f1a1,0x8e017e0404d6f307,0x1df111df2e0ab0ab,0xb0030086f6f1df11,0x4f031135f0310e01,0x2e01010e073f04b4,0xf1e030e030e04b4b,0x300303fc4dfed3d,0x1b3e00f1df96f033,0x1001100100e101b3,0x31b1e01f1dfd2f1,0xf3eb1df30235df0e,0xe0335df00b6f8b1d,0xb1df45f3e0cd1df4,0x29ffb1df008b1df9,0x435df3a1dfab1df,0xfd6f0cb1df9b1df3,0x1635df35f303535d,0xdb1df73fab1df03,0x202df00f9f45f7e,0x641df4b004b47f7e,0x20402069f004bf6f,0xa85df4b04bed9c3,0xde1dfb85df044b4,0x85df40390df8f1df,0xee1dfd85df40304c,0x34b5e043ff1df0,0x4e03400334390df4,0x44390df4003ce1df,0x3ae1df6e0980df,0x5f0e099f44b51df4,0x1010a30401040a44,0x4b4b331122d5f30,0xdf03e5df1e30a30e,0x5d42f99fbc1dfbe1,0xf00e1df00ca2ff5f,0x4b6e0dc1df4ba9,0xdfcc0df4b0ed1df,0xf4b004b0d1df4b1d,0xe04b07fa9f4b2d1d,0x980df4b0e057f07f,0xc0df1d0df4b980df,0xdf4bcc0df1d0dfc,0x7ed1e0980df4b98,0xc4b775504b04b,0xf5d4b4b004b7e1df,0x8d1df0e4b9d1dff5,0x8d1df7402408b1df,0x2df04b3c02df30,0x730401047ad1df43,0xb4b3311386601010,0x41e35d9c0730e04,0x9f4b0c1e07048b02,0xe02001e1df4b0c0e,0xd004d1df43102df4,0xc4b2d1df0af4b4b1,0x51e03e1df4e1df00,0xa2f004b0c0e050e0,0x5f004b0c0e04b04b,0xf4b001af5e050e04,0x1df4e00c4b006d1d,0x7f0e04b0af004b5e,0x1c1df3e1df04b4b1,0x1df008d1dfc9f5e0,0xfd2fe02df802df4e,0x9f3e1dfbd1dfdc1d,0x9e1df5d1df7d1dfb,0xbc1dfdd1df4a1df,0x5f7005df5f008ad0,0xf5f1e4b7700555df,0xaf0cac1dff5f5d5d,0xd1df5e1df1a1df2,0x9f00c000c8a1df0c,0x553b0300529b1dfc,0xcec1df5d0c3b3b00,0x9e1df4b4b07f17f0,0x4bde1df5e0ab1df,0xb04ba02df00211df,0x4b04bee1df0e04,0x84d30401040ce1df,0x32e0331155010103,0xb3004011e30fc1df,0xb4ba51df4baa00a4,0x9f1f1df4b44f1e04,0x4ba2f004b27f3e05,0xf004b5f1df0e04b0,0x4bed9c420402055,0xb04bed9c4204024b,0xfa44b404b4204014,0x204014dd1df0bd1d,0x66770405044b04b4,0xf0c0077990505055,0x77039fb02df5a1d,0xc1df02cb1df7f1df,0xdf307f1dfc9f7405,0x30037f27f4d9f9a1,0x4a044b137df0204,0xd3b0405047048b04,0xf357df05050555d5,0xba2f005d0c3b3b13,0xdf009c1dfdf1df04,0xff6f1041db1dfef1,0x400369f4e079f054,0xe04b4b2e01012e0,0x24e02040e040e04,0x400403300332e04,0xc0e04040e040041e,0x40334b4b00335d9,0x332e051e050e040,0x43e01040040330,0x4b4b0e041e040e04,0xbd1df6e040e040e0,0x1df02043e032c1df,0x49e38df04a4b02b,0xb1dfc02df7e1df04,0x2df049f0404c2f9e,0x50422fc0f1040400,0xdf3b00c4b1dfe9f0,0x2df9e1df10404102,0x40404040ef1df01,0xe040040e040040e,0xe057e04300fd1df,0x430e0330a1e0504,0x1000e1bb455340e,0x41e040041e30c0c,0x335d9c1e04040040,0x846340e043005d00,0x35d9c01000e18b44,0x204004004335d5d3,0xe03304b1e02042e0,0x340e0430]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1:=[[w11,w0,w2,w3,w1,w108],[w11,w0,w2,w3,w1,w66],[w11,w0,w2,w3,w1,w7],[w11,w0,w2,w1,w99,w4],[w11,w0,w2,w1,w50,w4],[w11,w0,w2,w1,w25,w32,w4],[w11,w0,w2,w1,w21,w4],[w11,w0,w2,w1,w15,w32,w4],[w11,w0,w2,w1,w33,w4],[w11,w0,w2,w1,w32,w7],[w11,w23,w2,w3,w1,w4],[w11,w64,w2,w3,w1,w4],[w344,w8,w0,w2,w3,w1,w4],[w434,w0,w2,w3,w1,w7],[w435,w0,w2,w3,w1,w7],[w13,w29,w0,w2,w3,w1,w4],[w13,w8,w14,w0,w2,w3,w4],[w13,w8,w28,w0,w2,w3,w1],[w13,w8,w27,w0,w3,w1,w4],[w13,w8,w40,w2,w3,w1,w4],[w13,w8,w0,w9,w3,w1,w4],[w13,w8,w0,w2,w3,w1,w17],[w13,w8,w23,w2,w3,w1,w4],[w13,w37,w0,w2,w3,w4],[w13,w5,w14,w0,w2,w3],[w13,w5,w0,w2,w3,w1,w10],[w13,w5,w0,w2,w3,w1,w6],[w13,w5,w0,w2,w1,w17],[w13,w219,w0,w2,w3,w1,w4],[w13,w14,w27,w0,w2,w3,w1],[w13,w14,w19,w0,w2,w3,w4],[w13,w14,w0,w203,w2,w3,w4],[w13,w14,w0,w9,w2,w3,w1],[w13,w14,w0,w88,w2,w3,w4],[w13,w14,w0,w2,w169,w3,w4],[w13,w14,w0,w2,w16,w3,w4],[w13,w14,w0,w2,w3,w25,w4],[w13,w14,w0,w2,w3,w15],[w13,w14,w0,w2,w3,w15,w4],[w13,w14,w0,w2,w3,w45],[w13,w14,w0,w2,w3,w7],[w13,w102,w0,w2,w3,w4],[w13,w118,w0,w2,w3,w4],[w13,w22,w0,w2,w3],[w13,w22,w0,w2,w3,w1],[w13,w22,w0,w2,w3,w4],[w13,w78,w0,w2,w3,w4],[w13,w57,w0,w2,w3,w1,w7],[w13,w252,w0,w2,w3,w1,w4],[w13,w93,w0,w2,w3,w1,w4],[w13,w357,w0,w2,w3,w1,w4],[w13,w28,w19,w0,w2,w3,w1],[w13,w28,w0,w203,w2,w3,w1],[w13,w28,w0,w88,w2,w3,w1],[w13,w28,w0,w2,w169,w3,w1],[w13,w28,w0,w2,w16,w3,w1],[w13,w28,w0,w2,w3,w1,w25],[w13,w28,w0,w2,w3,w1,w15],[w13,w28,w0,w2,w3,w1,w75],[w13,w28,w0,w2,w3,w1,w45],[w13,w28,w0,w2,w3,w1,w7],[w13,w173,w0,w2,w3,w1,w7],[w13,w46,w0,w2,w3,w1],[w13,w46,w0,w2,w3,w1,w4],[w13,w722,w88,w2,w3,w1,w4],[w13,w27,w0,w88,w3,w1,w4],[w13,w27,w0,w2,w3,w1,w7],[w13,w183,w0,w2,w3,w1,w4],[w13,w468,w0,w2,w3,w1,w4],[w13,w167,w0,w2,w3,w1,w7],[w13,w310,w0,w3,w1,w4],[w13,w81,w0,w2,w3,w1,w7],[w13,w365,w0,w2,w3,w1,w4],[w13,w67,w0,w9,w2,w3,w4],[w13,w125,w0,w9,w2,w3,w1],[w13,w125,w0,w2,w3,w1],[w13,w19,w0,w9,w3,w1,w4],[w13,w19,w0,w2,w3,w1,w17],[w13,w368,w2,w3,w1,w4],[w13,w235,w0,w2,w3,w1,w4],[w13,w0,w203,w2,w3,w1,w17],[w13,w0,w508,w2,w3,w1],[w13,w0,w51,w2,w3,w1,w4],[w13,w0,w286,w2,w3,w1,w4],[w13,w0,w9,w88,w3,w1,w4],[w13,w0,w9,w2,w3,w1,w4],[w13,w0,w9,w2,w3,w1,w70],[w13,w0,w9,w2,w3,w1,w7],[w13,w0,w9,w2,w3,w21,w4],[w13,w0,w9,w2,w1,w4,w17],[w13,w0,w9,w2,w1,w17],[w13,w0,w9,w169,w3,w1,w4],[w13,w0,w9,w16,w3,w1,w4],[w13,w0,w9,w3,w1,w15,w4],[w13,w0,w513,w2,w3,w1,w4],[w13,w0,w197,w2,w3,w1,w4],[w13,w0,w149,w2,w3,w1,w4],[w13,w0,w178,w2,w1,w4],[w13,w0,w204,w2,w3,w1,w4],[w13,w0,w31,w2,w3,w1,w4],[w13,w0,w87,w2,w3,w1,w4],[w13,w0,w128,w2,w3,w1,w7],[w13,w0,w88,w2,w3,w1,w17],[w13,w0,w95,w2,w3,w1,w4],[w13,w0,w95,w3,w1,w4],[w13,w0,w55,w2,w3,w1,w4],[w13,w0,w55,w2,w3,w1,w7],[w13,w0,w2,w383,w3,w1,w4],[w13,w0,w2,w169,w3,w1,w17],[w13,w0,w2,w528,w3,w1],[w13,w0,w2,w44,w3,w1,w4],[w13,w0,w2,w536,w3,w1],[w13,w0,w2,w16,w3,w1,w17],[w13,w0,w2,w30,w3,w1,w4],[w13,w0,w2,w62,w3,w1,w4],[w13,w0,w2,w35,w3,w1,w4],[w13,w0,w2,w12,w3,w1,w7],[w13,w0,w2,w42,w3,w1,w6],[w13,w0,w2,w42,w1,w17],[w13,w0,w2,w96,w3,w1,w4],[w13,w0,w2,w163,w3,w1,w4],[w13,w0,w2,w97,w3,w1,w4],[w13,w0,w2,w26,w3,w1,w4],[w13,w0,w2,w26,w3,w1,w7],[w13,w0,w2,w3,w393,w1,w4],[w13,w0,w2,w3,w401,w1,w4],[w13,w0,w2,w3,w49,w1,w7],[w13,w0,w2,w3,w1,w99,w4],[w13,w0,w2,w3,w1,w10],[w13,w0,w2,w3,w1,w50],[w13,w0,w2,w3,w1,w50,w4],[w13,w0,w2,w3,w1,w60,w4],[w13,w0,w2,w3,w1,w182,w4],[w13,w0,w2,w3,w1,w25,w17],[w13,w0,w2,w3,w1,w21,w4],[w13,w0,w2,w3,w1,w133,w4],[w13,w0,w2,w3,w1,w15,w17],[w13,w0,w2,w3,w1,w33,w4],[w13,w0,w2,w3,w1,w6],[w13,w0,w2,w3,w1,w213],[w13,w0,w2,w3,w1,w225],[w13,w0,w2,w3,w1,w70],[w13,w0,w2,w3,w84,w4],[w13,w0,w2,w3,w85,w4],[w13,w0,w2,w3,w21,w4],[w13,w0,w2,w3,w15,w32,w4],[w13,w0,w2,w335,w1,w4],[w13,w23,w2,w3,w1,w4],[w13,w114,w2,w3,w1,w4],[w13,w88,w2,w179,w3,w1,w4],[w13,w2,w187,w3,w1,w4],[w13,w2,w179,w3,w1,w4],[w436,w0,w2,w3,w1,w99,w4],[w436,w0,w2,w3,w1,w4],[w437,w0,w2,w3,w1,w60,w4],[w437,w0,w2,w3,w1,w4],[w438,w0,w2,w3,w1,w4],[w606,w0,w2,w3,w1,w4],[w161,w5,w0,w2,w3,w1,w4],[w161,w14,w0,w2,w3,w1],[w161,w28,w0,w2,w3,w1],[w161,w28,w0,w2,w3,w1,w4],[w161,w0,w2,w12,w3,w1,w4],[w161,w0,w2,w332,w3,w1,w4],[w161,w0,w2,w3,w965,w1,w4],[w161,w0,w2,w3,w1,w32,w4],[w161,w0,w2,w3,w1,w17],[w161,w0,w2,w3,w1,w7],[w214,w0,w9,w2,w3,w1,w4],[w214,w0,w2,w3,w1,w21,w4],[w214,w0,w2,w3,w1,w4],[w162,w5,w0,w2,w3,w1,w4],[w162,w14,w0,w2,w3,w1],[w162,w28,w0,w2,w3,w1],[w162,w28,w0,w2,w3,w1,w4],[w162,w0,w2,w12,w3,w1,w4],[w162,w0,w2,w292,w3,w1,w4],[w162,w0,w2,w3,w966,w1,w4],[w162,w0,w2,w3,w1,w32,w4],[w162,w0,w2,w3,w1,w17],[w162,w0,w2,w3,w1,w7],[w201,w8,w0,w2,w3,w1,w4],[w201,w19,w0,w2,w3,w1,w4],[w201,w0,w2,w16,w3,w1,w4],[w201,w0,w2,w3,w1,w25,w4],[w201,w0,w2,w3,w1,w15,w4],[w201,w0,w2,w3,w1,w7],[w345,w0,w2,w12,w3,w1,w4],[w345,w0,w2,w3,w1,w33,w4],[w610,w37,w0,w2,w3,w1,w4],[w613,w102,w0,w2,w3,w1,w4],[w614,w118,w0,w2,w3,w1,w4],[w56,w80,w0,w2,w3,w1,w4],[w56,w5,w14,w0,w2,w3,w4],[w56,w5,w39,w0,w2,w1,w4],[w56,w5,w0,w31,w3,w1,w4],[w56,w5,w0,w2,w20,w1,w4],[w56,w5,w0,w2,w3,w18,w4],[w56,w5,w0,w2,w3,w1,w10],[w56,w5,w0,w2,w3,w1,w6],[w56,w5,w0,w2,w1,w4,w17],[w56,w0,w31,w3,w1,w4],[w56,w0,w2,w3,w1,w10],[w56,w0,w2,w3,w1,w10,w4],[w56,w0,w2,w3,w1,w4,w6],[w56,w0,w2,w3,w1,w6],[w272,w5,w0,w2,w3,w1,w4],[w272,w0,w2,w3,w1,w133,w4],[w272,w0,w2,w3,w1,w4],[w346,w24,w0,w2,w1,w4],[w227,w22,w0,w2,w3,w1,w4],[w227,w22,w0,w2,w3,w4],[w302,w0,w2,w3,w1,w21,w4],[w91,w80,w0,w2,w3,w1,w4],[w91,w5,w14,w0,w2,w3,w4],[w91,w5,w0,w2,w3,w18,w4],[w91,w5,w0,w2,w3,w1,w10],[w91,w5,w0,w2,w3,w1,w6],[w91,w5,w0,w2,w1,w4,w17],[w91,w0,w2,w3,w1,w10],[w91,w0,w2,w3,w1,w10,w4],[w91,w0,w2,w3,w1,w4,w6],[w91,w0,w2,w3,w1,w6],[w627,w24,w0,w2,w1,w4],[w228,w22,w0,w2,w3,w1,w4],[w228,w22,w0,w2,w3,w4],[w303,w5,w0,w2,w3,w1,w4],[w303,w0,w2,w3,w1,w338,w4],[w303,w0,w2,w3,w1,w4],[w229,w61,w2,w3,w1,w4],[w229,w61,w3,w1,w4],[w229,w24,w2,w1,w4],[w229,w2,w3,w1,w172,w4],[w229,w2,w1,w112,w4],[w229,w3,w1,w172,w4],[w636,w0,w2,w3,w1,w85,w4],[w190,w5,w0,w2,w3,w1,w4],[w190,w0,w51,w2,w3,w1,w4],[w190,w0,w2,w3,w1,w53,w4],[w190,w0,w2,w3,w1,w4],[w637,w0,w2,w3,w1,w53,w4],[w29,w80,w0,w2,w3,w1,w4],[w29,w5,w14,w0,w2,w3,w4],[w29,w5,w39,w0,w2,w1,w4],[w29,w5,w19,w0,w3,w1,w4],[w29,w5,w105,w2,w3,w1,w4],[w29,w5,w0,w31,w3,w1,w4],[w29,w5,w0,w2,w20,w1,w4],[w29,w5,w0,w2,w30,w1,w4],[w29,w5,w0,w2,w3,w18,w4],[w29,w5,w0,w2,w3,w1,w10],[w29,w5,w0,w2,w3,w1,w174],[w29,w5,w0,w2,w3,w1,w4],[w29,w5,w0,w2,w3,w1,w90],[w29,w5,w0,w2,w3,w1,w6],[w29,w5,w0,w2,w3,w21,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 1881) (nx := s10_x_5) (decHints s10_P 2741 [0x1000e123f422c5f4,0x11e040041e34b4b0,0x43001e1df1e010e0,0x45f1e010e016e0,0xf9f0e01e4b8e043,0x31e031e034b4b39e,0x3b3b0012f66f0300,0xdffc0df9d1df2af,0x2df4b4b004b4bfc,0xdf891dfe02df1af8,0xb91df902df0fb1,0xa2f012df5f1df031,0xb4b354f741df34e0,0x12e010031e030e04,0xf3012dfe41df31e0,0xc669c0e030e03055,0x8df98b412df28829,0xdf4b1e9c77971fc9,0xf612df5d4b3af212,0xdf89f77412df7b1d,0x7b5539c663e6f512,0x3e30c0c3313318b3,0x812df25204020e37,0x10034b0404b712df,0x13e04a641e010e0,0x45502c4ec1e010e,0xf04b1f2d9f03df2e,0x2f622df41a23df65,0xdfe23df393df3049,0xd532df0490df832,0x3df982493df3cd11,0xdf67f30f52df1159,0x5fc90dfd7fcbf693,0xd8210fe12df67f06,0x94b3df9556960e92,0x1e0df96c0900e9eb,0xdf6c122df1e0df99,0x1010100022df222,0x4f92f92f002b02b0,0x340e0ab3e01b4fb,0x65f332e02b300330,0xf0e04e3ab00b42df,0x5dfb4fb4f103735d,0x1c35df0410e4dfa3,0x22df2b03d35df404,0x2df1e35df322df15,0x44145df40492f72,0x45df4092f30245df,0xf0e1cd4df1403414,0x348c8c33b4f11f4d,0xb4f322df92f92f99,0x4545dfb4f422df11,0x40e0440044044033,0x492f13e011e0492f,0x5df448463400b4f4,0xdf4cd44904034420,0x4e05df4554834922,0x690df4b22df42e04,0xb002b4c22df44af4,0xf3b12df3690df2b2,0x3002b3912df3d12d,0x77f690df5af690df,0x30e02b002b2b002b,0x690dff22df34e02b,0xb033e12df032df33,0xa402f43d4740e02,0x400440e0440e041e,0xf1d4f1c35df14e04,0x11e0e35df1145d,0x1c55df0e0440e01,0x2355df0101f80df9,0xf002bb21bb1132df,0x575dff85df2bc55d,0x2df195df432df0ab,0xdf932df495df033,0x5df695df232df049,0xf022dfabf42df089,0x5df06affa0dfc95d,0xff95df8cb75dfd9,0xaba0a5df922dfab8,0x1e0285df1fbf0fbf,0xdfab63fab195dfab,0x2b002b495dfab695,0xd0410fbf0e02b1e0,0x40cd45119e70df2c,0x45c5dfa50a02b97f,0x8afc7f0045232df0,0x43e0cd48454a50,0x100b4f50041e046c,0xdfa32df3b1f22100,0x32df87f2b40e2b32,0x80df080df0f32dfa,0x6df00252df6e0220,0xf2d02026dfad82c2,0xf4d26df042df142d,0x649477f042df426d,0xe041e04043e0a484,0x2df04246df70b070,0x966b22df856df33,0x71950df60094e088,0x4966df728666df1,0x40b1f2d91cf432df,0x10162df511242df0,0x1f25211cf1342df4,0x3652df1e22b041b,0xe2e32df41b7f02b,0xdf442df87f652df1,0xc00c52dfa00fada6,0x42df242dfa42df06,0x42df2b2b00342df5,0x42df002b2b042df6,0x32df65fd52df64f4,0x2b67f7af2bd32dfb,0xf8ad542df412111e,0xe52dfd86df52ea6d,0x6df11642df0122df,0x1cf1322df7af31b9,0x2b041b1f25a6df21,0xb01952df2fc21fc1,0xa6df8a6df201cf02,0x88cd842df040b1f6,0x8af004b554b1e0cd,0x40b1f20e08af3e0,0x42df29b0101a42df,0x2b04b1f21d211d1b,0x62dfcd6dff80df90,0x42df0242dfc90df2,0xf2212f6df1c22df3,0xdf251f4740442400,0x1e0440043e0242e6,0xf1002122c0101004,0xf0842df542df3f6d,0xa7f4e0d42df554a,0x79607df171dd6df5,0x9be095566e42df04,0x42df642df827df00,0xaf0052df222df30e,0x4437dfa037df0a05,0xf7d37df070532df0,0x7df03b06af04f37d,0xdf04b1fb47df3ba4,0x44002b0422df152,0xe41e0b41df42b40e,0xb3044132df242df1,0x404bb1a12bb0e4a,0xdf5404044c1714c6,0x40468f16a7df1ed6,0xdf010010877df3e0,0x1eb7df1e012e0977,0xb1cab02b1e0eb7df,0xe0bd6dfab5cabcba,0xe02b2b002b5e02b3,0xdf11e040d10e03a,0x18dff22df118df2b,0x1e04522dfb7f64f7,0x8c7afe18dfb18df1,0x10e0032df0152df,0x4cd6df43c46b4fb4,0x445542b436e02b00,0x6c6c5544500d77df,0x4822df4344004033,0x1e400e77df448446,0xf44344004033cd96,0x4200f77df42442b3,0x3f443440e0433224,0x1df4434087df422c,0x340732df4b4f4465,0xeb0e9187df988660,0xf0990460df460df,0xdf287dfc0f2270f7,0xc48dfb7f848df452,0x52df8c142dfe52df,0xdf08c891dfd52dfc,0xcf48df10a12df852,0xa55acd88cd8cb1f8,0x6c1e0cd0e0c7f3e0,0x2882966900c7f0e0,0x1e9eb0e9398df779,0x9832dfd7fcdf52df,0x28829669622df0e,0x280092e09099093e,0x93e0966928822d9,0x20090e090990cd0e,0x90c8df7799669288,0xdf1e9cd162dfeb0e,0x722df0e9932df262,0x1120b4640402b0e0,0xe041e0440048e02,0x8f00410010b464a4,0x2146134a0e405506,0xe240f67df004211,0x4362df4cd4494404,0x4c00425521001434,0x434f21df0e40460,0xf3762df406b036b0,0x404fe4df0e3462d,0x38d3bc3447337b66,0x6600747478b462df,0x4048b7862df447b7,0x8b04470e40470474,0x743728df00403744,0xf464461e40070e4,0x473344662df47b7b,0x1e67df4562df430e,0x447b464400441044,0xf9af405011cf0437,0x62dfd62df02b1f83,0x1100b464962df4c,0x4a1f0e40220bb004,0x40854df0390f0023,0xe4df0e3e7f3172df,0xd344a1f35538d00e,0x2f000ea1fbbe7f38,0xa1f272df4455b2fb,0x44fc54404fcfc4bb,0x28df00403fc54bb0,0x5400a1f0e4a1f436,0xf44811df4b0f545,0x30e4fc33455400f0,0x510441d67df4aaf4,0x43a1f445544ec005,0x1c0df472df520402,0x46340050460b0402,0xe0372df050452040,0xc8b2e041e010e010,0x88df4b657df02cf4,0x5f38df2a7df030f0,0xb3df5dc65b572df2,0x9b3305b5b99075b1,0x6c3df0590f0309b,0xe3df2bff82df0bf5,0xf3b04e3df3e3df0d,0x3aaf3df991df182d,0xe14df2c1ff7fe2f0,0xdbfeaffaf5ac14df,0xbf3b5b24df3c24df,0x444dff54dfb34df1,0xe1f3bb82dfe82df0,0xcf44dfb54dfc34df,0xf81fd82df1bfeaf5,0x3c254df064dfd34d,0x74df03aa2bf8cfaf,0x7c9bdaf74f092df8,0xdf9bcc6dfbb6df9b,0xc1ccb889b9baa5c6,0xdf5cc47df0e5ccb1,0xc208df7d7df5c6d7,0xf092dff7f1bf91f5,0xc4e7df0308dff72d,0xf86f092df082df05,0x2df028df0440457d,0xbfbfb6b3b182dfb8,0xc557dff47df0e3c6,0x98f128df3cef7df3,0x5fb82df8c8ce0f3c,0x92df002b0a34df07,0x292df0c18df0e03,0x292df25520b660b,0xa0f5e02b0392df1e,0xfbc4df1006d996d0,0x1e00d4df0a0f01a0,0xfa0f01fa0f2e0a0f,0xdf020592df00492d,0xf33b92df3503a025,0xd773daa912df992d,0xf3b02f0e03b3b333,0xf4825df402f0125d,0x2dfa92dfa33a0002,0x333b3b9a0df02f99,0x91df4048df1d0e3b,0x46b0962df0a12dfb,0x5c3df3c3df9c3df0,0xdf3a2df6b607c3df,0xdf0e3df9e3df00f3,0x1df8cf705e3df2e3,0x34dff14dfa74dfc9,0x90df0544df264df7,0x24dfb74dfcb74bf1,0x54dfc54df834df0,0xdfc74df6b5bfcb1c,0x4df364df934df124,0xd74df3a2df6bfb15,0x74df03770df224df,0xf5c1c1ccb1c993f6,0xec6df91f1c1ce58d,0xdf1c347df147df1c,0xfe08dfbd7df6bad7,0xc6dff58df0a2df93,0xe7df0f08df447dff,0x6df068df93f901c5,0x318df0440448df0d,0xdf3cfbfb6bfb74bf,0xb1d6dfe0ffbfb168,0x8dfb08dffb247dff,0xbf218df418dfcb64,0xf9a0f90e091a2df4,0xe01d4df090199101,0xb0900996d92e091,0x338a2df3603770df,0x7333d7b12df6a2df,0x25df4707007a702f,0xdf7a2df733700749,0xb09077330e73d6a2,0xc08df0e0aa2df002,0xe0925520b460b090,0xb90b5e02b0aa2df1,0x1e13e0911f911f90,0x11f911f5e01e15e0,0xfe01e15e01e11e09,0xfe01e196d96d06,0x9fb0df0e013e01e1,0x1e11e090b90b910f,0x31f931f2e02e19e0,0x10afe01e15e01e19,0xfe0910f9fb0df1e,0x9094eb4e01001e10,0xf5b2df70354df792,0xc66dfd66df912b2d,0x99608df708df01e7,0xf0779925520b550b,0x3b2df4838df44b2d,0xeb0b2df1b2df7700,0x7cfac3df029b0904,0x5f29b08c3df4c3df,0xfae3df04f3dfe1f9,0x8fa06e3df1e3df8c,0xb7a0df9bf3df19f1,0xbb2df85f1c2df033,0xf604df504df6b6b5,0xb7c28f3c2df24c2d,0x14dfd04dfc04df5,0x27c2dfe04dff04df,0x4df9b5c2df6c2df,0xbf9bd14dfb14df0c,0x24df9b480df938f7,0x4dfbc2df2a24df3d,0x4df0b14dfd04df48,0xd2df234df434df63,0x584dfdc2df8bf229,0xf464df034df190df,0x5ca9bfad2df0644d,0x54df134dfcb684df,0x1f38fbd2df254dfd,0x4dfe04df784df5c8,0xd2df454df164df23,0xdbf6b5b5e1f81f2c,0x1f81f29b0454df3b,0x4dff04df884df3ce,0x1f2dd2df0564df43,0x4df6b984df3ce1f8,0xd2dff44df664df53,0x84dfe1fbc2df7bfe,0x634dfd14df014dfa,0xfd2df164df564df0,0x4d2df5d2df22]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2:=[[w29,w5,w0,w2,w1,w4,w17],[w29,w5,w0,w38,w3,w1,w4],[w29,w5,w0,w16,w3,w1,w4],[w29,w5,w79,w2,w3,w1,w4],[w29,w14,w0,w2,w3,w1,w4],[w29,w0,w2,w20,w3,w1,w4],[w29,w0,w2,w35,w3,w1,w4],[w29,w0,w2,w12,w3,w1,w4],[w29,w0,w2,w3,w18,w1,w4],[w29,w0,w2,w3,w1,w10],[w29,w0,w2,w3,w1,w10,w4],[w29,w0,w2,w3,w1,w4,w6],[w29,w0,w2,w3,w1,w4,w7],[w29,w0,w2,w3,w1,w6],[w29,w0,w2,w1,w4,w17],[w29,w0,w38,w3,w1,w4],[w29,w0,w16,w3,w1,w4],[w348,w0,w2,w3,w1,w50,w4],[w191,w5,w0,w2,w3,w1,w4],[w191,w0,w178,w2,w1,w4],[w191,w0,w2,w3,w1,w182,w4],[w191,w0,w2,w3,w1,w4],[w215,w24,w0,w2,w1,w4],[w175,w5,w0,w2,w3,w1,w10],[w175,w5,w0,w2,w3,w1,w4],[w175,w0,w2,w3,w1,w10],[w77,w8,w0,w2,w3,w1,w4],[w77,w8,w0,w2,w1,w65,w4],[w77,w8,w0,w2,w1,w4],[w77,w0,w2,w1,w4],[w216,w22,w0,w2,w3,w1,w4],[w216,w22,w0,w2,w3,w4],[w8,w350,w0,w2,w3,w1,w4],[w8,w217,w0,w2,w3,w1,w4],[w8,w80,w0,w2,w3,w1,w4],[w8,w5,w14,w0,w2,w3,w4],[w8,w5,w27,w0,w3,w1,w4],[w8,w5,w19,w0,w3,w1,w4],[w8,w5,w40,w2,w3,w1,w4],[w8,w5,w0,w9,w3,w1,w4],[w8,w5,w0,w31,w3,w1,w4],[w8,w5,w0,w2,w30,w1,w4],[w8,w5,w0,w2,w3,w18,w4],[w8,w5,w0,w2,w3,w1,w10],[w8,w5,w0,w2,w3,w1,w4],[w8,w5,w0,w2,w3,w1,w6],[w8,w5,w0,w2,w83,w1,w4],[w8,w5,w0,w2,w1,w4,w17],[w8,w5,w0,w38,w3,w1,w4],[w8,w5,w0,w16,w3,w1,w4],[w8,w5,w0,w3,w1,w4,w45],[w8,w5,w23,w2,w3,w1,w4],[w8,w24,w0,w2,w3,w1,w4],[w8,w24,w0,w2,w1,w4],[w8,w14,w27,w0,w3,w1,w4],[w8,w14,w34,w0,w3,w4],[w8,w14,w19,w0,w3,w1,w4],[w8,w14,w40,w2,w3,w1,w4],[w8,w14,w0,w9,w3,w1,w4],[w8,w14,w0,w2,w20,w3,w4],[w8,w14,w0,w2,w12,w3,w1],[w8,w14,w0,w2,w3,w1,w65],[w8,w14,w0,w2,w3,w1,w4],[w8,w14,w0,w2,w3,w1,w72],[w8,w14,w0,w2,w3,w4,w7],[w8,w14,w0,w16,w3,w1,w4],[w8,w14,w23,w2,w3,w1,w4],[w8,w22,w0,w2,w3,w1,w4],[w8,w22,w0,w2,w3,w4],[w8,w93,w0,w12,w3,w1,w4],[w8,w28,w34,w0,w3,w1,w4],[w8,w28,w0,w2,w3,w18,w1],[w8,w28,w0,w16,w3,w1,w4],[w8,w28,w0,w3,w1,w4,w45],[w8,w177,w0,w2,w3,w1,w4],[w8,w27,w40,w3,w1,w4],[w8,w27,w0,w20,w3,w1,w4],[w8,w27,w0,w12,w3,w1,w4],[w8,w27,w0,w3,w18,w1,w4],[w8,w27,w0,w3,w1,w65,w4],[w8,w27,w0,w3,w1,w4,w72],[w8,w27,w0,w3,w1,w4,w7],[w8,w63,w0,w3,w1,w4],[w8,w473,w0,w3,w1,w4],[w8,w34,w40,w3,w1,w4],[w8,w34,w0,w30,w3,w1,w4],[w8,w34,w0,w12,w3,w1,w4],[w8,w34,w0,w3,w83,w1,w4],[w8,w34,w0,w3,w1,w65,w4],[w8,w81,w0,w3,w1,w4,w7],[w8,w92,w0,w3,w1,w4],[w8,w19,w0,w12,w3,w1,w4],[w8,w19,w0,w3,w1,w4,w7],[w8,w40,w2,w20,w3,w1,w4],[w8,w40,w2,w12,w3,w1,w4],[w8,w40,w2,w3,w18,w1,w4],[w8,w40,w2,w3,w1,w4,w7],[w8,w40,w3,w1,w4,w45],[w8,w0,w51,w3,w1,w4],[w8,w0,w185,w3,w4],[w8,w0,w9,w20,w3,w1,w4],[w8,w0,w9,w12,w3,w1,w4],[w8,w0,w9,w3,w18,w1,w4],[w8,w0,w9,w3,w1,w4,w7],[w8,w0,w9,w1,w4,w17],[w8,w0,w94,w3,w1,w4],[w8,w0,w36,w12,w3,w1,w4],[w8,w0,w55,w3,w1,w4,w7],[w8,w0,w2,w121,w3,w1,w4],[w8,w0,w2,w328,w3,w1,w4],[w8,w0,w2,w30,w12,w1,w4],[w8,w0,w2,w388,w3,w1,w4],[w8,w0,w2,w12,w3,w1,w4],[w8,w0,w2,w12,w3,w1,w7],[w8,w0,w2,w12,w83,w1,w4],[w8,w0,w2,w12,w1,w4,w17],[w8,w0,w2,w188,w3,w1,w4],[w8,w0,w2,w42,w3,w1,w4],[w8,w0,w2,w26,w3,w1,w4],[w8,w0,w2,w3,w259,w1,w4],[w8,w0,w2,w3,w198,w1,w4],[w8,w0,w2,w3,w98,w1],[w8,w0,w2,w3,w98,w1,w4],[w8,w0,w2,w3,w18,w1,w17],[w8,w0,w2,w3,w18,w4,w7],[w8,w0,w2,w3,w71,w4],[w8,w0,w2,w3,w1,w209,w4],[w8,w0,w2,w3,w1,w10],[w8,w0,w2,w3,w1,w10,w4],[w8,w0,w2,w3,w1,w50,w4],[w8,w0,w2,w3,w1,w65,w7],[w8,w0,w2,w3,w1,w211,w4],[w8,w0,w2,w3,w1,w111,w4],[w8,w0,w2,w3,w1,w33,w4],[w8,w0,w2,w3,w1,w4,w6],[w8,w0,w2,w3,w1,w4,w74],[w8,w0,w2,w3,w1,w4,w66],[w8,w0,w2,w3,w1,w4,w7],[w8,w0,w2,w3,w1,w72,w7],[w8,w0,w2,w3,w1,w6],[w8,w0,w2,w3,w1,w74],[w8,w0,w2,w1,w65,w165,w4],[w8,w0,w2,w1,w112,w4],[w8,w0,w2,w1,w165,w4],[w8,w0,w44,w3,w1,w4],[w8,w0,w327,w3,w1,w4],[w8,w0,w16,w30,w3,w1,w4],[w8,w0,w16,w12,w3,w1,w4],[w8,w0,w16,w3,w83,w1,w4],[w8,w0,w16,w3,w1,w65,w4],[w8,w0,w16,w3,w1,w32,w4],[w8,w0,w16,w3,w1,w4,w72],[w8,w0,w16,w3,w1,w4,w17],[w8,w0,w16,w3,w1,w4,w7],[w8,w0,w30,w3,w1,w4,w45],[w8,w0,w12,w3,w208,w1,w4],[w8,w0,w12,w3,w1,w4,w45],[w8,w0,w96,w3,w1,w4],[w8,w0,w97,w3,w1,w4],[w8,w0,w3,w83,w1,w4,w45],[w8,w0,w3,w132,w4],[w8,w0,w3,w1,w65,w4,w45],[w8,w0,w3,w1,w409,w4],[w8,w0,w3,w1,w32,w4,w45],[w8,w0,w3,w1,w4,w213],[w8,w0,w3,w1,w4,w160],[w8,w0,w3,w1,w4,w166],[w8,w0,w3,w1,w4,w70],[w8,w0,w3,w1,w4,w108],[w8,w23,w2,w20,w3,w1,w4],[w8,w23,w2,w12,w3,w1,w4],[w8,w23,w2,w3,w18,w1,w4],[w8,w23,w2,w3,w1,w4,w7],[w8,w64,w3,w1,w4],[w640,w0,w2,w3,w71,w4],[w444,w0,w3,w1,w4],[w641,w0,w3,w1,w4],[w61,w5,w0,w2,w3,w1,w4],[w61,w5,w0,w3,w1,w4],[w61,w24,w0,w2,w1,w4],[w61,w24,w0,w1,w4],[w61,w27,w0,w3,w1,w4],[w61,w41,w0,w3,w1,w4],[w61,w0,w507,w3,w1,w4],[w61,w0,w2,w3,w1,w4,w7],[w61,w0,w2,w1,w112,w4],[w61,w0,w16,w3,w1,w4],[w61,w0,w290,w3,w1,w4],[w61,w0,w3,w1,w171,w4],[w61,w0,w3,w1,w25,w4],[w61,w0,w3,w1,w172,w4],[w61,w0,w3,w1,w15,w4],[w61,w0,w3,w1,w4],[w61,w0,w3,w1,w4,w75],[w61,w0,w3,w1,w4,w45],[w61,w0,w3,w1,w4,w7],[w61,w0,w1,w112,w4],[w61,w2,w3,w1,w171,w4],[w61,w3,w1,w171,w4],[w217,w0,w2,w3,w1,w4],[w192,w37,w0,w2,w3,w1,w4],[w192,w5,w0,w2,w3,w1,w4],[w192,w0,w2,w44,w3,w1,w4],[w192,w0,w2,w3,w1,w4],[w647,w37,w0,w2,w3,w1,w4],[w37,w5,w0,w2,w3,w1,w4],[w37,w5,w0,w2,w3,w4],[w37,w14,w0,w2,w3,w1,w4],[w37,w28,w0,w2,w3,w1,w4],[w37,w0,w9,w3,w1,w4],[w37,w0,w2,w20,w3,w4],[w37,w0,w2,w12,w3,w1,w4],[w37,w0,w2,w3,w1,w32,w4],[w37,w0,w2,w3,w1,w4,w17],[w37,w0,w2,w3,w1,w4,w7],[w37,w0,w2,w3,w4,w7],[w275,w0,w2,w3,w1,w4],[w80,w5,w0,w2,w20,w1,w4],[w80,w5,w0,w2,w3,w1,w6],[w80,w34,w0,w2,w3,w1,w4],[w80,w19,w0,w2,w3,w1,w4],[w80,w47,w0,w2,w3,w1,w4],[w80,w0,w106,w2,w3,w1,w4],[w80,w0,w36,w2,w3,w1,w4],[w80,w0,w31,w2,w3,w1,w4],[w80,w0,w2,w38,w3,w1,w4],[w80,w0,w2,w16,w3,w1,w4],[w80,w0,w2,w3,w1,w25,w4],[w80,w0,w2,w3,w1,w15,w4],[w80,w0,w2,w3,w1,w6],[w193,w5,w0,w2,w3,w1,w4],[w193,w0,w2,w96,w3,w1,w4],[w193,w0,w2,w3,w1,w84,w4],[w193,w0,w2,w3,w1,w4],[w248,w5,w0,w2,w3,w1,w4],[w248,w102,w0,w2,w3,w1,w4],[w248,w0,w2,w163,w3,w1,w4],[w248,w0,w2,w3,w1,w4],[w202,w5,w0,w2,w3,w1,w4],[w202,w118,w0,w2,w3,w1,w4],[w202,w0,w2,w97,w3,w1,w4],[w202,w0,w2,w3,w1,w4],[w5,w218,w0,w2,w3,w1,w4],[w5,w24,w0,w2,w1,w10],[w5,w24,w0,w2,w1,w4],[w5,w14,w34,w0,w2,w3,w4],[w5,w14,w19,w0,w2,w3,w4],[w5,w14,w47,w0,w2,w3,w4],[w5,w14,w0,w106,w2,w3,w4],[w5,w14,w0,w36,w2,w3,w4],[w5,w14,w0,w31,w2,w3,w4],[w5,w14,w0,w2,w38,w3,w4],[w5,w14,w0,w2,w16,w3,w4],[w5,w14,w0,w2,w20,w4],[w5,w14,w0,w2,w3,w1,w6],[w5,w14,w0,w2,w3,w25,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_2 : LevelN true s10_T 6 s10_d_6_2 := levelStep_fast (nl := 1881) (nx := s10_x_5) (decHints s10_P 3395 [0xdf033bb90dfb84df,0xb2dfabf8d2dfa474,0xfe74dfe14dfe5f5a,0x5bd2dfed2df2f74d,0x84df184df084df6b,0x2df0e2df7be3f7b2,0xf484df6b81e2df2e,0x7c784df884dfa84d,0xc02304e2df5e2df2,0x57d929f95fa03acb,0x5c6df0c0df8033b,0xc8b2d47dfe47dfcc,0x57df137df0268f04,0x718df20f94b29b0c,0xdfa3fa29be3f7b03,0x88df1c4e2dfcb6d2,0xf38fcbcb5c2df1c1,0xdf637dfdc2df0c6d,0x2dfed7df4d2df837,0xf1e2df98f1e7df2d,0xfcb288df08fabf28,0xf6e7df0028df937d,0xb388dfabfa3fa003,0xf308df0440a48df6,0xdbeba9bfa96f8d2d,0x2f9b2024004c48df,0xb488dffb5e2df6bd,0x6df7bf6b6b6c2dff,0xf5d2df737df8bf1c,0xdf1d2dfd48df818d,0x2df2e2df208df408,0xf8d2df85fbc2df3c,0xb2eafb2df9bfe81d,0x2df658dfaa00aa03,0xbaa65f6d2df2ea3e,0xe5f7c7c2df7c7ca4,0xd2dfcc6df9bac2df,0xfdd2df1dfd2dfcc9,0x18fad2df7b7bcd2d,0x2668df7b20b0b0e2,0xe3f7be3f1e21d2cc,0xa1df3e2dfe3f7b7b,0xba37df0a4f588df1,0xdf6e2df20bf7df53,0x48f02b0f24df07e2,0xe2df7c887c0ce2df,0x9e2df0e04b554b08,0xe08e2df1e0ba6df0,0x60b0be2df0008df6,0xf1e0be2df25520b6,0x2e048f1e02b0ce2d,0x4df1006d996d0a0f,0x4df01f2df01a3fdc,0x3f2df2e0a0f3e02d,0xfe2df4f2df0f2df,0xf2a4dfe1f02f2df0,0xdf844dfe54df5c72,0xbf28f2df7f2df9f2,0x2df2af2df013b52e,0xab3e0cb1c1ccb08f,0xf05cab7e2dffd7df,0xcf2df006f2dfbf2d,0x204021e05c05f2df,0x4b503dfc03df25,0xdfaa003df4b803df,0x4b0a03df603dfd03,0x391df00e4b403df,0x3df01f0e4ba05f4b,0x703dfab0df4b4be0,0x4ba03df0a0f0e4b,0xdf103df1e4b303df,0xff2df203df4b403,0xdf4ba0fa0f4b00fe,0xe001fab0df01fab0,0xdf3e0a0f4ba0f4b1,0x3b3dd25df50e0b03,0x213df33513df2303,0xe25df7aa3bad12df,0xf4a0a00a333d3da7,0x13df3aa300a4a25d,0x330ea413df213df3,0x4b093df193df4aa,0x1493df10f04b4b51,0x7cfbc3df025020e,0x3df9b0bbf254c3df,0x7e3df1e3df08cfbe,0xdf1107c00a6f9da0,0x4df1521033df133,0x33df833df2933df5,0x5b82826cf1713df7,0x33df28a04dfb04df,0x100c84df00b33dfc,0xf9b21443df543df1,0xdfb43df5b14df062,0xa04dfd84df22a43,0xdfe84df0c43df12,0xfe43df0d034df019,0x84df5c00e1fa9b6c,0xdf353df134df0cbf,0xf06b5b5002cbfa43,0x2b81fbbfcbf25db,0x534df2b6b094df3c,0xf02bbfb43df453df,0x3df2dbfb04df194d,0x3b90df294df0a15,0x59b1253dfa374df0,0xdf453df2e74dfe5f,0x5dc8184df6b52353,0x1f53df063dfb53df,0x2821573df5473df3,0xf28d84df194df6b8,0x92df002b73dfc73d,0x4df00a3f6d3d4df7,0x13dfc13dfbbf524c,0xa3f913dfe13dfa,0x4df9f13df6d692df,0xf116d6db13df94d,0x492dffe2df03301a,0xa0f199d13dfe13df,0x5515308d00113311,0xdf3023df8d1323df,0x3df8d0e138d13223,0x23df13423df0e152,0xdbc82828d3123131,0x3df282e4df3e4df8,0xdfa23007f4df0002,0xf8f4df33a1df1343,0x90df9f4df1038a0d,0xdf1ae4df003f4df5,0x32e4dfaf4df20123,0x250ff2df223df12,0xbf4df2212503acbc,0xf4df4320b4f3e4df,0xc8ac9d10044b0dfc,0xf4dfac828218d35d,0xdf50028d28af4dfb,0x33cbf25033b3df25,0x50e05ae12df623df,0x3d3da7035df7aa3b,0xa4b25df4a0a00a33,0x623df723df355300,0xb8f0aa330ea823df,0xf475df4b5755df00,0x75dfabc23df1533d,0x75df775df0fa0dfe,0x913dfabd43dfbbfb,0xc8d75df80f26a5df,0x303d63df0953df5d,0x25035a0dffa5df02,0xf2822a8820d5df82,0x3bbd8aa8228a7b5d,0xa52020c5dffda0e1,0xadf0df8315a6c10f,0x5a07b5df10fa13df,0xec53302cd003dfaa,0x814e2af23dfa50e0,0x3311af31df331e18,0x852a20d5df80e252,0xf822f5df82331e18,0x7b82d5df28221d5d,0xf22a33df0e8d73df,0x23dfe70df0e8e33d,0xdf1e73dfbd5f5df0,0x3df6f5df743df243,0x123dfa5f1073dff7,0xf083df1d5df7f5df,0xf9f5df943df1843d,0xf1773df183df2d5d,0x51103df333df673d,0x9d2454d90df223df,0xf22f5df822882211,0xf232125f5df27f5d,0x33df433df1e89f5d,0xf181331121243df2,0x173df726df4c323d,0xf2311043dff33df2,0xb82946df95cf143d,0x6df746df2d46df28,0xff46df928846dfa4,0x3dfae70df28dc810,0x82e46df056dfebb1,0xf2822356df828282,0xdf7b8556df82456d,0x5586e28e70df8d33,0xfa331122df0df0e8,0x1213e2af33df713d,0xf5e18332e83e15e2,0x13b0788dfa33043d,0x502496df0888df0e,0xdf0988df4b663df2,0xa312873dfc4f8b96,0xa88df643dfc13df,0xf7a4a1df633df21e,0xa0aa03ba00a7b88d,0xf643df3ea1a6df1e,0x3dfa33df8a4baa67,0x43df843df243df94,0x3311331e18188157,0x3df1273df0423df1,0xfc88df5244033f76,0xdf52095f30029c0d,0x2cf746dfd88df343,0x20846dfe88df4b15,0x1101946dff70df1e,0x37df0022cf04c8b2,0x9a7df43ff88df251,0x98dfe23df237df00,0x4b2137df20a46df0,0x7df0a0a90df198df,0x6df298dfd23dfab6,0x7df377df002cf2b4,0x294f398df22533,0xcbf25437df0037df,0xf00242f040f498df,0x598dff23df52537d,0x7a7df022cf0c46df,0x6df698dfe63df250,0x798df7aa1506f0d4,0x30a00a1141f41fa7,0xa0e1a133aa991a03,0x330023041f898df,0xdf2b0df998df3325,0xf3643dfb18df06d2,0xdf623df923dfe13d,0xd2c5cf04280dfa98,0xa7b98df7aaa23df0,0x401aa00a1161f61f,0xdf11331151aa9904,0xb52350027c0dfc98,0xf1cd98df1cb73dfc,0xfe1fababcbcbb33d,0x37dfc43df0e0153d,0x2e7df05c5c837df6,0x733dff53df07e2df,0x5c5cab033df443df,0x53df5f2df373dfab,0xdf0cbe98dfd13df2,0x3f7e7df0026c0937,0x3df136f473df250f,0xa37df0a4ff98df25,0x43df520bf7df0250,0x4e46df0a8dfbbfd,0x1f46dfcd203df22,0x90df1a8df20e1dc8,0xf125026c0b37df09,0x60fc37df030f2a8d,0x4406b3a8df520250,0xae43df25330d0020,0x2400440f0f4a8df,0x4d80df5a8df2533,0x25004dbeb1520240,0xe20056df6a8df520,0x7a8dffbc73df6b10,0x81f336b6bc33dffb,0x513df3c3c737df00,0x33df063dfff7df04,0x33df543dfc8fc8f8,0xdfe43df0e33c3c31,0xf0fa78a8df7aa723,0x904401aa00a11f0f,0x9a8df113311a1aa9,0x73dfa0858df156df,0xfa7aa8df7aa4baaa,0x330a00a1a1131f31,0x70ea133aa11a1990,0x56df5e0dfa7ba8df,0x858df0a00a3b0ea2,0xa333df3ea163df0a,0x3dfc4f80eaa73dfa,0x53df753df553dfa5,0xf993311558822556,0x50e28825a1df853d,0x2568df25522468df,0x88e70df83c0df211,0x33117b553df3c0df,0xf5553df8dc253fbd,0xf5dc8a68df4c653d,0x68dfed0df15fb23d,0x53df753df8dccc24,0xbdc8568df6b0df5a,0xf163dfecf613df57,0xdc52b68dfd0f303d,0xc87b090df5c53df8,0x68df23e2df3d353d,0x95d53df853df8dcc,0xe53df18dcdb823df,0xdf5263df478dfbd5,0x2378df00eb0df363,0x251df8800bb4e2a0,0xd33df81e3551122a,0xfc63df263dff63df,0x221155880055363d,0x63dfc63df356df33,0xe21217e25f63df3e,0x1df3e19a9c01df1,0x1a33463df1e1933c,0x73df20456df10f1e,0x556df81e21403dfa,0xdf88235252478df2,0x973df1e1ee2df263,0x8300a300a3055a85,0xdf8553113133223a,0x73df3673df315e33,0x13963df3a5f83817,0x1e230e21131e130e,0xe3a63dfa35580e3,0xf30e20022032e211,0x3553663df833731d,0x3e31df1e212e2113,0xe13b63df3763df83,0x8df24c82f70df7d3,0x8df098dfd88df269,0xa928dc8cd20f28e8,0xa8df6a8dfdbf13df,0x7bd73df3e8282820,0xb151e73df7b083df,0x181e11e8183df337,0xdf33f73df1e18338,0xdf7aa523df2e1c23,0xa1161f61fa7ca8,0x311a1aa9904401aa,0x81e20e12117e2113,0x83df1e183383e11e,0x1e11e01e21e1a332,0x21520d2de01e15e0,0x683df0983df20d0d,0xf1683df0d2783df2,0x583df1e0111f9911,0x1751df11e0e83df0,0xe01e1006d996d8e0,0x1e192d0df92d0df7,0xdf992d0df2e011e0,0xe01e100fe01e12d0,0xd00250e02282e013,0xb21e010da102a990,0xe0199109007b9927,0x29290e200990e091,0xf1e911f0e28956df,0x301991900883df11,0x23f83df0d2520103,0x1e10031f77a0d23,0x7e01e19801df9a5e,0xe25968df2920b0e2,0xa83df11f1e911f0,0x2956df0330199190,0x1f002278df0e0200,0x7b1e010da1029a91,0x1e11e07b2927b99,0x7b29297b1e01e17e,0x83df330e1911911f,0xf8810f033091090b,0xd910f3e01e11e010,0xdf2284e02e15e090,0xf10f1250e1211278,0x83df683df190d910,0x3301f83df2100d0c,0x1e15e01e11e01e20,0x337b232037b9de0,0x200253031314e030,0x33e093310f030e0,0x32031f83df203131,0x311f941df1d83df2,0x1df99a11e015e093,0xafe01e15e01e180,0xb1e15e07b667b1e1,0xb997b1e15e07b997,0xb660b5e01e1de07,0xdf00ef2df00e1001,0xf19905500110037,0x93df33110d593df1,0x3df7dc6011393df6,0x95b50e95b7b3df8b,0x3df9e3f5b0554df7,0x7df91ad6993dfc9,0xf0e25b0b77b07dfc,0x3df0779925520be3,0xa93df4938df4b9,0xebdc6439fd93df99,0xc6905b5005b909bc,0x5b6cf6b3df9b3dfd,0x90096cf5b50e0599,0x3df99556cf665b00,0xf04feb3dfcb3df8a,0xf5b5b6cf5b9b7a3d,0xdf9a3df9b6a3df6c,0xebdc603bc04507a1,0xc75df70e93df909,0xf9ab3df0b3df5dc6,0x486dfc4f0e28022d,0xc4f8c4f005500caf,0xa3df55c4f1e8c4f8,0x6a3dfca3dfba3dfd,0xfea3df8a1dffa3df,0xcc0e09097799122d,0xd0df99dd0df96699,0x3df5b9ccca3df55d,0x4f00772df908b9db,0x73b3df9bb3dfdc6e,0x51b3df6dc5005b90,0xa3df040d93df75b9,0xb3dffa3df6dc9004,0x3df9222df9a3df52,0xceb5cf045004ebaa,0x55009905cfeb96d,0xf5cfebeb5cfeb2c0,0xf552cea3dfeb665c,0x4f5b3df9a1df3b3d,0x5950090292000e90,0x55015519000a3df0,0xf11f1e911f990d90,0xdffb3df0e90d0c3d,0xabe24df58f91c3,0x5df0e44df864df34,0xcfcc3dfab4d5dfaf,0xf0326df20e26df07,0x646dfabc36df2c3d,0xf6dfab4f6dfd56df,0xbc6df0c6dfeb6df9,0x500b6df6df007df,0x600b6727dfe17df,0xf2505c3dfcd7df0b,0xb0fb088f2050058d,0x8df0e0ac6df03c06,0x200fe7df0f7df023,0xfc3df2d3df309ba3,0x30d7df300ea0bb31,0xaa3305500b660b0e,0xfc3df0e51d3df0,0xf5d3df306b7341e3,0x10e3405df3704d3d,0x25520b000b7704c3,0xd3df40b47cf07733,0x4df964df351e3004,0x1d08d3dfad3df045,0x197df3133015df3,0xb660b7d3dfbd3df,0xdf01dbd3df332002,0x233008d3df0e29d3,0xab0102a4df4a4df3,0xa2df5b4dfb80df0,0x2dffb4df08fb80df,0xf0ed3df00bb4dff7,0xe0dd3df3e0abfc4d,0xc4dfa3f6d996d010,0xdf0e0cb4df082df0,0x5e011e0fc4df0ed3,0x738cfce3df330e01,0xfd3df00b2df1e4df,0x334f733b6f08e3df,0xe4df18f4dca1dfa3,0x1bd6f924df07c6f8,0x4301011e010030e0,0xdf6b0ac70010e300,0x462df035f02e3]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3:=[[w5,w14,w0,w2,w3,w15,w4],[w5,w14,w0,w2,w3,w6],[w5,w102,w0,w2,w3,w1,w4],[w5,w102,w0,w2,w3,w4],[w5,w118,w0,w2,w3,w1,w4],[w5,w118,w0,w2,w3,w4],[w5,w22,w0,w2,w3,w1,w6],[w5,w22,w0,w2,w3,w4,w6],[w5,w22,w0,w2,w3,w6],[w5,w93,w0,w2,w3,w1,w4],[w5,w58,w0,w2,w3,w1,w4],[w5,w39,w0,w31,w2,w1,w4],[w5,w39,w0,w2,w38,w1,w4],[w5,w39,w0,w2,w1,w10],[w5,w39,w0,w2,w1,w6],[w5,w123,w0,w2,w3,w4],[w5,w173,w0,w2,w1,w4,w7],[w5,w104,w0,w2,w1,w4],[w5,w27,w0,w31,w3,w1,w4],[w5,w27,w0,w2,w20,w1,w4],[w5,w27,w0,w2,w3,w1,w10],[w5,w27,w0,w2,w3,w1,w6],[w5,w362,w0,w2,w1,w4],[w5,w63,w0,w2,w3,w1,w4],[w5,w34,w0,w2,w3,w1,w10],[w5,w34,w0,w2,w3,w1,w6],[w5,w167,w0,w2,w20,w1,w4],[w5,w167,w0,w2,w3,w1,w6],[w5,w194,w0,w2,w3,w1,w6],[w5,w283,w0,w2,w3,w1,w4],[w5,w284,w0,w2,w3,w1,w4],[w5,w67,w0,w9,w2,w3,w4],[w5,w67,w0,w2,w3,w4],[w5,w19,w0,w9,w3,w1,w4],[w5,w19,w0,w2,w3,w18,w4],[w5,w19,w0,w2,w3,w1,w10],[w5,w19,w0,w2,w3,w1,w6],[w5,w19,w0,w2,w1,w4,w17],[w5,w195,w0,w2,w3,w1,w4],[w5,w41,w0,w2,w3,w1,w10],[w5,w41,w0,w2,w3,w1,w6],[w5,w47,w0,w2,w3,w1,w10],[w5,w47,w0,w2,w3,w1,w6],[w5,w233,w0,w2,w3,w1,w6],[w5,w234,w0,w2,w3,w1,w6],[w5,w369,w0,w2,w3,w1,w4],[w5,w492,w0,w2,w3,w1,w4],[w5,w370,w0,w2,w1,w4],[w5,w0,w106,w2,w3,w18,w4],[w5,w0,w106,w2,w3,w1,w10],[w5,w0,w106,w2,w3,w1,w6],[w5,w0,w106,w2,w1,w4,w17],[w5,w0,w184,w2,w3,w4],[w5,w0,w51,w2,w3,w1,w4],[w5,w0,w51,w2,w1,w4],[w5,w0,w9,w31,w3,w1,w4],[w5,w0,w9,w2,w20,w1,w4],[w5,w0,w9,w2,w3,w1,w10],[w5,w0,w9,w2,w3,w1,w6],[w5,w0,w9,w2,w3,w21,w4],[w5,w0,w9,w38,w3,w1,w4],[w5,w0,w9,w16,w3,w1,w4],[w5,w0,w9,w3,w1,w15,w4],[w5,w0,w178,w2,w1,w4],[w5,w0,w94,w2,w3,w1,w4],[w5,w0,w36,w2,w3,w1,w10],[w5,w0,w36,w2,w3,w1,w6],[w5,w0,w323,w2,w3,w1,w4],[w5,w0,w31,w2,w20,w1,w4],[w5,w0,w31,w2,w3,w18,w4],[w5,w0,w31,w2,w3,w1,w10],[w5,w0,w31,w2,w3,w1,w4],[w5,w0,w31,w2,w3,w1,w6],[w5,w0,w31,w2,w1,w4,w17],[w5,w0,w31,w3,w1,w15,w4],[w5,w0,w379,w2,w3,w1,w4],[w5,w0,w115,w3,w1,w4],[w5,w0,w128,w2,w20,w1,w4],[w5,w0,w128,w2,w3,w1,w6],[w5,w0,w151,w2,w3,w1,w4],[w5,w0,w151,w2,w3,w1,w6],[w5,w0,w88,w2,w3,w1,w4],[w5,w0,w55,w2,w3,w1,w4],[w5,w0,w239,w2,w3,w1,w4],[w5,w0,w2,w325,w3,w1,w4],[w5,w0,w2,w384,w3,w1,w4],[w5,w0,w2,w38,w20,w1,w4],[w5,w0,w2,w38,w3,w18,w4],[w5,w0,w2,w38,w3,w1,w10],[w5,w0,w2,w38,w3,w1,w6],[w5,w0,w2,w38,w1,w4,w17],[w5,w0,w2,w107,w3,w4],[w5,w0,w2,w44,w3,w1,w4],[w5,w0,w2,w82,w3,w4],[w5,w0,w2,w186,w3,w1,w4],[w5,w0,w2,w16,w3,w18,w4],[w5,w0,w2,w16,w3,w1,w10],[w5,w0,w2,w16,w3,w1,w6],[w5,w0,w2,w16,w1,w4,w17],[w5,w0,w2,w20,w12,w1,w4],[w5,w0,w2,w20,w3,w1,w10],[w5,w0,w2,w20,w3,w1,w6],[w5,w0,w2,w20,w1,w10],[w5,w0,w2,w20,w1,w10,w4],[w5,w0,w2,w20,w1,w6],[w5,w0,w2,w121,w1,w4],[w5,w0,w2,w30,w3,w1,w4],[w5,w0,w2,w30,w1,w4],[w5,w0,w2,w62,w3,w1,w4],[w5,w0,w2,w62,w1,w4],[w5,w0,w2,w35,w3,w1,w4],[w5,w0,w2,w35,w1,w4],[w5,w0,w2,w12,w3,w1,w6],[w5,w0,w2,w12,w3,w1,w7],[w5,w0,w2,w42,w3,w1,w4],[w5,w0,w2,w42,w3,w1,w6],[w5,w0,w2,w96,w3,w1,w4],[w5,w0,w2,w163,w3,w1,w4],[w5,w0,w2,w97,w3,w1,w4],[w5,w0,w2,w26,w3,w1,w4],[w5,w0,w2,w26,w1,w4],[w5,w0,w2,w26,w1,w4,w7],[w5,w0,w2,w3,w18,w1,w6],[w5,w0,w2,w3,w18,w25,w4],[w5,w0,w2,w3,w18,w15,w4],[w5,w0,w2,w3,w18,w6],[w5,w0,w2,w3,w132,w4],[w5,w0,w2,w3,w180,w4],[w5,w0,w2,w3,w181,w4],[w5,w0,w2,w3,w1,w84,w4],[w5,w0,w2,w3,w1,w10],[w5,w0,w2,w3,w1,w10,w50],[w5,w0,w2,w3,w1,w10,w25],[w5,w0,w2,w3,w1,w10,w411],[w5,w0,w2,w3,w1,w10,w15],[w5,w0,w2,w3,w1,w10,w297],[w5,w0,w2,w3,w1,w10,w6],[w5,w0,w2,w3,w1,w10,w75],[w5,w0,w2,w3,w1,w10,w45],[w5,w0,w2,w3,w1,w10,w7],[w5,w0,w2,w3,w1,w406,w4],[w5,w0,w2,w3,w1,w262,w4],[w5,w0,w2,w3,w1,w60,w4],[w5,w0,w2,w3,w1,w182,w4],[w5,w0,w2,w3,w1,w174],[w5,w0,w2,w3,w1,w53,w4],[w5,w0,w2,w3,w1,w85,w4],[w5,w0,w2,w3,w1,w338,w4],[w5,w0,w2,w3,w1,w25,w6],[w5,w0,w2,w3,w1,w1045],[w5,w0,w2,w3,w1,w21,w4],[w5,w0,w2,w3,w1,w133,w4],[w5,w0,w2,w3,w1,w15,w6],[w5,w0,w2,w3,w1,w584],[w5,w0,w2,w3,w1,w267,w4],[w5,w0,w2,w3,w1,w33,w4],[w5,w0,w2,w3,w1,w4,w199],[w5,w0,w2,w3,w1,w4,w212],[w5,w0,w2,w3,w1,w4,w90],[w5,w0,w2,w3,w1,w4,w72],[w5,w0,w2,w3,w1,w4,w6],[w5,w0,w2,w3,w1,w4,w213],[w5,w0,w2,w3,w1,w4,w160],[w5,w0,w2,w3,w1,w4,w166],[w5,w0,w2,w3,w1,w4,w225],[w5,w0,w2,w3,w1,w4,w189],[w5,w0,w2,w3,w1,w4,w70],[w5,w0,w2,w3,w1,w4,w108],[w5,w0,w2,w3,w1,w4,w418],[w5,w0,w2,w3,w1,w4,w66],[w5,w0,w2,w3,w1,w4,w7],[w5,w0,w2,w3,w1,w199],[w5,w0,w2,w3,w1,w212],[w5,w0,w2,w3,w1,w90],[w5,w0,w2,w3,w1,w6],[w5,w0,w2,w3,w1,w6,w75],[w5,w0,w2,w3,w1,w6,w417],[w5,w0,w2,w3,w1,w6,w45],[w5,w0,w2,w3,w1,w6,w419],[w5,w0,w2,w3,w1,w6,w7],[w5,w0,w2,w3,w84,w4],[w5,w0,w2,w3,w60,w4],[w5,w0,w2,w3,w85,w4],[w5,w0,w2,w3,w21,w4],[w5,w0,w2,w3,w267,w4],[w5,w0,w2,w3,w33,w4],[w5,w0,w2,w18,w1,w17],[w5,w0,w2,w71,w4],[w5,w0,w2,w1,w10,w17],[w5,w0,w2,w1,w263,w4],[w5,w0,w2,w1,w25,w4,w17],[w5,w0,w2,w1,w15,w4,w17],[w5,w0,w2,w1,w4,w74],[w5,w0,w2,w1,w4,w66],[w5,w0,w2,w1,w6,w17],[w5,w0,w2,w1,w74],[w5,w0,w116,w3,w1,w4],[w5,w0,w3,w1,w172,w4],[w5,w79,w2,w3,w1,w4],[w5,w23,w2,w3,w1,w4],[w5,w64,w2,w3,w1,w4],[w5,w2,w187,w3,w1,w4],[w5,w2,w3,w1,w171,w4],[w353,w0,w2,w3,w1,w4],[w354,w0,w2,w3,w1,w4],[w249,w0,w2,w3,w1,w4],[w218,w0,w2,w3,w1,w4],[w24,w14,w0,w2,w1],[w24,w28,w0,w2,w1],[w24,w27,w0,w2,w1,w4],[w24,w19,w0,w2,w3,w1,w4],[w24,w19,w0,w2,w1,w4],[w24,w41,w0,w2,w1,w4],[w24,w0,w9,w2,w1,w4],[w24,w0,w2,w16,w3,w1,w4],[w24,w0,w2,w16,w1,w4],[w24,w0,w2,w3,w1,w25,w4],[w24,w0,w2,w3,w1,w15,w4],[w24,w0,w2,w3,w1,w7],[w24,w0,w2,w1,w10],[w24,w0,w2,w1,w171,w4],[w24,w0,w2,w1,w25,w4],[w24,w0,w2,w1,w172,w4],[w24,w0,w2,w1,w15,w4],[w24,w0,w2,w1,w4],[w24,w0,w2,w1,w4,w75],[w24,w0,w2,w1,w4,w45],[w24,w0,w2,w1,w4,w7],[w24,w0,w2,w1,w17],[w24,w0,w2,w1,w7],[w24,w0,w1,w172,w4],[w24,w2,w1,w171,w4],[w449,w0,w2,w12,w3,w1,w4],[w113,w0,w2,w3,w1,w4,w7],[w356,w0,w2,w12,w3,w1,w4],[w219,w0,w2,w3,w1,w4,w591],[w219,w0,w2,w3,w1,w4,w7],[w14,w78,w0,w2,w3,w1],[w14,w58,w0,w2,w20,w3,w4],[w14,w58,w0,w2,w3,w1,w4],[w14,w63,w0,w2,w3,w1,w4],[w14,w34,w0,w2,w12,w3,w1],[w14,w81,w0,w2,w3,w4,w7],[w14,w19,w0,w9,w3,w1,w4],[w14,w19,w0,w2,w20,w3,w4],[w14,w19,w0,w2,w12,w3,w1],[w14,w19,w0,w2,w3,w4,w7],[w14,w47,w0,w2,w12,w3,w1],[w14,w196,w0,w2,w3,w4,w7],[w14,w86,w0,w2,w3,w1,w4],[w14,w0,w51,w2,w3,w1,w4],[w14,w0,w185,w2,w3,w4],[w14,w0,w9,w16,w3,w1,w4],[w14,w0,w9,w3,w1,w15,w4],[w14,w0,w94,w2,w3,w1,w4],[w14,w0,w36,w2,w12,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_3 : LevelN true s10_T 6 s10_d_6_3 := levelStep_fast (nl := 1881) (nx := s10_x_5) (decHints s10_P 3204 [0x3df854df6f4df03b,0x2b02be7f073f3e,0xf8e4df8e0df8e0df,0xe0744df5e03182d,0xe30405df30405b13,0xf3df338866040600,0x32f3df4705df43,0x15df30509b33003,0xdf33558805050330,0x30036f3df447f3,0x2e0402b01e30e033,0xdfa15dfa8f003033,0xd15dffb2dfa8f1a2,0x30e033b15df75f,0x5df276f32b32b003,0x20655dfbb2290f46,0xf55df065df2cc050,0xa5df9f3dfdbf6b5b,0x9a5dfa14dfa65df8,0xdf3df424dfb65df,0xfae0dfae0dfca5df,0xab3e0300f7fb65d,0xfae0dfab00174df0,0x5df85fda5df3ef3d,0xe3974df5e31e0a6,0x6f84f84f00851df,0x42e013e02b00106f,0xf99acf002b58f100,0xfe2f9a5df1c2dfac,0x5df3ef3df0e08a5d,0xca5df0df3df3da,0xdf3974df3ff3df11,0x5df529b7d0df1cf3,0xb5df0010a8b5df9b,0xc9f3df1c24dfdbfc,0x5df5cabe1fec5df5,0xdfb54df2bcb5df8b,0xc381ffc5df3c0524,0x24df064df09b5df3,0x4df0e02211e02b6,0xffc5df114e010e02,0x94df3bf5df10ec5d,0xfab1a0dfcf5dfcb3,0xf048fef5df6b494d,0xce2dfff5df01a64d,0xff5df3c814df2b00,0xbd5df9d5df3c081f,0xdfcf5df11714df2b,0xff5dfef5df00bf5,0x1a3b306df2122b10,0x3404df11224cf4cf,0xe01e1304df3906df,0xdfe16df522f26df1,0x36df604df6b00d16,0x14df0226df1b2df0,0x1c2b2df136df1c73,0x14df0426df91f28f,0xffb5b2df236dffb4,0xdf2b326dfe0f3c2d,0x14df003526dfa514,0x236df77c4c2df296,0xcab0ecb106b136df,0xb114dfc54df2bcb1,0xdf364df06bfb30e6,0xabe36df3d36df214,0x4df2b00aa2df6b0,0xb736df6bfb00e6b9,0x6dfe36df11804df2,0x11e02b1006b0e0d3,0xe0904df0e07b7b66,0xb1ccb7c56df4e010,0x56df6bfb6be56dfc,0xf118817669f56dfd,0x114df3366df3214d,0x100e15b5b7c5b11,0x6df1215b337c7c0e,0x121667717b66dfe6,0x514df2c3df772212,0xbf66df076df414df,0x331771621df5b7c5,0xd3df314df713df7c,0x586df686df59b2f,0xdf9b886df01d14df,0xab5c5b6dfe1f1d24,0x54df2b586dfa86df,0x3c6b6df81f304dfd,0x886df686dfb86df3,0xf00e2404df664df0,0xdfb86df259b1986d,0xdf552ad8f74dfa86,0x4df096df196dfc86,0xc96df00116a3df28,0x2e07c887c01996df,0x814df0e04b554b01,0xf114e010e0ba6df0,0x6f6df105b6df6b6d,0x3290f4d2ab7f6df3,0xb6dfdb6df2854df0,0x51c6dfeaf38f5caf,0xf3c0c6df1c6df9b2,0xa0c6dfdb6dffaf7b,0x5914df3c6df4c6df,0x4df6c6df8c6df9b2,0xc6df0bf2290f52c1,0x779928825b665b0a,0xf0d6df124df3c3df,0xc6df024df26f1d6d,0xf224df9779ec6dff,0x900e3dff14df1b1d,0xf6df01b64df480df,0xb6b594df00392df8,0x28d6df0502204df2,0xf06b5b6d6df7d6df,0xf6df81f454df004d,0xdfcb6df9d6df03c8,0x4df2b6b694df6d6,0x6dfcd6df26c05021,0x4d0004df06b5bbd,0x503e6df4e6df2c22,0x6dfce6df882df220,0xe06f6df7f6df11be,0xdf4d52b1008f6df0,0x6dfff6dfad2dfaf6,0xc6df5cbd2df4dcf,0xced2dfef6dfaf6df,0xdf6df1a0df1c6df3,0x324df207df107dfa,0x24df624df0e14d55,0x515bad61e011a7c5,0x6717a07dfd07df91,0x7df3824df0e17556,0xf331e011724df381,0x7dfc17df959b0e2d,0xb3df0627df019bb1,0xc1e2dfcb1c782f0f,0xfb17df1c1c993df5,0xfb7a3df724df827d,0xfbc93df3c2e2df6b,0x24df727dfc17dffb,0xd93df3e2df8a3df8,0x9a3df3927dfd17df,0x1e24df158f0109,0x60dfb60df32b3e03,0x333e01bfaf6dfb,0xdf11b31e0abf64df,0x6dfbc2df1e0ab074,0xf4e3ab32b2b32bdb,0x30e011e0eb6df95,0x737df0252cc4e010,0xfe74df2aa0a637df,0xc3dfaa120202b14d,0x937df134df534df4,0x1504df184df837df,0x61e3df034df330aa,0x147df247df060b7d,0xb7b480df665b7707,0x4df5c3df77160607,0x47df447df834df93,0xe3df734df3307713,0xff47df0525c6df52,0xb7c7c3b3b03bc47d,0xb3b15050c14df559,0x557df457dfd34df3,0x4df17c9bc34df13f,0xe3dfb34df3303be3,0x2b864df30042b03,0x102b10e02b130e01,0xf2b2b0303002b00,0x5b01a0487df31219,0x19b0170a87df3141,0xe01964df0297df15,0xf40f40f2e0b97df0,0x140e0a82dfbf6d,0x4df1f34df44144df,0xb0014040e0110024,0xf384df6b794df002,0xf003ed3df2b583d,0x734df76b4c7df02,0x5c7df0f48dfc64df,0x80dfb34df3b683df,0xbfa80df4bfc56dfa,0xfb6dfb82dfcf6df9,0xb0031e02b6e02b03,0xa1122380df380df2,0x4df48c7df4944df1,0x188660033001e184,0xf4bc7df4b44df171,0x33001e17c5ba44d,0x4df1764df1155880,0x11c44df4fc7df4d4,0x7df3090f02003300,0x2dfd56dfcb00e30d,0xf2bfdf6dfe1fcb3a,0xab2b02b0e0ab0c6d,0xc00abdd3df02b5e0,0xdf0cb0cb118dfcb1,0xccb518dfcb1c0834,0xcea2dfa44dfcbcb1,0xc0e1fe18df6c6df5,0xf7c6df5c0c34df05,0x5d7df5c5ce1f228d,0x3df303793dfc44df,0x1c4d3df41e0ab0ed,0xf42f3dfa44dfcb1c,0x4df5d7df5c5c8d3d,0x34df11e046f3dfc4,0x5001cb7f7df4300f,0x5a50015d7dfaf7df,0x24df6d7dfef7df20,0xdf0008df2e0dbfac,0x1df7b7b601df0f24,0x1e0a24df25c5c260,0x4e0a24df1e02b02b,0x8d7df808df05b027,0xb08df0b06d0f6099,0xc08df3e00e9ad7df,0xf2b6b06b6bfb0900,0xb665b2b934dfcd7d,0x2b02b1e097b887b5,0x8df50221d4e091e0,0x9b3bd24dfed7df81,0xc0a34df0c18df3e0,0x2b3c081f8c8c6df3,0x7c887c2bd34df88f,0x2b1e0b24df9b559b,0x14e0b24df1e02b0,0xe02b0e02b10102b,0x58f0e24df0238df,0x90f4e7df446c3df,0x4e3df444df303302,0x7df447c3dfde3df0,0x544df30330406b5e,0x8c3df0f3df05e3df,0x30330509b6e7df44,0x4f3df06e3df644df,0xdf3030509b7e7df4,0xe0103300409b07e3,0x301f7df2490f041,0x408e7df4de3df10,0xf9e7df401132f7df,0xdf3033f7df443d3d,0xf446b04fe3df18e3,0xf40f3df100304f7d,0x1135f7df040ae7d,0x100308f7df549b04,0xdf040ce7df44f3df,0xb050de7df40139f7,0x41e058f33e04019,0x9b7c887c0058f32e,0x1d3df1da1f339b55,0x1f304e7df042b42b,0xe3df444df0e3a1fa,0x7337b887b5b665be,0x5e7df042b42b6b7,0x1f3df544df0e3773,0xc20d0df7b7b0d0df,0x42b9d3dfaa3323c3,0xe3aa306e7df042b,0x56df6b5f3df644df,0xdfef6df81f6b5bfe,0x32e0331c6dfd82,0xdf445d3df02b00e3,0xf6b3f3dfb44df7f7,0x2bb44df7f7dfbe7d,0x4dfaf7df44ad3df0,0xe7df454df7f3dfd4,0x4df704df6baf7dfe,0x144df12b40e02bd4,0x23322c3fc3f002b,0xf4d38df4954df020,0x559b000e3003754d,0x64df05005ac24dfa,0xdfaa00aa9bb54df0,0x88a11df665b002b1,0x48df364df0600699,0x9c54dfc2f648df4,0xf70f0049f770df90,0xdf2d14dff74df270,0xf664df020023bd24,0x54df22fd48dfa48d,0xe34df604df284dfd,0xdf004b1df3b3b00,0x82dfff6df6e0df6e,0x2b3e013e02b1e01e,0x2df007df30f30f00,0x864df4e0e24dff8,0xdf6d2df4e0244df0,0xf0e0ab002b02b2c6,0x8f3df0034e03c64d,0xdfbb0df99bb0df00,0x914dfdaf324dfab2,0xd64df03e64df31e0,0x1e19bb0df9bb0df,0xdf011003301e1033,0x2a0df93ff56df2a0,0x6df092df107dfabf,0x34e0f64df03003c,0xe01df1e0d64df0ab,0x2e074f207dfe01df,0x64df3558df3274df,0x4df0ab0ab0011b1f,0xc64df358df1ab1f6,0xa9c6df0574df301,0x1e0774df301458df,0x1100330033003033,0x11b0074df31e0100,0xf8d2df11000e1010,0x8df3274df2e04c6d,0x3e64df1e3001e355,0xdfcb0df99cb0df1e,0xa14dfc1f424dfbb2,0x174df03974df31e0,0x1e19cb0df9cb0df,0x5b011003301e1033,0x57be5f5be5f0e65b,0x74df9c3df77997b5,0xdfd8f168df068dfc,0x779e58dff58dfb74,0xa74df5b1dfd74df9,0xb0e017c887c9e3df,0x78df0384df09b559,0x65b009b12e011e0c,0xac3df779928825b6,0xf488df388df984df,0x88df288df684df24,0xf6b1dfb84df97791,0x25b665bae3df584d,0x94dfbc3df7799288,0xdf71f7a8df3a8df0,0xb5bd98dfe98dff84,0x94df97797cc84df5,0xbe3dfe84df7b1df2,0x17117b557b5b665b,0x9b8df3494dfcc3df,0x4b8df5b8df394df3,0x3df1331170e15b5b,0x1e095b665b2882ce,0x5b3e0db8df0594df,0xe017b887b4e095b,0x8df0794df05b665b,0xb005b12e011e01c,0xf01000e120020b66,0xc7c00a94df44b94d,0xb000b331e19b9b7,0xd94df01000e12552,0xb5b7c5b00c94df44,0xb660b33117c7c115,0xa4df01000e105500,0xfa0f9900f94df440,0x5500b660b331e1a0,0xdf555c0100110010,0xc813df5a4df002a4,0x1df10cfe01e35c5,0x7fe05e19901df99,0x4df9d0df0e0ac4df,0xdfabca4df9d0dfda,0xa4dfabab9d0dfea4,0xe02022e0ab913dff,0xfbc4df1006d996d2,0x1e00d4df0a0f01a0,0xa13dfa0f01fa0f,0x5207b2df0200b4df,0x4df6b4df009326df,0x9ca4df4b4df01f2b,0xf01f0f2df06b2df0,0x916d0e93b4df4b4d,0xe03e96d0e9033019,0x1f9a0f94e00b00b2,0x1e01d4df09019910,0x50e053e0900996d9,0xdf9b4df96d96d2e0,0x1a3fdc4df1002b4,0xdf1e02d4df07b4df,0x8b4df00c13dfab4,0x7df0500a3df5260b,0x4dfa0f9b4df96d72,0xdf3c4df09f09001c,0xdfa0f3f2df96dda4,0x2c4df3c4df090f93,0x9910e96d6d4e96d9,0xb990981df3930091,0xdcd7df060ca2df60,0xfcc4df0905c4df96,0x8f050ef2df52ea4d,0xf06c4dfa0fab4df8,0x100fa4dfec4df0a0,0x9b0df1e09a4df0,0x1010b4df008b4df9,0xf02fe030e07c4df0,0xdfb80df2c4dfb80d,0xbb80df8c4dfab3b4,0xd13df9c4dfab1e0a,0x96dae0ac4df3e0ab,0xf9901f3e01e196d,0x906bf96d2e02e1a,0x91196d8c4dfcc4df,0x191a0f9901f330e1,0xd9a0f901f8e03301,0xe02e13e01e196d96,0xf0df2dfa0f4f2df2,0xd999c4dfec4df0a0,0x1330e1a0f1196d96,0x96d01fe033011a0f,0x13e01e11e01e196d,0x30e0300336d96e0,0x30313103a0f3301f,0x300339336d033e0,0x338e0303131030e,0x33db4df03309336d,0xdfce013e0100a0f,0xb4df3d0df3c4df3d,0x3e033d0dfcc4df34,0xf9e03e13dfec4df3,0x9b0dfaa4df0ba4d,0x10592df02f2df09,0xb0df003007a4df01,0x9b0df1e199b0df99,0x4df33eb4df1e1933,0xf901f1e103fe01b,0x7fe01001e11e09a,0xe11e001f9901f1e1,0x8d4df00b95e01001,0xd4df30022cf5e049,0xf2e041e0409d4dfa,0x3030303011e0bd4d,0x4dfbe0df13e012e0,0x38a0dfdf4df001cd,0x1030acbc23203010,0xf1106df3100e3030,0x51123df590dfef4d,0x4df0c16df700b4f4,0x14f4df8b1dfac07e,0xf4e4df005f4df703,0x4df40425e4dfde4d,0x3100e30306143f6e,0xb2df172c3df3030,0x13664e4dffd3df30,0xdf0e18dbc1e17322,0xad835e4df1141fd4,0xb239b1dff86df700,0x2dfab1df00396df3,0x1423df00e3030032,0x1307df13]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4:=[[w14,w0,w31,w2,w3,w1,w4],[w14,w0,w88,w2,w3,w1,w4],[w14,w0,w55,w2,w3,w1,w4],[w14,w0,w55,w2,w3,w4,w7],[w14,w0,w2,w44,w3,w1,w4],[w14,w0,w2,w16,w20,w3,w4],[w14,w0,w2,w16,w12,w3,w1],[w14,w0,w2,w16,w3,w4,w7],[w14,w0,w2,w20,w3,w100,w4],[w14,w0,w2,w20,w3,w89,w4],[w14,w0,w2,w20,w3,w25,w4],[w14,w0,w2,w20,w3,w15,w4],[w14,w0,w2,w30,w3,w1,w4],[w14,w0,w2,w62,w3,w1,w4],[w14,w0,w2,w35,w3,w1,w4],[w14,w0,w2,w12,w3,w1,w25],[w14,w0,w2,w12,w3,w1,w15],[w14,w0,w2,w42,w3,w1],[w14,w0,w2,w3,w1,w60,w4],[w14,w0,w2,w3,w1,w53,w4],[w14,w0,w2,w3,w1,w85,w4],[w14,w0,w2,w3,w1,w21,w4],[w14,w0,w2,w3,w1,w72],[w14,w0,w2,w3,w1,w6],[w14,w0,w2,w3,w1,w166],[w14,w0,w2,w3,w53,w4],[w14,w0,w2,w3,w25,w4,w7],[w14,w0,w2,w3,w15,w4,w7],[w14,w23,w2,w3,w1,w4],[w14,w64,w2,w3,w1,w4],[w250,w0,w2,w3,w1,w4],[w450,w0,w2,w3,w1,w4],[w307,w0,w2,w3,w1,w4],[w102,w28,w0,w2,w3,w1,w4],[w102,w0,w2,w20,w3,w4],[w102,w0,w2,w12,w3,w1,w4],[w102,w0,w2,w3,w1,w32,w4],[w102,w0,w2,w3,w4,w7],[w176,w0,w9,w2,w3,w1,w4],[w176,w0,w2,w3,w1,w4],[w118,w28,w0,w2,w3,w1,w4],[w118,w0,w2,w20,w3,w4],[w118,w0,w2,w12,w3,w1,w4],[w118,w0,w2,w3,w1,w32,w4],[w118,w0,w2,w3,w4,w7],[w22,w34,w0,w2,w3,w4],[w22,w19,w0,w2,w3,w1,w4],[w22,w19,w0,w2,w3,w4],[w22,w47,w0,w2,w3,w4],[w22,w0,w836,w2,w3,w4],[w22,w0,w36,w2,w3,w4],[w22,w0,w871,w2,w3,w4],[w22,w0,w2,w888,w3,w4],[w22,w0,w2,w16,w3,w1,w4],[w22,w0,w2,w16,w3,w4],[w22,w0,w2,w3,w18],[w22,w0,w2,w3,w18,w1],[w22,w0,w2,w3,w1,w25,w4],[w22,w0,w2,w3,w1,w15,w4],[w22,w0,w2,w3,w1,w6],[w22,w0,w2,w3,w25,w4],[w22,w0,w2,w3,w15,w4],[w22,w0,w2,w3,w4,w6],[w22,w0,w2,w3,w4,w75],[w22,w0,w2,w3,w4,w45],[w22,w0,w2,w3,w4,w7],[w22,w0,w2,w3,w6],[w662,w0,w2,w3,w1,w4],[w103,w0,w2,w3,w1],[w78,w0,w2,w3,w1],[w78,w0,w2,w3,w1,w4],[w78,w0,w2,w3,w1,w7],[w78,w0,w2,w3,w4],[w78,w0,w2,w3,w4,w7],[w678,w0,w2,w12,w3,w1,w4],[w679,w0,w2,w3,w98,w1],[w251,w0,w2,w26,w3,w1,w4],[w251,w0,w2,w3,w1,w4,w7],[w252,w0,w2,w42,w3,w1,w4],[w93,w123,w0,w2,w3,w1,w4],[w93,w27,w0,w3,w1,w4],[w93,w0,w2,w20,w3,w1,w4],[w93,w0,w2,w12,w3,w1,w7],[w93,w0,w2,w3,w1,w33,w4],[w93,w0,w2,w3,w1,w4,w7],[w93,w0,w2,w1,w4,w17],[w93,w0,w12,w3,w1,w15,w4],[w93,w0,w3,w1,w15,w4],[w357,w0,w2,w3,w1,w4],[w58,w177,w0,w2,w3,w1,w4],[w58,w27,w0,w20,w3,w1,w4],[w58,w27,w0,w3,w1,w4],[w58,w814,w2,w20,w3,w1,w4],[w58,w0,w9,w20,w3,w1,w4],[w58,w0,w2,w12,w3,w1,w4],[w58,w0,w2,w3,w1,w4,w66],[w58,w0,w2,w3,w1,w4,w7],[w58,w0,w16,w3,w1,w4],[w58,w0,w3,w1,w4,w45],[w58,w220,w2,w20,w3,w1,w4],[w684,w0,w3,w1,w4],[w230,w0,w2,w12,w3,w1,w4],[w230,w0,w2,w3,w1,w4],[w456,w0,w2,w3,w1,w4],[w39,w0,w2,w44,w1,w4],[w39,w0,w2,w96,w1,w4],[w39,w0,w2,w163,w1,w4],[w39,w0,w2,w3,w53,w4],[w39,w0,w2,w3,w15,w4,w7],[w39,w23,w2,w3,w1,w4],[w457,w0,w2,w97,w3,w1,w4],[w690,w0,w2,w3,w1,w4],[w123,w27,w0,w2,w3,w1,w4],[w123,w34,w0,w2,w12,w3,w4],[w123,w0,w9,w2,w3,w1,w4],[w123,w0,w2,w12,w3,w1,w7],[w123,w0,w2,w12,w3,w15,w4],[w123,w0,w2,w3,w208,w1,w4],[w123,w0,w2,w3,w1,w33,w4],[w123,w0,w2,w3,w15,w4],[w308,w0,w2,w12,w3,w1,w4],[w308,w0,w2,w3,w1,w4],[w231,w0,w2,w12,w3,w1,w4],[w231,w0,w2,w3,w1,w4],[w28,w19,w0,w2,w3,w18,w1],[w28,w0,w51,w2,w1,w4],[w28,w0,w185,w2,w3,w1,w4],[w28,w0,w36,w3,w1,w15,w4],[w28,w0,w2,w82,w3,w1,w4],[w28,w0,w2,w16,w3,w18,w1],[w28,w0,w2,w30,w1,w4],[w28,w0,w2,w62,w1,w4],[w28,w0,w2,w3,w18,w1,w25],[w28,w0,w2,w3,w18,w1,w15],[w28,w0,w2,w3,w132,w1,w4],[w28,w0,w2,w3,w180,w1,w4],[w28,w0,w2,w3,w181,w1,w4],[w28,w0,w2,w3,w1,w84,w4],[w28,w0,w2,w3,w1,w53,w4],[w28,w0,w2,w3,w1,w4,w72],[w28,w0,w2,w3,w1,w4,w160],[w28,w0,w2,w3,w1,w4,w166],[w28,w0,w2,w3,w1,w4,w189],[w28,w0,w2,w3,w1,w4,w108],[w28,w0,w2,w3,w1,w72],[w28,w0,w2,w3,w1,w166],[w28,w23,w2,w3,w1,w4],[w28,w64,w2,w3,w1,w4],[w694,w0,w2,w3,w1,w4,w72],[w695,w0,w2,w3,w1,w4,w160],[w696,w0,w2,w3,w1,w4,w166],[w697,w0,w2,w3,w1,w4,w189],[w698,w0,w2,w3,w1,w4,w108],[w173,w27,w0,w2,w1,w4,w7],[w173,w81,w0,w2,w3,w1,w4],[w173,w0,w2,w3,w1,w4,w245],[w699,w0,w2,w1,w4,w7],[w703,w0,w2,w3,w1,w4],[w232,w0,w2,w1,w4],[w46,w0,w2,w12,w3,w1],[w46,w0,w2,w12,w3,w1,w7],[w46,w0,w2,w3,w1],[w46,w0,w2,w3,w1,w4],[w46,w0,w2,w3,w1,w4,w7],[w46,w0,w2,w3,w1,w7],[w359,w0,w2,w35,w3,w1,w4],[w464,w0,w2,w3,w1,w4],[w465,w0,w2,w3,w1,w4],[w104,w0,w2,w1,w4],[w177,w19,w0,w2,w3,w1,w4],[w177,w0,w2,w16,w3,w1,w4],[w177,w0,w2,w3,w100,w1,w4],[w177,w0,w2,w3,w89,w1,w4],[w177,w0,w2,w3,w1,w25,w4],[w177,w0,w2,w3,w1,w15,w4],[w711,w0,w2,w3,w1,w4],[w712,w0,w2,w3,w1,w4],[w716,w0,w2,w3,w1,w4],[w360,w281,w2,w3,w1,w4],[w360,w2,w3,w1,w133,w4],[w280,w0,w9,w3,w1,w4],[w361,w0,w2,w42,w3,w1,w4],[w467,w0,w2,w26,w3,w1,w4],[w27,w0,w31,w3,w1,w4],[w27,w0,w88,w3,w1,w4],[w27,w0,w55,w3,w1,w4],[w27,w0,w55,w3,w1,w4,w7],[w27,w0,w2,w20,w12,w1,w4],[w27,w0,w2,w12,w3,w1,w7],[w27,w0,w2,w42,w3,w1,w4],[w27,w0,w2,w26,w3,w1,w4],[w27,w0,w2,w26,w1,w4],[w27,w0,w2,w26,w1,w4,w7],[w27,w0,w2,w3,w18,w1,w7],[w27,w0,w2,w3,w1,w10],[w27,w0,w2,w3,w1,w33,w4],[w27,w0,w2,w3,w1,w4,w6],[w27,w0,w2,w3,w1,w4,w66],[w27,w0,w2,w3,w1,w6],[w27,w0,w3,w1,w133,w4],[w309,w0,w2,w3,w1,w4],[w309,w0,w2,w3,w1,w4,w7],[w183,w0,w2,w3,w1,w4],[w468,w0,w2,w3,w1,w4],[w470,w63,w0,w2,w3,w1,w4],[w470,w0,w36,w2,w3,w1,w4],[w471,w0,w2,w3,w1,w4],[w472,w0,w2,w3,w1,w4],[w63,w312,w0,w2,w3,w1,w4],[w63,w0,w2,w12,w3,w1,w4],[w63,w0,w2,w3,w1,w4],[w63,w0,w2,w3,w1,w4,w108],[w63,w0,w2,w3,w1,w4,w7],[w63,w0,w2,w1,w4,w17],[w63,w0,w3,w1,w15,w4],[w733,w0,w2,w1,w4],[w735,w0,w2,w3,w1,w4],[w34,w0,w95,w3,w1,w4],[w34,w0,w2,w12,w3,w1,w7],[w34,w0,w2,w12,w3,w33,w4],[w34,w0,w2,w26,w3,w1,w4],[w34,w0,w2,w3,w1,w10],[w34,w0,w2,w3,w1,w10,w4],[w34,w0,w2,w3,w1,w50,w4],[w34,w0,w2,w3,w1,w111,w4],[w34,w0,w2,w3,w1,w33,w4],[w34,w0,w2,w3,w1,w6],[w34,w0,w2,w3,w33,w4],[w34,w0,w2,w3,w32,w4,w7],[w737,w0,w95,w3,w1,w4],[w281,w0,w2,w3,w1,w133,w4],[w281,w2,w187,w3,w1,w4],[w364,w0,w2,w3,w1,w50,w4],[w476,w0,w2,w3,w1,w33,w4],[w167,w67,w0,w9,w3,w1,w4],[w167,w0,w9,w3,w1,w21,w4],[w167,w0,w2,w3,w1,w6],[w194,w0,w2,w3,w1,w4,w6],[w194,w0,w2,w3,w1,w6],[w477,w0,w2,w3,w1,w4,w66],[w310,w0,w3,w1,w4,w7],[w81,w0,w9,w3,w1,w4,w7],[w81,w0,w2,w12,w3,w1,w7],[w81,w0,w2,w26,w3,w1,w4],[w81,w0,w2,w3,w18,w1,w7],[w81,w0,w2,w3,w18,w4,w7],[w81,w0,w2,w3,w1,w4,w421],[w311,w0,w3,w1,w4,w7],[w478,w0,w3,w1,w4,w7],[w282,w0,w3,w1,w4],[w365,w0,w2,w3,w1,w4],[w365,w0,w2,w3,w1,w4,w7],[w92,w0,w3,w1,w4],[w283,w0,w2,w3,w1,w4],[w284,w0,w2,w3,w1,w4],[w312,w0,w36,w2,w12,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_4 : LevelN true s10_T 6 s10_d_6_4 := levelStep_fast (nl := 1881) (nx := s10_x_5) (decHints s10_P 3600 [0x3059f0eb6dfa2030,0x31010130acbc2320,0x4df807df73030202,0x9e4df30cb1df9e,0xa7df3012307917df,0x13ea7df3013301d,0xdf300a4c3df30303,0xc3df3030ae4df1e3,0xce4df2e3df30075,0x3df300e27df3b303,0xdf1422dfdb1df3e,0x110ce4dfdd4df059,0x2b1e02b2b0ed4df0,0x11f4dfd51df110e0,0x40305040e0113e01,0xb3096040eb309920,0xf2040c48dff27df3,0x227b330522dffb1d,0x3b4f3131df3344a3,0x404030f4df7e3df3,0xf33042e030303030,0x2665e036f4df8e0d,0xdf2e38dbc3344732,0x266414132f4df8e3,0xd7e4df9922342772,0xde4df0b2dfbe4df8,0x40ac144949eb1df,0x2882bc66bc104014,0xf4dfc88df77bc3df,0xf4df8d7f4df99ebc,0xf9e6f9f4dfbe3df8,0xb366bc622df9cf4d,0x1e13373cc3df3557,0x1523df19d113bcbc,0xb11313ef4dfce3df,0x4430090f05503660,0x3df3a38d3030e530,0x22df43433ff4dfde,0x3d3df200206608,0x44fe3df30220443,0x30443006b2552066,0xf3df38d3bc303464,0x3df3043433005df0,0x2df3505df080f06d,0xb338660e0300e392,0x5df00972df30445,0xb36005b30105df36,0x8446440064003405,0x20e4305df4105df,0xdf3c05df2cc00210,0x23660b1c1df905,0xf030e230443009b2,0xf4f3df3302f39a0d,0xcd3df3043433b05d,0x1e01e3115df0a300,0x300a30449b35538,0x9b30d05df3215df,0x840055003409b350,0xf05df4d05df54554,0x5df71e32320e30e4,0x4d0033b33d3d3313,0xb29b2df3234d0440,0x7525df3426df5260,0x15dfa9a0df3d7033,0xa73d38b2df3777f6,0x7615df715df9a0df,0x4c25df4707007a0e,0xe370e31e7a0e7007,0x4407003a302f372,0xa3d7373e373373d7,0xe3704403007302f3,0x3a333d70e35351,0x3d70e3a3e3a0440a,0x3a33a0440a003a33,0x815df37333d33d3e,0x634d04403004d33b,0x27df3554a3df520b,0xdf73823df02f73d8,0xf3d75afe15df3aa3,0xf3733a3df02f413d,0x3d4e7a7e15dff15d,0xdf7704407001e73d,0x3213df36a2df3da0,0xa0df02b2e03992df,0x615dfda0dfe15dfd,0xb030e0aa4df09fe0,0x3da0df325df31e02,0xe03623df425df300,0xb362b32e0ba4df1,0x25df3d33118df060,0xdf05022530f22df3,0x25dfa0025df33e18,0xdf3fb36b30032df4,0x31e03002b33c3513,0xf725df33a8f625df,0x1e032b02b033723d,0x707073d73372b43,0x30e73d325df625df,0xe7070702f77a1e,0x2a23320562df4740,0x425df725df0203b0,0x3b73d73d9a0df02f,0x125df02f3b1e33b,0x2f40002f0e3b03b,0x3d0443e040e0aaf4,0x315df44a0440744,0x3d73443043346e,0x3344e002f44a0e04,0x4007443d40344304,0x4a7443d6e04047e0,0x2e0225df40e002f4,0x3df37a2df3a8f2b4,0xe03002b3a92df331,0x15dfa8ff15dfa8f0,0x15df44a8f2b002b7,0xdf44c15df2b002b9,0x660b02b402b2b415,0xfe0331e015518e03,0xd0df435df4d0df0c,0xf535df31e0235df4,0xf31e0335df034d0d,0x3df3e03923df635d,0xf3383df393d4f08f,0x113008a4df3d92d,0x1900d4f9d4f9d4f0,0xe1735df00d35df1e,0xbe025523660b0102,0x1d4f445df10e0101,0x1a23df545df10330,0xa4df0e01018e0330,0x5df933d4f1e01139,0x30345df835df33f3,0x3df39a2df3d4f0e0,0xfd4f5e03e92df348,0x4fe0a35dfd4f245d,0xfb35df44d4f0e010,0xf12e0935df44045d,0x33e041f373023f3c,0x8df0033003013310,0x5df2797df0540fda,0x50044dbebd45dfc4,0xf252c1dfe45df202,0xdf12bb1255df155d,0x800455df02bb1e65,0x2abb0021c5df002,0x129b7df10fd00bba,0x38df555df69f2bb3,0x955dfbb251fa7dff,0x69fbb2bb2520bb2,0x541dfa1e0a258df0,0xff6f55e0aa55df00,0xbb22800455df955d,0x5dfbbfd25bb21212,0x22f6fa55dfbb85,0xf01fe021120b660b,0xf0b5df0230e0c55d,0xdf0e15bd23035a0d,0x50200e2882a2a9f3,0xf3dfa33112299002,0xe70df2bd9ae55df9,0xf04c8b0e150ea8df,0xdf2cc137df02fb7d,0x4d80dffa8dfe55,0x25004dbeb1cc2025,0xcc2920b0b0e2cc20,0x80df1e9180df0e25,0x252233119165df1,0xd22113265df93320,0x5e01e11e01e29287,0x5c1df8b05de01e1,0x7df18b0040550022,0x8b8b05501772df1d,0xdfbbbb765df8bb8f,0x2915c1df865dfb23,0x5509005b1551190e,0x1e9180df9cc04400,0xe67cc965df180df,0xf017df791e70e577,0xf2f0e0979977217d,0xdf0030a0220e0f2f,0xe066033003300687,0xc87df003070e0880,0x67330033f70df700,0xf0e790e72277270e,0xb6df1e7aa7dfba7d,0xe6770ea7dfca7df0,0xe72270e872dc770,0xf778a8df4a8df779,0xdf894e7798df898d,0xdf10397df1d059f0,0x12218e00b6637d3,0x551a11e030332e03,0xd5df006f0306f102,0x25211d1ab0e084f4,0xe0c65df031f65df0,0x55df06f058df02b0,0xcf151fa6df58c004,0x13e09d4df106f02,0xf84f991106f120e1,0xdf331106fc65df84,0x7046008c8c06fd65,0xb08b00425520110,0x770e8b84f044000b,0x1f79f5dd4df075df,0xbb00401100b660ba,0xfbb175df05500220,0x5dfa1f79f375dfa1,0x5df0326dfed4df27,0xfab975df0a75df67,0x7176df227766ca4d,0xf4747e21df7a78b7,0xdf0432df675dfab2,0xfabaab0a77110f76,0xa27df0475df1268d,0xf0abfcfc1617df10,0x22da4df727df317d,0xdfaaa37df658dfaa,0x5df4a4aad75df137,0xdf777b766532df77,0x875df47478b77547,0xfea4dfabcd7df6af,0x4df88f490df0875d,0xf102f7df0393dffa,0xf0ab0a080f716c7d,0xfc7019c7df106f7d,0xc7df109f7df0ab0a,0x7df03b38dfab001d,0x7728fc0732df30df,0xdf0975df90a08df0,0xbbbb4044477df362,0xf23f48b8b40448b4,0xf7df4422a7b4597d,0x66004a4a577dfaab,0x7a78b77cf7df4422,0xbab4747ab2f911df,0xe72270e8727667a,0x89f2e78b797f98df,0x577667832dfe75df,0x8b7176b8df1337b5,0xab3737c23dffc1e7,0x4bbbb140468f2aab,0x48b8b14048b2740,0xeb5df40478f23f14,0x500cf02bf90dfa44,0x85df03e5df0e5df5,0x45a7df499ff90df1,0xa644eb3e0072df40,0xb660b41e0400844,0xbb1e01adf7df15e0,0xb85dfca0df02fe0a,0xc85df3a85dfca0df,0x30ca0df1e03ca0df,0xbf5e03d23dfd85df,0xdf0063fa95df3e0f,0xe95df1e0555dfb95,0x5df295df63f042b0,0xf795df055df63fb4,0xe2b002b395df645d,0xdf63f895df63f000,0xc95dfab2b002bf85,0x5dfab2b002bab63f,0xb02b02babe23dfd9,0xfbf7e025520b660,0xf0063ff95df1e02b,0x2bfbf6e0e8f0a5d,0xf0e00e12b0040010,0xf095df63f2a5df63,0x85df16f3a5df595d,0x40e0f61df0995dfe,0xb9c1df691df053b,0x110e0110b0ba0e6a,0xaa99044001102002,0x10010b660b113311,0xa5df022005502002,0xfd55dfacf99acfa6,0x7a5df945dfaa5d,0xba5df03ea5df3011,0x1acf1e19acf9acf,0x30011003301e1033,0x403630500b60320,0x403630305035303,0x2100130305025303,0x44006403005b255,0x503009b10013660b,0x25520b660b022005,0x9b5b5b04401000e1,0xb7b80b80b331e19b,0x7b7b1e0227e01e27,0x2ee04e20080b80b,0x8200caf7b002520e,0x88af0df8c80df0e2,0xdf4b5df2552af0df,0xf2ac1dfc80df25b5,0x155df50a77df6a6d,0x45df53a6df26b5df,0xa7c289ba0e2aa9bc,0x82844110e2a993e0,0xa0e2aa2c00250022,0xf5442e020228442c,0xc27df3137dfabb5d,0xdb5dfeb5dfe55df3,0xd77df211502baa0,0x40f002525252b025,0xdf242797df20040f,0xaa0dfd1f44d1ff97,0x3dfd1fd45df2d1f2,0xd1fbb5df0e41e0f2,0xdf00b4df507df300,0x5c00cb1c1ccb735,0x5c1e0ab5c6d7dfab,0xdf5c1e05c091f91f,0x60f0e0cb5df00033,0x5df2560f0a5a560f,0xa1450440eb5dfdb,0xeb5df52a54500520,0x32b3c006bfbfb6b0,0x7df443c33cef7df,0xdf3c02b03ce0f3c4,0xa022b03cab5df133,0x6e0fb5df0088001e,0x10010e20020b660b,0xa00523c5df220440,0x10010b660ba2c5df,0x27c5df0440055022,0xba4c5df004dfa0e,0x550200210010b66,0xb3cf0a34a6c0440,0xc5df3e0125520b66,0xb660b2e010e02b09,0xf1e0190fa1021e00,0x3002bc5df020261d,0xa04100e3030431e0,0xe120020b660b30,0x331e122a7c044010,0x5dfacc5df3a400a4,0xe00eadc5df3a00ac,0x2321e3d5f3d5f3a1,0x1e1880e311310e32,0x9b9b117c7c339b9b,0x1e01e11e2de02133,0x418e03660b5e01e1,0x70e34e0330a1e013,0x32351fb0f331b8df,0xdf22320440224d00,0xfab1307df43f2b8,0x140f3b8df130e03,0xd5df4b6df03b6df0,0xb8df1cabab3d5df4,0xab5cabcbcbabab4,0x2d7df0abab5b6df0,0xdfab3ab5cabab0ab,0xdf0012f7df0cb5b8,0xa4f6b8df310ab8e7,0xdf0990df7b8dfaba,0xd5df10328df01a28,0xf4f6df30f8b8df4,0x6b6b339b8dffb336,0x440336b6df0033c3,0xe31a0df0e33c0e3,0xf30f30f60f60f30f,0xf6df60f7b6df0e60,0x5df32c0df3322005,0x3ab8df7334d5df3d,0x224d0032351f51f3,0x691e20e022320440,0x521e09900e29e096,0xf2060f5d5df6e2df,0x4d0c06df572df560,0x7d5dfc21df8406df,0xdfe96df3b978df20,0xb0e0406b0fb00d96,0x8df0ba6df0e02,0xdf0e02200fd6df03,0xd5df4544204409a6,0x446bfbfb6b315dfa,0xf7a6df3c02b03c3c,0xf3c33c108df0aa6d,0x3c8d5dfe0f3c7d6d,0x5dfad5df43c43c33,0xed5df4524a6df041,0x40e0844eca5452c0,0xdf241e044e0fd5df,0x5e85dfbc1df446e5,0xfe45df53a6df0200,0x5df4835df1b4dfd1,0x5df8d90dffe6df93,0x4eb7b545515df51e,0x47e5df64644d90df,0xe430e437448e5df,0x5df40e0844eca545,0x1e01e841e044e09e,0x35e03c92dfee5df3,0xb660bae081e0388,0xf2e800100fe01551,0xdf8f5df8c5df1f5d,0xf5df1e13f5df845,0x8181e11e84f5df33,0x5df336f5df1e1833,0x120020b660b1e147,0x331e104401001100,0x5df2e025520b660b,0x3e02b0ff5df3e0df,0x10123f2e0ef5df9b]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5:=[[w747,w0,w2,w3,w1,w4],[w482,w0,w2,w3,w1,w4],[w67,w125,w0,w2,w3,w1,w4],[w67,w494,w9,w2,w3,w1,w4],[w67,w0,w9,w2,w20,w3,w4],[w67,w0,w9,w2,w3,w4,w7],[w67,w0,w9,w2,w1,w4,w17],[w67,w0,w9,w16,w3,w1,w4],[w67,w0,w9,w3,w1,w15,w4],[w67,w0,w2,w12,w3,w1,w4],[w67,w0,w2,w3,w1,w21,w4],[w67,w0,w2,w3,w4,w7],[w67,w859,w9,w2,w3,w1,w4],[w751,w0,w2,w3,w4],[w314,w0,w9,w3,w1,w4],[w366,w0,w94,w2,w3,w1,w4],[w483,w0,w2,w3,w1,w4],[w125,w0,w9,w16,w3,w1,w4],[w125,w0,w9,w3,w1,w15,w4],[w125,w0,w2,w3,w1,w21,w4],[w253,w0,w9,w2,w1,w4],[w119,w0,w9,w2,w3,w1,w4],[w119,w0,w2,w3,w1,w4],[w119,w0,w2,w3,w1,w4,w7],[w486,w0,w3,w1,w4],[w315,w0,w2,w3,w1,w4],[w19,w0,w9,w20,w3,w1,w4],[w19,w0,w9,w12,w3,w1,w4],[w19,w0,w9,w3,w18,w1,w4],[w19,w0,w9,w3,w1,w4,w7],[w19,w0,w9,w1,w4,w17],[w19,w0,w2,w121,w3,w1,w4],[w19,w0,w2,w12,w3,w1,w7],[w19,w0,w2,w12,w1,w4,w17],[w19,w0,w2,w42,w3,w1,w4],[w19,w0,w2,w26,w3,w1,w4],[w19,w0,w2,w3,w98,w1],[w19,w0,w2,w3,w98,w1,w4],[w19,w0,w2,w3,w18,w1,w17],[w19,w0,w2,w3,w18,w4,w7],[w19,w0,w2,w3,w71,w4],[w19,w0,w2,w3,w1,w209,w4],[w19,w0,w2,w3,w1,w10],[w19,w0,w2,w3,w1,w10,w4],[w19,w0,w2,w3,w1,w50,w4],[w19,w0,w2,w3,w1,w111,w4],[w19,w0,w2,w3,w1,w33,w4],[w19,w0,w2,w3,w1,w4,w6],[w19,w0,w2,w3,w1,w4,w74],[w19,w0,w2,w3,w1,w4,w66],[w19,w0,w2,w3,w1,w6],[w19,w0,w2,w3,w1,w74],[w19,w0,w2,w1,w112,w4],[w19,w0,w30,w3,w1,w4],[w19,w0,w3,w1,w21,w4],[w254,w0,w2,w3,w1,w4],[w195,w0,w2,w3,w1,w4],[w762,w0,w2,w3,w1,w4],[w769,w0,w2,w3,w1,w4],[w770,w0,w2,w3,w1,w4],[w487,w0,w2,w42,w3,w1,w4],[w772,w0,w2,w26,w3,w1,w4],[w41,w0,w2,w12,w3,w1,w7],[w41,w0,w2,w42,w3,w1,w4],[w41,w0,w2,w26,w3,w1,w4],[w41,w0,w2,w3,w1,w10],[w41,w0,w2,w3,w1,w33,w4],[w41,w0,w2,w3,w1,w4,w6],[w41,w0,w2,w3,w1,w4,w66],[w41,w0,w2,w3,w1,w6],[w773,w0,w2,w3,w1,w4],[w488,w0,w2,w3,w1,w4],[w775,w0,w2,w3,w1,w4],[w47,w0,w95,w3,w1,w4],[w47,w0,w2,w12,w3,w1,w7],[w47,w0,w2,w26,w3,w1,w4],[w47,w0,w2,w3,w1,w10],[w47,w0,w2,w3,w1,w10,w4],[w47,w0,w2,w3,w1,w50,w4],[w47,w0,w2,w3,w1,w111,w4],[w47,w0,w2,w3,w1,w33,w4],[w47,w0,w2,w3,w1,w6],[w490,w0,w2,w3,w1,w50,w4],[w777,w0,w2,w3,w1,w33,w4],[w233,w0,w2,w3,w1,w6],[w234,w0,w2,w3,w1,w4,w6],[w234,w0,w2,w3,w1,w6],[w779,w0,w2,w3,w1,w4,w66],[w368,w2,w3,w1,w4,w7],[w196,w0,w2,w12,w3,w1,w7],[w196,w0,w2,w26,w3,w1,w4],[w196,w0,w2,w3,w18,w4,w7],[w780,w2,w3,w1,w4,w7],[w492,w0,w2,w3,w1,w4],[w786,w0,w2,w3,w1,w4],[w501,w0,w2,w3,w1,w4,w7],[w811,w86,w0,w2,w3,w1,w4],[w86,w0,w2,w12,w3,w1,w4],[w86,w0,w2,w3,w1,w4,w7],[w86,w0,w2,w1,w4,w17],[w40,w2,w30,w3,w1,w4],[w40,w2,w3,w83,w1,w4],[w40,w2,w3,w1,w65,w4],[w40,w2,w3,w1,w4,w72],[w0,w824,w2,w3,w1,w4,w7],[w0,w203,w2,w42,w3,w1,w4],[w0,w106,w2,w3,w1,w10],[w0,w106,w2,w3,w1,w10,w4],[w0,w106,w2,w3,w1,w4,w6],[w0,w106,w2,w3,w1,w6],[w0,w834,w2,w3,w1,w4],[w0,w184,w2,w12,w3,w1,w4],[w0,w184,w2,w3,w4,w7],[w0,w321,w2,w3,w1,w4],[w0,w321,w2,w3,w1,w4,w7],[w0,w842,w51,w2,w3,w1,w4],[w0,w843,w51,w2,w3,w1,w4],[w0,w51,w2,w20,w3,w1,w4],[w0,w51,w2,w12,w3,w1,w4],[w0,w51,w2,w12,w1,w4],[w0,w51,w2,w3,w18,w1,w4],[w0,w51,w2,w3,w1,w4,w7],[w0,w51,w2,w1,w32,w4],[w0,w185,w2,w12,w3,w1,w4],[w0,w185,w2,w3,w32,w4],[w0,w854,w2,w3,w1,w4],[w0,w509,w2,w3,w1,w7],[w0,w256,w2,w3,w1,w4],[w0,w237,w2,w3,w1,w4],[w0,w237,w2,w3,w1,w4,w7],[w0,w374,w2,w12,w3,w1,w4],[w0,w375,w178,w2,w1,w4],[w0,w510,w9,w2,w3,w1,w4],[w0,w286,w2,w42,w3,w1,w4],[w0,w322,w2,w26,w3,w1,w4],[w0,w322,w2,w3,w1,w4,w7],[w0,w9,w204,w2,w3,w1,w4],[w0,w9,w377,w2,w3,w1,w4],[w0,w9,w55,w3,w1,w4,w7],[w0,w9,w2,w20,w3,w21,w4],[w0,w9,w2,w121,w1,w4],[w0,w9,w2,w12,w3,w1,w70],[w0,w9,w2,w12,w3,w1,w7],[w0,w9,w2,w42,w3,w1,w4],[w0,w9,w2,w26,w3,w1,w4],[w0,w9,w2,w3,w18,w1,w70],[w0,w9,w2,w3,w18,w1,w7],[w0,w9,w2,w3,w403,w1,w4],[w0,w9,w2,w3,w1,w10],[w0,w9,w2,w3,w1,w222,w4],[w0,w9,w2,w3,w1,w223,w4],[w0,w9,w2,w3,w1,w33,w4],[w0,w9,w2,w3,w1,w4,w6],[w0,w9,w2,w3,w1,w4,w244],[w0,w9,w2,w3,w1,w4,w66],[w0,w9,w2,w3,w1,w4,w7],[w0,w9,w2,w3,w1,w4,w226],[w0,w9,w2,w3,w1,w6],[w0,w9,w2,w3,w21,w4,w7],[w0,w9,w2,w18,w1,w17],[w0,w9,w2,w1,w21,w4,w17],[w0,w9,w2,w1,w4,w70,w17],[w0,w9,w2,w1,w4,w17,w7],[w0,w9,w16,w20,w3,w1,w4],[w0,w9,w16,w12,w3,w1,w4],[w0,w9,w16,w3,w18,w1,w4],[w0,w9,w16,w3,w1,w21,w4],[w0,w9,w16,w3,w1,w4,w70],[w0,w9,w16,w3,w1,w4,w7],[w0,w9,w16,w1,w4,w17],[w0,w9,w20,w3,w89,w1,w4],[w0,w9,w20,w3,w1,w15,w4],[w0,w9,w12,w3,w1,w15,w4],[w0,w9,w3,w551,w1,w4],[w0,w9,w3,w18,w1,w15,w4],[w0,w9,w3,w1,w182,w4],[w0,w9,w3,w1,w53,w4],[w0,w9,w3,w1,w21,w15,w4],[w0,w9,w3,w1,w133,w4],[w0,w9,w3,w1,w15,w4,w70],[w0,w9,w3,w1,w15,w4,w7],[w0,w9,w1,w15,w4,w17],[w0,w376,w2,w3,w1,w4,w7],[w0,w238,w2,w3,w1,w4,w7],[w0,w197,w2,w3,w1,w4,w7],[w0,w197,w16,w3,w1,w4],[w0,w197,w3,w1,w15,w4],[w0,w178,w2,w20,w1,w4],[w0,w178,w2,w1,w4,w7],[w0,w204,w2,w3,w1,w4],[w0,w514,w2,w12,w3,w1,w4],[w0,w168,w2,w3,w1,w4,w7],[w0,w168,w916,w3,w1,w4],[w0,w168,w16,w3,w1,w4],[w0,w168,w3,w1,w25,w4],[w0,w168,w3,w1,w15,w4],[w0,w168,w3,w1,w4,w75],[w0,w168,w3,w1,w4,w598],[w0,w168,w3,w1,w4,w45],[w0,w168,w3,w1,w4,w7],[w0,w515,w94,w2,w3,w1,w4],[w0,w516,w2,w3,w1,w4],[w0,w94,w2,w12,w3,w1,w4],[w0,w94,w2,w3,w1,w4,w300],[w0,w94,w2,w3,w1,w4,w7],[w0,w94,w2,w1,w4,w17],[w0,w377,w2,w3,w1,w4],[w0,w36,w2,w12,w3,w1,w4],[w0,w36,w2,w12,w3,w1,w108],[w0,w36,w2,w12,w3,w1,w7],[w0,w36,w2,w221,w3,w1,w4],[w0,w36,w2,w26,w3,w1,w4],[w0,w36,w2,w3,w563,w1,w4],[w0,w36,w2,w3,w261,w1,w4],[w0,w36,w2,w3,w1,w10],[w0,w36,w2,w3,w1,w10,w4],[w0,w36,w2,w3,w1,w50,w4],[w0,w36,w2,w3,w1,w111,w4],[w0,w36,w2,w3,w1,w33,w4],[w0,w36,w2,w3,w1,w6],[w0,w36,w12,w3,w1,w15,w4],[w0,w323,w3,w1,w15,w4],[w0,w378,w2,w3,w1,w50,w4],[w0,w31,w2,w20,w3,w1,w4],[w0,w31,w2,w12,w3,w1,w4],[w0,w31,w2,w3,w18,w1,w4],[w0,w31,w2,w3,w1,w10],[w0,w31,w2,w3,w1,w10,w4],[w0,w31,w2,w3,w1,w4,w6],[w0,w31,w2,w3,w1,w4,w7],[w0,w31,w2,w3,w1,w6],[w0,w31,w2,w1,w4,w17],[w0,w31,w3,w1,w15,w4],[w0,w287,w2,w12,w3,w1,w4],[w0,w287,w2,w3,w1,w33,w4],[w0,w87,w2,w3,w1,w4,w7],[w0,w87,w16,w3,w1,w4],[w0,w87,w3,w1,w15,w4],[w0,w128,w2,w3,w1,w6],[w0,w151,w2,w3,w1,w4,w6],[w0,w151,w2,w3,w1,w6],[w0,w88,w2,w12,w3,w1,w4],[w0,w88,w2,w42,w3,w1,w4],[w0,w88,w2,w3,w1,w4,w7],[w0,w88,w16,w3,w1,w4],[w0,w88,w3,w1,w4,w45],[w0,w380,w2,w20,w3,w1,w4],[w0,w380,w2,w3,w1,w4,w66],[w0,w95,w2,w3,w1,w4,w7],[w0,w95,w539,w3,w1,w4],[w0,w95,w16,w3,w1,w4],[w0,w95,w3,w1,w25,w4],[w0,w95,w3,w1,w296,w4],[w0,w95,w3,w1,w15,w4],[w0,w95,w3,w1,w4,w75],[w0,w95,w3,w1,w4,w70]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_5 : LevelN true s10_T 6 s10_d_6_5 := levelStep_fast (nl := 1881) (nx := s10_x_5) (decHints s10_P 3594 [0x100120030233660b,0xe30ea04401003013,0xdf05503660b0e3a0,0xd101101001300ac5,0x10cf0113106df118,0xe06df0080dfb2f0,0x2dfa9f21706df42f,0xdfcd0dff36df8a3,0x3b4a0df4a0df14a,0xdc1df0e2c48df221,0x6df03b3be80dfb0f,0x1dad8b32df42fa20,0xdf4b5df4cf486df5,0xc8b2210cd0df8ba3,0xd57df01b28df004,0x70fdd506df1806df,0x4cf31001e1212022,0x13606df3506df223,0x5e17b7b17b8ddad1,0xdf1e802fe01e25e0,0x6df52823e025a06,0xccf0134ec1df4d2b,0x105500b660bfc1df,0x3dffc01101001100,0xad8abab34d34d53,0xb30d1df0080df570,0x48df1d3b007f0053,0xd1df1cf040086df0,0x50e1b1e09af087f2,0x6dfa0e0afcb2fa5,0x16df00afca116df2,0x9ff90df504d32df0,0x1500505500b660bb,0x90dff90df0110100,0x216df633df616dff,0xf6d1df4d1df516df,0x1e32df316df5d1d,0x117e2e32df7d1df2,0x3383e11e81e20e12,0xb1e1a33816df1e18,0x10070e125520b660,0xf4a38df4b16df00e,0x1172e17c5b00a16d,0xd2596df0fd4df133,0x96df0626df25ad87,0xdf2a96df04b4c026,0x72826dfad820f796,0x6df200f16df2b4df,0x778d1df926dfdbd7,0xf1e7077072a6df00,0xdf77e80df7a7b76d,0x42dff16df7aaa26,0xdfc16df300274b77,0x4f85df866df000b7,0x7df2a85dfc76df00,0x52966df0666df21b,0x66df22b7df2426df,0xa0e7aa0dfa66df07,0xaa7df97103307007,0x77997797a0e71177,0xdf03301ba7df0230,0xff16df33c7df0508,0x4615df235df4b4d,0x7a0e7a35dfe76df4,0x7a0e704401791700,0x23e38df9799779,0x1c0e01c1c0ecb1c3,0xd7dfabf66dfb66df,0xcb01c9d7df0ab1c8,0xfd16dfcb1ccbcb1c,0x2df91f733df91f91,0x6df03b4df526df6f,0x9e7df002908df007,0x76df0526df92501c,0x7df676df2a08df21,0x276df0326df250cf,0x638df0476df148df,0xdf248df376df0702,0xf776df2738df2576,0xdf24204402e0df30,0x407226df5260b876,0xa76df24204024004,0xe66df00fb0e6bfb7,0x6df44fb3fb808df3,0x6b6bfb6b6bfb6b97,0x3dfe0fe0fe16dffb,0xf226dfe0f126df83,0x17917007a0e7715d,0x97997797a0e70440,0x1177958df971a0e7,0xe97a0e703307007,0x3fbd0b0b22cc21e7,0x726df504dfa55225,0xf70f0edd3e21d2a,0x26df0b70f0bdd0b7,0x1dfa26df55604df6,0x51142df926df229d,0x20666df009211215,0x6dfcdc26df044002,0xb0e4df0e9575dfd2,0x1257c522e5f0b550,0xc0e5b04401001100,0xf7c7cf26dfe5f5b7,0x1e4df036df77933d,0x300916df20020550,0x1e38dbc02201341,0x2270e072007557,0x797a0e7044012212,0x22002055097997,0x7a7022017a08df12,0xdf368dfab2fd21df,0x187df246df0b046,0xb336df94f60b77df,0x40f6166df0146df0,0xf667df066df967df,0x187df0b1162b566d,0x40b62b0b60e77df1,0x6166dfd97df40f0b,0xcb91f1c5c1c0e00b,0xc1e0abcbad7dfab0,0xf1e0cb1c0e0cbcb1,0xf4d0f6266df348d,0x4403448df0b630ff,0xdf0060b0080f1460,0xe060b80f4461548,0xfb32b6be0ffb3cfb,0xf3fb6b648dfb08df,0xbfb466df44fb366d,0xffb6b6bfb02b06b6,0xb255210012b02be0,0x60b044006600b000,0x436df6e0125520b6,0xe02552be010e02b0,0xe0338dbc1e013411,0x337003237b273035,0x590df37337b70440,0x546df0446df001ab,0xab91fab5cabcbab,0xab3d7df0ababcb0,0xab3abcbababcb1c,0xabae7df0015f7df,0x1d28df0abad0df31,0xa56df30f10428df0,0x3e0f33c36b330f,0x6b336bfb3440336b,0xf0536dfa4f60b2e3,0x3c04030f630f0b30,0xf030c08df2e0e0f0,0x440e00b0b00656d,0xcfb447636df1e40b,0x346df00fbe0ffb3,0x6bfb0e6b3fbd08df,0xf636df46b46b33fb,0x4aeb4467440b915d,0x6095df41e045e084,0x40fdb6146df00b00,0xe0844aeb446b35df,0x25520b640b41e045,0x2e05b3e02b06b6e0,0x100110012552066,0xb3737a4f7b2f7011,0x347146df7000baba,0x446df7307041007,0x371e07a7546df370,0x8383363660e3b0f7,0x80b253f0e3113133,0xdfa887d5e27ba80b,0xa04dfaa491dfa746,0xb7ba2ed0dfa846df,0xe2a3e2a0e280b80,0xdfa0e2356df1d5df,0xdfa887daa46dfb04,0x26b0dfa712dfac46,0x7b5df27b7b80b80b,0x2456df222d5df0e2,0xa746df0e2456df2e,0xf503df256df156df,0x820f0ea703df603d,0xf222e4dfe46df82d,0x280b80b7b7b2090d,0xa491dfab46dfaa3e,0x2d820f3e4df056df,0xdf6000b2d6001228,0xb1c1ccb856df0246,0x91fcb1ccb1c1ccbc,0xabab00cb1c5c1c,0x4dff56df0cb1c0ab,0xbcf1c006b406b65b,0x40044066bf56df90,0x6bfbfb6b7c56df04,0xbe0ffb6b6bfbfb6b,0xb32b033006bfb3cf,0x30a15dfc56df0446,0x255237333d736060,0x7044010030131001,0x28df0816dfbb00e3,0xf1266df0e57df01f,0x1166eceb11066d,0x3166df3066df8331,0xf0eebeceb0400b11,0x10b000b25523b0d,0xad1df566df011010,0x285b950df6960199,0x50df67079c47175b,0x42075b281715b219,0x1df8b66fd8b77070,0xfd2274472428b271,0x72c3df376dff33df,0x50df64e4df866df7,0x31b2df107b2df709,0xdf314df6b4df7280,0x6df744766df40675,0xb11df7a77a66df86,0xb22add3377171766,0x7df04c8b7276df75,0xf043df0f57df017b,0x66a7115e4df1576d,0x76df3311227172e1,0x2c11df7a7505074,0xd044015b71200220,0xe022009010e066ad,0xd11df7a1e7505072,0x2df7120022007027,0x77b76df7a044019b,0x7c76df614df7ab0f,0xdfebec0eeb5450b,0x6df00766df2552d9,0xcd76df0110100171,0x4dfe76df143dfece,0x178f06e4df2106e,0xe2df8bd8bd0067df,0x8e2df6e04b554b08,0x86df25211cf10e0,0xf5c5df594fcb8df1,0x286df0c77df0287d,0x6df02c5df5186df2,0x1df0cf102386df60,0xdf0cd1df52e051bd,0xdf22dd1df524ae6,0xe0c16dff86df21e9,0xdf52e095ff27df53,0x4b2022e0343df396,0xf767df506dfa67df,0x7df51122b45f216d,0x2522b250f77df128,0x25606dfe97dfd1f5,0xf307b4df2020b3f0,0x1d35df8b4df316d,0x896df201cc7df02,0xf096df1ccb1ccb9b,0xed7dfab05c00d16d,0xf996df5c4e0abe1f,0x6df048df1e0443d,0xed1df520cf2417,0xdf948df51e0880df,0x5f96df42f21d2806,0xfc14204403a48df2,0xf40e0fd1df2b5200,0x7d5df0cf040e06d,0xc2421b48df0e1df5,0x1c48df001e1df52f,0x500cf45f520cf242,0x6dffb6bfb6b3e1df,0x3c00e0f2be16df19,0x8df818df986df32b,0x906df3306df81fd4,0x2bf06df44186df,0x86df543dfc96df3c,0xf2b2b886df8d5df7,0x4e1df0e212b0091d,0xdf5e0f16df296df0,0xe0016df6d2df158,0x2b0e0643df0a6df,0x1d03b0ea00335df0,0x116df083f0442df,0xdfaa58df54b00f0e,0xad2b45f00fa2c516,0xdf5868df255f0df8,0x5df5ad8ca3df0965,0xf52d68dfad80c076,0x296df9b4df700c3d,0xaf5da3df28ad70f2,0xf0e05b5df8adb3fc,0xdf078df8ad575e1d,0xe7ac9f5e86dfea3,0xdf77e80df77e80df,0xfc3e2df178df7c80,0x296df7700fa3df77,0xe120e170c77642df,0x6df0c578df253ba0,0xe82175df5c65dff9,0x52e02978df0e020,0xf8006d4dfd96df0e,0x4df3b32b78dfcd0d,0x51e8593df0a6dfab,0xd96df406dfe96df0,0xe28255889e0c06df,0x27e1df2a6df00771,0xdf1007e4df796df2,0x2be01e2028802b06,0x905df896df53b17f,0x9e1df616df210e0,0xbfc00f4d3b3b770e,0xf3b3b7af0a6dfaa3,0x3b0c3b3b000f0000,0xdf20cf2521e48df0,0xcf00210ae1df0e5,0xf185df3a6dfbe1df,0x1dffc2fc2521e48d,0x77b0df770e2722ce,0x2e68df52727b0df7,0xde1df7000b3df700,0xb0025fc211527728,0x8bd8bd0022ee1df3,0x54b048f1e048f2e0,0xe08ec8ecec6e054b,0xe08af0054b54b2c6,0xfea6df60b60b8af1,0x22050050110026d,0x8bfe1dfda6df0440,0xf04c5df0022cf04c,0xb6df42f25212fa6d,0x9770e272242f2320,0x17007288272d3f77,0x9770e27220330197,0x17007255272d3f77,0x17110e77b0330197,0x7107077b272330e,0xf7d3ff70df128033,0x3b1230e121152742,0x3010b6df2103b03b,0x2320e0300337b703,0x33d3f3031311e07b,0xf2031314e0200237,0x1314e020025733d3,0xf733d3f061df1203,0x5e0d06df23210b6d,0x6df17b6df3411e01,0xe01255260b60b01b,0x5e010e02b02b6df6,0x17b6df30167df041,0x54d041b6df8b21df,0x4d003b6df14d1133,0xc3e038334d4b6df3,0xe311313353551e3f,0x1e013418e06360b0,0x23f013cf0035e033,0xab106df011763df0,0x97df003cf1b63df,0xdf0ac5df001cc5df,0x10cb7df013cf0dc5,0xbcb1cab60f0273df,0xbec5df00abbbfaba,0xab5c0ab4d7df0aba,0xdf0019f7df0ab30e,0xf0abab4d310abce7,0x60f10528df01038d,0x36bfb38b6dfaf5df,0x5df003cbf3c31df3,0x8df4e33c344033fc,0x6df678df6f5df1a7,0x11bc5df28d32818b,0x2ab6df5000e259d2,0xdf029b110019b6df,0x29b062f7b4b020c7,0x2c6dfcb4dfa29b00,0xdf9e0df1ccb1ccb,0xc5df00abe1f38f9e,0x72f5d7df0ab00abe,0x6c6df8b5df586df0,0xf7f2df7c6dfa43df,0xf0029b0bb4df3c6d,0xb4dfa29b072fde7d,0xb2025004403c6dfc,0xb6dfa0f1df4c6df9,0xb1f1df006df002af,0xd0df8d0dffb6bfb6,0x3fc5df00381f7bf8,0x86dfff5df440302b,0xb43df8c6df9b5df6,0xfdb6df9d5dfcb6df,0xdf191df4c6dfa65d,0xea951dfab15dffb6,0xdf0ea9c6dfaa1e01,0xc28a4baab42df2c6,0x5c6df239b21e19b7,0x3cf02244f9c6df9b,0x4b22d6df023f001,0xf23d6df4d6df560f,0xf1d2fe5df242c48d,0x70b0df770e272255,0x70021d52720b0df7,0xddd2827f7001b3df,0x3b00231d2115277d,0x8df0fb0e0225f1df,0x8df2e04006b06bdb,0x5500dd5df030c1,0x20e4504406beb8df,0xfbb8dffb6ba5d6df,0xffb6b3b5df6bfb8d,0x186df44126dfad6d,0x3dfd18df06c5df00,0xb5df786df3c3c351,0xdf5d6df3c443c33a,0x5df0026c04c8bc15,0x294f0c8df26c4c,0xbcd6df26c5c5df05,0x20b226c202504dbe,0x80df1e9680df220b,0xdd6df257c5df2926,0xf420025942244119,0x6df100122114ed6d,0x2de5df242a24521e,0x51f770e272200f24,0x72768df827251f77,0x2044035a3df73700,0x251f7751f770e272,0xf7370072f68df527,0x731e77b044032b3d,0x751f07077b2722e3,0x68df0662df474007,0xe23b2751f751f27,0x4402203b03b23323,0x21252700f7b0f280,0x4402203b03b23321,0xb2420e0400337b70,0x451f404034431e07,0x344347e02002374,2]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6:=[[w0,w95,w3,w1,w4,w45],[w0,w95,w3,w1,w4,w7],[w0,w55,w2,w20,w3,w1,w4],[w0,w55,w2,w12,w3,w1,w4],[w0,w55,w2,w12,w3,w1,w7],[w0,w55,w2,w26,w3,w1,w4],[w0,w55,w2,w3,w18,w1,w4],[w0,w55,w2,w3,w18,w1,w7],[w0,w55,w2,w3,w18,w4,w7],[w0,w55,w2,w3,w1,w4,w7],[w0,w55,w3,w1,w15,w4],[w0,w55,w3,w1,w15,w4,w7],[w0,w55,w3,w1,w4,w45],[w0,w55,w3,w1,w4,w245],[w0,w239,w2,w3,w1,w4,w7],[w0,w324,w3,w1,w4,w7],[w0,w381,w2,w3,w1,w4,w7],[w0,w381,w3,w1,w4,w7],[w0,w2,w383,w3,w1,w4],[w0,w2,w383,w3,w1,w4,w7],[w0,w2,w169,w42,w3,w1,w4],[w0,w2,w169,w3,w394,w1,w4],[w0,w2,w325,w3,w1,w4],[w0,w2,w384,w3,w1,w4],[w0,w2,w38,w3,w1,w10],[w0,w2,w38,w3,w1,w10,w4],[w0,w2,w38,w3,w1,w4,w6],[w0,w2,w38,w3,w1,w6],[w0,w2,w886,w3,w1,w4],[w0,w2,w524,w3,w1,w4],[w0,w2,w107,w12,w3,w1,w4],[w0,w2,w527,w3,w1,w4],[w0,w2,w288,w3,w1,w4],[w0,w2,w288,w3,w1,w4,w7],[w0,w2,w902,w44,w3,w1,w4],[w0,w2,w905,w44,w3,w1,w4],[w0,w2,w44,w20,w3,w1,w4],[w0,w2,w44,w20,w1,w4],[w0,w2,w44,w12,w3,w1,w4],[w0,w2,w44,w3,w18,w1,w4],[w0,w2,w44,w3,w1,w4,w7],[w0,w2,w44,w1,w4,w17],[w0,w2,w257,w3,w1,w4],[w0,w2,w909,w3,w1,w4],[w0,w2,w82,w12,w3,w1,w4],[w0,w2,w82,w3,w4,w7],[w0,w2,w386,w3,w1,w4],[w0,w2,w186,w3,w1,w4],[w0,w2,w387,w3,w1,w4],[w0,w2,w538,w3,w1,w4],[w0,w2,w289,w3,w1,w4],[w0,w2,w207,w3,w1,w4],[w0,w2,w207,w3,w1,w4,w7],[w0,w2,w16,w121,w3,w1,w4],[w0,w2,w16,w12,w3,w1,w7],[w0,w2,w16,w12,w1,w4,w17],[w0,w2,w16,w42,w3,w1,w4],[w0,w2,w16,w26,w3,w1,w4],[w0,w2,w16,w3,w98,w1],[w0,w2,w16,w3,w98,w1,w4],[w0,w2,w16,w3,w18,w1,w17],[w0,w2,w16,w3,w18,w4,w7],[w0,w2,w16,w3,w71,w4],[w0,w2,w16,w3,w1,w209,w4],[w0,w2,w16,w3,w1,w10],[w0,w2,w16,w3,w1,w10,w4],[w0,w2,w16,w3,w1,w50,w4],[w0,w2,w16,w3,w1,w111,w4],[w0,w2,w16,w3,w1,w33,w4],[w0,w2,w16,w3,w1,w4,w6],[w0,w2,w16,w3,w1,w4,w74],[w0,w2,w16,w3,w1,w4,w66],[w0,w2,w16,w3,w1,w6],[w0,w2,w16,w3,w1,w74],[w0,w2,w16,w1,w112,w4],[w0,w2,w931,w96,w3,w1,w4],[w0,w2,w932,w163,w3,w1,w4],[w0,w2,w540,w97,w3,w1,w4],[w0,w2,w20,w30,w3,w1,w4],[w0,w2,w20,w35,w3,w1,w4],[w0,w2,w20,w12,w3,w1,w66],[w0,w2,w20,w12,w3,w1,w7],[w0,w2,w20,w96,w3,w1,w4],[w0,w2,w20,w96,w1,w4],[w0,w2,w20,w163,w3,w1,w4],[w0,w2,w20,w163,w1,w4],[w0,w2,w20,w97,w3,w1,w4],[w0,w2,w20,w26,w3,w1,w4],[w0,w2,w20,w3,w333,w4],[w0,w2,w20,w3,w334,w1,w4],[w0,w2,w20,w3,w400,w1,w4],[w0,w2,w20,w3,w1,w10],[w0,w2,w20,w3,w1,w60,w4],[w0,w2,w20,w3,w1,w182,w4],[w0,w2,w20,w3,w1,w21,w4],[w0,w2,w20,w3,w1,w133,w4],[w0,w2,w20,w3,w1,w33,w4],[w0,w2,w20,w3,w1,w6],[w0,w2,w20,w3,w84,w4],[w0,w2,w20,w3,w60,w4],[w0,w2,w20,w3,w85,w4],[w0,w2,w20,w3,w21,w4],[w0,w2,w20,w3,w33,w4],[w0,w2,w20,w15,w32,w4],[w0,w2,w933,w3,w1,w4],[w0,w2,w934,w3,w1,w4],[w0,w2,w935,w3,w1,w4],[w0,w2,w121,w3,w1,w25,w4],[w0,w2,w121,w3,w1,w15,w4],[w0,w2,w936,w3,w1,w4],[w0,w2,w938,w3,w1,w4],[w0,w2,w328,w30,w3,w1,w4],[w0,w2,w290,w3,w1,w4],[w0,w2,w329,w3,w1,w182,w4],[w0,w2,w329,w3,w1,w4],[w0,w2,w30,w12,w3,w1,w4],[w0,w2,w30,w12,w1,w4],[w0,w2,w30,w3,w18,w1,w4],[w0,w2,w30,w3,w1,w65,w4],[w0,w2,w30,w3,w1,w4],[w0,w2,w30,w3,w1,w4,w72],[w0,w2,w30,w3,w1,w4,w7],[w0,w2,w30,w1,w32,w4],[w0,w2,w330,w3,w1,w4],[w0,w2,w941,w3,w1,w4],[w0,w2,w943,w62,w3,w1,w4],[w0,w2,w62,w12,w3,w1,w4],[w0,w2,w62,w12,w1,w4],[w0,w2,w62,w3,w18,w1,w4],[w0,w2,w62,w3,w1,w4,w7],[w0,w2,w62,w1,w32,w4],[w0,w2,w945,w3,w1,w4],[w0,w2,w331,w35,w3,w1,w4],[w0,w2,w291,w3,w1,w133,w4],[w0,w2,w291,w3,w1,w4],[w0,w2,w35,w12,w3,w1,w4],[w0,w2,w35,w3,w18,w1,w4],[w0,w2,w35,w3,w1,w21,w4],[w0,w2,w35,w3,w1,w4,w301],[w0,w2,w35,w3,w1,w4,w7],[w0,w2,w35,w1,w32,w4],[w0,w2,w35,w1,w4,w17],[w0,w2,w542,w3,w1,w4],[w0,w2,w388,w3,w1,w4],[w0,w2,w12,w26,w3,w1,w7],[w0,w2,w12,w3,w198,w1,w4],[w0,w2,w12,w3,w548,w1,w4],[w0,w2,w12,w3,w396,w1,w4],[w0,w2,w12,w3,w260,w1,w4],[w0,w2,w12,w3,w554,w1,w4],[w0,w2,w12,w3,w556,w1,w4],[w0,w2,w12,w3,w336,w1,w7],[w0,w2,w12,w3,w562,w1,w4],[w0,w2,w12,w3,w261,w1,w4],[w0,w2,w12,w3,w208,w1,w7],[w0,w2,w12,w3,w132,w1,w4],[w0,w2,w12,w3,w180,w1,w4],[w0,w2,w12,w3,w181,w1,w4],[w0,w2,w12,w3,w1,w84,w4],[w0,w2,w12,w3,w1,w240,w4],[w0,w2,w12,w3,w1,w60,w4],[w0,w2,w12,w3,w1,w53,w4],[w0,w2,w12,w3,w1,w85,w4],[w0,w2,w12,w3,w1,w25,w7],[w0,w2,w12,w3,w1,w21,w4],[w0,w2,w12,w3,w1,w15,w7],[w0,w2,w12,w3,w1,w33,w7],[w0,w2,w12,w3,w1,w4,w72],[w0,w2,w12,w3,w1,w4,w160],[w0,w2,w12,w3,w1,w4,w166],[w0,w2,w12,w3,w1,w4,w189],[w0,w2,w12,w3,w1,w4,w108],[w0,w2,w12,w3,w1,w6],[w0,w2,w12,w3,w1,w213],[w0,w2,w12,w3,w1,w160],[w0,w2,w12,w3,w1,w225],[w0,w2,w12,w3,w1,w189],[w0,w2,w12,w3,w1,w75,w7],[w0,w2,w12,w3,w1,w70],[w0,w2,w12,w3,w1,w108],[w0,w2,w12,w3,w1,w45,w7],[w0,w2,w12,w3,w1,w66],[w0,w2,w12,w3,w1,w7],[w0,w2,w12,w3,w1,w7,w341],[w0,w2,w12,w3,w1,w7,w245],[w0,w2,w12,w3,w15,w33,w4],[w0,w2,w12,w1,w25,w4,w17],[w0,w2,w12,w1,w15,w4,w17],[w0,w2,w292,w3,w1,w4],[w0,w2,w332,w3,w1,w4],[w0,w2,w188,w3,w1,w4],[w0,w2,w188,w3,w1,w4,w72],[w0,w2,w42,w3,w560,w1,w4],[w0,w2,w42,w3,w402,w1,w4],[w0,w2,w42,w3,w1,w25,w4],[w0,w2,w42,w3,w1,w15,w4],[w0,w2,w42,w3,w1,w4],[w0,w2,w42,w3,w1,w4,w6],[w0,w2,w42,w3,w1,w4,w75],[w0,w2,w42,w3,w1,w4,w45],[w0,w2,w42,w3,w1,w4,w7],[w0,w2,w42,w3,w1,w6],[w0,w2,w42,w3,w1,w7],[w0,w2,w42,w1,w4,w17],[w0,w2,w390,w3,w1,w4],[w0,w2,w391,w3,w1,w4],[w0,w2,w391,w3,w1,w4,w160],[w0,w2,w96,w3,w132,w1,w4],[w0,w2,w96,w3,w1,w84,w4],[w0,w2,w96,w3,w1,w4],[w0,w2,w96,w3,w1,w4,w7],[w0,w2,w96,w1,w4,w17],[w0,w2,w543,w3,w1,w4],[w0,w2,w293,w3,w1,w4],[w0,w2,w293,w3,w1,w4,w166],[w0,w2,w544,w3,w1,w4],[w0,w2,w544,w3,w1,w4,w189],[w0,w2,w163,w3,w1,w4,w7],[w0,w2,w163,w1,w4,w17],[w0,w2,w221,w3,w1,w4],[w0,w2,w221,w3,w1,w4,w108],[w0,w2,w97,w3,w1,w268,w4],[w0,w2,w97,w3,w1,w4,w70],[w0,w2,w97,w3,w1,w4,w7],[w0,w2,w97,w1,w4,w17],[w0,w2,w392,w3,w1,w4],[w0,w2,w26,w3,w989,w1,w4],[w0,w2,w26,w3,w566,w1,w4],[w0,w2,w26,w3,w18,w1,w7],[w0,w2,w26,w3,w1,w25,w4],[w0,w2,w26,w3,w1,w15,w4],[w0,w2,w26,w3,w1,w33,w4],[w0,w2,w26,w3,w1,w4],[w0,w2,w26,w3,w1,w4,w75],[w0,w2,w26,w3,w1,w4,w45],[w0,w2,w26,w3,w1,w4,w66],[w0,w2,w26,w3,w1,w4,w7],[w0,w2,w26,w3,w1,w4,w341],[w0,w2,w26,w3,w1,w4,w245],[w0,w2,w26,w49,w1,w4],[w0,w2,w26,w49,w1,w4,w7],[w0,w2,w26,w1,w32,w4],[w0,w2,w26,w1,w32,w4,w7],[w0,w2,w26,w1,w4,w17],[w0,w2,w26,w1,w4,w421],[w0,w2,w170,w3,w1,w4],[w0,w2,w170,w3,w1,w4,w7],[w0,w2,w170,w1,w4],[w0,w2,w170,w1,w4,w7],[w0,w2,w294,w3,w1,w4,w7],[w0,w2,w294,w1,w4,w7],[w0,w2,w545,w3,w1,w4,w7],[w0,w2,w3,w295,w132,w1,w4],[w0,w2,w3,w295,w1,w84,w4],[w0,w2,w3,w393,w1,w4],[w0,w2,w3,w393,w1,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_6 : LevelN true s10_T 6 s10_d_6_6 := levelStep_fast (nl := 1881) (nx := s10_x_5) (decHints s10_P 3424 [0x7e020023744b0f40,0x24274451f2034434,0x141e045e0ce5df,0xf22c23f022c022c1,0x2595df7e6df6e6d,0xbb5df22c2c5df050,0xa22c10022c033f7b,0xff35dfeb4dfdb4df,0xdf22cec28245045d,0x2c5e6df1132113c5,0xe04ec4ec24454422,0x448e6df46e6df421,0xe5df4ae5df4ec223,0xe4349e6df47e6dfb,0x8242644eb2450020,0x43744ee6df4de6df,0x5df24252420e430e,0x5df242744c41df1e,0x60b60b41e045e01e,0x500100fe01212ec0,0xf06a6df5002355df,0x8a6df55a6df3f6d,0xdd160b60b5001cf,0x44010011000e1505,0x525260b60b33110,0xe02b08f6df7e03c0,0x5c1ccb1ccb5c91f4,0x353df5c5ca86df5c,0xab005b6df9f2df5c,0xf02a4df5c0ab00ab,0xdf107dfb65dfaf6d,0xebf50af2df5fb4,0x107df0c4df0f8f5c,0x44058d6df6f1df,0xf4d8e4dfcf6df025,0x3c3cfb6bfb6b3ce0,0xdf453df3c3cb86df,0xb033006b6df3c9d6,0xf1a0df0448f6df32,0xbd15dfcf6df1a0d,0xe3505030636360b3,0x40100301310013a0,0x2026360b0e34d04,0x1010013003b6df11,0x38df00113307df01,0x260b60b0367df011,0x11001a268df020,0x60babab3a3a01101,0x12002a2c020260b,0x97f507dfaa011010,0x175b5b165df597f5,0x51165df5070c4ad6,0x995959566771715b,0x117df0e799759595,0x70450ad69e4df99,0xdf70a83df5ad670c,0x7df91c4df70300a3,0x1df744707df6ade0,0xf00676677907df7f,0x3df757557853df00,0xe42dfe07df7700d9,0x202070c77f07df79,0x15005953dffc5050,0xdf0e705501e93df7,0x7a7f42df317df8f1,0xd3f7790e72020707,0x15005990e7505070,0xdf0bbbb770440155,0x717df0467df012c7,0x3100551166417df1,0x20113517df3417df,0x2b5df000e3505020,0xdf924df305501431,0x20b20b5b5b2e3917,0xe2df259b525b62f,0x1b53df9b9bc86df5,0x7df9904401001100,0xd505020209f1dfd1,0x15b715005c53df1,0x2196c37f0e797044,0xdf1e9680df29129,0x7df6cd86df515168,0x7a70440055090060,0xf7751f0e72020707,0xdf00f0e750507051,0x14a3df715005d53,0xb052df327df77044,0xfebeb33f2420bebe,0xf2c2ce86df525233,0x1b5df00707dfe53d,0xd9f427df01101001,0x3f86df60b950199,0x3df417df0807df50,0xf895dfe4f427df3b,0x85df40865df0a90d,0x65df5607df520b6b,0xdfa81df04b3df156,0x7dfd1f40f60b827,0xdf0907df5565df57,0x41f4e7a75b3df517,0x307007990e741f79,0x41f70b677197103,0x7df296df0330035,0x5df3c4df0327df0e,0x5df1c3df0e15df43,0x61f61f7793e7a724,0x70f07df77990e7,0x360b97044019717,0x1ccb1ccb1c0ecb50,0xc096df0ecb1c1ccb,0xfbf2df5cf53df5c5,0xb3df1cab1c00a07d,0x27df01a3df1c0ab6,0x25cb1c0b62c4df9,0xf90fcf1c002a3df5,0xdf617df2560b927d,0xf5e93df5a17dfab3,0x6f00baf500b6727d,0x717df60f60b30f75,0x772df5f17dfbb3df,0xcb3df3520b66bfb5,0x27df545027df0440,0x17df0b6f0f776,0x117df60b0450044,0xb7545227dfdb3df1,0xb6bfb6bfb6bfb0e6,0x3c3c196df0e6bfbf,0x7df3cad6df063df,0xbfb817df3fbfb00d,0x27df3eb3df9b3dff,0x7f15df627dffb441,0xe7f0ff0f7793e7a,0x7170070217df7799,0xe791e7a797044019,0x19717799731f31f1,0xbf2ffd7703307007,0x84c01ae94df90f0b,0x65df0175b5b365df,0xadbf51b27df9b9b2,0xe02b101003b9b2a0,0xf1212bb002b1010,0x3323232f2f3001a9,0xe3a440030e2300,0xbd900175b1614c60,0x3466338003363636,0x265df5000e374400,0x58f001d27df9b151,0x11da7df701df10e0,0xa64df015e012e0,0xb7dfab00b64df48f,0x7dfab0b60dfabcb4,0xbcb5df0abf55dfab,0xc24df3b2e0ab7e0a,0xe0d24df3ba48f0e0,0x36b5b7df30e24df2,0x86df3065dfbb7df3,0x30330341e02b32b8,0x3854df322c3f3303,0xdf55acc0e0330443,0xac27df00a3bac24,0x48df775b98899660,0x6df868df0e099095,0x23b501df70f70f62,0xa3bd24dfe90df3b2,0x90df3b0c0fb48dfa,0xf30f30f00e9f3b0e,0xb5df060f60f0141d,0xdfacf996e0e24dfd,0xb1a1333b3b1e1e90,0xb63003b3b1d58df3,0x5509b3cccc010160,0x525201011e304400,0xb60e3044004605b3,0x40022090f3101060,0x96df52040360e304,0x60b630e27df05033,0x50022090f0031010,0x5505b95151616105,0x803df42cc9904400,0x60b60b2968dfa0a,0x2002278df0e024e,0xb60bbe2df3e01551,0xdf7e0be2df515160,0xfa0a04202cc00f24,0x2378df2726dfa68d,0x4a242657df2755df,0xdfaa4c3dfc37dfa4,0x2cc53fbdae4df237,0xc4dfa0300792dfa0,0xa0220775df034df4,0xb2cca803dfa0a04,0x5501e2010160b6,0xa4a137dfdbfa044,0x40cc2a337dfaa40,0xdfa537df237df054,0x33aa0a0a220eab68,0x996161ab37dfadbf,0x40070e2905b91212,0x6161be4df9799704,0xd60e09be09525209,0x704607d67079c47,0x67b7b67f0df8b677,0xdf747df74476468b,0x6ce4dfe37df775c3,0xca2df70b83df87d,0xdf734df5c4df7030,0x37df04404067d875,0x777b660e7047dfe,0x7647df75b337707,0xb7060065252101,0x855df50c0df80440,0x7dfd65df057df0c4,0x2e0fb5df847df094,0x41df60b60b292df,0xe0292dfd1f012120,0x855df52e0a34dfb,0x157df0c0567df045,0xdf50c0df83bd65df,0xb0300ef2df3b0c83,0x257dfb34df6c4df3,0xf53b53be34df023b,0x3b53bdf1df04947d,0xc48df55e6dfa05df,0x13f3bef1df024040,0xb42f00553b1edd1d,0xf372df3b3b9b333,0x3b0c0df3bb0fb0f0,0xdfa3b53b553b003b,0xdf3bfc0791df0847,0x25df3b3b152df257,0x2ffc3b0c125df3b0,0x5005101060b60bb,0x99ff1df3b0550022,0x1010f70df160b60b,0x500533113b3b110,0x995df40e10440011,0x10bb004c8b40a200,0x720bb130bb1fa7df,0xa45dfbb008b1340,0x5df04c13b7df104c,0xf18b7df103cf00a9,0x8bb95df023f13023,0x10a28df0463df04c,0xdfbb8b00bb17c7df,0xac7df10e28df0283,0x38df00957df04c1,0x57df023f1ec7df10,0xf30538df03c38dfa,0x5dff38df47f0867d,0x7df30a0a5bb050e6,0x9248df0a137dfc2,0xd0f6de4df90738df,0x67df30d0f09348df,0x5df075df00667df9,0xdfa2f21d0e37dfc9,0x7df301d0f65df948,0xf275df010767dfa6,0xaa00e95df13d95d,0xb04a447404774fc4,0xf1e0655df3c006bf,0xd4e0085df030238d,0xe03a032e0abb050f,0x44a5fbb55ff4dfa0,0xfd8b1e0fc685df11,0x800a90df8b08b06,0xdf667df04007031e,0x8843f8b66fd8b005,0xf95df4c1e0771144,0xb3f04c105df957df,0x32e0663df578df20,0x5fb05df767df00a0,0x763df678df22c5fc,0xdf6e6df1e0aa1144,0x23fd05dfa57df0a5,0xb985df011e0241df,0x3f1e02bfbf016e02,0x2a5df7e5dfde6df4,0x105df0857df4a5df,0xf5a5df3a5df7e6df,0x54f955df60fd05d,0xc67df40c85df010,0x375df0c58dfa55df,0x5060b60b40d85df,0xf0e5bb0090fa0445,0x7dfa1f44a1f330a1,0x452526060ee4dfd6,0x74648b006bd0f04,0xbfe4dfe67df7447,0x9b1d044020260b6,0xfa44a0a0e2177df0,0xf0e40a20f4df277d,0x5286df6b7df0b694,0x60d37df0b61c7df2,0xf1250f37df118df0,0x7df1e18df050a47d,0x5260b60b1f4df0b4,0x10e02b02b3e0152,0xe010440040e013e,0xf4205df180f444c4,0xe040e05df10a5568,0x6bfb6b0e0877df41,0x3c255df3c186dffb,0xe0440330032b0044,0xfbf2b0010110e2b0,0x285df00977df112b,0x42e0aa0040e02b,0x2e0101040e0885df,0x3dfbb50508b8b606,0x1dc3df338df14486,0xfdfd60b60b440550,0x144963dfbb5050,0xfd0e401bb4401101,0x1a090f0120bbf2f,0xf013a0bb23e94df,0x2e0fd60b60b03309,0x190fa102002bb02,0x4a54bb0bb20e031e,0x1e0f2f0f2f0387df,0x30a0033002020033,0xf60b60b1e0587df0,0x2e1220202ad31d,0x60fd8b441104401,0xdffd02029f0df8b6,0x3d3df438df144a63,0x7df7447070e28b01,0xd8b0e40722f4df88,0x525240f0e8b6060f,0x18b440110100144,0x7df47444c064c0e4,0x60e040033b0f7098,0x7040033808007a60,0x60b1e0b87df03400,0x8dfd1fd1f020260b,0x110100144b63df87,0xb27df0e40123f440,0xdf504020e01bd3df,0x4785df2478f058e6,0x335051e0331e040,0x60b60b1e0400fc0,0x3e0d63dffc1e0b2f,0xf3e01cd3df538df1,0x86df040f0b40f640,0xf09a4df0402d1f53,0x40f60b0345df7c4d,0x1f520047dff0f060,0xa7dfa050058dfd,0x60b40244df0e0d1f,0xb5df05252040f60b,0xf144c1e058f7e04e,0x5df997df0987df80,0xfa97df40a1578f30,0x4010e0404010f05d,0x5df8e5dfee6df040,0xdf40a305df040f38,0x5df0d1f22040ff05,0x4042e0bd4df00f4,0xdf040f4e0df4e0df,0x31e0d1f03d5df0a7,0xf4040012e058f0e0,0xd1f00aa0040f040,0x2e0f75df1e0fd5df,0x40f040f00225df03,0x85df9e5df0d1f1e0,0x225df0300585df04,0xbaa5d0df60b60b00,0x40090fa03e202027,0x4657df3344dfa304,0xdf0540404e5df2a4,0xf1e2a44797df4757,0x5d0df7b37baa5d0d,0xfa39e27b445d0df3,0x443a44657df3ec3d,0xf242427b445d0df3,0xdf4757df5e5df4d1,0xf0e430e43a44797,0xf4857df04404064,0xb6464440f4eb7444,0x74440f4857df8447,0x4059e6df0e430e43,0x200e0df70e40240,0x4df10ebf0131a4df,0x90f03994df303389,0x4de0525260b60b0,1]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_7:=[[w0,w2,w3,w198,w1,w4],[w0,w2,w3,w83,w1,w4,w72],[w0,w2,w3,w98,w990,w1],[w0,w2,w3,w98,w1002,w1],[w0,w2,w3,w98,w1,w25],[w0,w2,w3,w98,w1,w25,w4],[w0,w2,w3,w98,w1,w15],[w0,w2,w3,w98,w1,w15,w4],[w0,w2,w3,w98,w1,w75],[w0,w2,w3,w98,w1,w45],[w0,w2,w3,w98,w1,w7],[w0,w2,w3,w969,w1,w4],[w0,w2,w3,w970,w1,w4],[w0,w2,w3,w333,w1,w4],[w0,w2,w3,w334,w1,w4],[w0,w2,w3,w396,w1,w4],[w0,w2,w3,w550,w1,w7],[w0,w2,w3,w397,w1,w4],[w0,w2,w3,w397,w1,w4,w7],[w0,w2,w3,w398,w1,w4],[w0,w2,w3,w260,w1,w4],[w0,w2,w3,w979,w1,w4],[w0,w2,w3,w554,w1,w4],[w0,w2,w3,w100,w1,w4,w66],[w0,w2,w3,w559,w1,w7],[w0,w2,w3,w988,w1,w4],[w0,w2,w3,w336,w1,w33,w4],[w0,w2,w3,w561,w1,w4],[w0,w2,w3,w561,w1,w4,w7],[w0,w2,w3,w400,w1,w4],[w0,w2,w3,w89,w1,w4,w66],[w0,w2,w3,w261,w1,w4],[w0,w2,w3,w117,w1,w4,w108],[w0,w2,w3,w564,w1,w7],[w0,w2,w3,w401,w1,w4],[w0,w2,w3,w208,w1,w33,w4],[w0,w2,w3,w565,w1,w4],[w0,w2,w3,w565,w1,w4,w7],[w0,w2,w3,w18,w1,w50],[w0,w2,w3,w18,w1,w60,w4],[w0,w2,w3,w18,w1,w25,w17],[w0,w2,w3,w18,w1,w21,w4],[w0,w2,w3,w18,w1,w15,w17],[w0,w2,w3,w18,w1,w6],[w0,w2,w3,w18,w1,w213],[w0,w2,w3,w18,w1,w225],[w0,w2,w3,w18,w1,w70],[w0,w2,w3,w18,w53,w4],[w0,w2,w3,w18,w25,w4,w7],[w0,w2,w3,w18,w15,w4,w7],[w0,w2,w3,w18,w6],[w0,w2,w3,w132,w4,w7],[w0,w2,w3,w180,w4,w7],[w0,w2,w3,w181,w4,w7],[w0,w2,w3,w1009,w1,w4],[w0,w2,w3,w71,w1044,w4],[w0,w2,w3,w71,w25,w4],[w0,w2,w3,w71,w1050,w4],[w0,w2,w3,w71,w15,w4],[w0,w2,w3,w71,w4,w75],[w0,w2,w3,w71,w4,w45],[w0,w2,w3,w71,w4,w66],[w0,w2,w3,w71,w4,w7],[w0,w2,w3,w1,w569,w4],[w0,w2,w3,w1,w84,w32,w4],[w0,w2,w3,w1,w84,w1077,w4],[w0,w2,w3,w1,w84,w4],[w0,w2,w3,w1,w404,w4],[w0,w2,w3,w1,w209,w25,w4],[w0,w2,w3,w1,w209,w15,w4],[w0,w2,w3,w1,w99,w4,w7],[w0,w2,w3,w1,w99,w4,w601],[w0,w2,w3,w1,w240,w4],[w0,w2,w3,w1,w10],[w0,w2,w3,w1,w10,w50],[w0,w2,w3,w1,w10,w25],[w0,w2,w3,w1,w10,w25,w4],[w0,w2,w3,w1,w10,w411],[w0,w2,w3,w1,w10,w15],[w0,w2,w3,w1,w10,w15,w4],[w0,w2,w3,w1,w10,w297],[w0,w2,w3,w1,w10,w6],[w0,w2,w3,w1,w10,w75],[w0,w2,w3,w1,w10,w45],[w0,w2,w3,w1,w10,w7],[w0,w2,w3,w1,w406,w4],[w0,w2,w3,w1,w262,w4],[w0,w2,w3,w1,w50,w25,w4],[w0,w2,w3,w1,w50,w581,w4],[w0,w2,w3,w1,w50,w15,w4],[w0,w2,w3,w1,w50,w416,w4],[w0,w2,w3,w1,w50,w4,w75],[w0,w2,w3,w1,w50,w4,w45],[w0,w2,w3,w1,w50,w4,w7],[w0,w2,w3,w1,w1028,w60,w4],[w0,w2,w3,w1,w1030,w4],[w0,w2,w3,w1,w60,w4,w7],[w0,w2,w3,w1,w65,w4,w72],[w0,w2,w3,w1,w65,w7],[w0,w2,w3,w1,w241,w4],[w0,w2,w3,w1,w182,w4,w7],[w0,w2,w3,w1,w174],[w0,w2,w3,w1,w222,w4],[w0,w2,w3,w1,w264,w4],[w0,w2,w3,w1,w53,w32,w4],[w0,w2,w3,w1,w53,w1082,w4],[w0,w2,w3,w1,w53,w4,w17],[w0,w2,w3,w1,w53,w4,w7],[w0,w2,w3,w1,w53,w4,w602],[w0,w2,w3,w1,w1038,w4],[w0,w2,w3,w1,w85,w4,w7],[w0,w2,w3,w1,w85,w4,w420],[w0,w2,w3,w1,w578,w7],[w0,w2,w3,w1,w339,w4],[w0,w2,w3,w1,w25,w111,w4],[w0,w2,w3,w1,w25,w33,w4],[w0,w2,w3,w1,w25,w4,w6],[w0,w2,w3,w1,w25,w4,w74],[w0,w2,w3,w1,w25,w4,w66],[w0,w2,w3,w1,w25,w6],[w0,w2,w3,w1,w25,w74],[w0,w2,w3,w1,w1046,w4],[w0,w2,w3,w1,w412,w4],[w0,w2,w3,w1,w1047,w4],[w0,w2,w3,w1,w340,w21,w4],[w0,w2,w3,w1,w223,w4],[w0,w2,w3,w1,w413,w4],[w0,w2,w3,w1,w21,w4],[w0,w2,w3,w1,w21,w4,w70],[w0,w2,w3,w1,w21,w4,w7],[w0,w2,w3,w1,w21,w4,w226],[w0,w2,w3,w1,w224,w4],[w0,w2,w3,w1,w582,w7],[w0,w2,w3,w1,w211,w4],[w0,w2,w3,w1,w583,w4],[w0,w2,w3,w1,w133,w4],[w0,w2,w3,w1,w133,w4,w7],[w0,w2,w3,w1,w1051,w4],[w0,w2,w3,w1,w296,w4],[w0,w2,w3,w1,w15,w111,w4],[w0,w2,w3,w1,w15,w33,w4],[w0,w2,w3,w1,w15,w4,w6],[w0,w2,w3,w1,w15,w4,w74],[w0,w2,w3,w1,w15,w4,w66],[w0,w2,w3,w1,w15,w6],[w0,w2,w3,w1,w15,w74],[w0,w2,w3,w1,w585,w4],[w0,w2,w3,w1,w586,w4],[w0,w2,w3,w1,w1055,w4],[w0,w2,w3,w1,w111,w7],[w0,w2,w3,w1,w267,w4],[w0,w2,w3,w1,w587,w4],[w0,w2,w3,w1,w1067,w4],[w0,w2,w3,w1,w588,w4],[w0,w2,w3,w1,w33,w1084,w4],[w0,w2,w3,w1,w33,w589,w4],[w0,w2,w3,w1,w33,w4],[w0,w2,w3,w1,w33,w4,w75],[w0,w2,w3,w1,w33,w4,w45],[w0,w2,w3,w1,w33,w4,w7],[w0,w2,w3,w1,w1073,w4],[w0,w2,w3,w1,w1075,w4],[w0,w2,w3,w1,w268,w4],[w0,w2,w3,w1,w32,w4,w72],[w0,w2,w3,w1,w32,w4,w160],[w0,w2,w3,w1,w32,w4,w166],[w0,w2,w3,w1,w32,w4,w189],[w0,w2,w3,w1,w32,w4,w108],[w0,w2,w3,w1,w1078,w4],[w0,w2,w3,w1,w1083,w4],[w0,w2,w3,w1,w1086,w4],[w0,w2,w3,w1,w4,w90],[w0,w2,w3,w1,w4,w72],[w0,w2,w3,w1,w4,w590],[w0,w2,w3,w1,w4,w6],[w0,w2,w3,w1,w4,w1088],[w0,w2,w3,w1,w4,w591],[w0,w2,w3,w1,w4,w1089],[w0,w2,w3,w1,w4,w593],[w0,w2,w3,w1,w4,w244],[w0,w2,w3,w1,w4,w1091],[w0,w2,w3,w1,w4,w595],[w0,w2,w3,w1,w4,w1093],[w0,w2,w3,w1,w4,w596],[w0,w2,w3,w1,w4,w597],[w0,w2,w3,w1,w4,w70],[w0,w2,w3,w1,w4,w598],[w0,w2,w3,w1,w4,w300],[w0,w2,w3,w1,w4,w108],[w0,w2,w3,w1,w4,w418],[w0,w2,w3,w1,w4,w1094],[w0,w2,w3,w1,w4,w599],[w0,w2,w3,w1,w4,w1096],[w0,w2,w3,w1,w4,w600],[w0,w2,w3,w1,w4,w66],[w0,w2,w3,w1,w4,w1097],[w0,w2,w3,w1,w4,w1098],[w0,w2,w3,w1,w4,w301],[w0,w2,w3,w1,w4,w1099],[w0,w2,w3,w1,w4,w1100],[w0,w2,w3,w1,w4,w1101],[w0,w2,w3,w1,w4,w601],[w0,w2,w3,w1,w4,w1102],[w0,w2,w3,w1,w4,w602],[w0,w2,w3,w1,w4,w420],[w0,w2,w3,w1,w4,w226],[w0,w2,w3,w1,w90],[w0,w2,w3,w1,w72,w17],[w0,w2,w3,w1,w72,w7],[w0,w2,w3,w1,w6],[w0,w2,w3,w1,w6,w75],[w0,w2,w3,w1,w6,w417],[w0,w2,w3,w1,w6,w45],[w0,w2,w3,w1,w6,w419],[w0,w2,w3,w1,w6,w7],[w0,w2,w3,w1,w592,w7],[w0,w2,w3,w1,w74,w75],[w0,w2,w3,w1,w74,w1092],[w0,w2,w3,w1,w74,w45],[w0,w2,w3,w1,w74,w1095],[w0,w2,w3,w1,w74,w7],[w0,w2,w3,w1,w166,w17],[w0,w2,w3,w1,w166,w7],[w0,w2,w3,w84,w4,w7],[w0,w2,w3,w53,w32,w4],[w0,w2,w3,w85,w4,w7],[w0,w2,w3,w413,w4],[w0,w2,w3,w21,w4,w7],[w0,w2,w3,w15,w33,w4],[w0,w2,w3,w15,w32,w4,w7],[w0,w2,w962,w1,w4,w7],[w0,w2,w335,w1,w4,w7],[w0,w2,w1,w10,w17],[w0,w2,w1,w171,w112,w4],[w0,w2,w1,w25,w112,w4],[w0,w2,w1,w21,w4,w17],[w0,w2,w1,w172,w112,w4],[w0,w2,w1,w15,w112,w4],[w0,w2,w1,w112,w4,w75],[w0,w2,w1,w112,w4,w45],[w0,w2,w1,w112,w4,w7],[w0,w2,w1,w33,w4,w17],[w0,w2,w1,w32,w4,w66],[w0,w326,w3,w1,w4,w7],[w0,w16,w30,w3,w1,w4],[w0,w16,w3,w1,w21,w4],[w0,w96,w3,w1,w15,w4],[w0,w3,w1,w172,w4,w7],[w0,w3,w1,w133,w4,w45],[w0,w3,w1,w15,w4,w70],[w0,w3,w1,w15,w4,w108],[w0,w1,w172,w112,w4],[w319,w2,w3,w1,w4,w7],[w23,w9,w3,w1,w4],[w23,w2,w20,w3,w1,w4],[w23,w2,w30,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_7 : LevelN true s10_T 6 s10_d_6_7 := levelStep_fast (nl := 1881) (nx := s10_x_5) (decHints s10_P 4816 [0xc5df496df60b60b,0x4068f06f06f0101,0xf9a7df02200550aa,0xa7df0377dfa23f4d,0x30041f70402cf47,0x34e0bc0df33a330e,0xe030073341f1331,0xe741f133134e033,0xbc0df77a0e171133,0xe36713030070771,0x331df19903303040,0x11333b3b741f741f,0xa7df03b03b3b1e1a,0x5013325a130301c,0x41f703301ca7df3,0xbc0df33a0033030,0x20073341f313134e,0x61df1313136e0330,0x33a1ca7df73341f1,0x1f7001018e0bc0df,0xe052520300334e04,0x6360b0031e016413,0x15514e0300334e0,0x701df16360b0031e,0xe014e01ea7df5252,0x10060b60b011e019,0x4df00de2df4e0515,0xb505060b60b7e0a6,0x133040bb073dfb,0x14e022007701101,0xf0060b60b00b55df,0x202dfde052520d1,0x12bd596df5151001,0x220799705b0912,0xfd0e8b4f4df9044,0xd696dfeb0df8b505,0x408b173dffd0202f,0x17d4df738df1770,0x1005f4df0b7df022,0x8e093e0525200614,0x230f0e8b6060fd8b,0x101001330408b525,0x6600104404067d01,0x261611e09012e0aa,0xf64c30f009ce0525,0xb10b64c8d4df3b7d,0xce052526460b0e0e,0x12120060b60b001,0x51e6df8e0b64df5e,0x20260b60b1025040,0xf273dfa78df60f0,0x11010013304078f6,0xcf4cb7df0097df30,0x12e05500ecec0403,0x60b60b00745df0,0xf00eb7dfce05151,0xd4df8b7df52d6df6,0x20060b60b1253cfa,0x11dfab1e01ce0525,0x4df1e0d43dfab003,0xf8002b2b02b2e0ac,0x36cbc4dfaa5a21d,0xc90dfc64dfcc4df3,0xd70fdd325df535df,0x1f158dfdc4df3b21,0x4df0a6df03f03dfb,0x5df693df0257dfec,0x1c8df0fb0425df63,0x80df4c7df306b06b,0x983dfc78df03c03a,0x3df5c7df30e83df0,0xfc4df002b0e03e4,0x50500d5e03045e,0x3042e00d4df3e033,0x800330060610f90e,0x3042e01d4df3e080,0x20200b3f0b3f000e,0x3042e02d4df3e033,0x210f796df696960e,0xdf979958df972929,0xe9975df3c7df1b2,0x4445df20fdb44bc,0x4545dfb58dff83df,0xa80df627dfa80df0,0xf44a80df7e0226df,0xdf445d6df7e0636d,0x4380df112b9e0ad5,0x1141004897df2211,0x57df84116411eceb,0x841141004997df49,0x4a97df4a57df5511,0x4e03060b63114100,0x761f3e012215e033,0xdf77a330e17110e,0x1f044071070711ac,0xf77a330e17110e76,0x44071070711ac0d,0x113b3b761f761f99,0xa103b03b11330e1a,0x3b761f761f990440,0xb03b11330e12113b,0x3361f70440a103,0x4030ac0df44a0e04,0x1f4031412e0b87df,0x1e031e0400337446,0xf44a74461f403141,0x1f11e015e010ed5d,0xe010ac0df44a7446,0x2260b63831df316,0x2090f03654df3101,0x2854df0330440442,0x90f994df03390f00,0xf310102260b638d3,0x504422090f03854d,0x50509d36060bc305,0xdf0dc3df03a54df3,0x5535034343443b57,0x357df5204036330,0xb043e0400f9f0502,0x10221c5df260b60,0x247f258df090f031,0xdfcb727dfcb05502,0xbcbcd7dfab1e0326,0xe0abbbf88fab5e0a,0x9b6df1ccb1ccb00f,0xc4df3e05c7e2df5c,0xb1ccb2b1e02b3e0a,0xbcb1cabcbabcb1cc,0x58df5c1c1c91faba,0x7df1c147df8c4df3,0x1c0cbcb01c0cb034,0xdf1cb1c0b6da2df0,0xc02d060358df0447,0xb1c00cb1c0762df1,0xc1c1c91f0e0cb00c,0xfa2dfab1cab3e05,0xf1ccb1ccb91f5ccb,0x5cab5cab5c5c996d,0xdf458dfababcf2df,0xcbbf05c0c47df9c4,0xcf5c25013df05c05,0x113df050458df1d,0xccb91f5c0172df5c,0x373df5c001ccb1,0x893dfab5cab6e05c,0xccb1ccb06bfb05c0,0xc6d6df08f2df3c01,0xfc4df5e035c72f5,0x1c2b7e042b1e033e,0x1c91f000b0cb1ccb,0x5dfab1cab3e05c1c,0xf5c1ccb1ccb1c040,0xfab5cab5e020473d,0xf1ccb1ccb5c0015d,0x11e05cf3f5c3e6d,0xbcb5b5d4df0e012e,0x2525b5b00b00bcb5,0xcb0101330101335,0xdf9b60b60b04cb40,0x301019b9b0202573,0x1df2005d7df01013,0x600547df60b02d7,0xa4f862df0cd7df0b,0x547df6d5dfdc6df6,0xdf0dd7df0b770df0,0x2df088f205052862,0x3e7df2a5ab6df27,0x505df9c7df272df,0x7df36d3df146f7df,0xf159f7df0115dfdc,0xdfaa52b01003cd3d,0xa60b60ba0d0a4903,0x51510ade0a0d0e0,0x54040af97df5a1e,0x212a03df858df022,0xe07b7bd01dfd01df,0x10e0b03df1e0221,0xa0bac68df293df0e,0xa1a6dfaa6a60b60b,0xfa330a010313aa3a,0xb67df0a20a02374d,0x10e0440a5050a0a,0x1df7b601df1e01e2,0xb00fe01e25e07b60,0x57f5e0525260b60,0x252df2e0252df1e,0x50909509910f0e90,0x9209029910fa96df,0xdf508df07b2df090,0x9820220992121a75,0x5b5b09825b002097,0xdf7822a6df6d40df,0xdf00940525df93c7,0x49bc024040bc99b2,0x526e0990e0910f90,0xf3e06161094e052,0xbc96d0f04404096d,0x12e07b7b662e049,0x10703731e7b0f90e,0xdf752527b0f0e310,0x707c67df0606574,0x47df0b6044070b07,0x747df60b02d60106,0x7df363300b6030f0,0x63360020f044074c,0x40160b044004403,0x6b36bfb6bfb6b044,0x47df3cfbfbe0f2e3,0xdf4c7df6b6b06b02,0x7f0ffb40018df625,0xdf77a330e17110e,0xb0440710707110a,0x92e097e05252646,0xb02027702026060e,0x6460bebeb044075,0x21d70fdd9e052520,0xdfb1f2758df3bf3b,0xfd68df0618df4748,0xdf0e060b60b826d,0xfde0873dfb78df88,0xdf3e021210e0880d,0xb60b7bdc0df7bdc0,0x21d02fe01212e260,0x10102260b60bdddd,0xf22a2f3b05053b3b,0xaf2320440b1fc48d,0x5dfcc7df652df3b0,0x802df1d2014040c0,0x2df1d2024040b7f,0x618dfc05df852df9,0xdfce0df2e68df04,0x3b10102260b60bce,0xf22a02df3b05053b,0xc0e0550952dfe48d,0xf0e012e0551e0ece,0xdf0b6cd60b99f92d,0xe16cb96df60bb72,0xdf0a47df33011010,0x10b75dfb18df0792,0xbb0f00f02200e10,0x3b03a3a3b3b60b6,0x505774df3b0e3101,0x60b0440a20203b00,0xfe01210e20060b,0x1210e20060b60b01,0x260b60b2f68dfde0,0x523310102030e23b,0x58df125044022050,0xf8b6df0672df500,0x457df25330250526,0x4403b6f4df5c7df0,0x4402533500918df0,0x401d58df5204500,0xfb6bfb6be0f3c045,0xc2e33c33c3cc96df,0x557df3cf47df8c8,0xc7df3ccbf2b3c03c,0x93c40a18df725df5,0xa113b3b7f0f7f0f9,0xa103b03b11330e1,0x9e0525260b60b044,0x607700a7f2e0a7f,0x7050575779750506,0xb0e044075bb02df7,0x97e052521e06460,0xa01dfa01df0092e,0xdf12ba72df0e014e,0x21f48df60b60b6e0,0xe02b0e014e010525,0x60b0e02b02b0e016,0x5e034e0ad78df60b,0xdf7dd71e090f1a1,0x715e03052523e099,0xdf1d60b60b1e05b1,0xf1e09b11d1be0973,0xb8d4df04a7df630,0xf30f2ad4df53d6df,0x5df058df60b60b30,0xc7df30fde052524d,0x2df14e28df605dfa,0xf215dfec7df60f97,0xb60b01003a15038d,0x2a23a3a0202aa60,0x770440a90f0e302,0x4067637375252606,0xbdddd044075b0e30,0xdfd27df505060b60,0xbd3df9b330505964,0x40828dfa43030440,0x40a28df4328df30,0xdf3040c28df74303,0x8df3040d28df4428,0xb01df040038df452,0x60f0060b60bb01df,0xbebebde0525260f,0x60b60b9e05252646,0x440d0df9e0525200,0x7df0202e26440b7b,0x344304068fa44c5,0x1226440b7b422304,0x503404068fa4010,0x75df451516141225,0x4505034040777dfc,0x5204406440b04404,0x1414047e0448e052,0x447e044e05252046,0x44e05151406440b0,0x1226440b7b447e0,0x50503404068fa401,0x42a433aa6440b22,0x10414301014a0402,0xdf4116440b44040,0x40bb4d57df50500a,0x47336b7110100e10,0x1014752524604040,0xeceb440401041430,0xdf52520400b4eb11,0x10100e10404c4e57,0x337a460404033a71,0x2420e47330402042,0x5df4314141434020,0x16440b11eceb4480,0xe87df4f57df52521,0x1140100e140e1040,0xe2116440b4431df,0x104078f4067df020,0x236440b40110100e,0x40b2031414ce0200,0x2051519e02002364,0x33646440b40b4b0f,0x167df4505040400f,0x4404010414301014,0x200e2116440b4ec,0x100e104078f423f,0x8f0201e236440b11,0x440b402201010407,0x2031414ce0200236,0x2024a116440b4ec,0xe104078f4367df,0x334604040471101,0x4143050547450504,0x52116440b4eb4431,0x40697df4467df52,0x2526440b110100e1,0xb40b16e015e0105,0x330402042aa64644,0x404340202420e4a,0xb0f46040400e4304,0x60e4733545252427,0xe430404043404064,0xf3345050406440b0,0x40404305054567d,0x5e052526440b0e43,0xe052526440b16e01,0x52526440b16e015,0x52526440b16e015e,0x42646440b40b46e0,0x4340202424a04020,0x7df52525450b0e43,0x4040b0e43440403a,0xb4667df5252040,0x406440b0e434304,0x4305054767df4505,0x7baa0d0df1e20e43,0x440d0df30d0df7b3,0x7df3454dfa39e27b,0xaa47b443443a4417,0x4004a0e4a3342242,0x7b442242b25df434,0x4140a44277df4242,0x6b827df6b1200243,0x18df32b002b426df,0x2b836df446b36b1,0x6df3cbfe18df32b0,0x2b02b03cd5df447d,0xb336bfb2b341e040,0x7df3c44e0f000e40,0x44bc7df4340040a8,0xfb1e40b44705df43,0x4e0f46b0e46b336b,0xf4344040d87df3c4,0x446b442b4340bc7d,0x297df00424233fb,0x44344fc7df434004,0x4fb446b46b20e422,0xf43c0e43c33936df,0xfc7df4344040497d,0xdffb446b442b4340,0x4b97df113c444e6,0x41443e041002b404,0x3f0f714e013e0227,0xa0df44a0e04003,0x31412e0c87df403,0xa0e040033f0f743e,0xc87df40300a0df44,0x3744f0f4031412e0,0x31411e031e02003,0xe040033744f0f23e,0x44f0f4031411e031,0x15e0100a0df44a7,0x2337a464433a711e,0xe43470e47334224,0xeceb42242c25df43,0x744887df22336433,0x24c3f12112434141,0x34c97df4867df424,0x7277664402002040,0x272c02df2e797722,0xb662c0df7148df72,0x7df002df967df88e,0x99060060909c2fd9,0xdf7bdc0df1e01e2,0xf00fe01e25e07bdc,0x270f70f926df078d,0xa67df6e5df2ae6df,0x2df1af102dfa58df,0x748df22fe97dfe0,0x7fb1f020020c62df,0xf30f30f2e0df60fb,0x24d6df20e60ff96d,0xf157df46f60f60f,0xe0200254fc58df6,0xc48df0a7df012df,0x242744d41df058df,0xc0041e045e0f90df,0x7f5e05a5a008ec8e,0x27df2a0dfc7f1e0c,0x58df3526df2a0df9,0x458df37e032a0df3,0xf731f05fe03253df,0x80df77a7e01e1731,0xe1711731f7e01e18,0x171880df77a33770,0xdf178df033070077,0xb3bec0dfec0dfa26,0x158dfaa3b3b00aa3,0x2dfc52df64fa58df,0x62df0758df3b3bd5,0x8b0df3ba2f3b3b0d,0x1731f731f9880df9,0xdf1999e01e17e01e,0xe1a11731f731f8b0,0x58df3b1a1333b3b0,0x31f703303b003b1b,0x880df33a0e030033,0x73331f32e0313100,0x32e031312e030033,0x58df73331f841df1,0xe011e0880df33a1b,0x3c58df00441df317,0xd58df341df1be0aa,0xa833ec18e010e011,0xf0b2211e015e0535,0x53fbd53fbd0b0b53,0xf55221ecc53fbdbd,0xdfa68df184dfb68d,0xf70fdddd70f22d75,0xddd0b70f0bdddd70,0x4df868df1e1d70fd,0xdf222af178df5528,0x22fdfd88e52df078,0xbbbb3355bbbb1aa1,0x5e0833ec30e02233,0x5352c31e01002c1,0xf203300337e0301,0x3322553578df833b,0x30000f03000f3131,0xdf3678df833ec220,0x132c32c1e1213878,0xe09880df98b0df3e,0x42644eb06fe01e15,0x744f78df4e78df82,0x229e81e20e430e43,0x7c84df7788df5e28,0x212dfb88df7888df,0xdfa88df988df73af,0x21e969697f4dff52,0x9775b9bd788df828,0x97997fa5df95a8df,0xabd6a6dc2bd8f4df,0xe2bdbd2a1e28a2e2,0xaa25fad88df78890,0xae88dfd84df]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_8:=[[w23,w2,w12,w3,w1,w4],[w23,w2,w3,w83,w1,w4],[w23,w2,w3,w18,w1,w4],[w23,w2,w3,w1,w65,w4],[w23,w2,w3,w1,w32,w4],[w23,w2,w3,w1,w4,w72],[w23,w2,w3,w1,w4,w17],[w23,w2,w3,w1,w4,w7],[w114,w2,w3,w1,w4,w7],[w220,w2,w20,w3,w1,w4],[w372,w2,w3,w1,w4,w7],[w64,w2,w12,w3,w1,w4],[w64,w2,w3,w1,w32,w4],[w64,w2,w3,w1,w4,w17],[w64,w2,w3,w1,w4,w7],[w9,w187,w3,w1,w4],[w2,w187,w20,w3,w1,w4],[w2,w187,w3,w1,w133,w4],[w2,w187,w3,w1,w4,w7],[w2,w3,w1,w171,w4,w7],[w2,w1,w171,w112,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_8 : LevelN true s10_T 6 s10_d_6_8 := levelStep_fast (nl := 1881) (nx := s10_x_5) (decHints s10_P 502 [0xdf82828b8b68b68b,0x8df99c412dffd888,0x198df0e79bc3df2a,0x9f4dff88df7412df,0x2873e270e26760e7,0x8897098df194df72,0x9697812df7598df7,0x10f988df996dc996,0xaa8df97982928982,0x4df974d4df93d4df,0xc0e9e75df998dfe8,0xf6dc6dc99a98df9b,0xe210f2210f210f10,0xa8df7d88df2210f2,0xd03dfc03dfba8df9,0xa8df8989aa7e03df,0x7277676722af4df0,0x612df2e797878282,0xd7472df71a8df75b,0xa3e2cd26dc6dccdc,0x6a8df725f7298dfa,0xdf1e7228989bf4df,0x7b88df7a67676688,0x7294df7878282727,0xd7f998df1e7198df,0xf7f25df77b98df79,0xf6eb60eeb79c035d,0xff88df8282eca88d,0xf9771f7498df512d,0xf4dfbccf4df9a98d,0x282006eb60eeb99c,0x1e9696991e095e08,0x775b9bdea8df8282,0x79970b5df9fa8df9,0x3a636ebeb1df4df9,0x68b68b11e015e083,0x73dfbb57b57b8b8b,0x71cc3df8b8df133f,0x7ef4df2b8df7330e,0x115757b116767717,0x7337b8df71330e17,0xf636360b8df3737,0x35351b8df37b3370,0x131310e370e37335,0x36eb3eb33135df33,0xdf32b8df5357b116,0xe2113130e17333b8,0xfe01e85e01e20201,0xe909696900828200,0xeec003e22e096e00,0xeeb8282de06ec60,0x337b91e095e06eb6,0xeb31e0100eb13e08,0xdf778b0df2e10636,0x4fe01e15e08b0]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := (((s10_d_6_0 ++ s10_d_6_1) ++ (s10_d_6_2 ++ s10_d_6_3)) ++ ((s10_d_6_4 ++ s10_d_6_5) ++ (s10_d_6_6 ++ (s10_d_6_7 ++ s10_d_6_8))))
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append (LevelN_append (LevelN_append s10_l_6_0 s10_l_6_1) (LevelN_append s10_l_6_2 s10_l_6_3)) (LevelN_append (LevelN_append s10_l_6_4 s10_l_6_5) (LevelN_append s10_l_6_6 (LevelN_append s10_l_6_7 s10_l_6_8))))
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 2069 = s10_d_6.length := by decide +kernel
def s10_d_7_0:=[[w200,w0,w2,w3,w1,w4],[w200,w0,w2,w3,w1,w4,w7],[w48,w11,w0,w2,w3,w1,w4],[w48,w5,w0,w2,w3,w1,w4],[w48,w0,w2,w3,w1,w4],[w48,w0,w2,w3,w1,w4,w7],[w425,w11,w0,w2,w3,w1,w4],[w604,w11,w0,w2,w3,w1,w4],[w269,w11,w0,w2,w3,w1,w4],[w269,w0,w2,w3,w1,w4],[w430,w0,w2,w3,w1,w4],[w43,w11,w0,w2,w3,w1,w4],[w43,w13,w0,w2,w3,w1,w4],[w43,w8,w0,w3,w1,w4],[w43,w5,w0,w2,w3,w1,w4],[w43,w14,w0,w2,w3,w1,w4],[w43,w39,w0,w2,w3,w1,w4],[w43,w28,w0,w2,w3,w1,w4],[w43,w167,w0,w3,w1,w4],[w43,w0,w128,w3,w1,w4],[w43,w0,w2,w20,w3,w1,w4],[w43,w0,w2,w12,w3,w1,w4],[w43,w0,w2,w96,w3,w1,w4],[w43,w0,w2,w3,w295,w1,w4],[w43,w0,w2,w3,w18,w1,w4],[w43,w0,w2,w3,w132,w1,w4],[w43,w0,w2,w3,w1,w84,w4],[w43,w0,w2,w3,w1,w32,w4],[w43,w0,w2,w3,w1,w4],[w43,w0,w2,w3,w1,w4,w17],[w43,w0,w2,w3,w1,w4,w7],[w43,w0,w3,w1,w15,w4],[w109,w0,w2,w3,w1,w4],[w110,w11,w0,w2,w3,w1,w4],[w110,w0,w2,w3,w1,w4],[w11,w13,w0,w2,w3,w1,w4],[w11,w8,w0,w2,w3,w1,w4],[w11,w5,w0,w2,w3,w1,w4],[w11,w5,w0,w2,w1,w4],[w11,w14,w0,w2,w3,w1],[w11,w57,w0,w2,w1,w4],[w11,w28,w0,w2,w1,w4],[w11,w27,w0,w2,w3,w1,w4],[w11,w34,w0,w2,w3,w1,w4],[w11,w19,w0,w2,w3,w1,w4],[w11,w41,w0,w2,w3,w1,w4],[w11,w47,w0,w2,w3,w1,w4],[w11,w0,w9,w2,w3,w1,w4],[w11,w0,w9,w2,w1,w4],[w11,w0,w36,w2,w3,w1,w4],[w11,w0,w2,w16,w3,w1,w4],[w11,w0,w2,w20,w3,w1,w4],[w11,w0,w2,w12,w1,w4],[w11,w0,w2,w3,w1,w25,w4],[w11,w0,w2,w3,w1,w15,w4],[w11,w0,w2,w3,w1,w4],[w11,w0,w2,w3,w1,w4,w75],[w11,w0,w2,w3,w1,w4,w45],[w11,w0,w2,w3,w1,w4,w7],[w11,w0,w2,w3,w1,w7],[w11,w0,w2,w1,w32,w4],[w434,w0,w2,w3,w1,w4],[w435,w0,w2,w3,w1,w4],[w13,w8,w0,w2,w3,w1,w4],[w13,w5,w0,w2,w3,w1,w4],[w13,w14,w0,w2,w3,w1],[w13,w14,w0,w2,w3,w1,w4],[w13,w14,w0,w2,w3,w4],[w13,w57,w0,w2,w3,w1,w4],[w13,w28,w0,w2,w3,w1],[w13,w28,w0,w2,w3,w1,w4],[w13,w27,w0,w2,w3,w1,w4],[w13,w167,w0,w2,w3,w1,w4],[w13,w19,w0,w2,w3,w1,w4],[w13,w41,w0,w2,w3,w1,w4],[w13,w233,w0,w2,w3,w1,w4],[w13,w0,w203,w2,w3,w1,w4],[w13,w0,w9,w2,w3,w1,w4],[w13,w0,w128,w2,w3,w1,w4],[w13,w0,w88,w2,w3,w1,w4],[w13,w0,w2,w169,w3,w1,w4],[w13,w0,w2,w16,w3,w1,w4],[w13,w0,w2,w12,w3,w1,w4],[w13,w0,w2,w42,w3,w1,w4],[w13,w0,w2,w3,w394,w1,w4],[w13,w0,w2,w3,w69,w1,w4],[w13,w0,w2,w3,w49,w1,w4],[w13,w0,w2,w3,w18,w4],[w13,w0,w2,w3,w1,w25,w4],[w13,w0,w2,w3,w1,w15,w4],[w13,w0,w2,w3,w1,w32,w4],[w13,w0,w2,w3,w1,w4],[w13,w0,w2,w3,w1,w4,w75],[w13,w0,w2,w3,w1,w4,w45],[w13,w0,w2,w3,w1,w4,w17],[w13,w0,w2,w3,w1,w4,w7],[w13,w0,w2,w3,w1,w17],[w13,w0,w2,w3,w1,w7],[w161,w0,w2,w3,w1,w4],[w162,w0,w2,w3,w1,w4],[w201,w0,w2,w3,w1,w4],[w56,w5,w0,w2,w3,w1,w4],[w91,w5,w0,w2,w3,w1,w4],[w229,w2,w3,w18,w1,w4],[w29,w5,w0,w2,w3,w1,w4],[w29,w0,w2,w3,w1,w4],[w639,w0,w2,w3,w1,w4],[w8,w5,w0,w2,w3,w1,w4],[w8,w14,w0,w2,w3,w1,w4],[w8,w39,w0,w2,w3,w1,w4],[w8,w28,w0,w2,w3,w1,w4],[w8,w27,w0,w3,w1,w4],[w8,w34,w0,w3,w1,w4],[w8,w19,w0,w3,w1,w4],[w8,w40,w2,w3,w1,w4],[w8,w0,w9,w3,w1,w4],[w8,w0,w36,w3,w1,w4],[w8,w0,w2,w20,w3,w1,w4],[w8,w0,w2,w30,w3,w1,w4],[w8,w0,w2,w12,w3,w1,w4],[w8,w0,w2,w3,w83,w1,w4],[w8,w0,w2,w3,w18,w1,w4],[w8,w0,w2,w3,w1,w65,w4],[w8,w0,w2,w3,w1,w32,w4],[w8,w0,w2,w3,w1,w4],[w8,w0,w2,w3,w1,w4,w72],[w8,w0,w2,w3,w1,w4,w17],[w8,w0,w2,w3,w1,w4,w7],[w8,w0,w16,w3,w1,w4],[w8,w0,w3,w1,w4,w45],[w8,w23,w2,w3,w1,w4],[w61,w0,w2,w3,w18,w1,w4],[w61,w0,w2,w3,w1,w4],[w61,w0,w3,w18,w1,w4],[w61,w0,w3,w1,w4],[w37,w0,w2,w3,w1,w4],[w80,w5,w0,w2,w3,w1,w4],[w80,w0,w2,w3,w1,w4],[w5,w14,w0,w2,w3,w1,w4],[w5,w14,w0,w2,w3,w4],[w5,w39,w0,w2,w1,w4],[w5,w27,w0,w2,w3,w1,w4],[w5,w34,w0,w2,w3,w1,w4],[w5,w167,w0,w2,w3,w1,w4],[w5,w19,w0,w2,w3,w1,w4],[w5,w41,w0,w2,w3,w1,w4],[w5,w47,w0,w2,w3,w1,w4],[w5,w233,w0,w2,w3,w1,w4],[w5,w0,w106,w2,w3,w1,w4],[w5,w0,w9,w2,w3,w1,w4],[w5,w0,w36,w2,w3,w1,w4],[w5,w0,w31,w2,w3,w1,w4],[w5,w0,w128,w2,w3,w1,w4],[w5,w0,w2,w38,w3,w1,w4],[w5,w0,w2,w16,w3,w1,w4],[w5,w0,w2,w20,w3,w1,w4],[w5,w0,w2,w20,w1,w4],[w5,w0,w2,w12,w3,w1,w4],[w5,w0,w2,w3,w18,w1,w4],[w5,w0,w2,w3,w18,w4],[w5,w0,w2,w3,w1,w10],[w5,w0,w2,w3,w1,w10,w4],[w5,w0,w2,w3,w1,w25,w4],[w5,w0,w2,w3,w1,w15,w4],[w5,w0,w2,w3,w1,w4],[w5,w0,w2,w3,w1,w4,w6],[w5,w0,w2,w3,w1,w4,w75],[w5,w0,w2,w3,w1,w4,w45],[w5,w0,w2,w3,w1,w4,w7],[w5,w0,w2,w3,w1,w6],[w5,w0,w2,w1,w4,w17],[w24,w0,w2,w3,w1,w4],[w24,w0,w2,w18,w1,w4],[w24,w0,w2,w1,w4],[w113,w0,w2,w3,w1,w4],[w219,w0,w2,w3,w1,w4],[w14,w27,w0,w2,w3,w1,w4],[w14,w34,w0,w2,w3,w1,w4],[w14,w19,w0,w2,w3,w1,w4],[w14,w41,w0,w2,w3,w1,w4],[w14,w47,w0,w2,w3,w1,w4],[w14,w0,w835,w2,w3,w1,w4],[w14,w0,w9,w2,w3,w1,w4],[w14,w0,w36,w2,w3,w1,w4],[w14,w0,w323,w2,w3,w1,w4],[w14,w0,w2,w887,w3,w1,w4],[w14,w0,w2,w16,w3,w1,w4],[w14,w0,w2,w20,w3,w1,w4],[w14,w0,w2,w20,w3,w4],[w14,w0,w2,w12,w3,w1],[w14,w0,w2,w3,w18,w1],[w14,w0,w2,w3,w1,w25,w4],[w14,w0,w2,w3,w1,w15,w4],[w14,w0,w2,w3,w1,w4],[w14,w0,w2,w3,w1,w4,w75],[w14,w0,w2,w3,w1,w4,w45],[w14,w0,w2,w3,w1,w4,w7],[w14,w0,w2,w3,w4,w7],[w102,w0,w2,w3,w1,w4],[w118,w0,w2,w3,w1,w4],[w22,w0,w2,w3,w1,w4],[w22,w0,w2,w3,w4],[w57,w0,w2,w3,w1,w4,w7],[w93,w0,w2,w12,w3,w1,w4],[w93,w0,w2,w3,w1,w4],[w58,w0,w2,w20,w3,w1,w4],[w58,w0,w2,w3,w1,w4],[w39,w19,w0,w2,w3,w1,w4],[w39,w0,w2,w16,w3,w1,w4],[w39,w0,w2,w3,w1,w25,w4],[w39,w0,w2,w3,w1,w15,w4],[w39,w0,w2,w3,w1,w4,w75],[w39,w0,w2,w3,w1,w4,w45],[w39,w0,w2,w3,w1,w4,w7],[w123,w0,w2,w12,w3,w1,w4],[w123,w0,w2,w3,w1,w4],[w28,w34,w0,w2,w3,w1,w4],[w28,w19,w0,w2,w3,w1,w4],[w28,w47,w0,w2,w3,w1,w4],[w28,w0,w36,w2,w3,w1,w4],[w28,w0,w2,w16,w3,w1,w4],[w28,w0,w2,w3,w18,w1],[w28,w0,w2,w3,w1,w25,w4],[w28,w0,w2,w3,w1,w15,w4],[w28,w0,w2,w3,w1,w4,w75],[w28,w0,w2,w3,w1,w4,w45],[w28,w0,w2,w3,w1,w4,w7],[w173,w0,w2,w3,w1,w4,w7],[w177,w0,w2,w20,w3,w1,w4],[w177,w0,w2,w3,w1,w4],[w360,w128,w2,w3,w1,w4],[w27,w0,w128,w3,w1,w4],[w27,w0,w2,w20,w3,w1,w4],[w27,w0,w2,w12,w3,w1,w4],[w27,w0,w2,w3,w18,w1,w4],[w27,w0,w2,w3,w1,w4,w7],[w362,w0,w2,w3,w1,w4],[w63,w0,w36,w2,w3,w1,w4],[w63,w0,w2,w3,w1,w4],[w34,w0,w2,w12,w3,w1,w4],[w34,w0,w2,w3,w1,w32,w4],[w34,w0,w2,w3,w1,w4,w17],[w34,w0,w2,w3,w1,w4,w7],[w281,w0,w128,w2,w3,w1,w4],[w281,w0,w2,w3,w1,w4],[w167,w0,w9,w3,w1,w4],[w167,w0,w2,w20,w3,w1,w4],[w167,w0,w2,w3,w1,w4,w7],[w310,w0,w3,w1,w4],[w81,w0,w2,w3,w1,w4,w7],[w312,w0,w36,w2,w3,w1,w4],[w312,w0,w2,w3,w1,w4],[w67,w0,w9,w2,w3,w1,w4],[w67,w0,w2,w3,w1,w4],[w125,w0,w9,w2,w3,w1,w4],[w125,w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 2069) (nx := s10_x_6) (decHints s10_P 13723 [0x4e20b0b1e2661e2,0x68dfe58df22021b,0xe2519df22ba8df22,0xdf7b37baafd0df1,0x39e27b44fd0df3fd,0x43443a44e4f316fa,0xf4dbdb44569dfeb4,0xdf40f49df044277d,0x4849df34168dff58,0x44fd0df544939df4,0x412ff3f42c42427b,0x101e430e43a4404f,0xf048af40c4ed49c4,0x40404362df040064,0x30013f5e040e040,0x3f6b5b5b6b3e042e,0x4dfd8fcb4df9b9b0,0x5df05f0e01e4df0e,0x14fdcf9cf715df90,0x3f8ff4f09fc2f9cf,0x24f391df405f0e03,0xb4000e3003e81df0,0x240b9cf646181df0,0x66f56f2ecf54582f,0xdf391df40e0158df,0x981df9cfa39df719,0xf336f009cf32f9cf,0xf0046f044039cf76,0x440322f091df372,0x4eb400444e071f03,0x58df4777df42c4db,0xcf0e0f39df440e05,0xd71df4415fe8f449,0x40066f456f4a81df,0xc4200e41e0403ccf,0x434952df0400ed49,0x5e040404462df043,0x30e03300c0e0404,0x5d40c4000b04041e,0x2df043434852df04,0x4040e04043e0466,0x3005d0033ed9c0e,0x400ed49c4504041e,0x4862df043434b7f0,0xb0e04042e041e040,0xe2041e030e03304,0xa38df220e00b0e26,0xdf2210e28a8df212,0x37b00fe0df1e2229,0x200204403fe0df7b,0x30022000e2a6f0e,0xe160e10443e0d2f,0x38df10100e12110b,0xf0df1e2529df2e1d,0x29441f0df1e19a91,0x4439f1e11e23e11e,0x9c45053e02021e1a,0x43434b7f044e0ed4,0x4042e050e0204040,0x30e0403304b41e0,0x115242545112041e,0x10e2df004002d494,0x480e411447f2df34,0xdf0042240e54221f,0x334421df4400cb1,0xf1e20340b6f406c4,0xdf5e28220212924d,0x22904df12e212604,0x4c0df02e20259e25,0x4c0df34c0df838a8,0x33ca1df334fa3833,0xdf6b1df203f21e3a,0xf27a1df2735dfb54,0x5b6b254dff44dfc6,0xdd4df00d2f006b5b,0xd15dfae4df2b1df1,0x9b9b7e4df1d6f16f,0xe033255221f8821f,0xf035f4f6f41b1df0,0x9b9b034f49f1c1d,0x3ca5df03000e3003,0x300313313e0ac3bc,0x42e020e050e030,0x5df031e035e03033,0xe0f0f3730e02028d,0xe0313312d5df034,0x550021f21f0088,0xe05c1df0e030e022,0xa32e03033fb1df0,0xfa3e080f77a606df,0xf0800afe5dfa2f5d,0x302c1df0e0205021,0xb6f4e0a0a9b1df00,0x8282266df0ab1df0,0xc1dfae05032323e0,0x2ae081e038837e0a,0x201e23e01b0201e,0xa9f7e03221df838e,0x3112007d39300fe0,0xb0331132326d7df3,0x331cb7dfbb7df301,0x21f80e31133bc7df,0xcc3033523253523,0xe03300440e073f3,0xdb1df004c8b8b4c,0x708df39f1e0a48df,0x21f800bb408dfe4f,0xdf89f0250321df00,0xe03069f2e0bb0ca1,0x23e0f2f2fd2059f3,0x8df2938df220200e,0xaf2f8a821fbb283,0xa3220220299f1e20,0xf272443305503c6f,0xdf021e0202000e0d,0x2568df2668df2a38,0x20280021f00e0df0,0x31e02029c1df200,0xf3932e04b1df030e,0x1331f98df033e020,0x30021f021f808003,0xf2e0303302025050,0x30043e07b1df0079,0xdf0e2380df2920e0,0xba8df32838df2568,0x321f838331e23112,0xe25320380df3321f,0xf305b1df0333e232,0x3f28d244055022d6,0x2938df2668df0e2c,0x1f83c3f33213233e,0x31e2020532e23232,0x44220c6f032b1df3,0xdf13e0d0f77a0550,0x9df0a3e02021a9a8,0xadc1df80021f0a00,0x73f3e030e0a05002,0x220e080e260e22e0,0xa8df212a38df21e0,0x380081e252210e2b,0xe250e20020440388,0x3e073f0302022000,0x8df044e03d474044,0x53e0202043434c3,0x30a8080021f021f5,0x305050020200403,0xb1df0300e6f0344e,0xdf00400db4eb4008,0xdf144849df341b38,0x4524254511244c98,0x4202c403384421f5,0xeb1df459f545252,0x882882440e040304,0x9df99f29c1dfa6f2,0xe5bc1df5132312f5,0x383381e538831e81,0x389f1e5349fdc1df,0xe5051e30e29b1df3,0x2e52506240e6400,0xdf0409d1df0d1df4,0xca8df314538df8d1,0x64646e64e51326f4,0xbd1df34e5b9f5e56,0x6d1df7d1df34d1df,0xad1df35d1df07f44,0x9c4c0f0432d1df44,0xdf04642df40c4ed4,0x404049af0400652,0xcd1df2b2e043e04,0xe160e10e042e030,0x28df1120e150e10b,0xbd0dfb29df110e0d,0x1900bd0df9bd0df9,0x1df000e1df04401e,0xe00e10104401e1fd,0x100e1002b002b0,0x4040e0c0f41e011,0x2b2e040e010e0404,0x542df40c4ed49c4,0x83f0400652df042e,0x40e042e0300be1df,0xf4e1df40983df022,0x35223dc88dc020c9,0xdf19d3df9f1df255,0xef1dfedaa122f7e3,0xed6f1df9c372df9c,0xf1dffe1df4b33ed,0x400c0cf42df004b0,0xdf4b5f1dfdf1df04,0xc327f4b8f1df7f1,0x1df1f1dfe9f0e30c,0x1f044fd9f55faa9f,0xb06b0e0111e0c0f7,0xf0e010e09b0d2f05,0x1dfed9c9ced2e071,0xf1e03242df0c0cfe,0xdf1e0362df0a02d,0x2df00a2f47f0029,0x2df01b001b5e032,0x45dfd54df0030e0b,0x130303030300139,0xf290df1b1b010030,0xe1df290dfde1df57,0xce1df802df0f1dfe,0x12df32e0342df0af,0xdf290df0c02df030,0xf1af3f9f290df902,0xfe02df303303290d,0x32af30e033031f1d,0xf0e0002df0102df0,0x83f05fe01ae0da5d,0xf8c0df412df8c0df,0xdf512df31e0212d,0x612df31e03af038c,0x2df102df3e0344f,0x2df006afde059e00,0xdf4b0c0c4b6e0c6,0x4b1e05def0df5def,0xe0712df3e00c4b0c,0xf32df06fe0706df3,0xf390df3e0d62df00,0xf3a12df390dfb12d,0x390df1e03390df65,0x2df00355fd12df30,0x1e0551e067f2e0e1,0x50e020805d0e022,0xc0e072f0fd1df2e,0xf36af00c00ed0c9c,0x462df0a030cd52d,0x27f0c0e00c5d0c1e,0x2df1b1e0202df0e0,0x5a1df34030114012,0x1bb325525d383010,0xd33472df9c1e3133,0x42df30e0330c3ede,0x562df43033142df0,0xd2e30c330c0c0034,0x6f9c409c02240e34,0x7f25520b660b0209,0xc77932f296df98b7,0x132df009ced9c0c0,0xc9c044039ce52df3,0x822df4bed9c0c9c0,0x5f1df5d5d4b922df,0x2df7777ff9fc22df,0x660212dfb22dfa1,0x60e00b0e00b0b1e,0xe036f090e0807b0e,0x2df309c5d0c0c9c2,0xe0662df09c039cf5,0xed9c0e09ced9c1,0x1404af1e047f005d,0x63010c91df340301,0x313318b37b3830b6,0x30e0335d30c39c0e,0xf43033032dff22df,0x9c33ed9c0034762d,0x80ad0e371e35d5d3,0xe020e0551e02200,0xe046f00e1df2e05,0x2dfb32df9ced9ced,0xf300c005d00f5f82,0x332df03fe1df162d,0xd32df0c6e0862df0,0xa2f0232df007f1df,0xf5f0432df001b1e0,0xb0050c55004b05d0,0xf0cd1df0050c5004,0xbf5f5d4b1b1b0013,0x22df4b0c87f0c4b4,0x5f5d05df5f5df5f9,0x4baaf532df4b1e0f,0x32df00522df0f1df,0xf0622df04b932df7,0xf4be32df0c4b722d,0xf0e04b0c000c8f1d,0xf0be1dfa32df832d,0x34030114f1f3833a,0x7df32552010991df,0xf33ed9c0e3133183,0x2df222df30e03337,0x34962df4303332,0xbed0e3a4e30c4b4b,0xc425520b669c60b0,0xc05540500d1df0,0x79981df2cf98b97f,0xd9ced0c9c0e0c9c7,0xb32df0e0ced9c9ce,0xdf0cdf1df0e0c87f,0x30c000c0b42dfa42,0x40c4000c3ff1df0c,0x7f902dfe42df007f,0x2dfd42dfb12df779,0x1e01100303030341,0x32e030e012e0c0f3,0xdf3912df0c33ed9c,0xaf030e054f030232,0xe01bbe033e033e09,0x7f5c0df97f5c0df4,0xe035c0dfa7f31e07,0x1df452df30812df5,0x1f5e0172df3e039f,0xb0b66360b0b30e0b,0xda8df18ba7f7b887,0x66406017f9c4176f,0x9c9ced9ced7709c0,0xc9c0c0e5d2e39c3,0xf09c0052df1afe7f,0xdfd7f9ced65f77a7,0xf235d885d0440512,0xf1bb452df25535a6,0x1df0c41091dfea8d,0x3b3b00c0554050ae,0xdf0c9c0c0ced5d0c,0x30c30e0ce32dfd32,0x52dfe02df072df2e,0xf00c00c0252df0c1,0x37fd12df3b3b452d,0x440612df262df0c,0x50e020e060e00b0,0xced2e0c0f0e013e,0x2e03ed9c31e09c0c,0x5e0337f0c31e06af,0xe040e083f7e054f,0x1e04040e04040e04,0x3ed9c0e0641e00b4,0x45d0405d0e040e03,0xe0852df42e0300c4,0xe020404403443042,0x1e0221e04042e050,0xc9c44ed040e055,0x2df1e031e040e033,0x43042e0952df40e1,0x10e040404044034,0xc0f41e0113e040e,0x832df9c44ed0441e,0x300c447af04400,0xe064f4067f0e0b1f,0xf00404040443e044,0x141004001498fb1,0x6a0df1b549df0040,0xfb22df6a0dfd42df,0xdfd7f34af006a0d,0x2df5af446a0df36a,0xdf712df00a32df43,0x2df3d9f262df3122,0x272df03422df4484,0x52dfc7f02afb02df,0x19e0022df00400c,0xc0dfe42df6c0df7e,0x36c0dfe7f3c22df6,0xdf03e9f072df35e0,0x72df0e054f6e0442,0xe020e060e069e02,0xe62e025f0e018e05,0x8834e06001e61e01,0x1e0672dfae081e03,0x8e050e020e060e08,0x1e52e0791df0e01,0x1e050081e038831e,0xe0772dfce05001e5,0xc181034dfa83df10,0xd3df1a120e150e1d,0xf72df2d2f3df0e1e,0x112d2dcaf9cf2df9,0x44016cad2df00baf,0x72dfdaf1e0df1990,0xa72dfc1f33116c1b,0xb15b10e0972df0e1,0x100e1ab4df19b16,0xd315df10e0bd4df1,0x195f6c6cbaf2d992,0x5f43f2df4f7f0e01,0x2f32b10019e2df07,0xf11182df01102b3e,0xf1007e1ea5df655d,0x30303031e0a75d,0xf992f174f102b02b,0x192f1e190092f992,0x1e82df11faf001bf,0xa5df010182df102e,0xa65df19d1ac1bc1f,0x2e030303030013e0,0x330192fd82df1001,0x3301972dff82df10,0xf0792df074f019e0,0xf192f1882df11b5d,0x74f4e0a82df1b82d,0xbf92f2bf92fde0,0x9e0092df4e092f5e,0xe01011c5df0b92df,0x552790df88790df0,0xdf2df90e03bf3e02,0x2df0e018f02d2d00,0xe02b0e06c3e0108e,0xf2b7a2df2b003bf0,0xdfabd92dfaba06d,0xe92dfabf92dfab49,0x2b1e02b2b002b2b,0x2b02b2b02b02b02b,0x2df490df2b2b048f,0x2bc92df490df0a,0xab490df1a2dfab2b,0xa72df4bfab2b002b,0xdf08a2df02b02bab,0xfcfca80f7780fb06,0x6c02d090093f3e0a,0xe010be2df0e038f0,0x5bf00490df3a2df0,0x93f2e02b1e0b6f,0xa1436dfada2df151,0xe56c2cd88cd556c1,0xd1df126df2aa2df0,0xc2c6bf00626df00f,0x2df118f6c002d996,0xc44f2df46c016cce,0x6c06ccd6c6d2df06,0xf02b2b00b72df6c0,0x66df01b2df0faf6b,0xdf3e02552cd88cd3,0xdf0e0402d0900ea2,0xe2df0ac2df0e0bf2,0xf1e06c2e0cd0010d,0xa6df991210e0ea2d,0xb90e690b2291910,0x6df7792290e5920b,0xf0092d0e9db0e9b8,0xc0e904401991bb2d,0xb2df99cd5b2df996,0x91610bf0e9c92df6,0x690b669191fa6df9,0xf0097b8890b0b90e,0xd96c900db9008a6d,0x11998f2df9912d9c,0xab2df0945f2df490,0x2b2b009909092d9,0x8890b660bdb09099,0xcd06c040093e07b,0x91e0cd093e01092e,0x17b1810b9193e100,0x2d11eb0e12d6df17,0xdf96c9cd441192d9,0xdf044000e19008b2,0x882df0e1d92df9b2,0xdfbc2df121ad88ad,0x8f186f1627df1f6,0x22a3f0e54c2df0e2,0x5f008f6df000e1df,0xc2df92d92d407df8,0x2df16c6c005b2df5,0xfbaf9f2dffe2df1c,0x2df4fb2df0112b2d,0x6c4b2df03b2df46f,0x2b00daf6c2df6c00,0x2bbe1df3c2df28f,0xf52f8852f01bf85f,0xe02552b77df04d2d,0x2dff2df09008bf3,0xdf2e040721df002d,0x8bf3e06c1e0100f2,0x156c1680df17b100,0xe1b57df1a1e16c0e,0xdfef2df92dc57df0,0x10e92d9a2df2d003,0xe10ca2df0008f1,0xf4411aa2dfa3f044,0x1a82df0e1e92df9b,0xdf126c16c3e1cd18,0x992c0e1d77df1e77,0x16c4c2df1196c92d,0x4000e16c007bf441,0xf0e1f92df5d2df04,0x20b66960b0b9b82d,0x59191d57df290e59,0xdf779a97df991515,0x2d1e96c9db0e91a7,0x96c5c2df96c2d1e9,0x2df0e9119900abf9,0x1df4948d2df09108,0xe90a2df9d2df02d,0xbb39f4c8b8b4c2bf,0x8df05e2dfa57dfbb,0x9098f0dd2df3e076,0xdf1e0a92df6c002d,0xd2df2e02b00102f2,0xf194f12d6df10e0d,0xe10e0b57df1d77d,0x8df138df10e01010,0x2df6c08f92d92d33,0xed2df01100116c99,0x2b112b02b43f2df4,0x17101102b4fd2df4,0x101a1e77df1921df,0x2d0100d28df011e0,0x1006c007c2df900,0xe02b1e0101002b0e,0x8890b660b00102b0,0x88df093e01011e0a,0xc00cd090e0909002,0x8cd0093e09011e06,0x3e01011e02552cd8,0x2df00b88df06e2df,0x6c0e06c9002d07e,0x7e2df3e0eaf012e,0xdf0101b014e05e10,0x119fe09101df9101,0x1717b1810b0e160e,0xddb120f90e1b28df,0x9cd330e191192d92,0xee2df090bd2df6c9,0xd82df0e1911a2df,0x20e150e1cd181044,0xdf6c0e1c28df13b1,0xdf96c92d992c1ee8,0xdf330e16c116c6c2,0x2df06c0cd2df1af2,0xf82df0e16c14bf1f,0x1d0f1710440e82df,0xf8df014e0101a11d,0xdf9002d821df101f,0x106c00dc2df1af2,0x2b2e01001002b3e,0xe10b0e160e12b0e,0xd28df11e01120e15,0x2d96c92ddb110e0,0x6c0018f04401e190,0x2b0e010104401e1,0x44664401011002b0,0x28df0047b4840b0b,0x441416441414400f,0xcd40e0409332d90b,0xe2df3a2df46c44cd,0xf431414103400401,0xe542cd480e4292d,0x38df004e57df24,0xdf44151554121440,0x6c339442dcd4519,0x402e2df5bf40e04,0x4314141092df0340,0xf43d470e4392df,0x400438df042e0a4,0x440719df043e0101,0xf7b2df09002d02d0,0x1d2df0e1f0440028,0xb2e030fa2df06c00,0xdf03001010042e02,0xf12c1db1eb100692,0xf0e0138df001c57d,0x48bf9442d944f80d,0xf6c442d2dfea2df4,0x403e2df93f44dd2d,0x2df40e074f011010,0xf45d2df4c90df49b,0xfd2df2b02b02b49b,0x2df402b02b40e02b,0xdfc90dfa39df2b3f,0x2b6b2dfc90df9d2,0xb3c90dfee2df32b0,0x3c2df0e2b002b2,0x2b3c1f1f2df32b2b,0x2f2b2b032b2b002b,0xf302b02b32b2b00e,0xdfae1492df2b592d,0x9f80df1bdb2e1338,0x80df9f80df9f80df,0x85f944f80df1e19f,0x1f1e16bf3bf7e2df,0x4e2df1e10b2df448,0x74f112b6a2df42b4,0x2854582406140e64,0x3df040d03df17f4,0x30b40b314628dfc,0x38831e866464ce64,0x3dfe03df3884488,0xdf4f03df4b03df37,0x4013df43903dfa03,0x2588646884803df3,0x13dfae1df40510e5,0x14528df913df040a,0x1e84e50324ba8df3,0xdf3be58844883883,0xf4813df3413dfb13,0x3613df713df4c13d,0xb0513df34d13df4,0x18e050e020e060e0,0xdf1c0df2e0c0f0e0,0x1e0f13df1c0df023,0x35e031c0df123df3,0xdfde03e13df223df,0x5b9b2a5f9b0e0323,0x4df7d4df0e9b6b5b,0xb0e15df7f4df9b8d,0x9b9b415df505df9,0x59b9b7c887c205df,0x3df233df9bc23df5,0x3df923df3b3bccd2,0xff4f633df533df03,0x9b333df433dff23d,0xb23df3b3bd23df7c,0xfe23dfce1df133df,0x9b1e5b0b6b5ba23d,0x5b4df7c5b5bd25df,0xdf5b6d4df5d4df5b,0x605df5b0f15dfbf4,0xbef4df05b5b515df,0x87b50f5b50f665b5,0x43dfe33df77997b8,0xdf14f743df643df2,0x779443df543df143,0x43dfde1df343df9,0x2e0920f920ff33df,0x153df8e01e16020f,0xbbf0e43df0353df0,0xe0253df6e01e100,0x9b2e011e01de0cbf,0x25df5bc63df6b59b,0x3df50f6be53df5bf,0xd4df163df0b4dff5,0xff4df863df4d4df3,0x705df663df0025df,0xdf0463df03f615df,0x3dfe3f7b7be3f9f4,0xf53df9b873df9ba6,0xdfaae63df063df22,0x3df473df763dfa53,0xf373df363dfc2f67,0xdfd53dfb63df273d,0xf963dfc53dfaa063,0xe2b53df263dfee1d,0x88f2e20b0b1e2661,0x419df22028e8df22,0x22ec8df01e2739df,0xf7baae3f0e2973df,0x3f7be3f7be3f7be3,0xaa5fae63df9e27be,0xfe1df773dfa073df,0x573df173dfa0f1df,0x1e0661e0d63dfbaf,0xf8df7e02000b0b,0xf7bcf0df1e01e20e,0xfe01e27e07bcf0d,0xb50021b1b52a5f20,0x35df5bc93df6b59,0x5f1150f6bf83df5b,0xf293df01b0793dfa,0xdf09b9b4d4df3d4d,0xdf2dc88dc016f805,0xa1122193df0e5993,0xfe3df693dfb83dfa,0x3df493df22f4f3df,0x83dfa93df8e3df9e,0x83df093df6cf6cfe,0x134fb93df19b9b1d,0x3df1f1df893df1aa,0x232535002c83df39,0x85dfbcba3dfac005,0xdf11acac2a3dfbc5,0xf09d9d575df00d63,0x6a3df3f75df38a3d,0x2230e532dc88dc00,0xa3df5d3dfaab83df,0x3dfaa3df112f3df9,0xf93df3a3df8d8d1a,0x3df330a3df19d9d1,0x144f5a3dfc83df4a,0x6df1a972df19a3df,0xff0fa76d5df7aaf0,0x3301aa00a11850d,0x115511dcdc118811,0xf3df0f3df1e1a122,0xa992e3df3e3df115,0xaa0021a113311a1a,0xdf7aa00a2a2016df,0xe01ea80f80fa7bf5,0x5dfa03babe5dfaa0,0xdc88a00aa9f5df4f,0xae3df1aa22a0e5a2,0x3ea1b3df9d3dfa1a,0x55f1ea2b3dffa3df,0xcb3df5a72df0b3df,0xa24b3df8821e825,0xdf29b3df020e5a02,0x5150e20e585508b3,0x9e80e5d04df5510e,0xb3dfad83dfa5b3df,0xab3df7b3dfa27fa6,0x3c3df1f93dfb72df,0xdb3df82882566df1,0x2151eb3df20c3df2,0x614df80e11c3df23,0xe04df2e12d3df6e1,0x18338181e11e80e1,0xe1fa3df33fb3df1e,0x210e20b1e20a3df2,0xe2522e96df2e284e,0x12e212bc3df2e253,0x80e2f04df22cc3df,0xf9e83dfa92e8dc5e,0xc3df9a5f1dfa4c3d,0xdf3e268221a3df95,0xe2822dc6df0e2ec6,0x22fc6df0e20d6df0,0x87bdc7baadc0e2dc,0xb3df2e27bdc7bdc8,0xac3df22db3df3e24,0xfaf83dfa6c3df0e2,0x8c3dfa6f1dfa7c3d,0xe22a3dfcaf9c3df,0x212021b5e2669df8,0x200e20251e20200e,0xf8c4f8a8c4f0e282,0x125228c4f8c4f8c4,0xdf0e2014df2212e2,0xaec3dfa093dfadc3,0xa8f1df7f1df1d3df,0x3a3dfdaf90ffc3df,0xe21211e21b1213e2,0x18a83c0df0e18111,0x3df2e18333c0df1e,0x3df4e1114df2e1bb,0x9214df7d1e1a333d,0x17d7d6c3df9769df,0x63df8f7df18d3df1,0x903301cc7b7df00e,0x50e1dd0df11dc819,0xc15b3dfdc3df0e12,0xdf0e1593df13311c,0x3df1e1a3b3df11f3,0x53f22869dfbd224a,0xe2a0e20a0e2dc6df,0xffd7df21e7df2cc1,0xe21218a8dc2bf3d,0xdfeb3df0e2a1e25a,0xa6d3df15510e2304,0xd3df293dfaa4e1df,0x969df8b314df4ca7,0x3d3df4c4c7c3df8b,0x7df1e3df002837df,0xdf2423df2968dfaf,0xbd3df073df006d3,0xd7dfcd7df7d3df0e,0xf0e4f018df0bbbbd,0x28dc8dc4c3dfcf3d,0xf52ea3df25404df5,0xbb3d3df6b3dfec3d,0xa1df504dffb3dfbb,0xfee3df137f9f1dfc,0x1dfcd3df0ea1b83d,0x7225a3dfad3dfa9f,0xc6dfed0df22a69df,0x3b288fa2a003e2e,0x8dc2df3df02a68df,0xe25a211e2a1e28a,0xdfa0e2804df0c3df,0x3df1551abd3df793,0x14df20fa572dfa0e,0x20f8c3df9b69df94,0xd7df00173df1120f,0x10dee8df1ce3dfe,0xf1dc1dc818199033,0x1517b3dffc3df110,0x1a1330e10d112125,0xe93df1d93df7f3df,0xb3df4e3df393df11,0x15e3df17a3df0e10,0xdf22c69df10f221,0xd7df000e2fc6df6b,0x2519dfac8df20d2f,0x2ef3df0e2ac8df00,0x8b3df27b7b8dc8dc,0x5a04df211c3df0e2,0x6d3df0e2a04df2e2,0x383df8f3df6f3dfa,0x1510ea583df483df,0x7aa226a3dfbe3df5,0xa11d0fd0fa7d69df,0xa23ba3e7dfaa0e0a,0xc09df05a50020052,0x1aa8a8dcaff3df0a,0xc04df5a5252a21aa,0x593dfe9fa0e1a1aa,0x1e2ae13dfade3dfa,0x200e20e10b81e266,0x519df20252288f20,0x8811e80e252200e2,0x2121221152e21e81,0x3df1593dfa10e252,0xdf12f3df1a37fa9d,0xdf22e69dfcd227a3,0xa68df0e20d6df090,0xc8df3e26c21e7df2,0x7b2004df0ac8df2a,0xe29b3df28dc8dc7b,0xfaa2121532e23230,0x3f3dfa4e1dfadd3d,0xdf7aa2251518a3df,0xdfaa33b5f3da7f69,0xdf4a03baa00a0773,0x200a2a200a4839,0xadca104dfcc8dfaa,0xaa1d3dfaa8a8a8dc,0xfa5a5252a20e3aa3,0x3df1eacd3dfa893d,0xdf1a6e3dfa1c1f4e,0xfdba37fda3dfaca3,0x3dfeb079dfeb514d,0xf00573df11dbdb9c,0xf43f3df02c2c2e7d,0xbc8df0be3df4939d,0x5dc8df5242545002,0x5cf5cf5c3df204df,0xc1ab3df90f8dc8dc,0x52524d3df23312c2,0xdfd9fad3df52c3df,0xf15e3df1a22fafd3,0x119a3df7a3df9a3d,0xf3df50b8dc820e82,0xdf2df3df973df25a,0x4df20e5d59dfbf3,0x2e8dc80e2ef3df20,0xe59f3df58dc5e8dc,0xdf95b9f1e510e512,0xdfcf3df9a93dfff3,0xdf91b3dfdf1df104,0xdf82882aa3df9204,0x5304df2804df2ac3,0x4df50a04df23020e,0xe5833838831e85b0,0xdf3b93dfc04df382,0x704df52b3df33504,0x82e25155151e31e5,0x9df0e2a69df3e20b,0xe2e69df0e282286,0xe29e80e2822c69df,0x14df0e282283e282,0xdfa314dfac93dfa2,0xdf514df414dfaef1,0x20f9920fba3dff72,0x11f1e01e1500d3e0,0x1fe24df07b0911f9,0x4df00d5e0e43df01,0x224df4e01e10e072,0xe010013e0c14df00,0x220e00b0e260e20,0x112252119d7df21e,0x324df0e200225200,0x7b17b0011f2211f2,0x1e022011f7b0111f,0x22824df211e14df2,0x10022b24df20011,0xf01124df3e0a14df,0x724df2e011f9911,0x4df0524df8e01e15,0x1e100bbf011f0f2,0xd14df0e0d24df6e,0x24df22e011e01de,0x4df1424df00211f2,0x11f02b24df01282,0x111f624df1f14df0,0x14df01011fa24df0,0x624e601c24df3e0b,0xdf134df12e5251dc,0xd7df90623df09434,0x619df90534df0e57,0xdc63e50926ff61df,0x34df56dc7e6dc2e6,0xfd34dfb34df9be5a,0xfc34df9734df634d,0xf9934dfff1dfe34d,0x4df082df958ff34d,0x6b05b0c0f71f083,0x2d4df004b4df09b,0xe4df00225df405df,0xcfe33df744df7cfb,0x923dfa44dfa53df7,0x4df0e0244df944df,0x244df1e0e44df034,0xe050e00b0e067e0,0xb8df0e0509df2e02,0x44df7cfb44df7cf2,0xf7cfc44df7cf1e05,0x44df844df5e0644d,0x3fe0444dfb83dfd,0xc0e0c0f071f1b01b,0x9d9dd63dfacbcbca,0xf0764df1e01965df,0x9b06b05b2e0085d,0x4df0e01b0e0ca4df,0x4df8cf00315df02d,0xf264df064df8cf86,0x10e54dfc83df964d,0x1e0102df4e0664df,0xe01b01b00182df01,0xcff33df164df8cf1,0xa23df464dfb53df8,0xdf0e0664df0364df,0x564df8cf06fe0a64,0x2df05fe0f54df8cf,0xf116df1a74df1000,0xc53df7a0df997a0d,0x474dfb23df574df,0x674df03774df31e,0xf1002e1011011011,0xdf1010c25df925d,0xa0df1e197a0df97a,0x11003301e1033017,0xb36dfa084df559b0,0xb27c887c15122a5f,0xf026df2b74df0e59,0xdfe74df0e01bc74d,0xd74df72ff26dfd26,0x6b5b5b9bb26df0,0xe15df7f4dfa11b9b,0xba05df04c4df1a9b,0x1b09b1b7c7c9b09,0xc74df00d83df9b1b,0x4df00202df1b1b00,0x527c887c666df168,0x84df444df14d1125,0x6df184df3b46df32,0x135df5b11646df74,0x4df0019b150f6b11,0x9b1101b05df0119a,0xe0e54df133114d11,0x73df766df0784df0,0x7c887c0e0e73df0b,0x84df1e0384df2552,0x6b05b2e0556df04,0x8a4df0e01b0e09b,0x4df09b3e0108f4df,0x5bf84df225b4e038,0x53df5b553df1a6df,0xd53df0b660b225b8,0x44df77992557c522,0xb96df896dfd84df5,0x6df496dfc84df32f,0x1b05b5b6b0e5b39,0x4df1f94dfe94df5b,0x5b05bc05df015baf,0x7ca84df50f5b9b0e,0xe84df9779e83df7c,0x65bf54dfb84dff9f,0x610b0b6b0b0b50f6,0xb0b0b50f0e65b0b1,0x194df0e01b97b887,0x94df36fea6df1cf,0x7c5b9b5b00aa6df0,0x15dfbf4df5b11b5b,0x5df0d94df15b5bf,0xb01b05b50f5b05bd,0xb1b0091b7c0050f5,0xbd0f1694df0047f1,0xf17117b887b0b660,0x3ab6df3394df644d,0x15b6df6b6df294df,0x1150f0017c19b15b,0xb1150f5b01e05df0,0xe0064df133117115,0x43df6c6df0794df0,0xb660b0e0d43df0b,0x494df1e097b887b,0x7c09b05b2e0db6df,0xdf0894df0e01b0e0,0xf4e0905b3e010cf4,0xb6b5b665b50f5b50,0x4df77997b887b0b5,0xd6df5d6dfb94df74,0xdf4d6dfa94dfdcf6,0xb5b50f50f0e5b3d6,0x50f5b9b5b7c50f5,0x79019f5b011b0110,0xf994df57fc94df97,0xf22a5fad88ad164d,0xdf2121559b559a4d,0x4df220a4df0e55a4,0xf107dfebf0e01b1a,0x6df02a4df46f607d,0xf6a4df5b6b5b6bdf,0xf11b9b007c1ba84d,0x5f025dfff4df4a4d,0x5df0984df1884dfa,0xa4df9b001b0d2ff0,0xb001a4df00093df7,0xf1f88f1f00a2f1b1,0x12552f77df1db4df,0xdf3ba4df844df1a1,0xdf047dfaa4df3447,0x1521df116b5b1f37,0x11084df001593df,0x311a1e19b01015df,0x2f7b7b62f264df13,0xf9b22f53df59b9b6,0xda4df233df9bc23d,0xb4df944dfaa847df,0xdff8ff47dfd47df1,0xb6bb47dfc47dffa4,0xf53df62f62f5b6b5,0x101b1084df001a5f,0xa4df07a1df115df0,0x193df3b4dfb74df0,0xb4df474dfaada4df,0x2f364dfea4df0af2,0xf0eb4df0e052f885,0x933df0733df087d,0xdf1e06b4df25520e,0xf05b2e0757df07b4,0x73f0050f06b235d,0x5df0f74df0e01b0e,0xb4df0e09b1e01000,0xba63df7c887c4e06,0xb4df9b559b873df9,0xf1d4dccfb4df29b0,0xdf387df2c4dfa44d,0x287df1c4df09f487,0xb9b5b6b9b7c187df,0xdf9b9b5a4df9b9b5,0x11b011009a4df993,0x4dfb4df0ec1df9b0,0x2df3c4df574df4d,0x65b0b464df0c4df8,0xf2b63df0b0b50f0e,0xb234df2559b5973d,0xdf555b555b434df5,0xdf7799897df5b7c4,0x7dfea7dfac4dfb44,0xa7df9c4df981df1b,0xf1e5b9b5b9a7dfa,0xb9b50f5b5b50f5b5,0xfa93df9b9b6a4df5,0x6c4df15b5b005c4d,0x1734df634df5b5b,0xc4df977904d1df5b,0x564df8c4df902dfb,0xfcccce63df7d997d,0x7df3ec4df1e0847d,0xb14c7df0dc4df3ac,0xb191b1b480df16b5,0x1b1b1a4df1374df9,0x1215df1e0c74df,0x1b31bcc4df1101b1,0xdf480df99480df00,0x4dfd23dffb4df063,0x44df11b11b11b1da,0x4df0d4df31d4df32,0xe19480df9480dffc,0xb4df5e1933480df5,0xa25df2e1384df336,0x4c8b8b4c664df5e1,0xe0947dfbbbb073df,0x71fd28df0bd4df0,0xdf1e0cc4df0e0c0f,0x6b5b2e0518df09d4,0x54f0e0274df9b00,0xdf100225df405df0,0x4df5e0cc4df00874,0x3df20f9920f0e0ad,0x5df01a47df0d0d17,0x3e4df0e0ff8df030,0x35df05b2e0498df0,0xdf4e4df1050f06b3,0x4dfe25df09b01190,0xf5e4df10b14df0a1,0x54df001b0e01393d,0xe0325df2e01100d,0x94df190df2e01001,0x263df190df043df9,0xea4dfe23df0c4df,0x6e4df0e0125df001,0xdf190df1e0b98df0,0xfe0b84df190df8c4,0xa94dfcbcbce01b0e,0xb443df143df3d6df,0x4df273df363dfcbc,0x33dff23df187df1c,0xdc4dfb47dffa4df3,0x4df0e04c7dffc4df,0x39dfab8df715df1f,0xbc84dfcb9c4dfcba,0xbde4dfcb094df00c,0xf0cbee4df0294dfc,0xaa4dfd74df002a4d,0x184df493dffe4df,0xdc4df0083df0f4df,0xf00674df1e0fc4df,0x4df0e0c54df0525d,0xdf4d6dfcb0075fce,0xf287df373dfcb543,0xe00d4dfc47df433d,0xf0e0719df0905df0,0xdf024fab8df01f4d,0xb2f4df006b5b0e81,0xf4df00183df9b00c,0x1b3e00d4df035f3,0x525df1e0d54df0,0xdf3e011b1e0c02df,0xe65b0b2e075f4f4,0x7117b887b0b0b50f,0x1b665b0600b0b6b7,0xdfdf4dfc44df1b0b,0xde4df76f0e8dfdd8,0xf5b50f4b8df5b8df,0xf5b0e15b15b5b50,0x4df17719b5b5b7c5,0xb5b05b06d4df5b5d,0x4df5b6b1af725df1,0x703df5b0864df4e,0xb4df0e59b27c887c,0xa5f3b3b11157df23,0xf1b9b1b559b05022,0xdf6f8df105dfd44d,0x8dffe4df091df9f8,0xb5b6b7c9b7b8df8b,0x19b19b9b7a4df5b9,0x4df13b3b149f9b0e,0xb9b09b08d4df9b7d,0x593dfe02df825df1,0xf9b0964df5e4df9b,0xb65b65b0b6b0413d,0x4df59b59b2a5f0b6,0xdf905df2e00e120b,0x71fa39df719df715,0xb2b8df0be4df0c0f,0x5b11b001b5b9b5b6,0x11b001b06b5b016b,0x1073f9b01593df9b,0xe054f01b0011e01,0xf5d6df6b001315df,0x387df473df6b643d,0xdf0033d47df533df,0x1df405fe44df0344,0xe0ab8df01f4df39,0x6b494df6b815df6b,0xa15df7b4df5b6b5b,0xb8b4df484df1b1df,0xd4df30039b7a1df9,0xf3a02dfb25df32b9,0x11b30bd4df2b012d,0xdf6e4df03e4df013,0x64df0764dff7fc15,0x1f1b074df1b11e0a,0x7b887b0b660b05f7,0xb39df4815df0e033,0x54dfbb8df02f4df4,0x645b645b654df5b3,0xf5beb8df5b5f4df,0x7c0e05b05b50f5b5,0xd4df0e30039b5b5b,0xb8e4df5b10e05b0e,0x6bc64df5bb64df15,0xe03325527c887c5b,0x4df4d39df4a15df0,0xf9b754dfcb8df03f,0xf4df559b559ba54d,0x5b9b5b6bfb8df9b6,0x30e09b09bb93df9b,0xe09b0fd4df0e300,0xd64df19b9e4df9b1,0xebdb9b73fe64df9b,0x7df2c2c573dfdbeb,0x9df4c15df0e011e4,0xe0db8df04f4df4f3,0xb6c8df1bc0f471f3,0x9bbb4df5b6b5b6b1,0xf3ad4df10019b16f,0x4df0e4df2af3b02d,0x74df071f01e4df2e,0xf6b6b111e01011b9,0xdf243df6d6dfb94d,0x73df763df6b6b743,0x33df487df2c4df6,0xff47df1b4df633df,0x2bac7df1d4dfec4d,0xb8dfbe4df1f4df0e,0xf6bac4df6b2b8dfa,0xb194df2b2b6bd84d,0xf6b394df6bdf4df6,0x2bebf594df6b915d,0x5dfba4dfe74df2b,0x9b4df284df693df1,0xf584df8a1dfb15df,0x4df1e2b1d4dfec4d,0xdfb25df2bcd4df77,0xf3e4df2bed1dfdd1,0xdff64dff7f2b6e4d,0x3dfc94dfb90df174,0x73df963dfb90df34,0x2b4df133df3c4df7,0x3b25df32e0057df,0x5df1b159df0525df,0xdfbc4dfb90df1b62,0xdf725df3e84dfb90,0x1b001b1b03303b90,0x303893df825df31b,0x5df01b1b001b1b03,0xf1b11b00e2f33032,0xb54f01b1b100425d,0x50e020e060e00b01,0xb8df9e01b0e013e0,0xb35df6df35df6d2,0x145df1d35df2e06d,0xdf2e0e35df2e016d,0x1d93df245df1a35,0xdf4e0d54df0e012e,0x5df00935df2e0d45,0x96d96d9e01bbe034,0xd0055df0545df0e0,0x5df4e01e100cbf06,0xf0c14df0f45df074,0xe013e01e100d14d,0x3df06d2e010835df,0x10a33df0f73df084,0xd45df0e0d54df0,0xdf6d045df6d445df,0x5df016d645df1c35,0xe93df845df106da4,0xdf007b1dfb45df01,0x6835df01e45dfc45,0x1b1b2858582814e,0xdf819df92e011b1e,0x1b1b1e60025f491,0x1b06603e61b1b0,0x1b001b08803e81b,0x6860e8009255df5e,0xb1e01b1b12e52588,0xf919df455df2e011,0x1b1e500791df691d,0x1b1b08803e81b00,0x1b05503e51b1b0,0x3e0eaf555df5e01b,0x8d080551e0146dfa,0xc002c2e020e050e0,0x5df109d00acbcbca,0xe09d8d9d1e019db7,0x30faf5e0f93df9d0,0xf25523838da66df1,0xdfbc2e1334d3444d,0xf0019d1acac11685,0xd118d1013011765d,0x5dfe54df10a3df19,0xdfbc30200e1313a5,0xb660b2230bc02a6,0x886df77544df2552,0xc0eacbc99dbf55df,0xc75dfbc1365df00b,0x465df1bcbc285df,0xcac00bc3185df3bc,0x8dc55dfacbcacacb,0x54dfd55df1a3df8d,0x55df9212dfe55dff,0x1b6dfbc1e00bf9f,0x800b0e060e0661e,0xbc9dbc1e0db2e07b,0xe01bcd75df10ac8d,0xe0acbc0e0acacbc1,0x837b3660bdb13095,0x1ac1e13373644df3,0x11265df0018d19d,0x18d11ac11acbc013,0x11313065df064df,0x32e030300b3033e,0x39d38d0033acbc1e,0xd080037e013311e0,0xe0737df2f6df1e0a,0x1b0e020e050e0221,0x407df05f6df0e0,0x5df565dfbcacbcac,0x3dfe75df109d00c5,0x3df665df9d4e01d6,0x1f01bf003af5e03a,0xf2552687df13383f,0x1acbc1e133a3844d,0x55df0017a3df118d,0x64df1e19d0130119,0x303011313865df2,0xcbc30035e030e053,0xe0331e013313e03a,0xe023033e03030035,0xe03300bc33ac0032,0xe6bc0b037e013313,0x30bc025520b0bac0,0x4df797dfbc305055,0xdb075dfe97df77b4,0xbcacbcacbc0eac99,0xd565df0eacbcbcac,0xc00d65dfaa3df9d9,0xdf03301834dfbc1b,0x2dff65df564dfe65,0x30302bf9075df941,0x12e0678df103030,0xdf375df11acbc10,0x5df11855df9d118a,0x1014e0114a3df47,0xe01014e0664df12e,0xdf8a0df6e01c7df7,0xdf1d55df8a0dfe65,0x5df15e018a0df175,0x664df6e01755df27,0x8fbe01b02fe013e0,0x590dff65df590df9,0x5df590df5e0e55df,0xf5e0065df590df87,0xdf5a3df975df865d,0x1b05fe017e0a55,0x7e09301df9301df1,0x35df4e01e17e01e1,0xb0b30e630b16e08,0x7df77c44df7b887b,0x66300b0db385df4d,0xacbcac110b0b3060,0x8d330e1acac1acbc,0x4df375df9dbcbc0e,0x875df0bc0675df86,0x1385df1acac512df,0x3df3bc300bcd82df,0x230e5328d888d080,0xdf3b3bd44df647df,0x5530202c485df5d7,0xd9d11ba8df9d3050,0x665dfbcacbcac0e8,0x75df330e19d19d9d,0xf09d0775df964df4,0x9d7a3df612df975d,0x82dff82df1485df1,0xe0513df39d3009de,0x20e050e00b0e061,0xc11e01eac0e0db7e,0x17a3df9d15e01aca,0x3030e061e0103fe0,0xcbc20f30e042e030,0x9d338d0e030033a,0xe03030303131037e,0xdf30e042e020e050,0x30033bc33ac30f98,0x303131092df03ae0,0x5df313e030303030,0xf3bc33ac34b0df38,0x3b65df39a3df485d,0xe011074f01ae09d3,0xf075df4b0df1bdbe,0xb0df5e0f55df4b0d,0xc65df5e0165df444,0x2e674fbe0b55df44,0x454df23585328160,0xdf30723df03654df,0x30b30b3030e62d7,0x38830e831e800fe6,0x4dfd85dfb85df383,0xf33c85df3c64dfb6,0x92df3e85df33a85d,0xe5258368638832,0xdf03a54df854df15,0x3030e51d7df30823,0x31e81e50323519df,0x5df3be58338830e8,0x64dfd64df495df29,0x33195df33395df3e,0xb3d3392df3595df,0x783df0b36943df63,0x1b1b235b33df532,0xdf4a5df32e011b1e,0xfbf0c0f3a39df719,0xb795df3de95df3d0,0x5df2a5df3d31b001,0x330995df33d3d5a,0xa5dfb95df31b001b,0xda3dfca3df6a5df3,0x1b1b0330695df3,0xf001b001b0e01b1b,0xf3aa5df30a5df0fb,0x492df692df592d,0xdf3da43dfa95df3d,0x5dfc33dfd95df883,0xdf7a5df01b001bc9,0xdf3d0a5df0bcfba5,0x1b001b895df3df95,0x1b001b03d8a5df0,0x1b008b1df9a5df,0xdb00179dfeb0e01b,0xfa8df0e0407df0db,0x8df0e0049df0e010,0xdf1e0239df41e097,0xdf8790dfa78dfb78,0x1e0525202c008790,0xbf1e03bf3e0712df,0x50bb004c8b8b4c3,0x23df808df3b5df1e,0xb8fb8f1e0bf7df4,0x5df2e0bb1e0b8f7b,0x812df1e0ea3dffb,0xdf3e08b5df0cb5df,0xe00b0e260e20bb5,0xdf212a38df21e022,0x20022520010e21b8,0xb8f7b00b8f2b8f1e,0x220b8f7b07bb8f7b,0x20c5df229b5df200,0xdf0ab5df0022000e,0x12df0eb5df0e0274,0x7d0a92dfdb5df008,0xc5df9279df9cc5df,0xe63df51cc117d7d5,0x903300e107b7df00,0xe1cc1e1180df7b19,0x133113c5df6c5df0,0xdf18c5df0e1374df,0x61e2755df1e1a2c5,0x200e20e10b0b1e26,0x2021122520188f20,0xac5df2200e2a19df,0xf7b17baa180df0e2,0x80df7b180df1180d,0x122114c5df2e27b1,0x4dfa10e2bc5df221,0x1a912dfa7c5df137,0x77020855df19c5df,0xe6772270703a6df,0x90e72270e5720b77,0xdf77c96df996df77,0x7007a0e7d86dfe86,0x33011774d5df971,0x7790e7997797a0e7,0xdf270e5720b770e6,0xdf77050557070a27,0xdffa7df7790e7497,0x73a7df4a7df772b7,0x742f850df7793e7a,0x700701d5df77990e,0x661190e703301971,0x7df7b1188110b711,0xd8df117d70e171b2,0x8dfe68df111e8dfe,0xe17110e7850dfd6,0x707171142f77a33,0x40df118811033071,0x7df2115511d40dfd,0x8f7df42f0e13b1c2,0xdf11af8df7f8df11,0xf70df199f68df078,0x1a113b3b742f7f0f,0x103b03b13b11330e,0x660e033015d5dfa,0x27df7b0088000b70,0xe0149df0e030e0d,0xdf31e0641e0178df,0xe030033850df7478,0x5df3030e042f33a0,0x88003031312e03d,0x5500e50dfe50df0,0xdf0e030e0f27df20,0x551e0278df0e0349,0x3733f0f578df31e0,0x31311e033e03003,0xdbdb00379dfeb003,0x827df00c59df2c00,0x49df0e010e0037df,0x678df30378df0e05,0xd5df733f0f021df1,0x15e010e042f33a15,0xb5df4c8b8b4c11e0,0xfd5df727dfbbbb3,0x8f0cd5df4e0509df,0x84f84f084f92e09,0xdd5df08b5dfed5df,0x2e0fd5df2e0ad5df,0xe10e0cd5df4e02b,0x1120e150e10b0e16,0xdb112e0d28df11e0,0xf984f984f1b01011,0x330184f1e190084,0xdf119d5df00bd5df,0xdf101103300e10e5,0xe1002b002b0e0874,0x976dffc4d0100100,0x50df884d11fc0fc0,0x14d846df1332552b,0xc7cf5df7fcfcbb4d,0xd00fc3bfc80f80ff,0xafca0fc5f5df0aa4,0xabab34d34dfa3df,0x72270704a6df7702,0xdf0e72270e572766,0xe077a0e78b797596,0xf73f5df76e5df770,0xaf5df6f5df707e5d,0x2f7780f7a0e70077,0xf5e5dfa12df0e7ab,0x707c6df77010c92d,0x1337b88776671170,0x7fc0e78b7177b6df,0x77f5df080f77007a,0xb373780f0e780f70,0xdfaa010f1f88aaba,0x133255211a0a0887,0xf7a837dfa1a147df,0x5df0fcaa000ea780,0x3a30ea8e5dfa0a8f,0x5720b770e677abab,0x557070227df270e,0xa7df0e7397df7705,0x7780f3e7a78b797b,0x71b3dffc0e7fc80f,0x7934df79e5df700,0xfb12df0e705d1df7,0xb8dfce00a2dfae5d,0xa0df1e0f88df4e02,0x5e5dffa0dfae5dff,0xbfa0dfde5dfab7e0,0xb3dfee5dfab7e0a,0x72b6e0935df4e0ab,0x1777b8870b770e67,0x60667070170c8df,0x1e780f8b7ce7df77,0x77fc77a80f2e780f,0x65f0e707070ce5df,0x71a2dfde5df780f,0x3b0903dfa03df770,0x23b0e53b2d40df88,0xb2c8df13b3b327df,0xc3b050553b03b013,0xfb2ffcbb3b7f7dff,0x8e5dfa3b3b7fc780,0x3b03b9b1df1efca,0xee5dfaad12df0e3b,0x713dffcfc00fc4bf,0x7b08070600613df,0x74c70e0304c8df0e,0x77a0e070080f780f,0x70f5df3a2df6e0fc,0x50b2f08070a85df7,0xc0e0305c8df0e020,0xfc780fb2f0a48dff,0xdf4e0a002b3dffc7,0xfc1f5df5bf2e0e12,0xdb0eb0a0195dffc,0x6c8df0e0127df02c,0x8df868df098f0010,0xfcafca780f780f76,0xf1e093f3e067f1e0,0xdf02c0db0eb02b93,0xe0106c8df0e0f17,0x58df098f0e0549df,0xb0df03b0df158df5,0xfa206df073b0df73,0x974df0306dfa406d,0xccf42e0022df1e0,0x2b6a2df1e06a2df0,0xb29df1030303030,0xdf0cf10010e014e,0x112c5df516df115a,0x1e013e01001014e0,0xe020e050e00b0e06,0xf5a0df0e010e0db8,0xe0216df5a0df316d,0x5e015a0df616df11,0xfe013b3df716df1,0x52f1e01e26080010,0xdf8e023e07b52f7b,0xe26e0b16df0e0c16,0x50200501e5ee0201,0xe01e85e08085e01e,0xd99cc00fe0036df9,0x588f7b7dfa115007,0xc7dfa11bcc1125cc,0xc033011acccc7df5,0xf25cc528bd8bdbdc,0x1b0cc54c5df3c5d,0x1bc74df005b3dfcc,0xb00fd1dfe26df0e0,0x1b426df0c74df1b1,0xf0a2e04c8b8bbb00,0xfbb0bb0e0505a38d,0xdf0a0787dfbb908d,0xd0fd80fdbb1e0618,0xbb09b5df0250500f,0x6df2e06b3dfbb1e0,0x426df009d5df0c2,0x20f990d0526df2e,0x5058c8df0a1e00d0,0xd010d098df10e0,0x8010f0d1e0598df,0x1e00d0950df010f8,0x3df0d0e14df02505,0xe0a35df001b2e07b,0xbdb0e0a26df006c3,0xf1407df2c00dbebe,0xa52c5044012c9c8d,0xfa87dfa545339df4,0x2c8ec8ecec2c987d,0xdf200ab3df2c02c0,0xdf52c525226df326,0x6df726df122df526,0x6df072f0826df92,0xc0e06bf0a26df1b2,0x20e060e00b06bf6,0x933df0e013e01b0e,0xf0df1e020c0c27e0,0xe022e05d3f0df5d3,0xf74df5e00c20c21,0xe11e201aa88f1f8e,0x1d5f7c1a33636df3,0x1a0e1bb3df21ad5f,0xe2936df1c36df3e,0xa67c6a0bd5f332e1,0xa2e1221ba0a220b,0xa0536df111b084df,0xa991df891dfb19df,0xfaad5fd5f29b9b20,0x7cd5f1d5f7c17cd5,0xdf9b1a22a227cd5f,0x9b29b21bb3df2f36,0xaa36df11084dfa11,0xa322df222dfe36df,0xbbbb955df1d36df1,0xb4c4cbb8b479df8b,0x8dfcf7dfbb001bbb,0xdf00bb00bb1bb187,0x8dfbb0837dfbb337,0x8fd00bbbb718df11,0xfb3df0ebb52528fd,0x6dfa46df446df133,0x4d11ad5df444dfc4,0x5df346df4d334dfc,0xfdd11579df711a5,0xdf4d0e14d0013b1d,0xdddd101d09df0f77,0xd0e152521a1184d8,0xf1d46df4d1330e14,0x679df7334d33946d,0x30e0333b3b5f3d33,0x131044033637df4d,0xb0f587df33001003,0xf00f83833b50df3,0x3525246df323a330,0x1310e3fc0e34d335,0xfeb1133695df3313,0x12c1dbdb11779d,0x7df31014011537df,0x525212c11833ec68,0x46df3346df1d46df,0x52f113130e14d335,0xf8df0f46df52f88,0xdf056df098e01e2,0xdf4e0200b16df04f,0x60e14e00e24e0f46,0x1120e150e10b0e1,0x11db12e0237df11e,0x19004f0df26c9200,0x121e16c00203301e,0x1e0115e010010230,0xe01b1e0617df2e08,0x1e028823e0817df3,0xf2456df2052e01e8,0x307d0903fe0356d,0x11e0778df2c7df1e,0xf0427df0e01b0e01,0x528bd8bd00106c7d,0x6e0384df0cc1e052,0x40db0eb1e0384df,0x527df0e0059df0e,0xfc77df0e010dc8df,0x1e08ec8ecec0b77d,0xea2df5e0525202c,0x1b01b1e5ea2df1e,0x81b001b05502e51b,0xdf3e01b01b08801e,0xbebebdb0fa2df956,0x8df1027df002c44d,0x2277df2c014010dc,0xca56df8ec8ec2cec,0xc5452c442c3df2c2,0xf422dfb56dff3f42,0xdfd71dff56dfc56d,0x2dfe56dfd56df306,0x6cb55df9db55df0b,0x9df13383f1f0b2df,0x4e13a3636df1e252,0x213db0df1db0df8d,0xe13000e1936df001,0x113866df220e120,0x20e050e00b0e060e,0xd9d20e010e0db8e0,0xe01db0df8d11e029,0xe0129d12e0db0df1,0xe8576dfad01ce021,0x2376dfadadc66df0,0x1e252176df08e8df,0x86f207df0225005,0xf4cf2076df24cf92,0x376df11242f0e24c,0xe24d2b66df231e2,0x6df356df1e2176df,0x22dff66df884dfd6,0x661e12b2dfe66df5,0x21e1511010b0b1e1,0xf101e1510100e11b,0xcf242f9200e1c19d,0x34cf14cf1e194d94,0x21122e142f24d293,0xdf1984df1e142f23,0xe1476df114d33276,0xe0229df20ad0800,0xf050e01b0e020e02,0xb2f200de6df0ef6d,0xdf02a76df2080df,0x6df2c76df2020008,0x76df20e02021e0b6,0xf0622df2e020e02b,0xe00b0e060e03b2d,0xc8df0e057e020e05,0xe02fcfc20e010e0f,0x2f080dfb2f080df1,0x2fc22e0080df1e0b,0xe0722df9e021e0fc,0x4b2df2]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1:=[[w19,w0,w9,w3,w1,w4],[w19,w0,w2,w20,w3,w1,w4],[w19,w0,w2,w12,w3,w1,w4],[w19,w0,w2,w3,w18,w1,w4],[w19,w0,w2,w3,w1,w32,w4],[w19,w0,w2,w3,w1,w4,w17],[w19,w0,w2,w3,w1,w4,w7],[w41,w0,w2,w20,w3,w1,w4],[w41,w0,w2,w12,w3,w1,w4],[w41,w0,w2,w3,w18,w1,w4],[w41,w0,w2,w3,w1,w4,w7],[w47,w0,w2,w12,w3,w1,w4],[w47,w0,w2,w3,w1,w32,w4],[w47,w0,w2,w3,w1,w4,w17],[w47,w0,w2,w3,w1,w4,w7],[w233,w0,w2,w20,w3,w1,w4],[w233,w0,w2,w3,w1,w4,w7],[w368,w2,w3,w1,w4],[w196,w0,w2,w3,w1,w4,w7],[w370,w0,w2,w3,w1,w4],[w86,w0,w2,w3,w1,w4],[w816,w0,w2,w3,w1,w4],[w0,w833,w2,w3,w1,w4],[w0,w184,w2,w3,w1,w4],[w0,w508,w2,w3,w1,w4],[w0,w51,w2,w3,w1,w4],[w0,w185,w2,w3,w1,w4],[w0,w509,w2,w3,w1,w4],[w0,w374,w2,w3,w1,w4],[w0,w860,w2,w3,w1,w4],[w0,w9,w128,w3,w1,w4],[w0,w9,w2,w20,w3,w1,w4],[w0,w9,w2,w12,w3,w1,w4],[w0,w9,w2,w3,w18,w1,w4],[w0,w9,w2,w3,w1,w21,w4],[w0,w9,w2,w3,w1,w4],[w0,w9,w2,w3,w1,w4,w70],[w0,w9,w2,w3,w1,w4,w7],[w0,w9,w2,w1,w4,w17],[w0,w9,w16,w3,w1,w4],[w0,w9,w3,w1,w15,w4],[w0,w197,w2,w3,w1,w4],[w0,w178,w2,w3,w1,w4],[w0,w178,w2,w1,w4],[w0,w168,w2,w3,w1,w4],[w0,w168,w3,w1,w4],[w0,w94,w2,w3,w1,w4],[w0,w870,w2,w3,w1,w4],[w0,w36,w2,w12,w3,w1,w4],[w0,w36,w2,w3,w117,w1,w4],[w0,w36,w2,w3,w1,w32,w4],[w0,w36,w2,w3,w1,w4],[w0,w36,w2,w3,w1,w4,w108],[w0,w36,w2,w3,w1,w4,w17],[w0,w36,w2,w3,w1,w4,w7],[w0,w36,w3,w1,w15,w4],[w0,w323,w2,w3,w1,w4],[w0,w872,w2,w3,w1,w4],[w0,w31,w2,w3,w1,w4],[w0,w87,w2,w3,w1,w4],[w0,w128,w2,w20,w3,w1,w4],[w0,w128,w2,w3,w1,w133,w4],[w0,w128,w2,w3,w1,w4],[w0,w128,w2,w3,w1,w4,w7],[w0,w128,w3,w1,w4,w45],[w0,w88,w2,w3,w1,w4],[w0,w880,w2,w3,w1,w4],[w0,w95,w2,w3,w1,w4],[w0,w95,w3,w1,w4],[w0,w55,w2,w3,w1,w4],[w0,w55,w2,w3,w1,w4,w7],[w0,w2,w885,w3,w1,w4],[w0,w2,w107,w3,w1,w4],[w0,w2,w528,w3,w1,w4],[w0,w2,w44,w3,w1,w4],[w0,w2,w82,w3,w1,w4],[w0,w2,w536,w3,w1,w4],[w0,w2,w16,w20,w3,w1,w4],[w0,w2,w16,w12,w3,w1,w4],[w0,w2,w16,w3,w18,w1,w4],[w0,w2,w16,w3,w1,w32,w4],[w0,w2,w16,w3,w1,w4,w17],[w0,w2,w16,w3,w1,w4,w7],[w0,w2,w930,w3,w1,w4],[w0,w2,w20,w12,w3,w1,w4],[w0,w2,w20,w3,w100,w1,w4],[w0,w2,w20,w3,w89,w1,w4],[w0,w2,w20,w3,w18,w4],[w0,w2,w20,w3,w1,w25,w4],[w0,w2,w20,w3,w1,w15,w4],[w0,w2,w20,w3,w1,w4],[w0,w2,w20,w3,w1,w4,w75],[w0,w2,w20,w3,w1,w4,w45],[w0,w2,w20,w3,w1,w4,w66],[w0,w2,w20,w3,w1,w4,w7],[w0,w2,w20,w1,w32,w4],[w0,w2,w121,w3,w1,w4],[w0,w2,w937,w3,w1,w4],[w0,w2,w30,w3,w1,w4],[w0,w2,w62,w3,w1,w4],[w0,w2,w35,w3,w1,w4],[w0,w2,w12,w3,w336,w1,w4],[w0,w2,w12,w3,w208,w1,w4],[w0,w2,w12,w3,w1,w25,w4],[w0,w2,w12,w3,w1,w15,w4],[w0,w2,w12,w3,w1,w33,w4],[w0,w2,w12,w3,w1,w4],[w0,w2,w12,w3,w1,w4,w75],[w0,w2,w12,w3,w1,w4,w45],[w0,w2,w12,w3,w1,w4,w7],[w0,w2,w12,w3,w1,w7],[w0,w2,w12,w1,w4,w17],[w0,w2,w42,w3,w1,w4],[w0,w2,w96,w3,w1,w4],[w0,w2,w163,w3,w1,w4],[w0,w2,w97,w3,w1,w4],[w0,w2,w26,w3,w1,w4],[w0,w2,w26,w3,w1,w4,w7],[w0,w2,w3,w98,w1],[w0,w2,w3,w98,w1,w4],[w0,w2,w3,w130,w1,w4],[w0,w2,w3,w550,w1,w4],[w0,w2,w3,w131,w1,w4],[w0,w2,w3,w559,w1,w4],[w0,w2,w3,w69,w1,w4,w7],[w0,w2,w3,w399,w1,w4],[w0,w2,w3,w564,w1,w4],[w0,w2,w3,w49,w1,w4,w7],[w0,w2,w3,w18,w1,w171,w4],[w0,w2,w3,w18,w1,w25,w4],[w0,w2,w3,w18,w1,w172,w4],[w0,w2,w3,w18,w1,w15,w4],[w0,w2,w3,w18,w1,w4],[w0,w2,w3,w18,w1,w4,w75],[w0,w2,w3,w18,w1,w4,w45],[w0,w2,w3,w18,w1,w4,w7],[w0,w2,w3,w18,w1,w17],[w0,w2,w3,w18,w1,w7],[w0,w2,w3,w18,w4,w7],[w0,w2,w3,w1008,w1,w4],[w0,w2,w3,w132,w1,w4],[w0,w2,w3,w180,w1,w4],[w0,w2,w3,w181,w1,w4],[w0,w2,w3,w71,w1,w4],[w0,w2,w3,w71,w4],[w0,w2,w3,w1,w84,w4],[w0,w2,w3,w1,w209,w4],[w0,w2,w3,w1,w99,w4],[w0,w2,w3,w1,w10],[w0,w2,w3,w1,w10,w4],[w0,w2,w3,w1,w50,w4],[w0,w2,w3,w1,w60,w4],[w0,w2,w3,w1,w65,w4],[w0,w2,w3,w1,w182,w4],[w0,w2,w3,w1,w53,w4],[w0,w2,w3,w1,w85,w4],[w0,w2,w3,w1,w338,w4],[w0,w2,w3,w1,w578,w4],[w0,w2,w3,w1,w25,w32,w4],[w0,w2,w3,w1,w25,w4,w17],[w0,w2,w3,w1,w25,w4,w7],[w0,w2,w3,w1,w21,w4],[w0,w2,w3,w1,w582,w4],[w0,w2,w3,w1,w133,w4],[w0,w2,w3,w1,w15,w32,w4],[w0,w2,w3,w1,w15,w4,w17],[w0,w2,w3,w1,w15,w4,w7],[w0,w2,w3,w1,w111,w4],[w0,w2,w3,w1,w33,w4],[w0,w2,w3,w1,w32,w4,w75],[w0,w2,w3,w1,w32,w4,w45],[w0,w2,w3,w1,w32,w4,w7],[w0,w2,w3,w1,w4,w72],[w0,w2,w3,w1,w4,w6],[w0,w2,w3,w1,w4,w592],[w0,w2,w3,w1,w4,w74],[w0,w2,w3,w1,w4,w213],[w0,w2,w3,w1,w4,w160],[w0,w2,w3,w1,w4,w166],[w0,w2,w3,w1,w4,w225],[w0,w2,w3,w1,w4,w189],[w0,w2,w3,w1,w4,w75,w17],[w0,w2,w3,w1,w4,w75,w7],[w0,w2,w3,w1,w4,w70],[w0,w2,w3,w1,w4,w108],[w0,w2,w3,w1,w4,w45,w17],[w0,w2,w3,w1,w4,w45,w7],[w0,w2,w3,w1,w4,w66],[w0,w2,w3,w1,w4,w17,w7],[w0,w2,w3,w1,w4,w7],[w0,w2,w3,w1,w4,w7,w341],[w0,w2,w3,w1,w4,w7,w245],[w0,w2,w3,w1,w4,w7,w421],[w0,w2,w3,w1,w6],[w0,w2,w3,w1,w74],[w0,w2,w335,w1,w4],[w0,w2,w18,w1,w112,w4],[w0,w2,w1,w112,w4],[w0,w326,w3,w1,w4],[w0,w3,w18,w1,w172,w4],[w0,w3,w1,w172,w4],[w23,w2,w3,w1,w4],[w114,w2,w3,w1,w4],[w372,w2,w3,w1,w4],[w64,w2,w3,w1,w4],[w128,w2,w187,w3,w1,w4],[w2,w187,w3,w1,w4],[w2,w3,w18,w1,w171,w4],[w2,w3,w1,w171,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 2069) (nx := s10_x_6) (decHints s10_P 11387 [0x202e2021b1e2522,0xe201e2917df1e2,0x2e8ad5e820b282e2,0x6df4e2f96df22522,0xf7486df7a84df738,0xf7922df822df786d,0xdf5b2df686df586d,0x8df991127d0e9c55,0xed6df009119292c7,0x60bcc0e903301991,0x9259529960b90b69,0x775b0e9bd386df52,0x7997216df9a96df9,0xb0024c0e8bd55df9,0xb28b2d78dfdf7df8,0xd6df8b0e08b8b008,0xf8ba08df8b0e6dff,0xe8b08b218df04e6d,0x2524c8b60b60bbb0,0xf4c3dffdfd486df5,0x9544df796df99c77,0x86df777fa86df0e7,0xf00920f0e9e55df9,0x920d8df990021e6d,0x1199898df9910092,0xb6960b0d0e90330,0x5210f586df9960b9,0xd96df970e9529259,0x4df97c35df9b35df,0xc0e95e5dff86dfb8,0x77a0e799096df9a,0x1d8df713e6df770e,0x2725e6df177949df,0xdf06e6df77002007,0x767d0f7a0e707e09,0x9757525272add776,0x696df75bc22df2e7,0xf37007a1e7f13df7,0x74649df470373d8d,0x6df7700200727200,0x760b77b5f7a0e78e,0xab0f77786df7a676,0xf7e84df757525272,0xb2dff86df1e7a86d,0x7795df77196df796,0xeb0edbeb79c895df,0x1eb4d8df12e6df00,0x6df0eb4749df4eb0,0x42439df4eb2eb27e,0xbdb9e6dfae6dfeb2,0xf60b60bdbebdbdbe,0x2525c3dfecec686d,0xc86dfb22df986df5,0x55df9096df9732f7,0x9cc90099f55dfacf,0x10b6960b90b116bd,0x1199dc7df9911b91,0xb90b6960b7d90330,0x87b89009901b0960,0x1b009da6df0e01b9,0xb0e0fd8bbb8b2e09,0xf8b08b0e06060b00,0xf08b08d6df8bb08d,0xb60604c8b1e0818d,0xe04c8b0e08b00b00,0xe090ba6df1e07b80,0x10f90d90e07a6df3,0xe06066d8df091e09,0x1e0698df09019910,0xb00b6061e0920f9,0x14df07b8080e0990,0x3e0d35df001b1e0f,0xbeceb2ceb2e09009,0xa49df7d8dfeb1dbd,0xb604409d6df1ebeb,0xfeb646539df4eb6e,0xdbdbebad6dfbd6d,0x60bdb0b00dbeb0db,0xa6df87b87b6eb60b,0x9036f09a6df4af7,0xfd8bbb0e8b990e09,0x1f78dfef7df8b001,0xac6df008b008b18b,0x18df318df8b04c8b,0xb60b4c8b008b8b9,0x13387b87b4c0e8b6,0x330e71644df9b6df,0x1d171065df3b6df7,0xdf050f70e17001a1,0x67671711dd701f09,0xf71330e17118787b,0x3a300f3737338b6d,0x44033cc6df730e03,0xd6df330010031310,0x6360b373733b0f77,0x332b6df37b7b0f63,0x1310e370e3733838,0xc1db133995df3313,0x4011bc6df001ec12,0xb1db11dbebac3101,0xf33b6df8337b6360,0x113130e17334b6d,0xe78df91e0bd0cc03,0x60b001092e0111e0,0xe0987b89091e060b,0xb2e0ec02c041e096,0x1e02d1d6df0e010d,0x87b87b60b60b0db,0x1b001b1e691e095e,0x1e81b001b06601e6,0xc6df3e01b01b0880,0xceb2ceb4407b2df1,0x10db18c6df00ebe,0xbdbdbeb0bdbdb014,0xb4db646db44dbebe,0xf5af2c6df87b87bd,0x94c6df97e8f73c6d,0xb099165dfbc165df,0x3e050e020e060e01,0x1e67e0d43df0e01,0x1e81e082e02e62e,0x2e61b68e0894df5e,0xf072e1285858280,0x19df709c6df111b5,0x1e607c91dfb91dfd,0x81e6150f0e614e68,0x150f7111e818813e,0x22dfcc6df7ac6df1,0xdf1bc6df17032dff,0x150e160e160e1265,0xe00b6df11e01120e,0x116002e60011db12,0x81e1800806600e16,0xe0115e0100103301,0x16611e01e6006062,0xdb8e020e053e0600,0xe080018814e010e0,0x11611b11b0e101e,0x1e62e16112e681e6,0xe1186df21e1551e1,0x19df101e10b10100,0x380e18111e800e1e,0x8d6df1d94df1e183,0xe19d6df11ad0df33,0x1e01e600601b0e00,0xe020e053e06001e6,0x1e84e010e02e8df8,0x61b60ab2dfee0800,0xdf7e6280e6256065,0x2e21b808222e6950,0x53df3e8df71cd6df,0xf70dd6df17853df6,0x28220796f29ff19d,0x82828bc3df288282,0xe94df3e6df7ed6df,0xe6dffd6df7f94df,0xe6df6e5df7132df7,0x365dfbb2df2e6df1,0x80e620e1615150e1,0x1e11e62e16111e62,0xdf10100e10b21e15,0xe1029df101e1286,0x1cc3df122e182820,0xdf0e15e6df118232,0x5df2e17e5df334e6,0xe02662006050e046,0x20e053e06001e61,0x826e010e04e8df8e,0xe07e6dfae021e082,0xdf1e2110b160e10,0x933de0df1e19a9de,0xf101e1b36df11211,0xe23e11e200e1129d,0x1e1a33be6df1e11,0x1e2000b00b06060e,0xbee0df7bee0df1e0,0x9df7e8df4e023e07,0xe24e0676df11e0b4,0x9df08001e200fe01,0x2f0df82f0df5e087,0x1e2022e01b023e08,0x2fe0b17dfce0200,0x386dfc07df97d97d,0x2001b5f0df8ad8ad,0x2e63df258b7df511,0x7df4f6df11bcc115,0x66dfe63dfec7df7c,0x25317df52033011d,0x7dfcc001b526c5df,0x1b1a4df00dc3df41,0xb000e1df307df0e0,0x232df1b01a4df1,0x6dfd07df8b4c8b4c,0x2025053e0ad8048,0xfd08dfbe6df0bb0e,0x6f6df0276df073d,0xe02025052e0b18df,0x1e0ec3df517dfbb1,0xbd5df0007df06af,0x920f920f07f6df3e,0xad8080586dfe07df,0xff6df1e00d0e0ad0,0x8df10e02026e8df0,0xf0af6df01173df29,0x20250500d4e0798d,0x1b2e0fc3df717df0,0x807df2e0e35df00,0x20e0bf6df0018f0e,0xf70f2f07df270fdd,0x3e21d0e28ad8ad70,0x8df21376df2376df,0xdf0e23b2c76df29e,0x20205a17df2e2a17,0x4a4df4f6df456df2,0x22532df907df0505,0x507df01c2df707df,0x51e28260e20113df,0x8801e81b001b0e2,0xe28e8df2121b221e,0x20e022229df20010,0x22000e251e20e0,0x6af01b0e01b01b,0xb3fb0f2018f407df,0x8adb3fb3f2017df2,0x29e8df200f2008ad,0x7df20021e01e2023,0xdf1e01e2022022c1,0x2df332dfa07df6f6,0x1ba07df05932df73,0xfb2dfaf6df0500f5,0x5df86f507dfcf6df,0x17dfebdbebdb22f8,0x2c008ad8ad686df1,0x9dfae8df707df12c,0x6df1e66df573dfc4,0x7df20f6df2044047,0xe76df242639df450,0x2c002cf76df086df,0x3f6df20090fd17df,0xf7f6df5a56df5252,0xdf832df432dfb07d,0x6df046f09f6dfa32,0xa85f18f0e085f0bf,0x7df00faae80dfb0f,0xe80df786dfa00f21,0xfb0f0b0fe80dfb0f,0x1b1b001b1b0e80d,0xdfa459df907dfa0e,0xaa07df00f66df773,0xf00fa1bd76df1b00,0xf0000f1d3dfae17d,0x51b01b01b1b00a00,0x8fb07df807df051b,0xb1b001b1b03c2df2,0x2e20e82821b6af01,0xf58ad5e8ad2e8ad8,0x9dff07df21e5d16d,0xdf2076df973df2e5,0xe505055a76df2017,0x7df00e5055a34df2,0xf7d07df76a4df7c0,0x7df787fb32df217d,0x65df5c2df117dfe0,0x52e82e56e820e825,0x1176df2a17df120e,0x9dfc17df25776df5,0x417dfb76dfa6f226,0xf0550553b7a4df3b,0xd32dfe17df3b517d,0xf717df0e23be32df,0x5665df6c2dfd17d,0xdf1e20b260e200e5,0xb0df1b001b0e2227,0xdf7b07b7b0df7b7,0x2121b21e0221e07b,0x22520010e2ce8df,0xe2327df0e21e020,0x1b0e01b01b002200,0x38f127df00f32df0,0x82e0801e562e0800,0xe013e050e022e02e,0x2e52e058e0e73df0,0x8a4df0e0427df2e0,0x8801e81e58008be0,0xc73df0ce6df05050,0x527df005501e52e0,0x2e20b260e20ac2df,0xb001b22d3f2a27df,0xe0d3f7b01d3f7b11,0x12252111b21e0221,0x220022329df2001,0x122c27df2111b21e,0xb010022f27df2001,0x27df201827df3e01,0x27df11b001b2d3f9,0x20d3fd27df01d3fb,0x7df012c27df11b00,0x37df3e01b0102e2,0x3e81e560e860e801,0x2e102e5251e81881,0x37df111b9a4df04d,0xa1df429df437df01,0x13e50876df5a1df4,0x4d111e512d3df0e5,0xdf4d337df119a4df,0x14d142df042df637,0x60e0765df1537df,0x11e01e2000b00b06,0x1b2e0924df23e01e,0xe14e0100046df2e0,0x8f1f8b4c8b4cde01,0x19d3df3d3df8f1f,0x888df208dfe37df0,0xdf00636df13b5df1,0xf0bbbba36df00be6,0x9fc18df418df937d,0xdfbb525200866df3,0x7df133bb3d3df547,0xdfa330ea1844df34,0x10f0df71865dfa37,0xe1218a8f1fa0f0df,0xdf011b36dfa1a001,0x1e1334e14e201988,0x1f1d0f71a33d37df,0xdfa0e1a001a18a8f,0x20e1a01019df0666,0x7dfa1330e1a11525,0x1e2118160e1a3324,0xe121183381e11e8,0xdf101e1b36df1010,0x22e1211e200e1529,0x2e1a33837df1e11e,0x833f1f3c5f1c5fec,0xdf1988df1114df21,0xe20e1203135e1c36,0x1a33b37df3937df3,0x33f1f3f1f33d735e,0x36dfa30e033a3838,0x1003131044033e,0x2320e30ea966df33,0x10e3a0e3a3353525,0xeb133b95df331313,0x1833f1fe11df11db,0x11d36df0012f3df,0x20e12ca66df31014,0x33c37df3a37df525,0xe80e181e13130e1a,0x2e183381e5181e11,0x11566df52e1f36df,0x547df1e54e1369df,0x1e51e12118e5df33,0x401df3e20b260e2,0x3303401df7b37b0,0x212836df21e0221e,0x22520010e2ba8df,0xe2647df0e20020,0x33e0ca4df0300220,0x81e5118160e103,0xe150e10330181e18,0x2e0736df11e01120,0xe151150050011db1,0x200114e010105500,0x62f262f3e20b260e,0x2f7b62f7b62f7baa,0x20211e27b62f7b6,0x212021b212b36df2,0xdf2e200e2629df20,0x7df4e2157df22026,0xfa947dfa0b4dfa84,0xfa342df242df057d,0x65df95fe47dfa47d,0x557df1e20b260e29,0x7b0b0df1b001b0e2,0xb0df7b07b0b0df,0x8df2121b21e0221e,0x22729df20010e28e,0xe2657df0e21e0200,0xb0e01b01b0022000,0xdf457df00442df01,0xd07d979df0900dc2,0xf1e030852f852f07,0xe0111e0688df3c7d,0x525200108c7df2,0x4df6e06b4df0e0cc,0xdfa79df0ec1e06b,0x52f852f0c16df089,0xf0f46df7e0a9f208,0x2fe04e21e01f46d,0x1e01e2000b080606,0xf8df8e023e01e8,0xfe0201e26e010e,0x2f0db0dbb79df0eb,0x1f8df2e040852f85,0x366df466df0e010,0x8bf5e052520e02c0,0x1e038837e08bf1e0,0x5e0169df3e01e508,0x1e502fe0266df5,0xf1e20b20b26261e2,0x7baa680df0e2d57d,0x7b680df1680df7b1,0x200e20e17b680df,0x211225201336df2,0x6df2e200e2519df2,0x2e57df2211221112,0xaa57df1ab4dfa10e,0x5df1c57df1a542df,0xb00b06060e0a6,0xdf7bff0df1e01e2,0x2f8df8e023e07bff,0x200fe01e2be010e0,0xf2367df2e20b260e,0xf7b51f1b001b2251,0x221e051f7b07b51,0xe23f8df2121b21e,0x220022229df2001,0xe2667df0e21b21e,0x22967df200246df,0x1f167df3e01b01b0,0x1b001b251f23f20e,0x2b6df51f467df51f,0x21b002051f767df0,0x67df0e46df2567df,0xa67df3e01b01b028,0x3e20b260e201d2df,0x7b33f7baa33f233f,0x27b33f7b33f7b33f,0xdf212136df20203e,0x2529df20212020f8,0x7df22226df2e2021,0x7df0e2577df2e237,0xfac67dfabb4dfab6,0x2df277dff67dfa7a,0xfebdbebdbb65df2d,0x6df447b33f7b0e33,0x1f8df1236df000f,0xf3f6df52c2c01401,0x444d3df477df326d,0x7df2c242677df42c,0x15fae67df842dfd6,0x65df81f177df68fa,0x2d2dfc65dfb65dfc,0x13e08060e01e581f,0x15513e02054e0188,0x1ee010e0dbbe0500,0x11e8118160e11e50,0x211b11b0e183381e,0x11e52e15111e5011,0x101e1b36df10100e,0xc4df1e100e1829df,0x1e51e1a33787df14,0xb4e01e83e08060e0,0xfbe05001e53e0201,0x6d2dfee010e0bf8d,0xbe62600e61b61e50,0xe59f3df9e500e525,0xdbfcf8df71b87df5,0xdf70c87df17434df,0xf070d1dffc1df929,0x75c4df7e87dfd87d,0xdf297df778f1d5df,0xdf097df7b42dfa42,0xe11e5d65dfabf197,0x60e16111e6116160,0x1e50e1215150e11e,0x100e11e51e151511,0x29df101e1a16df10,0xdf16c4df1e100e1a,0x97df119e5df33597,0x606060e01e50e16,0xe02055e06001e66e,0xdf8dfbe05001e55,0x9cc908d2dfee010e,0x97d6960b60b90b1e,0x5df9259529cc7d1e,0x5110e9ccc07df5ac,0x7df91150d5df9959,0x11991b090e87dfd8,0x5b903301b34df0e9,0x97316df90b7df977,0x1e8bbb8be65df979,0xb4c60b4c0b68b60b,0x2528bbb4c8b8b4c8,0xbcf3dfbbbbd07df5,0xdfec5df8b58b5008,0x7df8b0078f005fc5,0xb008b8bc34df8b59,0x7f06d1df7d1df8b8,0x79b44dfda7df90c9,0xf97df797f0a7df0e,0xb920f1e90d9f65df,0x20f0e960b90b6960,0x9259520de07df90d,0x900097df995324df,0x5144df99595009,0xad1df3930091991,0xdf9f35df3b7df979,0xf5a7df8c4df97045,0x96a7df9ac0e9ae5d,0x760b0e7d0f3e7a79,0xdf1d0e71dd0f7676,0x757525557df72ff3,0x7df771d34df71700,0x1df7057500700599,0x75be42df2e7970bd,0xe7a77023df7ca7df,0x6760b77b5f77b5f3,0x7217df700f700f67,0x367df72104df00f7,0x70297df7757525,0xf7704403e34df737,0xdf7575007005b97d,0xa7df1e70a7df7bc4,0xf777a7df799d2df5,0xedb70cf95df7e95d,0xbebdbebdbebdbeb0,0x6eb60b60bdb0bdbe,0x4df2c2c117dfdbdb,0xbeb00197df525220,0xf34dfebeb697df1e,0xfd97dfeb0440158f,0xeb526f4eb545c97d,0x2a7dfd42dff97df5,0xdf96a7df97981df7,0xf0df99075dfac075,0xb06060e096f0df96,0x5054e01e13e00b00,0xe01e13e0dc5df020,0xe01ce0100945df4,0xdf07d908b4c8b4c,0xb7c5dfbbbe6df07f,0x426df00ab5dfcc0b,0x1158df00c7df0e0,0xb7df1e0cc4df0e01,0xf9c7df5e0e18df09,0xcc4df2e01100fc7d,0xe197d0e0ab7df3e0,0xb81331e197d0e190,0x10b915b1cc99bd17,0x907d0cf1088df0e,0x9175df1033003e17,0xc0e19cc97d1bd819,0x331e1cc317df0e1c,0x1788df0e12cc19b1,0x3b0cc08b7df516df,0xdf275df1033003e1,0xbe01e198f0df98f0,0xe01b010e01ce01e1,0xb60e197d04fe013,0x81330e191197d0e1,0x90e15b1cc99bd17b,0x16df1fd8df1850df,0x5df1910907d0e176,0x97d1bd8199033037,0x417df0e1250e19cc,0xe19b1330e1cc11cc,0xf18f8df1f06dfcc0,0xdf110d7df13b716d,0x475df1cc10cc08b7,0xb160e19cc97d0330,0x3301e11b001b110,0xe11b001b112150e1,0x9df12e01b1103301,0x115e00e11e011b2,0x3360b30b63637d90,0xc33bd37b830e0309,0x6431310440e05b3c,0xcf0330816df33141,0x1001b3030eb7df33,0xd80e3b85df331313,0x5df3253529337d3b,0x9b30e030cc335bc,0x331515531310440e,0x30fb7df0330916df,0x3295df33131310e0,0x37d1d80df088df13,0xdf18c5df788df193,0x5df215df1cc33f57,0xf0112e01e10100a2,0x1010300c7df39b7d,0x1dbeb0e11e01e101,0xdf19c5df2c19337d,0x100315df1cc33b67,0xb7df0112e00e1410,0x1e01010300c7df3a,0xe191b0df91b0df11,0x3301b001b11b0df5,0x1b0e10d7df3e10,0x16df1b111e03301b,0x1b11011b59df101,0xe97df9c0df3e0110,0x2e00b0886df9c0df,0x39c0df4d7df31e06,0xe05f6df052e022e0,0x5e035d3df5d7df31,0x2d4dfbe0c0f0e01,0xe19201df9201df8e,0x1e11b001b110b160,0x1b112150e10330,0xb11e01103301e11b,0x10010011db12e01,0xccd59dfcc200115e,0xba6a0b53fe96df2,0xfbd53fbdaa53f6bd,0x12bd53fbd53fbd53,0xcc2a22a221ba220a,0xb7df0e2cc2cc2cc2,0xa08d7df0a5cc5a17,0xf0ac9f5e1dfc29df,0xf3d4df3e7dfa7b7d,0xadd7dfcd7dfa4d4d,0xed7dfbe5dfaf42df,0x6575dfad2df2e7df,0x828be61600e61b2e,0xb717d0e6be858285,0xdf706e7df070b7d0,0x77d0717f7e1dfd29,0x76d4df5d4dfbe7df,0x52df78e7df7e7df,0xae7df9e7dfce5df7,0x1e82e5675dfbd2df,0x1500e525be860e86,0xdf2f7df18b7dfee5,0xe7df03b2f63df8e8,0xe1dfe29df3f7df0d,0xb7df0e06dfae1df9,0x4df7d4df5f7df3b8,0x6f7df3b0f7df3b8d,0xf7df3b252df152df,0x775dfcd2df4f7df1,0x4c8b4e08b0e04c8b,0xbb8b8bfd07b80e0,0xe090388df00b8b0e,0x8b155df8bff7df7,0xfd80bbfd0008df1e,0xe0bb0e08bbb8b4c0,0xf02bb2e0404dfbb4,0x8df7e0ed5df0c88d,0xdf1e0bb355dfbb10,0xb68b60b8b4c0308,0xe8b4c8b8b4c60b4c,0xb8b8bfd87b87b4c2,0x44dfcd8df19ca7fb,0x5df060668b08b01c,0x7e7df772e5df8b1e,0xf708b08b08e7df8b,0x8df8b4c7a7f328d,0xb0b03df8b0875dfc,0xbbb8b4c8fd8fdfdb,0xc5dffb5df25bb528,0x547dfbbbb517df50,0xf10c452df89f2ebb,0xdfd49df5f8df228d,0xb00e5df1dd5dfd44,0xbb3e5df05055bb0b,0xb00f7df3b3b4e5df,0x3b452df428df3b0b,0x75dfe08dfbb9d3df,0x388df00813dfbb09,0x4c8b4c30f30f030f,0xdf0cb5dfc88df08b,0xfbb257df446df228,0x3e0172df00bb423d,0xfce01fd5df0fd5df,0x98f0f08df1e0f08d,0x60e08bbb8b4c1e0,0x4e08b4c8b4c3e00b,0x3dfbb837df3e0205,0x10e0509df7e0bb9d,0xb604c8b0e098fde0,0xb81e08b0e04c8b00,0xe0bb8b8bfd0fd07,0x80f8b0e030609df,0xb8b508df0a18df5e,0xfd0fd808b0c85df8,0xfbb02508bbb8b4c0,0x9df3e0bb0e0504d,0x5e0606dfbb0e0307,0xfbbbb608df0d18df,0xdf00dbeb0bb0395d,0x8b4c8b4c043fa18,0x9fd18df00db5df2c,0xe0bbe4fbbc67df05,0xc06df0e010809df0,0xdf4e0b1f1e0b06df,0xdf43fdd2df3e0dd2,0x8df0986df43ff97,0xf7a6df0043f043f0,0xf3b6df43fc08df43,0x2c6df43f028df43,0x7f6df0bb5df308df,0x8dfa37df526df00,0xd67df346dfad3dfe,0x1f0b56df12f128df,0xd5df0f08df1083fb,0x6df806df906df1c,0xd4df0ab7dfa06dfd,0xe0a81df009f7df0a,0xa90df0a7dfa90df2,0xdf328df31e0a86df,0xf8e0a90df1e03a90,0xcd3df428df30eb5d,0x6df6e0a59df9e03,0xf94f1a7df94fae07,0xf6928df0b94fb86d,0xf0094f65a6df0b94,0xf0194fb28df18a6d,0xdf2ee6df094ff28d,0x5e16df27b5df5a28,0x8df1626df008f6df,0xdf038df01ed3dfc2,0xbbd4df1e00e10cb1,0xf238dfe28df00111,0xc0ffcfa39df719d,0xb0010bd4df01102b,0x2b0652df0438df2,0x5df01338df138df0,0x6a0bf2f2bbbb20a7,0x2f00f2ff2f6fd0ba,0xfd0fdf2ffdf2ffdf,0x200221ba222e0f2f,0xb604df2f59dfbb2a,0x4b7df0e2002bb00b,0x54df054df909dfa1,0xb7df005bb5a001a2,0x5df0dd4df0cb7dfb,0xf00b7f0c38df002d,0x6681e600e2dfb38d,0x4c3e606061e0661b,0x8582858280066006,0x7df0e608803e8080,0xdf554dfa09df715b,0xb4c0b70017654,0xf0ed4df0eb7df3cf,0x52df0348df003d5d,0xe501e2df248df008,0x2e800860e860e81,0xe505051e05525088,0xe50055005704df3,0xb09df648df16b7df,0x17d5dfa54df954df,0xa1df229df748df00,0xfd4df0fb7df0021,0xf00952df0948df0e,0x7df40f02e2df848d,0xf0b40fc86df40f2a,0x66a6df0b40f6b48d,0x9a6df40f0040f40f,0x4b6df40fe48df40f,0x2fe6df040f258df0,0x16df25b5df5c48df,0xdf0858df09f6df5f,0x8dfc37df826df726,0x8df0546dffd3dff4,0xf66f56f0eb1df35,0x9df058df10c7dfc,0xdfb29df458df3e05,0x58df00c7df0011e1,0xdf0e01e4df0e4dfa,0xf558df0e064f0c58,0xfebdbebdb003e2d,0x3c6df40f658df0e4,0xdf2c6b5df2c0f6df,0x8dfe67df926df958,0x9df144c56df04f75,0x5f498f09f7df0080,0x2e4dfb58df1e0114,0xc52df4c7f49f7df,0xdf066f456fd58df4,0xe2df1e04e2df0d48,0x1f3a7df41f4e2df3,0x8df01b001bd86df4,0x141fd68df1041fb6,0xb5dfc68df01b001b,0xe012e3dff68df104,0x378df001b1b01b11,0x6df41f4a7df41f10,0x68df1000b064e0e8,0x1f0178df0e0141fe,0xf078df1002056e04,0xdf0278df0e013e3d,0xe010e0db09fe0fb1,0xb2cc920010378df3,0x3e10b160e11b001,0xe12150e11b002033,0x1b100110230123,0x11f29df18e01001,0x64e02bbbb200111e,0xf0dffdbf0df000b0,0x2002059e0fd00fdb,0xe01b3e021e0bb2bb,0xf2e010e0119df02f,0x1b001b1e60e0978d,0x6600e161e16160e1,0x3e12150e11b001b0,0x1001b10011033018,0xe011039df18e0100,0x6066e01e600111,0xe8002057e06001e6,0x219df04fe081e01,0xdb0e0188df2e010e,0xec60b60b0db0e0,0x255df015e08a8a2c,0x672df0e0188df0e0,0x41e0488df588df00,0x1b1e591e092e025f,0x183e18160e11b00,0x12150e11b001b033,0xb1001105500e151e,0x139df18e01001001,0x64e01e500111e011,0x57e081e01e80080,0xdf06fe05001e5002,0xa88df2e010e0319,0x2c8ec8eceb00db0e,0x8df2e0525202c0e0,0x55df012e0858df95,0x72df0e0a88df0e05,0x1e0d88dfe88df007,0xe07e2df2e0791df4,0xe0920f920f7e2df1,0x84e01e10e020f094,0x9910f0524df07b80,0x45df00259df0e00d,0xe02e1000b9017e05,0x10b6161920f920f4,0xb8181330e191e10b,0x910f10f11624df17,0x145df359df1710d9,0x7df4e4df11645df1,0x1de5df198df0909e,0x998df191ac12d90e,0x8090d910f033011,0xd920f0153df010f8,0xe0724df00d4e090,0x5df00559df6e01e1,0x2e10020d017e074,0x40df110f8181994e,0x7df90d920f10f11d,0x1824df1251510d71,0x9df13b1330e10d0e,0xf11845df1245df65,0x8df00d01f7df5e4d,0x34df0d0e1ee5df39,0x11a98df10d19d10,0x6064e090d920f033,0x58e01e1000b00b0,0xe01e100924df0205,0x1de0945df0e01b6,0xb606020f92e011e,0xb8081e03003300b0,0xd3310f030a24df07,0xa45df00759df0e00,0x310e03ac30e047e0,0x50df010f80803031,0x2505093320f030e,0xdf3e0300330b24df,0xe047e0b45df00859,0x31310e03ca5df30,0xdb0dbc79df0eb03,0x3301280df998df1,0xf069df02c093320f,0x98df10c24df0124d,0xf67df033015e3dfa,0xdf00959df0e00d33,0xfa5df30e01be0c45,0xa7df2b0df13e0101,0xf37e0f86df2b0df5,0x7df4e032b0df198d,0x4e3df398df37e080,0x25df4e0d45dfae03,0xe0da5df0e02b3e03,0x9280df0a5df0fbf3,0x10900280df9280df,0xdf933280df1e101e,0x101e10a26df00bf6,0x1010d56df3368f1e,0x1010e45df1345df0,0xdf2e100300d48df0,0x280df0e0ea5df0b5,0x96df280df6a7df,0xe04c6df44280dfbe,0xfe0e56df44177dfb,0xf1001b5df2b5df03,0x64e09001df9001d,0x58e01e1000b00b06,0x1e100914df02050,0x16e015e0945df9e,0x20d922e014e01b2e,0x60e19380df9380df,0x380df3e10b10b161,0x10d20d2933380df1,0x24e1924df1211510,0xe10d2321904df1,0x7e4df1e101635df1,0x1e1fe5df33408df1,0xe1c98df1100e1510,0x616160e12e681e60,0xe81e61e161611011,0x1814df1215150e11,0xf100e183380e181e,0xf18e4df1e101535d,0x101e10f5df33508d,0xe1d98df1100e10b,0x81e18160e11e81e5,0x5150e11e583380e1,0xe11e52e151101121,0x4df1e101435df100,0x11f5df33608df19e,0xf1100e1529df101e,0xb961f961f0e1e98d,0xf2e10b160e11b001,0x1b03301161f11a8d,0x8df2e12150e11b00,0x110330116e3df13a,0x100110011b11b100,0xf18e0425df11b11b,0x17a8df11e011b29d,0xdf61f7a7df61f001,0xf0a8df11b001b196,0x1b061f4a8df0161,0x1714df2a8df11b0,0xf1b1b010e6f5a8df,0xd2016a8df3e0425d,0xf38dc3f8dc3f29d9,0x8d0b33c3fc3f8dc3,0x28d33c3f630bc3f6,0x9d223229d229d29d,0xbc7df39d23213025,0x3d15dfae4df9a8df,0x54df0aa8df3d7df3,0xf33708df03254df1,0xf3849df330e22f5d,0xdf0353530337f2d,0x296df7c0df2cf7c,0xb037c0dfda8df31e,0xdfea8df35e062e00,0xf05fe052e02037e3,0xb001b29b9b2ce0c0,0xf7c5b0df7c5b0df1,0xb5b0df67c0b5b0d,0x1b205b0df7c067c,0xb229b229b221b1b0,0x1b029b019b2259,0x1e01b1b0011b001b,0xfa8df3e0c62df01b,0x9df0b8df1e08e2df,0xcb00203df103df23,0xcb396dfcb9a7df,0xdfcb4b8dfcbaa6df,0xf6df0cb6b8df05b6,0x8dff37dfb26df00d,0x8df0646df8e3df7b,0xdf04c7df0283df9b,0x45df0159df0e0be4,0xcb09e2df3b8df004,0xb1e0496dfcbaa7df,0xe06b6dfcb5b8dfc,0xcb0bb8df2e00b06,0xe3df8b8df047df3e,0xf2e02050e0746df9,0x5dfbe01c1df0cb8d,0x1b5e0159df4e094,0x9e2df0db8df2e01,0x6dfa4fba7dfa4f2e,0xc8dfa4f1b001b59,0x8df0ba4f7b6dfa4f,0xf06bb6df0ba4f61c,0xdf1b001b0a4f4c8d,0x6dfae3df2c8df147,0xdf53c8df2747df84,0x5c8df05156df2a73,0x1b001b001b02c1df,0x1b01b0e01b1b001,0xf88df2e0d62df1b,0xe048fbe2df6c8df,0x6c8df2b8df03b8df,0x2e500148fbe2dfdb,0x518e51e860e869e8,0xdf5c7df1e51b5250,0xaae15df7f4dfacc7,0xfa908df0a2a0a88f,0x8df098df0e5ad52d,0xc8dfb75dfce2df9c,0x3df303df339dfa07,0xdf1e020d0d20a40,0xe010f6b0df10f6b,0xd26e010f1e00b06,0x924df020050e00d2,0x83df0e01b8e024e0,0xbc8df1e01058e06,0x60e867e80081e53e,0x16e500817df50880,0xac1df0e505520e5,0xd7df08f4df06c7df,0x3dfd73df00bd7dfa,0xde2dfdc8df8e0e7,0x1de2dfdbdc8df1e,0x650e65618e626620,0x28228828917df21e,0xf982821822582282,0xf9af4df949df1d8d,0x2d8df4e7df94d5d,0x8df09853df753df,0x3f5dfe52df3d8dfa,0xf94d8df898df90e2,0x5d8df09285dfc75d,0x953df503df9439df,0x81e61b0e6061ce60,0x7df91e858285828e,0x9f15dfbf4dfd0fdc,0xdf090bd0f0d0f0b9,0xdff52df770dfb08,0xa49df7d8df90e677,0x8df09d75df8f2df9,0x3df603df9539df8d,0xe616e600db2e6045,0x825e80080db0e603,0xf4df009088058285,0xc43df005e7df900c,0xdb1e09db8e0d43df,0x1e63e01e60019db,0xe86e062e0606060e,0x4fe083e02050e01,0xd3e09d8df1e0100b,0x6760b770e1711e7d,0x8787b1d77ad0f767,0x7070be7df771717,0xb0e75b7d0fe7f711,0x3df706760070060,0xf7123df7bd8df0e,0x6760b772e3731e7b,0xf77b00f77a7b0f67,0x7725df787878467d,0xf73d1e7328df7070,0x1a8df71ee2df198d,0x75a5df72a5df17,0xad8df770f03df474,0xebdb79c676007006,0xb330e1db1dbebdb,0xbebec6eb60b60bdb,0xb0ae7df87b87b2ce,0x7e48dfd7fc08df0e,0xf1998df1dbdb776f,0xdf0eb385dfac385d,0xb0b0013df4eb49d8,0x110060b40b6460bd,0xf96df21de59df1d2,0xd70f70fdd3b3b70f,0xdd0b70fdd70f70fd,0xfdd70f6dd0b70f6,0xd221d221d23b2dd7,0xd21d211d0251d221,0x4df3bec7df7c7df1,0xb52f7df3b025dfff,0xf3bd08df03b51d03,0xe23baaf162df459d,0xc49dfae8df298df0,0xfe75df9f2dffe2df,0xf639dfbe8df05e8d,0x50d33df313df213d,0x806060e01e81e01e,0xe01e54e083e00b0,0xdf08fe052e020505,0x3e0de8df1e0100f8,0xfec00890df22c2c2,0xdfec890dfec890d,0xec0b890df6ec0b89,0xb17df20890dfec06,0xc222c22036df2c00,0xdf2c012c2252c222,0xf008c7df0a9f2169,0xfe7dfee7df00005d,0xf8e0933df833df00,0xf8df1e00f2df1f8d,0xedd1d0010f2dfdb1,0xa3b3b83b8dd71d71,0x525657df3b20e1a1,0x7df13bdc1df1d53b,0xb05f7df1d3b13b0d,0xaa072df3b1103b03,0x1daf2dfe49df3b9b,0x3b50020058e8df3b,0xb4f8df0b13df1d05,0x3db0f00f3b223df3,0x8d40df3bb0f700f7,0xe17df3b00f83b83b,0x7df3b22e3a3a3b3b,0xb825df3b53b52566,0x3b03b06f7df00f3,0x8dfaa1e3b428df3b,0xb3a8df3b11f2df39,0xf6a5df3b3a5df13,0xf0c13df400f4000,0x5003b005fe8df3b0,0xbebdbec2c3b0c53b,0x2cd17df8ec8ecebd,0x477df2330e12c12c,0xe49df52c525377df,0xdf02c04f7df5d5df,0xf3bf48df262dfe08,0xdf12c2f3df3b091d,0x485df9d485df1a98,0x13df42c4de8df02c,0x450f8df1f8df2c0d,0xdf990df110052425,0x1e0696df990dfca7,0xf990dfbd8df990df,0xdf7e00b060e08b6d,0x6dfde3df4f8df247,0xde01bee02050e094,0xef8df1e010509df,0x6df30fda7df30f3e,0xf30fba6df0030f79,0x6df30f30fcd8df30,0x30f6309df0b30f9b,0xf609df06cb6df0b,0xdfc26df00007df03,0x3dfd49df5f8df347,0x57dfc46dfa46dfee,0xdf2523df5409df23,0xdf069f709df05256,0xdf405df0fc7df9c7,0x158df058df0225,0xa59df1e0c0f191df,0xdf809df3e0172df0,0x2dfdb809df1e02f2,0x6007d0f7dd70012f,0x1d77a8007b0e0700,0xd85df17105b7e030,0xe0641e0109df72e0,0xf1d71d7dd800dd71,0x31e0a005002c04d,0xe0495df11d109b7e,0x1e0551e0209df1d2,0xb00db2c0df2c0dfa,0xdfe49df7d0f7d0fe,0xa1da2c00457dfd46,0x8df0272df5e0101d,0x315df2e0a58dfb5,0xdf0e0ef8df2e010e,0x509df809df00323,0x26c6c211e0c0f41e,0xd3cd090dfcd090df,0x4cd4090df3090dfc,0xb4640b090dfcdcd,0x22326c26c26c26cd,0xf306c1254226c224,0x4018df3805dfc09d,0x9f5df4f5df4839df,0xc9f404728df828df,0xf34939df430df5df,0xb0e253145403f75d,0x6b896df6bea7df6,0x6b036bdd8df31cf0,0xbdb6df06b4b39df4,0xdf6eb6df0b4640b6,0x6f8df3d26df00107,0x9df4757df03fe3df,0x57df556df0f6f4d3,0xdf035656df245428,0xdf02b0518df00905,0xd28dfe28df2b0362,0x8df0498df0e01400,0xf03f2df4f39df4b9,0xa5df1b3143e0085d,0xc0c2391dfc0f41b7,0x3121df5d31e020,0x20c23e00b063e05d,0x4fe02051e021e03,0x10239df3e0049df,0x6dff0ffa7dff0f2e,0x1f0fed8df11e099,0x62e0f0f0149df0e,0xf3df7f8df13e00b,0x5c1df0349df0e01,0xfe0925df3e02052e,0x10db2e010549df02,0x40388380081e52e0,0xe500556884648804,0xe0500e5005d04df3,0xa05df031b51b5253,0xa0462df00618df00,0x98df0e02400a38df,0x39df41304f2df445,0x11e84e5785df3143,0x56884640e8448188,0x4e51e04df0e511e,0x5dfd09df15520e5,0xdf44718df118df1b,0x8df738df5f5df562,0xef5df5a1df40463,0x10311db411311411,0xe50df5e6280e620e,0x256645400e646466,0x4223f04df2882828,0x9df308225422822,0x9df4218df3c05dfe,0x8dfaf5df6f5df464,0x5df96f404e38dff3,0x85df34749df430ff,0x85df314439df4131,0xf2e6006681e60e28,0x6643e060464006b5,0x840388380081b61b,0x5df0358245428804,0x662df00818df00d0,0xdf0e00b4000bb5f0,0xdf41305f2df44698,0x83e64985df314539,0xe646461db0e612e6,0x818811e80e646400,0xdf158245420e8484,0xdf318df1e05dff09,0xf7f5df762df44918,0x91df404048df148d,0x4113114110006dfc,0x33b0f70e10311db,0xf606000b070e040,0x767df07b00f44a0b,0x348df42e03080800,0x4a8df03344345e0,0xb0400408a5df030,0x40db33dbeb6043e0,0x4ec646440b40b0e0,0xdf4a18df8447b2c4,0x3040258df040248,0x5df4314d98df4104,0xb446440b3e400e8,0xb3f200f00f2114,0x4b3f03b3fb0f3b0f,0xf0b4640bb3f0b3f4,0x9df00f200f0026b0,0x2240203014df226,0x32e0541b867df220,0xf00b18df00f05df0,0x54005748df0862d,0x306f2df44798df0e,0x2095df314639df41,0xcc5fecc5f22c2c1e,0x44c5fc5f1c5fec1e,0xc0b4640bc5fecc5f,0x369df2c12c22c26e,0x222c224221114df2,0x5df019df102c2254,0xf44c18df418df101,0xdf548df8f5df962d,0x106df991df404448,0x311db4113114110,0xdf0b0f7443d400e1,0x33000f80800e50,0x50500967df020e04,0x345e0948df42e030,0xdf03005a8df03344,0xe0229df0400409a5,0x4eceb44db4ec5053,0x7df420e0402c3384,0x8df4d18df5452557,0x403040358df04084,0x95df4314e98df410,0x42545529df3e4005,0xdf0b7dfd80df1152,0xf00d80dfa96dfd80,0x1d80dffd8df1da6d,0xb4640bd80df0440,0x6df00307df60c6df,0x4011f3df8f8df1e2,0x56df24542067df04,0xdf215dfb59df0158,0x9af00e18df00a25,0xc0f400158df458df,0xa8df1100114010e0,0xb0db0e12e0db41b6,0x7443d1c6df0eb00d,0x67df0167df0b07df,0xf44a956df02c00a,0x44e0c58df44e0300,0xa5df03007a8df010,0x9df402b4083f1e0a,0x2edb0e0c0f41e0b2,0xdb04401dbdb1db00,0x407df6db0b4640b,0x44012f3df2c12c0,0xf0152c24542277df,0xf083f0098f00315d,0xc0f400158df558d,0xb4db0e12e011010e,0x4ec8447b4db6464d,0xf066df42c44877df,0x8df744658df4028d,0x6df4040368df426,0xe4e85df43430e435,0xb844ec0b44013df1,0x454677df42ceb44d,0x4758df4128df42c5,0x43040468df406df4,0xdf1e4595df43430e,0xdb744f11df244d13,0x44a5c6df0eb00db0,0xa77df0977dff56df,0xdf40e0166df02c00,0xa5df030e045e0d58,0xf04323df002b40a,0xbb96df6b1b7df6bc,0xe8df6bea6df2b2b6,0xbc39df6bab6df6b0,0xf2b2b607dffb6df6,0xdf9f8df447dff26d,0x9df957dfb46df4f3,0xc7df756df9a1dfe3,0xb238df2b715df2ba,0x8df498df2b3e1df2,0xdf4a5df3f2df2bb9,0xdff0f2b7dff0fba5,0xf1e8df11b001bc96,0x1b0f0f249df01f0,0x15f3dfaf8df11b0,0xb1b0103a1df449df,0x1549df3e0c25df1,0x1e81b1b001b1b1e5,0xe51b1b001b1b0880,0x9df3e01b01b05501,0x931f931f0bf2df05,0xf0d79df0259df0e0,0x8e01e100253df031,0x24df0469df0559df,0x17e01e100d24df02,0xf8e017e0945df0e0,0x1d96df31f3b7df31,0x1b001b131f359df,0xf659df1031f759df,0x59df01b001b17f3d,0xf01b1b001b1079f8,0xb001b1e52e01959d,0x11b001b088018811,0xdf3e01b010550155,0xfb0df08085e01c59,0xd910f1e100353df0,0x5df0e0469df6e090,0xf724df00102fe0f4,0x86e0101e10e0924d,0x108801e51881800,0x51512e05050e25df,0x2662055001069df0,0x2828828669df29e6,0xfd69df769df82828,0xdf969df6d5df035d,0x9dfbf5df372dff69,0x85dfcf2df079dfb6,0x601e61b001b26625,0x82821b1b001b206,0x179df3e01b01b028,0x11b001b1e60df2df,0x8811b001b0660166,0x79df3e01b0108801,0x1e616611e61e5013,0x1e51614df0e511e5,0x79df1135df579df1,0xcf5df472df679df4,0x200685df1779df1,0xf0e0a79df8e00b80,0x1e23e01e20e0056d,0x26262de01e86e020,0x28082828800879df,0x979df06602e60060,0xdfb79df3e0235df0,0xe24df08085e0ff2,0xf9910f1e100f24df,0x5df0e0d79df6e010,0xb20f00102fe005,0x8180086e0101e10e,0x335df0108801e618,0x79df061612e06060,0x66001c]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (s10_d_7_0 ++ s10_d_7_1)
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append s10_l_7_0 s10_l_7_1)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 465 = s10_d_7.length := by decide +kernel
def s10_d_8:=[[w43,w0,w2,w3,w1,w4],[w11,w0,w2,w3,w1,w4],[w13,w0,w2,w3,w1,w4],[w8,w0,w2,w3,w1,w4],[w5,w0,w2,w3,w1,w4],[w14,w0,w2,w3,w1,w4],[w57,w0,w2,w3,w1,w4],[w39,w0,w2,w3,w1,w4],[w28,w0,w2,w3,w1,w4],[w27,w0,w2,w3,w1,w4],[w34,w0,w2,w3,w1,w4],[w167,w0,w2,w3,w1,w4],[w19,w0,w2,w3,w1,w4],[w41,w0,w2,w3,w1,w4],[w47,w0,w2,w3,w1,w4],[w233,w0,w2,w3,w1,w4],[w0,w9,w2,w3,w1,w4],[w0,w36,w2,w3,w1,w4],[w0,w128,w2,w3,w1,w4],[w0,w2,w16,w3,w1,w4],[w0,w2,w20,w3,w1,w4],[w0,w2,w12,w3,w1,w4],[w0,w2,w3,w69,w1,w4],[w0,w2,w3,w49,w1,w4],[w0,w2,w3,w18,w1,w4],[w0,w2,w3,w1,w25,w4],[w0,w2,w3,w1,w15,w4],[w0,w2,w3,w1,w32,w4],[w0,w2,w3,w1,w4,w75],[w0,w2,w3,w1,w4,w45],[w0,w2,w3,w1,w4,w17],[w0,w2,w3,w1,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 465) (nx := s10_x_7) (decHints s10_P 2185 [0x72f20b21f62680b2,0xb21be8ff4f27a2df,0x46f14f2ad2df36f1,0xf2dfdcf03f2af2df,0x821f821f25520e55,0x821f821f821f821f,0xf25d8f209f525252,0xf8fd71dfccf1e572,0xfc2fecf32f05f24f,0x71f22f82f181dfbc,0x13f0b0626f600bed,0x6bf05f61df50f4f,0xf0fcfa81df81f19f,0x4f2df012ff3fbf2d,0x5fedb91dfed1b1b0,0xd29fed691df00ed2,0xf0ed1a1df0791dfe,0x191df00991df891d,0xdf66f96f86f391df,0xc91df0c2fa6f0491,0x76fe81df5a1df0,0x1df0c0f1b01b019f,0x91df056f4a1df3a,0x10b2d6165b1df0b1,0x8b1df5159b1df14f,0x1bdb1dffcf1aa2df,0x6f19d2dfcb1df1b1,0xdfac1df99fde2dfe,0xb1df2dab1df2d623,0xdf149f2deb1df2d2,0xf2d5c1df2d12d1c1,0x6ffb1df6b1df4b1d,0x18a1df2c1df173fc,0x1b1df22f79f7b1df,0x89f59f19a1df69f1,0xf1d6f35f56f9c1df,0xb6f34fac1df99fe6,0xf6be1df80b2ca1df,0xb0bbd1dfdc62233d,0x1df2c92dfdd1df20,0xd1df1b21b1e1df2d,0xc9fb9f20e5bc2dff,0xdf3e1df03f2513df,0xd1df259e1df52103,0x8dc8dc8dc8dc8dca,0xd1df525cd1df28dc,0x29d1df1e5dd1df28,0xed1df5d8f2ae1df5,0xf6d1df4d1df4e1df,0xd1df66f7e1df0e1d,0xd1df8a1df17f45f7,0xc1df6df1df0b50f5,0xf2d1df07f0b50f6f,0x2df5ec1df5202d,0x3c2df57f47f3a2df,0x2df44f1f1df0e1b,0xa23df613df212dfe,0x902dfa02df12fe4f,0xf9f50fdf2dfef2df,0xf1b1b50f9f1df50f,0xd9f50fb02df50f37,0xf1dfe9f50f54f50f,0xfff1df6f1df1b1be,0xdf7f1df4d1dfc02d,0x8f1df24f012df102,0xf5f1df1e1b57f47f,0xb76fe81df3af1ba2,0xa1df2af802df0af1,0x6e12df0b027f55f9,0x5222dfb9f00bac60,0x44f01a2df122df50,0x5af4af7bf01b01b0,0xde2df722df0623df,0xacb12dfac322dfac,0xdfac822dfac65f00,0x67f0acb22df0d12,0x922df022df912df0,0xc22df0a12df5d1df,0xf0522df422df071f,0xdf00622df0027f55,0x5af4af722df00091,0xe1b0ca1dfb6f34f,0x20b0b0e1b0333df6,0xf1b1b01b1b02bf1b,0xb01e2df1b1b0cf2d,0x2e2df01b0713df01,0x8790df1b001b2552,0xb20790df808790df,0x25052521b51b1b01,0x91df01b0e01b01b0,0xe1b00c6f332df001,0xb0b0e1b0433df60,0xe1b0f23df50e1b0,0x11b1b0692df592df,0x3df1b01b03c2df1b,0x2df1b01b0b23df81,0x32df850dffd2df0e,0xb001b832df850df9,0x7f01850dfa32df11,0xdf11b001b0850df8,0xfd32df016d1dfb32,0x5f1df0e1b01b1005,0x61b1b001e32df2e0,0x1b051b1b00b1b1b0,0xb1b01b1b0292df1b,0xac2df1b1b0ff2df1,0xf542df80f81f1b0,0xf80f1b001b242df8,0xf8af0342df80f7a,0x2df442df1b001b08,0x2df0142df7d1df84,0x1b001b01b0bcfa4,0xdf642df0c0f1b01b,0xe560e50d6f35fb42,0xdf0e52bf550e1b80,0xdf0e51b2df0e5003,0x882e52b2df0e5913,0x1b50e1b556e81b1b,0x5052df558d1df1e5,0x1b6f1df1b152df1e,0x7f1b391df1b252df,0x51912df73f452dfa,0x50b80e51533df60e,0x792df51b11b5510e,0x1a13df551c92df51,0x8811e81e50b2df55,0x9d1df2e511e51e81,0xf17f1df952df11e5,0x42df491dfc7f852d,0x6550a12df164f11,0x23df1b50500e5855,0x492df392df501b0c,0x504bf550203df550,0x802e80081e57a2df,0xe503e500e52df508,0x8f1df0f52dfccf2,0x620e501b1dfd7f3e,0x66275f61b21b6628,0xdf662f7f662303df,0x560e562e2f662b13,0x25962df22e60b5e6,0x52525ad1df285285,0x2df9f1dfd62df9af,0x242df25fe7f83f83,0x2df2b1dfaafc62df,0x66865650e60e1bb1,0x2df0e6403df0e60b,0x2df0e6c13df0e608,0x1b60e1b0e681e618,0xb1b81e60b660b1e6,0x1b37f1b072df6e81,0xdf1b691df1b172df,0xe665f49f372df272,0xb11b661865156610,0x13df6610b61daf61,0x2e681e6f72df661d,0x18811e81e60b2e61,0x2df1d9f572df11e8,0x42df791df672df47,0xe6d12df1772df13,0x1b01b06086505660,0xf660503df660caf0,0x3e6000b2e60b60c1,0x8802e80080b2e60,0xf972df3e0e9f0baf,0x620bad680b204b1d,0xad962df25092df52,0xad8ad8ad8ad81b1b,0x2dfeaf20e51b1b28,0x2df2d1df2a03dfb8,0xd82dffaf2662df56,0xdf762dff4f2023df,0xf52551b21b51b862,0x5250bf25cd1df274,0xf1df1b882dfe52df,0x1dff82df1b1bf1be,0xdfa82df1b991df89,0x680b167f6b1dfe82,0xf8f1f2552610bf1f,0xf1f8f1f1f1f818f1,0xeaf15e1dfdd1df28,0xf652df1b11ba92df,0xdfd92df3bf1551b7,0x62df362df14f1123,0x1df20a2df0e52524,0xdfb92df1525251dd,0x6fe92df992df1ff1,0x2df1f92df1442df8,0x33df633df680b002,0x2600bf42df0b52f7,0x52f852f80052f255,0xf015f72f2052f808,0x3bf0b1f01b01b0fa,0xdfb9f0c03df6a2df,0xbf2550d52dfc52,0x2df0e5252052df50,0x2df093f5072f29a,0x507b1df8a2df3e01,0xe60b2e60b6563e56,0xf5e5092df1e560b5,0x51b53b2df3e59e1d,0x1df0e54b2df0e51b,0x1df0e55b2df0e50f,0x9f9b2df6b2df5598,0xab2df7b2df932dff,0xf8b2df542dfb91df,0x7d322dfab1dfbb2d,0x18f0b19af7d6b2df,0x2df1b1b7d610b7d6,0x2df7d17d1c2df107,0xfb2dfeaf1baf7d4c,0x882df51732df6af5,0x1df28f1152df1b1b,0xd71df5c2df93f1ed,0xb11af57f47ff52df,0x23df6c2df08f11b1,0xbe42dfd42dffcf14,0xf1b157f47f38f1b1,0xf85f11bc91df1ba3,0xc522df422df17c2d,0xbf0b083f4c7b2df4,0x72df004c600b4c68,0xdf0472df4ce1f4c1,0xdf59bffaf004c4d2,0xf001bf50532df432,0xdf1d2df992df252d,0x2f5d2df0852df0e1,0x2df08f0d2f19f003,0xf32df44f0113df2d,0x2f0a3f1b1b0042df,0xb019f08d2df1b00a,0xdf059fabf6d2df01,0x1e1b01b61b1e6622,0x1b001b06601e61b6,0x1e851b1b01b081b,0x1b2e01b00e1b0088,0x712df1b1b03e2df,0x39f01b04e2df01b,0xe50eb1df5e2df01b,0x1b01b081b1b001b1,0x1b51b08801e861b,0xb005501e51b51e1b,0x6e2df1b2e01b00e1,0xdf01b0812df1b1b0,0x1b07a1df01b07e2,0xdf20f0fb1df8e2df,0x20fc62df20f8b2,0xdf69e2df0b0272df,0x1df0b20f933df833,0xf0120f48f1600b0d,0xf00a82df020fee2d,0x33df5be2df3bf0a7,0xde1dfce1df133df0,0x2df150fe1dfee1df,0x81dffe2df0145fce,0xdfd23df1b008f001,0xdf512df412df0e23,0xdf0af085f11b0612,0x2df001f2df0e0802,0xf722df0f6fe6f164,0xf2df2f2df0f2df77,0x2e686722df0e6f13,0x5e860b8e60b3e60b,0x1c2df1e850e65686,0x6a32dfb02df703df,0xdfe1f1b0e61b695f,0x48f60b67af29f803,0x6822df1c1df903df,0x566bc1df0e6603df,0xf51e862e5856e82e,0x9f8e50a2df3e574,0xdfc02dfd03df28f5,0xb0e51b5dc2df5b32,0xdf96fe03df1d2df1,0xfce2df55e1df5842,0xf5922df2c1dff03d,0xfd0f55a9f0e5b03d,0x1bd62dfd0f9b2d,0x2dfd0f703dfd0f1b,0x61b1b01b00b1b57,0xf1b001b0d0f213df,0xdf4e1dfd03dfb92d,0x1b1b01b05bf1b952,0xf1b1b0f8f313df05,0x1b1b01b01b1b38,0x1b1af1b05a1df01b,0x13df0069f413df0,0x81e61b0dc1df01b0,0x9e84e60b0e60b6e6,0x3df4c2df50e65686,0x3df4d2df87f54f21,0xbd2df68af1a1dfe1,0x3dfee2df1b0e61b6,0x2df6b22df5c1dff1,0xe560b6f22df2e66f,0x1df5e562e5859e81,0x2df4e59a2df0e5ae,0x32df012df313df5c,0xdfa6f223df5d2dfd,0xb0e51b5cd2df5a42,0xdf79f323dffe2df1,0x32df2e57f2df5c22,0x5fab2dfb5f515f50,0x3dfb5f1b001be7fb,0xe13df0672dfb5f80,0x1b00b1b0b1b0b5f,0xdf1ba72df1b61b1b,0xdfe92df1b1b00f82,0x23df0c7f7e1dfe03,0xdf1bca2df1b0ecf2,0xdf1b51b1b01b0da2,0xb003af1b1b01b162,0xb1b01b01b08d2df1,0xf89f523df1f2df01,0xdf1b8f2df1b09c1d,0x132df1b1b01b09f2,0xfdb1bd2f0232df1b,0x5e2dfdbaafdbbb2d,0xdb903dfdb372dfdb,0xdfdbf13dfdb772df,0xbdb6723df0bdb972,0xe2dfe82df6b72df0,0xf92df452df332df8,0x8a2df64f17ff03df,0xfa2dfd7f82f323df,0x3f16f5823dfea2df,0x13df7c2df5262df0,0xbf6d2dfe32df2af4,0x4a1df3a1df523dfa,0xfdd2dfed2dfb42df,0xb97f12f04f1b923d,0x3f2df2f2df0f2df1,0xaf5af4afac1df99f,0x1dff6f99f5af77f4,172]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
def s10_x_8 := toC16 s10_d_8
theorem s10_n_8 : 32 = s10_d_8.length := rfl
def s10_d_9:=[[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_9 : LevelN true s10_T 9 s10_d_9 := levelStep_fast (nl := 32) (nx := s10_x_8) (decHints s10_P 40 [0xb36f0b22f0b72f0b,0xb24f0bdcf0bd8f0,0xdfe8f05f71f0b15f,0xfe4f46fbcff4ff61,0xdfc2f03fecfccf14,0xf32f26f12ff8fd71,0x9f181df13f16f82,0x4ff3f]) s10_cfg s10_l_8 s10_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 10 := lowSearch s10_B s10_l_9 (by decide +kernel)

def stop_T : Nat := 58632833253527104
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,36,52),(5,20,52)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,10,[1,0,2,5,3],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,10,[1,0,2,5,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[55],[63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [36028797018963968]
def stop_QM : List Nat := [9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 1 1 1 2 1 1 stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10:=[[w0,w2,w3,w1,w4,w1103]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0xcafe0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 58632833253527104
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 52) (p1 := 53) (p2 := 55) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127314__k13

theorem PEqualNP.Outside.V_meta_127314__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (58632833253527104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (58632833253527104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127314__k13.upper, PEqualNP.Outside.V_meta_127314__k13.lower⟩
