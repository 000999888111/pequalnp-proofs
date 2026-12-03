import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133792__k13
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
def p0 (z:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x z then true else p0 z xs
theorem p0_eq (z:Nat) (l:LN):p0 z l=l.any (Nat.beq · z):=by induction l with | nil=>rfl | cons x xs ih=>unfold p0;cases h:Nat.beq x z<;>simp only [List.any_cons,h,bcf,bct,Bool.false_or,Bool.true_or,ih]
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
def canon (d x:Nat):Nat:=let dx:=Nat.xor d x;bif Nat.blt dx x then dx else x
def u1' (m:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x m then true else u1' m xs
theorem u1'_mem {m:Nat} {P:LN} (h:u1' m P=true):m ∈ P:=by induction P with | nil=>cases h | cons x xs ih=>unfold u1' at h;cases e:Nat.beq x m<;>rw [e] at h;exact .tail _ (ih h);exact (be e)▸.head _
def u1 (d:Nat) (P:LN) (m:Nat):B:=u1' (canon d m) P
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B):u0->B
 | (d,cL,cp,P)=>
  let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
  let gz:=cz||u1 d P mz
  let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
  if (u|| !gz)&& !(ca||u1 d P ma) then false else
  let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
  if (v|| !gz)&& !(cb||u1 d P mb) then false else
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if gz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,bo] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | h
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · have hm:=u1'_mem h;unfold canon at hm;dsimp only at hm;cases hb:Nat.blt (Nat.xor d (Nat.land w d)) (Nat.land w d)<;>simp only [hb,bcf,bct] at hm
    · exact hP' _ hm
    · have e:=hP' _ hm;rw [show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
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
 obtain ⟨hka',h⟩:=hk (u|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 obtain ⟨hkb',h⟩:=hk (v|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 have hka:u=true->(u3 d a||u1 d P (Nat.land a d))=true:=fun hu=>hka' (by rw [hu];rfl)
 have hkb:v=true->(u3 d b||u1 d P (Nat.land b d))=true:=fun hv=>hkb' (by rw [hv];rfl)
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,bl] at h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=hka' (by rw [hz];simp only [bnf,Bool.or_true])
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=hkb' (by rw [hz];simp only [bnf,Bool.or_true])
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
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
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,(r7 u (r8 s.1 s.2.2.1) c.2).map (canon s.1))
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
 have b2':t0 f bk ((r7 true (r8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) q.2).map (canon (Z.getD q.1 (0,0,[],false)).1)):=fun v hv=>by
  obtain ⟨x,hx,rfl⟩:=mm.mp hv;unfold canon;dsimp only;cases hb:Nat.blt (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x) x<;>simp only [bcf,bct]
  · exact b2 x hx
  · rw [show r9 f (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x)=f6 (r9 f x) from funext fun r=>by have hd:=dm r;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]];exact h1 (b2 x hx)
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2',lo⟩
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
theorem aa9_in {l:L t} {b:L t} {x:t} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 rcases gm hb hx with hm | hm;cases hm;exact hm
def toC256 (l:L t):L (L (L t)):=toC16 (toC16 l)
def aa82 (cs:L (L (L t))) (i:Nat):Option t:=match aa8 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa92 {l:L t} {i:Nat} {x:t} (h:aa82 (toC256 l) i=some x):x ∈ l:=by
 unfold aa82 toC256 at h;cases hb:aa8 (toC16 (toC16 l)) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;exact aa9_in (aa9 hb) (p6 h)
abbrev Tabs:=L u0×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.mts (t:Tabs):LN:=t.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2
abbrev q0:=Nat×Nat×Nat×L (L u0)×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,n0,_,nx):=c
 match aa82 nx (Nat.sub i n0) with | some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&kd.all (p0 · s) | none=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else match rest with
   | []=>none
   | 0::tl=>if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,tl) else none
   | 1::tl=>if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,tl) else none
   | 2::tl=>if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,tl) else none
   | h::tl=>
    let i:=Nat.sub h 3
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.1 i with
     | some ct=>if k7b_2 c.2.1 pq a b z u v ct then some (some ct,ct0,ct1,ct2,tl) else none
     | none=>none
    else if ab0nx c pq a b z u v i then some (ct0,ct1,ct2,ct3,tl) else none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option ST->Option ST
 | none=>none
 | some st=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some st
  else ab2s c pq a b z u v st
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq:LN) (st:ST):Option ST:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some st))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option ST->Option ST
 | none=>none
 | some st=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some st else ab3 c rl a b z ka kb kR kz pq st
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q:LN) (st:ST):Option ST:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some st)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | y::bs,_::q,_::sfs,pk,st=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q st with | none=>none | some st'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) st'
 | _,_,_,_,st=>some st
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | x::as,_::q,_::sfs,pk,st=>
  match ab5 c rl s x p as q sfs pk st with | none=>none | some st'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) st'
 | _,_,_,_,st=>some st
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | some (_,_,_,_,hs')=>some hs' | none=>none
def k7b_0l (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c i0 i1 i2 i3 T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0l c i0 i1 i2 i3 T bm pn rm P Q ss hs'
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN) (Ws:L LN) (hs:LN):B:=
 let cs:=c.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,cs,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,toC16 t.cuts,toC256 nx)
def u9o (R:LN) (T:Nat):Option u0->Prop | none=>True | some ct=>u9 R T ct
def stOk (R:LN) (T:Nat) (st:ST):Prop:=u9o R T st.1/\u9o R T st.2.1/\u9o R T st.2.2.1/\u9o R T st.2.2.2.1
theorem k7o_ok {R T ct k r a b o u v} (hc:u9o R T ct) (h:k7o k r a b (n0 o a b) u v ct=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 cases ct with | none=>cases h | some c=>exact v0 (R:=R) hc h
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
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ st,o=some st/\ab2 c rl pq a b z u v m (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ st,o=some st/\k7b_1 c rl s a b z ka kb kR kz pq (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0nx {R T t k nx r a b o u v hi} (_ :TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0nx q1 at h;dsimp only at h
 cases hn1:aa82 (toC256 nx) (Nat.sub hi t.cuts.length) with
 | none=>rw [hn1] at h;cases h
 | some sn=>
  rw [hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
  have ha:=ae.mp h0;rw [<-p2]
  exact m0 (a0 (p2 ..▸nk) (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨x,hx,rfl⟩:=mm.mp hw;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h
   · split at h <;> first | (cases h;exact ⟨h1,h0,h2,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h2,h0,h1,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h3,h0,h1,h2⟩) | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
     · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · cases h
   · split at h <;> first | exact k7o_ok h1 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h2 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h3 ‹_› | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
     · split at h <;> first | exact ad0nx ht hn nk ‹_› | cases h
theorem ab2_pres {R T t k nx rl pq a b z u v m st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2 (q1 t k nx) rl pq a b z u v m (some st)=some st'):stOk R T st':=by
 unfold ab2 at h;dsimp only at h;split at h
 · cases h;exact hs
 · exact ab2s_pres ht hs h
theorem k7b1_pres {R T t k nx rl s a b z ka kb kR kz pq st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:k7b_1 (q1 t k nx) rl s a b z ka kb kR kz pq (some st)=some st'):stOk R T st':=by
 unfold k7b_1 at h;dsimp only at h;split at h
 · cases h;exact hs
 · unfold ab3 at h;obtain ⟨_,g3,c4⟩:=ab2x h;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
   exact ab2_pres ht (ab2_pres ht (ab2_pres ht (ab2_pres ht hs c1) c2) c3) c4
theorem ab4_pres {R T t k nx rl s x y kR p q st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab4 (q1 t k nx) rl s x y kR p q st=some st'):stOk R T st':=by
 unfold ab4 at h;obtain ⟨_,g3,r4⟩:=ab4x h;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 exact k7b1_pres ht (k7b1_pres ht (k7b1_pres ht (k7b1_pres ht hs r1) r2) r3) r4
theorem ad2 {R T t k nx s x y kR o u v p q st ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hst:stOk R T st) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q st=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m st' st'' ex},stOk R T st'->ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some st')=some st''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m st' st'' ex hs' hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk hs' br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.1 ht'.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {st1 st2},stOk R T st1->uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some st1)=some st2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz st1 st2 hs1 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨s3,g3,c4⟩:=ab2x h4;obtain ⟨s2,g2,c3⟩:=ab2x g3;obtain ⟨s1,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
  have hs1':=ab2_pres ht hs1 c1;have hs2':=ab2_pres ht hs1' c2;have hs3':=ab2_pres ht hs2' c3
  cases u<;>cases v
  · exact cbr hs3' (ac4 hkR kz) (ep false false) c4
  · exact cbr hs2' (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr hs1' (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr hs1 (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨s3,g3,r4⟩:=ab4x hpk;obtain ⟨s2,g2,r3⟩:=ab4x g3;obtain ⟨s1,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 have hr1:=k7b1_pres ht hst r1;have hr2:=k7b1_pres ht hr1 r2;have hr3:=k7b1_pres ht hr2 r3
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) hst (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) hr1 (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) hr2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) hr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {R T t k nx} {rl:Nat} {s P Q:LN} {x:N4} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 (q1 t k nx) rl s x p ws ww (ab1 ws) pk st=some ho->stOk R T ho/\∀ w ∈ ws,ac9 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ hst _ _ _ hgo;unfold ab5 at hgo;cases hgo;exact ⟨hst,fun _ hw=>(by cases hw)⟩
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases pe:ab4 (q1 t k nx) rl s x hd (Nat.lor pk sf) p q st with | none=>rw [pe] at hgo;cases hgo | some st'=>
     rw [pe] at hgo;dsimp only at hgo
     have hst':=ab4_pres ht hst pe
     obtain ⟨hho,ihw⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo)
     refine ⟨hho,fun w hw=>?_⟩
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,st,st',hst,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st1,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=ihw w hw
       exact ⟨a,b,k',h1,h2,hh1,p'.trans (by rw [mp];exact perm_middle.symm),k'',e'⟩
theorem ad4 {R T t k nx} {rl:Nat} {s P Q:LN} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 (q1 t k nx) rl s p ws ww (ab1 ws) pk st=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x y\/ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases bk0:ab5 (q1 t k nx) rl s hd p tl q (sf::sfs) pk st with | none=>rw [bk0] at hgo;cases hgo | some st'=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 (q1 t k nx) rl s hd p tl q (ab1 tl) pk st=some st':=st1▸bk0
     obtain ⟨hst',hbk⟩:=ad3 ht tl q p pk st st' hst hq htl hkP bk
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk y hy';exact .inl ⟨a,b,k',h1,h2,hh1,(Perm.cons x.1 p').trans hm,k'',e'⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk x hx';exact .inr ⟨a,b,k',h1,h2,hh1,(Perm.cons y.1 p').trans hm,k'',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩) (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx i0 i1 i2 i3 s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (hi0:u9o R T i0) (hi1:u9o R T i1) (hi2:u9o R T i2) (hi3:u9o R T i3) (h:ab8 (q1 t k nx) i0 i1 i2 i3 T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=(p0_eq ..).trans (an.mpr ⟨x,hx,Nat.beq_refl x⟩);rw [pr.2] at this;cases this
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
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->stOk R T h1->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hh1 hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hh1 hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 ht (k:=k) (nx:=nx) (rl:=s.length - 2) wi s [] 0 (i0,i1,i2,i3,hs) ho' ⟨hi0,hi1,hi2,hi3⟩ fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hh1 hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hh1 hpk
def ad7 (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts
theorem mkDagCfg {u R T E t n0 bm pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 bm pn rm am P Q=true):DagCfg u R T E t n0 bm pn rm am P Q (toC16 t.cuts):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨h0,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 bm pn rm am P Q cs nx} (hs:LN) (hC:DagCfg u R T E t n0 bm pn rm am P Q cs) (hI:LevelN u T k nt) (hnx:nx=toC256 nt) (h:ab9 u T k n0 bm pn rm am P Q cs nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,epn,ebm,erm,eam,eP,eQ,ecs⟩:=hC
 subst e0 epn ebm erm eam eP eQ ecs hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
 have hi:∀ i,u9o R T (aa8 (toC16 t.cuts) i):=aa8_u9o (ht rfl).1
 have lp:∀ (Ws:L LN) hs,k7b_0l (q1 t k nt) (aa8 (toC16 t.cuts) 0) (aa8 (toC16 t.cuts) 1) (aa8 (toC16 t.cuts) 2) (aa8 (toC16 t.cuts) 3) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0l at hl;cases h1:ab8 (q1 t k nt) _ _ _ _ T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) (hi 0) (hi 1) (hi 2) (hi 3) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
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

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+1024,ws)
def adv (s:BS) (n:Nat):BS:=(s.1>>>n,s.2.1-n,s.2.2)
def rH (c:Nat→Nat×Nat):Nat→Nat→BS→List Nat→List Nat
 | 0,_,_,a=>a.reverse
 | n+1,f,inp,a=>
  let s:=rf inp;let p:=c s.1;let b:=s.1>>>p.2
  if p.1=65536 then rH c n f (adv s (p.2+14)) ((b&&&16383)::a)
  else if p.1=65537 then rH c n (f+1) (adv s p.2) (f::a)
  else if p.1=65538 then rH c n f (adv s (p.2+4)) (ae0 (a.headD 0) ((b&&&15)+4) a)
  else if p.1=65539 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::a)
  else if p.1=65540 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::h::a)
  else if p.1=65541 then rH c n f (adv s (p.2+4)) ((f-1-(b&&&15))::a)
  else if p.1=65542 then rH c n f (adv s (p.2+7)) ((f-1-(b&&&127))::a)
  else if p.1=65543 then rH c n f (adv s (p.2+10)) ((f-1-(b&&&1023))::a)
  else if p.1=65544 then rH c n (f+2) (adv s p.2) ((f+1)::f::a)
  else rH c n f (adv s p.2) (p.1::a)
def hints (c:Nat→Nat×Nat) (o f:Nat) (d:List Nat):List Nat:=rH c o f (0,0,d) []
def rSt (ws:List (List Nat)) (w:Nat):Nat→BS→List Nat→List Nat×BS
 | 0,st,a=>(a,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→Nat→List Nat→BS→List (List Nat)
 | 0,_,_,_=>[]
 | n+1,pm,pn,st=>
  let s:=rf st
  let (rm,s1):=if s.1%2=0 then (pm,adv s 1) else ((s.1>>>1)&&&((1<<<nw)-1),adv s (nw+1))
  let s1:=rf s1;let kp:=mW pn s1.1;let s2:=rf (adv s1 pn.length)
  let (nn,s3):=if s2.1%2=0 then (1,adv s2 1) else if (s2.1>>>1)%2=0 then (2,adv s2 2) else if (s2.1>>>2)%2=0 then (0,adv s2 3) else ((s2.1>>>3)&&&15,adv s2 7)
  let p:=rSt ws w nn s3 kp
  gW (mW rs rm) (gW p.1 [])::rSs rs ws w nw n rm p.1 p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n 0 [] (0,0,d)
def u8 (w:Nat):List Nat:=[w&&&0xffffffffffffffff,(w>>>64)&&&0xffffffffffffffff,(w>>>128)&&&0xffffffffffffffff,(w>>>192)&&&0xffffffffffffffff,(w>>>256)&&&0xffffffffffffffff,(w>>>320)&&&0xffffffffffffffff,(w>>>384)&&&0xffffffffffffffff,(w>>>448)&&&0xffffffffffffffff]
def gB:List Nat->List (List Nat) | a::b::r=>(u8 a++u8 b)::gB r | [a]=>[u8 a] | []=>[]
def uCg:Nat->Nat->List (Nat×Nat×Nat)×Nat
 | 0,w=>([],w)
 | n+1,w=>let (gs,w'):=uCg n (w>>>12);((w&&&3,(w>>>2)&&&31,(w>>>7)&&&31)::gs,w')
def uCc:Nat->Nat->List (Nat×List (Nat×Nat×Nat))
 | 0,_=>[]
 | n+1,w=>let (gs,w'):=uCg ((w>>>8)&&&7) (w>>>11);(w&&&255,gs)::uCc n w'
def uC (ws:List Nat):List (Nat×List (Nat×Nat×Nat)):=ws.flatMap fun w=>uCc (w&&&255) (w>>>8)
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0xf0f00000f0f00a0a0a0a0a0a0a0affccffccffccffccffffff00ffffff000000cccc0000cccc0000ffcc0000ffcc00f000f000f000f0fafafafafafafafa,0xf0000000f030f030f030f030f000cc00cc00cc00ccf0f03030f0f03030c0c0c0c0c0c0c0c0fffff0f0fffff0f0ffff00f0ffff00f0fff0fff0fff0fff0,0xfff0ff30fff0ff30aaaafafaaaaafafaffffccccffffccccf0c0f0c0f0c0f0c0cc0ccc0ccc0ccc0c3030303030303030ffc0ffc0ffc0ffc0fff0ff00fff0ff00,0xc0ccccc0c0ccccc3300330033003300c0f0c0f0c0f0c0f0ccfcccfcccfcccfc0f0f00000f0f0000f0f00000f0f00000aafaaafaaafaaafaffffcc00ffffcc00,0xcc00cc00cc00cc000000fafa0000fafaffff0030ffff0030f0f0f000f0f0f000ff00ffccff00ffcc00ff00f000ff00f000fa00fa00fa00faf0f00030f0f00030,0xf0c00000f0c0eaeaeaeaeaeaeaea505050505050505000f0003000f00030cccccc00cccccc0000c000c000c000c0ffffc0c0ffffc0c00000ff000000ff00,0xc8c8c8c8c8c8c8c83333330033333300f000f000f000f000ffff3030ffff3030000030f0000030f00030003000300030ffcc0000ffcc0000aa0aaa0aaa0aaa0a,0xccccc0c0ccccc0c0ff0f0000ff0f0000f0f000f0f0f000f0ff30ff30ff30ff30f0f0fffcf0f0fffc0c0c0c0c0c0c0c0cfa0afa0afa0afa0a000000cc000000cc,0xfafaaaaafafaaaaa00f0ccfc00f0ccfcfcfcfcfcfcfcfcfc00ff000000ff0000aaaa0a0aaaaa0a0af0f0fcfcf0f0fcfcffffaaaaffffaaaa0000c0c00000c0c0,0xfaeafaeafaeafaeafafa0000fafa0000fcccfcccfcccfcccf0f0f030f0f0f030ffff3300ffff33003232323232323232cacacacacacacacacccc0000cccc0000,0xffff30f0ffff30f00404cccc0404ccccfacafacafacafacaffccf0c0ffccf0c0cc0ccccccc0ccccc0000ffc00000ffc0ffffffccffffffcc00ff00cc00ff00cc,0x303000003030aaaaaafaaaaaaafabafabafabafabafa0afa0afa0afa0afafafababafafababaffff00faffff00facc04cc04cc04cc04f0f0c0c0f0f0c0c0,0xff0fff00ff0fff00ff00ffc0ff00ffc0fafafa0afafafa0affcc3300ffcc33005555000055550000fffff0c0fffff0c0ffffc0f0ffffc0f0f000f0c0f000f0c0,0xc0f00000c0f0ffffffc0ffffffc00f0c0f0c0f0c0f0c8a0a8a0a8a0a8a0a303030f0303030f000f0000000f00000cccccc0ccccccc0c00000f0c00000f0c,0xf030f030f030f03032fa32fa32fa32fafffffff0fffffff0ccc0ccc0ccc0ccc0ffffcc0cffffcc0c3333303033333030aaaafaeaaaaafaea0a0afaca0a0afaca,0xffff00c0ffff00c0f0f0f0c0f0f0f0c0ff003300ff003300ccfeccfeccfeccfea0a0f0f0a0a0f0f0f5f5f0f0f5f5f0f0000000c0000000c0ff0cff0cff0cff0c,0xcf0f0000cf0f0000ffccccccffcccccc0a0afafa0a0afafacc3ccc3ccc3ccc3cfa0afacafa0afaca0f000f000f000f000000fff00000fff0c0c0ccccc0c0cccc,0x33330000333300000f0f0f000f0f0f00babababababababafffff000fffff0002a2a2a2a2a2a2a2a3c3c3c3c3c3c3c3c3f003f003f003f00000000fa000000fa,0xff0ff000ff0ff000ffffc8c8ffffc8c8aaaaaa0aaaaaaa0accccccc0ccccccc0fafaaabafafaaabafff0ffc0fff0ffc000f000fc00f000fcfff03330fff03330,0xfffffcf0fffffcf030f0000030f00000fa00fa00fa00fa000f00ff000f00ff00fac8fac8fac8fac8fcfcccfcfcfcccfcffff0032ffff0032ffff5050ffff5050,0xfafa3232fafa3232ff00ccccff00ccccfafa0a0afafa0a0aeeeeaaaaeeeeaaaa0f0f0a0a0f0f0a0af0f0a0a0f0f0a0a0ffccffc0ffccffc0fcfcccccfcfccccc,0xff0cffccff0cffccff000000ff000000cc00cccccc00ccccf0f0c000f0f0c000ccccffccccccffccccccccfcccccccfc00f0c0f000f0c0f000c800c800c800c8,0x30000000303f3f30303f3f3030323232fa323232fa00f0f0f000f0f0f0fff0f0f0fff0f0f0eeeeeeeeeeeeeeee3030f0f03030f0f0ff55ff00ff55ff00,0xcccc00c0cccc00c00000ccfc0000ccfcffccff00ffccff00fafac8c8fafac8c833ff30f033ff30f0f0c0ffccf0c0ffccce0ace0ace0ace0a3232fafa3232fafa,0xf3f00000f3f0000ff0f00f0ff0f00f0333333cc333333ccffaaffaaffaaffaafcfcf0f0fcfcf0f0aaaabafaaaaabafa0000ff0c0000ff0cfafafa00fafafa00,0xf0ff0f00f0ff0f030f0303030f0303000ff003000ff00300a0a0afa0a0a0afac0c0c0f0c0c0c0f00032003200320032fff00030fff000300000fac80000fac8,0xffffff30ffffff30fc0cfc0cfc0cfc0c3f3f3f003f3f3f000a0acaca0a0acacaaaeaaaeaaaeaaaea0f00cf000f00cf000a0a8a8a0a0a8a8a0f0e0a0a0f0e0a0a,0xfafafaaafafafaaaeafaeafaeafaeafaffff00ccffff00ccf000f0f0f000f0f0ffff0c0cffff0c0c0030f0f00030f0f0ccccff00ccccff000f0cffcc0f0cffcc,0xcc00c000cc00c0cf0fcc00cf0fcc000f0f0c000f0f0c00fafa0032fafa0032fff0fffcfff0fffc0000fecc0000feccfcf0fcf0fcf0fcf00ff00ff00ff00ff0,0xffc8ffc8ffc8ffc8000032fa000032fa00ee00ee00ee00eeff00ff30ff00ff30aafaaaaaaafaaaaaaacaaacaaacaaaca0e0e0a0a0e0e0a0a0033003000330030,0xfffcffccfffcffccfefeccccfefecccc0000cc0c0000cc0cff0fcc0cff0fcc0c00f000c000f000c0003000f0003000f0ccffc0f0ccffc0f0ffff3232ffff3232,0x2a0a2a0a2a0a2a0acc00cc0ccc00cc0cccffccfcccffccfcf0fff0f0f0fff0f0fffcf0f0fffcf0f0ffeeaaaaffeeaaaa3f3f00003f3f000000ea00ea00ea00ea,0xaaaacacaaaaacaca0a0aaa8a0a0aaa8af0c00000f0c000000032fafa0032fafacfcccfcccfcccfcc444444444444444400cccccc00cccccccccc00cccccc00cc,0xfccc0000fcccf0003000f00030003f0f00003f0f0000fffff030fffff030fcf0cc00fcf0cc0033cc33cc33cc33ccc0c0ffc0c0c0ffc03a3a3a3a3a3a3a3a,0xff00f000ff00f0000c0c0ccc0c0c0cccff00fff0ff00fff0ffffccc0ffffccc0ffffff0cffffff0c00fc00fc00fc00fcffc0ffccffc0ffcc000c00cc000c00cc,0xfafafa00fafafa0a0a3afa0a0a3afafafaca0afafaca0afafa3a3afafa3a3affc0ff00ffc0ff0033303330333033300ccc0ccc0ccc0ccc0000f0000000f000,0xaca0aca0aca0aca0000c8c80000c8c800ff00c000ff00c0faaafaeafaaafaeaaafaaabaaafaaabaf0f00f3cf0f00f3c0aea0aea0aea0aeafafacacafafacaca,0xf000fcccf000fcccccfc00f0ccfc00f03333cccc3333cccc3f0f33003f0f3300f3f03300f3f03300f0f03000f0f03000c8fac8fac8fac8fac0f00000c0f00000,0x3330330033303300ccc0cc00ccc0cc00f3003300f300330000c0cccc00c0cccc0fff00f00fff00f000c000f000c000f033f300f033f300f0fafa00fafafa00fa,0xf000f0c0f000f0c0a2a0a2a0a2a0a2aaaaa8a0aaaaa8a0a0000fcfc0000fcfcfcfc3030fcfc3030ffc00000ffc00000ffff3f00ffff3f00c0c0f0c0c0c0f0c0,0xf3f3f0f0f3f3f0f033ff000033ff0000ccccfcccccccfcccfcfcfcccfcfcfccc88c888c888c888c83333003033330030fafaeaeafafaeaeaaaaaeafaaaaaeafa,0x5500550055005500aaaaeeeeaaaaeeeecfc0cfc0cfc0cfc0faaafaaafaaafaaa00a000f000a000f08888cccc8888ccccddccddccddccddccc0c0f0f0c0c0f0f0,0xf0fffc00f0fffc0504ffcc0504ffccc0f00030c0f00030370437043704370400ff00c800ff00c8cc36cc36cc36cc36332233223322332200aa00aa00aa00aa,0xcfcccfc0cfcccfcf0f0ccfcf0f0ccfcf0f0ff30f0f0ff3000f0303000f03030c0f0ccfcc0f0ccfcfafa3a0afafa3a0af0f0f0fcf0f0f0fcfafa0a3afafa0a3a,0xf0f30f00f0f30f0cf0f30f0cf0f30f0aa8afacaaa8afacaeacaeacaeacaeaca10f010f010f010f0cececacacececacaccf0ccfcccf0ccfcfa0afafafa0afafa,0xc8fa0000c8faffffc8faffffc8fafffffac8fffffac80000ffc80000ffc8ffffffc8ffffffc88a8a8a0a8a8a8a0abababafabababafaaa0afafaaa0afafa,0xcfcfcf00cfcfcf0000ca00ca00ca00caffcaffcaffcaffcaf3c0f3c0f3c0f3c03f0c3f0c3f0c3f0c00faccfe00faccfefa00fac8fa00fac800fa003200fa0032,0xffcf0000ffcf0000feccfeccfeccfeccf0f000c0f0f000c0fa32fa32fa32fa323300ffcc3300ffccfafac800fafac800ff32ff32ff32ff32c8f8c8f8c8f8c8f8,0x20a030f020a030f07070303070703030cecece0acecece0a0c0ccc0c0c0ccc0cc0c000c0c0c000c0ff04ffccff04ffccfffaff00fffaff00ccfcccccccfccccc,0xf3c00000f3c000003f0c00003f0cff3ff030ff3ff030003f0000003f00000fc00fc00fc00fc0ff3fff00ff3fff00ea00ea00ea00ea0075f530f075f530f0,0xffff0f0cffff0f0caaaa0a2aaaaa0a2a22aa32fa22aa32fa0000bafa0000bafabafaaaaabafaaaaa8a8acaca8a8acaca8aca8aca8aca8acaffcff0c0ffcff0c0,0xfc0cfcccfc0cfccc00aa00ee00aa00eeeeeeeeaaeeeeeeaafff0ccc0fff0ccc0333300f0333300f00000f0300000f030ff00ff0cff00ff0cffcc0f0cffcc0f0c,0xffccff0cffccff0caaaa0afaaaaa0afaff33ff30ff33ff30ffccfcccffccfcccf0fff000f0fff000ffffccfcffffccfcaa2aaa2aaa2aaa2ad0c0d0c0d0c0d0c0,0xff33ff00ff33ff00f3f0f3f0f3f0f3f0ff44ff44ff44ff44ee0eee0eee0eee0e000000ee000000ee00e000e000e000e00a0a0aaa0a0a0aaa0f0f0ff00f0f0ff0,0xffaaaaaaffaaaaaacfcfc0c0cfcfc0c0f3f3c0c0f3f3c0c055f500f055f500f0ccffccccccffccccf0f0fff0f0f0fff0cfcfcccccfcfccccc0ccc0ccc0ccc0cc,0x33333330333333300f00cfcc0f00cfcc0000554400005544aaaaffeeaaaaffeeffffeeaaffffeeaa10501050105010508a8a8a8a8a8a8a8a000000fc000000fc,0xff0f3202ff0f32020f0f00020f0f0002fafafacafafafacaaaa0aaa0aaa0aaa0f050f050f050f05088888888888888880f0f0c0c0f0f0c0cf0c0c0c0f0c0c0c0,0xa00ca000a00caff0affcaff0affcafacafa0afacafa0a0a0acafa0a0acafa3a0afafa3a0afafafeface0afeface0a020a32fa020a32faca0afafaca0afafa,0x3afa0a0a3afa0a0af0f0fefcf0f0fefc323a32fa323a32fa04f4ccfc04f4ccfcfafafa3afafafa3a0afa0a3a0afa0a3afaf0fa30faf0fa300afacafa0afacafa,0xfafa8a0afafa8a0abafa0a0abafa0a0a0a0abafa0a0abafa333333c0333333c0003fffc0003fffc0cecace0acecace0affcefacaffcefacafaca0a0afaca0a0a,0xf3ff0c00f3ff0c0cc33cc30cc33cc30030f30f0030f30f00f0f3cf00f0f3cf0bafa8a0abafa8a0a8a0abafa8a0abafacf0ff0f0cf0ff0f08a0afafa8a0afafa,0xafa8afa0afa8afa0afa8aba0afa8aba3f0fc0f03f0fc0f02a0afafa2a0afafaaaaa0acaaaaa0acaaaaafacaaaaafaca0f0cf0c00f0cf0c00f0ff0c00f0ff0c0,0xaa8aaacaaa8aaacaaaaaaaeaaaaaaaeaeeceaacaeeceaacaccfccc3cccfccc3caa0aaacaaa0aaaca0ff00f3c0ff00f3cfafaba3afafaba3a0ff0cf300ff0cf30,0xffff00c8ffff00c80000caca0000cacaffffcacaffffcacafac0fac0fac0fac0cc33cc3ccc33cc3ccccccc3ccccccc3caaaaaacaaaaaaaca3333cc3c3333cc3c,0xfefacc00fefacc0032fa000032fa000032f232f232f232f200ff003200ff0032c8c8ffc8c8c8ffc83737370037373700f8c8f8c8f8c8f8c8ff00ffc8ff00ffc8,0xfffaffc8fffaffc8ff05cc04ff05cc0400fa00c800fa00c8fbfa3300fbfa3300fafa3200fafa3200fafa00c8fafa00c8fafafac8fafafac8fffefafafffefafa,0xccfe0000ccfefafa00f0fafa00f0fffffa0afffffa0a00000afa00000afaffff0afaffff0afac404c404c404c40408c808c808c808c8fa00feccfa00fecc,0x5050ffdc5050ffdcffffdc50ffffdc50cecacecacecacecac8c8fac8c8c8fac8c8c8c8fac8c8c8fa0505ff000505ff00fb003300fb003300ffffcc04ffffcc04,0x70003000700030ff70ff30ff70ff303f0f3b0a3f0f3b0af0c0f5c4f0c0f5c4cf0fce0acf0fce0acf0f8a0acf0f8a0a30f020a030f020a00000af8c0000af8c,0xffd5ffc0ffd5ffc080a0c0f080a0c0f0a080f0c0a080f0c0c4f5c0f0c4f5c0f0f5c4f0c0f5c4f0c031f530f031f530f088f8ccfc88f8ccfcf080f0c0f080f0c0,0xffeaaaaaffeaaaaaffcfffc0ffcfffc0003f0030003f00300f00ffc00f00ffc0d5f5c0f0d5f5c0f0f5d5f0c0f5d5f0c05070003050700030aa80ffc0aa80ffc0,0x3c0c3c0c3c0c3c0cc0c0ffccc0c0ffccffff3f0cffff3f0c003c003c003c003cff3cff3cff3cff3c00003c3c00003c3cffff3c3cffff3c3cfffff3c0fffff3c0,0xfc0c0000fc0cfffffc0cfffffc0c00fc003000fc0030fffcff30fffcff30f3f3f3c0f3f3f3c0ff3fff30ff3fff303f3f00303f3f00300c3c0c3c0c3c0c3c,0xffff1050ffff1050bafa0000bafa0000ff3f3030ff3f3030fc3cfc3cfc3cfc3c0f0f30300f0f30300f3f00300f3f00300c0cffcc0c0cffccfcfcfc0cfcfcfc0c,0xfcccf0c0fcccf0c0eeaace0aeeaace0accffccf0ccffccf0fafaeaaafafaeaaaa0a0b0f0a0a0b0f0f5f5f4f0f5f5f4f00f0f0e0a0f0f0e0af0f0e0a0f0f0e0a0,0xffeefaeaffeefaeaf0f0ffccf0f0ffccf0fff0c0f0fff0c0faeaaaaafaeaaaaaf0e0f0e0f0e0f0e00030c0f00030c0f0f0c0fcccf0c0fccc3000f0c03000f0c0,0xa0a0f0e0a0a0f0e0fafafaeafafafaeaaabafafaaabafafaf0ccf0c0f0ccf0c0f0c0f0ccf0c0f0cc0f0c0fcc0f0c0fcc0f0fffcc0f0fffcc00220a2a00220a2a,0xccfcc0f0ccfcc0f0aaaa2a0aaaaa2a0aeafaaaaaeafaaaaa0a0a0a8a0a0a0a8afafafabafafafabaf0f0a0b0f0f0a0b0f0f0f5f4f0f0f5f40a0a0f0e0a0a0f0e,0xccfc0030ccfc0030ff00f0c0ff00f0c00aaa0a2a0aaa0a2a0f00cfc00f00cfc0aa0aaa8aaa0aaa8af000fc0cf000fc0c303000f0303000f0c0c03030c0c03030,0xcc0cccfccc0cccfcff3f0030ff3f0030333033f0333033f00aaa0afa0aaa0afac00cc00cc00cc00c0cc00cc00cc00cc00c0cfccc0c0cfcccf0f0fcccf0f0fccc,0xccccffc0ccccffc00f000fcc0f000fccccfcccf0ccfcccf0aafa0afaaafa0afaaa0afa0aaa0afa0aff0000f0ff0000f00f0f00f00f0f00f00c0cccfc0c0cccfc,0xf0f0f0ccf0f0f0cc0f0f0fcc0f0f0fccccccccf0ccccccf0333333f0333333f0aaaafa0aaaaafa0accccf0c0ccccf0c0ccccc0f0ccccc0f0333330f0333330f0,0x32320000323237003700370037000000ff440000ff44f040f040f040f040eeeeee00eeeeee00ff0eff0eff0eff0eeaeafaeaeaeafaeaeaeaeafaeaeaeafa,0xc0d0c0d0c0d0c0d0ffffcc88ffffcc883070307030703070ff8cff8cff8cff8cff0a0a0aff0a0a0acece0a0acece0a0afffffa00fffffa0004cc04cc04cc04cc,0xff88ffccff88ffccd0d0c0c0d0d0c0c0ff0fff0aff0fff0affccff88ffccff885500ddcc5500ddccd5c0d5c0d5c0d5c00000ddcc0000ddccffff3322ffff3322,0x7755330077553300aa88ffccaa88ffccdd55cc00dd55cc007575303075753030d5d5c0c0d5d5c0c0f050f000f050f000008800cc008800cc00f500f000f500f0,0xff00fc00ff00fc0000fffc0000fffcc0ffc0c0c0ffc0c0ffc0c0c0ffc0c0c000003f0000003f005540554055405540ffeaffeaffeaffeaf555f000f555f000,0x5555440055554400020a020a020a020afefafefafefafefa0e0a0e0a0e0a0e0a30ff303030ff30300c0cff0c0c0cff0cf3f3f300f3f3f300fcfcfc00fcfcfc00,0xfcccf000fcccf000f0c0f000f0c0f00000fc00f000fc00f0fffff3f0fffff3f0ffffbbaaffffbbaa4050405040504050ff33f030ff33f0305040504050405040,0x2232223222322232ffff3330ffff333000000ccc00000ccc00f300f000f300f05500554455005544ffaaffeeffaaffeeff0fff0cff0fff0c0a0a2a2a0a0a2a2a,0xf0a0a0a0f0a0a0a00c000cc00c000ccffcfffccffcfffcccccc0ccccccc0ccc00cc0ccc00cc0ccc0000cfcc0000cfccaabaaabaaabaaabacc8ccc8ccc8ccc8c,0x888888cc888888cccccccc88cccccc8800c0c0c000c0c0c0aa0a0a0aaa0a0a0aaafafafaaafafafaccc0c0c0ccc0c0c0000a0a0a000a0a0afffafafafffafafa,0xf4f4f4f4f4f4f4f40000eeee0000eeee0e0e0e0e0e0e0e0ee0e0e0e0e0e0e0e0c0f0c0c0c0f0c0c00a0aaa0a0a0aaa0afafaaafafafaaafac0c0c0ccc0c0c0cc,0xf0a0f0a0f0a0f0af0a0f0a0f0a0f0a0cc88cc88cc88cc88ff50ff50ff50ff508c8c8c8c8c8c8c8cdcdcdcdcdcdcdcdcffff4444ffff4444b0b0b0b0b0b0b0b0,0xff00aa00ff00aa3333222233332222cccc8888cccc8888ffff5500ffff5500a0f0a0f0a0f0a0f0f5f0f5f0f5f0f5f088cc88cc88cc88cc0000ffaa0000ffaa,0xeeaaeeaaeeaaeeaacfcf0000cfcf000000000c0c00000c0cf300f300f300f300000c000c000c000cfffffcfcfffffcfcfffcfffcfffcfffcddddccccddddcccc,0x5555550055555500ffffffaaffffffaacccc0c0ccccc0c0cccccfcfcccccfcfcffff0f00ffff0f000050005000500050f0fcf0fcf0fcf0fc]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 3 4 5 15 s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 10
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [31]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 3:=lowSearch s0_B s0_l_2 (by decide+kernel)

def s1_T:Nat:=0x248024802480248
def s1_R:List Nat:=[0,1,2,3]
def s1_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xcc00cc00cc00cc,3,[0,2],false):=mkSlice (w:=2) s1_B s0_B s0_L (by decide+kernel)
theorem s1_s_1:SliceProp true s1_R s1_T (0xa0a0a0a0a0a0a0a,3,[1,3],false):=mkSlice (w:=1) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xcc00cc00cc00cc,3,[0,2],false),(0xa0a0a0a0a0a0a0a,3,[1,3],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s1_s_0
 · exact s1_s_1
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[3,6,9],[0,1,2,4,5,7,8,10,11,12,13,14,15])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[8,64,0x200]
def s1_QM:List Nat:=[1,2,4,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 2 0x1fff 0x2000 0x4002001 0x7fffffffff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65539,3)) else (bif bt v 2 then (65538,3) else (65537,3))) else (0,1))
def s1s:=Packed.states g_in4 g_bank 10
def s1h:=Packed.hints s1_code
def s1_d_5:=s1s 4 [0x101d02a10e15f]
theorem s1_l_5:LevelN true s1_T 5 s1_d_5:=levelStep_fast (nx:=[]) (s1h 3 5 [0x3fa]) s1_cfg (LevelN_nil true s1_T 4) rfl (by decide+kernel)
def s1_x_5:=toC256 s1_d_5
def s1_d_6:=s1s 1 [0x7f]
theorem s1_l_6:LevelN true s1_T 6 s1_d_6:=levelStep_fast (nx:=s1_x_5) (s1h 8 5 [0x38b1]) s1_cfg s1_l_5 rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 7:=lowSearch s1_B s1_l_6 (by decide+kernel)

def s2_T:Nat:=0x606060606060606
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2],[0,3,4,5,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4]
def s2_QM:List Nat:=[1,8,16,32,64,0x80]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 63 64 65 0xfff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 10
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [63]
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 4:=lowSearch s2_B s2_l_3 (by decide+kernel)

def s3_T:Nat:=0x9898989898989898
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[3,4,7],[0,1,2,5,6])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[8,16,0x80]
def s3_QM:List Nat:=[1,2,4,32,64]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 31 32 0x421 0x7fff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 10
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [63]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 4:=lowSearch s3_B s3_l_3 (by decide+kernel)

def s4_T:Nat:=0xacacacacacacacac
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[2,3,5,7],[0,1,4,6])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,0x80]
def s4_QM:List Nat:=[1,2,16,64]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 15 16 0x1111 0xffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 10
def s4h:=Packed.hints s4_code
def s4_d_2:=s4s 1 [63]
theorem s4_l_2:LevelN true s4_T 2 s4_d_2:=levelStep_fast (nx:=[]) (s4h 0 3 [0]) s4_cfg (LevelN_nil true s4_T 1) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 3:=lowSearch s4_B s4_l_2 (by decide+kernel)

def s5_T:Nat:=0xead8ead8ead8ead8
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x3030303030303030,3,[0,3],true):=mkSlice (w:=4) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_1:SliceProp true s5_R s5_T (0xff00ff00ff00ff,3,[1,2,0],false):=mkSlice (w:=0) s5_B s4_B s4_L (by decide+kernel)
theorem s5_s_2:SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f0,4,[0,3,1],true):=mkSlice (w:=4) s5_B s2_B s2_L (by decide+kernel)
theorem s5_s_3:SliceProp true s5_R s5_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s5_B s3_B s3_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x3030303030303030,3,[0,3],true),(0xff00ff00ff00ff,3,[1,2,0],false),(0xf0f0f0f0f0f0f0f0,4,[0,3,1],true),(0x3333333333333333,4,[0,3,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s5_s_0
 · exact s5_s_1
 · exact s5_s_2
 · exact s5_s_3
def s5_C:=uC [0x60080080004]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s5_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 4 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65537,2)) else (0,1))
def s5s:=Packed.states g_in4 g_bank 10
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 2 [0x3872ea8db]
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=[]) (s5h 0 7 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl (by decide+kernel)
def s5_x_3:=toC256 s5_d_3
def s5_d_4:=s5s 3 [0xa841893f697]
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nx:=s5_x_3) (s5h 1 7 [3]) s5_cfg s5_l_3 rfl (by decide+kernel)
def s5_x_4:=toC256 s5_d_4
def s5_d_5:=s5s 1 [0x7f]
theorem s5_l_5:LevelN true s5_T 5 s5_d_5:=levelStep_fast (nx:=s5_x_4) (s5h 4 7 [25]) s5_cfg s5_l_4 rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 6:=lowSearch s5_B s5_l_5 (by decide+kernel)

def s6_T:Nat:=0x2828282828282828
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[3,5],[0,1,2,4,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[8,32]
def s6_QM:List Nat:=[1,2,4,16,64,0x80]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 63 64 65 0xfff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 10
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [63]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=[]) (s6h 0 4 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 4:=lowSearch s6_B s6_l_3 (by decide+kernel)

def s7_T:Nat:=0x3e3e3e3e3e3e3e3e
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[1,2,3,4,5],[0,6,7])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,4,8,16,32]
def s7_QM:List Nat:=[1,64,0x80]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 7 8 0x1249 0x7fff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 10
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [63]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 4:=lowSearch s7_B s7_l_3 (by decide+kernel)

def s8_T:Nat:=0xaec0aec0aec0aec
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s8_B s6_B s6_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s8_B s4_B s4_L (by decide+kernel)
theorem s8_s_3:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s8_B s7_B s7_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
 · exact s8_s_3
def s8_C:=uC [0x60080080004]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[4,8,32,64,0x80,0x200,0x800]
def s8_QM:List Nat:=[1,2,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 4 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s8s:=Packed.states g_in4 g_bank 10
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 2 [0x20736e25d]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 7 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
def s8_x_3:=toC256 s8_d_3
def s8_d_4:=s8s 3 [0x414103e29b]
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nx:=s8_x_3) (s8h 1 7 [0]) s8_cfg s8_l_3 rfl (by decide+kernel)
def s8_x_4:=toC256 s8_d_4
def s8_d_5:=s8s 1 [0x7f]
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nx:=s8_x_4) (s8h 3 7 [0x6d]) s8_cfg s8_l_4 rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 6:=lowSearch s8_B s8_l_5 (by decide+kernel)

def s9_T:Nat:=0xee20ee20ee20ee2
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s9_B s4_B s4_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0xff00ff00ff00ff,3,[2,0,1],false):=mkSlice (w:=0) s9_B s4_B s4_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0xff00ff00ff00ff,3,[2,0,1],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[1,5,6,7,9,10,11],[0,2,3,4,8,12,13,14,15])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800]
def s9_QM:List Nat:=[1,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 3 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (0,1))
def s9s:=Packed.states g_in4 g_bank 10
def s9h:=Packed.hints s9_code
def s9_d_4:=s9s 1 [0x41f]
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nx:=[]) (s9h 1 6 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl (by decide+kernel)
def s9_x_4:=toC256 s9_d_4
def s9_d_5:=s9s 1 [0x7f]
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nx:=s9_x_4) (s9h 3 6 [0xba]) s9_cfg s9_l_4 rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 6:=lowSearch s9_B s9_l_5 (by decide+kernel)

def s10_T:Nat:=0x2ca02ca02ca02ca
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s10_B s4_B s4_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff00ff00ff00ff,3,[1,0,2],false):=mkSlice (w:=0) s10_B s4_B s4_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,64,0x80,0x200]
def s10_QM:List Nat:=[1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s10s:=Packed.states g_in4 g_bank 10
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 2 [0x1a1e31d]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 5 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
def s10_x_3:=toC256 s10_d_3
def s10_d_4:=s10s 1 [0x7f]
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nx:=s10_x_3) (s10h 3 5 [22]) s10_cfg s10_l_3 rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 5:=lowSearch s10_B s10_l_4 (by decide+kernel)

def s11_T:Nat:=0xe32ca000e32ca
def s11_R:List Nat:=[0,1,2,3,4]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11),(4,2,18)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x505000005050,3,[1,3],false):=mkSlice (w:=4) s11_B s0_B s0_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0x44004400440044,3,[2,4],false):=mkSlice (w:=2) s11_B s0_B s0_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0xcc00cc00cc00cc,4,[0,2,4],false):=mkSlice (w:=2) s11_B s7_B s7_L (by decide+kernel)
theorem s11_s_3:SliceProp true s11_R s11_T (0xa0a00000a0a0,3,[1,3],false):=mkSlice (w:=5) s11_B s0_B s0_L (by decide+kernel)
theorem s11_s_4:SliceProp true s11_R s11_T (0x3333333333333333,5,[0,3,2,4],false):=mkSlice (w:=0) s11_B s10_B s10_L (by decide+kernel)
theorem s11_s_5:SliceProp true s11_R s11_T (0x2222222222222222,3,[4,2,3],true):=mkSlice (w:=1) s11_B s4_B s4_L (by decide+kernel)
theorem s11_s_6:SliceProp true s11_R s11_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_7:SliceProp true s11_R s11_T (0xff000000ff,3,[1,0,2],false):=mkSlice (w:=0) s11_B s4_B s4_L (by decide+kernel)
theorem s11_s_8:SliceProp true s11_R s11_T (0x333300003333,3,[3,0,2],false):=mkSlice (w:=0) s11_B s4_B s4_L (by decide+kernel)
theorem s11_s_9:SliceProp true s11_R s11_T (0xff00ff00ff00ff,6,[1,0,4,2],false):=mkSlice (w:=0) s11_B s8_B s8_L (by decide+kernel)
theorem s11_s_10:SliceProp true s11_R s11_T (0xffff0000ffff,6,[0,2,1,3],false):=mkSlice (w:=0) s11_B s9_B s9_L (by decide+kernel)
theorem s11_s_11:SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,6,[3,4,2,1],true):=mkSlice (w:=1) s11_B s5_B s5_L (by decide+kernel)
theorem s11_s_12:SliceProp true s11_R s11_T (0xaaaa0000aaaa,4,[1,3,2],true):=mkSlice (w:=1) s11_B s3_B s3_L (by decide+kernel)
theorem s11_s_13:SliceProp true s11_R s11_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s11_B s1_B s1_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x505000005050,3,[1,3],false),(0x44004400440044,3,[2,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xa0a00000a0a0,3,[1,3],false),(0x3333333333333333,5,[0,3,2,4],false),(0x2222222222222222,3,[4,2,3],true),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xff000000ff,3,[1,0,2],false),(0x333300003333,3,[3,0,2],false),(0xff00ff00ff00ff,6,[1,0,4,2],false),(0xffff0000ffff,6,[0,2,1,3],false),(0xaaaaaaaaaaaaaaaa,6,[3,4,2,1],true),(0xaaaa0000aaaa,4,[1,3,2],true),(0x5555555555555555,7,[1,2,3,4],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
 · exact s11_s_3
 · exact s11_s_4
 · exact s11_s_5
 · exact s11_s_6
 · exact s11_s_7
 · exact s11_s_8
 · exact s11_s_9
 · exact s11_s_10
 · exact s11_s_11
 · exact s11_s_12
 · exact s11_s_13
def s11_C:=uC [0x2031282444c609058c110b09118b41230c410248605058c490d18221a100434408820c090b10621a20642c068c59091892123124280600b0120286148480800e01802804006008008001f]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[1,3,6,7,9,12,13,17,18,19],[0,2,4,5,8,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,8,64,0x80,0x200,0x1000,0x2000,0x20000,0x40000,0x80000]
def s11_QM:List Nat:=[1,4,16,32,0x100,0x400,0x800,0x4000,0x8000,0x10000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s11_C16:=toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 31 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (1472,11) else (1442,11)) else (bif bt v 10 then (1440,11) else (1173,11))) else (bif bt v 9 then (bif bt v 10 then (1026,11) else (1021,11)) else (bif bt v 10 then (999,11) else (993,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (974,11) else (436,11)) else (bif bt v 10 then (430,11) else (370,11))) else (bif bt v 9 then (bif bt v 10 then (345,11) else (329,11)) else (bif bt v 10 then (299,11) else (223,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (165,11) else (124,11)) else (bif bt v 10 then (122,11) else (44,11))) else (bif bt v 9 then (1740,10) else (1441,10))) else (bif bt v 8 then (bif bt v 9 then (551,10) else (269,10)) else (bif bt v 9 then (111,10) else (105,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (102,10) else (96,10)) else (bif bt v 9 then (85,10) else (43,10))) else (bif bt v 8 then (bif bt v 9 then (38,10) else (32,10)) else (bif bt v 9 then (31,10) else (27,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (26,10) else (25,10)) else (1022,9)) else (bif bt v 8 then (971,9) else (950,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (45,9) else (30,9)) else (bif bt v 8 then (29,9) else (28,9))) else (bif bt v 7 then (bif bt v 8 then (23,9) else (22,9)) else (bif bt v 8 then (21,9) else (16,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (5,9) else (4,9)) else (24,8)) else (bif bt v 7 then (20,8) else (19,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (18,8) else (17,8)) else (bif bt v 7 then (15,8) else (14,8))) else (bif bt v 6 then (bif bt v 7 then (13,8) else (9,8)) else (bif bt v 7 then (6,8) else (3,8)))) else (bif bt v 5 then (bif bt v 6 then (65540,7) else (12,7)) else (bif bt v 6 then (11,7) else (10,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65539,6) else (65538,6)) else (bif bt v 5 then (8,6) else (7,6))) else (bif bt v 4 then (65544,5) else (65543,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (65541,5)) else (65537,4)) else (bif bt v 3 then (2,4) else (1,4)))) else (bif bt v 1 then (65536,2) else (0,2)))
def s11s:=Packed.states g_in5 g_bank 10
def s11h:=Packed.hints s11_code
abbrev s11L3:=LevelN true s11_T 3
theorem s11g3 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 2 31 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s11_PM s11_QM s11_C16 [] Wp hs=true):s11L3 Wp:=levelStep_fast (nx:=[]) hs s11_cfg (LevelN_nil true s11_T 2) rfl h
def s11d3_0:=s11s 32 [0x4a00e0455a6488002127c8532c7e154838a7463b1a116aa2801f2b0ae329077c8c4928a01c2a11c2915700682f870b08ae26a0022701ec955ca57c38518ae26a00f90b61c282a02b043f01145ad28459b4413043f01192d08461335c00f82a071689652e007c1500ab65]
set_option maxHeartbeats 0 in
theorem s11l3_0:s11L3 s11d3_0:=s11g3 (s11h 0 34 [0]) (by decide+kernel)
def s11d3_1:=s11s 17 [0x90b75071b1629709f087c14c78e14551b8ab44ab801c53e04900cb3e0a41c56a626351514ec15ac8a03149727c7c2262d90933166b0480054a7e1]
set_option maxHeartbeats 0 in
theorem s11l3_1:s11L3 s11d3_1:=s11g3 (s11h 0 34 [0]) (by decide+kernel)
def s11_d_3:=(s11d3_0++s11d3_1)
theorem s11_l_3:s11L3 s11_d_3:=(LA s11l3_0 s11l3_1)
def s11_x_3:=toC256 s11_d_3
abbrev s11L4:=LevelN true s11_T 4
theorem s11g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 3 31 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s11_PM s11_QM s11_C16 s11_x_3 Wp hs=true):s11L4 Wp:=levelStep_fast (nx:=s11_x_3) hs s11_cfg s11_l_3 rfl h
def s11d4_0:=s11s 32 [0xe3d3571aa267018aaa908c65538260b7b172906464b00d2802aad8855b446a33d88072f80098127219085b4b54024d21f019a01a547209161172402d7d2a54cd007008fd08b91b5100047c9446cc40b53085d700087c1fb19157]
set_option maxHeartbeats 0 in
theorem s11l4_0:s11L4 s11d4_0:=s11g4 (s11h 3 34 [0x4c5b3]) (by decide+kernel)
def s11d4_1:=s11s 32 [0x4113148004c7cc22904a8ab4331911ac24229988c908c32b85063f21192b89808c5570a64a21422aa0155a6a5c42275ca8f51d9305d47a3d2968ec462000a6b02168ec44403b55ae4c7a8ed1c8a14b4d5000594e10b5aa3b07a4059895849e1]
set_option maxHeartbeats 0 in
theorem s11l4_1:s11L4 s11d4_1:=s11g4 (s11h 6 38 [0x6a83575f5]) (by decide+kernel)
def s11d4_2:=s11s 32 [0x3e61350100fb11c21ebd9570a70b019d8229880403e2a8251d015821f19145ad1c8ad60b3089640406c7c54a5a3a80031a42d1d00f821f32ac43db0c55ec5413a29999326c38ea54804e07e14c99351011c145566610011c2937848ca405001669e1]
set_option maxHeartbeats 0 in
theorem s11l4_2:s11L4 s11d4_2:=s11g4 (s11h 20 41 [0x4cdfebe6f934dabaf9b436ebfaff6a28354]) (by decide+kernel)
def s11d4_3:=s11s 32 [0xadd05c515aa3974d50006948596a01d3e3ec55a87a2358484d331403bd5289962b362b009cb8f8af555d01a28050e152af9c26b01c8ae00c68e1274918450e4b0c898076807c55588443a4e58ba02ca01200e175]
set_option maxHeartbeats 0 in
theorem s11l4_3:s11L4 s11d4_3:=s11g4 (s11h 17 46 [0x35fd7c1a2d36a8b4dab306ae341bef37f3]) (by decide+kernel)
def s11d4_4:=s11s 32 [0x21309d99700b07c94c3a1439f473a9ad862e7cac492aa01c3622e53513600c1f6241c3d5c0011f12a3f32a434339129a6185680670a3ed4ba3303ed91891b2529aae585530a17424941289442a2002b2f017369a922e208f8a88d2d5700787d2b990f403a15a7f1]
set_option maxHeartbeats 0 in
theorem s11l4_4:s11L4 s11d4_4:=s11g4 (s11h 13 38 [0x1d401cc6d00e200d600de00da00d600da00d6d7d4]) (by decide+kernel)
def s11d4_5:=s11s 32 [0xab048ca40038a89c84658240057a8d47ccc519f8e031f4892554026b07cc4838246b314004e88d3e2ae9c121a921014032702c68530f8d74a3d16a53d1d5765aec6c45aaaa007cb62904c235f8c95615500441cb514ec716158ca00ca907308d683042e59403a375]
set_option maxHeartbeats 0 in
theorem s11l4_5:s11L4 s11d4_5:=s11g4 (s11h 19 59 [0x13868345aa4d36a341a6baa8d06ab34c74da8d5]) (by decide+kernel)
def s11d4_6:=s11s 32 [0x29d82b413312427791f0553025a32802abf106a8ea2ad3023e0e053b0424130afdf258a000e1485b1500f811f512432d0ea0695f025624b9343e15940199156991ca0595c3e6c484939d9c1a0a30158fc844394b5935166655c8499c27051f2545c26c8b4328800049c5]
set_option maxHeartbeats 0 in
theorem s11l4_6:s11L4 s11d4_6:=s11g4 (s11h 27 65 [0x141aaad49d66bb41a2d068b666d46ab65a0d37d4cf41a2d98345a4d5]) (by decide+kernel)
def s11d4_7:=s11s 32 [0x1b0e655017345b4a40c3e2a32fd235133b1b13169c95362e15acc4998b366552a73018eb4e2a4a9200e14659e60aab0cba80099695d58da806bb257c54d7100b0d05ac1235b0a00ea4569f18fc196c2a0056b512432d831a01858295490014e093847e1e509721aa7d5]
set_option maxHeartbeats 0 in
theorem s11l4_7:s11L4 s11d4_7:=s11g4 (s11h 14 72 [0x8f61b2da6a83664d068b41aa4d5]) (by decide+kernel)
def s11d4_8:=s11s 32 [0x7eb06b8c59503b545a305f2b19031953322e923030f8aac5788e570461bdaf285d460e3e55d987a818d7c114c98f1978f8a8e14d51b8c695d8a8418f215682d1aa059543e662daf3073473072f331588a60814690f1998f8aa3d475e5aa038a95b0ccc7d5]
set_option maxHeartbeats 0 in
theorem s11l4_8:s11L4 s11d4_8:=s11g4 (s11h 10 44 [0x86806f6be018402740274026c026d4d5]) (by decide+kernel)
def s11d4_9:=s11s 32 [0xb3d1e19c4bacd0fbc14d500d9695df9c46a365b663e2aef535402ed6538eed3533a2b924090f875963d1c69d5c8f24e8b13a811ef8b72847a3b58cda2bf0b011f4aee476b25327248c25ddb83eb1827c13254d81a948636a2b8b1cf89575a087c7]
set_option maxHeartbeats 0 in
theorem s11l4_9:s11L4 s11d4_9:=s11g4 (s11h 2 38 [0x6d5]) (by decide+kernel)
def s11d4_10:=s11s 32 [0xc4d5506851ac067608aa89f808d471b160262a999043e3264c68a171c6cad652c82c087c54a19342e413043e16324d6b89e113aa0e9a6af3622ade583ec094c43e2de483e745873d83954c3f443e16b34e21721e36731f1578e8f14ea70cfa5d679f]
set_option maxHeartbeats 0 in
theorem s11l4_10:s11L4 s11d4_10:=s11g4 (s11h 4 38 [0x9f1beb3]) (by decide+kernel)
def s11d4_11:=s11s 32 [0x73c4347c2c909942ef984d54b5cc6be41ac649cb1731af984d493a995c10689f0ed7d22a2ebaf307ecc8038c21f155c4d5569146e6851d5c3983c06765810f957aa3d80b102a4d0a3528b821f0ef4c1f5c36c21f078038d6af443cf07d728087c7]
set_option maxHeartbeats 0 in
theorem s11l4_11:s11L4 s11d4_11:=s11g4 (s11h 9 79 [0x3dd41dd7f5f06afbc1b3]) (by decide+kernel)
def s11d4_12:=s11s 32 [0x918707c4df18246b814499570c9589230694f83ac4493613514e5b9491d1dd8ab589a94a0c3ba79230a3ae70ab7c217be54c91a3655ef96a48c32b289d5c2dc11f4af747a2dca9a355828411f25186612ef6c3e809e30df236e9ecad5ebbd]
set_option maxHeartbeats 0 in
theorem s11l4_12:s11L4 s11d4_12:=s11g4 (s11h 6 82 [0xbf4e741a77a0d5]) (by decide+kernel)
def s11d4_13:=s11s 32 [0x2d55205a635cf81d960cd5808fa57ea76fccf5f88772095a552429cce9f13596096afbc3d1c609957da8eac04ca8d34d8bd29475d1d446b21269d72fac3d5a2092252301f0aca64aca63aa8212c93931695ca4ca59021295ac11ab57d276f9cf5f2b7]
set_option maxHeartbeats 0 in
theorem s11l4_13:s11L4 s11d4_13:=s11g4 (s11h 3 63 [0x11201065]) (by decide+kernel)
def s11d4_14:=s11s 5 [0x2318b4564a4294843aaa6107ad5fbbb]
set_option maxHeartbeats 0 in
theorem s11l4_14:s11L4 s11d4_14:=s11g4 (s11h 0 34 [0]) (by decide+kernel)
def s11_d_4:=(((s11d4_0++(s11d4_1++s11d4_2))++((s11d4_3++s11d4_4)++(s11d4_5++s11d4_6)))++(((s11d4_7++s11d4_8)++(s11d4_9++s11d4_10))++((s11d4_11++s11d4_12)++(s11d4_13++s11d4_14))))
theorem s11_l_4:s11L4 s11_d_4:=(LA (LA (LA s11l4_0 (LA s11l4_1 s11l4_2)) (LA (LA s11l4_3 s11l4_4) (LA s11l4_5 s11l4_6))) (LA (LA (LA s11l4_7 s11l4_8) (LA s11l4_9 s11l4_10)) (LA (LA s11l4_11 s11l4_12) (LA s11l4_13 s11l4_14))))
def s11_x_4:=toC256 s11_d_4
abbrev s11L5:=LevelN true s11_T 5
theorem s11g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 4 31 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s11_PM s11_QM s11_C16 s11_x_4 Wp hs=true):s11L5 Wp:=levelStep_fast (nx:=s11_x_4) hs s11_cfg s11_l_4 rfl h
def s11d5_0:=s11s 32 [0xb847e53c120c4245845c01060d4a6e25e627d6f85ba3f75313739286451f80a01d821f2e7247e02026e12627cc885b61fcc0cad8a29e9d9dd261313e7747e72626e20be4b452ed6c85ae3f8437a20008f89e31db0c7eb]
set_option maxHeartbeats 0 in
theorem s11l5_0:s11L5 s11d5_0:=s11g5 (s11h 31 34 [0xccaf72ef771378b44dea0a321be66bae6bec2c]) (by decide+kernel)
def s11d5_1:=s11s 32 [0xe8b3009842a36a3fd1120a541ba9ed060844d6bf94f6129113b6b5427afcafea09ad20daea1da88016049c9692114f4410b522287c44c65c6596e4814c3e2e2d4327d7287e0a6063e2e0046a6f1a627d718fe3426f]
set_option maxHeartbeats 0 in
theorem s11l5_1:s11L5 s11d5_1:=s11g5 (s11h 32 37 [0x6be1afccac35faf5fec98235ebf326416c83564b]) (by decide+kernel)
def s11d5_2:=s11s 32 [0x2ed45d6011eb663448dae81268f5d2ebd0231d1e2c35a098f459b54269e96d8dc9ab2f47cb394cb027c40386e45c97a09b513659b95d29e9608ceae75e915402102da8cd0088e47a616a92d3d106ed24ea00b113049e5]
set_option maxHeartbeats 0 in
theorem s11l5_2:s11L5 s11d5_2:=s11g5 (s11h 34 38 [0x31803093d3f38b9c51414d7c5b002f802ebde7bc02f802ebde6fc4f14]) (by decide+kernel)
def s11d5_3:=s11s 32 [0x2dadabf2a056a09f1009921f729040cda7a615a0130619ae86890fc55b31a646d5eeca008d0ab435e9e886426b5b31a1eafcbe00023e5a210123fd47f68bb5175a422f40093047f5]
set_option maxHeartbeats 0 in
theorem s11l5_3:s11L5 s11d5_3:=s11g5 (s11h 48 50 [0x2db3a69bf06b35da9e7bfde9e4d36a9b4df16a86facc2bce29bf517b05453c4f13d3c4f0]) (by decide+kernel)
def s11d5_4:=s11s 32 [0x26f737300d1e827081a6b108e6273209c21b9b88a552ce770463a09b514935b98028a9d3d10ce826d4d28968a673b9d3009840a8b6affd16ca2d74f413081df007cd49689547b21b5ac91b95de5e8b36e46780487f5]
set_option maxHeartbeats 0 in
theorem s11l5_4:s11L5 s11d5_4:=s11g5 (s11h 23 53 [0x3b003eb3801f5ef3de01ec007b0361be06dad3c4f5]) (by decide+kernel)
def s11d5_5:=s11s 32 [0xcc82bc023d11319d22282d53d167095ccc56a984ab710102c11f1a9084c96637308d2a91425661f3901025108bd04ba9e11400f9c995989ebdd266010bce623df4da957dcdcc074f776c6e602a3d4ce38dcec5788266ae372f20178a370b97d]
set_option maxHeartbeats 0 in
theorem s11l5_5:s11L5 s11d5_5:=s11g5 (s11h 32 43 [0x4382b2b2b010a04042853958a7ecf789580837bc040803f8506c]) (by decide+kernel)
def s11d5_6:=s11s 32 [0xbd5872d99984fd4c0acb3abd53d98a602759d2b29eb660e61433000d0f8eb641c8511a21dd481a93104e8ed41dd2f66304eb087b333057b09eb1b30730a28034387f5]
set_option maxHeartbeats 0 in
theorem s11l5_6:s11L5 s11d5_6:=s11g5 (s11h 47 68 [0xac5368d62356b0ac1663593ac51ac5ad4acacac509ab58b3ac]) (by decide+kernel)
def s11d5_7:=s11s 32 [0x1d2ce423989c98e09d73209c2019b88a50c90cc14f57261a14215d8840cce8c94f4c3042aea28bcb39122115d00bdd05c47d1419b981e011ece8530f968039a82963ece88d69772f50005b6710b42175ea152b58003ba7dd]
set_option maxHeartbeats 0 in
theorem s11l5_7:s11L5 s11d5_7:=s11g5 (s11h 42 73 [0xb700bf00bd00bb002e400b700b300b500b300b100ad00b100af00ad00a91bcb7c0548004f805395a0274a009b2a3404c95a0d14ac]) (by decide+kernel)
def s11d5_8:=s11s 32 [0x2880a79001071f1d1452d02a53d28c68119d3625ea000d690b1f453e67236c233b79062a7a11989431d7d508dae26549bb351499d88467540266a2933397d508cd440a74a4dd9ac26ca2874bb108cea82ea40500049e5]
set_option maxHeartbeats 0 in
theorem s11l5_8:s11L5 s11d5_8:=s11g5 (s11h 59 96 [0x35401a2d2681beadfb314df0d69349fbc1b15df29a0d35f15df96b35661efa93016a8a2803575f5]) (by decide+kernel)
def s11d5_9:=s11s 32 [0x80cecad6039d8239580a15d9b582683f4fa00220825904452589ba00220520947a224233b193d1456d9c8808c74556673318274233aab53d142b5b93228b6d3d08cc44dd200119d26f091e8a166ce5b0457401757d]
set_option maxHeartbeats 0 in
theorem s11l5_9:s11L5 s11d5_9:=s11g5 (s11h 48 116 [0x29beb6fddfdbf4bd16f64c5a6fa6f169bc537d4cf4f7fbe0d525d141a18e86fa9be047a0d0974525d14]) (by decide+kernel)
def s11d5_10:=s11s 32 [0x4274a3a5b8906ca09c2019d8979672aa11a3f2904c21c18fd44ca415200bed0be6623d6cc683bdb5432011a49e9ef064661c96191675f5603068b3afabd9412f33a724fafd40407d]
set_option maxHeartbeats 0 in
theorem s11l5_10:s11L5 s11d5_10:=s11g5 (s11h 63 127 [0x33930f786ffde6feb4f4f16bad776673a9ba1fbbf3dd2db8d77e2a5eace735691eccd7436fb543f260d77f377e1be47b33abef37eb39db45]) (by decide+kernel)
def s11d5_11:=s11s 32 [0xf0b8a20ba7b31425c4eaba012aa129cc42df45ba9ecc609d6066091621b60df60c3625163660e61463474da8df4186011ecc65a007cc23f5252d3d88c4001ad2168f444b909d2a604e6220800349e5]
set_option maxHeartbeats 0 in
theorem s11l5_11:s11L5 s11d5_11:=s11g5 (s11h 28 151 [0x50401470014516f814301412be04fc04ec04f404dc013b01390137004d457d8b9c]) (by decide+kernel)
def s11d5_12:=s11s 32 [0x142d297961e961e766aa933b1142d68b104da9e943ce9ea66722083455461b5366874909172a7958974136a96c9d2f60185c44083335782b5b98324012ca0a597bf9e37278cbd4001ad2163ebc7cdca572f4c280085787f5]
set_option maxHeartbeats 0 in
theorem s11l5_12:s11L5 s11d5_12:=s11g5 (s11h 34 161 [0x5559c02a600aabb00a9bb138015100534053c005341eff7ea08d56b340a4adf5]) (by decide+kernel)
def s11d5_13:=s11s 32 [0x9b1a96d5f36209463536b611700468d48bda0e15d30e56c31706607db2318612346a21683952461981f6c8c215b529a8755566b22050b2d55599c882f2cec1f4f450c26b60ea41b4f550b36e492807d]
set_option maxHeartbeats 0 in
theorem s11l5_13:s11L5 s11d5_13:=s11g5 (s11h 62 169 [0xbd80bc84f4f02ee02ea13c0b4802e6f7d605c405bdefac0b6802d62b02d213c0b0a8f40b380b280b1bdf81614fe815f015d015f7be8f7de05754fa056c0565eff7e056defcae9f7de05640055c02d05]) (by decide+kernel)
def s11d5_14:=s11s 32 [0x90806d45c97a26c337297d3d2a6199ad06086b662a309d67571a7b0984edadb0c38f19b51829e826101eb180500c9c34a7c242e14f4a782628304321309db05fa8c1a563c31618d971801843a7f5]
set_option maxHeartbeats 0 in
theorem s11l5_14:s11L5 s11d5_14:=s11g5 (s11h 81 182 [0x6aca0df7fbfdf9581a9767bc0d48ae4761a1ffbe9a069def3de7bc6b034a0f787bc0c48df0346030e0342ac0c18033e02f6f7d606740605ef030a033637e0664065c6fc0bf80ca80c980c880c780bf80bb80c680c580b880c480c380bfbde05ec0614060c06044bb7fa05fc05d405f5ef5]) (by decide+kernel)
def s11d5_15:=s11s 32 [0x1318256a9859df4da957500d8dca3f47486b325359d3da018cc298a0b56747c866e572a7abf433730851ecc704eb9f1c24e55338e033b1b0a047ad8f012846866010f366a499d7019b911a8f48500c7e14908075]
set_option maxHeartbeats 0 in
theorem s11l5_15:s11L5 s11d5_15:=s11g5 (s11h 71 92 [0x670df037a0342ec02ceec02ca02c612b2b037603520034a033e0376033aecf781b1006bc06e40664006dc01b501b9018f019901b701b5018f005a406cdefc0d880d78099943deb7a06b5ef002e602e216c03560f79bf02625]) (by decide+kernel)
def s11d5_16:=s11s 32 [0x558247ad98d1c36a5f53d71514e7639c1c146d08796b335166e195707cb508a8b65002cd9af23133991c70d02a8d948264800e9047cd614a427484a42e611a3d3cc24c4c09b543e9e883669740024ca7f5]
set_option maxHeartbeats 0 in
theorem s11l5_16:s11L5 s11d5_16:=s11g5 (s11h 58 43 [0x1c301dd0050c076c0764070401d701d50075401877be074c2074c05442703a2019600e780429381cd01cd01cb00c70a700e480e48018a36c038e038e038ad7c0e180e080e0877cd7c03f8b9c]) (by decide+kernel)
def s11d5_17:=s11s 32 [0x26a8ec467b080b133b2233f3097b6afca8003085a6afe2f9b52820011f62d0cb4f40483c7cd46597b20133510cefa66a39c68096a920078f875b30730a31a026d4f212e481ce9ea6c8ae6500047dd]
set_option maxHeartbeats 0 in
theorem s11l5_17:s11L5 s11d5_17:=s11g5 (s11h 39 239 [0x670cadd05aad2f474d2681b59af3ab4df7807f369b5666d987f50682e341a2d46eb54]) (by decide+kernel)
def s11d5_18:=s11s 32 [0x909d72a5fd9a9e589001aa7e5560a6afe229d7500c0598fc61e61260d564c609de4a42b04c1e612e4c0e704c7c60d536a9b23b15fec7d594018d855a8117d63e306a9757151d88ff36a88002a89e5]
set_option maxHeartbeats 0 in
theorem s11l5_18:s11L5 s11d5_18:=s11g5 (s11h 73 41 [0x84407fc020f0205020d01ed020b0209020b002090203019101f301f37bc010381038102810280f283f820301fc10080ff80fe01ff001fb01f9007501f77bc0e380fe803380fa80f8800fd80cb80e280fe8f781fb01f901f701c301f507bff7e06e4076c07cc07042d00f885]) (by decide+kernel)
def s11d5_19:=s11s 32 [0x9bd888587bd89b56d40799aa6b53e7c95f2f4adb0c0b2b33598d0813ae5581b6afe22b5b53da0198c298c11160b560b366a23e3954d2ad7e003c7e55e0050cb3cc0d366a225c1049cac2d36a48002989d5]
set_option maxHeartbeats 0 in
theorem s11l5_19:s11L5 s11d5_19:=s11g5 (s11h 35 263 [0x1128111896199832ec60884087c08744c0e6f4f7fbd3f010c8576821702157bc1b3dfa345a084c084c0d050]) (by decide+kernel)
def s11d5_20:=s11s 32 [0xcba7bb382b910004c9f6a5ac06b97a28c0563e725ad3d303312110d58ec3363056e4c0ad6c58297a7b40259110a61f1d2224606123d10ae80f4cd614c485a91167618a7a2cccaab92660211f1d1f33110bd3d1f2545b97ba715111a1432f50003c7e5]
set_option maxHeartbeats 0 in
theorem s11l5_20:s11L5 s11d5_20:=s11g5 (s11h 43 275 [0xcfa0d16daead643ad7b594a34f2906cfaacfaa520fdbed513cf7833e8345ad3aa3beb4ea9337c99ae35]) (by decide+kernel)
def s11d5_21:=s11s 32 [0x685cd1ec82cda9ab4f4b16d6d466a24b4f4425da459aa8e614a8da8ff414a83753d10d68e6143d510c047c5a39850b36b49110934f4cea0f3184abd3076d61c9004e281032d1c90820cca004377d]
set_option maxHeartbeats 0 in
theorem s11l5_21:s11L5 s11d5_21:=s11g5 (s11h 28 42 [0x24100a727808fc00650063008fc279afa79b40318f79bf13c11e85ec]) (by decide+kernel)
def s11d5_22:=s11s 32 [0xbc831462055a847a32433727351eb61cd567446b4bba7a82735a85d3d396cccc27ea60dd2b29eb660e61453068c7487b333057b09eb1b30730a31a1c6d7320af1886c8390a1737d]
set_option maxHeartbeats 0 in
theorem s11l5_22:s11L5 s11d5_22:=s11g5 (s11h 57 289 [0x14ab18034586bb45a1359b2d0d618354d7183453c16a786b0c3946cd3706a29e2a786b8c1b305a9e28b4df1aa786e0d4d1180d5]) (by decide+kernel)
def s11d5_23:=s11s 32 [0x51d36a37d061a3d6c39cac462034d68994f603068b3b2825e676027ad8233a5d53d144059c8463a29b0e3f2a2a53d28c68119d3629ea05b453e57263d9798315882c6305591b30730a31a28187f5]
set_option maxHeartbeats 0 in
theorem s11l5_23:s11L5 s11d5_23:=s11g5 (s11h 50 54 [0xa3ab04e604d21df810d00f702710271011706fc7f1fc137801c604de8fe026d009ac09a400e7009ac096c09a40964099c097c099c0994098c0964025d0261025f025d11fd412d804b25]) (by decide+kernel)
def s11d5_24:=s11s 32 [0x218e821cd5491e63a39851336a39c6212797a39850136a790922621735121d87a48333a2353d1119ad1829e9804dad845c3108e4c21208b1425947ad87395fcf1b93c69ea05b5e3e6e52ba2552f5d0c1c7f5]
set_option maxHeartbeats 0 in
theorem s11l5_24:s11L5 s11d5_24:=s11g5 (s11h 27 156 [0x4f603d604f604f204f0ebd004eef7e9e05adbba09dc016f7bc034e37e09d44d5]) (by decide+kernel)
def s11d5_25:=s11s 32 [0xb08b8b780ced699788290fc223f02d26f0f5821f456811f2774b7088c0be4c4e26e32e4206b8c470430b422342863116287a9bd888587bd48136b2d4d6a7cf92be9e92f04a4818da9993c8f640c6d4cc827d]
set_option maxHeartbeats 0 in
theorem s11l5_25:s11L5 s11d5_25:=s11g5 (s11h 30 316 [0xf79bf51df98c30dfd7c2b114f06c76a7e354cf674d501a2d0ff3]) (by decide+kernel)
def s11d5_26:=s11s 32 [0x7b9c5bb0f1fa21eeb78b23f74771ea113f15c7ea16ec07aa7e2a8fce2221eab78a62288fd86825bc4f113444b1f947089f8923f28a111f28e851542de238fca393028a8fc454886851d0a29c4dc418a547ed08d77]
set_option maxHeartbeats 0 in
theorem s11l5_26:s11L5 s11d5_26:=s11g5 (s11h 51 165 [0x1ac957e44de48c80d758324c824abe6f05de419aeb06b1ac6b90ac5]) (by decide+kernel)
def s11d5_27:=s11s 32 [0x292ba21809444cf8b5a9cd1d20a541ba9ed060844d6a82f4133530f8aae3135b511f157c6711944631fb0f238eec447e31c52a7e3088be3f445852f743dd6f1747e113ea07bade2d8fd80f75f]
set_option maxHeartbeats 0 in
theorem s11l5_27:s11L5 s11d5_27:=s11g5 (s11h 32 323 [0xec2cd7c4b52d4b57c491ac6bac2dde489bc246b]) (by decide+kernel)
def s11d5_28:=s11s 32 [0x386af02813b592f48ca3174046f444553b14a4f883e6a7a262aaf1ba3f14a8f8844a7d2d08f9ab4f445267452a0dd4f44191117047d6a43012ebd7ba11109a7a5b63726ac7db8e1b94869e89b3e6e1658e7f5]
set_option maxHeartbeats 0 in
theorem s11l5_28:s11L5 s11d5_28:=s11g5 (s11h 19 323 [0x47465ebebafd7aff658585ebf584c]) (by decide+kernel)
def s11d5_29:=s11s 32 [0x14a3f36ab78de893d1122951f109e92f14aa109d58f9057ec522acb58846c2953f1b47e33cde8962f6358fca0a547d14457c691fa037a211ebdbc0628fd4109f4f4730a3140269cf2121bd126047eb]
set_option maxHeartbeats 0 in
theorem s11l5_29:s11L5 s11d5_29:=s11g5 (s11h 21 325 [0x5c747476f8e176f2c1bd9202d9968e0d6b]) (by decide+kernel)
def s11d5_30:=s11s 32 [0x44337525e6012dec05c3f109211fd8a11599bd8bb79e811f0439973c9f70bb2325fa426d771c47f484ba7d8e8fc223e2089a9f4939a7d8d8fc410ff1c9f803f6322951fd884a57629486ea755f]
set_option maxHeartbeats 0 in
theorem s11l5_30:s11L5 s11d5_30:=s11g5 (s11h 25 328 [0x468658a33ef124df91d4f63f609be4836df6f5]) (by decide+kernel)
def s11d5_31:=s11s 32 [0x8c895ab91692253b4ee0831f3390e591b079a06ed65dc851f925408bcb2c6d4b6825bc831f969029dac9048f536061c325e4b47f5db1f1fb1d48fa113f1ec7f1e523baee3aa47322a9bec5d924fb841362053ba082066abc60bf]
set_option maxHeartbeats 0 in
theorem s11l5_31:s11L5 s11d5_31:=s11g5 (s11h 24 329 [0x90901b6f5368ef0068ad5052c9]) (by decide+kernel)
def s11d5_32:=s11s 32 [0x66cde6beb277212f1159ab19eaf58bd888815ef97623d3d1cc2809a73c848af4cb5f864cb4f30911b047cd58fa49308812e46dc22113a0827c789830c7c6e48a6e493cb2f23d246a6e6b5929a92116e4cd6820c7f3]
set_option maxHeartbeats 0 in
theorem s11l5_32:s11L5 s11d5_32:=s11g5 (s11h 15 51 [0x14d814d81414c9414c85ec1977]) (by decide+kernel)
def s11d5_33:=s11s 32 [0x2069df36623c133524d121f2ed323048f533263911595104c90127231066d2fac9d981ccbc9747fe30932e99b364ba821ccb922fe84cbb92a3f59917ac847e815ef97623f227b792023641c850a5345f]
set_option maxHeartbeats 0 in
theorem s11l5_33:s11L5 s11d5_33:=s11g5 (s11h 44 334 [0x1b2f1e5cb57ad53f89e27c361b3227f11aa8d0d1a4ab4966924cda8c8c546462cc5]) (by decide+kernel)
def s11d5_34:=s11s 32 [0x15e4f51f40af64e5eb660e61463438dae6415e3651eb660e61463438dae6415e2ed3d88695ed3251f521e69cb7a2e4097c9b4dc69b662f5236a35c1237243554b8a76cceba46d4cea6f26539a664ec5624047f5]
set_option maxHeartbeats 0 in
theorem s11l5_34:s11L5 s11d5_34:=s11g5 (s11h 48 332 [0x2bf29ea0e324056e0057a05764f0572015ba4056a33fd60ac400ab52f1d10182a112888d5eb901568157a5cb57ac157a452b]) (by decide+kernel)
def s11d5_35:=s11s 32 [0xca59275843d99982bd42ec9eb6aca53710e398e9636ad8732eb13d28399740a711e9a9468cb88f2f4879c1c7c5db2144fa7b430a9eb661438cb90fcc8f985389e8e4688f8e63438ab8afcc87ca1c27a7d7]
set_option maxHeartbeats 0 in
theorem s11l5_35:s11L5 s11d5_35:=s11g5 (s11h 35 352 [0x56299feb16bafb01a11d9b9fc509b03a0d25da2d1e74da293]) (by decide+kernel)
def s11d5_36:=s11s 32 [0x30252ad93f2b28fca94eca7494a928d250a7cc2a7a21c731e0e6eac3eb661118f2b24f8e5514fccdc457a027b011e87487b2e9ef331d1855d73285793d65d93a087b333057a86c93d6d64f9c77]
set_option maxHeartbeats 0 in
theorem s11l5_36:s11L5 s11d5_36:=s11g5 (s11h 52 357 [0x552c628871ac06bac1acaddfd90fa8e8e60d16bb54b503c0ea34310e2d06d73d8a03545a4353c5]) (by decide+kernel)
def s11d5_37:=s11s 32 [0x95e3f30ea137089d50525028e9a7a2a4d25e7353f2b472043e6469958e42ccc8f4e8aa71cf6ae55a5e3959fa7443e57988bb8e44e33e8685dd0510ba3e2a6720721442a979cb27d3de663a30b992eb088c7e617c9fb01ca7db]
set_option maxHeartbeats 0 in
theorem s11l5_37:s11L5 s11d5_37:=s11g5 (s11h 42 361 [0x480b8c6f17705c2241718170a0f6b778a0b7ca0d16b349ec16e81ae07416cab77803416d8144b]) (by decide+kernel)
def s11d5_38:=s11s 32 [0x2099ab4523d8a58dc8a94ec6d846312853627db924cdb20cdc88d4ec818666c908a4ec226d40f6324231b5cb58a16e18f9c8c930bb96a3f085f30a1375c292f10a113f2cc7e215423714b179542a576aac7e113ea0b1ade588fcc3845f]
set_option maxHeartbeats 0 in
theorem s11l5_38:s11L5 s11d5_38:=s11g5 (s11h 47 85 [0xba45bbe1209331e628a0b9c0b9ca485fddd44de325fe72ef69d915244de1226f]) (by decide+kernel)
def s11d5_39:=s11s 32 [0x11142640e7148ec2336a13023e66f7422284f4233aa01335149991f39326871d052a3fc18f1a2a21799720683ac227cc987e20230f155995841cc5c52c6d454a6e50231710a1a7bc83153713ea15a8453c828047e7]
set_option maxHeartbeats 0 in
theorem s11l5_39:s11L5 s11d5_39:=s11g5 (s11h 53 372 [0x160870d9a037b01a0a5fddc4de878c1a1fa2232fe4d516de093494406ee0df7d4b1111835477c8b32898c59]) (by decide+kernel)
def s11d5_40:=s11s 32 [0xec5b9b561f750cb8a927cfae2674daa1f75b9f5509e844c5793e2a47e10862e247deeb7e8466213ea0f87468a815e65ec2183455e2f841cc5c52c6d454a6e50232f79062a6e27d4023e6a790927d3045b]
set_option maxHeartbeats 0 in
theorem s11l5_40:s11L5 s11d5_40:=s11g5 (s11h 48 107 [0x13d920c0c4803011226f249017f817e817da4017c801ba2feee26f01b6017b805ee99051a2de26f017485]) (by decide+kernel)
def s11d5_41:=s11s 32 [0x1006da6ecbc227e5d8feb2ed62f502bc47a84f5b2144fc05bb2d41c6bd31f791f5038d3d1c8d12f10c54168fa3757be5dcb925069d179062a7d47b2dd436b7906289f47b019d9432e3450ba8447e02877]
set_option maxHeartbeats 0 in
theorem s11l5_41:s11L5 s11d5_41:=s11g5 (s11h 34 381 [0x5852e9247f06120185a4185a67418380612060e9dd269f490909a0c144c5]) (by decide+kernel)
def s11d5_42:=s11s 32 [0x1469e8ac4c041cce96f2587dbc9f98292fc54a7aebf019d822ae52026e2a4223e3f4ee51220440a91c897a1102a5a20519f4143628fbc14cf408393ef053e66de0a11ec76033b0db65cd8845f]
set_option maxHeartbeats 0 in
theorem s11l5_42:s11L5 s11d5_42:=s11g5 (s11h 30 390 [0xde6f1d766132a8d504de76b47a8a0ddc4df4ba8b0c5077]) (by decide+kernel)
def s11d5_43:=s11s 32 [0x4cb50a342aee280836a87dd3e7d4223a28d0a7a6e50fc844fcc90fc44663c8e844fcc71fc8089f98a3fac111b80d9130d067a3e2880a9b80cec11972ea390cc4223e3f5200e4dd158be1072ba21ef27af75ef452c087dd]
set_option maxHeartbeats 0 in
theorem s11l5_43:s11L5 s11d5_43:=s11g5 (s11h 52 394 [0x1bc1bcd1b7e489bc3780d378bbaf344de4dbddc4de5fa22c30b788d0c770e1d49d4e82d37afb4a74063606325]) (by decide+kernel)
def s11d5_44:=s11s 32 [0x123088808f841a2abb6ff6bccb8cd47e032ecb6f31b0e308aede1a289aa934d268a4cf088f93945caf7c84d576835093c04f572bc93844f600d1476bc9b8e34f5731e49d42871843e3b3347ea7b013b045f]
set_option maxHeartbeats 0 in
theorem s11l5_44:s11L5 s11d5_44:=s11g5 (s11h 74 123 [0x8a838010f009c40cb40cac0c9c0ca403251bc17c81788064a064e064aec13789bcde09bc408589054e06460212053e0206240646020210df937c15282418e8188941908190a4185a5dc186818296642feeea26f5]) (by decide+kernel)
def s11d5_45:=s11s 32 [0x124207c11f1c851012105bcd949ae2650b0fa6ee225eb13d28d19740af11e3bd3d1c4865a204ca2b344fe83051f804e58f3dd7d731ef984d55b808358d89384575b7e00d165d99845f]
set_option maxHeartbeats 0 in
theorem s11l5_45:s11L5 s11d5_45:=s11g5 (s11h 71 405 [0x1a0ab570682ae6b9ad3d00192485fd01189bd02189bddd03180cdc5feaf6f75041a1635d06a4d410613419f819e9051833b03353b833f2103067206660067a7742460331033b03390bbf378efc19b819a8066606625065e5]) (by decide+kernel)
def s11d5_46:=s11s 32 [0x1228fba1ccb8df21869451f40af7cbb9b65e8e61474da8df41867fd1e8e61474da8df41866f50b19aa0438f347a7f587ee235667d1f58099a92112c3c82c66b11ab24199b11a9d9030ccd9214ed62f2aa235678cd222706f]
set_option maxHeartbeats 0 in
theorem s11l5_46:s11L5 s11d5_46:=s11g5 (s11h 23 152 [0x1a681a581a481a5809d890692026e24068e901a281a281a1816f87793]) (by decide+kernel)
def s11d5_47:=s11s 32 [0x1e5224193e2347e21d160df4f4cfa7d71bde1d342814587d12ff91d8871cc7839eab13d28399711ebd308215d2dd5b8fcb1a18774b79be3f2923eba43638f8bcdd4502bd43637d1f74a053d1c8d0861865f]
set_option maxHeartbeats 0 in
theorem s11l5_47:s11L5 s11d5_47:=s11g5 (s11h 29 423 [0x27ff7eef10318efce0355f994186afabe4abe4c8b4269b45]) (by decide+kernel)
def s11d5_48:=s11s 32 [0x20de49541a3d55599b24a39371429e8854b0f8e8a12bc44449eaa42ae5092a3711f95b5450d1d8a11cc9d52c66a5050b4e494120f2122bd31d6284135a7a50f3a7aa93323e72ce447c858e208563e8b28a8c1f1736738d0499ba270a5b417b17c9163047d7]
set_option maxHeartbeats 0 in
theorem s11l5_48:s11L5 s11d5_48:=s11g5 (s11h 35 168 [0x23c835157ee5cc706a206a277ac700aab381c18e092331d64b249]) (by decide+kernel)
def s11d5_49:=s11s 32 [0x29a4f92610352e40c3875ca7d05745b820c7cd4c1534dd71bc7d8b74f4c0c14dd71be30b74f6728246e4842863e2e3ec91a5e214a9a6f1891a5e21460a6f199ea5e5355ca073a3e34d5b542f59d4522f88252c6c75c862e8b55b106fd8ed63ca6c42a6767c6640a16f]
set_option maxHeartbeats 0 in
theorem s11l5_49:s11L5 s11d5_49:=s11g5 (s11h 40 171 [0xa4ca97f97378353034f4a8353497f537a7f5952e4b524ac2e4bae67b24]) (by decide+kernel)
def s11d5_50:=s11s 32 [0x7c4949f182b714e8e17739d123af4d2d84be517cc384ee8208578e428b7049a92f3009a7b04b90ea5e26c7b3009b3b08b9f23b3009b5b08b8d1a3d3009b534a9611710b743a8f486980c7db]
set_option maxHeartbeats 0 in
theorem s11l5_50:s11L5 s11d5_50:=s11g5 (s11h 80 178 [0xcc8032e054e06e601b881ba80c881b989031e01b2bde24fbc1b8a406c6054e053e031a01ac81b280b881b580c481b780c381b681b580b49bf836503570367017f02a703650363005b4036157205dc0a7c481754835f15ffde03551bf06ae9706b6aebf7835900d5c6fc1aa81a9949]) (by decide+kernel)
def s11d5_51:=s11s 32 [0x4648e89d689257a71c60a6f1924a7a304126e493ec8fb1881a3e4060a0c7a5babb1fec5dac5ac44dca5063e0265cf2ddebbbb9265d331c36780131d3204da924fce94dca0bf4ae60d2823e4e390a5877]
set_option maxHeartbeats 0 in
theorem s11l5_51:s11L5 s11d5_51:=s11g5 (s11h 55 443 [0xdf30d5937bb66494fe32780e9a788d9b6d13d3fe353fa7f94fe32ade691e92e94e8349a6dad4db31913e65d6b56fe408d031973]) (by decide+kernel)
def s11d5_52:=s11s 32 [0x366793eaf44f10fe82bab012b550ac2fe199b942f924ccdcef4efe29c2b6499d4d819c92675c320c7ce4927d32ef0232b08c07ad3d1c8516f811908d4f4927dc2ef00f347a4868063e1f1962f6768fd3fd877]
set_option maxHeartbeats 0 in
theorem s11l5_52:s11L5 s11d5_52:=s11g5 (s11h 45 450 [0x49ce30df4d06c921d2311a33476c34ea1c76fe758c16fbc4afde1345f7fefc49d99da337bb495]) (by decide+kernel)
def s11d5_53:=s11s 32 [0xbea7ae143b723fcbd70caa1f1cece0cac4ca840fd64e28eb2ab10406b9f27ac40d3f3ec7e35d374d9195ca0493c838a87d5cf91ebe7b67e3f9ee47067aa2f04395724790d90fa3e404f626d627a510fa3ff976804dabe798fdf1ec4d88f4f443375f]
set_option maxHeartbeats 0 in
theorem s11l5_53:s11L5 s11d5_53:=s11g5 (s11h 27 454 [0x14378647a0d99a3d8ea6f0e3f72720c1a58b4e518a730c524]) (by decide+kernel)
def s11d5_54:=s11s 32 [0x4bc13120f36a34d3d90099a8824ce97f47a08735524798e8e6144cda8e74f4730a546d47f97a8b035a7553d4d82a1f1c92f634104c1e54804cd4431d0439aa923cce8e75ebdd94c91a3aa9ea6c8ae6532674ea827d]
set_option maxHeartbeats 0 in
theorem s11l5_54:s11L5 s11d5_54:=s11g5 (s11h 21 458 [0x2687f2693567210c31690c31680349a2d514]) (by decide+kernel)
def s11d5_55:=s11s 32 [0x40576b0fae3f2ee808fdf2ec478fae16023e6bf0bea3e9a4f6e05ea7a48bea3e5fd7681c2be7f8fc539edc1d747ab2a36ac6c126e706a218b8257cfd3f72a11091ec10e65cf17c7f8f6e2a26b44d0c11f16b8a8ae511a76b5688275]
set_option maxHeartbeats 0 in
theorem s11l5_55:s11L5 s11d5_55:=s11g5 (s11h 29 461 [0x779c2338066a0c8618483b438860e84039f1aa37688d0742d7cb073ed7cb50]) (by decide+kernel)
def s11d5_56:=s11s 32 [0x31a091f78099e805f246e54b99d04d9bc04db2429d05073a1f5809754c70517941cec5d30bb047cd4739243eb3236ac84126e34d762f57a29d7675f227a425323b0579971e69f74999b1cc280997f887906a97e5267b]
set_option maxHeartbeats 0 in
theorem s11l5_56:s11L5 s11d5_56:=s11g5 (s11h 56 465 [0x698c920c6718c99706d6a6a0c9204658168d2306a8d27d56a9de92ad24509a2eb439466b0f5a4b540d61a8a408cc745]) (by decide+kernel)
def s11d5_57:=s11s 32 [0x69912b1e68f641e6d4b7a15517a8f56026d4c693e6fcf304ad5205e823e6b4150ada3e22231f591ff43997a065f7b649f23ea14f5a1a297f43b10ed0e755636af81336ebf20f32e34d1f256c17a792e929008f9770918d5f]
set_option maxHeartbeats 0 in
theorem s11l5_57:s11L5 s11d5_57:=s11g5 (s11h 23 460 [0xee40e940ee5d921fc3f83b51d7a1cea7f076e076e3606491e3076a076a5]) (by decide+kernel)
def s11d5_58:=s11s 32 [0x1554512865d04ca5e7bc231e3f4def9d00d74bca9a7657c2336305f27657c223e2286a1a3f057ac3142c3f3b2c19ad3d091cc0858c5071cc0bf52c102ad497821c7c5d5fbe40d32de9d9d9578fd3c9b9551e69d8cd578994de412b3c7f5]
set_option maxHeartbeats 0 in
theorem s11l5_58:s11L5 s11d5_58:=s11g5 (s11h 47 474 [0x638daf4c8192648c926464c7078607822686658c93306dba4938325dd3f241df81de81df9de0ef427faef38c6ed0776007762dd76b5]) (by decide+kernel)
def s11d5_59:=s11s 32 [0x241e6d4aaac45173c9efa5aa8b588d343dd02fd9d3b25e8b1582fcfb569078bf40cd589e8e7888f9fd3a29dca888f9fb39e9da0188afa2a2898feb4457d111f9fd1ca9db4b88afa1e3ffdb13b14a450f123e7ed1a4fe4ee2114345e8bc9203c7cf]
set_option maxHeartbeats 0 in
theorem s11l5_59:s11L5 s11d5_59:=s11g5 (s11h 18 277 [0xefc0ddc0ef40d0c583c503c5124fbdbd49]) (by decide+kernel)
def s11d5_60:=s11s 32 [0x699ec518bd4f4758fd4dc519295dd1d1f8a337e85aa8b4c6baf68d8a323f1fb590c58ed118443e4a40e3e2ed3cc1a3e34c5fa3bd02c471f172aa8a2c40a7633518a2fa46071f0b9267641e6d469887434d3c8f690816746697a6043b6a83c40a0aba6c2f492c3c7dd]
set_option maxHeartbeats 0 in
theorem s11l5_60:s11L5 s11d5_60:=s11g5 (s11h 25 483 [0x5bc9a19bcb79be498e1de8648c1a0b6b06a83541aa6f]) (by decide+kernel)
def s11d5_61:=s11s 17 [0x148d38a7ad44b723a794b92b51217a97442292527c6d16b53428937ebd6a237a4265d02f57a4a7620c5a771b6703e563acee26762ee8fbf]
set_option maxHeartbeats 0 in
theorem s11l5_61:s11L5 s11d5_61:=s11g5 (s11h 11 285 [0x9076a2e41e681e68b06de5]) (by decide+kernel)
def s11_d_5:=(((((s11d5_0++(s11d5_1++s11d5_2))++((s11d5_3++s11d5_4)++(s11d5_5++s11d5_6)))++(((s11d5_7++s11d5_8)++(s11d5_9++s11d5_10))++((s11d5_11++s11d5_12)++(s11d5_13++s11d5_14))))++((((s11d5_15++s11d5_16)++(s11d5_17++s11d5_18))++((s11d5_19++s11d5_20)++(s11d5_21++s11d5_22)))++(((s11d5_23++s11d5_24)++(s11d5_25++s11d5_26))++((s11d5_27++s11d5_28)++(s11d5_29++s11d5_30)))))++((((s11d5_31++(s11d5_32++s11d5_33))++((s11d5_34++s11d5_35)++(s11d5_36++s11d5_37)))++(((s11d5_38++s11d5_39)++(s11d5_40++s11d5_41))++((s11d5_42++s11d5_43)++(s11d5_44++s11d5_45))))++((((s11d5_46++s11d5_47)++(s11d5_48++s11d5_49))++((s11d5_50++s11d5_51)++(s11d5_52++s11d5_53)))++(((s11d5_54++s11d5_55)++(s11d5_56++s11d5_57))++((s11d5_58++s11d5_59)++(s11d5_60++s11d5_61))))))
theorem s11_l_5:s11L5 s11_d_5:=(LA (LA (LA (LA (LA s11l5_0 (LA s11l5_1 s11l5_2)) (LA (LA s11l5_3 s11l5_4) (LA s11l5_5 s11l5_6))) (LA (LA (LA s11l5_7 s11l5_8) (LA s11l5_9 s11l5_10)) (LA (LA s11l5_11 s11l5_12) (LA s11l5_13 s11l5_14)))) (LA (LA (LA (LA s11l5_15 s11l5_16) (LA s11l5_17 s11l5_18)) (LA (LA s11l5_19 s11l5_20) (LA s11l5_21 s11l5_22))) (LA (LA (LA s11l5_23 s11l5_24) (LA s11l5_25 s11l5_26)) (LA (LA s11l5_27 s11l5_28) (LA s11l5_29 s11l5_30))))) (LA (LA (LA (LA s11l5_31 (LA s11l5_32 s11l5_33)) (LA (LA s11l5_34 s11l5_35) (LA s11l5_36 s11l5_37))) (LA (LA (LA s11l5_38 s11l5_39) (LA s11l5_40 s11l5_41)) (LA (LA s11l5_42 s11l5_43) (LA s11l5_44 s11l5_45)))) (LA (LA (LA (LA s11l5_46 s11l5_47) (LA s11l5_48 s11l5_49)) (LA (LA s11l5_50 s11l5_51) (LA s11l5_52 s11l5_53))) (LA (LA (LA s11l5_54 s11l5_55) (LA s11l5_56 s11l5_57)) (LA (LA s11l5_58 s11l5_59) (LA s11l5_60 s11l5_61))))))
def s11_x_5:=toC256 s11_d_5
abbrev s11L6:=LevelN true s11_T 6
theorem s11g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 5 31 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s11_PM s11_QM s11_C16 s11_x_5 Wp hs=true):s11L6 Wp:=levelStep_fast (nx:=s11_x_5) hs s11_cfg s11_l_5 rfl h
def s11d6_0:=s11s 32 [0x5000c7cee61fe7424bdefb00083b47efdc01c43c2021012fc56e5d92d077c210fe58136e880252b14a47ed6c327621aba5270d359204d553f10808edabdab8a4a1aa8fceda231650c7fb]
set_option maxHeartbeats 0 in
theorem s11l6_0:s11L6 s11d6_0:=s11g6 (s11h 196 34 [0x15dc5e2a59be6d05e4d2b0172b041925f4ea31c1b2b05a0a4716cad1b0546442b4e28c726cac2b1251b19e22166d0e0d9925f25893d9202d0675e5926d148ea4ce39af01a2258c8b7b24514245b245b273821632324d926d824be41978ccbfb245b273824bc24db245b07b25fd83248360344564]) (by decide+kernel)
def s11d6_1:=s11s 32 [0x8848e422228d0b54166508a8a3f1001931079849898c001543e6f313f08bf0419b78c010a78fc0185b97907931025c022531fbf700e91317f08d25ef7c00440a9884dc00287f]
set_option maxHeartbeats 0 in
theorem s11l6_1:s11L6 s11d6_1:=s11g6 (s11h 244 47 [0x92d1a48b220ae035835ebc9038342551b9c1682092f05245427b244bd1249a09aec849208dac642b152c17cab61a2aecd52d45692ed5157726930da120a8ca95fbfb2566296ad939c12401a6d157778b405a2870909c92ff627155b15f057c43b9571ac10b06c1ac9b145986f09a3b81bc549aa4a9349906c97af98f66bc109,0x6c922d124b245a122d51]) (by decide+kernel)
def s11d6_2:=s11s 32 [0x112a7a22c1335a0c10c84c276debfa826f4836ba98a98f1829bd11659b51028ea928b11365446c880163e38010b21143bebfa802c90fbd4c23f01e937104450c08fc44c5f]
set_option maxHeartbeats 0 in
theorem s11l6_2:s11L6 s11d6_2:=s11g6 (s11h 224 75 [0x740284576fe70061806d806c801ae040401aa2b03f10406880678f7cac40196016e10192018e2b2b013a018aac0186017677c05f841017a017606b0172016e1016a0166100162015e015a005186df0152014e014a01460142ecac0404f8aedb07395809d2b608b3f9c1ce57d8227f6084ab64f6009b48c821721fb254af3939c,0x1b044e4d803cc002d4203c43580ef000ed00eb00b756203249c059891015e23f101d294f5847e202b45602c407e031c00c53be02a4029c027c080e700e5080c32777e440528101c694f5c7fd802fc028c003851f803]) (by decide+kernel)
def s11d6_3:=s11s 32 [0x126a3a25aadd4b585451b1df00adc255010c84deb663463fa826f4836a199b92305fa3ad0919913c004700136126919e826d5e30537a93a36a3c480167d]
set_option maxHeartbeats 0 in
theorem s11l6_3:s11L6 s11d6_3:=s11g6 (s11h 265 93 [0xc408a7e7009cb3804dc04847be04d404cc004c404bc003ec04b404ac004a4049c0494048d6f820484047c010300474046c046435f6011701157601130111089e020810f010d0810b01090833e041c004140f608040c0404233e03fc03f5d8203ec27825616fe3f0addf80d700f70256036c4d8035409edfdbf101ac23f010ad4,0x102ce02ca2b02c602c2029e2b029eac40af8d7815d015b49205646bc44ac0ab80aaa675e0dbe054c0545d959af0ac5b2b029e00a687df814901210a7023e022610023a020e028e008193804b4046c03fc051456050c050404fc5604bc04ac046403f5ef8131004cc045c04140813d0ef82724008a8088a3f027612b4e8d89e04,0x2de00b681040b58f7cac402d202aa]) (by decide+kernel)
def s11d6_4:=s11s 32 [0xa351eeb0008d0ed5ebf538bd386b534410019312117afea09bd20da9a60a12adcd2f43c2865517992830437afea09bd20daea62a63c6f4d31fe4500dc7fd]
set_option maxHeartbeats 0 in
theorem s11l6_4:s11L6 s11d6_4:=s11g6 (s11h 310 184 [0x687f106cac53683b65a1cd23d06f65633421a16d262a029d441b061a4bc15df5ec8fc7b2bce2a3628a0d959b608a3d821b435e8d8a22a7be295cc4199af2df06c150ac1456b505053bdaca7486e37b0874af433d3dd098aef80c7e0a2b592f11b0d02bd35d0565e295a9590e9af2618d924d7d64d8a2d6330db2d597c59ac65f,0x27ec5159cc40453e706b121d9ca98ecace622d935a79cc43b101515253d6a2a48af62089eb1451ec1019cd380d739a7011980885627b6cac1]) (by decide+kernel)
def s11d6_5:=s11s 32 [0xc4c112c10c98a142758e89bb2131b30730a31a2850db63a50debfa826f5fd4837aff219bd54dc8915f451a55b318275bd84d6b660e6146346f45009c7ed]
set_option maxHeartbeats 0 in
theorem s11l6_5:s11L6 s11d6_5:=s11g6 (s11h 266 259 [0x96a8b32986282cc50b7e9a4fa4c4acd71f64fb262f6292ef3edbf77f1aa282cb44ad49e70d71aab419d3544e6aea818c3198aa75151ae64e62e1eacc46b59a7fd8227141666b9ebd7383580b48f4f750f50742b0974ff4150f54906c17119e9eb97c974b752f414974b752f553f4146b5021d29d47d2759ed27d45d0506cad4,0x293d7b4ea7e2889d4142b144fd517ef57f7c743684b8d4505dd515a3399d799ea1e88dbf5f64eb01d7a8229ee8256a2958314145]) (by decide+kernel)
def s11d6_6:=s11s 32 [0x3a5eb5d4d444b04326304eb7afdb09bd276d6b660e6146346f5fd4137afea41bd0cc54dcbc34d6f0437682917ca0ef5ebdd7bd7dd1411828d7af0562007dd]
set_option maxHeartbeats 0 in
theorem s11l6_6:s11L6 s11d6_6:=s11g6 (s11h 304 188 [0x4815b0bb47a0b740b6c02d91bc16b816a81698168816781668165811080456054e0542014e8de0a6c0a1c0a0409ec09e4098c094c08ac08842560a940b240a540b1c0b140b0c0b0409b5d86f052204de04d214055a057e057a0120815681208015d815c84ff3f82ab7602b700ad40261067f055aec051e0562055e0133811f85,0x1a10bf89580c2c0c240bf4a0bfc0c1c0bd59c21dec77c17f81077c4ac182817f8181817d806024ea0bcd9cbdd021d017f8453f6565ee820bf40bec227fd8d79cac17c817b85b2b040eec05ea05e61054a05e205de0aebec05da01758cfe0aac671b7d3f1d782e90b60895802e717f041718170816f8ac051a0132812d812a812,0x1918190818f818e93bbf2f7418d818c89b138030b765603057657d80c5c06bc20ba5d882579cac062e005ee035a041848062a01afb018481819380895e72b06c1017384ac062604ac18884ac061e06]) (by decide+kernel)
def s11d6_7:=s11s 32 [0x10a19b51429e88963ee8854c745e54aa131d0b16f5fd4137a41757dd54199ed0674136aa848b3a5ec0217100c898c13ac6cc1cc28c68c0cc122f1825d1299f403a75]
set_option maxHeartbeats 0 in
theorem s11l6_7:s11L6 s11d6_7:=s11g6 (s11h 251 97 [0x87558d7f053f11054a3df2b067e06720666066e006b6019e801ac81988191801ab819081aa818dbb01a981a88018f81a781a681a58063a00692019793f068e068a043e068697c065a0452019b81a0819f819e818d8419d87b045383394be09588833703350829fb019980662101978196857c02be06560652064e064a4eefc5,0xe701c4801b981b01cc85b1380391036f0039705620e549c01c981c880712071e107022b017c81118ac071a4fd80bdc0e2c0e240e1c037700dcc0e159cafe0e0c2700702ce037f00df4037b00de49c01bb806ea06e606e2ce036f236082035836d136036b0b608361035f12fafedfc01b381b2b380d8c6d80d842035835f00d0c,0xe840e7c008b4039d039b1ef958395038d0383037915]) (by decide+kernel)
def s11d6_8:=s11s 32 [0x1a172bd7ea09119a09b4f442ba47c136ad7d3d7dda0c10de95d64c609d6761309db7afea09bd20daea6f48f866755207d8663a8c19853d7afd5df5fd4c065f4008575]
set_option maxHeartbeats 0 in
theorem s11l6_8:s11L6 s11d6_8:=s11g6 (s11h 362 274 [0x7e207de07da079a07d6076e07d2107ce07ca07c601ac11581f081d5853f06b074a073607be107ba0407b63df00462ac1ec81eb81ea81e981e8bcf41e781e681e581e481e381e281e181e081df806da068e5f5d077aac1dd81dc8076e076a1076601d88f5d2b075e075a0756075214f0117801b681d381d2ab4f2b074601a296b,0x8810a40fb456109c03d301094108c00bf408e41084107c041d041b02f503e500f6d73a0f3410640eac105c1054104c1044103c210342040b03bb01f83b7040956101c15fc017d811b802028201805e607c60200abf883ff03b909583fd76080d8c564d820fec29fd602a503a7039d0e7f055605b607f207ee1107ea07e607ba0,0x2c3be11f880d74d95811259ca7d0b7c1ffa97429460d80dac111ced81114110d9c080ece044100f840ebc0e8467f0115821f84421e807f207b212b055626421d81ac5383f703d7010e40437760399043503ad04310425008f420f603f55602108c008ec10cd9c07e62b08620085e1afe210b49c1f781ef81ea807ba0856ac6bf,0x1382040100946308ae08aa0445784530114408209347b3d8abc1ad38257f0465f9f844d011]) (by decide+kernel)
def s11d6_9:=s11s 32 [0x109bd6cc1cc28c6809b57808f31b120008f8e0026dc8131d26502c8c74e140aa33da0c7e510dabf2c26d49db4a8d583a5757e52009b546a83a508c807d]
set_option maxHeartbeats 0 in
theorem s11l6_9:s11L6 s11d6_9:=s11g6 (s11h 257 93 [0xf59c030e044e102c0624038c045f122701ca2b023d822e8ac23dada0407762704e11e411dc11d411cc0dbc0d8202f3047108305025127036213846f046d046b0469670418181268444e04670056dd89cdb022c8018081258017ec682708ca08c608c208be08ba0408b205fe048a4e045b002fcad8116402430215a836271ecac,0xaf04ad04ab021264123c67e09c095823fb3f092e0952094e1094a06b092e091a09460942092e093e13849d044d080d61035d89c24d824c824b8245a1b0497f6049504930491048f0465024bfb0246824585b0225822da41b8a3f813b008489022270ac231809e80739388121d581184121c2048501150483025956120411fc11,0xb604c1012fc0495012d048104bd049b049367f9c0fc33f0976ce04b904b70491004b504b304b104]) (by decide+kernel)
def s11d6_10:=s11s 32 [0x52c2220e54fcbd2728fb500042163d7f2f97afe4a0a361440e9e88960864c609d64267c61e6125021aac204009d726266646386546d4400047fd]
set_option maxHeartbeats 0 in
theorem s11l6_10:s11L6 s11d6_10:=s11g6 (s11h 302 591 [0xec13e413dc04f519f89c1b25e04f304f104ef04ed1ee92f0275a5e13a40139c04e504e3042e92633346910d761b1238bd09c2ecb7e2ee31df098647d3fd09b60986026f826e907426d809b2026b826a9c5184d304d13be04cf6718b1c3eb143099a099643d57d02649f11a2e84c30132527a131c3f837f461314afa130c67f30,0x75828fb38cc8c33f0a5600a527fd0a4e0a4a0a4600a0609d2cfc283840a429782660d38147c1474051b0d10c028c80260a0740a2e028a9574279826f8266828a827f82728278957427f80a260a220a1e0a1a24f427fb3f097602858284bb028382828281a2f40a0283d6fe13fc13f4138c13bc13f413b41374132c12d412cc13,0x48189c425d81ac5b025c829c60f605470d62700a8a0a860a820a7e0a7a6c0614ec12d412cc2035952332468b0d4a1b62309622a86650d171a963095e029c829babe5d095a0ab1a303ec1ec10a6a3df2b00956d6c104cb1a7029980a160cfc25d81b028f80a620a5a0a56358614bc04c167e14641424014b41484fbaba8c28282,0x530cc71a22351c612ec640d]) (by decide+kernel)
def s11d6_11:=s11s 32 [0x23f1e96942ceb57f280d7afe486a7b314204eb3ac0d7afe456af5fc9ed20800a85310f2111163a16b098e859aa119563a1f2a8454594cd298a2fd419e8404803637d]
set_option maxHeartbeats 0 in
theorem s11l6_11:s11L6 s11d6_11:=s11g6 (s11h 239 676 [0x3aa2e934349c6d38d1a8baf10e5a2d88faea0d5aa20d68d45d536a89d5074406b25c6e88c144ea7ba7fbe7b2748d681c1230150104e15f4eb9e3104e1ee836b3af544559075aca836082489c91192fc6633974253a3a32b01bcfa2fc8eb5d7936271ecae5b2b260f60836f92031d789e276274406b808717a2c6307b0542b06c,0x9c9e18362713f62736c27c7d89c5b09f1e7159a8fa561fc5b14147d2b46824e880d697a4eb547d1081ad4307b054f7cad49a1822e9361343ce1341a6d1]) (by decide+kernel)
def s11d6_12:=s11s 32 [0x86f4730a2ea5813040a3aa4599511b2218c12659056d1b3a0844c2bd7ebe97ad956a8050aba0411163a302a10798f044863ad8ce0c146214f0400ac7fd]
set_option maxHeartbeats 0 in
theorem s11l6_12:s11L6 s11d6_12:=s11g6 (s11h 247 699 [0xb3e82f631057a18a568d89c7b2b36c4e558c406bec5f9d138558f38ff0d4513e70650180d627a6caccfeb98f38a0a540dfb1853a5ba57a53abba203594ee343a77bf57af67c7b0e8c406be3d52946fc8c64c18a714140841834ac0851ad618835ad6e19e83210613413f4861c9ea35bc7efc1138822f62958418eb53c062275,0x2a2b2d4f0da536551a355b6de69b62ab6dbcdc6c7f2a8c4f26d1882bd8818c4f1159a2a278a89f6d99588a8362cc314f988a9eb39cc609e1b67208b3e2a09ea]) (by decide+kernel)
def s11d6_13:=s11s 32 [0x12e8e90d98398518d17d3419b9e0bd7ba117b891d6cc1cc28a14d1bd1b68fd5427a2833396cc1cc28c6939bd51a8f7582f5fa9c5e9c318b52e61a10788c7d]
set_option maxHeartbeats 0 in
theorem s11l6_13:s11L6 s11d6_13:=s11g6 (s11h 183 737 [0x1b4544e4c98f62701a09e2c4eb2e3044f5113e2745192189e1583627e72b11453ccff3982d46bb61ae08c50a77b14da7b54149e343daeb8c9db54b6a84c72c60b39939932df9b46a4d89fa82db693e8298ead34974c74af41f61a8a7a84b48f4bf454f25a47a0af70cb749cc4e1ad159cc4e4e627273263d89fb27396c]) (by decide+kernel)
def s11d6_14:=s11s 32 [0x205ebf97cbd2829c886f4730a026d5e023cc7448131b2650ca8c1720903a508caf548a28f4d443010663a8c198e8c0660b142f63129a81b30730a31a3c187fd]
set_option maxHeartbeats 0 in
theorem s11l6_14:s11L6 s11d6_14:=s11g6 (s11h 186 426 [0x19bc19f419ec0248679029f58112c27819b4ef89e19ac168c19dc06750673022af0ce20cde033680cd6101041ce066927a36278198d5fc4333844200832f80cba0cca4f0cc613c0cba0330ac745b13c0cbe10cba0cb6104ff7d43186590d69f9c4386195ccd8194c065506530645064102340ca20c9e00c860c9a0c96ec0c925,0x80a7864d0639061905f301a4c1a449e064b061708f627868f76068701a0c270d020cfa0b660cea00962ce068d067b05b10673067f0868b029e162c1a259f867f067106870685067f0683080a7866701a04113419fc]) (by decide+kernel)
def s11d6_15:=s11s 32 [0xf7d82fdfb9c4fcb026dd15a4fc12dde21a41444c6725391f95b4f4810798ea42847063c1159bd2d2859d6a80d0868c5cd37019e84053d6c3995889f97a4e5100c6d]
set_option maxHeartbeats 0 in
theorem s11l6_15:s11L6 s11d6_15:=s11g6 (s11h 144 842 [0x91d4913d60cc736d69e3a341138561589c901a4c7e297d8c1b2641424257b264a3608827f693e922323df68f4e80a7a0035e691a313c45dec190591ac54f04f14db04053c17bd1ec4f513758f5f769f5976a744053c4fdec54153c273]) (by decide+kernel)
def s11d6_16:=s11s 32 [0x516727ef7d82fdfb9c2106892a38a8a2a186823f0c4a4cb2eea08a7e29e8a763ff4810c3cc24c4cca8a0419b78cbf30b712ebf7eee97ef7c22282fc55a0c7fb]
set_option maxHeartbeats 0 in
theorem s11l6_16:s11L6 s11d6_16:=s11g6 (s11h 146 269 [0x3688364bb9ac9036980da206cac23e7036780d9a1ac36580d929afb24036389ec906c9ce48b649b649364e7245b273939c1925c113874f9f92044d044b0ef86b31257f24361836284361bb241528361836081b27df01574e01ac53d89d5f57c5714e039fc35f835e835d835c8de1bc3579dc155835b82492df5]) (by decide+kernel)
def s11d6_17:=s11s 32 [0x149397e587badd4b8aa23f04b7788690524e3f8f52c9b825f8a52abba9e1868a9a2a58a92020e320a3a14578812e420dd20a3a145349fbdf10611051c851454281fc418a0c7cee71477f]
set_option maxHeartbeats 0 in
theorem s11l6_17:s11L6 s11d6_17:=s11g6 (s11h 211 874 [0x13151d7cc57511ae3a939c90e496492f1092c939e21eb242c65f505044ad4145475e2330519ac9ec52b24979344646b36a97d926bc0e0584d151d7a823392c904990e79612f241b04997c64590e4f64e715f26b19570b0ac900684dce09be5dfb2549a3af5ec5116ab822ef304124916ab4ac6414]) (by decide+kernel)
def s11d6_18:=s11s 32 [0x524226888ae244f4b1f1422b8804a5d1a6d2092b083a18e957c7e113ea063a55d1fb02fbf718e712ad8ab208863a55702c2a5d2aa8024aa6bf34938de584b27e096ef087b9a7f]
set_option maxHeartbeats 0 in
theorem s11l6_18:s11L6 s11d6_18:=s11g6 (s11h 225 902 [0x4c5e722b305767e666a32c1b04059f901a2258ca884cbc103924bc424b265e248092af934d29db6a84cbe53443e72da53a06f049c696eeb54d78a5b41b071a57b5e70675cdb4af6b271aa216d116cac1b049983405b4d27d12b068921e5e4921c24b243cbc90eee0d835e7044383d95920816a1c54939e4bcac64177cfb2b10b,0x23bb6542e5660a288b3f2]) (by decide+kernel)
def s11d6_19:=s11s 32 [0xa0c1089af505f8266a6bc45966ecf9a52449a03f1cc2859b7a4911a0fe588daf47887e21458132922222e8a08210126a4548f10512830430133530f8aae3132c7fd]
set_option maxHeartbeats 0 in
theorem s11l6_19:s11L6 s11d6_19:=s11g6 (s11h 202 915 [0x491936c10eca0ebe2c43b1843aea43ad863f57042b043af80ec6238761075f081d745875b19d0c5b27b065c7b0b0125e4cbc82ae09601d644e7249b03ab80e721197e40eaa0ea6117848a2163af0e660b0ea203a783a6839a8b90e860e820e628fc39f946b03a58439c8b10e92ac0e8e50b0e5e039e967b19f2c3a28510b67c,0x14b0b0ee20ed203ae9424068e9030eb616960584d0eea03b980ee200f81dbc01f0ed68e0769760835c70ece24b0ece]) (by decide+kernel)
def s11d6_20:=s11s 32 [0x1d1640841c85101210a883fc34898ca388852a3437513aa0895fd047de211b20e428489a234a17efbc12105fea57d654ac689029506e967f]
set_option maxHeartbeats 0 in
theorem s11l6_20:s11L6 s11d6_20:=s11g6 (s11h 252 922 [0x241ecc21ec41ebc58638f421821f0f5a112c3d5bb03d480f4e0f1e320647c3c480f4a0f4600f4203cf80f1a3247dfc103cd8b03cc88f879516f921e4c078b0581e441e3c1e340878b0c2e9943d1c7a48f7818789078702087850783161e041dfda40c2c0efa0eee34a1877b0779077769630665a481dcc1dac1d84a02070ebe5,0xac10b30c61f544bbe15877712678312403e21f4c481f451c24c41e7a31fe1f103dd8b0eee33e187cd07c3b783de83d683d583d0ade43ae3a628f3f187c3e382e7fc7c1243e683e383dba381f1c3fe3f607cb0087c90498c3d0061f1c1f151c4b10f8a1fe1ed401f041607bf07bd0587c3dd8d0461eec470f7207381edc1ed41e,0x6763245902c3e1f4c1eec498430fa29571]) (by decide+kernel)
def s11d6_21:=s11s 32 [0x7dc8a87e20f9b3ec54b2282084049a840a52033418092c2b3a0dd5f8894fd05fbdf105485fa0b11f8e4689f049a91e20a2fc42a90e53e21458135f4889a139967f]
set_option maxHeartbeats 0 in
theorem s11l6_21:s11L6 s11d6_21:=s11g6 (s11h 244 925 [0xd1c3f887b03fc88f1c3e07f90364710fd20fee10fea0fe62c30879c8c0fc7103f88b8e1d9c482491c3f5803f482fb03f783f68042e38887eb67431e7fb87e9470fce2638795481f94587e3125807e107df07dd01f6c225961f641da41d8c1d0c618c65cb2c387d901d041eed9d8c0e7e0eee2c8e07d9007c3eb84043e1c3eb85,0x102a102636cccc605870ee2243fc84b243e1c3b789101205e163fc102202c3e1fe42201c487e080f020342f5880307ff0ae9f12e4405a6440082f7f892087c0ff2238ff0f82024201c27f7f8803080104d612600f35187ff0a7d7fc817ef92608f38187c648e4c703e1f5c21da]) (by decide+kernel)
def s11d6_22:=s11s 32 [0x345b57e4e51f7a05f9415d88f2cbd694da7e39850136e790927e98131d386ef00263a6409bd2328097e26d76a64b2f5b580972c8ba47ef7c22ff1164fae73f70b1157b]
set_option maxHeartbeats 0 in
theorem s11l6_22:s11L6 s11d6_22:=s11g6 (s11h 218 954 [0x787121e15a40c4413ab040683f38415b4a185ba1e0c69232c104a0f028fc414841386410ac3be80640efe8ffb1104a94f58587950703f283bd84958fc64b12410160fc61046d30617e83649b60821f841c3ef8f6882107e1069a3ecd38610e82207c20756f2de1f6c091e87dd3bf609259a78c3ee840dbb040c840b8102d4490,0x41780f46106a0dd18c8b648087ef01c4198239221fb40f3c3879b4727b04904438799022b8566d82487eb078f0cb8780831082f078d0abfb81fa41e1e2533d9259220b432203c7b8]) (by decide+kernel)
def s11d6_23:=s11s 32 [0x2422d86b537116c811f6ad1ad049fa254ec13671845a833da7715ac0427a2c8d213490bf75b1422b163eedc2c6ad03cd06e884fcb4a1675b90d2cbbad23f6debd19e591b68fd61f4b447f]
set_option maxHeartbeats 0 in
theorem s11l6_23:s11L6 s11d6_23:=s11g6 (s11h 192 977 [0x83f083d122d82488470f920587c381fe421eec4c70f721d707d920ff0f9ae8c1676440fee0e1ecc1259e83ec910220fe2d7862de820ec083907cb07f507b11625883707f307af1ea3d7c68d824a2eaee81f10722c3e1f4c201c487ad470f96106e04906c1273824f60939c904b2543a92211c3d481062011dea158093655d7dc,0x2134213c211c2134212c2115d821259c90109256c1d6c648360843084100847021144820f42104210c088410]) (by decide+kernel)
def s11d6_24:=s11s 32 [0x3411b5ed7515cc1138847f4032823a2b6a9b5a7625d1d2fdef84451d13f22a9176ccc7e213ef08db8a4707898346913a08404bf0c8a878a7621b8a5713fade5edc4feb687d3c9045823c7f7]
set_option maxHeartbeats 0 in
theorem s11l6_24:s11L6 s11d6_24:=s11g6 (s11h 122 1064 [0x126d82025ab4406de020746c11045d0e4d077e4f67683019dbc64b78b40ef5dfb249b04902c044bec41d539d1444b1696f06880960d26834404b980dbf25410b66c125db05a1213549]) (by decide+kernel)
def s11d6_25:=s11s 32 [0x35e821040a185f8e4689f7ee097e40efa0320c27e395a1a243e3ed907214469917eefca06bc7e215ed9072144687ff0092fd0dcd0217afd412f481d48d867d]
set_option maxHeartbeats 0 in
theorem s11l6_25:s11L6 s11d6_25:=s11g6 (s11h 183 1072 [0x17e82d5ec52ca319258341ef064aab738a2d921fde628b47aa2ecfed861cbf74f931249b3b51889648cf676c3049edc70d2561a322c7c15da4cfb318aad067f924d536af62308f93fe733ae1a88096a75e306ca6a8a75c3ec0608fa2ab42c768b1c511a0bfe7d60c5987543eac7305155b273939725e024bc24906c190]) (by decide+kernel)
def s11d6_26:=s11s 32 [0x19e85b57eb17b111b6a7e51a32efbd02fdf2ec47a7bf18798498355b74cd9b26d5b30730a31a026dcf2125fba4c09bb74c812bd1091a75363b9004d394948bd73419b7f]
set_option maxHeartbeats 0 in
theorem s11l6_26:s11L6 s11d6_26:=s11g6 (s11h 245 1089 [0xb88d14bc71186119e119a046584528464845984638114611097118e014eabaaf1c450a9a32e1e0231416d157f711861182117e2174117a9978e07e345e5c4570b2445ea638c8227defad27a41889d05822cdd18f9a08b7168d822ec122b9ed1172045b84ad38088b501fb241b04040459a455cdcdb04901162e9860377f89f14,0x4897cf8c94fd0e8d27a0189223140888992b5df588e308e112cd1757123fb91c492392237c0f423111ba11b60f1c911861e8864aff112a76872446084449a1a1cb2445f890448a5a1c572b1152911b2978e43a078235c235408d30229c47a23447]) (by decide+kernel)
def s11d6_27:=s11s 32 [0xdd56efd45da3f76cbf7ee397efdca2fdfbb4421e711c39991a15e84f57e3657add57eff45d9c4febea57b3869a8e428697f5e4f6bb8485fbc115921f76bbc0d7887f]
set_option maxHeartbeats 0 in
theorem s11l6_27:s11L6 s11d6_27:=s11g6 (s11h 315 1088 [0xe0fec121e8e2435efd9584ab63d8071fdc121612125507ac8c483848184798473a389052aa3d686240c2e2f120212c447f83c47e847d847c847b81047a847984053958ae29c47884778476847587b24411d211ce17a7ecaf395939c4e035821623942164d82f3cd0e55c38b40b12413df822bc1608b500d268825f383045885,0xf125e3feab8f5c1890f4abc71125a03cff87fb8365631c48a8482847c84768ff89252b03d7471c48e8912520e160d92249c56242421e031c47b8475a389250901496ac8f5e1889230890d07892248411c5487ab8c4898f72448f848e845687af8fdc48383e3816091b48919091709152a63d606244c241c23d423a51c122212,0x91c4a28113d608080943025040893f093d093b093927ecac126e18e4d958245c23f423c41f38cfacf78e24bd1d561eb63123e157f71242121617047d8477bdcff87836093509335624c531c]) (by decide+kernel)
def s11d6_28:=s11s 32 [0x1caa29fa71f76d1771fca3467d04e57a171f88f4f4730a0a9c7c42a2f39699909fa1594afe8ddd3f9909fb042b23f6c8f7c72fdef945fb44fb77609f90f4cc82bd09eadc6c9c75]
set_option maxHeartbeats 0 in
theorem s11l6_28:s11L6 s11d6_28:=s11g6 (s11h 358 1187 [0xa1f2d0e25b37b04103c1c61f80301123caaeb8e3f0461fde3e72b098ee40fc218fb8b878c7ce4eb52387fb8a9fa1f312f63aca8496a7b8563803ee860b87a8712c170503c385837e3ee47d82b1eb08e07ce33eb06c7f776f354db1c76f37dcda1e0d93ad4638343e41b2b958e0df746db551b6d249f4385f633c5ac0f8f3989c,0xd61f9230f503fb8164ac72074f79bae8349ec4ef43b8ecce83a63f186022479041510f010f9c1123cba63f1c6cf3b13bd0e08aee3aeba158b41ad44b16ce397e28c06ba23f2061fde3e72b151b23a23f207ee8d0f18f9c9d6a0b43fdaa2c726ca8496a7b8563963f086a043a07870b072c7e10fb0563d60d833ac517b2b23fb8,0x513fd0b500860ff45a26d1]) (by decide+kernel)
def s11d6_29:=s11s 32 [0x7432591986182154294eb76f7c22280c83240c20854fc730a2a147cec227d409145ee058d0c3afc32eca497a3985051a3ebce687f39b33f98bf10e398e960e6f5d443bca4e1c7df]
set_option maxHeartbeats 0 in
theorem s11l6_29:s11L6 s11d6_29:=s11g6 (s11h 238 1166 [0x7242271c3af138a044e1a44e08b1d7f60a7e0704df9dfb2444de84ddb5e58235826e426ddd9cf043c76487c28c2449799319226dca26740d1366135a76c71904b9849a84da84d9846bec44b884b69de24cc24b408226c415896f093109af09ad0d6096b096101ce8c98f86180826ac226a5ee269c2694268c25a40267c7fc645,0xec976447bb0f381c4f08b13ce0e163bf61607013cade0609e309e16f2390de87d82774275d6f1dfb2445e276c274c1c4eabb04efa43e70b37b189dd09db0b81c13b22f7c18ebc4eb8113aa04e98bdf4607809d1489cf7bbb8272c2715d9bf8c137e077013921382138e13860904deb8018273409c70272c2]) (by decide+kernel)
def s11d6_30:=s11s 32 [0x1b68fdd40241e424bf74981376e99026f481a0eb149fbdf089f886bc730a0a63f7503f9004d7bc203a59dbed846ef133621839851836d8a180984032850c97b]
set_option maxHeartbeats 0 in
theorem s11l6_30:s11L6 s11d6_30:=s11g6 (s11h 228 282 [0x88129850e87f8a0d3b8a1b07bb0283c286402510a1701e283428540a130a111ee283c28142834282c48a09028142091c48a0707770281409140a0376080a01008243160092c27ec02413b89eb09e70ee01c04913f21dc047e0e2d827fc09fd09fb009f9009f709e94abb89f50227cc589f109ef3b822a27b45827ac1c2c4f485,0x49a0f1625e292c281428ec28c40a05077702591229040a350a4948163af9238a4709609f50a450a430a410280c0a3f761647f147a147604ba0b14060517851c851b845e0228d427cc6bc14669705188572b145e051084f7847f896208a1f0896281c281c095409240a2d5bc515851485138144a14461442143e77050d850b850,0x6724149e1]) (by decide+kernel)
def s11d6_31:=s11s 32 [0x65e2902250423641c8511a12831e8e28bc8d0c544169512c0afd3ea3fd13ebf7be117ef7f12845e418a290a06da7ed8509f507cf5ef845fe247c730a0a047f7]
set_option maxHeartbeats 0 in
theorem s11l6_31:s11L6 s11d6_31:=s11g6 (s11h 251 1320 [0x511826b2836481b365a4c9763ea3230c6450ad67452460864c6df25801893b17a5beb312b5f860324809a44ba53a33779cb65b8d11f6cc778fcc66a907aa099c4db499355b1f368fbaa24cc475e0b324982f11575a46dfa3af9922deffc304b65bde692e94e97e8ace76f069b7fa1bb61aef4d121d46a7c2f39fd8c125436a93,0x11f1449dfeb5fa161f1811a8926d96064a243a6cb23248f8a878cdb2c8c91496c7c35b2c8c54956ca0325901cd8f6976571826d31c37685cff5045999b64b1cb71a4ba0a4d8fc70ff64d5f66740426]) (by decide+kernel)
def s11d6_32:=s11s 32 [0x2842998a0b790ebc84569f8871ca6c2960e3e7a50e8a3851050a94fdefbdf8a08cf8a31fca6267e217e5050e3e1d0461414d0f9f68d8afdf7a041cbf7c7b1423d3d7be36c22050d17f]
set_option maxHeartbeats 0 in
theorem s11l6_32:s11L6 s11d6_32:=s11g6 (s11h 301 1335 [0xb3c0acb0adf0add0adb0adb080718a87fe0ce78ac511c67f8c7c3bb922b14ef1c3888258ad90ad70c790ed1c8ab93bf6161c262b1ffa315aa119238715a618f8ebc56885679dcb3b860a9d00be62c1ffe310e0962b342b2cef5ebcef18b8ab733ddc03d609bc2b242b1c2ebaee29cc2b142a24eba22a242b040ac311f7715125,0xaeeb9ed0e8496fa010db3a0af702bd53138ff918ae308ab3122bac29f4336fa010c3af15ca51d1dfdabfa036f037c503fe867a0c5448156614e615e615e215de156615a67723e2bb42a242badd8b68c5738574814fa15ce15ca93147ee0580ae302acc22b642b542b4c2b4436fec8a47fd8fb2456683783b8ae10ac50ee2b5c2,0xd15ce162a08f88afd1e631626263e2acc2c2c2bec2a9c2c44320b0f4f64961e2c34082c2daf1612160e160a1606058084eb18b8abb6b56f5c767f41df583af15fe15fa057d8069e838f8af92da3053e80b15c615beece6]) (by decide+kernel)
def s11d6_33:=s11s 32 [0x1006d587dd9f3ea295dc4be100daa1f75f9f5149e889089f8c06e50fc9fc515b4ef81fdef8808823a920fe2ab276f0536087cfb45d50679fc51014edefbdf8a08cf8a34ff1285361c7df]
set_option maxHeartbeats 0 in
theorem s11l6_33:s11L6 s11d6_33:=s11g6 (s11h 279 1390 [0x4a00e43b8bb9c1053e2e591828708b1f0ae70dbc19378b2314ebb8b212be8ee2c740b1702bebb85e7065a1828504abebb82258b1f09621c58e9dcb1038ccb63050687dc7d97060a042c6c2e2c652ba2c3c2ee16f058685848de2bfc2ae835ebb8b1102b9c0b07047c162a6bd160a15a2c4c47c1606568dba0b014ba3162e29d5,0x2ce4097fc157858f4770167a1676016721055a059f85b74770568ae73b82ab13fc8f82cf432e831f1d782cec0dfa2cfa3af059ca4101166ed788d3aee02a702cd42cccee0ee1627cdfe02a50b350eff1d78b33020b317bf6081c0546038bbbb8b2d4aedfe8b2961e82c941c15085978040e2ee2cb40b2b02ca40b2712ee3af16,0x33f8b472aebff6bd059e97746dd0bf187459d85fd015781782]) (by decide+kernel)
def s11d6_34:=s11s 32 [0x2fb01c850dda1b20e4288d077a2191ff048c901068a764bc8ded1bca7f8246088d4041a29d92f237b46f25fc060d1676504bccfc0215d907ebf]
set_option maxHeartbeats 0 in
theorem s11l6_34:s11L6 s11d6_34:=s11g6 (s11h 315 1444 [0x8bd86f238870df63887aabaf3ae7a21e8b60c54faff58fd8e8a28ca63a6060b1c0b14019428b27fad3a0aee0b0c283697564f63e0bb9deb2e82c14ff06d1eaf2e8a481bc921f70f62f47757fd057e159ac3aef8bb0bb83a17e82bd6de9be8a2d56c3ee2e8ee485c0cb05761d7bffec11dc71f44b057237d61d23eed0c056a254,0x165fc5491012e602e317c305baec9bdedbc14a019723505b62de293c3599203e6987ab6f51779a07568c16a8169803585266f01a2dfff2dffeffc9419643aac60b45336db4147fe4d0b786f0881d354ab18b7e7406de06f2621d503059e059a00d2ffe77b3068b48f195a3a9c60b2c6d76cc1431d50b79337a9cfaa0d9303782,0x19c105d61578e4702c5ce28c705ce25ed1a34178582836392a2a24dce]) (by decide+kernel)
def s11d6_35:=s11s 32 [0xfbd02fc47a7a225af1cc2809b73c8493f4c09bb74c8137a40d075a7e21af1cc28db825bc80e960430730a3013080660730a2a67639851e1a3e5e390a202421c104cbf]
set_option maxHeartbeats 0 in
theorem s11l6_35:s11L6 s11d6_35:=s11g6 (s11h 175 1498 [0x8c187bb1dc31d23921c2ddd9f2078eee19e95830b0b57b18bd8358216bd0d449a2174d060e2b12f38202579c1ad1b6dec410b5e460885c7060a03d4f7017f80180bb06b512c05fa8eb3585ce380bec0a5f64c8e25a32306b511918d66d042d442cda0bd51d49acda9f0b58e20bccbfc2cdb39929f5fe0d9600c1788177ab1459,0xf68]) (by decide+kernel)
def s11d6_36:=s11s 32 [0x641224e90da38e86fa3430d128a5855f9ff47fa6f5d20dca1f9423a921067a7ed8733e8ad3f10e398d961a6f59a90e1e69fbc28ef885fa2f5bcd0e67ec1a1cf1fca34347df]
set_option maxHeartbeats 0 in
theorem s11l6_36:s11L6 s11d6_36:=s11g6 (s11h 210 1494 [0x9c22ff42fec0bf948783250c82fdcaf8ae22717ea17e605f885f787b1382fb42fac2705f485f381b06455f90ac42d6518858591cac2f38595c8c5ee8643c42eb017c617b617ae05e59de4822ecc6bc52b117ca2b678be51b638ab962f8d5bdc3177e1905ea85e4ab9183110be108bdf0bc50bb11ee0d9ee2216b20c2c4917ba5,0x180a04197891842183e3c463074306c3064300c740c60b8065a1182a2460986068195845fef5b8c18dbdc5ff803820c1148c0f0c0d0bff03290bf10be9070181617fe0ff7ec1812180e01180a180609ae060c65ee30042ffc2ff40c9c2fbc2f]) (by decide+kernel)
def s11d6_37:=s11s 32 [0x3658f1bd1be3f8e57ca0e563c29f9e1f76d1e31fca3467d02bdf2ec47bc5ea5703082150b1a1875f949789e8df4b1225d12a80e4288192c38974365fbf71cbf7ee511a3a7f]
set_option maxHeartbeats 0 in
theorem s11l6_37:s11L6 s11d6_37:=s11g6 (s11h 249 1553 [0xd9e25632fd344770e0887891fb043884dee3069214b068e197e9a9a0c01a2b1a16dd688cbe958c0b197fda1cd597c12c39ed04640fee2878705a081fd824dea3067601103c870f050f10e2e7240646157f7d696e89cea0efba34049abea2df6de23064205e21e28343e438af99e9dea87bc060c7c494e895e88f343c018e8549,0x2b967c8cd96db4935eef97e9a08b477ccc7438c94d02cbd060d4c0ab412c02180f05cf7dc06f5183510487ba85dea3069e0f744770e4dec306960ff419178072]) (by decide+kernel)
def s11d6_38:=s11s 32 [0x125fba4c097b6ca99023ef59c87e20830f1cc28195f54617e6cc1b12122af823ca8d25d04963cfd2d87cbd9e54b1a05ed7e58c12dcf28b163f30eb70c7f049a8a4a1d33d4b21fb667c43bc1c7fd]
set_option maxHeartbeats 0 in
theorem s11l6_38:s11L6 s11d6_38:=s11g6 (s11h 216 1566 [0x470da4d922a75980d26c124df5d4145006de06b02c06c75041b68910510e0dadd8a2d46935bf9b4906ce36820724424b2441b2bb2404906c6114638070692487092c903836129273c97a858c8b21c92c91ce4964f673c978872c9afe2b320be20189f52c125fd922b8825f60939c46a8234f0f7a0c1ab91b049bd464d868ef50,0x1121d5f712c18e03710a0dec]) (by decide+kernel)
def s11d6_39:=s11s 32 [0x3ad9215f55595b102852f907f55597764c040b146892afca0aeec890b1454a0d3d1429f8854cf8b11c9bac3eaa8881429f8854af941629baafc9d8a1578b14fc730a2a047dbb47a4123808f3a151e7f]
set_option maxHeartbeats 0 in
theorem s11l6_39:s11L6 s11d6_39:=s11g6 (s11h 244 1585 [0x81c3e48a306cc72660187c1639361bcd01c288e0341b049049108ea33d920d94d8fcd09a08587a81363a939c114bb1bbd5da575baa98c1bee2dafd08e25abb448e3ef1f0e602d18ea248010c291d49069341c181bc811aad668ed0368377124712543c638a2fb8c708e037500dfc2b401b9b3822b8c706fa8ecd52450f102c49,0xbefcd168a2a77a3ae1d45ec50df4104072e50e11e8348e0e55d8a1e1a11c44b12409b1c12441c981797d]) (by decide+kernel)
def s11d6_40:=s11s 32 [0x18b08d2e443abf7cbb34682dcbda0c2bacf8e61460261030dbd845c9f98346c6c2dc337a3ed231842463f043b885a0cf9232fc1066dc7da4610a867a191194eafca6808e9842a3c7df]
set_option maxHeartbeats 0 in
theorem s11l6_40:s11L6 s11d6_40:=s11g6 (s11h 235 1610 [0xa8ce413fdf257df19cc42b9468ad01d7859b6f5d06a0eb44ad6165b9e8ad5ac2e72e583ab76092fba2296b50c1d4b386d668d69f305a461355b5ce72b5054f88583a70ab48d53e22960e94283a30e704b914b241d09681839f0858b4da9f69d056b94c65a8cba0a85839d2ca34f8a2839b058345191518f9c07320387c354145,0xb2dd683cb10e94e8a87a2a493356a7e79c9f6175bac28c27111e8830792076a00f62c5141a8d078e76db54a753e1c5078a1a692a330e20ef44b85]) (by decide+kernel)
def s11d6_41:=s11s 32 [0x103edaf2a6193fa08fbc420e42889fd2c21c78c8d0c14048412cba5952fc233ef9f41822335e30432282085f8e4288fdc12fc82df520bf2306952c3f]
set_option maxHeartbeats 0 in
theorem s11l6_41:s11L6 s11d6_41:=s11g6 (s11h 283 1659 [0xf088e5bc1b78165bfb26076477b15a0a0e83d912a4ff515b201e4ff54b07ae263e191e9fe92e8dec2d6647c69ed3bd2f5749d6a0e8a4e89fb2f55d59cc42665ce54129dd6060eec48aca7cbe693438c564b2427da1869f190b2fd0772ec95907a2118e4acb4383cf09de96bfe7900f53183cd03b7007d0a2afff6eff51454595,0x2de2ee03fb144304995da7d4f90a32407f2772382320868e6403966e6307ee10e9d8d0f48f8a2a5e341d34c60ddfeba0d51741f59dc465f4b145dd8b1a7e8749a0fa48d86c7ed6185a7d0f40770183e70a2c9a033fd5059141f29dd53e25937714f85a83e30c927b20d96f24041]) (by decide+kernel)
def s11d6_42:=s11s 32 [0x1ca881c32eda6fa9f8e6146dfe0267cf2fdefbbf9267d30263a70dde004c6cc8337b60811eb4701108d0c8043cd3f2068f90a018f8f6890a1195f89b5da990cbd692f867f]
set_option maxHeartbeats 0 in
theorem s11l6_42:s11L6 s11d6_42:=s11g6 (s11h 229 510 [0xaba1aa6ac20c868186b186b0867d86af86aea4673869c855cb082e1ab6ac187e1ab21aae17a213e20d8a0cca082a08126e868d8248413083554354c584116713e103d1c6a886a786a6ab10061776253e2f3c27bd9c17821a66197ece040700d4b0cbd7627d7f82f3427b410140d4b040307ce0a88719ba101616c1913e6ff5ec,0xee17a613ea0cce081a91aea06a885e1869b868f8687866086538407bb1012c68e8423820f81ae61ada1ad61ace068d86b186a88083a8e35cd235a558d190358458040b0cf1080d035c4041b0d6f0d6d160d650d170cfb0d4f57f11ad61ad2191a2a1abe1ab61aaa1a9a1044f9842469a81a262b997afe2f1ace11aca11a22571,0x1ad835ec341c35659c1a0a1aae02108620846b7845e348c340d1c690a462081ac12c06bc81a]) (by decide+kernel)
def s11d6_43:=s11s 32 [0x1c04791a248997ec8127a390a233443e0d9072142136d11f91f3ca106cd1f049951a4c6bf522096e9945991fa8f049bfa5f9575dc85fec5d90d4d94d4501ccfac5ec44fca500c7df]
set_option maxHeartbeats 0 in
theorem s11l6_43:s11L6 s11d6_43:=s11g6 (s11h 216 1395 [0xc306c98248636440363c3634362c036240d870d83123614360c070d407a88c104906cd48624824bc127b04946c124620899d5060bc69789fe36045f60eaa310f1c45e1c6bf8356188d2b2d631773581888331431c1b359188330c47ce0d7d5346be86bd83a744778d49034a4562f543105322f15ee349c202588dbc62081a4a5,0x15fc8724b273fafc103935f9ee20258c4108d9b69a3afc9d386035922be5c406b01ac10b0442c6cb86c8b4f193fc8f8365c112301b2a08fad]) (by decide+kernel)
def s11d6_44:=s11s 32 [0x8566bcf1fc410347e42deb2fd626a999918e140aa2de413259d0103a511480e90484bc0809ff52c5ea670fcbf40af7f6f97e23f52f4e08bc8c9e4903f1c8d0be466cda7e390a0277]
set_option maxHeartbeats 0 in
theorem s11l6_44:s11L6 s11d6_44:=s11g6 (s11h 218 1741 [0x24bc3a86e58ddf3e0cdc23180684610cf181ba232422f806845d289216e88fb022d81b39e22161f0e448ef5192087c22464774878b8c22c864b127b03880964342de8189224bc4ae5a0aef1012ca685be031ec9043db6393d824b821d4b0f8d991785a822b8087c6d628a1cf72490e1259221c3c9b038b60714970497f6481c9,0x39f1d4b11cfe30dd4239890fee481cf818349b03824ac705cb1ca85a84711]) (by decide+kernel)
def s11d6_45:=s11s 32 [0xe9302536c151bdb42093f7421bd1cc28dac2659f628704c7808f31d1204c7498131e02c8c74e0129b32a8dea8704910fdbf82521dc869f6338305188207ef]
set_option maxHeartbeats 0 in
theorem s11l6_45:s11L6 s11d6_45:=s11g6 (s11h 227 570 [0xd50dd9084d6359d22375c5ba37552315c28bc22dc0b8dd308ae9f3958231c9c2fd1b92ac1906e886e7851a86e686e581b929971b8e10ca14621b8aac6e1817044e359420942b8af06e08ac6de81046df83be82b1dfac6de83bf89788964808e57b88097d859201c18a612438dbb28471b765067686dc850d81906771b6e1b6a5,0x37cc37c435a408270d5b0def08de31585fa378c358ded0deb158353437a40de70de30dcd03794ef8de31587810dc504bc2c67b07b2b1906ed93c8dd90375d2089c190646f0938c88ddf2b8564bfb11b82957d637552e37740d79fc8dd50ddb0d]) (by decide+kernel)
def s11d6_46:=s11s 32 [0xd907214468e10be87e39851c2ee08bea3e21e4244e06aa3f1cc28db90504d79e424bf6ce2a3763fd3f44d7a66eda1d463a34f51410de8e61404dabc04798d8960047fd]
set_option maxHeartbeats 0 in
theorem s11l6_46:s11L6 s11d6_46:=s11g6 (s11h 220 1786 [0xd50266a3f1e8b1c505bfd0996598a6fb0dd28632a1beae92325449556e92399706b042d727749192e7a11ed97aad66cc6684c937e96b3ba48d41426381163a92ea7e84c5292ed6686306934261829daf4318ef856a4808af9092fb25df14ad411a9c56c8ed96e36417b04586db659a331b1d9cfc46ac9b549fd1637454226949,0x1204898c141103f1a18a088a0fdc596a82847f0a11f5201c43c50099e069b65cf4391cfb18a1f430c5]) (by decide+kernel)
def s11d6_47:=s11s 32 [0x6c486ab3efbd02fcdcaddfd8a75fb015d9d7049e8841c851320e70fc730a2ee9882b5e39cbf3809b73c849323f1cc2809b7f88790920d55fb64d91bb5fe8f7e52fed1827d]
set_option maxHeartbeats 0 in
theorem s11l6_47:s11L6 s11d6_47:=s11g6 (s11h 279 1767 [0x4632399438231cc61c9aac864884df0e4b0e1b123925598e65c7308472fa38475ddad06484dd53c31cba11cb61c8e2413e4fa121c394c3914e40c70c872c809b627d1468e5156a372c638545804d90248e570e4d14e84d704850e4b0e552eee8e94e8e530e512a3470060e4f0e4d04d54713e392c3924b7a391c39142822bc24,0x78e7b02480e7904f90e770e75087d7d1c4e2c9a087420c27b84739872e871384fc964804f502483418c578871cb61c4aac92c40384e8c9eac7320788d60c85839c5efd60c41049d181f31c7388b72879cafad184890df3087839bc039ac37c40e6d0878e6b04e10231c73386f794734806b0f01c521ac17f42c41ccef71c9eac,0x28118e870e850e810e7d0e770e7304fd123a0c39fc39ec39d55f85103096a1d021cfe10f4f8c715a3921c259873e89049]) (by decide+kernel)
def s11d6_48:=s11s 32 [0x1b7c3ccfbf777f9079b71a69f92b3cc6c2f411e3e7b117e2251ef884f4bf1c8d13ea150f5a3452245fd1113f112c10cfbebbfb8e67ca2ee49a33e5fc127ef7ddfc9023c7df]
set_option maxHeartbeats 0 in
theorem s11l6_48:s11L6 s11d6_48:=s11g6 (s11h 202 1860 [0xb5939f84fa4a936bf15ac629eea57e2857e1eda2e6350341824f80e20dafc24e89521475fd7fa58d48f49f6f31cc1a2498cb2546a589befb96dfa3ee034b524862528c9097612428588749afe5a14255fd0ee1ed2ee2ecc14340824d89affef43db7ef5424cabf264280855c59f4126f6b0cfe092e5993c3981c909fe95db5d5,0xc75443c72428aabf25ccf40e73c978ae16e81ee776f43438250808f4950e47b67bafa57a0d16ddc3bc06214351c9754f4411b5daf3f27d1649bb862be45dea7b03]) (by decide+kernel)
def s11d6_49:=s11s 32 [0x3c1cf5585ec460860e567e04a284e897aee50732ff9097afdfdbe5f9415d88f5e9c14bc47c67c67a7ff072ae0934a7efde420d342de8555079afc95a0bd4f4730a023c7f7]
set_option maxHeartbeats 0 in
theorem s11l6_49:s11L6 s11d6_49:=s11g6 (s11h 221 1741 [0x50831c7626b4f896012ac092492f9b862b887a14638e55f60e6d08e1f121c28c8f72410982241a48145d238cc22f042cae181c7488762875fb88184a500e93123a3c3b4408ec3563b4523af439243b3c3b3432e5963b2c0ebb25e8ecb0ec15638443b243b1c320e8d08ec50ec308ec148e8b4b8ebf0ebd0ebb563ae4a4807049,0x76e887499189c0368c6ef11d721d2e11cde1cca1c6e1c461978e990edb0eb900ed90ed70ef1d72066b1d6a325f2efa04639055f60704903cab871c061bc21daa2476a8900972191c7e2cc218923b540f0e3096e240257b074751874a80e4b987a3b4c5cda3095ab3860ea1]) (by decide+kernel)
def s11d6_50:=s11s 32 [0x23f214308888bcbf0e5414286bf33e1f3c921137a22143de89b55e79110a1ef409fa6b27cf657c3f20bc1421a3abed28fcfcadcadafc8eadeb210144ce5f8860bf60816dc43821c7f5]
set_option maxHeartbeats 0 in
theorem s11l6_50:s11L6 s11d6_50:=s11g6 (s11h 292 1903 [0x1e601a5414f40224790e14ecefa4877783c6470e288922f0349829c80e5c203592d0b18a02f90d220a6e770e59cf5194f8beff7700e5d6121a3c14d42d14150e4d9207270e1853309de929f52c9915cf73091814bc2af1cf7441506b04425fa874b58c62484bd09206d19ead3211caccbc70f569bd8c5665cec18788baa092f0,0x145446161f1e3064f4e350f8a202fcf15018004317584869f054756a3f7268bab8acfb972010c28b42e4d18f649249a3ed0735986ca0e141d6830c4c615150baa21f131ac72410eb1c923869b05430a23b87240e1a6415043b8a4726111a9261c3957700f1c2434b829fbb1b306]) (by decide+kernel)
def s11d6_51:=s11s 32 [0x6697e6072ee2045fa7e78843881450410879118a0bf2582053d3c87f50e8a1fb28873d07f50fda5a7228d253f89412ff4b7402450aba7efbc4444fe42df6114ac81cb11051a5a3f507f]
set_option maxHeartbeats 0 in
theorem s11l6_51:s11L6 s11d6_51:=s11g6 (s11h 221 1930 [0xad60ef6bd16211d6b30e375456221ad62f62895a8a3bd7f458706aef59abe88ef510118835d7e0725a51a9ee20d2cafc6a22bb4b9f768c6580daf865aeb4645696167befd83ee5b4110b25a199230c6f6037dc0e092a2162c383f703b5a316aaa375d1039efd81d561923354144b527dc99ae860b5442fdc2c52df22f00862d4,0x958c7dd23f2baacd2fd1db5a93d92a4c6e07ad515b61a8bad5039860cd01077]) (by decide+kernel)
def s11d6_52:=s11s 32 [0xb76b7b7296dcb4a6b6d56f6cd2d89674d486bdb813fb5e3db5a96ac67a2230402855d362564fc91e67dd483cdb8d342aabff4b7b528a2c7234f03c5fe817ecf9d92fc588e17e7cdcf22314fe90e1027df]
set_option maxHeartbeats 0 in
theorem s11l6_52:s11L6 s11d6_52:=s11g6 (s11h 182 1965 [0x3627ec127b138b609209201dde26191c392aee2021358486a10549760d7258c8f843bd60c48f40f05d461f2af320788d70d25d06922d81e5a4faa48b440f25b5881e6d09f7074916c2bdce0d647d1a16ea85932fa2e2ccb85878096e83498f03a164ae85fa098ea93de0c3e6752018cbf523145eb90f2e564525c2e3e0adad49,0xb648]) (by decide+kernel)
def s11d6_53:=s11s 32 [0x4129422d4512bf6a686fd7a3ae426e8b4fe20dfaf4cb81e41d7b1020cba08ea1e41d69217fb0bb8dc1af1324207ea08ea1e41d6428e420d703c83ad7e28eb27635d7eced7b6fc845bd7f]
set_option maxHeartbeats 0 in
theorem s11l6_53:s11L6 s11d6_53:=s11g6 (s11h 233 1603 [0xda07c681f162c438ec70f890db9120ced0f8717c28c91d9a1efe1b6e0b0f86d1ede124ae18f85240327d1d9a10b1f0607c080fa6a307bf81efa2c064d1ef67707bca3bb631b5a2ef11f0e310ff7064b07bba47ba943e65c754807b986b1b621e3ae7963dc5ee49623ce0f6f0db50f6d00f0e30e1c6d98049ec90b10eb2070b19,0xf8f0f7d08a8587c4649898e1c7ccab07808b0e0f97120f99487912425c38f975603e54075243a9360958f790795910ff73831923e4c450307c887b881f1e1ee600e3ee248f7b63e8358ec7021793b8ba08858f89471ac7c286ddb8418f8b0f8745031e]) (by decide+kernel)
def s11d6_54:=s11s 17 [0x6745c703c8c25183afee2a5c3f4bd4e2022e0a7e474b724799f1a69f92b3cc742f4f37adfc841297b]
set_option maxHeartbeats 0 in
theorem s11l6_54:s11L6 s11d6_54:=s11g6 (s11h 111 1997 [0x6da3042cc853ebfe4b27b049afc2cb8103920165457d9fb0c2c9a6b27b244e4f62797101ac8f87950163c4a8220705dc5a4bb66438c0e0d1697cd6107d8c18cdbd590778cde6d6c20e677f549b0021866fd232d49]) (by decide+kernel)
def s11_d_6:=(((((s11d6_0++(s11d6_1++s11d6_2))++(s11d6_3++(s11d6_4++s11d6_5)))++((s11d6_6++(s11d6_7++s11d6_8))++((s11d6_9++s11d6_10)++(s11d6_11++s11d6_12))))++(((s11d6_13++(s11d6_14++s11d6_15))++((s11d6_16++s11d6_17)++(s11d6_18++s11d6_19)))++((s11d6_20++(s11d6_21++s11d6_22))++((s11d6_23++s11d6_24)++(s11d6_25++s11d6_26)))))++((((s11d6_27++(s11d6_28++s11d6_29))++((s11d6_30++s11d6_31)++(s11d6_32++s11d6_33)))++((s11d6_34++(s11d6_35++s11d6_36))++((s11d6_37++s11d6_38)++(s11d6_39++s11d6_40))))++(((s11d6_41++(s11d6_42++s11d6_43))++((s11d6_44++s11d6_45)++(s11d6_46++s11d6_47)))++((s11d6_48++(s11d6_49++s11d6_50))++((s11d6_51++s11d6_52)++(s11d6_53++s11d6_54))))))
theorem s11_l_6:s11L6 s11_d_6:=(LA (LA (LA (LA (LA s11l6_0 (LA s11l6_1 s11l6_2)) (LA s11l6_3 (LA s11l6_4 s11l6_5))) (LA (LA s11l6_6 (LA s11l6_7 s11l6_8)) (LA (LA s11l6_9 s11l6_10) (LA s11l6_11 s11l6_12)))) (LA (LA (LA s11l6_13 (LA s11l6_14 s11l6_15)) (LA (LA s11l6_16 s11l6_17) (LA s11l6_18 s11l6_19))) (LA (LA s11l6_20 (LA s11l6_21 s11l6_22)) (LA (LA s11l6_23 s11l6_24) (LA s11l6_25 s11l6_26))))) (LA (LA (LA (LA s11l6_27 (LA s11l6_28 s11l6_29)) (LA (LA s11l6_30 s11l6_31) (LA s11l6_32 s11l6_33))) (LA (LA s11l6_34 (LA s11l6_35 s11l6_36)) (LA (LA s11l6_37 s11l6_38) (LA s11l6_39 s11l6_40)))) (LA (LA (LA s11l6_41 (LA s11l6_42 s11l6_43)) (LA (LA s11l6_44 s11l6_45) (LA s11l6_46 s11l6_47))) (LA (LA s11l6_48 (LA s11l6_49 s11l6_50)) (LA (LA s11l6_51 s11l6_52) (LA s11l6_53 s11l6_54))))))
def s11_x_6:=toC256 s11_d_6
abbrev s11L7:=LevelN true s11_T 7
theorem s11g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 6 31 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s11_PM s11_QM s11_C16 s11_x_6 Wp hs=true):s11L7 Wp:=levelStep_fast (nx:=s11_x_6) hs s11_cfg s11_l_6 rfl h
def s11d7_0:=s11s 32 [0x7ee097e416fa90322a478869051009c82546e048400b2042025f864548157774c35b17445cf0104594125cd076c5cb17247efec32fd51ecb2967f]
set_option maxHeartbeats 0 in
theorem s11l7_0:s11L7 s11d7_0:=s11g7 (s11h 483 34 [0xbcab608b3f9c1245054042b5906c67c5b271b273824bd9b06412688173d9cfcf64a3648a032e332dfb25fb048f2dc5b248f2df383afa8a1c4da1b9364f60a343716c125fd9356a8c836083af9273f2a4ba9b7b2dd7382dce0f65b92a17d91e0bd920d8cf96f212a73e205af3e5c45fcfb3609cf88339c135c9b273820208e724,0x59e28ba4d832f15e122135924bc1ec923c5b24115e232f16c1049ec67a9aea73d421d09ec139f90178cf98216295939c546c1041049b24510e0d820a8b2f84fb07b27b1463ae704146c10410bce560f64f64c9151dc5041994d16c104104d78a21d410662bd820cc1ce5608249b60f6482a16096fd93045ec175052d9e2d8cfd,0x1514466932ad9233959525eaf241b0ef]) (by decide+kernel)
def s11d7_1:=s11s 32 [0x98827521213b46c8390a234420abd7ea097afd4826a423e8191520914788690524e412a9b91227441168597b410400498213f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_1:s11L7 s11d7_1:=s11g7 (s11h 780 91 [0x159f0519cc5db243bd8a4e4264d396ea07f0d0bf6b0982ce62f62e354754f452621313939ab4ff507549d6a275989d403fb6ace73159f1666375aa293109934eb3ad66ed8b9c5ce093d92efa8a1c1a6b8b421a3d95caaea360be12b0dd694e99e9dea1ef64bbfd92165b82a09ad033d43d2456f73936e4e62e2af159e5aa7b79,0x56731452dd925ff7ffba2470c984c5129d4e4c9cc59ce7314511151f465df64f7b3b1145444541d15ec199d15106463fad382ce628ce653a97a4c5dd16724e62c7e92b39ce628a277698e9af4dd4fd89d2a74519ce620232b9c67d6a3398db931455380a9390598082324e46dc4b744404515ac5c26279b725d55dac0fc992b3,0xd3ccc51ace3f51466adc6b37b23e6286bacfaa2d4ef6ea724c64f0e1b309947bcfa9caf19923ce0822b39890ee709618218a39a727ad044eb1fd6739ce62f3ea5fa63a25ebbeddedeef61323114b74bf4579d269d40851939cc2b475e353fd6a83be89c5099b3a2cfb08918b3984c9a23ec6e86ce84d8d66536276b13ccb7514,0xec8e91e08d5ecc91a32de69c77e93beba460cab197c33b462759a2ef8e91432a465e0d2f44ea780d0d1a89d0f67d7a438ca61972341d153acf97484194632d86718e7306c4f6d9cc598d3afbb5fb77beba4e0d3972397988359cd1f5275673984c27302dd2fd1157adec6e9a7a458c2a06598cc71990335466e0ce11dbf9cc9c,0x15daa3b97a468c9c197633406710e1a273a467c0d44ea9fb93a460c9b1974333c73982a2ce711758763763f4466ff7bf4496192e32dc6650c4db1db9f234507398a757ceecfe9eeaceccdd1acceb1ae7054b704fe248c7]) (by decide+kernel)
def s11d7_2:=s11s 32 [0xbb22eb8baa3f11294104215d46c8390a234420a8090826a423e8191520914788690524e4489d1045a16188e0894a08210ae807d]
set_option maxHeartbeats 0 in
theorem s11l7_2:s11L7 s11d7_2:=s11g7 (s11h 389 411 [0xf55866d82a33ead8b3051073822931054f9889a8d2c1ab3e0b7f243bf7c76674463d3f8fe27e8ccb1a7b70fd341843e92e30b719ac34edfe60d99ba27cefde8510fb1081889a8e61314669c5b0e756643a47a5fa13bab32ff17b6bb6fa222fccb81a980359e6eebe9063210614630fe9ce919ec34206918fb054b713cf4f4273,0xf5875c762f6db9c91d22c6a12d0541d4dd5fd6fd89d1499eea4eadeb5eacc3e755b167d9adce08f3a5d8cbc1884e633175d52c86aaf15f9c5021c7d92a2bc4e4c0c5b27d8a283611e9de92229fc84ba4e498afa9e73e73e0a2d91fc5b254e7c8f59cc26089c59cd211ae70ff498a2ce60b338c64e629398b22723d45b05467c3,0x1782160d82a4c36082fa8b6489c17d4db0cf5664fa36eaccff40499d6fe2f8b64c9891ea4d47d53d65d75d0982cb50f53]) (by decide+kernel)
def s11d7_3:=s11s 32 [0x832c80c8594fa5e9179c5e5178c2931784041894bbe2ee8022312191518bb60624b2282085fbf704bf20b7d48191523c4348292722442d69098bf]
set_option maxHeartbeats 0 in
theorem s11l7_3:s11L7 s11d7_3:=s11g7 (s11h 404 535 [0x9b01a3d958b364b7f151a0853bd82780e672b2b32f2455e493cd25e4d92768c426bec925e2d8608c4978083d83d8ae08a7150868b64a7e4a8a56124d83d920d91fc40fcd244f2f8b3ec906c123e3416c19b6560924fb26723bcb4473829b0f5e13982cf05c5723b3467822b83d89eb36c0ffb049ce280856a30d92cc8c142673,0xb60920856a20d924d92168d91979042d6b0106c67ccb8af208d0b05ac2410b06c905f906c92dc9ece7858af2de43706c10b24123cb725fb04b726c2c25d7b05665b9b64fb6480f65b836091e12fd824796ead824bc9b0679b06497ecb709e725c260f65bc36493648089c17b064]) (by decide+kernel)
def s11d7_4:=s11s 32 [0x69fedc2c8049a91e21a4149391221618e85840f703d429517c45ef0a082041a1470514011083d497b45eb00c8a91e21a414938841a47f]
set_option maxHeartbeats 0 in
theorem s11l7_4:s11L7 s11d7_4:=s11g7 (s11h 535 573 [0x6796e0bc2c9b041b045b049ec10427383d958208e724daedb6fb7b2dc970542c123f386d76db7da2b924796fd822084f64bfb24426b27b04116c125db0541b2dc467b071a20249215a89222d82039c1041b24145ec97c1041450124260d8248209b656092021304545466083d9af051649ec9106633042b04906c106c116c124,0x277ab3ec12738a0d832f94e9ce808a08828716ce6893e9be82cd82175f628f648aef9c506c23d33d0ef4075e22a1e60f64922bcb4f697e820a15b36093d8bd824af608ae24bb75a57a2160b5cf66b545951735c10512c3ce45405fb7059ce7d9cf0b23cb7505273e785a91e5beba8cf1499e7edc24126605921af9c5ec1ecb70,0x1662a47ccbacc96ab976f39cc17fc79c19cc67cb9507392e33d41146c570b67c125e04ba5fa7fa25e821359]) (by decide+kernel)
def s11d7_5:=s11s 32 [0x14104215d46c8390a234420a8090826a423e8a91e20a5fbfb7ee22c8b1f341021aa445889a540d222c8efdfb96488dffa1ecb1177d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_5:s11L7 s11d7_5:=s11g7 (s11h 723 130 [0xa0aa60aa20a9e0a9aa6c2c26d823c802a5890a92087206e629da3d02a382a2a42a182a0bb10a7e0a7a0a760a720a6e0a6aec1105701b88af428f8027f8b09f206c0fc170a660b23cb716c2c67c0a620a5e8e22080852d02086ba6fa04fd16014ac08cf85290b608527058b609ae580525052308f60b85210051f0cf144b72d9f,0x8e164c1644052d059b6037910e848215142163c73c42c6a3e702c3829a8296840406ee23d0a42042818b90b160b12010385877612e8140420161405830815d45f60581057f057d470af60af276c06ea23fac4170aee0aea0463c4b72c0ae60ae20ade0ada0ad610ad20ace0aca0ac60ac2042af82ae82ad82ac810a9e0aae0aa,0x308174458173c173405cb04814fdd823b8591017259cd6814445820585390171c17140920170dd858b6080817041603cd242dfb382070a6eec125c410b7a02d98b0b760b720b6e02da841b2b06f6f6885b31cf0b620b5e123e44b70b990b5a02d582b682d48442d382d282d182d0810b3e02ce842cd82cc82cba42ca84139f9c,0x154414f5210ec0df4edb7f43a2af0a46028c828595c2f682f585c02f482f380bca1e785831b9615eccf8178c17852177c176c03d8580579054f0cb4900bba0bb60410bb202da82ca842a6829dbb0b0aae0a7e069a33e175c145c1425d82093d824b883d817545f60924f64c70412da0515160d82070b26ecc68144c20174c058,0xc22ec10b0c1e8f233e183448081c2afbb049710430580c128e17c414c4166c1634057f055d078531038112e17b5d820921633e181c1814017bc73c2c2978301830080afa0ab6f70a5e06fe240bfee785fd05fb009217e40859901c2acbb042c2cea38cf85f7124d824e702fa82f982f882f7b38216dc165c2e6e162415ec154c,0x16c0b760b4a02b282a180da1474143c18b4062b085862906270b605ed062508623062176061f482fcf0c3a030d830c82b6830b82a280e5eb85bf05b905a305a1058f09b858b05810563056105414f60838323445f0a4a028d8286a7b2430a8309a410]) (by decide+kernel)
def s11d7_6:=s11s 32 [0x49a97e191fdaa4788297efedfba4e897ec1b70bf3d12fb86878f441160b00811689e45f508945f31fbf704bf20b77f6197ea9121ec45f44dcb0897f]
set_option maxHeartbeats 0 in
theorem s11l7_6:s11L7 s11d7_6:=s11g7 (s11h 316 791 [0xce54e8082a160ab54107b265f613a306c2746173982a26e0d1445151b04042c245987528fb041b042d5b0975df447b267f43774e79530d9f24b72e404daa28776c36e705bd82162a1b9b64b6a41af6086e29af9c57693268d94f0c9892086e2d9310b5151b04450b01ecd716c135c5b04d7ece78313a07c9dec125c1688582c7,0x3395b0fb0974a1d1092c64db04903fdec525d0135cb2c2647a02160d943a4d925683145910ecdeca9d12e7d922e7046b01bba349bdec2c192c9a5d5ce53e85839c102c2b01e7049]) (by decide+kernel)
def s11d7_7:=s11s 32 [0x51a1df607efb9c3f7dce18347f7fc7a2250423641c8511a2fdfb825fbf720819048a5fd4882fc35a122641e07edcd223446d227b4104747f]
set_option maxHeartbeats 0 in
theorem s11l7_7:s11L7 s11d7_7:=s11g7 (s11h 593 790 [0x100902309054c7438c042c0d5e0d5a0d56eca206102300d1e0d060354835383528351a8918ebc86a1069f6be91e5b821a741a6c1a641a5c1a541a4c1601a45450c1b03f24347867cb7ec0d1a0d160d120d0e0342824482191f6f212e2b87e0bc341882191fd819ecad81a040d820258679764819fc1c32e833e8d70cce00cb25,0xe0dba0d96ce5023a086486b506e1a44a7a2bc34480db60db290dae0daa0da60da20b2cf40dc03678365835983668343b381b2c0d9418ce7738248365083043588924e7c342840d5e0b66c0d92ce063100932d9f7a024e726861fdec8e91e5b81b1c1b141a741b0c01b042086bf3fe86bd06bb06b906b706b506b308961ac406b,0xf868d01b8c0cfe310d520d320f1c970438184b0af43808370bf7435d835680d4e0d2e0ffdd25c36dbb33886ff05806fd006f906df1cf0bffd25d0df60352834abdfff490df20dba2437b837a88e1bcc25f6500324378835c843558351834983c7ec17fd0d5e2435b83458377837683758374836583738372bb0dc0dc60dc20db,0x1cbd24d92530cd919ee33e06a78d501cb4396c76d8edc18872d072b0729072707250b87231b80971e1c8421c7d6f21c741c6dd86e2080858071907170361bf608273c2c8f2dd511cb83038a8389a384ba326c2fb0dc44388ade5c9b0b56c127381c3d9c0db6038683678038583848127d18707070d3a0e0a243608370d360682,0x371ec2c53072a8c4d703e1dac1da41d9c20226fd85876507631ea353472b0ed8183d81cac1d842e1d7c1d741d6c1d641d5c1d541d4c1d443220820820921626e02088ae1d3c14838e6b0cd719ec353872b8ed9183d82528cd8181d341d2c1d241d1c6fd85874507430741073f01cf41cec1ce41cdc1cd41ccc1cc4]) (by decide+kernel)
def s11d7_8:=s11s 32 [0x3bc6013f77ddfbdf14110519fb4f7f120894108d907214214d11c1436d1a50809082fdfd865faa5d8913f8a3497b641c8511a2fc54e6f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_8:s11L7 s11d7_8:=s11g7 (s11h 835 194 [0x854703b980eb20eae0e720e6e00e2a0736501179715cf70f0a918e4c872b01e44121e078f078d561e2c0785078789078701e151c3bda43c1839e5878108771077f077d6703aa83a9839a8399890e2610ae41cc94044f790ef600ef203e42c91043a8838731072f76480777003972f633c3ba8ac0448f20773077147ec2c3b794,0x340b87cb07c907c70ee121dd82f088a073e033a21461f143fc3e0803df80f7a0f7602c3dc80f6e0f6a1d7010f6636c03360f62ec0f5e0f5a2cefe0821b887ab07a93b8066407a73bf6081e95d81e8dd81e841e7ddfc032e03cd8b00f328fc70b032a35c0f26ec43ad8439e839d818e0e74a022e0ae1fdc1043caa38256079307,0x840e840d840c84098440b840a9dc10260f96034e1022101e04068405810120403b7f88031220041ffc1f7c1f240694068c27d7fbb8527065705857b07df07f907f707f507f301fc41fbcee1fb41fad9c0aea0a9e0fd20fbe0fce0fcaec10fc60fc20fbe0f8e0fba0fb60dc0d080cf803ec83eb875c3ea843e982c43e8a7f881f,0xf1c42684b0910579074e035aec1109677d78200c00e94085270580849084702204c1f3406ac084508433b855708130210420fc20f420ec20e420dc20041ffc1f8c1f84083508330831082f082d0b882b008290575055507b307a5066d053f0066d05853f04e90489044703a303a101a9108311104e8f104a1b7104691042040f,0xe641e1dcc0ae0eac06c4220c217c2204087f02e20cc205c21f49f10f617702c10f210eed788750217c213c21cc08450221c421bc21b421ac21a4219c219420863086107ef0c7c389842f9dc42c835285c41cb7f87e504973fc3d4a3fee1dc41af1090752035e10ba10b623821641a8c2e20dc215c2155d9cf10a610a2109e100,0x41dfc04599dc03861162ce0920841086e070422bc0d822b422ac08a90ee0588a7008a508a30eb83b822849f0fde113e1107e0fd2044e8387d301fc44d844c89110a0354a441e9dc03c705717075a0366112e112aec11126110604488b07735e088f088d088b088948887079907150885085f3b86a7020ec201c1f9c1f441eac1,0x611ae770b0f6a046aa446981092103e039a35c45d846884678466846583ec8045d81132111610ce10b6108e103a0fb20fae03961dc46484228463840bbbf87d70230c22e4088c5022242194ee0724088090820205cb6b803af01c7008c308bb02206c08c108bf3b87d508bd01c5022ec08b90088870863088206422dc22d41f5,0x11fa11f611f211ee05c47a82c0e988f2dc9b040683f6833882e7822581d980e8880188f308f108ef08ed08eb08e907a707b708e708e5022c408a508a30226c223c223421ac21a42174080b07eb07b707b501e9c066f0173413ad21244123c11240ec4073c408c911c6115e11c2111be11ba11b6911b2106]) (by decide+kernel)
def s11d7_9:=s11s 32 [0xa09f049a97ea848a7cbd82c60c380c7e5247ad907214468819048bc412e1d06ba02250423641c8511a202420bf0c8a976f0d2bf80376053f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_9:s11L7 s11d7_9:=s11g7 (s11h 767 235 [0xce057b021615ec092d1ff8e24a4248c249c2494248c245c4892106f3120eec10b0af200af20123e048e848da3891909170b603b70b589dfc171ec17c9ae5960915091347506c1222121e8e5a876f008a702434242d1c48484839db01da85ac445784828104572c2c104818480847fa3a8230c22e43ae0884f08833b8155ddfd4,0xc31f382574256d58959088255c2162554252c1c54254c2544253c7fc4a6812968e251424e4249402091b0913090f47fdc2b6783bb289490823cf128e2c485847f8441a3e23e4057d7b922514489430941071501c2c01dc97b19e24fc563b823dd20859211c9127a12761272124612329824dc24d51c4918112661262125e1212,0xf18889734789710db896f4896d01b836085802010093d001ff0896b0969028d82171f391c4b3849b8ff896509290887123e03fa0b114e0114ece05810258407077e5044b1838982c1119f58ee08fd022eae0858211c4b084a5a3893b0927091d09150911079900ef4a24342404213c1e6423ec057f078ae2e1c4c252c24dc257,0x4d384d280f4612c0644d184d0bb01058133ece0704c0840f622c1ec12fa133a1713361332132e132a0e6e16264c22e09930c9b8675085d3088ae264407093208a2078604122b06098f098d098b098909870985089830981067308583097f097d097b097909770b89751b8067305858304ef049767e11340f040814080c570ca,0x13920e09c709bd07122201e481098132e131a13160109e117573dc4de83c381609c509c34be2704225f409bf760789bd07826f41c4d8844dd8244dc84db8b121e1097e41e3810884da84d9b3826542624261c0220dee489b1009af01e47135a12fb01e28107bb19e26ac4be098548273c4d4bb1dc393d8208340264c09830f7f,0x279c279449b609e37609209cd009e17608822105cc8822089d709df027741c4eda4d746c110b0901e7810f804ec813460f420113aeece78591e5b89d502274c226841e7c3cfec2c8f2dc35c13a224efe0cf3e9f84c88af05af0164889cf02734272d6e3ae267c1e6c06c90592271c470796042a04c78477117573dc4b0497c41,0xe70112bb04f7b5c1b044ed84ec84e984e8811185789cf09ed09eb08496275c27a4]) (by decide+kernel)
def s11d7_10:=s11s 32 [0x217e5753e390a2105404841352fc8f864faa01f6191a8c191a30191a10a8a74320a11f88947be215238a9c1a342c507214404840fef7d5067f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_10:s11L7 s11d7_10:=s11g7 (s11h 704 1272 [0x82a16ad9260c1b161bad21d244990060815e930739cf045e475d642e383970ffd1cc7a8dbace7073820d82027f83163867a299c30f5163c34b74861a763041e6f60896280c6c324b75479ea6d8fdd458e6ba37b0542c8f4811a6c345d50dc1662d9f78ff01acc598b31417b15db3e5183f30cd7ec2fb2463cf5c739f28c450b0,0xbec1c4c7a90c1268125804fa63d46dd739339cc1dc18cf9e0aa0c12c349182490247563cfa93045bf660592a0a8d9eaaa311ec2c122a60a8a58c1b0121899278fb0b1254a1a93d9cf892a32fd85b3423d2dd8e6ba0904179c41d01047e5ecd7ce1b9af39a4eabc43047a02ccb1820a86e2206faa084da6fb66450e3afd9ff0f3,0xd8e7d43dd1a247d85cfb012c838f42c2c29318b647f1409718a39c6446009540840c61d6fd2c0fe1a06339c6778c16724ce54bf56567396c12ddf0418292b938f651825300a302bb0d771ce7cf133d175775f86b68d6d18c6430179b08c1288008a0f752f40b4fd2739cc16aa1bca3159cc5422f75756618f30c2479ef30f5d4,0x3c4be7d422467e8d3f43dcf65f7b07b0b50556a939c21c6798e7fdce38a07d858438cfb1a5efbb7ec9ea36082a3d85ce62d8778d9719300c9d407c70c130812f8052a5f5d67317098a97cf9317a9d8337d951d53d75d89d8fda5462b8bbaaefab3996a6ba8100316c104dd1b0a3012e8198096718c97441d63d05fbdec925412,0x3383ed595109039609f0367872fd93cc8c13685e25f0d341961ba6ea68353d55d73d179daac64a8209ad8ba2a4ce91c15da450cf61b383a6f67]) (by decide+kernel)
def s11d7_11:=s11s 32 [0x1feb204840c0eb1fd047de217e390a1ddf790048e1046a8e101d286c8390a2345f90d4af23201046604d9fa991e882f91f048d7c2910a3c7ef7e8067f]
set_option maxHeartbeats 0 in
theorem s11l7_11:s11L7 s11d7_11:=s11g7 (s11h 552 986 [0x65e165a165604c062b2c778e9f18361bccc7db82b25d921e03165210e1500c4f7859385b2a1180b1f0b19760922c742c942c8c2c8439c163aec135ea2182c7c02c75d9cf0b7ac64796e2c6c02c6408583d8315a62787518c5508453a852badfae230ca022c2c2c159c406a319ae0b170822c542afc2a7c0a991fa31ec2c45c94,0x7e1fd8808c16c2ce0b5f03ff11905ae859a8596bdc901045ad805a5bb2405a7805ac816ae090e2cad1c116aa245a9bb0dc1244bf16a205a7838b4d0b4b06f202d242587159a013b46120f50e99181b8b473ffec13a2ec10ee1d383a747217f7fc59f859ea4059db9e5a3c357896e2ce520b370b3547ce53c326c2c1666016621,0x7e707e705bc8d707fe0824941f95efdbb4a8c3716ee16ea16e616e22447b0416ce12460fbe37296182dbc28f8c916ca5c608b6d059b60d2630b16c16d616ce040fbaec116d20484673c43707392f48e98182b91e496e5c8b67036092107db023e34d0634a0c901238b31022be705b28382d8dd82d3402d1c0b370b2f024b8b61,0x85d585d485d385d2a5d38ba30ba10b9f0b9d0b9b0b990b970b952bc67ce704e78b93136084bfb15f2f20cfac57578b7f0ad5024b41fc41e5ff60858b910b8f122e34161ff0fdef715a6068d1f61b81b9ae2e2c2e242e1c2e142e0c27ddd3b470c4bfffe02dfc6bf6082df41c44048385bd8105b5849483f48dca3c62d1c09270,0x176e176a1766ce0ae309fb024bc1fcd3a7bcfa5e0cec188bb1022494e0e9d1cbc5d785d6]) (by decide+kernel)
def s11d7_12:=s11s 32 [0x1fb2827e23c7a2082abf0286c210380894108d97efdc72fdfb94468bf20aaff8091c04791a244086aa100d26205911a709517f80fa0b01afd93d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_12:s11L7 s11d7_12:=s11g7 (s11h 861 752 [0xa33f46c70da21dbe2f942f8d1daf45b884b05ec85f085ef85df8177a172eac5ca815ae17ba191d93d17b6059d85ec95e0bd70bd548bd3760bd10bcf0bcd760ae7670456c46d90e405e585e485e385e2a45e185e0a45df85deadc59c95e092f9067d6af041776116729245dca5c116721057284fe85e24c41fd49c36995d48fb7,0x303c30342582f642f0c0bc10ba3562e840c1b0c190b7531c36846305c3054304c30442dd4303c30342e7c2e740c0b48c090c070691080107ff0af180a0b6dd0601860085ff85fe85fdbb043715d6568460bf90bf70b730bf576486e2ba4ac68da118bf30bf10bef0bed0b73058b3b0be10bdf0b9b0b9902fac2fa42f9c2dc418,0x46310c310421c60885f6a392e30fc30f430ec30e430dc0c3508af18662feff86fd82160c50c061886178616a38b3b0b6f48a0107f906d702e30ac187a1b8220d87f0c68075808ae5830a4309c30942ddc2bb427fc24cc1fdc1b9c1b552a2b7c308c2e0195c6e30840dba2f64630cfe1b1a368074e8c15c183e183a8e2dbc2ddc,0x31b431ac086e31a4319c31942cf5320c6303185cf18be2c62e85798578850184f68126a5ffee1b64a6d87e0d9a1848c455ff18b6062c862b8447fe313c26e3154314c3144313c31340c8adf48c4b0aef09eb06eb06430098c33f46c40f3fd3a31892188e188a188618823dc60e860985f785f185e38178a174e9174a00dd262,0x15ea140a049b93e1e1b6cb9c3ec6cc8c25c59f86248623a45a7864b864a819261922e78c8f1632351e322c25b8c8948c870c857606ed064518c33f06c40d9a1d3a3190619021892188e188a03c60f860a85f885f285e581792175691752167a188a118fe18fa18f618f2915ae57831dc31d5231cc31245f8c470b910c71031bc,0x278613860c85fb85f485e681766918b60195e119195a0dbe53ec6cc0c5b286558f7185a0d4a17fe71d240e26e0c3f0c3d0b4706dd0ca90ca70ca51cf66462bc6518632862680e5f97fc0dc0d4617fa8e48309422f9c48b530ca10c9f00c9d0c9b06effc115ee064cb9e1bbcc40c6418640859f859e8438c170bf347243ffdff0,0x665857d850881276100e126c1936190e18aa18a61852183617f217d6179e05daa5dff8caf00c87120cc973c6638662bb0661a5e330421e6e321c32bc01b84a7d8d9818c670c5101e30bc1a9c3004e3a4bdffec10e755e32fc05fdff195e168e065eb38232ec032e473c65b857c85078449cb7ffb84bc9b065a86598658864286,0x26c166c2d831f60cd9760858b0103083ec1049e84585186e30ec335c0cd5031bc31642131c92feff8b910c5b76088cd317fc463f838c7d0ccb0cbb022424334520ae19033ec65fd961d3c3064e8bffff7fcd7193effe31b431ac315c230c52e3a2f82f442ee522edc086e333030193a7fe0ccf73c4386a90c0347245af866680,0x35fb0652b3828bc07d0d81188360aae9af9c0bf26086482328c22d551f6e6b89ab093f084b0775121bc417dc220cdd087019b60370b]) (by decide+kernel)
def s11d7_13:=s11s 32 [0x1b1850410bf6c393e50071e445603918a60901c2fd30380815f8871c8d2c1cbd6a2222f4a0820fe50727dc283951afc7f28d13e4e43de800e3f7edf3f]
set_option maxHeartbeats 0 in
theorem s11l7_13:s11L7 s11d7_13:=s11g7 (s11h 553 727 [0xec19ea0679b5c678867786768675837b82feb386a8d5b184897e33a40b4f030fc30f42e2d6c6b8220ce773c6728b135e1286128210a610a20ef20e1bd417ec6d86b0d5c1848b4701c54213c1e5ff673c2c8f2dc465485ac824d71abc31d719c619c2053d82c90653845abb5c4d68426837980404d81abe301241ec919be502c9,0x1976068684858432868581a061436195e137a129610be0f0a35c05818156060fba17d8342448cb90cfb09bb0783058cfb021cc341dee3414340c32b40b5d0a1709b902016cc0340473c07b15cd31ab230123c92dcb919fe19fa196e19f6136e0f022467d8128e19f2f72467b84d884a2842c83bd837cb5fb02ff8d41ab430437,0x3606898688862d80583850f812a6129e10c20f1210dfa0c0a06c3486ab8c15cbf1a5a167e18e23de4dc62d81a561a5291a4e2c692890197a1a1219fe12a20f0e3ddff8cbd0d2308730d21094700b910363ff12419fa129a1a3e1a3af72468d81b0411a0a160a167e16c1a32ec1a2e1a2af72ffff8208d130d1106fd9ee0d0f07,0x46a982c66486a8bb069f99e34c41aec0d4f087f0d4d078a230d4b12e1634fc6d8331c3524351c34fc34ec34bd4d06a284aa86a183c54a86a08901a7e198a138a12ba10f20f1e1a7aec11a762dc69c869b8661865f85bc85b08584851084e184ad843b83c6837f8430388fb71982138212b210ea0f161a6a1a661a621a5e23c1a,0x61601ab2ec1ad61ad201ec0b7611a720bf0fce07835841c66586b38486844486b285128bfffe1fffb040b7217c69b84e384b0844283c98d118cf70b9103ff242c0e261106f7190e046a886a4869e869a863386b186b086af86ae843f86ad84aa89703cbf242c12be10f60fec106a3a469985a6806ac81aae1aaa125c0bf03c10,0x41ec10bce2aa306c1]) (by decide+kernel)
def s11d7_14:=s11s 32 [0x2b61b38103d06ca10082ae1a23a8790758847044846b62704146211aac9835305885fbee5a4fdf72ce7efda033f7ec869fb6f3d19e080bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_14:s11L7 s11d7_14:=s11g7 (s11h 665 387 [0x89af9c1afa06bd86bc81b0dfb042c90c2623cb70832067e037ce0417033d093616026d80cec4d8582c3dae22020d771be7020a819c811011aea058781d7ec0c22066e01ec1ae6b70dc4d7ec0c1ad70dc64e864193a1735c1106b8b9e35bc589630893070e060c1636c0822509d7199e16c60448bb073835b448179c081e516c9,0x341c0692ce0d650d0b0719a216f6051c844e8385810dce79ae364c0b8836041f00d1d5891e496e2b9608d910d8f0b8376163634028fdd81c24187dcf0dc1b1617114e119f5841d034502f8236241e7b25cac1917c3b10e0d870c882f9c11b0aecae7b05f9d7ce086f9c1b061b021afe07b0430a820d81a0837ece78591e5bc9b,0x2325c325436e402e2dd926bfff1b4a1b2a052086dbb9e24c8423035102f8236d41e46b38686838b110623034f021b8db3760db10daf0b890da30086210834d1601c1b5a06c8e0dab0da90da70da50cdd0b870da30c9739cac21081a5a455e855d86d086cf80c320e496229c2294228c28f43b823674366d5f8d970d950b85036,0x8c950db10da957e36442ca4291412e109c0d5431b431ac374521c6e7a430c85f06e686e5a46e48bfffe2dfc0344c34447b836e41c6e3806e286e186d786d386cb86c7852181ac21a1e18fe18fa16fa01ec3727b35c679812fc64b864a8589851d84b2844f84386a43128441b82e78dbf161fb0421281a9a63c6de86dc6ddb39,0xffe0b4f070dc5c0453a4b0fae02062d0bedffb06ac868cb385f8de10b3f0c6906e0b17760862b00ddf09637740846304290365036323e398f1bb61b71bb2903706c10b006c206b5868ba3a36160d7c035a43454ee230c22e59c1bae162aafe0cd30259c22841c935c2c06e9b3836ac366c0a4702d3c01c1baace0878dd300c97,0x120cd51208a9023ae2488af0de50179c085606da16c90d7ce0de36701b5bb04bf]) (by decide+kernel)
def s11d7_15:=s11s 2 [0x3720fcbf]
set_option maxHeartbeats 0 in
theorem s11l7_15:s11L7 s11d7_15:=s11g7 (s11h 26 1109 [0x30ec5ff6096b2879cf0b23cb71722019ae112d25f710b]) (by decide+kernel)
def s11_d_7:=((((s11d7_0++s11d7_1)++(s11d7_2++s11d7_3))++((s11d7_4++s11d7_5)++(s11d7_6++s11d7_7)))++(((s11d7_8++s11d7_9)++(s11d7_10++s11d7_11))++((s11d7_12++s11d7_13)++(s11d7_14++s11d7_15))))
theorem s11_l_7:s11L7 s11_d_7:=(LA (LA (LA (LA s11l7_0 s11l7_1) (LA s11l7_2 s11l7_3)) (LA (LA s11l7_4 s11l7_5) (LA s11l7_6 s11l7_7))) (LA (LA (LA s11l7_8 s11l7_9) (LA s11l7_10 s11l7_11)) (LA (LA s11l7_12 s11l7_13) (LA s11l7_14 s11l7_15))))
def s11_x_7:=toC256 s11_d_7
abbrev s11L8:=LevelN true s11_T 8
theorem s11g8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 7 31 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s11_PM s11_QM s11_C16 s11_x_7 Wp hs=true):s11L8 Wp:=levelStep_fast (nx:=s11_x_7) hs s11_cfg s11_l_7 rfl h
def s11d8_0:=s11s 32 [0x2015d0d80e050340414020406a047c060a80910f01a0284e09074022c16031c0830a7c189168fc607f40040a0b2bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l8_0:s11L8 s11d8_0:=s11g8 (s11h 1146 34 [0xcc541b23ede665c64dc5417f3d5d423c75d4de73b716dcd719ea31f32e32b3395117aca8ae2b9c8fb716739ce73175935d437523e7efdbace739ce739ce739c7ace7316739ce71eb39ce76eb39ce54d750dc56628cc9ce628abb65bc782b2ea228a0b3d5cb0935d4375991f6e02b2eaafcf535d4375b7515982f15c541b2de3c,0x1d83d2bd45d057b16dd48f273167316653a34e960d81f95e3057099ae13266ebad1559d2c7b2dc8f254266b8930dc5982351f4598034ef54521d23d25d24104b723fd749b184e739ce739e375bed1664c9eb84c99bace65b50f51f58f5ff6df7e748e184940324b8f5276eacf8a2ebace72b9c8f0dd673b7950dc98a4c598b39,0x8a2229de93d82448fdf97a335c67b0d0a18228a8eb8a6baa4ce8a3d7a59b83d96e4782ce62ebce7cd37d9ce69fb13ab39cc5143746abed3eece90430412dc8f28065d0cd919da3273101195092d75d6739983bdba4a0cae199a338473d91ea5b9b939ce73992e93e94ea8ec6ec7ed4eeae91032886618cd7184c9eb84c372dd8,0x6930d3b18a38c954c6aa0c529d2bd1597499bcfdf66510cd7110bb75e7f1a57bad5067d0dc5273bddf9d273264cdb26fae3b8fb93bf3a1183104b723cd72e866c0cf11a2034946988d3e18a28cc69ad7a27e2e586f398f647e848fb05f3d91ea5bebce628bad1addfdd2586560cca19c8340c68b8d9faeb3d691e5b9b939ce62,0xb1ea4ede6af266b8a4c9bcd36cc9c3437d65d994032a464e577374dc82190632a865d0c104b723f38830d1e1a783b7d53184ace66bcc23d59d22c6168398660cde19fc345869a8d4b1cf647a96e6e28a88eb440b01822834cc62ecf0dd676d23cb7d759ce73995e96e893ac7b1fe777577cf491192431934066c0ce419dc341c,0x8760c412dc8fce2a035b4612294e8b8e8a6eb33777cf491194032c061d039cc7b05d481aca39ec8f52df5c2541b6cc0ef61c63051c6b20c5d9faea47b323cb73759ce7333d35d55d6bd99da3d4fe420c27c6500cb0198e332066c0cf31a0a3051c1a46349069e0d591ab435c06b88d7f1b0e3959cf5e64ba4fa6f32806b336c6,0x919cc79e1fc379ec8f52df5d681b0230568afa51e891632586570cbd199a341460d96fd86182b8b86eaad991e5bebcc521d253753f61f6676f77b7486192232a465c0cc81a003ce2c83604612ebed059d989baeba99a398840d457b16dd48f56f3498cba26eb314d74697eb7f67d79d99a633747395dc5de5dfbd2546520cb41,0xd9391d5b3d5995ea6e8dbaefb63b67a4cae1a96c359e6eede902320872500cb81c9ae33b067f8d0e18a5ba9ae9e8c375506ae8ddfb1236a06dc8cdf17c1b0673d1d]) (by decide+kernel)
def s11d8_1:=s11s 2 [0x112283f]
set_option maxHeartbeats 0 in
theorem s11l8_1:s11L8 s11d8_1:=s11g8 (s11h 63 507 [0x249e8892a390b419983373ac62423ec6146cf0fb05f28d9cc8f2df5c0ff587471747e77ef427861f8311e1eba9e35bc6c10d9b1b743959cc8f2dcdc]) (by decide+kernel)
def s11_d_8:=(s11d8_0++s11d8_1)
theorem s11_l_8:s11L8 s11_d_8:=(LA s11l8_0 s11l8_1)
def s11_x_8:=toC256 s11_d_8
def s11_d_9:=s11s 1 [0xff]
theorem s11_l_9:LevelN true s11_T 9 s11_d_9:=levelStep_fast (nx:=s11_x_8) (s11h 18 34 [0x139ce739ce739ce739ce738f]) s11_cfg s11_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L:LowN true s11_R s11_T 10:=lowSearch s11_B s11_l_9 (by decide+kernel)

def stop_T:Nat:=0x1515151b14141408
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,2,10),(4,2,18),(5,0,32)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0xff00ff00ff00ff,10,[5,4,1,0,2],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xff00ff00ff00ff,10,[5,4,1,0,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact stop_s_0
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[3,10,12,18,20,26,28,32,33,35,36,40,42,44,48,50,52,56,58,60],[0,1,2,4,5,6,7,8,9,11,13,14,15,16,17,19,21,22,23,24,25,27,29,30,31,34,37,38,39,41,43,45,46,47,49,51,53,54,55,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[8,0x400,0x1000,0x40000,0x100000,0x4000000,0x10000000,0x100000000,0x200000000,0x800000000,0x1000000000,0x10000000000,0x40000000000,0x100000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def stop_QM:List Nat:=[1,2,4,16,32,64,0x80,0x100,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000,0x400000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 1 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def stops:=Packed.states g_in6 g_bank 10
def stoph:=Packed.hints stop_code
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=[]) (stoph 0 4 [0]) stop_cfg (LevelN_nil true stop_T 9) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 1519143655352570888
def wit : Circuit := ⟨[⟨.or,[4,3]⟩,⟨.or,[1,2]⟩,⟨.and,[2,1]⟩,⟨.not,[1]⟩,⟨.and,[5,9]⟩,⟨.or,[6,0]⟩,⟨.and,[7,11]⟩,⟨.or,[0,8]⟩,⟨.or,[2,6]⟩,⟨.or,[12,10]⟩,⟨.and,[13,14]⟩,⟨.not,[16]⟩,⟨.and,[17,15]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 34) (p2 := 35) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133792__k13

theorem PEqualNP.Outside.V_meta_133792__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519143655352570888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519143655352570888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133792__k13.upper, PEqualNP.Outside.V_meta_133792__k13.lower⟩
