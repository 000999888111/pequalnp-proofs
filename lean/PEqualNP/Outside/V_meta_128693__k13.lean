import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128693__k13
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
def w0:=0xf0f0f0f0f0f0f0f0
def w1:=0xaaaaaaaaaaaaaaaa
def w2:=0xcccccccccccccccc
def w3:=0xff00ff00ff00ff00
def w4:=0xffffffff00000000
def w5:=0xffff0000ffff0000
def w6:=0xcccc0000cccc0000
def w7:=0xfff0fff0fff0fff0
def w8:=0x8888888888888888
def w9:=0xcccc0000cccc
def w10:=0xf000f000f000f0
def w11:=0xff00ff00000000
def w12:=0xf0f0f0f000000000
def w13:=0xffaaffaaffaaffaa
def w14:=0xf000f000f000f00
def w15:=0xf0f0f0f00000000
def w16:=0xf0fff0ff00000000
def w17:=0xaaaa0000aaaa
def w18:=0xf000f000f000f000
def w19:=0x5050505050505050
def w20:=0xcccc8888cccc8888
def w21:=0x3333ffff00000000
def w22:=0xff00ff0000000000
def w23:=0xfafafafafafafafa
def w24:=0xffffffffcccc0000
def w25:=0x5500550055005500
def w26:=0xeeeeaaaaeeeeaaaa
def w27:=0xfcfcf0f0fcfcf0f0
def w28:=0xffccff00ffccff00
def w29:=0xffffaaaaffffaaaa
def w30:=0xf0a0f0a0f0a0f0a0
def w31:=0x5555555500000000
def w32:=0xc0c0c0c0c0c0c0c0
def w33:=0x3322ffaa3322ffaa
def w34:=0xc0c0c0c0c0c0c0c
def w35:=0xf8f8f8f888888888
def w36:=0xff50ff50ff50ff50
def w37:=0xf0f00000f0f00000
def w38:=0x3030f0f03030f0f0
def w39:=0x4444444444444444
def w40:=0xfff0fff0ff00ff00
def w41:=0xcc00cc00cc00cc
def w42:=0xcccccccc00000000
def w43:=0xffff000000000000
def w44:=0xfffff0f0fffff0f0
def w45:=0xf0f00000f0f0
def w46:=0x2222aaaa2222aaaa
def w47:=0xffaaffaa00000000
def w48:=0x7777777700000000
def w49:=0xf000f000f0f0f0f0
def w50:=0xaa00aa00aa00aa
def w51:=0x88ff88ff88888888
def w52:=0xa0a0a0a0a0a0a0a0
def w53:=0xfff0fff000000000
def w54:=0xfa00fa00fa00fa
def w55:=0xa0a0a0a0a0a0a0a
def w56:=0xf0f00000f0f0000
def w57:=0xccc0ccc0ccc0ccc0
def w58:=0xf0fff0fff0f0f0f0
def w59:=0xffffff00ffffff00
def w60:=0x3330fff03330fff0
def w61:=0xf0a0f0a0ffaaffaa
def w62:=0xff0fff0f00000000
def w63:=0xff0fff0fff00ff00
def w64:=0x3300ff003300ff00
def w65:=0xcc00cc00cc00cc00
def w66:=0xffa0ffa0ffa0ffa0
def w67:=0xf000f00000000
def w68:=0xf000f000000000
def w69:=0xfff00000fff0
def w70:=0xff000000ff0000
def w71:=0xfff0fff00000000
def w72:=0xafafafafaaaaaaaa
def w73:=0xf8fff8ff88888888
def w74:=0xff000000ff000000
def w75:=0xffc0ffc0ffc0ffc0
def w76:=0xfff05550fff05550
def w77:=0xffff00ffffff0000
def w78:=0xc0c0c0ccccccccc
def w79:=0xf000f00fff0fff0
def w80:=0xff00ff00ff00ff0
def w81:=0x5550555055505550
def w82:=0xa0f0a0f0a0f0a0f0
def w83:=0xcc00cc00cccccccc
def w84:=0xddcc5500ddcc5500
def w85:=0xfcfcfcfcfcfcfcfc
def w86:=0xff00ffaaff00ffaa
def w87:=0xff000000ff00
def w88:=0xf000f0f0f0f0f0
def w89:=0xffaaff0000aaaa
def w90:=0xa0a0a0aaaaaaaaa
def w91:=0xf0a0f0a0f0a0f0a
def w92:=0x3333777700000000
def w93:=0xaaaaaaaa00000000
def w94:=0xaaffaaffaaaaaaaa
def w95:=0xafafafaf00000000
def w96:=0xccfc00f0ccfc00f0
def w97:=0xdcdc5050dcdc5050
def w98:=0xf0fff0ffc0cc0000
def w99:=0xfafafafaaaaaaaaa
def w100:=0xfcfff0ffcccc0000
def w101:=0xfff0fff0f0f0f0f0
def w102:=0xffffccccffffcccc
def w103:=0xffff00000000
def w104:=0xff00f000ff00f0
def w105:=0xc000c00cccccccc
def w106:=0x3f3f3f3f00000000
def w107:=0x5555000055550000
def w108:=0x8c8c8c8c8c8c8c8c
def w109:=0x8f8f8f8f88888888
def w110:=0xaaaa0000aaaa0000
def w111:=0xaaffaaff00000000
def w112:=0xc0c0c0c0cccccccc
def w113:=0xc8c8c8c8c8c8c8c8
def w114:=0xcc88cc88cc88cc88
def w115:=0xf5f0f5f0f5f0f5f0
def w116:=0xff30fff0ff30fff0
def w117:=0xfff00000fff00000
def w118:=0xf0f0f000f0f0f00
def w119:=0xf500f500f500f50
def w120:=0x3030303030303030
def w121:=0xafafaaaaafafaaaa
def w122:=0xcfcc0f00cfcc0f00
def w123:=0xf0fcf0fcf0fcf0fc
def w124:=0xfcf0fcf0fcf0fcf0
def w125:=0xff00fff0ff00fff0
def w126:=0xff0cff0cff0cff0c
def w127:=0xfff0ff00fff0ff00
def w128:=0xfffff0f0ffff0000
def w129:=0x55005500000000
def w130:=0xfc00f000fc00f0
def w131:=0xff00aa00ff00aa
def w132:=0xf0c0f000f0c0f00
def w133:=0xf5f0f5f00000000
def w134:=0x3232fafa3232fafa
def w135:=0x33ff33ff00000000
def w136:=0x7770777077707770
def w137:=0x88888888cccccccc
def w138:=0xaa00aa00aa00aa00
def w139:=0xc0ccc0ccc0ccc0cc
def w140:=0xcc0ccc0ccc0ccc0c
def w141:=0xf0f03030f0f03030
def w142:=0xf0f05050f0f05050
def w143:=0xf0f0f000f0f0f000
def w144:=0xf0f0fcfcf0f0fcfc
def w145:=0xf0f0fff0f0f0fff0
def w146:=0xf3f3f3f300000000
def w147:=0xfafafafa00000000
def w148:=0xfca8f0a0fca8f0a0
def w149:=0xfcecf0a0fcecf0a0
def w150:=0xfcfff8ffcccc8888
def w151:=0xff00ffccff00ffcc
def w152:=0xff33ff3300000000
def w153:=0xff88ff88ff88ff88
def w154:=0xffaaffaaff00ff00
def w155:=0xffff333300000000
def w156:=0x3000f0003000f0
def w157:=0xf000f0fff0fff0
def w158:=0x707070700000000
def w159:=0xc0ccccc0c0ccccc
def w160:=0xf000f00ff00ff00
def w161:=0xf0a0f0affaaffaa
def w162:=0x2222222222222222
def w163:=0x3033f0ff00000000
def w164:=0x30f030f030f030f0
def w165:=0x5f005f005f005f00
def w166:=0x7070707070707070
def w167:=0x8f888f888f888f88
def w168:=0xa0a0aaaaa0a0aaaa
def w169:=0xaaf0aaf0aaf0aaf0
def w170:=0xaafaaafaaafaaafa
def w171:=0xc0c0ccccc0c0cccc
def w172:=0xcc00cccccc00cccc
def w173:=0xccccc0c0ccccc0c0
def w174:=0xcccccc00cccccc00
def w175:=0xf000f0f0f000f0f0
def w176:=0xf030f030f030f030
def w177:=0xf0c0f000f0c0f000
def w178:=0xf0f000f0f0f000f0
def w179:=0xf0f0fafa0000aaaa
def w180:=0xf0f0fafaf0f0fafa
def w181:=0xf0fff0f0f0fff0f0
def w182:=0xf0fffcff0000cccc
def w183:=0xfa00fa00fafafafa
def w184:=0xfafffaffaaaaaaaa
def w185:=0xfcccf000fcccf000
def w186:=0xffaaff00ffaaff00
def w187:=0xfffcfff0fffcfff0
def w188:=0xffff00f0ffff00f0
def w189:=0xffff0f0fffff0000
def w190:=0xfffff0ffffff0000
def w191:=0xffffffffcccc8888
def w192:=0xcccccccccccc
def w193:=0x5f005f00000000
def w194:=0x77007700000000
def w195:=0xaa00aa00000000
def w196:=0xaaaaaa00aaaaaa
def w197:=0xaf00af00000000
def w198:=0xcc00cc00000000
def w199:=0xdc005000dc0050
def w200:=0xf000fc00f000fc
def w201:=0xf0aafa00f0aafa
def w202:=0xf0f0f000f0f0f0
def w203:=0xfa00fafafafafa
def w204:=0xa000a00aaaaaaaa
def w205:=0xf000000ffff0000
def w206:=0xf00afaa0f00afaa
def w207:=0xf0f0a0a0f0f0a0a
def w208:=0xf0f0f00ffffff00
def w209:=0xf0fafaf0000aaaa
def w210:=0xf0ff0f00f0ff0f0
def w211:=0x3030707030307070
def w212:=0x3310ff503310ff50
def w213:=0x3330777033307770
def w214:=0x5050545450505454
def w215:=0x50f050f050f050f0
def w216:=0x5454505054545050
def w217:=0x55ff55ff00000000
def w218:=0x7070707000000000
def w219:=0x7077707700000000
def w220:=0x7350ff507350ff50
def w221:=0x888c888c888c888c
def w222:=0x888f888f88888888
def w223:=0x88c888c888c888c8
def w224:=0x88cc88cc88cc88cc
def w225:=0x88f888f888888888
def w226:=0xaa00aa00aaaaaaaa
def w227:=0xaaa0aaa0aaa0aaa0
def w228:=0xc0f000f0c0f000f0
def w229:=0xc8ccc8cc88888888
def w230:=0xccc0ccc0cccccccc
def w231:=0xcccf000fcccc0000
def w232:=0xcfcc8f88cfcc8f88
def w233:=0xecececececececec
def w234:=0xf050f050f050f050
def w235:=0xf0f0a0a0f0f0a0a0
def w236:=0xf0f3f0ff00000000
def w237:=0xf0faf0fa00aa00aa
def w238:=0xf0faf0faf0faf0fa
def w239:=0xf0fffaff0000aaaa
def w240:=0xf3f0fff0f3f0fff0
def w241:=0xf5f5f5f500000000
def w242:=0xf8f8f8f8f8f8f8f8
def w243:=0xfaf0faf0faf0faf0
def w244:=0xff0f0000ff0f0000
def w245:=0xff0fff00ff0fff00
def w246:=0xff55ff5500000000
def w247:=0xffa0ffa000000000
def w248:=0xffa0ffa0fff0fff0
def w249:=0xffaaaaaaffaaaaaa
def w250:=0xffafaaaaffafaaaa
def w251:=0xffccff88ffccff88
def w252:=0xffdcff50ffdcff50
def w253:=0xffeeffaaffeeffaa
def w254:=0xfff03330fff03330
def w255:=0xfff0f0f0fff0f0f0
def w256:=0xfff0ff30fff0ff30
def w257:=0xffff00ff00000000
def w258:=0xffff555500000000
def w259:=0xfffff000fffff000
def w260:=0xfffff0f000000000
def w261:=0xffffff0000000000
def w262:=0xff00000000
def w263:=0xc000000cccc
def w264:=0xf0f0f0f0f0f0
def w265:=0xf0ff00000000
def w266:=0xc000c000c000c
def w267:=0xccccc000ccccc
def w268:=0xfaaaf0000aaaa
def w269:=0x3200fa003200fa
def w270:=0x3f003f00000000
def w271:=0x50445400504454
def w272:=0xa0aaaa00a0aaaa
def w273:=0xc000c000c000c0
def w274:=0xc0cccc00c0cccc
def w275:=0xcc00cccccccccc
def w276:=0xcccccc00cccccc
def w277:=0xf000fa00f000fa
def w278:=0xf0aafa0000aaaa
def w279:=0xf0c0f000f0c0f0
def w280:=0xf0ccfc00f0ccfc
def w281:=0xf300f300000000
def w282:=0xf500f500000000
def w283:=0xf500f500f000f0
def w284:=0xf800f800f800f8
def w285:=0xfa00f000fa00f0
def w286:=0xfa00fa00000000
def w287:=0xfa00fa00aa00aa
def w288:=0xfa00fa00f000f0
def w289:=0xfafafa00fafafa
def w290:=0xfc00fc00f000f0
def w291:=0xff000f00000000
def w292:=0xff005500000000
def w293:=0xff00f000000000
def w294:=0xff00f000f000f0
def w295:=0xff00f000ff0000
def w296:=0xff00f0fffff0f0
def w297:=0xfff0ff0000f0f0
def w298:=0xaaa0aaa0aaa0aaa
def w299:=0xafa0afa0afa0afa
def w300:=0xaff0aff0a0a0a0a
def w301:=0xc000c000c00cccc
def w302:=0xc0c0c0c00000000
def w303:=0xccc0ccc0ccc0ccc
def w304:=0xcff0cff0c0c0c0c
def w305:=0xf000a00ffffaaaa
def w306:=0xf000f0c0f000f0c
def w307:=0xf00ff000f00ff00
def w308:=0xf00fff00f00fff0
def w309:=0xf080f08ff88ff88
def w310:=0xf0affaa0f0affaa
def w311:=0xf0f0fff00000000
def w312:=0xf0f5f5f00000000
def w313:=0xf0fafaf00000000
def w314:=0xf0fff0f00000000
def w315:=0xf0fff0f0000ff00
def w316:=0xfaf0faf00000000
def w317:=0xfaf0faf00aa00aa
def w318:=0xfcf0fcf00000000
def w319:=0xfcf0fcf00cc00cc
def w320:=0xfff00f00fff00f0
def w321:=0xfff0fff00f000f0
def w322:=0xfffafff0000aaaa
def w323:=0x30303030f0f0f0f0
def w324:=0x3033707700000000
def w325:=0x3033f8ff00008888
def w326:=0x32fa32fa32fa32fa
def w327:=0x3300770033007700
def w328:=0x33303330fff0fff0
def w329:=0x3333000033330000
def w330:=0x333f333f00000000
def w331:=0x3f003f003f003f00
def w332:=0x3f2a3f2a3f2a3f2a
def w333:=0x4c4c4c4c4c4c4c4c
def w334:=0x50505050f0f0f0f0
def w335:=0x5050f0f05050f0f0
def w336:=0x5055505500000000
def w337:=0x50dc50dc50dc50dc
def w338:=0x50ff505050ff5050
def w339:=0x50ff50ff50505050
def w340:=0x5a5a5a5a5a5a5a5a
def w341:=0x5d0c5d0c5d0c5d0c
def w342:=0x5f0f55005f0f5500
def w343:=0x5f0f5f0f00000000
def w344:=0x5f0f5f0f55005500
def w345:=0x5f505f505f505f50
def w346:=0x5f5f5f5f00000000
def w347:=0x7700770000000000
def w348:=0x88f888f888f888f8
def w349:=0x8a8a8a8a8a8a8a8a
def w350:=0x8f808f808f808f80
def w351:=0x8f8f8f8f00000000
def w352:=0x8fff8fff88888888
def w353:=0xa0a0a0a0aaaaaaaa
def w354:=0xa0a0a0a0f0f0f0f0
def w355:=0xa0aaa0aa00000000
def w356:=0xa0aaaaaa0000aaaa
def w357:=0xa0ffa0ffa0a0a0a0
def w358:=0xa2a2a2a2a2a2a2a2
def w359:=0xa8fca0f0a8fca0f0
def w360:=0xaa0aaa0aaa0aaa0a
def w361:=0xaa55aa55aaaaaaaa
def w362:=0xaaa0aaa0aaaaaaaa
def w363:=0xaaafaaafaaaaaaaa
def w364:=0xaf0faf0f00000000
def w365:=0xaf0faf0faa00aa00
def w366:=0xafa0afa0afa0afa0
def w367:=0xafaaaaaaffffaaaa
def w368:=0xb0b0b0b0b0b0b0b0
def w369:=0xb8bbf8ff88888888
def w370:=0xc0c0c0c000000000
def w371:=0xc0ccc0cc00000000
def w372:=0xc0cccccc0000cccc
def w373:=0xc0ffc0ffc0c0c0c0
def w374:=0xc8fa00fac8fa00fa
def w375:=0xcc88cc88cccccccc
def w376:=0xccc0ccc000000000
def w377:=0xcccc00c0cccc00c0
def w378:=0xcccc00cccccc00cc
def w379:=0xcccc0c00cccccccc
def w380:=0xcccc0c0ccccc0c0c
def w381:=0xccccc0cccccc0000
def w382:=0xcccccc00cccccccc
def w383:=0xccfe00faccfe00fa
def w384:=0xcf0fcf0f00000000
def w385:=0xcf0fcf0fcc00cc00
def w386:=0xcfcf0707cccc0000
def w387:=0xd5c0d5c0d5c0d5c0
def w388:=0xdc50dc50dc50dc50
def w389:=0xeaeaeaeaeaeaeaea
def w390:=0xecfca0f0ecfca0f0
def w391:=0xeeeeeeeeeeeeeeee
def w392:=0xf000f000ff00ff00
def w393:=0xf000f0c0f000f0c0
def w394:=0xf000faaaf000faaa
def w395:=0xf00ff00ff0f0f0f0
def w396:=0xf0a0ffaaf0a0ffaa
def w397:=0xf0aff0af00000000
def w398:=0xf0f0f000ffffff00
def w399:=0xf0f0f0ff00000000
def w400:=0xf0f0f5f500000000
def w401:=0xf0f0fafa00000000
def w402:=0xf0f0fff000000000
def w403:=0xf0f0fff00000ff00
def w404:=0xf0f5f0f500000000
def w405:=0xf0faf0fa00000000
def w406:=0xf0fcf0fc00000000
def w407:=0xf0fcf0fc00cc00cc
def w408:=0xf0ff000000000000
def w409:=0xf0ffc0ccf0ffc0cc
def w410:=0xf0fff0ffc0cc8088
def w411:=0xf300f300f300f300
def w412:=0xf3a2f3a2f3a2f3a2
def w413:=0xf5f05500f5f05500
def w414:=0xf5f0f5f000000000
def w415:=0xf5f0f5f055005500
def w416:=0xf5f5f5f5f0f0f0f0
def w417:=0xf888f888f888f888
def w418:=0xf8f8f8f800000000
def w419:=0xf8fbf8ff88888888
def w420:=0xf8fff8ffc8cc8888
def w421:=0xfa00fa00fa00fa00
def w422:=0xfa00fafafa00fafa
def w423:=0xfa0afa0afa0afa0a
def w424:=0xfa32fa32fa32fa32
def w425:=0xfaaafaaafaaafaaa
def w426:=0xfaf0faf000000000
def w427:=0xfaf0faf0aa00aa00
def w428:=0xfafaf0f0fafaf0f0
def w429:=0xfafafafaf0f0f0f0
def w430:=0xfc00f000fc00f000
def w431:=0xfcf0fcf000000000
def w432:=0xfcf0fcf0cc00cc00
def w433:=0xfcfcccccfcfccccc
def w434:=0xfcfcf8f8fcfcf8f8
def w435:=0xfcfcfcfcf0f0f0f0
def w436:=0xff003300ff003300
def w437:=0xff00f000fffff0f0
def w438:=0xff00ff0f00000000
def w439:=0xff00ff5500000000
def w440:=0xff00ffaa00000000
def w441:=0xff00ffaa0000aaaa
def w442:=0xff00fff000000000
def w443:=0xff00fff00000f0f0
def w444:=0xff00fff0fff0fff0
def w445:=0xff05ff0500000000
def w446:=0xff0aff0a00000000
def w447:=0xff0aff0a0a0a0a0a
def w448:=0xff0aff0aff0aff0a
def w449:=0xff0cff0c00000000
def w450:=0xff0cff0c0c0c0c0c
def w451:=0xff0cff0cff00ff00
def w452:=0xff0cff0cffccffcc
def w453:=0xff0fcc0cff0fcc0c
def w454:=0xff0ff000ff0ff000
def w455:=0xff0fff0aff0fff0a
def w456:=0xff30ff30ff30ff30
def w457:=0xff30ff30fff0fff0
def w458:=0xff3fff3f00000000
def w459:=0xff505050ff505050
def w460:=0xff50ff5000000000
def w461:=0xff50ff5050505050
def w462:=0xff50ff50fff0fff0
def w463:=0xff50fff0ff50fff0
def w464:=0xff550000ff550000
def w465:=0xff55ff55ff00ff00
def w466:=0xff70ff70ff70ff70
def w467:=0xff88ff8800000000
def w468:=0xff88ff8888888888
def w469:=0xff88ff88ffccffcc
def w470:=0xff8cff8cff8cff8c
def w471:=0xffa0ffa0a0a0a0a0
def w472:=0xffaabbaaffaabbaa
def w473:=0xffc0ffc000000000
def w474:=0xffc0ffc0c0c0c0c0
def w475:=0xffc0ffc0ff00ff00
def w476:=0xffc0ffc0ffccffcc
def w477:=0xffc8ffc8ffc8ffc8
def w478:=0xffccff0cffccff0c
def w479:=0xffccffc0ffccffc0
def w480:=0xffccffccff00ff00
def w481:=0xfff00f00fff00f00
def w482:=0xfff0f3f0fff0f3f0
def w483:=0xfff0ff50fff0ff50
def w484:=0xfff0ffa0fff0ffa0
def w485:=0xffff000fffff0000
def w486:=0xffff0055ffff0000
def w487:=0xffff0f00ffff0f00
def w488:=0xffff0f0f00000000
def w489:=0xffff0fffffff0000
def w490:=0xffffaaaa00000000
def w491:=0xffffc0ccffffc0cc
def w492:=0xffffcc0cffffcc0c
def w493:=0xfffff0f0f0f0f0f0
def w494:=0xffffff00ff00ff00
def w495:=0xfffffff0fffffff0
def w496:=0xffffffff8f888f88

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
def s0_d_2:=[[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w1,w368],[w389,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w120,w1,w0],[w39,w1,w0],[w1,w32,w0],[w1,w391,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [531]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9404222468949967490
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,128]
def s2_QM : List Nat := [1,4,8,16,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w55,w8],[w162,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w55,w1,w2],[w162,w1,w0],[w8,w1,w0],[w52,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 4 [0x1010]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [786]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 13599952493558414524
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,128]
def s3_QM : List Nat := [1,2,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1:=[[w333,w0],[w166,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2:=[[w39,w2,w0],[w19,w2,w0],[w8,w2,w0],[w52,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [1]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3:=[[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x1302]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 434041037028460038
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8,16,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1:=[[w55,w34],[w23,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w55,w2,w0],[w34,w1,w0],[w1,w0,w85],[w2,w0,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [0x1100]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x1203]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2:=[[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 786453085251308266
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64,128,512,2048]
def s6_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12172289627275438316
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s7_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 16910711687805332142
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,7,9,11,13,14,15],[0,4,6,8,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,128,512,2048,8192,16384,32768]
def s8_QM : List Nat := [1,16,64,256,1024,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x7e0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 169450521589580378
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,2)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(3,1,2)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(2,0,2)]),(1,[(2,1,2)]),(0,[(0,2,1),(1,0,3)]),(0,[(3,0,1),(3,3,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,64,512]
def s9_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,13,12,14,15,16,17,18,19,20,2,3,4,5,6],[7,8,9,10,11,21,22,23]]
def s9_d_3:=[[w54,w1,w2,w0],[w55,w19,w2,w3],[w298,w2,w0,w3],[w165,w1,w2,w0],[w82,w1,w2,w3],[w1,w2,w0,w421],[w1,w2,w0,w66],[w1,w2,w115,w3],[w2,w0,w425,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x8b9b]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 9 = s9_d_3.length := rfl
def s9_d_4:=[[w50,w1,w2,w0,w3],[w10,w1,w2,w0,w3],[w55,w1,w2,w0,w3],[w14,w1,w2,w0,w3],[w19,w1,w2,w0,w3],[w25,w1,w2,w0,w3],[w52,w1,w2,w0,w3],[w138,w1,w2,w0,w3],[w1,w2,w18,w0,w3],[w1,w2,w0,w23,w3],[w1,w2,w0,w3,w13],[w1,w2,w0,w3,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 9) (nx := s9_x_3) (decHints s9_P 42 [0x1102103b7b016b01,0x4a1058012b690120,0x5b101b4b37100b01,16]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 12 = s9_d_4.length := rfl
def s9_d_5:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 12) (nx := s9_x_4) (decHints s9_P 22 [0x73bb964ab8011e0,0x52cba15e010]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 10371948205204082672
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,5,6,7,8,9,10,11,15],[0,1,2,3,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,64,128,256,512,1024,2048,32768]
def s10_QM : List Nat := [1,2,4,8,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0xae0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 12379458371278646220
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,64,128,256,512,2048,8192,32768]
def s11_QM : List Nat := [1,2,16,32,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x5e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 9849522676848167088
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,128,2048,32768]
def s12_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_3:=[[w10,w1,w2,w3],[w8,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [0x2103]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 623758066183571624
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,2048]
def s13_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 255020220199601034
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,128,256,512]
def s14_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_3:=[[w50,w2,w0,w3],[w1,w2,w85,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [0x1320]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 252768386025653122
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true),(71777214294589695,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,7,8,9],[0,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,128,256,512]
def s15_QM : List Nat := [1,4,8,16,32,64,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,4,2,3,5,6]]
def s15_d_3:=[[w349,w2,w0,w3],[w358,w2,w0,w3],[w1,w32,w85,w3],[w1,w2,w0,w126],[w1,w2,w0,w456]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 5 = s15_d_3.length := rfl
def s15_d_4:=[[w34,w1,w2,w0,w3],[w120,w1,w2,w0,w3],[w1,w32,w2,w0,w3],[w1,w2,w0,w85,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 5) (nx := s15_x_3) (decHints s15_P 10 [0x2216301540]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 10 [0x5e14352019e0]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 787579002338282222
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s16_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 646839366466537722
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,2048]
def s17_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 264027556895392682
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,128,256,512]
def s18_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 792082670686178046
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s19_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12158778622231750844
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,128,2048,8192,32768]
def s20_QM : List Nat := [1,2,64,256,512,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 3381691970726276846
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s21_QM : List Nat := [1,16,256,4096,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 646276407923050744
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,32,64,128,2048]
def s22_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 9845581967043758242
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,5,7,11,15],[0,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,32,128,2048,32768]
def s23_QM : List Nat := [1,4,8,16,64,256,512,1024,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x7e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 16918030148870662856
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s24_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3:=[[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 47548002397121704
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(1085102592571150095,4,[1,0,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[0,1,3,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5,7,10,11,13,14,15,19,21,23],[0,1,2,4,6,8,9,12,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,32,128,1024,2048,8192,16384,32768,524288,2097152,8388608]
def s25_QM : List Nat := [1,2,4,16,64,256,512,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,3]]
def s25_d_4:=[[w87,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 1 = s25_d_4.length := rfl
def s25_d_5:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 1) (nx := s25_x_4) (decHints s25_P 6 [0x320110]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 4398639217614986
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s26_B s15_B s15_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,7,13,15,16,17,18,19],[0,2,4,5,6,8,9,10,11,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,128,8192,32768,65536,131072,262144,524288]
def s26_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x20fe0]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 4480157696912046
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,5,[4,2,3,0],true) := mkSlice (w := 2) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (4919131752989213764,4,[4,3,2],true) := mkSlice (w := 2) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (225176545447116,4,[2,3,0],true) := mkSlice (w := 2) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(14757395258967641292,5,[4,2,3,0],true),(281470681808895,5,[0,1,2,3],false),(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,4,3],false),(71777214294589695,4,[0,1,4,2],false),(4919131752989213764,4,[4,3,2],true),(93823560602965,4,[1,2,3],false),(225176545447116,4,[2,3,0],true),(217020518514230019,3,[0,4,3],false),(14355442858917939,3,[0,4,2],false)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(4,[]),(0,[]),(5,[]),(7,[]),(6,[]),(8,[]),(9,[]),(0,[(1,1,2)]),(10,[]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2)]),(0,[(1,1,2),(0,1,2)]),(0,[(2,1,2),(3,4,0)]),(0,[(3,1,2),(3,4,0)]),(0,[(2,1,2),(1,4,3)]),(0,[(3,1,2),(1,4,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,7,9,11,13,14,15,16,17,18,19],[0,4,6,8,10,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,128,512,2048,8192,16384,32768,65536,131072,262144,524288]
def s27_QM : List Nat := [1,16,64,256,1024,4096,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 20 20 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3,6,5,4,8,9,7,10,11,24,20,21,29],[30,31,12,13,22,23,25,26,28,14,15,27,34,40,16,17],[32,33,41,42,43,44,45,46,18,19,35,36,37,38,39]]
def s27_d_4:=[[w69,w1,w0,w3,w102],[w69,w2,w0,w3,w29],[w80,w1,w2,w7,w5],[w1,w2,w7,w5,w259],[w1,w18,w7,w5,w102],[w1,w0,w409,w3,w5],[w1,w0,w3,w453,w5],[w1,w0,w3,w5,w491],[w1,w0,w3,w5,w492],[w139,w0,w3,w5,w29],[w140,w0,w3,w5,w29],[w2,w18,w7,w5,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [8]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 12 = s27_d_4.length := rfl
def s27_d_5:=[[w9,w1,w0,w3,w7,w5],[w45,w1,w2,w3,w7,w5],[w87,w1,w2,w0,w7,w5],[w69,w1,w2,w0,w3,w5],[w10,w1,w2,w3,w5,w44],[w10,w1,w0,w3,w5,w102],[w10,w2,w0,w3,w5,w29],[w104,w1,w2,w0,w3,w5],[w14,w1,w2,w0,w5,w59],[w14,w1,w0,w3,w5,w102],[w14,w2,w0,w3,w5,w29],[w118,w1,w2,w0,w3,w5],[w1,w139,w0,w3,w5],[w1,w140,w0,w3,w5],[w1,w2,w18,w7,w5],[w1,w2,w0,w145,w3,w5],[w1,w2,w0,w3,w125,w5],[w1,w2,w0,w3,w5,w188],[w1,w2,w0,w3,w5,w487],[w1,w2,w0,w3,w5,w259],[w1,w2,w0,w3,w5,w495],[w1,w2,w0,w7,w5,w59],[w1,w2,w3,w7,w5,w44],[w1,w18,w0,w3,w5,w102],[w1,w0,w3,w7,w5,w102],[w2,w18,w0,w3,w5,w29],[w2,w0,w3,w7,w5,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 66 [0x1215b9cb12b3b338,0xc4c4b24c214b9bb,0xb332db3c5b23c552,0xb381b83fb6b3fb8f,0x3ab21ec21dc3ab9,0x3b06b6b2b01b1b05]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 27 = s27_d_5.length := rfl
def s27_d_6:=[[w9,w1,w0,w3,w5],[w45,w1,w2,w0,w3,w5],[w87,w1,w2,w0,w3,w5],[w41,w1,w2,w0,w3,w5],[w10,w1,w2,w0,w3,w5],[w34,w1,w2,w0,w3,w5],[w14,w1,w2,w0,w3,w5],[w1,w32,w2,w0,w3,w5],[w1,w65,w2,w0,w3,w5],[w1,w2,w18,w0,w3,w5],[w1,w2,w0,w3,w7,w5],[w1,w2,w0,w3,w5,w44],[w1,w2,w0,w3,w5,w59],[w1,w0,w3,w5,w102],[w2,w0,w3,w5,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 27) (nx := s27_x_5) (decHints s27_P 432 [0x1072727272442442,0x5e00b82b83e05e40,0x3530d30021126343,0x546003033b1e0440,0x44050035fc321126,0x126292005059b1e0,0x1297210270113282,0x32637b3778821e12,0x31d0a0e36c230e1,0x38bb837bcb37b87b,0xb20e12629231b50e,0x20e1297210270520,0x152658b67780b211,0xb052d033a55c250e,0xb4b858b5b58b0b8,0x2972126925db5353,0x12110270520b20e1,0x72126927330b2121,0x1210270113282129,0x6eb38eb755821121,0x50e389c1212ebbc3,0xa63ea331c53033d0,0xc1212880b0bacca6,0x33b8c0e531c532ba,0x600440ab2c09b7c3,0x3001b8c121200464,0x60044300c52c50e0,0x2c3db7c121200464,0x3e05e451e05006b3,0x11e04bbbac9c42e1,0x797971003e11e03e,0xbcbccbc3e43e0979,0x6001e41e01e41e05]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 15 = s27_d_6.length := rfl
def s27_d_7:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 15) (nx := s27_x_6) (decHints s27_P 38 [0xc0661c607e61616,0xb76c101ab1db1bb1,0x3b6b0cb1b5b4b02,0x9b5c0]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 9840278257957581040
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,14,15),(1,12,14),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,6,[2,1,4,3],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (14757395258967641292,5,[0,2,4,3],false) := mkSlice (w := 2) s28_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (4919131752989213764,4,[2,4,3],false) := mkSlice (w := 2) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s28_B s5_B s5_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,6,[2,1,4,3],false),(12297829382473034410,5,[1,2,3,4],false),(14757395258967641292,5,[0,2,4,3],false),(71777214294589695,5,[0,1,2,4],false),(18374966859414961920,5,[0,1,2,4],false),(17361641481138401520,4,[4,3,1,0],true),(1229782938247303441,4,[2,3,4],false),(4919131752989213764,4,[2,4,3],false),(47851476196393130,4,[1,2,4],false),(12249977906276641280,3,[1,2,4],false),(17294086455919964160,3,[4,1,0],true)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_10
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(5,[]),(1,[]),(3,[]),(4,[]),(6,[]),(8,[]),(4,[(2,2,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(9,[]),(10,[]),(7,[]),(0,[(1,0,2)]),(0,[(3,0,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,6,7,12,13,15,16,17,18,19,23,27,31],[0,1,2,3,8,9,10,11,14,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,64,128,4096,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648]
def s28_QM : List Nat := [1,2,4,8,256,512,1024,2048,16384,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 16 16 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,0,1,3,4,5,6,7,16,18,8,9,10,17,20,11],[12,19,21,22,24,13,14,15,23]]
def s28_d_4:=[[w210,w1,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 1 = s28_d_4.length := rfl
def s28_d_5:=[[w45,w56,w1,w2,w3,w5],[w45,w39,w2,w0,w3,w5],[w45,w1,w2,w37,w3,w5],[w307,w1,w2,w37,w0,w5],[w56,w39,w2,w0,w3,w5],[w39,w2,w37,w0,w3,w5],[w39,w2,w0,w3,w5,w44],[w1,w2,w37,w0,w127,w5],[w1,w2,w37,w3,w5,w44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 1) (nx := s28_x_4) (decHints s28_P 18 [0xb726ab374b5a1628,0x85b4a4]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 9 = s28_d_5.length := rfl
def s28_d_6:=[[w45,w1,w2,w0,w3,w5],[w56,w1,w2,w0,w3,w5],[w39,w2,w0,w3,w5],[w1,w2,w37,w0,w3,w5],[w1,w2,w0,w3,w5,w44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 9) (nx := s28_x_5) (decHints s28_P 119 [0x45540b962261331,0x10318009aa2b1b0,0x3bcb0b04050e0622,0xe266e29e30e180e0,0xb1e73b2b8b7b1e71,0xb41b9262631317b0,0xb099b0e0446b0e5d,0x2606303101018bb,0x4041e09b05b0202,0x1b5050]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 5 = s28_d_6.length := rfl
def s28_d_7:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 5) (nx := s28_x_6) (decHints s28_P 29 [0x6252426269e192e1,0x542b83b6b4554262,84]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 252908024002413186
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s29_B s15_B s15_L (by decide +kernel)
def s29_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,7,9,15,17,23,24,25],[0,2,3,4,5,6,8,10,11,12,13,14,16,18,19,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,128,512,32768,131072,8388608,16777216,33554432]
def s29_QM : List Nat := [1,4,8,16,32,64,256,1024,2048,4096,8192,16384,65536,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x1bfe0]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 38553859840866440
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s30_B s6_B s6_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,7,11,12,13,14,15,19,23],[0,1,2,4,5,6,8,9,10,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,128,2048,4096,8192,16384,32768,524288,8388608]
def s30_QM : List Nat := [1,2,4,16,32,64,256,512,1024,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 255297297129865098
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,5,[4,3,2,1],true) := mkSlice (w := 1) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (3689348814741910323,4,[3,0,4,2],false) := mkSlice (w := 0) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s31_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s31_B s5_B s5_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,5,[4,3,2,1],true),(18446462603027742720,5,[0,1,2,3],false),(3689348814741910323,4,[3,0,4,2],false),(1085102592571150095,4,[0,3,1,4],false),(17361641481138401520,4,[0,1,3,4],false),(868082074056920076,3,[0,3,4],false),(11574427654092267680,3,[1,3,4],false),(12297641735351828480,3,[3,2,1],true),(1085086035472220160,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(5,[]),(4,[]),(0,[(0,0,1)]),(1,[(2,0,3)]),(6,[]),(7,[]),(8,[]),(0,[(2,2,3)]),(1,[(1,1,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,7,8,9,10,11,12,13,14,15,17,19,23,24,25],[0,2,4,5,6,16,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,8388608,16777216,33554432]
def s31_QM : List Nat := [1,4,16,32,64,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 13 13 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,2,4,3,13,14,16,5,6,7,15,18,19,8,9],[10,11,12,17]]
def s31_d_4:=[[w50,w120,w2,w3,w5],[w50,w2,w0,w74,w3],[w50,w2,w0,w3,w464],[w50,w2,w85,w3,w5],[w196,w2,w0,w74,w3],[w120,w1,w2,w74,w3],[w1,w2,w85,w74,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [75]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 7 = s31_d_4.length := rfl
def s31_d_5:=[[w50,w2,w0,w3,w5],[w120,w1,w2,w3,w5],[w1,w2,w0,w74,w3],[w1,w2,w85,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 7) (nx := s31_x_4) (decHints s31_P 39 [0x56b20e4a6570ba00,0xb2b698b95b1b3232,0x2b33234273b32111,123]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 4 = s31_d_5.length := rfl
def s31_d_6:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 4) (nx := s31_x_5) (decHints s31_P 26 [0x2326427322e059e0,0x1e10b2e184841e13]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 2964867464726664
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s32_B s18_B s18_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,7,11,15,17,19],[0,1,2,4,5,6,8,9,10,12,13,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,128,2048,32768,131072,524288]
def s32_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,8192,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 624026639078587628
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s33_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s33_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s33_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s33_B s5_B s5_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(3689348814741910323,4,[2,0,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(18374966859414961920,4,[1,0,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(3472328296227680304,3,[0,3,4],false),(12297641735351828480,3,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,19,21,23,27],[0,1,4,8,9,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728]
def s33_QM : List Nat := [1,2,16,256,512,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 8 8 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,2,3,4,8,5,6,9,10,7,11,12,13]]
def s33_d_3:=[[w1,w233,w18,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 1 = s33_d_3.length := rfl
def s33_d_4:=[[w52,w1,w2,w18,w5],[w1,w233,w0,w3,w5],[w1,w0,w433,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 1) (nx := s33_x_3) (decHints s33_P 2 [85]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 3 = s33_d_4.length := rfl
def s33_d_5:=[[w10,w1,w2,w0,w5],[w162,w1,w2,w0,w3,w5],[w329,w1,w2,w0,w3,w5],[w52,w1,w2,w0,w3,w5],[w1,w2,w18,w0,w5],[w1,w2,w37,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 3) (nx := s33_x_4) (decHints s33_P 17 [0x9107100150052800,2]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 6 = s33_d_5.length := rfl
def s33_d_6:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 6) (nx := s33_x_5) (decHints s33_P 42 [0x63a04303110b2832,0x1b09262024071123,0x40401612b0541]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 38556539900459768
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s34_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s34_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s34_B s13_B s13_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,19,23],[0,1,2,8,10,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,16,32,64,128,512,2048,4096,8192,16384,32768,524288,8388608]
def s34_QM : List Nat := [1,2,4,256,1024,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,2,3,4]]
def s34_d_4:=[[w41,w1,w0,w3,w5],[w1,w2,w3,w5,w44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 2 = s34_d_4.length := rfl
def s34_d_5:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 2) (nx := s34_x_4) (decHints s34_P 6 [0x24311e0]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 16910665362288066700
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (14757395258967641292,6,[3,4,2,0],true) := mkSlice (w := 2) s35_B s9_B s9_L (by decide +kernel)
def s35_Z : List SliceD := [(14757395258967641292,6,[3,4,2,0],true)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,7,14,15,17,18,19,21,23,25,27,29,30,31],[0,1,4,5,6,8,9,10,11,12,13,16,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,8,128,16384,32768,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s35_QM : List Nat := [1,2,16,32,64,256,512,1024,2048,4096,8192,65536,1048576,4194304,16777216,67108864,268435456]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_6:=[[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x1cfe0]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def stop_T : Nat := 3472267268229728392
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,18,22),(3,18,26),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,8,[4,1,3,0,2],true) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,5,3,2,4],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148914691236517205,7,[5,2,3,4,1],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,7,[0,5,2,3,1],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,7,[5,0,2,3,1],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71777214294589695,7,[0,5,1,4,2],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (12297829382473034410,7,[5,2,3,1,4],false) := mkSlice (w := 1) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (17361641481138401520,6,[5,0,3,1,4],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1085102592571150095,6,[1,0,5,4,3],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4919131752989213764,6,[5,3,2,4],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148820867675914240,6,[5,2,3,1],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (281470681743360,6,[3,1,2,0],true) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (56294136361779,5,[5,2,0,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18374966859414961920,5,[2,5,0,1,4],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4294967295,5,[1,0,2,3,4],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (225176545447116,5,[0,5,3,2],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689292520605548544,5,[5,2,0,3],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (6148914689804861440,5,[1,4,3,2],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757395255531667456,5,[4,2,3,0],true) := mkSlice (w := 34) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18446462598732840960,5,[1,3,0,2],true) := mkSlice (w := 48) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12297641735351828480,5,[5,2,3,1],false) := mkSlice (w := 17) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12297829379609722880,5,[4,1,3,2],true) := mkSlice (w := 33) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (723401728380766730,4,[1,5,4,3],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (868082074056920076,4,[0,5,4,3],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (47851476196393130,4,[5,1,4,2],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (12249977906276641280,4,[2,5,1,4],false) := mkSlice (w := 9) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (57421771435671756,4,[0,5,4,2],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (67555025218437360,4,[0,5,1,4],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (17294086455919964160,4,[5,0,1,4],false) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (264913582878960,4,[0,5,3,1],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1095216660735,4,[0,5,1,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (71776119077928960,4,[5,0,1,2],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (252645135,4,[1,0,4,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (16711935,4,[1,0,4,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (18374966855136706560,4,[2,0,1,4],false) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18764712120593,4,[5,3,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (56294136348672,4,[3,0,2],true) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (75058848482372,4,[5,3,2],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (4919131751843889152,4,[4,3,2],true) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (6148820866244280320,4,[1,2,3],true) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (225176545394688,4,[2,3,0],true) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (3689292519746568192,4,[3,0,2],true) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (45036683478958240,3,[5,1,4],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (11529390970613309440,3,[5,1,4],false) := mkSlice (w := 13) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (47850746051952640,3,[5,1,2],false) := mkSlice (w := 17) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (12249977903424471040,3,[2,1,4],false) := mkSlice (w := 41) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,8,[4,1,3,0,2],true),(14757395258967641292,8,[0,5,3,2,4],false),(6148914691236517205,7,[5,2,3,4,1],false),(281470681808895,7,[0,5,2,3,1],false),(18446462603027742720,7,[5,0,2,3,1],false),(71777214294589695,7,[0,5,1,4,2],false),(12297829382473034410,7,[5,2,3,1,4],false),(17361641481138401520,6,[5,0,3,1,4],false),(1085102592571150095,6,[1,0,5,4,3],false),(4919131752989213764,6,[5,3,2,4],false),(6148820867675914240,6,[5,2,3,1],false),(281470681743360,6,[3,1,2,0],true),(56294136361779,5,[5,2,0,3],false),(18374966859414961920,5,[2,5,0,1,4],false),(4294967295,5,[1,0,2,3,4],false),(225176545447116,5,[0,5,3,2],false),(3689292520605548544,5,[5,2,0,3],false),(6148914689804861440,5,[1,4,3,2],true),(14757395255531667456,5,[4,2,3,0],true),(18446462598732840960,5,[1,3,0,2],true),(12297641735351828480,5,[5,2,3,1],false),(12297829379609722880,5,[4,1,3,2],true),(723401728380766730,4,[1,5,4,3],false),(868082074056920076,4,[0,5,4,3],false),(47851476196393130,4,[5,1,4,2],false),(12249977906276641280,4,[2,5,1,4],false),(57421771435671756,4,[0,5,4,2],false),(67555025218437360,4,[0,5,1,4],false),(17294086455919964160,4,[5,0,1,4],false),(264913582878960,4,[0,5,3,1],false),(1095216660735,4,[0,5,1,2],false),(71776119077928960,4,[5,0,1,2],false),(3435973836,4,[0,2,3,4],false),(252645135,4,[1,0,4,3],false),(16711935,4,[1,0,4,2],false),(18374966855136706560,4,[2,0,1,4],false),(18764712120593,4,[5,3,2],false),(56294136348672,4,[3,0,2],true),(75058848482372,4,[5,3,2],false),(4919131751843889152,4,[4,3,2],true),(6148820866244280320,4,[1,2,3],true),(225176545394688,4,[2,3,0],true),(3689292519746568192,4,[3,0,2],true),(45036683478958240,3,[5,1,4],false),(11529390970613309440,3,[5,1,4],false),(47850746051952640,3,[5,1,2],false),(202116108,3,[0,4,3],false),(12249977903424471040,3,[2,1,4],false),(13369548,3,[0,4,2],false)]
set_option maxHeartbeats 0 in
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(12,[]),(8,[]),(9,[]),(3,[]),(5,[]),(4,[]),(11,[]),(6,[]),(10,[]),(13,[]),(1,[]),(0,[]),(29,[]),(23,[]),(17,[]),(14,[]),(20,[]),(28,[]),(22,[]),(32,[]),(37,[]),(36,[]),(18,[]),(33,[]),(19,[]),(15,[]),(24,[]),(46,[]),(27,[]),(26,[]),(21,[]),(25,[]),(30,[]),(31,[]),(16,[]),(34,[]),(35,[]),(39,[]),(48,[]),(45,[]),(43,[]),(1,[(1,2,3)]),(3,[(2,2,3)]),(5,[(0,2,3)]),(9,[(1,1,2)]),(6,[(0,3,4)]),(11,[(1,0,2)]),(41,[]),(11,[(3,0,2)]),(47,[]),(5,[(2,2,3)]),(5,[(0,2,3),(0,0,2)]),(40,[]),(44,[]),(9,[(2,1,2)]),(9,[(3,1,2)]),(1,[(3,2,3)]),(5,[(0,0,2)]),(0,[(1,2,4)]),(4,[(1,2,3)]),(0,[(2,2,4)]),(7,[(2,3,4)]),(11,[(2,0,2)]),(6,[(1,1,2)]),(9,[(0,1,2)]),(4,[(2,2,3)]),(6,[(1,1,2),(0,3,4)]),(9,[(3,2,1),(3,4,0)]),(1,[(2,2,3)]),(42,[]),(0,[(3,2,4)]),(10,[(1,1,2)]),(0,[(0,2,4)]),(11,[(0,0,2)]),(1,[(0,2,3)]),(8,[(2,1,3)]),(21,[(0,0,1)]),(1,[(3,3,2),(3,5,1)]),(0,[(3,0,1)]),(11,[(1,0,3)]),(20,[(1,1,2)]),(6,[(3,1,2),(0,3,4)]),(38,[]),(1,[(2,1,2)]),(6,[(3,1,2)]),(11,[(1,2,3)]),(11,[(2,0,3)]),(10,[(3,1,2),(3,4,0)]),(10,[(0,1,2)]),(10,[(2,1,2)]),(10,[(3,1,2)]),(1,[(2,1,3)]),(11,[(2,2,3)]),(1,[(0,1,3)]),(0,[(3,0,1),(1,2,4)]),(0,[(3,0,1),(2,2,4)]),(5,[(0,2,4)]),(0,[(3,0,1),(3,2,4)]),(6,[(0,3,4),(3,5,0)]),(1,[(0,1,2)]),(1,[(1,2,4)]),(6,[(2,0,3)]),(9,[(3,2,1),(1,4,3)]),(1,[(1,3,4)]),(1,[(2,3,4)]),(5,[(2,0,1)]),(9,[(1,1,2),(0,1,2)]),(21,[(2,2,3)]),(9,[(2,2,1),(1,4,3)]),(1,[(3,3,2),(3,5,1),(1,4,6)]),(1,[(1,0,4)]),(1,[(2,1,4)]),(1,[(2,2,4)]),(1,[(1,0,4),(1,2,3)]),(1,[(1,0,4),(3,2,3)]),(1,[(2,1,4),(1,2,3)]),(1,[(3,3,2),(1,5,4)]),(5,[(0,0,2),(1,1,5)]),(5,[(0,0,2),(0,2,3),(1,1,5)]),(5,[(3,1,4)]),(0,[(1,2,4),(0,2,4)]),(0,[(3,0,1),(0,2,4)]),(0,[(3,2,4),(2,2,4)]),(1,[(0,3,2),(1,4,5)]),(1,[(1,2,4),(1,2,3)]),(1,[(1,2,4),(2,2,3)]),(1,[(1,3,2),(3,4,5)]),(1,[(1,3,4),(3,2,3)]),(1,[(1,4,3),(2,5,2)]),(1,[(2,3,2),(1,5,4)]),(1,[(2,3,4),(1,2,3)]),(1,[(3,4,3),(1,5,2)]),(0,[(0,4,2),(1,4,2),(3,5,6)]),(1,[(1,0,4),(3,3,2),(3,6,1)]),(37,[(3,1,2)]),(1,[(1,0,4),(0,2,3)]),(1,[(1,0,4),(2,2,3)]),(2,[(2,1,2),(3,5,0)]),(10,[(1,1,2),(0,1,2)]),(1,[(1,0,4),(1,3,2),(3,4,6)]),(1,[(1,4,1),(3,3,2),(3,6,5)]),(1,[(1,1,4)]),(37,[(1,0,1)]),(1,[(1,1,4),(0,2,3)]),(1,[(1,1,4),(1,2,3)]),(1,[(1,1,4),(2,2,3)]),(1,[(1,1,4),(3,2,3)]),(1,[(1,3,4),(1,2,3)]),(1,[(1,4,2),(3,3,5)]),(1,[(1,4,3),(1,5,2)]),(1,[(2,2,4),(1,2,3)]),(1,[(2,3,2),(3,5,1)]),(1,[(3,4,2),(1,5,3)]),(6,[(1,1,2),(2,0,3)]),(6,[(3,1,2),(2,0,3)]),(10,[(3,1,2),(1,4,3)]),(1,[(1,4,1),(1,3,2),(3,4,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,11,15,18,19,33,34,37,39,43,45,46,47,48,51,53,60,61],[1,2,5,6,9,13,14,16,21,22,23,26,27,28,38,41,42,52,55,56,57,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,128,2048,32768,262144,524288,8589934592,17179869184,137438953472,549755813888,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,2251799813685248,9007199254740992,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [2,4,32,64,512,8192,16384,65536,2097152,4194304,8388608,67108864,134217728,268435456,274877906944,2199023255552,4398046511104,4503599627370496,36028797018963968,72057594037927936,144115188075855872,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 158 158 16777215 19 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,3,0,2,7,5,13,21,10,9,6,20,14,18,8,15],[22,19,24,16,28,17,4,27,29,34,33,26,32,45,36,39],[37,38,30,25,40,43,31,41,42,44,47,46,55,56,49,51],[48,68,52,35,65,23,50,58,12,63,61,62,59,64,54,60],[11,67,72,57,77,74,71,66,53,73,76,81,69,82,79,84],[78,158,159,160,165,170,175,179,70,75,85,88,162,163,166,167],[224,168,216,80,164,169,183,189,200,236,242,87,89,90,91,161],[176,178,180,182,197,202,214,218,222,99,171,174,177,188,191,204],[207,215,223,237,92,172,173,184,185,192,194,198,199,203,205,206],[209,219,221,232,243,251,252,278,441,86,93,94,107,181,186,187],[190,208,211,213,217,225,226,227,233,238,241,244,253,254,268,269],[287,354,397,95,110,193,195,196,212,230,231,234,235,240,245,249],[271,275,282,353,372,374,375,378,391,440,96,97,98,201,210,228],[239,246,247,248,250,288,292,295,309,326,340,341,343,352,358,359],[383,389,402,405,409,446,457,481,100,101,102,103,220,255,260,262],[263,270,272,274,279,281,289,290,291,293,298,308,310,313,314,317],[318,319,321,325,335,336,342,346,350,357,360]]
def stop_d_3:=[[w33,w8,w0,w98]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4:=[[w11,w1,w6,w35,w7],[w14,w33,w8,w0,w24],[w119,w8,w6,w7,w4],[w325,w1,w6,w0,w3],[w33,w8,w0,w7,w24],[w33,w8,w27,w7,w4],[w33,w1,w2,w0,w98],[w8,w6,w30,w7,w24],[w8,w6,w61,w7,w4],[w8,w6,w0,w98,w13],[w8,w6,w148,w7,w4],[w8,w6,w149,w7,w4],[w51,w1,w6,w12,w7],[w1,w369,w6,w0,w3],[w1,w6,w0,w419,w3],[w1,w6,w0,w73,w3],[w1,w6,w0,w420,w3],[w1,w6,w0,w150,w3],[w1,w386,w0,w35,w3],[w6,w26,w0,w73,w3],[w6,w26,w0,w150,w3],[w6,w35,w13,w7,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 5 [0x1b61f61f9b61f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 22 = stop_d_4.length := rfl
def stop_d_5:=[[w263,w1,w6,w0,w100,w3],[w17,w15,w2,w47,w7,w5],[w17,w133,w2,w7,w5,w4],[w17,w2,w61,w7,w5,w4],[w9,w11,w79,w1,w2,w7],[w9,w1,w2,w61,w7,w4],[w199,w8,w6,w0,w3,w4],[w10,w1,w6,w35,w3,w4],[w11,w79,w1,w6,w2,w7],[w11,w8,w1,w6,w12,w7],[w11,w1,w6,w0,w35,w3],[w11,w1,w2,w12,w76,w5],[w11,w1,w2,w35,w7,w5],[w158,w1,w6,w0,w35,w3],[w301,w1,w6,w0,w98,w3],[w105,w46,w6,w0,w16,w3],[w105,w1,w6,w0,w100,w3],[w105,w6,w26,w0,w16,w3],[w14,w33,w8,w6,w0,w4],[w14,w33,w1,w2,w0,w24],[w14,w21,w8,w6,w0,w13],[w14,w8,w6,w0,w13,w24],[w14,w51,w1,w6,w0,w4],[w132,w19,w8,w6,w3,w4],[w15,w8,w6,w13,w7,w4],[w15,w1,w6,w0,w35,w3],[w119,w8,w2,w7,w5,w4],[w119,w1,w57,w2,w5,w4],[w119,w1,w6,w2,w7,w4],[w80,w8,w1,w6,w0,w4],[w38,w8,w6,w13,w7,w4],[w38,w1,w2,w84,w7,w4],[w324,w1,w20,w0,w3,w5],[w163,w8,w1,w6,w0,w3],[w64,w8,w6,w0,w36,w4],[w64,w8,w97,w0,w3,w4],[w212,w8,w6,w0,w3,w4],[w33,w8,w6,w0,w7,w4],[w33,w8,w0,w27,w3,w4],[w33,w8,w0,w3,w28,w4],[w33,w8,w0,w3,w24],[w33,w1,w2,w0,w7,w24],[w33,w1,w2,w27,w7,w4],[w60,w8,w1,w0,w3,w24],[w60,w1,w20,w0,w3,w4],[w60,w20,w26,w0,w3,w4],[w21,w8,w6,w0,w3,w36],[w21,w8,w6,w0,w13,w7],[w21,w8,w97,w0,w3],[w21,w1,w2,w84,w0,w7],[w220,w8,w6,w0,w3,w4],[w8,w1,w6,w0,w236,w3],[w8,w1,w6,w0,w98,w3],[w8,w1,w6,w0,w100,w3],[w8,w1,w231,w0,w3,w4],[w8,w6,w26,w0,w16,w3],[w8,w6,w30,w0,w3,w24],[w8,w6,w30,w3,w7,w4],[w8,w6,w30,w7,w4],[w8,w6,w61,w0,w3,w4],[w8,w6,w12,w13,w7,w4],[w8,w6,w0,w148,w3,w4],[w8,w6,w0,w149,w3,w4],[w8,w6,w0,w3,w36,w24],[w8,w6,w0,w3,w252,w4],[w8,w6,w0,w116,w13,w4],[w8,w6,w0,w36,w28,w4],[w8,w6,w0,w13,w40,w4],[w8,w6,w0,w13,w7,w24],[w8,w6,w27,w13,w7,w4],[w8,w2,w61,w7,w5,w4],[w222,w1,w6,w0,w3,w4],[w225,w1,w6,w0,w3,w4],[w51,w1,w6,w12,w0,w3],[w51,w1,w6,w0,w7,w4],[w51,w1,w2,w12,w7,w5],[w51,w6,w0,w3,w13,w4],[w1,w229,w6,w0,w16,w3],[w1,w6,w20,w0,w16,w3],[w1,w6,w2,w30,w7,w24],[w1,w6,w2,w61,w7,w4],[w1,w6,w2,w0,w98,w13],[w1,w6,w2,w148,w7,w4],[w1,w6,w2,w149,w7,w4],[w1,w6,w0,w16,w182,w3],[w1,w6,w0,w16,w73,w3],[w1,w6,w0,w73,w3],[w1,w6,w0,w73,w3,w4],[w1,w6,w35,w3,w7,w4],[w1,w20,w0,w410,w3,w5],[w1,w20,w0,w150,w3,w5],[w1,w2,w397,w7,w5],[w1,w2,w0,w73,w3,w5],[w1,w2,w0,w150,w3,w5],[w6,w20,w26,w0,w16,w3],[w6,w0,w35,w3,w13,w4],[w2,w35,w13,w7,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 144 [0xfb4f61fa1f0b1b0b,0xf21f1b0b53f61f61,0x2f71f42f71f92f71,0xb81f9b9b81f9b9b3,0x22f60f1b1bf3f1b1,0xf0b90f5b22f1b12f,0xe90f71f12f5b5b90,0xf0e5b9b1122f12f1,0xb1f42f04fa4f5be3,0x6f01f60f91f5b14f,0x91f1ba2f9b16f1b1,0x1f32f9b1b81f1b9b,0x2f11b11a2f62f1bc,0x132f62f22f5b91f1,0xfb1f6d6d10ea1f6d,0x2f62f92f42f32f91,0x9b9b6d14f0b0b6da,0x3fb1f6d770df0b6d,0x1f0b1770df770df4,0xcb9bb1fc60df61fc,0x9b9b2b9b9ccb7b7b,0xf63f6db1fb4f2b9c,0x1bc1f1bc1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 97 = stop_d_5.length := rfl
def stop_d_6_0:=[[w17,w197,w2,w0,w3,w5,w4],[w17,w11,w1,w2,w12,w7,w5],[w17,w11,w2,w0,w3,w47,w5],[w17,w11,w2,w0,w36,w5,w4],[w17,w14,w2,w0,w47,w5,w4],[w17,w15,w2,w0,w3,w47,w5],[w17,w15,w2,w13,w7,w5,w4],[w17,w133,w2,w0,w3,w5,w4],[w17,w80,w1,w2,w0,w5,w4],[w17,w2,w30,w3,w7,w5,w4],[w17,w2,w30,w7,w5,w4],[w17,w2,w61,w0,w3,w5,w4],[w17,w2,w12,w13,w7,w5,w4],[w17,w2,w0,w47,w7,w5,w4],[w17,w2,w0,w13,w40,w5,w4],[w9,w271,w10,w2,w0,w3,w4],[w9,w10,w91,w1,w2,w3,w4],[w9,w10,w214,w2,w0,w3,w4],[w9,w10,w121,w2,w0,w3,w4],[w9,w10,w2,w0,w3,w250,w4],[w9,w157,w1,w2,w0,w7,w4],[w9,w11,w1,w2,w12,w7],[w9,w11,w1,w2,w12,w7,w5],[w9,w205,w1,w2,w0,w16,w3],[w9,w79,w1,w2,w3,w7,w4],[w9,w161,w1,w2,w0,w3,w4],[w9,w15,w1,w2,w13,w7,w4],[w9,w80,w1,w2,w0,w5,w4],[w9,w80,w1,w2,w0,w4],[w9,w1,w169,w2,w0,w7,w4],[w9,w1,w72,w112,w0,w3,w4],[w9,w1,w6,w0,w16,w3],[w9,w1,w2,w49,w3,w7,w4],[w9,w1,w2,w30,w3,w7,w4],[w9,w1,w2,w30,w7,w4],[w9,w1,w2,w61,w0,w3,w4],[w9,w1,w2,w12,w13,w7,w4],[w9,w1,w2,w0,w16,w182,w3],[w9,w1,w2,w0,w183,w3,w4],[w9,w1,w2,w0,w13,w40,w4],[w9,w1,w122,w0,w3,w4],[w69,w11,w1,w2,w12,w7,w5],[w67,w8,w1,w6,w0,w3,w4],[w268,w1,w2,w0,w3,w5,w4],[w156,w8,w1,w6,w0,w3,w4],[w269,w1,w6,w2,w0,w3,w4],[w129,w89,w2,w0,w3,w5,w4],[w199,w1,w6,w2,w0,w3,w4],[w68,w8,w1,w6,w0,w3,w4],[w10,w14,w8,w1,w6,w0,w4],[w10,w91,w1,w6,w2,w3,w4],[w10,w15,w8,w1,w6,w3,w4],[w10,w46,w2,w96,w0,w3,w4],[w10,w38,w8,w1,w6,w3,w4],[w10,w92,w1,w20,w0,w3,w5],[w10,w21,w8,w1,w6,w0,w3],[w10,w8,w1,w6,w12,w3,w4],[w10,w8,w1,w6,w0,w3,w24],[w10,w8,w1,w6,w0,w7,w4],[w10,w8,w1,w6,w27,w3,w4],[w10,w8,w6,w26,w0,w3,w4],[w10,w8,w6,w0,w3,w13,w4],[w10,w223,w1,w6,w0,w3,w4],[w10,w109,w1,w2,w3,w5,w4],[w10,w1,w113,w6,w0,w3,w4],[w10,w1,w114,w6,w0,w3,w4],[w10,w1,w6,w20,w0,w3,w4],[w10,w1,w2,w35,w3,w5,w4],[w10,w6,w20,w26,w0,w3,w4],[w88,w8,w1,w6,w0,w3,w4],[w157,w1,w6,w2,w0,w7,w4],[w278,w1,w2,w0,w3,w5,w4],[w201,w1,w2,w12,w3,w5,w4],[w54,w21,w1,w6,w2,w0,w3],[w54,w21,w1,w2,w0,w3,w5],[w54,w1,w6,w2,w0,w3,w24],[w203,w1,w6,w2,w0,w3,w4],[w130,w8,w1,w6,w0,w3,w4],[w11,w90,w1,w2,w12,w7,w5],[w11,w14,w8,w1,w6,w0,w4],[w11,w79,w1,w2,w12,w7,w5],[w11,w79,w1,w2,w7,w5],[w11,w206,w1,w2,w0,w5,w4],[w11,w8,w1,w6,w12,w0,w3],[w11,w8,w1,w6,w0,w7,w4],[w11,w8,w1,w2,w12,w7,w5],[w11,w8,w6,w0,w3,w13,w4],[w11,w51,w1,w6,w0,w3,w4],[w11,w1,w57,w2,w12,w7,w5],[w11,w1,w6,w2,w12,w7],[w11,w1,w2,w12,w124,w5],[w11,w1,w2,w12,w75,w5],[w11,w1,w2,w12,w7,w5,w77],[w11,w1,w2,w12,w7,w5,w128],[w11,w1,w2,w0,w35,w3,w5],[w11,w1,w2,w0,w76,w5,w4],[w89,w14,w1,w2,w0,w5,w4],[w89,w19,w2,w0,w3,w5,w4],[w89,w1,w2,w0,w7,w5,w4],[w89,w2,w0,w3,w13,w5,w4],[w158,w1,w2,w0,w35,w3,w5],[w90,w1,w2,w0,w16,w3,w5],[w105,w1,w6,w0,w16,w3],[w105,w1,w6,w0,w16,w3,w5],[w78,w1,w6,w0,w99,w3,w4],[w78,w1,w6,w0,w3,w7,w4],[w305,w1,w2,w0,w16,w3,w5],[w14,w33,w1,w6,w2,w0,w4],[w14,w33,w1,w2,w0,w5,w4],[w14,w92,w1,w20,w0,w3,w5],[w14,w21,w8,w1,w6,w0,w3],[w14,w21,w1,w6,w2,w0,w13],[w14,w21,w1,w2,w0,w13,w5],[w14,w19,w8,w6,w0,w3,w4],[w14,w8,w1,w6,w0,w3,w24],[w14,w8,w1,w6,w0,w28,w4],[w14,w8,w6,w26,w0,w3,w4],[w14,w8,w6,w0,w13,w4],[w14,w51,w1,w2,w0,w5,w4],[w14,w108,w1,w6,w0,w3,w4],[w14,w1,w6,w20,w0,w3,w4],[w14,w1,w6,w2,w0,w13,w24],[w14,w1,w20,w0,w3,w5,w191],[w14,w6,w20,w26,w0,w3,w4],[w79,w1,w6,w2,w3,w7,w4],[w309,w1,w2,w0,w3,w5,w4],[w161,w1,w6,w2,w0,w3,w4],[w132,w19,w1,w6,w2,w3,w4],[w132,w8,w1,w6,w0,w3,w4],[w15,w8,w1,w6,w12,w0,w3],[w15,w8,w1,w6,w3,w7,w4],[w15,w8,w72,w6,w0,w3,w4],[w15,w8,w6,w0,w3,w13,w4],[w15,w8,w2,w13,w7,w5,w4],[w15,w1,w6,w2,w13,w7,w4],[w15,w1,w2,w0,w35,w3,w5],[w15,w1,w2,w3,w76,w5,w4],[w15,w1,w2,w47,w7,w5],[w119,w1,w2,w7,w5,w4],[w133,w1,w2,w7,w5,w4],[w80,w8,w1,w2,w0,w5,w4],[w80,w1,w6,w2,w0,w4],[w71,w8,w1,w6,w0,w3,w4],[w322,w1,w2,w0,w3,w5,w4],[w46,w6,w2,w0,w16,w3],[w46,w2,w96,w0,w3,w4],[w46,w2,w122,w0,w3,w4],[w46,w2,w0,w16,w3,w5],[w211,w1,w20,w3,w7,w5,w4],[w38,w25,w1,w6,w2,w7,w4],[w38,w8,w1,w6,w3,w7,w4],[w38,w8,w1,w0,w27,w3,w4],[w38,w8,w6,w0,w3,w13,w4],[w38,w1,w6,w2,w13,w7,w4],[w38,w1,w2,w84,w0,w3,w4],[w163,w1,w6,w2,w0,w3],[w163,w1,w2,w0,w3,w5],[w134,w1,w2,w0,w3,w28,w4],[w134,w1,w2,w0,w3,w24],[w64,w19,w8,w6,w0,w3,w4],[w64,w8,w1,w6,w0,w7,w4],[w64,w1,w6,w2,w0,w36,w4],[w64,w1,w2,w97,w0,w3,w4],[w212,w1,w6,w2,w0,w3,w4],[w33,w8,w6,w0,w3,w4],[w33,w1,w6,w2,w0,w7,w4],[w33,w1,w2,w0,w27,w3,w4],[w33,w1,w2,w0,w3,w28,w4],[w33,w1,w2,w0,w3,w24],[w33,w1,w2,w0,w7,w5,w4],[w213,w1,w20,w0,w3,w5,w4],[w213,w1,w2,w0,w3,w5,w4],[w60,w8,w1,w6,w0,w3,w4],[w60,w1,w2,w26,w0,w3,w4],[w60,w1,w2,w0,w3,w28,w4],[w60,w1,w2,w0,w3,w29,w4],[w60,w1,w2,w0,w3,w59,w4],[w60,w1,w2,w0,w3,w24],[w60,w2,w26,w0,w3,w4],[w92,w1,w20,w18,w0,w3,w5],[w92,w1,w20,w0,w3,w7,w5],[w92,w1,w2,w0,w3,w7,w5],[w21,w19,w8,w6,w0,w3],[w21,w25,w1,w6,w2,w0,w7],[w21,w25,w1,w2,w0,w7,w5],[w21,w8,w1,w6,w18,w0,w3],[w21,w8,w1,w6,w0,w3,w7],[w21,w8,w6,w0,w3,w13],[w21,w1,w6,w2,w0,w3,w36],[w21,w1,w6,w2,w0,w13,w7],[w21,w1,w2,w97,w0,w3],[w21,w1,w2,w84,w0,w3],[w21,w1,w2,w0,w3,w36,w5],[w21,w1,w2,w0,w13,w7,w5],[w19,w8,w6,w0,w27,w3,w4],[w19,w8,w6,w0,w3,w28,w4],[w19,w8,w6,w0,w3,w7,w4],[w19,w8,w6,w0,w3,w24],[w216,w8,w6,w0,w27,w3,w4],[w25,w1,w6,w2,w0,w116,w4],[w25,w1,w6,w2,w0,w7,w24],[w25,w1,w6,w2,w27,w7,w4],[w81,w8,w6,w0,w3,w7,w4],[w31,w8,w6,w0,w3,w7,w4],[w218,w109,w1,w2,w0,w3,w5],[w219,w167,w1,w2,w0,w3,w5],[w219,w1,w2,w0,w3,w5],[w220,w1,w6,w2,w0,w3,w4],[w136,w2,w0,w3,w13,w5,w4],[w136,w2,w0,w13,w7,w5,w4],[w8,w1,w228,w6,w0,w3,w4],[w8,w1,w6,w96,w0,w3,w4],[w8,w1,w6,w122,w0,w3,w4],[w8,w1,w6,w18,w0,w3,w24],[w8,w1,w6,w18,w0,w7,w4],[w8,w1,w6,w49,w0,w3,w4],[w8,w1,w6,w177,w0,w3,w4],[w8,w1,w6,w12,w3,w7,w4],[w8,w1,w6,w0,w16,w3],[w8,w1,w6,w0,w16,w3,w4],[w8,w1,w6,w0,w58,w3,w4],[w8,w1,w6,w0,w240,w3,w4],[w8,w1,w6,w0,w185,w3,w4],[w8,w1,w6,w0,w22,w7,w4],[w8,w1,w6,w0,w3,w62,w4],[w8,w1,w6,w0,w3,w63,w4],[w8,w1,w6,w0,w3,w116,w4],[w8,w1,w6,w0,w3,w53,w4],[w8,w1,w6,w0,w3,w101,w4],[w8,w1,w6,w0,w3,w40,w4],[w8,w1,w6,w0,w3,w7,w24],[w8,w1,w6,w0,w3,w187,w4],[w8,w1,w6,w0,w28,w7,w4],[w8,w1,w6,w27,w3,w7,w4],[w8,w95,w6,w0,w3,w4],[w8,w6,w97,w0,w3,w4],[w8,w6,w26,w18,w0,w3,w4],[w8,w6,w26,w0,w3,w7,w4],[w8,w6,w30,w0,w3,w4],[w8,w6,w12,w0,w3,w13,w4],[w8,w6,w0,w27,w3,w13,w4],[w8,w6,w0,w3,w36,w4],[w8,w6,w0,w3,w47,w4],[w8,w6,w0,w3,w13,w28,w4],[w8,w6,w0,w3,w13,w7,w4],[w8,w6,w0,w3,w13,w24],[w8,w6,w0,w3,w28,w253,w4],[w8,w6,w0,w13,w7,w4],[w8,w2,w30,w3,w7,w5,w4],[w8,w2,w30,w7,w5,w4],[w8,w2,w61,w0,w3,w5,w4],[w8,w2,w12,w13,w7,w5,w4],[w8,w2,w0,w13,w40,w5,w4],[w137,w1,w6,w0,w3,w7,w4],[w221,w1,w6,w0,w3,w7,w4],[w222,w1,w2,w0,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 97) (nx := stop_x_5) (decHints stop_P 1039 [0xf43f71f3ba2f2b06,0x6b6b16f01f81f071,0x81ff0f9c9c01f16f,0xbfc171ff0ff0f43f,0xf9b77449b9b5d5d9,0x7c6d9c44fc5d2b12,0xf0e6329b22f12f,0xceb7c9b1b00f1b1b,0x1ffb2e6ebf2f60b9,0x22f9b1b9c1e1b0e0,0x119ceb19c6df2f1b,0xf1ab05e0df4fb0e6,0x4011b0011b1220d7,0xb46f1b10e7f92f0b,0x9b5bbc5b7d0601b1,0x1b1b01b90f5b91f7,0x91f2dab171e1b12c,0x3fab1071b12dab5b,0x2f2b7bdb2bdb79b7,0xf42f62f7df7f12f3,0xa1f2bd6f42f79b85,0xb00bab1108f42f7b,0x9bfc2b0b770df0b0,0xbfc9b42ffcfc442e,0xf9b779b9b449bfc9,0x2b0e72b72b2b5532,0xb2b772b7442b2b44,0x2f99f0e42b3d0e47,0xb6df3f006a2fa1f6,0xfb4fb1f0b0beb0b0,0x1b8beb8b9b4c0b04,0x314f53f21f1b61b0,0xb90df5bbc56f721f,0xc63f63f5be3f34f7,0x39f75b90f1b9b6c2,0x1f86f75bab21fc1f,0x21f7d7d9d7d2c7d2,0x53f21f1d1d7c7ceb,0xf79b9b1b1b63fc1f,0x1f1de2f71ab9b773,0xf75bbc14fc1f59f2,0xdb5f75babc60df79,0xab26f10232f621f1,0x83f7b2f026f55f71,0x3f49f0b83f96fab1,0x3b2f09b83fe6f9b8,0x2b9b9b71fcc9b9b3,0xc4f48f7b0e2b332b,0x36f8d4f9ccb8cbcb,0xc9b9b332b2b89c9c,0x80df2b2b9b9b81fc,0xb1b46f6646f1b7b5,0x6d0ab161b661b661,0x66d6fb6d6d66d6d6,0xdfd60dffb6b4f6d6,0xbf0bf66000dabd60,0x600fb0bf0bf66ab0,0xd666dfb6d6d6fb0e,0x4f024fc2f06bfb66,0x624f1b24f1b1b7d7,0x4f660b0b60bc2f7c,0xb660e8b9b60b60b3,0xb5b60b0602e67b60,0x66f90f90f690f665,0x1be4f60fe4fa7f1b,0xab5b0dababf4fa7f,0x5b5b0b0b111b1bab,0xf5bc7f5b5babab0d,0x5b5b05f90f5b5b93,0x2fb7f60f1b53fb7f,0x93f0d2fc7f1b15fd,0x90f0b090f05bfb5b,0x15ffb0e5b05f5b5b,0xa3b160f31e90f14f,0x1129fa3fab100bd0,0xe0a3f110a3fc80df,0xc6fcd90df29f60b0,0xcc80df25f1100fcf,0xb8c0bc5ba90df5bb,0xb5b9b5b9b5b5b0b0,0xb9b44f1e5b45f5b9,0x5b35f5be3f54f5b5,0xb0b0b5b6c5b5be3f,0xb63f35f5b5b4c0e5,0xb9b35f44f5b5b9b9,0xb65b5b45f5b5b445,0xb5b5b445b09b0665,0x54f5b0fb05bfb5bf,0x1bd3f52f5b5b7bfb,0x2e5b90f1d1b26f1b,0x9b2e5b6c6c90f75f,0x406cab9b11b11e6c,0xd01b166f7b3c0b0b,0xab0bfebab1d60df7,0xf1b60f5b90f34f71,0xf69f01b1ab71ab46,0x6debe2f0b0b42fc3,0xb6d86f6d6d07f95f,0x4f76f7d7d0b0b9b9,0xb0bab1038f7d7d3,0xab60f1abab17dab1,0x1ab1ab174f1ab0b1,0x90f5bb6fab1a6fab,0xc6f0060fab129f0,0xb90f0b6cab0d0b6c,0xb0b6c1b1b0b4c110,0xbab0d5b5b6c0b1b1,0xe1b5b5babab0d5ba,0x145f9b0e5ba7f5b1,0xf5bab0b0b92fd3f1,0x9d1b9dab0dab5b60,0x9bb3f1b1bf9b9d1b,0xf1b0b1b1b0e10e1b,0xa6f117f1b1b72f64,0xfc6fc7fc3f1b1b7d,0xf52f3e2cab0dab65,0x1b44f75ff4fd3fe4,0xb0b9b9b1b1b111b,0xb90f0b6c0b6cab0d,0xb9b1b1b9b9b0b6c0,0xab93fabab0b6c110,0x90f0e5b1b164f7d1,0x6f6c5b05f90f2e5b,0x5b6c6c90fb3fc1fb,0xc60f15b93f1e6c5b,0x24fc6f2c2c60f1e2,0xf1b35fb6fb7f60f,0xc3f7d7d60f1b72f6,0x4f9b9b1b112c183f,0x1f01f1b16f1b6b6,0xb72fb80df1b9b16f,0x49f96f9b1bc4f0e1,0x260f1a6f1bc3f27f,0x5e0df02]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w225,w1,w2,w0,w3,w5,w4],[w51,w1,w6,w0,w3,w4],[w51,w1,w2,w12,w0,w3,w5],[w51,w1,w2,w0,w7,w5,w4],[w51,w2,w0,w3,w13,w5,w4],[w108,w1,w6,w0,w3,w7,w4],[w350,w1,w2,w3,w7,w5,w4],[w167,w1,w2,w0,w3,w5,w496],[w109,w1,w2,w12,w0,w3,w5],[w109,w1,w2,w3,w7,w5,w4],[w352,w1,w2,w0,w3,w5,w4],[w356,w2,w0,w16,w3,w5],[w82,w1,w6,w2,w0,w3,w24],[w82,w1,w6,w2,w27,w3,w4],[w359,w1,w6,w2,w0,w3,w4],[w361,w2,w0,w3,w5,w4],[w1,w169,w6,w2,w0,w7,w4],[w1,w111,w2,w12,w7,w5],[w1,w94,w83,w6,w0,w3,w4],[w1,w372,w2,w0,w16,w3,w5],[w1,w113,w6,w18,w0,w3,w4],[w1,w229,w2,w0,w16,w3,w5],[w1,w374,w6,w2,w0,w3,w4],[w1,w83,w6,w0,w3,w7,w4],[w1,w114,w6,w0,w3,w7,w4],[w1,w57,w2,w30,w7,w5,w4],[w1,w6,w20,w18,w0,w3,w4],[w1,w6,w20,w0,w3,w7,w4],[w1,w6,w2,w383,w0,w3,w4],[w1,w6,w2,w84,w0,w7,w4],[w1,w6,w2,w390,w0,w3,w4],[w1,w6,w2,w26,w0,w16,w3],[w1,w6,w2,w49,w3,w7,w4],[w1,w6,w2,w30,w0,w3,w24],[w1,w6,w2,w30,w3,w7,w4],[w1,w6,w2,w30,w7,w5,w4],[w1,w6,w2,w30,w7,w4],[w1,w6,w2,w61,w0,w3,w4],[w1,w6,w2,w177,w23,w3,w4],[w1,w6,w2,w12,w13,w7,w4],[w1,w6,w2,w0,w236,w3],[w1,w6,w2,w0,w16,w184,w3],[w1,w6,w2,w0,w16,w100,w3],[w1,w6,w2,w0,w16,w3,w29],[w1,w6,w2,w0,w16,w3,w190],[w1,w6,w2,w0,w98,w3],[w1,w6,w2,w0,w183,w3,w4],[w1,w6,w2,w0,w148,w3,w4],[w1,w6,w2,w0,w149,w3,w4],[w1,w6,w2,w0,w100,w3],[w1,w6,w2,w0,w3,w36,w24],[w1,w6,w2,w0,w3,w252,w4],[w1,w6,w2,w0,w116,w13,w4],[w1,w6,w2,w0,w36,w28,w4],[w1,w6,w2,w0,w13,w40,w4],[w1,w6,w2,w0,w13,w7,w24],[w1,w6,w2,w27,w13,w7,w4],[w1,w6,w12,w0,w35,w3,w4],[w1,w6,w0,w35,w3,w4],[w1,w379,w0,w16,w3,w5],[w1,w20,w2,w0,w16,w3,w5],[w1,w20,w232,w0,w3,w5,w4],[w1,w20,w18,w0,w3,w5,w191],[w1,w20,w0,w16,w3,w5],[w1,w20,w0,w16,w3,w5,w4],[w1,w381,w2,w0,w16,w3,w5],[w1,w2,w231,w0,w3,w4],[w1,w2,w96,w0,w3,w28,w4],[w1,w2,w232,w0,w3,w5,w4],[w1,w2,w84,w0,w7,w5,w4],[w1,w2,w395,w3,w5,w4],[w1,w2,w30,w117,w7,w5,w4],[w1,w2,w61,w7,w5,w4],[w1,w2,w142,w16,w3,w5],[w1,w2,w12,w3,w76,w5,w4],[w1,w2,w0,w16,w239,w3,w5],[w1,w2,w0,w16,w182,w3,w5],[w1,w2,w0,w16,w73,w3,w5],[w1,w2,w0,w16,w100,w3,w5],[w1,w2,w0,w16,w86,w5],[w1,w2,w0,w16,w86,w5,w4],[w1,w2,w0,w16,w66,w5],[w1,w2,w0,w16,w154,w5],[w1,w2,w0,w239,w3,w5,w4],[w1,w2,w0,w73,w3,w5],[w1,w2,w0,w73,w3,w5,w4],[w1,w2,w0,w100,w3,w5],[w1,w2,w0,w22,w76,w5,w4],[w1,w2,w35,w3,w7,w5,w4],[w367,w2,w0,w16,w3,w5],[w6,w20,w26,w18,w0,w3,w4],[w6,w20,w26,w0,w3,w7,w4],[w6,w2,w26,w0,w16,w3],[w2,w26,w0,w16,w3,w5],[w2,w0,w179,w3,w13,w5,w4],[w2,w0,w35,w3,w13,w5,w4],[w2,w0,w3,w13,w76,w5,w4],[w2,w0,w13,w76,w7,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 97) (nx := stop_x_5) (decHints stop_P 433 [0xf0e710b116ce7f01,0xb6c08f9b9b77770d,0x7f7f73f85f1e70b0,0x5fd6ff7f6d7770df,0x108b33c08f1d6f8,0xb0b5bfb66d6fb6d,0xbbd6b9b9b7c4b8b,0xab118f6d6d60b0b0,0xab160f2c1ab9dd4f,0xfc2f60fd60dfa3f0,0x80df86f6dd60df54,0x4f84f5bb3f0be2f6,0x6f60fb80df16f6b6,0x6f60f01f7b5c32b1,0x1f1b1b72f1b60f1,0x6f1b9b84f1bf6f1b,0x1bc3fe6f96f9b1b3,0xb0b660b60b55f66,0xf97f0b0b18f6d9b6,0xf6ded7c69beb0b04,0x7c69beb97f8b0be2,0xb59fd80df39f66ed,0xa4fd80df1e6f8f6f,0x65f10edfbfb1e6ed,0x7f76f66f6f1bf28f,0x61f97f0b0e697f69,0xd3f75fedfbfb66ed,0xf1a6f01b52f174f1,0xd2fc6f5b84f15fb6,0xb1b77b2f00e1b28f,0xb0b6c17f1b116c11,0xf7b2f791f69f3e70,0xeb0b0b8b0b62f7f3,0x68ba5f02f68b8b7b,0x56f7a0eb13bebe2f,0x2fcbcc02fcb5bbc,0xbebe2f56f89f2ecb,0x97f66cb02f3b1cbc,0x2e6060660bd7feb,0x16f6b0b0b8b40eb0,0xfcc2b2bcc49f9c1c,0x9b332b2b22fe6f43,0x2fcb6d6a2f2b2b9b,0x2b50b27b95f0e0bf,0xb2b9b9b2b2beb6d6,0xb2b2b9b9b6dcc0e7,0xb0b6d30f8b8b0b0,0xd670df0b6d9b9b20,0xdf6d6d07f02f6d6,0x60238f0b1670df67,0x6edfb66fb66ed97f,0xb69c6a1f69f27f0b,0x60f25f02c5bab9dc,0xfb5f666d69c6ab5b,0xbfb6b1f680df680d,0x7ffbcb6cb69c6cbc,0xebeb1b27f1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 354 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w17,w67,w1,w2,w0,w3,w5,w4],[w17,w129,w11,w2,w0,w3,w5,w4],[w17,w68,w1,w2,w0,w3,w5,w4],[w17,w10,w14,w1,w2,w0,w5,w4],[w17,w10,w15,w1,w2,w3,w5,w4],[w17,w10,w31,w2,w0,w3,w5,w4],[w17,w10,w1,w2,w12,w3,w5,w4],[w17,w10,w1,w2,w0,w7,w5,w4],[w17,w10,w2,w0,w3,w13,w5,w4],[w17,w88,w1,w2,w0,w3,w5,w4],[w17,w11,w14,w1,w2,w0,w5,w4],[w17,w11,w19,w2,w0,w3,w5,w4],[w17,w11,w1,w2,w12,w0,w3,w5],[w17,w11,w1,w2,w0,w7,w5,w4],[w17,w11,w2,w0,w3,w13,w5,w4],[w17,w14,w2,w0,w13,w5,w4],[w17,w15,w19,w2,w0,w3,w5,w4],[w17,w15,w1,w2,w12,w0,w3,w5],[w17,w15,w1,w2,w3,w7,w5,w4],[w17,w15,w72,w2,w0,w3,w5,w4],[w17,w15,w2,w0,w3,w13,w5,w4],[w17,w71,w1,w2,w0,w3,w5,w4],[w17,w19,w2,w0,w3,w7,w5,w4],[w17,w81,w2,w0,w3,w7,w5,w4],[w17,w31,w2,w0,w3,w7,w5,w4],[w17,w1,w2,w18,w0,w7,w5,w4],[w17,w1,w2,w49,w0,w3,w5,w4],[w17,w1,w2,w12,w3,w7,w5,w4],[w17,w1,w2,w0,w16,w3,w5],[w17,w1,w2,w0,w16,w3,w5,w4],[w17,w1,w2,w0,w58,w3,w5,w4],[w17,w1,w2,w0,w22,w7,w5,w4],[w17,w1,w2,w0,w3,w62,w5,w4],[w17,w1,w2,w0,w3,w63,w5,w4],[w17,w1,w2,w0,w3,w53,w5,w4],[w17,w1,w2,w0,w3,w101,w5,w4],[w17,w1,w2,w0,w3,w40,w5,w4],[w17,w95,w2,w0,w3,w5,w4],[w17,w2,w30,w0,w3,w5,w4],[w17,w2,w12,w0,w3,w13,w5,w4],[w17,w2,w0,w3,w36,w5,w4],[w17,w2,w0,w3,w47,w5,w4],[w17,w2,w0,w3,w13,w7,w5,w4],[w17,w2,w0,w13,w7,w5,w4],[w9,w67,w1,w2,w0,w3,w5,w4],[w9,w67,w1,w2,w0,w3,w4],[w9,w68,w1,w2,w0,w3,w5,w4],[w9,w68,w1,w2,w0,w3,w4],[w9,w10,w280,w1,w2,w0,w3,w4],[w9,w10,w70,w1,w2,w0,w3,w4],[w9,w10,w14,w1,w2,w0,w5,w4],[w9,w10,w14,w1,w2,w0,w4],[w9,w10,w56,w1,w2,w0,w3,w4],[w9,w10,w15,w1,w2,w3,w5,w4],[w9,w10,w15,w1,w2,w3,w4],[w9,w10,w1,w170,w2,w0,w3,w4],[w9,w10,w1,w6,w0,w3,w4],[w9,w10,w1,w2,w12,w3,w5,w4],[w9,w10,w1,w2,w12,w3,w4],[w9,w10,w1,w2,w0,w144,w3,w4],[w9,w10,w1,w2,w0,w23,w3,w4],[w9,w10,w1,w2,w0,w3,w151,w4],[w9,w10,w1,w2,w0,w3,w244,w4],[w9,w10,w1,w2,w0,w3,w13,w4],[w9,w10,w1,w2,w0,w3,w7,w4],[w9,w10,w1,w2,w0,w7,w5,w4],[w9,w10,w1,w2,w0,w7,w4],[w9,w88,w1,w2,w0,w3,w5,w4],[w9,w88,w1,w2,w0,w3,w4],[w9,w200,w1,w2,w0,w3,w4],[w9,w279,w1,w2,w0,w3,w4],[w9,w202,w1,w2,w0,w3,w4],[w9,w54,w1,w2,w0,w3,w4],[w9,w70,w1,w2,w0,w3,w7,w4],[w9,w11,w14,w1,w2,w0,w5,w4],[w9,w11,w14,w1,w2,w0,w4],[w9,w11,w1,w94,w2,w0,w3,w4],[w9,w11,w1,w2,w12,w0,w3],[w9,w11,w1,w2,w12,w0,w3,w5],[w9,w11,w1,w2,w0,w23,w3,w4],[w9,w11,w1,w2,w0,w3,w13,w4],[w9,w11,w1,w2,w0,w3,w7,w4],[w9,w11,w1,w2,w0,w7,w5,w4],[w9,w11,w1,w2,w0,w7,w4],[w9,w14,w1,w6,w0,w3,w4],[w9,w14,w1,w2,w37,w0,w3,w4],[w9,w14,w1,w2,w141,w0,w3,w4],[w9,w14,w1,w2,w0,w13,w4],[w9,w306,w1,w2,w0,w3,w4],[w9,w91,w1,w2,w0,w3,w4],[w9,w56,w1,w2,w18,w0,w3,w4],[w9,w15,w1,w72,w2,w0,w3,w4],[w9,w15,w1,w112,w0,w3,w4],[w9,w15,w1,w2,w12,w0,w3],[w9,w15,w1,w2,w12,w0,w3,w5],[w9,w15,w1,w2,w0,w3,w13,w4],[w9,w15,w1,w2,w3,w7,w5,w4],[w9,w15,w1,w2,w3,w7,w4],[w9,w71,w1,w2,w0,w3,w5,w4],[w9,w71,w1,w2,w0,w3,w4],[w9,w19,w1,w2,w0,w3,w7,w4],[w9,w214,w2,w0,w3,w4],[w9,w25,w1,w2,w0,w7,w4],[w9,w81,w1,w2,w0,w3,w7,w4],[w9,w31,w1,w2,w0,w3,w7,w4],[w9,w82,w1,w2,w0,w3,w4],[w9,w1,w111,w2,w0,w3,w4],[w9,w1,w95,w2,w0,w3,w4],[w9,w1,w112,w0,w3,w4],[w9,w1,w139,w0,w3,w4],[w9,w1,w6,w18,w0,w3,w4],[w9,w1,w6,w0,w3,w7,w4],[w9,w1,w2,w18,w0,w144,w3,w4],[w9,w1,w2,w18,w0,w7,w5,w4],[w9,w1,w2,w18,w0,w7,w4],[w9,w1,w2,w49,w0,w3,w5,w4],[w9,w1,w2,w49,w0,w3,w4],[w9,w1,w2,w393,w0,w3,w4],[w9,w1,w2,w175,w0,w3,w4],[w9,w1,w2,w30,w0,w3,w4],[w9,w1,w2,w37,w0,w3,w7,w4],[w9,w1,w2,w141,w0,w3,w7,w4],[w9,w1,w2,w12,w0,w99,w3,w4],[w9,w1,w2,w12,w0,w23,w3,w4],[w9,w1,w2,w12,w0,w3,w13,w4],[w9,w1,w2,w12,w0,w3,w7,w4],[w9,w1,w2,w12,w3,w7,w5,w4],[w9,w1,w2,w12,w3,w7,w4],[w9,w1,w2,w0,w181,w3,w4],[w9,w1,w2,w0,w16,w3],[w9,w1,w2,w0,w16,w3,w5],[w9,w1,w2,w0,w16,w3,w5,w4],[w9,w1,w2,w0,w16,w3,w4],[w9,w1,w2,w0,w58,w3,w5,w4],[w9,w1,w2,w0,w58,w3,w4],[w9,w1,w2,w0,w115,w3,w4],[w9,w1,w2,w0,w147,w3,w4],[w9,w1,w2,w0,w22,w7,w5,w4],[w9,w1,w2,w0,w22,w7,w4],[w9,w1,w2,w0,w3,w151,w7,w4],[w9,w1,w2,w0,w3,w245,w4],[w9,w1,w2,w0,w3,w62,w5,w4],[w9,w1,w2,w0,w3,w62,w4],[w9,w1,w2,w0,w3,w63,w5,w4],[w9,w1,w2,w0,w3,w63,w4],[w9,w1,w2,w0,w3,w36,w4],[w9,w1,w2,w0,w3,w47,w4],[w9,w1,w2,w0,w3,w13,w7,w4],[w9,w1,w2,w0,w3,w117,w7,w4],[w9,w1,w2,w0,w3,w254,w7,w4],[w9,w1,w2,w0,w3,w255,w4],[w9,w1,w2,w0,w3,w482,w4],[w9,w1,w2,w0,w3,w127,w4],[w9,w1,w2,w0,w3,w256,w4],[w9,w1,w2,w0,w3,w53,w7,w4],[w9,w1,w2,w0,w3,w53,w5,w4],[w9,w1,w2,w0,w3,w53,w4],[w9,w1,w2,w0,w3,w101,w5,w4],[w9,w1,w2,w0,w3,w101,w4],[w9,w1,w2,w0,w3,w40,w5,w4],[w9,w1,w2,w0,w3,w40,w4],[w9,w1,w2,w0,w3,w7,w43,w4],[w9,w1,w2,w0,w3,w7,w155,w4],[w9,w1,w2,w0,w13,w7,w4],[w9,w121,w2,w0,w3,w4],[w9,w2,w0,w3,w249,w4],[w9,w2,w0,w3,w472,w4],[w192,w1,w2,w0,w3,w7,w5,w4],[w45,w1,w2,w0,w16,w3,w5],[w45,w1,w2,w0,w3,w63,w5,w4],[w265,w1,w2,w0,w16,w3,w5],[w69,w11,w1,w2,w0,w7,w5,w4],[w69,w1,w2,w12,w3,w7,w5,w4],[w69,w1,w2,w0,w22,w7,w5,w4],[w69,w1,w2,w0,w3,w53,w5,w4],[w103,w1,w2,w0,w16,w3,w5],[w267,w1,w2,w0,w3,w7,w5,w4],[w67,w8,w1,w2,w0,w3,w5,w4],[w67,w1,w6,w2,w0,w3,w4],[w67,w1,w2,w49,w3,w5,w4],[w67,w1,w2,w0,w3,w5,w77,w4],[w156,w1,w6,w2,w0,w3,w28,w4],[w156,w1,w6,w2,w0,w3,w4],[w270,w1,w2,w0,w3,w5,w4],[w129,w226,w2,w0,w3,w5,w4],[w193,w1,w2,w0,w3,w5,w4],[w193,w1,w2,w0,w66,w5,w4],[w194,w48,w1,w2,w0,w3,w5],[w194,w1,w2,w0,w3,w5,w4],[w272,w10,w2,w0,w3,w5,w4],[w195,w94,w2,w0,w3,w5,w4],[w50,w2,w12,w0,w99,w3,w5,w4],[w197,w1,w2,w0,w3,w5,w4],[w274,w10,w1,w2,w0,w3,w5,w4],[w41,w11,w1,w2,w12,w0,w5],[w68,w8,w1,w2,w0,w3,w5,w4],[w68,w1,w6,w2,w0,w3,w4],[w68,w1,w2,w0,w3,w5,w77,w4],[w68,w1,w2,w58,w3,w5,w4],[w10,w11,w1,w2,w12,w3,w5],[w10,w14,w8,w1,w2,w0,w5,w4],[w10,w14,w1,w6,w2,w0,w4],[w10,w91,w1,w2,w3,w5,w4],[w10,w118,w1,w2,w3,w5,w4],[w10,w15,w8,w1,w2,w3,w5,w4],[w10,w15,w1,w6,w2,w3,w4],[w10,w15,w1,w2,w3,w5,w189,w4],[w10,w321,w1,w2,w3,w5,w4],[w10,w46,w6,w2,w0,w3,w4],[w10,w46,w2,w0,w3,w5,w4],[w10,w38,w1,w6,w2,w3,w4],[w10,w21,w1,w6,w2,w0,w3],[w10,w21,w1,w2,w0,w3,w5],[w10,w48,w1,w2,w0,w3,w5],[w10,w8,w1,w6,w0,w3,w4],[w10,w8,w1,w2,w12,w3,w5,w4],[w10,w8,w1,w2,w0,w7,w5,w4],[w10,w8,w2,w0,w3,w13,w5,w4],[w10,w223,w1,w2,w0,w3,w5,w4],[w10,w168,w2,w0,w3,w5,w4],[w10,w1,w170,w6,w2,w0,w3,w4],[w10,w1,w171,w2,w0,w3,w5,w4],[w10,w1,w113,w2,w0,w3,w5,w4],[w10,w1,w172,w2,w0,w3,w5,w4],[w10,w1,w114,w2,w0,w3,w5,w4],[w10,w1,w57,w2,w0,w3,w5,w4],[w10,w1,w6,w2,w96,w0,w3,w4],[w10,w1,w6,w2,w26,w0,w3,w4],[w10,w1,w6,w2,w12,w3,w4],[w10,w1,w6,w2,w0,w23,w3,w4],[w10,w1,w6,w2,w0,w27,w3,w4],[w10,w1,w6,w2,w0,w3,w13,w4],[w10,w1,w6,w2,w0,w3,w28,w4],[w10,w1,w6,w2,w0,w3,w7,w4],[w10,w1,w6,w2,w0,w3,w188,w4],[w10,w1,w6,w2,w0,w3,w29,w4],[w10,w1,w6,w2,w0,w3,w44,w4],[w10,w1,w6,w2,w0,w3,w59,w4],[w10,w1,w6,w2,w0,w3,w24],[w10,w1,w6,w2,w0,w7,w4],[w10,w1,w6,w2,w27,w3,w4],[w10,w1,w377,w2,w0,w3,w5,w4],[w10,w1,w20,w2,w0,w3,w5,w4],[w10,w1,w20,w0,w3,w5,w4],[w10,w1,w173,w2,w0,w3,w5,w4],[w10,w1,w174,w2,w0,w3,w5,w4],[w10,w1,w2,w238,w3,w5,w4],[w10,w1,w2,w123,w3,w5,w4],[w10,w1,w2,w181,w3,w5,w4],[w10,w1,w2,w58,w3,w5,w4],[w10,w1,w2,w242,w3,w5,w4],[w10,w1,w2,w27,w3,w5,w4],[w10,w121,w2,w0,w3,w5,w4],[w10,w6,w2,w26,w0,w3,w4],[w10,w2,w26,w0,w3,w5,w4],[w10,w2,w0,w3,w250,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 354) (nx := stop_x_6) (decHints stop_P 4168 [0xa0113bdb82129f2,0xab81f44b6c14b44f,0xa3b1315e0df382f,0x3b43db9c32f323db,0x20f3db443e7f494b,0x3f0f5b93b12c1db0,0xf2b27f0a43b131db,0xb12bf449c7b2b528,0x2b7b2b43f5b961f3,0x7f88001df71feb3c,0x151101df71f420f1,0xebeb1deb81f5b93b,0x9ceb2ceb6b6bfbfb,0x12f9cf0feb1d1eeb,0x2db2b0325b94b29c,0xfab10e292f4621df,0x22f92f5b9a2f3bf5,0xa3b132b8b1d21df1,0x20f120f2281d20f0,0x32ff0f20f32b4b3b,0x3c5c413b32b312b3,0xeb6671fa1f8e1df2,0xbeb0e2eb7b6d0b0b,0xbeb9e1df8b7e1df7,0x5eb2bde1df2beb58,0xc6d9c6d6d9ccbcb5,0xeeb6d6cbcb6ebeb9,0x1df8b11f1df17b20,0x6d3b18bebfd8b5ee,0xb1db2b7b2217b29c,0x20f5f1dfdb55ceb3,0x81a80df13b8b15c1,0x8b15c13c5c13bdb1,0xc83b17b22152b3b1,0xb64b3b1a4f3c1813,0xbc1e14b4b3b3b6c4,0xb6c3b3b0bcab061f,0xab9dab4b9c4bf0fa,0x3b3bab9d113b3b1e,0x91ff0f00f0f0e19d,0xff0ff0f62f42ff0f,0xf3bf0feba4f1cf1d,0xb3bab6abab2caba1,0x3b11f0f9cab2c113,0x4b61f9c0043f9c3b,0x114b4b3b3b4b4b6c,0xbbcf0f12ff3fab6c,0xb3b0081f4b1122f4,0x3b142febef1df153,0x6bff1df2c20f0e2c,0xf62f20ff0f2c2c6b,0x192fa1febeb20f20,0xc220ff3f20f112c,0xb0c060aa0011ab20,0xab0b1660b00b00c0,0xb0e10b0110b0e,0xc09b0e0b4c0b9b0b,0xd1b00c03d0aa0300,0xe1b011011bab11b3,0x4f2d01e1b0b1b4c0,0x32eb1beb0aa000cb,0x1b00f6600f1b6d4f,0xb9b1e1b9c36f4d1b,0xf1b9b4d1b4d4d1,0xf2d53feb9b0e1b,0xe9b3d9b5d3d443db,0xb7c0e9b444c9b770,0xd2d0c00c001f11e1,0xacac01abab11b1b2,0xeac3d443d66fbfb0,0xe435d3d3dfb66fb3,0xe41e1b3d1b5d3d0,0x7c1e1b441b4c1b1b,0xfb1f2deb9b4c9b1b,0xbeb01b0c000c9d00,0x2c1ab2d14fa30eb1,0xd1b7c04f1b11bab1,0xdc1e1b01f0e607c4,0xc09b1b4d1b9b1b0,0xd1b00c03d0aa0430,0xb1b011011bab11b3,0x441b441b1bdc1b41,0x9b4d0b1b7c0e1b0b,0x1abab11e0c1b00c0,0xb0c0c1b001b0110,0xc05d5d00f00f0b44,0xbab11b0c1b0c1b00,0x1bdc01b1b011011,0x9b1b7c0e1b0b441b,0xbdca3e011bab15e0,0xab0447c1b001e4a1,0x11011bab10dabab0,0xb440babab1b111b0,0xbeb0c09c00fabab0,0x5ded0e4755da0a0e,0x1b9b9c4c9b9bed4c,0xb4c774c9b79b9b1b,0x41ab0b0e9b0e44c9,0xb4d0b0b4c5d9b5d4,0x41e0b440b0b9b0e0,0x9bc1f4c9b7c0e0b4,0x73f4eb3c2b7b2b9b,0xb40bc7fabab0b1e4,0x56f00f40b1ab411a,0xb9b4c4c9b40b41b,0x9bfc4473ffc45d84,0xb9b9b1b9b01f5d5d,0xb779b9b487f441b1,0xf40e9bc1f9b9b4c9,0x167c9ceb600c0487,0xe6006605f66016ab,0x66c2fed60e466fb0,0x1bedfbfb4e6fb9c,0xb740f01b1b9b440f,0x1ec9cebeb9c9c1b9,0xc9c1d1e9c2c0e9c1,0xc00c09b9b1b1b7c7,0xc01abab10c0c660,0xb007c0c0c00eb0e1,0x5d1eeb9c0b440b1,0x1101abab166ab0ab,0xb440b1b117cabab0,0xf9d9c04f00fabab0,0xb07024f6c1ab0bc0,0xb5b0b24f0b77440,0xb4c0b4c0b70b10b,0xd440b70b0b9b4c1e,0xb4c440440b1b1b5,0xe40321b4c441b1b,0xbc4fa7fabab0b5b1,0xc5d5d6644645d240,0xd447c7c4c4c7c4c4,0xe9b774cc4f4c4c44,0xa08b00c0400f44c1,0xba0f0b00c0a0f0a,0x1b441b01101abab1,0x9b4c9b1b1b7c440b,0x1d1b1b7c0b1b1b9b,0xb1e91eab9e90c3e9,0xb0c5b0c5b0c5b5ea,0xf9c0c5b0c5b0c5,0xd9c5d9c1e5d9cb1f,0x2c4d70f70fec70f5,0xc119b9b46f4d1b1b,0xb01f11b2c4c4c7c7,0x6cab6cab9b9b2ca,0x11bab11bab1b0ab,0x1b1bdc1b11b1b011,0x7c1e1bab0b441b11,0xbabab0ab09b1b4d,0x1100eab1ab1abab,0xabab14411b0b9b1b,0xabab7c0b9b0b9b9b,0xb1abab0babab0ab0,0x4101100eab0bab1a,0xb1e1b7c0b4c0b14,0xb770b5e5b0afe06c,0x70b4c9b00f9b9e00,0x5b08fe00b770b0b7,0x7c4d4d7c9e01e75e,0xc00c01b1b9ceb7e7,0xb0fb0ab1ab1fbfb0,0xb6a0f44fb66ac1ef,0xc0606dc2c2c6fbf,0x1e6ab16170f70f66,0xac6fc1e6fb1e6060,0xfc0f9c9d6440efc6,0xf1b00f66d4f63200,0xf2e1b00f1b1b01,0x9b1b7c1b9b1b36f,0xba0f0aa04a0f302b,0x101b1ab11b00c01,0x441b7c1b0e41e1b1,0xb0c0b0e1b56f1b0b,0xb1ab11b0c1b00c01,0x41b7c000e1b10101,0x1b1ab15e01beb0b4,0x1beb1e47caa1b3e0,0xb10e1b0ab01b0eab,0x1e1b10101bab1b1a,0xf1b0b441b7c1b0e1,0xe1bebeb1b1be4f34,0xab1b9c93f1ab6c10,0xbf8f1b1bf4fb2f1b,0x5d20b49b4c00f1b1,0xf5d5d4cfc4473ffc,0x4c7c1b7c1b774cf4,0xc4c9b1b1b4c4c83f,0x5e04c4400fc1f9b4,0xbeb000c3e0ab1ab1,0xeb9ceb3e47caa1be,0xb00f9becc2f51f9c,0xeb7c0bebb7f0b9be,0x9c9b9c0b0b6d7ceb,0xc7c0b6d9c0b9b00f,0xc2e0b9b0b9b7c9c9,0xb0b9b9b0b0b7c0b7,0xb4c0b7c4d9b4d4d9,0x27b669ccbcbeb7c0,0xb58bebae1df8b7b2,0x9cebeb9c0b0b52b2,0xebeb60b0bc2f651f,0xf0beb0b00f9beb9b,0x8b00c0eb7ceb7c26,0xb0aa0ed8bebfd8b,0xb00c00bed0bf8feb,0xab1ab10bebf8f0b0,0x1e0b10100b6d9c0b,0x9b9b0b9b4c0b49b4,0x7c4c0e0b7c441b0b,0x66eb0aa067b2200b,0x1010ab1ab10c00c0,0xb9b0b9b9b00f0b0b,0x9b44d0b9b7c441b0,0xab10eab0ab0660b4,0xc7c7cabab1010ab1,0xb0b440b11bdc14c4,0xab1ab0ab0abab0ba,0xb14141010abab1b1,0xcabab7c0b4c0b0b9,0xd9bfc44fc5ddb0b6,0x1b9b1b779b01f5d5,0xb9b63f0e9b7c9b9b,0x1b00c00eeb0c0449,0xf00f1e0ab1ab15e0,0x1e40044a1ba1b00,0xd0aa03d8b5c8b00c,0xb10b19f0b00c00b3,0xb1b101019f0bab1a,0x41b1b41b41b9b9b1,0x801b1b0b4c0b44c,0xc04c3d0aa03d0c,0xc00f1010ab1ab10c,0x2e0b19f4c41b41b4,0xab0ab02c0eab1b44,0x1010ab1ab10eab2c,0x9b1b1b7c1dc11b1b,0xab0b0eab0b440b9b,0x1ab1ab0bab0ab0ab,0x9b1b9b9b10100eab,0xb6c14140b9b0b1b,0xf34f9cab14dabab,0x40f0ca221b1ab10,0x7c7c3e0ab1ab16e,0xc663e41badca440,0xab14d70f0c00c00c,0xc7c7c10100c0cab1,0xd5d1b0dc04c4c0c0,0xb15b5b5e00b440b5,0xcadca1b1b3e0ab1a,0xc01e0c3e400447,0x1bab1ab170f70f0c,0x7c0dc01b1b10101b,0x440b9b9b1b1b5d5d,0xf49b1b9b4c7c4c0b,0xaa0fc8b00c00b00,0xab1ab10b00c00bfc,0xc40b9b0b49b41010,0x67b2200e0b4c1b44,0x1ab10c00c0660aa0,0xc41e0b7c9b1010ab,0xc0c0800b440b1b4d,0xf0c00c04cfc0aa0f,0x1b1010ab1ab14c93,0xe0b1b1b7c4dc41b,0xb770b08c8c00b44,0x70f70f2c70f70f2c,0xf1b01f12c14d0e2c,0x4f9c9c01f1be4f01,0x9b9b1b112c1c4ff,0xe01e41eab1e905fe,0xe05e49c53f00f9c9,0x41eab7c4d4d7c11f,0xbde90c995e41e91e,0xb0c5b0c5b0c5b0c5,0xd4d7c0c5b0c5b1ea,0x94c5d5d4c1eab7c4,0x201eab4c7c4c7c1e,0xb67b67b60b0dc0b2,0xb6567b68b2660b67,0x7b0e267b29b62252,0xb9c8bcb8b4343686,0xdf0b8b8b51f0b8b8,0x8b2b5667b228b9d1,0xbeb0b0b8b0beb8b5,0x66415f8c468b8b67,0xcb8b6a660a6a415f,0x228b0b8b0b8b9c8b,0x58b2b5600e208b7b,0x7beb0b0b8b0beb8b,0xc0dc0c22008b8b0,0x113b02d91df208d6,0xdab61d2f8b5c090,0xe0660e1df6601166,0xb64c0e60060e160,0x2e81e60b60bd2f66,0xb0b8b2e84e1df2b,0xaf83d4a75d9ab2b8,0xc1b11bab1fb1b66c,0xb441b661b1b0110a,0xac1bac1ba3facac0,0x28118213b3b1669b,0x80080ea808832232,0xe82b8b0b0b80b8b,0xb2e82b0e8da1df4b,0xb0b80b4bab0b4b4,0xb824b883c4b8b2b8,0x230080e1802283b3,0xb4b80080ea808832,0xb80b0b80b4b1c0b4,0xf4b814b883c4b8b2,0x5b5b80e188118820,0x5b5b80e91e8382b3,0x9b89b4b1c9b4b4b8,0xb1e8d0f4b2b2b89b,0xe18b014b4b14b8b4,0xb4b7b8b7b8b008b0,0xb4b8b008b0e98b04,0x1777b7b1e0b0e4b8,0x3223008118013b3b,0x80b4b80080ea8088,0x10e874b8b2b80b0b,0x66dbdb0110cc1db,0x6db2dacdb443d099,0x8da1dfbc8db3ddb6,0xb0b990b0b4b0e82b,0x180e2811334b8b0,0x8b80aa0883223011,0xb8b0b0b61fbc0b0b,0x1b000c1b300c0882,0x3e2b0b2b0b2b44ac,0xb0b2b2b552b2b447,0xe91df02b72b0e0b2,0xb145f8b5c013b103,0xe11b001b3d011ba,0x3d0b1b4c0e1b001b,0xb0b3d1b3d1b45f3d,0x84e1df2b886a41b1,0xc2b8b0b0b80b8b0e,0xb5454572b2442b83,0x2b5257b54410f2b2,0x57b2b59b9b2b9b2b,0xdf231b3dbfbf2b3c,0x1df61b54f1b7bb70,0x9b1b61b661b21fb2,0xe61b661b1b54f3e6,0x2e23b3b2861b61b1,0xb2804f66f86b6b23,0x30e2db8aa22db88a,0xc275f786c0ffb7b2,0x6677449b9b55f7b5,0x3d1b1b7c9b9b3d44,0x49b3d9b3d9b55f3d,0x9b33527b31e26643,0xdfac39f012d2d19b,0xbfb0110e0acacf21,0xd2dac2d3d443d66f,0xdfb66fb1eac2dac2,0xbfb011012d2d13d3,0x3d00ac0e923f066f,0x66fb2dacac2d3d44,0x1b01b0e01b3d3dfb,0xc661bac1b660e01b,0x1b76facac9b1bec7,0x5b0b440b9bac1bac,0xb009bac05b9be3f,0xb9bac9b669b9b00b,0xac9bac9b86facac9,0x5b8b448bfb669b9b,0xb7b00b0b05b7be3f,0xb9b1e7b07b8c0667,0x18b4b4b8bfb667b9,0x2c0e7b011017bbc,0xc0e7b9b9b7b7b099,0xb1bab111b02d2d03,0x7d0a3f171df010da,0x71df7745fdc72f7d,0xdc3f2e2d52f1b1be,0x6f9b9b2d65f1b1b2,0xf72f7d86f64f76f9,0xa6f4b755fb3f7d54,0x3201b3dbb3f7b5c3,0x12c5b11db72f7b5c,0x3b1b03db01b65f3b,0xbdb11bf7b5c320db,0xb09900e22b01101a,0x3d0e22b2dacdb442,0xc01b1bf60f11b1b2,0x103102ac1b00c030,0x1b0eb030c0d3f220,0x5074f0103db0ebac,0x39f601b1b230db03,0xab1b1abab11bac1b,0x2f370dfc3f2d5b1b,0x1b1b0e40e1b441b5,0xbb3f3d3d1b441b4c,0xe1b9b3d1b3d1b3d1,0xd3f9d9b4c9b1b7c2,0x1b612c1ab61bfb1b,0xaf66f1b1b74f65f1,0x7cfb1bac01b6060c,0xbab1323f0337c61b,0xb3fb1b52f2d5baa1,0xf90f5bfb1b0aa00d,0xadad00acac05b90,0xacac3d443d66fbfb,0xcac19fac390df64f,0xf1e3dfb66fb9b9ba,0xb1b061b61b661b60,0x1b3e61b61b72f669,0x6facac66fbfb1e06,0xb1b080dfac080df9,0xdb09b9b7c7cacac1,0xf7b5c1b32a00db03,0x6b011003db03b1c0,0xf52f7b5c1b3223f,0xc013b3b6b3b116bc,0x6b0aa01c0e6b06bc,0x1c0e6b23f6bcc6b7,0xd52f6bcc6bbd6b6b,0xcc6bcb0e6bd7fbd2,0xb0c0f1b200c030c0,0x85b811c0f1b0a03d,0x27b239c2d680e2,0x89b27b237c7c0e28,0xb27b23ebac000e28,0x9b9b89b8b80e288d,0x22b0011862255223,0x27b252d2d22000e,0x5080dfac000e22b0,0xb0c093b3b927b0e2,0xb442b09900e22b02,0xc026b0e22b53facd,0x5babab5b01100aca,0xdfac3d443d66fbfb,0xdfb6f1eac2dac370,0x1103d3dfb66fb370,0x990660e6b3b3b6b0,0xdfac6b6bcc446b0,0xc0cc6bcb660e6b37,0x3b3b6b666b6b06b0,0x6bdb446b0abab06b,0xb6bcb666b14fac6b,0x6b6bd]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w88,w8,w1,w2,w0,w3,w5,w4],[w88,w1,w6,w2,w0,w3,w4],[w157,w1,w2,w0,w7,w5,w4],[w277,w1,w2,w0,w3,w5,w4],[w200,w1,w2,w0,w3,w5,w4],[w201,w1,w2,w0,w3,w5,w4],[w281,w1,w2,w0,w3,w5,w4],[w282,w1,w2,w0,w3,w5,w4],[w283,w1,w2,w0,w3,w5,w4],[w284,w1,w2,w0,w3,w5,w4],[w285,w1,w2,w0,w3,w5,w4],[w286,w1,w2,w0,w3,w5,w4],[w287,w1,w2,w12,w0,w3,w5,w4],[w288,w1,w2,w0,w3,w5,w4],[w54,w1,w32,w2,w0,w3,w5,w4],[w54,w1,w6,w2,w0,w3,w5,w4],[w54,w1,w6,w2,w0,w3,w4],[w54,w1,w42,w2,w0,w3,w5,w4],[w54,w1,w2,w37,w0,w3,w5,w4],[w54,w1,w2,w12,w0,w3,w5,w4],[w54,w1,w2,w0,w3,w43,w5,w4],[w203,w1,w2,w0,w3,w5,w4],[w289,w1,w2,w0,w3,w5,w4],[w130,w1,w6,w2,w0,w27,w3,w4],[w130,w1,w6,w2,w0,w3,w4],[w130,w1,w2,w0,w3,w5,w4],[w290,w1,w2,w0,w3,w5,w4],[w291,w1,w2,w0,w3,w5,w4],[w292,w1,w2,w0,w3,w5,w4],[w131,w11,w1,w2,w0,w5,w4],[w131,w1,w2,w12,w0,w3,w5,w4],[w131,w1,w2,w0,w22,w5,w4],[w293,w1,w2,w0,w3,w5,w4],[w294,w1,w2,w0,w3,w5,w4],[w295,w1,w2,w12,w0,w3,w5,w4],[w104,w11,w1,w2,w0,w5,w4],[w104,w1,w6,w2,w0,w3,w4],[w104,w1,w2,w12,w0,w3,w5,w4],[w104,w1,w2,w0,w22,w5,w4],[w296,w1,w2,w0,w3,w5,w4],[w11,w89,w1,w2,w0,w3,w5,w4],[w11,w90,w1,w2,w12,w0,w3,w5],[w11,w34,w1,w2,w12,w3,w5],[w11,w14,w8,w1,w2,w0,w5,w4],[w11,w14,w1,w6,w2,w0,w4],[w11,w14,w1,w2,w12,w0,w5],[w11,w14,w1,w2,w0,w5,w77,w4],[w11,w160,w1,w2,w12,w0,w5],[w11,w48,w1,w2,w0,w3,w5],[w11,w8,w1,w6,w0,w3,w4],[w11,w8,w1,w2,w12,w0,w3,w5],[w11,w8,w1,w2,w0,w7,w5,w4],[w11,w8,w2,w0,w3,w13,w5,w4],[w11,w51,w1,w2,w0,w3,w5,w4],[w11,w362,w2,w0,w3,w5,w4],[w11,w1,w94,w65,w2,w0,w5,w4],[w11,w1,w94,w6,w2,w0,w3,w4],[w11,w1,w32,w2,w12,w3,w5],[w11,w1,w65,w2,w12,w0,w5],[w11,w1,w65,w2,w0,w23,w5,w4],[w11,w1,w83,w6,w0,w3,w4],[w11,w1,w375,w0,w3,w5,w4],[w11,w1,w57,w2,w0,w7,w5,w4],[w11,w1,w230,w0,w3,w5,w4],[w11,w1,w6,w2,w12,w0,w3],[w11,w1,w6,w2,w0,w23,w3,w4],[w11,w1,w6,w2,w0,w3,w13,w4],[w11,w1,w6,w2,w0,w3,w7,w4],[w11,w1,w6,w2,w0,w7,w4],[w11,w1,w20,w0,w3,w5,w4],[w11,w1,w382,w0,w3,w5,w4],[w11,w1,w2,w49,w12,w3,w5],[w11,w1,w2,w49,w7,w5,w4],[w11,w1,w2,w12,w0,w3,w5,w77],[w11,w1,w2,w12,w0,w3,w5,w128],[w11,w1,w2,w12,w0,w40,w5],[w11,w1,w2,w12,w0,w7,w5],[w11,w1,w2,w12,w58,w3,w5],[w11,w1,w2,w12,w3,w7,w5],[w11,w1,w2,w12,w7,w5],[w11,w1,w2,w0,w123,w5,w4],[w11,w1,w2,w0,w146,w3,w5],[w11,w1,w2,w0,w241,w3,w5],[w11,w1,w2,w0,w147,w3,w5],[w11,w1,w2,w0,w124,w5,w4],[w11,w1,w2,w0,w3,w62,w5],[w11,w1,w2,w0,w3,w152,w5],[w11,w1,w2,w0,w3,w246,w5],[w11,w1,w2,w0,w3,w47,w5],[w11,w1,w2,w0,w3,w53,w5],[w11,w1,w2,w0,w3,w5,w260],[w11,w1,w2,w0,w3,w5,w261],[w11,w1,w2,w0,w3,w485,w4],[w11,w1,w2,w0,w3,w486,w4],[w11,w1,w2,w0,w86,w5,w4],[w11,w1,w2,w0,w125,w5,w4],[w11,w1,w2,w0,w36,w5,w4],[w11,w1,w2,w0,w66,w5,w4],[w11,w1,w2,w0,w75,w5,w4],[w11,w1,w2,w0,w53,w7,w5],[w11,w1,w2,w0,w7,w5,w77,w4],[w11,w1,w2,w58,w7,w5,w4],[w11,w363,w2,w0,w3,w5,w4],[w89,w1,w2,w0,w3,w5,w4],[w297,w1,w2,w0,w3,w5,w4],[w158,w48,w1,w2,w0,w3,w5],[w204,w1,w2,w0,w16,w3,w5],[w204,w1,w2,w0,w16,w3,w5,w4],[w90,w160,w1,w2,w0,w3,w5,w4],[w90,w1,w2,w12,w3,w7,w5,w4],[w90,w1,w2,w0,w3,w40,w5,w4],[w299,w1,w2,w0,w3,w5,w4],[w300,w1,w2,w0,w3,w5,w4],[w105,w1,w2,w0,w16,w3,w5],[w34,w1,w2,w12,w99,w3,w5,w4],[w34,w1,w2,w12,w3,w13,w5,w4],[w78,w1,w6,w12,w0,w3,w4],[w78,w1,w6,w0,w3,w4],[w78,w1,w2,w0,w99,w3,w5,w4],[w78,w1,w2,w0,w3,w7,w5,w4],[w159,w14,w1,w2,w0,w3,w5,w4],[w159,w1,w2,w0,w3,w7,w5,w4],[w304,w1,w2,w0,w3,w5,w4],[w205,w1,w2,w0,w16,w3,w5],[w14,w46,w6,w2,w0,w3,w4],[w14,w46,w2,w0,w3,w5,w4],[w14,w21,w1,w6,w2,w0,w3],[w14,w21,w1,w2,w0,w3,w5],[w14,w19,w8,w2,w0,w3,w5,w4],[w14,w19,w1,w6,w2,w0,w3,w4],[w14,w48,w1,w2,w0,w3,w5],[w14,w8,w1,w6,w0,w3,w4],[w14,w8,w2,w0,w13,w5,w4],[w14,w108,w1,w2,w0,w3,w5,w4],[w14,w1,w6,w2,w26,w0,w3,w4],[w14,w1,w6,w2,w0,w3,w29,w4],[w14,w1,w6,w2,w0,w3,w24],[w14,w1,w6,w2,w0,w13,w5,w4],[w14,w1,w6,w2,w0,w13,w4],[w14,w1,w6,w2,w0,w28,w4],[w14,w1,w20,w2,w0,w3,w5,w4],[w14,w1,w20,w0,w3,w5,w4],[w14,w1,w42,w2,w0,w13,w5,w4],[w14,w1,w2,w142,w3,w5,w4],[w14,w1,w2,w0,w86,w5,w4],[w14,w1,w2,w0,w62,w5,w4],[w14,w1,w2,w0,w153,w5,w4],[w14,w1,w2,w0,w66,w5,w4],[w14,w1,w2,w0,w186,w5,w4],[w14,w1,w2,w0,w47,w5,w4],[w14,w1,w2,w0,w154,w5,w4],[w14,w1,w2,w0,w13,w43,w5,w4],[w14,w1,w2,w0,w28,w5,w4],[w14,w6,w2,w26,w0,w3,w4],[w14,w2,w26,w0,w3,w5,w4],[w79,w1,w2,w12,w3,w7,w5,w4],[w79,w1,w2,w3,w7,w5,w4],[w206,w1,w2,w0,w3,w5,w4],[w308,w1,w2,w0,w3,w5,w4],[w91,w1,w6,w2,w0,w3,w4],[w91,w1,w42,w2,w0,w3,w5,w4],[w161,w1,w2,w0,w3,w5,w4],[w310,w1,w2,w0,w3,w5,w4],[w132,w1,w6,w2,w0,w3,w4],[w207,w1,w2,w12,w3,w5,w4],[w118,w1,w6,w2,w0,w3,w4],[w118,w1,w2,w12,w3,w5,w4],[w208,w1,w2,w12,w0,w3,w5,w4],[w208,w1,w2,w0,w3,w5,w4],[w15,w209,w1,w2,w0,w3,w5,w4],[w15,w164,w1,w2,w3,w5,w4],[w15,w215,w1,w2,w3,w5,w4],[w15,w25,w1,w2,w7,w5,w4],[w15,w165,w1,w2,w0,w5,w4],[w15,w48,w1,w2,w0,w3,w5],[w15,w8,w1,w6,w0,w3,w4],[w15,w8,w1,w2,w12,w0,w3,w5],[w15,w8,w1,w2,w3,w7,w5,w4],[w15,w8,w72,w2,w0,w3,w5,w4],[w15,w8,w2,w0,w3,w13,w5,w4],[w15,w109,w1,w2,w0,w3,w5,w4],[w15,w82,w1,w2,w3,w5,w4],[w15,w1,w72,w32,w2,w3,w5,w4],[w15,w1,w72,w6,w2,w0,w3,w4],[w15,w1,w32,w2,w3,w13,w5,w4],[w15,w1,w6,w2,w12,w0,w3],[w15,w1,w6,w2,w0,w3,w13,w4],[w15,w1,w6,w2,w3,w7,w4],[w15,w1,w20,w0,w3,w5,w4],[w15,w1,w2,w178,w3,w5,w4],[w15,w1,w2,w142,w3,w5,w4],[w15,w1,w2,w235,w3,w5,w4],[w15,w1,w2,w143,w3,w5,w4],[w15,w1,w2,w0,w3,w152,w5],[w15,w1,w2,w0,w3,w47,w5],[w15,w1,w2,w0,w66,w5,w4],[w15,w1,w2,w3,w126,w5,w4],[w15,w1,w2,w3,w75,w5,w4],[w15,w1,w2,w13,w7,w5,w4],[w311,w1,w2,w0,w3,w5,w4],[w312,w1,w2,w0,w3,w5,w4],[w313,w1,w2,w0,w3,w5,w4],[w209,w1,w2,w0,w3,w5,w4],[w210,w1,w2,w0,w3,w4],[w314,w1,w2,w0,w3,w5,w4],[w315,w1,w2,w0,w3,w5,w4],[w133,w1,w2,w0,w3,w5,w4],[w316,w1,w2,w0,w3,w5,w4],[w317,w1,w2,w0,w3,w5,w4],[w318,w1,w2,w0,w3,w5,w4],[w319,w1,w2,w0,w3,w5,w4],[w80,w1,w2,w0,w5,w4],[w320,w1,w2,w0,w3,w5,w4],[w71,w8,w1,w2,w0,w3,w5,w4],[w71,w1,w6,w2,w0,w3,w4],[w71,w1,w2,w0,w3,w5,w489,w4],[w71,w1,w2,w0,w7,w5,w4],[w46,w6,w2,w18,w0,w3,w4],[w46,w6,w2,w0,w3,w7,w4],[w46,w2,w18,w0,w3,w5,w4],[w46,w2,w0,w3,w7,w5,w4],[w211,w1,w20,w0,w3,w5,w4],[w38,w25,w1,w6,w2,w0,w3,w4],[w38,w8,w1,w6,w0,w3,w4],[w38,w1,w6,w2,w0,w3,w13,w4],[w38,w1,w6,w2,w3,w7,w4],[w38,w1,w2,w0,w27,w3,w4],[w38,w1,w2,w3,w7,w5,w4],[w164,w1,w2,w23,w3,w5,w4],[w134,w1,w6,w2,w0,w3,w4],[w134,w1,w2,w0,w3,w5,w4],[w326,w1,w2,w0,w3,w5,w4],[w327,w1,w20,w0,w3,w5,w4],[w64,w19,w1,w6,w2,w0,w3,w4],[w64,w8,w1,w6,w0,w3,w4],[w64,w1,w6,w2,w0,w23,w3,w4],[w64,w1,w6,w2,w0,w7,w4],[w33,w1,w6,w2,w0,w3,w4],[w33,w1,w2,w0,w3,w5,w4],[w328,w1,w2,w0,w3,w7,w5,w4],[w60,w1,w6,w2,w0,w3,w4],[w60,w1,w2,w0,w3,w5,w4],[w92,w1,w20,w0,w3,w5],[w92,w1,w2,w0,w3,w5],[w21,w19,w1,w6,w2,w0,w3],[w21,w19,w1,w2,w0,w3,w5],[w21,w25,w1,w6,w2,w0,w3],[w21,w25,w1,w2,w0,w3,w5],[w21,w8,w1,w6,w0,w3],[w21,w1,w6,w2,w18,w0,w3],[w21,w1,w6,w2,w0,w23,w3],[w21,w1,w6,w2,w0,w3,w13],[w21,w1,w6,w2,w0,w3,w7],[w21,w1,w2,w18,w0,w3,w5],[w21,w1,w2,w0,w23,w3,w5],[w21,w1,w2,w0,w3,w13,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 354) (nx := stop_x_6) (decHints stop_P 6117 [0xc3db4b013b103db0,0xb3d011bab1c6f7b5,0x1b61b41b1b011001,0x6f3d3d0b441b441b,0xb9b3d1b3d1b3d1bc,0xb6b9bec0b1b7c0e1,0x563f49f335535536,0x11013317b7bdb5c5,0xb4480aa00e282e20,0xb3b125c0e282d2d8,0x4480aa03e2033013,0x300db25c220c0c8b,0x12213223011003db,0x2d1edb8b448b0aa0,0x3b3b1dbe7f1edb2d,0x80aa088322301101,0xb3b31b81b1b81b8b,0xaa0883223011033,0x33b3b32b80b0b4b8,0x4b3380aa03e20110,0x330133124b229b9b,0xd2d8b4480aa03e20,0x303e201101331222,0x33122abac8b44803,0x80aa088322301101,0xb8314b32b80b0b8b,0xa03e2011013315cc,0x27b229b9b8b3380a,0xa008cb02cb820110,0xab1ab85fbc2d3b0a,0x110025fab1df011b,0xd0b440b661b111b0,0x7fd6f1eab0d0d2d0,0x80a2099008ad066f,0x8c02cb83384b32cb,0x2532230110133108,0x9c08f8b2280aa052,0x3630062b2bcbdb,0xb022052250220011,0x7c0ac6abab1e6448,0x1bac01abab10e6,0xb440b661b001b011,0xfac180df18facac0,0xb13d3d661eac180d,0x803303e2033013b3,0x8db22180dfac8b44,0xaa03e2033013b3b1,0x12ad22adad8b3380,0x880220011013b3b,0x60b680b8b8080e28,0x83223011003b3b06,0x80b0b4b8080ea808,0x485582b78a4a4a2b,0x1f8c8aa5b83b3b84,0x2b2338cb32b2b8cd,0x3b44558c8cdbcb77,0x188aa8cd1f5b5b3b,0x883223011013b3b,0x3b12b80b0b8b8033,0x3803303e2011013b,0x304327b228c9b8b3,0x78242422b5ceb823,0xd8c8aa2284485544,0x1b8d019912b2b8c3,0x40baa1b001b01100,0x661e8daa0e98d0b4,0x2b2db82334433d3d,0x8c3d44558c8c4477,0x11013b3b188aa22,0xb228033052253223,0x4b12b2bdbdb8c3d8,0x2be2f301df54444f,0x2b0b2b0b0e2b222b,0xb2b0b0b2b0b4471e,0x4b79b2b411df2b70,0x9b21f4c9b84f7bfd,0x449b9b1b1b0e9bed,0xded9b0e44c9b4c77,0xe9bed9bed9b84fe,0xf7b2b70e2b552b2b,0xb2b7b4410f2b2b10,0xb44542b7b2b7b9b9,0xb0b8b8b553c8b2b7,0x7b2b10f2b3c8b2b0,0x4bed7b7b8b1e0b44,0x8b014b4b14b50e05,0x4b7b8b7b8b08b0e1,0x54b4b54b8b09904b,0xf738f0777b7b1e0b,0xbab110b0077f91d,0xfc8f45f077010dab,0xb0b77d77571dfd2,0xb0b6c07f9b9b3e7,0x77d7f6f84ff2f1e7,0x8bb5fcd8b0a1df0e,0x4b9b81a1df95ff6f,0xdf95ff2f7b5c7b2b,0xb07f3b15b112a1,0x38f544b670df0b4b,0x82b2280b118184b1,0x80b0b80b4b86990e,0xb0b4b1e83c4b8b2b,0xb70b0b70b1df6c1a,0x2b7442b2b70b22e0,0xb775e0b4472b48f,0x70b0b2b2b0b0b557,0xe72e0b4472b89f2b,0xb0b0b1df0b70b2b0,0xb9b0b00b7010b0b5,0xb770b70b0b70b9b0,0xb9b9b0b0e70b0b70,0x5b3b3b80b70b0b70,0xab0882b82b8080b0,0xb2b80b0b80b8b808,0x9b69f878b1e872b8,0xb228080b05b81c87,0xb0b80b8b80870882,0x448b1e872b8b2b80,0x40b660b0b6ec1e0b,0xe0b3e40b40bf6f1e,0x79f4c9b7c0e0b443,0xcc1df660b5b19b9b,0xab415b11ab40b0b7,0xb1dfdc40b0b707f1,0x4c4c9b4641baaf65,0xe9bfc9b60f40b9b,0xb4fc441b1b9b9b1b,0x9bfc9bf2ffcfc9b9,0x4c9b779bfc449bfc,0xc4fc40e9b79f9b9b,0x77013b3bbc3b111,0xcb0aa0776b1ccc6b,0x78c71cbcbcd0f0e7,0x7cb0e730f30f1c5e,0x82b8080b098ab90e,0xb8b80080ea80882b,0xe872b8b2b80b0b80,0xb0b2b0e8b2b8b8b1,0xe42b440b0b2b0b2,0xb1c82b3c8b8b442b,0x2b9b9b7b8332b881,0x99f4eb8852b552b8,0xe4a5f4eb0e42b7b4,0xb2b0b441e8b2b3c0,0xe2b8b2b8b0b0b2b0,0x55442b7b2b2b10f0,0x7b7b2b2b7b441e2b,0xb7b9b9b2b77b2b2b,0xb2b7b2b2bfd2b7b2,0xb2b8b2b8b22442b7,0xb2b8b0b0b2b0b2b0,0x2b3c442b0e42b8b8,0xb3c42242b2b50e25,0x2b79b2b2b3c3c2b2,0xc53c2b2b557b4c4c,0xb442b3c2b3c0e2b3,0xb9b2b9b2bbd2bbd2,0x2b42b2b57b2b57b2,0xb95ffc2b99f2b42b,0xbd7be2fbd7bbd9b9,0xbfc71fbdfcbd2b2b,0x72b2b769f7b9b9b7,0xbc1f73f9b79ffc9b,0x7ba5f7b59ffde6f9,0xe2b42b15f2b4fcfc,0x42b2b8877552b770,0x22008bcc442b42b4,0x2b0b8b72b8b50e25,0x58b8b52b2b440b0b,0xb4b50e25221e12b7,0xb2b440b0b2b0b994,0x23b3b2b3c54b4b52,0xb2b0b4b4b50e252,0x3c58b8b52b2b440b,0x7872b79b2b552e2b,0x2b2b89f72b72b557,0x8381b1c842b42b44,0xb0b80b532358838,0x81c8db8b580e52b8,0x87502050e82b0880,0x852b8b2b80b0b80b,0x215880e1881878b5,0xb0b80b4bcb0b4b51,0x8cb4b5854b8b2b80,0xb23b50e82b83b3b8,0xb80b81fbc0b0b53,0x3c4b5852b8b2b80b,0xb80b50e250e82288,0x83c8b585442b80b0,0x42b0b50e25aa4422,0x48b58b53e42b2b0b,0xb480b5a2a54aa84,0xab94545442b8b2b8,0xe82b2280b80b898,0x2b80b0b80b8b86aa,0x3b3b98b1e88c2b8b,0xe82b82b80b80b89,0xb80b0b80b8b88caa,0xb1e18b1e88c2b8b2,0x874b88aa81144182,0x848554b2b2b88c6c,0xa833440e39b88ab4,0xb2b558c9b877b88a,0xe383b3b84848552,0x43fbc9b9b7b83344,0x48442b2b559b9b87,0x118118820f4b8148,0x983348843382b35b,0x874b1c9b4b4b85b9,0x4848444b2b559b9b,0x870044033088086b,0x2b48f72b55778778,0x9b8855884848442b,0xe2b10f7b2b9b9b8,0xc83d499f48fc87b8,0x559b9b7b0e82b881,0xbc3b3b0e852b552b,0xab0e82b2280b80b8,0xb2b80b0b80b8b868,0x3b004b8b1e83c2b8,0x413223011003b44f,0xf2bf4b51150aa014,0x1df8c6c0e4b101d,0x20011013b3b127f0,0x9b53350220344302,0x4b8b14b8b668c69b,0xb0e18b0114b4bfaf,0x3c8b3c8b4b4b008,0xb0e4b8b008b0e98b,0xb6d8b8b777b3c1e0,0x5cbcb7b227b6d0b0,0xb7b7b6ebeb652b2b,0xe6da60df8bcbcb8,0xdcb23ba60dfa60df,0xb56b516b10e8b12f,0x30e6b36b301df316,0xb16b6b13b16b8e2f,0xb0aa05e201101e36,0x3b3229c2d228b448,0x24423223011033b,0xb6c6c2b4b52250aa,0xb8b8b0bcb0b6d2b2,0xb652b2b50e0b227,0xb8b0b0b8b0b7b6eb,0xb4c0b0b3bf501df0,0xb1b71b1b71b71b79,0xb5b4bf1b771b1b11,0xe1b0b771b1b0701,0x1b1b4c0b1b4c1b4c,0xfe012e00b71b1b0b,0xb1e5b1b5b5b1b06,0x4c1b5bf1bbe00b77,0xb3b0b770b0b1b71b,0x5834bf1b01b0101,0xc201b25bf1b01b22,0xdc1b220369b401b7,0x23011013b3b161b0,0x50aa02441b421b32,0x1dfcb662b6e1b522,0xf60b69a1df6d667f,0x562b5eb662261b1d,0x168b1e6fb626f0e6,0xe066031df660161d,0xd60e466fb0e60110,0x1d61d1d61de21dfe,0xedfbfb4e61d6fb1d,0x60fb0e60110161d1,0xdfed60e4660060e9,0x1d661dfb1d1d6131,0xb60e466edfbfb0e6,0x6605b6e3f62cf0,0x9b9b64c9b0e6060b,0x64c6fb47f4c37f66,0x63cf8b60e466fb2e,0x7b0e6060b05b6e3f,0xfb6bf63c7b7b0660,0xb4b5b12cfb0e64c6,0xdf7c9b6c2c58f1b9,0x4b3c8b58f1b1b511,0xbc3c1c61df8b3c0e,0xc3c0110113cbcfaf,0xc1d7b7b09907b7b2,0x1d03c7b3c7b4c4c3,0x117dab0dab7d107d,0xe7ddc7d07d271df0,0x871df971df7d0e71,0xd1d7d1debc5f7c7c,0xf7d1d58f1d1d8bf1,0xd111df4c4c7d7d68,0x7d54f7d7d37f7bf7,0xdcd2ccdcd1d84f7d,0xbeb7c7c6b6bcdcd9,0xb1d1d68f33f0e1de,0x9b70102129b9b1b1,0xab616ab1511df51b,0xdf8bf1ddb1df45b6,0x21f7cc5ffb21f980,0x1dbaf45baa61ab7c,0x5b690f67cc5f21f,0x466fb0e606ad0066,0xf7bf66bc1dfed60e,0xe6f8f6fb9bf290d,0x6bedfb6edfb0e64c,0x1df2b1d21f33f1d,0xcec119c6bfc60dfa,0xe1d21fecec9dec2,0xf9c9c7c7c1d1d68f,0x21f47f9bf901df21,0xe61e09b9b1b1b1d,0xfe70df111df1e6fb,0x1e67c6e70df6fb21,0x22e1df213b9b9b,0xf1f33f6ad1df7011,0xcb1ebc5f3cfd652b,0xcbbd1df011cb0e3b,0xbcb0aa06b6b1ccb0,0xdd1dfed1dfcb0e7c,0xf1fcb6bcbcc33fcb,0x30fcb33fcbcb6bcb,0x1df811dfebc5fcb,0xe130fcbcb6bcb6bb,0x7bebeb7baa0e3eb1,0x383eb1d6b6b7e1df,0xaa2b2b881e17b7b3,0x55de1dfee1df0e2b,0xb3db2b7b8383eb1d,0x3cc7b6b6b7bdb7bd,0x1e3db0e31b1b0e9b,0x2b2b002b2b880011,0xb6b12b7b331d1d55,0x992b0e385b112b12,0xdf7b2b0e4b2b2b5b,0x1dcc5532bcc1dfe1,0x8800112b7b33830e,0xe6559c1d66002b6,0x7b3c7b3c2b7b339c,0x12ff1f559b9b7b3c,0x111e2b339b9b6b6b,0xdf8b2b2b8b2b2b88,0x4c1d30f554c4c0f1,0x88001d6b2b7b334c,0x70df66b2b66002b6,0x1006602b7b2b633e,0x466fb0e65b6ab601,0x1d69c6af1dfed60e,0xfb21f980dfabf1e6,0x3b60110edfbfb0e6,0x46609906b0e65b3b,0xc6cbcbbf1dfed60e,0xfcbcb0e6cb66b6b9,0x522e6f3233223330,0xf78fbd5c3e20e35c,0xc59f5c2b2b5c2383,0x3223011002200e23,0x1d8b448b2aa23113,0x3b3b128febeb1d9c,0xb1e203301e201101,0x7b1e2eb66b6b6448,0x60110066016ab17b,0xd0d660b4461b110e,0x6b266f0e6ab6ab60,0x1332230110355302,0xfc11df24420aa031,0x1005501e2b6b5cb2,0x8b2aa20110322301,0x6ab12babab5b8b44,0x1b000e6011006601,0xf666c1df0b60e466,0x6d11df6590dfe11d,0x6b0e26edfb2e600f,0x6b3b3b243226b6b2,0x12b2b22aa8cd1f5b,0x6aa01100660199,0x1e6aa2e960b4461b,0x248c2726edfb668d,0x8ced8d8dabab2432,0x3b123a2b2b22aa88,0x30033223011013b,0xcfbd1fd1f2aa2055,0x6b373212b2bfbfb8,0x432270e37755006b,0x70e3551e134b7734,0x551edb9b9b344322,0x7b7bdbdb2b2b6b6b,0xb157bdb5dbdb4c4c,0x95b34b5b115b14b4,0xdb30e9b33db335b9,0xb14b30e034b334b3,0x18b0114b4bfaf4b8,0xc8b3c8b4b4b08b0e,0xc1e0b34b4b309903,0xdabbbf10770777b3,0xf7d770770116cab0,0x70b0b757f7dd2f5a,0x70b0b6ccbf9b9b3e,0xdf0e757f55fa9f1e,0xa1df57f3ebf026a1,0xfdbf3c5cdb2b4b27,0xbf8b780df6c122a9,0xbfcbf891df3b5b1b,0x3b37b346a1df00bd,0x3443322370e3553b,0xb2b0b7bbf1669b9b,0x57f4464c4401e470,0x64460e1b1e41b41b,0xb7cbf3c1df6ab61b,0x64467c2e640bb9f0,0x4cb9f4ca9f664c64,0x9b69b676644664c6,0x1cc0e3bbc146469b,0xcb1c1ccb7707701,0xcbcbccc776b6b0aa,0x76b77cccc5e78c7c,0x9b70e3aa5537b76b,0xb7b34b1e1341e28c,0x2232b8c9b70e3aae,0x3aa37b5b5b3b3b34,0xab342232b8c9b70e,0xe3aa8832b9b2bab,0x8b1c3422348c9b2b,0x8b730e03882b8b00,0x38b32b2b0b0b2b0b,0x3884b4b3b3b2b78b,0xb22fbc0b0b33b33b,0x2bc9f2b2b0b0b2b0,0xb4b12b7b8b38b32b,0xb882b34b5b112b14,0x34b9b4b335b992b2,0xb332b9b9b2b34bcc,0x71b0e24b2b334b32,0x31e2b1e42277372b,0x2b3377222b74c2b3,0x6e1df1e2b1e42b77,0xe2bdbccdbf6b2b55,0xb32bc4fb9f92fcc0,0x13b3b11e2bc9f7b2,0x2aa2244232230110,0x420e32b0b0b2b0e3,0xa258853223011024,0x1331b1b0e0b0e32a,0x2588532230110122,0x220330b0b332aa,0x32aa258853223011,0x1e98c6c4b4b311,0xe462b6db1e2001b6,0xe21e41e91e209901,0xe45e240401b01b01,0x53223011013b3b11,0xb1b0b0b332aa2522,0x223011013b3b1331,0xc4c35532aa202203,0x3011023b3b28cdb8,0xb0b330aa02882322,0x1df2b30b0b91fbc0,0x223011012211e392,0xf0b4b330aa028823,0xb332b0b0b2b34bd0,0x3011012214b8b332,0x1130aa023b3b2322,0xb6c4bcb2b4bcb4b3,0x3b12b9c2b2b6c6c2,0x28820220022013b,0xe32b0b0b2b0e30aa,0xb202b022013b3b10,0x30030aa021120222,0xb2b0b2b2b770e2b7,0x2db1b1b2bdb2b6b2,0x7b2bdb2b62bdb61e,0xb61e2326b1b1bfbf,0x6b580df6b7b632f6,0x6fd4f1bb21df61e2,0xe232e21b9b1b7b63,0x13b3b17b6580df61,0xb448b03305e20110,0x8b8a1df01e2ebac8,0xc21df8be0f013b10,0x11000ba0f01abab1,0x1b1b7c4461b441b0,0xa0f0bc21dfa0fa0f,0xb9b9b4c9b0ba0f0b,0xb52b30a8b7c0b1b1,0xe32b2b32b332b6b2,0xb1e3539b9b32b2b0,0xb19d19d9dfb9d0e2,0xefb0fb09dfb9d9df,0xf44fb66acfb10100,0x11e2c62c6fbfb6a0,0xe60601e62c62c16,0x6ac6fc1e6fb61010,0xe9dfb19d16440efc,0x6acfb9dfb1010fb0,0xbfb6a0f44fb09906,0x1062c2c1612c2c6f,0xac6fc1e6fb62c610,0x6b644fc0990fcfc6,0xe06b13b3b6b3b11,0x1e0a06b0cb6b1c6b,0xb05b0e6b0076b76b,0xb231df3e06b06b76,0xdf7cecf61b61b006,0x331df1b601b0831,0xf10dab1bab111b1e,0xda3f081df7d0e0d9,0xcf1b1b3e01b01e77,0xf0cf1e0d9f0775b1,0xf61b61bec2d1df76,0x67c0e6731df1b01c,0xf380df0cf0e64c1e,0x6380df6331df731d,0xe09b9b61b0066006,0x50e31b63e01bd9f4,0xdf6006b6b60e363,0x36b313007b7b3338,0xb7b5b6b555b5b003,0x61000e601b660066,0xb625f67c0110011,0xe65b5b660d6ab644,0xf90f66b31df66ab0,0x2200363000e6c31d,0x62260588502200,0xb66ab66ab0e6448b,0x220022003306ab6a,0xb8b448b0aa012210,0x5b0e3bcb15b5b2b2,0xe06bcbcc6b0cb11,0xcb5b001e71e0a0cb,0xc3e0cb0775b05bcb,0x1b7cd61df1b00cbc,0xcf7c6cf00c0041df,0x15bab0dab7d11e04,0x1df7db71df7d07d1,0xf5b3e05b01e70007,0xcf1e07d0775b7d4c,0xf0c04b1df667c7d5,0xb6ac0e67c6ecec60,0x4d6790df5cf669b9,0x5b64c6600660066,0xd1000eab0abfbab0,0xb01101b661b0110,0x5bab5b0d5bab0b44,0xbabfb0e5b241df5b,0xf5b5b8cf5b441dfa,0xdf341df5b5be9f90,0x11005ab5005b901,0x5baaab001103223,0xeab5bab5b8b448b0,0x741dfab5babab0d0,0xbab5bab5baba01df,0x6600110661ab6105,0xb41df6440b01b600,0xf70dfa41df66acf6,0xc66c41df66f70df6,0x22013b3b1669cff,0xb006226003300220,0xf70df66d41df6448,0x703e76fc6e41df66,0xaf2e5b6e07005e70,0xb1e00e5bfaf5b5bf,0x7f251df151dfce05,0x78b78b5e0b01dfd,0x8b78b78b78b0e070,0xfe05e5b4e07007,0xb5e03c7b351df7b,0xf5b9b0665b9b40b4,0xc0b9b0e05b5bc51d,0xccf9b5b5b005b0b0,0x60e5bf9f1e5bfb9b,0xb7b48b48b5b5b65b,0x5b0b0c0b7b0665,0x7b0fb7bdcf7b5b5b,0xb60e5b005b5b8d5b,0x5b6c40b40b1e5b65,0x5bd51df5bfb05bfb,0x5b0b0c0bfb0e05b,0xe5bfb4e5b9b669b0,0x5b3c48b48bfb0af1,0x5b0b0c0bfb05bfb,0x5bfb05b5b7b667b0,0x1e5bfb5b005b5b8d,0xe70703e73e0fbbcf,0x9f2e5b02fe05b005,0xe00e5b951df5b5bf,0xb37f86f851df1af5,0x1affbfb40b40bfb9,0x9bfb9b5be3f5b9b,0x69b9b0b00b09b0fb,0x64640b66c69bfb0e,0x605b665b0e60e5b6,0xfb660c60b0606060,0xb40b40b5b6c6f7f6,0x5bfb2e5b951df1e5,0x5b05b05b05b5bfb,0x51df0c350df0b00b,0xfc5b5b69b69b47fb,0xf664640b9b9b64c6,0xafb51df470df851d,0xe6470df6e3f665b0,0x1e6fb60b06060601,0xf5b7b7b48b48b69b,0x9b9b0b00b07b5be3,0xbfb607b8c0667b7b,0xb0e65b66c4648b67,0xf6fb665b60b06065,0xb6c48b48b0660685,0xb05b5bfb5bfb3e5,0xb6bff51df5b5b0b0,0x5b5b05b5b67b67]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w21,w1,w2,w0,w3,w7,w5],[w330,w1,w2,w0,w3,w7,w5,w4],[w135,w31,w1,w2,w0,w3,w5],[w135,w1,w2,w12,w0,w3,w5],[w135,w1,w2,w0,w23,w3,w5,w4],[w332,w1,w2,w0,w3,w5,w4],[w106,w31,w1,w2,w0,w3,w5],[w106,w1,w2,w0,w23,w3,w5,w4],[w106,w1,w2,w0,w22,w3,w5],[w106,w1,w2,w0,w3,w13,w5,w4],[w106,w1,w2,w0,w3,w7,w5,w4],[w39,w1,w2,w0,w16,w3,w5],[w39,w1,w2,w0,w16,w3,w5,w4],[w19,w8,w6,w0,w3,w4],[w19,w8,w2,w0,w3,w7,w5,w4],[w19,w1,w6,w2,w0,w27,w3,w4],[w19,w1,w6,w2,w0,w3,w28,w4],[w19,w1,w6,w2,w0,w3,w7,w4],[w19,w1,w6,w2,w0,w3,w24],[w19,w1,w2,w0,w16,w3,w5],[w19,w1,w2,w124,w3,w5,w4],[w336,w1,w2,w0,w16,w3,w5],[w337,w1,w2,w0,w3,w5,w4],[w338,w1,w2,w0,w3,w5,w4],[w339,w1,w2,w0,w3,w5,w4],[w216,w1,w6,w2,w0,w27,w3,w4],[w25,w1,w57,w2,w0,w7,w5,w4],[w25,w1,w6,w2,w0,w27,w3,w4],[w25,w1,w6,w2,w0,w3,w24],[w25,w1,w6,w2,w0,w7,w5,w4],[w25,w1,w6,w2,w0,w7,w4],[w25,w1,w42,w2,w0,w7,w5,w4],[w25,w1,w2,w12,w7,w5,w4],[w25,w1,w2,w0,w75,w5,w4],[w25,w1,w2,w0,w117,w7,w5,w4],[w25,w1,w2,w0,w127,w5,w4],[w25,w1,w2,w0,w40,w5,w4],[w25,w1,w2,w0,w7,w43,w5,w4],[w81,w8,w2,w0,w3,w7,w5,w4],[w81,w1,w57,w2,w0,w3,w5,w4],[w81,w1,w6,w2,w0,w3,w7,w4],[w81,w1,w2,w0,w3,w117,w5,w4],[w107,w1,w2,w0,w16,w3,w5],[w31,w8,w6,w0,w3,w4],[w31,w8,w2,w0,w3,w7,w5,w4],[w31,w1,w6,w2,w0,w3,w7,w4],[w31,w1,w2,w0,w16,w3,w5],[w31,w1,w2,w0,w146,w3,w5],[w31,w1,w2,w0,w3,w152,w5],[w217,w1,w2,w12,w0,w3,w5],[w340,w2,w0,w3,w5,w4],[w341,w1,w2,w0,w3,w5,w4],[w342,w1,w2,w0,w3,w5,w4],[w343,w1,w2,w0,w3,w5,w4],[w344,w1,w2,w0,w3,w5,w4],[w345,w1,w2,w0,w3,w5,w4],[w218,w48,w1,w2,w0,w3,w5],[w166,w1,w2,w3,w7,w5,w4],[w347,w48,w1,w2,w0,w3,w5],[w136,w1,w2,w0,w3,w7,w5,w4],[w136,w1,w2,w0,w3,w5,w4],[w48,w1,w2,w18,w0,w3,w5],[w48,w1,w2,w12,w0,w3,w5],[w48,w1,w2,w0,w22,w3,w5],[w48,w1,w2,w0,w3,w7,w5],[w48,w1,w2,w0,w3,w7,w5,w4],[w8,w1,w6,w18,w0,w3,w4],[w8,w1,w6,w12,w0,w3,w4],[w8,w1,w6,w0,w27,w3,w4],[w8,w1,w6,w0,w22,w3,w4],[w8,w1,w6,w0,w3,w28,w4],[w8,w1,w6,w0,w3,w7,w4],[w8,w1,w6,w0,w3,w24],[w8,w1,w2,w18,w0,w7,w5,w4],[w8,w1,w2,w49,w0,w3,w5,w4],[w8,w1,w2,w12,w3,w7,w5,w4],[w8,w1,w2,w0,w16,w3,w5],[w8,w1,w2,w0,w16,w3,w5,w4],[w8,w1,w2,w0,w58,w3,w5,w4],[w8,w1,w2,w0,w22,w7,w5,w4],[w8,w1,w2,w0,w3,w62,w5,w4],[w8,w1,w2,w0,w3,w63,w5,w4],[w8,w1,w2,w0,w3,w53,w5,w4],[w8,w1,w2,w0,w3,w101,w5,w4],[w8,w1,w2,w0,w3,w40,w5,w4],[w8,w95,w2,w0,w3,w5,w4],[w8,w6,w26,w0,w3,w4],[w8,w6,w0,w3,w13,w4],[w8,w2,w30,w0,w3,w5,w4],[w8,w2,w12,w0,w3,w13,w5,w4],[w8,w2,w0,w3,w36,w5,w4],[w8,w2,w0,w3,w47,w5,w4],[w8,w2,w0,w3,w13,w7,w5,w4],[w8,w2,w0,w13,w7,w5,w4],[w137,w1,w6,w0,w3,w4],[w137,w1,w2,w0,w3,w7,w5,w4],[w221,w1,w2,w0,w3,w7,w5,w4],[w224,w1,w6,w0,w3,w4],[w348,w1,w2,w0,w3,w5,w4],[w51,w1,w2,w0,w3,w5,w4],[w108,w1,w6,w0,w3,w4],[w108,w1,w2,w0,w3,w7,w5,w4],[w167,w1,w2,w0,w3,w5,w4],[w351,w1,w2,w0,w3,w5,w4],[w109,w1,w2,w0,w3,w5,w4],[w52,w1,w2,w0,w16,w3,w5],[w168,w2,w18,w0,w3,w5,w4],[w355,w1,w2,w0,w16,w3,w5],[w82,w1,w6,w2,w0,w3,w5,w4],[w82,w1,w6,w2,w0,w3,w4],[w357,w1,w2,w0,w3,w5,w4],[w227,w2,w0,w13,w7,w5,w4],[w110,w1,w2,w0,w16,w3,w5],[w93,w1,w2,w0,w16,w3,w5],[w93,w1,w2,w0,w3,w62,w5],[w1,w169,w2,w0,w7,w5,w4],[w1,w111,w6,w2,w0,w3,w4],[w1,w111,w2,w12,w0,w3,w5],[w1,w111,w2,w0,w7,w5,w4],[w1,w94,w83,w2,w0,w3,w5,w4],[w1,w364,w2,w0,w3,w5,w4],[w1,w365,w2,w0,w3,w5,w4],[w1,w366,w2,w0,w3,w5,w4],[w1,w95,w6,w2,w0,w3,w4],[w1,w95,w2,w0,w22,w3,w5],[w1,w72,w112,w2,w0,w3,w5,w4],[w1,w32,w2,w0,w16,w3,w5],[w1,w32,w2,w0,w3,w63,w5,w4],[w1,w171,w2,w18,w0,w3,w5,w4],[w1,w371,w2,w0,w16,w3,w5],[w1,w228,w6,w2,w0,w3,w4],[w1,w373,w2,w0,w3,w5,w4],[w1,w113,w6,w0,w3,w4],[w1,w113,w2,w18,w0,w3,w5,w4],[w1,w83,w6,w0,w3,w4],[w1,w83,w2,w0,w3,w7,w5,w4],[w1,w172,w2,w0,w3,w7,w5,w4],[w1,w114,w6,w0,w3,w4],[w1,w114,w2,w0,w3,w7,w5,w4],[w1,w376,w2,w0,w3,w7,w5,w4],[w1,w57,w2,w12,w3,w7,w5,w4],[w1,w57,w2,w0,w22,w7,w5,w4],[w1,w57,w2,w0,w3,w53,w5,w4],[w1,w57,w2,w0,w13,w7,w5,w4],[w1,w230,w0,w3,w5,w4],[w1,w6,w20,w0,w3,w4],[w1,w6,w2,w96,w0,w3,w4],[w1,w6,w2,w122,w0,w3,w4],[w1,w6,w2,w97,w0,w3,w4],[w1,w6,w2,w84,w0,w3,w4],[w1,w6,w2,w26,w18,w0,w3,w4],[w1,w6,w2,w26,w0,w3,w7,w4],[w1,w6,w2,w18,w0,w23,w3,w4],[w1,w6,w2,w18,w0,w27,w3,w4],[w1,w6,w2,w18,w0,w3,w29,w4],[w1,w6,w2,w18,w0,w3,w44,w4],[w1,w6,w2,w18,w0,w3,w24],[w1,w6,w2,w18,w0,w7,w4],[w1,w6,w2,w49,w0,w3,w4],[w1,w6,w2,w30,w0,w3,w5,w4],[w1,w6,w2,w30,w0,w3,w4],[w1,w6,w2,w177,w0,w3,w4],[w1,w6,w2,w178,w0,w3,w4],[w1,w6,w2,w143,w0,w3,w4],[w1,w6,w2,w12,w0,w99,w3,w4],[w1,w6,w2,w12,w0,w23,w3,w4],[w1,w6,w2,w12,w0,w3,w13,w4],[w1,w6,w2,w12,w0,w3,w7,w4],[w1,w6,w2,w12,w3,w7,w4],[w1,w6,w2,w0,w145,w3,w4],[w1,w6,w2,w0,w16,w3],[w1,w6,w2,w0,w16,w3,w5],[w1,w6,w2,w0,w16,w3,w4],[w1,w6,w2,w0,w58,w3,w4],[w1,w6,w2,w0,w240,w3,w4],[w1,w6,w2,w0,w115,w3,w4],[w1,w6,w2,w0,w147,w3,w4],[w1,w6,w2,w0,w23,w22,w3,w4],[w1,w6,w2,w0,w23,w3,w28,w4],[w1,w6,w2,w0,w23,w3,w24],[w1,w6,w2,w0,w430,w27,w3,w4],[w1,w6,w2,w0,w185,w3,w4],[w1,w6,w2,w0,w27,w3,w13,w4],[w1,w6,w2,w0,w22,w7,w4],[w1,w6,w2,w0,w3,w125,w4],[w1,w6,w2,w0,w3,w62,w4],[w1,w6,w2,w0,w3,w63,w4],[w1,w6,w2,w0,w3,w116,w4],[w1,w6,w2,w0,w3,w36,w5,w4],[w1,w6,w2,w0,w3,w36,w4],[w1,w6,w2,w0,w3,w47,w4],[w1,w6,w2,w0,w3,w13,w28,w4],[w1,w6,w2,w0,w3,w13,w7,w4],[w1,w6,w2,w0,w3,w13,w24],[w1,w6,w2,w0,w3,w28,w253,w4],[w1,w6,w2,w0,w3,w28,w7,w4],[w1,w6,w2,w0,w3,w28,w187,w4],[w1,w6,w2,w0,w3,w53,w7,w4],[w1,w6,w2,w0,w3,w53,w4],[w1,w6,w2,w0,w3,w101,w4],[w1,w6,w2,w0,w3,w40,w4],[w1,w6,w2,w0,w3,w7,w29,w4],[w1,w6,w2,w0,w3,w7,w59,w4],[w1,w6,w2,w0,w3,w7,w24],[w1,w6,w2,w0,w3,w187,w4],[w1,w6,w2,w0,w13,w7,w5,w4],[w1,w6,w2,w0,w13,w7,w4],[w1,w6,w2,w0,w28,w7,w4],[w1,w6,w2,w27,w3,w7,w4],[w1,w20,w2,w18,w0,w3,w5,w4],[w1,w20,w2,w0,w3,w7,w5,w4],[w1,w20,w18,w0,w3,w5,w4],[w1,w20,w12,w0,w3,w5,w4],[w1,w20,w0,w434,w3,w5,w4],[w1,w20,w0,w22,w3,w5,w4],[w1,w20,w0,w3,w251,w5,w4],[w1,w20,w0,w3,w7,w5,w4],[w1,w20,w0,w3,w5,w191],[w1,w173,w2,w18,w0,w3,w5,w4],[w1,w174,w2,w0,w3,w7,w5,w4],[w1,w42,w2,w0,w16,w3,w5],[w1,w42,w2,w0,w115,w3,w5,w4],[w1,w42,w2,w0,w3,w36,w5,w4],[w1,w42,w2,w0,w13,w7,w5,w4],[w1,w2,w96,w0,w3,w5,w4],[w1,w2,w384,w0,w3,w5,w4],[w1,w2,w385,w0,w3,w5,w4],[w1,w2,w122,w0,w3,w5,w4],[w1,w2,w387,w0,w3,w5,w4],[w1,w2,w388,w0,w3,w5,w4],[w1,w2,w97,w0,w3,w5,w4],[w1,w2,w84,w0,w3,w5,w4],[w1,w2,w18,w180,w3,w5,w4],[w1,w2,w49,w0,w3,w5,w77,w4],[w1,w2,w49,w3,w7,w5,w4],[w1,w2,w175,w3,w7,w5,w4],[w1,w2,w394,w0,w3,w5,w4],[w1,w2,w176,w3,w7,w5,w4],[w1,w2,w234,w3,w7,w5,w4],[w1,w2,w30,w3,w7,w5,w4],[w1,w2,w30,w7,w5,w4],[w1,w2,w61,w0,w3,w5,w4],[w1,w2,w396,w0,w3,w5,w4],[w1,w2,w37,w0,w16,w3,w5],[w1,w2,w143,w3,w7,w5,w4],[w1,w2,w398,w0,w3,w5,w4],[w1,w2,w12,w0,w179,w3,w5,w4],[w1,w2,w12,w0,w237,w3,w5,w4],[w1,w2,w12,w0,w16,w3,w5],[w1,w2,w12,w0,w35,w3,w5,w4],[w1,w2,w12,w0,w3,w86,w5,w4],[w1,w2,w12,w0,w3,w63,w5],[w1,w2,w12,w0,w3,w153,w5,w4],[w1,w2,w12,w0,w3,w5,w257],[w1,w2,w12,w180,w3,w5,w4],[w1,w2,w12,w145,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 354) (nx := stop_x_6) (decHints stop_P 6177 [0xf6fc4648b7b7b63c,0x60e3f665bbcff51d,0xb1e6fb6470df60b0,0xc640f72212066067,0x8b8b10101078b7b3,0xb8b008b8b078b0e1,0xb0b770b0b8b7557,0xbcb448b228b00e20,0xc8b75578b1e0b008,0x55078b7228b777b3,0xaa00110322321120,0xb5b6b6b5b8b448b0,0xb8b1010105b5b2b2,0x3008b8b06b8b0e18,0xb76b6b0b8b73c8b3,0x808b078b12210b0,0x1e0b008b6b8b888b,0x8b778b778b7b7b33,0xb37228b278b73b3b,0x227bcdcb0b0b78b7,0x52b2b58bcb6d8b7b,0x9b0bcb0bcb6cbeb6,0x6dcb9ccbcb0b0bcb,0xcbfd8b1010cbcb9c,0xd1b10d10b0b3b18b,0xb0e15b0d1b981df0,0x1b0d0d1bf81df0d1,0xd11881df9b1b9b0d,0xf5b1b5b2af1bee10,0x361df6c5b4cf5b88,0x8f1b67f1bf9f9b5b,0xb6c6c9b9b1b9b1b5,0xaf5b00c67f21d1b9,0xf1bfb3d1df00c162,0x1df1b88ffb1b1d1d,0xf1d1b1b3a1dfdcd1,0xd5b6c005b5b06667,0x1dffb5b5b005b5ba,0xe5b6c446cfb90f0d,0x5b65b60e5b361df1,0xb0b7b221e6c9b0e,0x2b58b7b7b8b27b9b,0x27bcb9b67beb652b,0xb9b27b9ccb7b7b0e,0x5525b000e27b7b29,0x5b215b5b3ccb5b5b,0x8b0b8bcb8b9bcb1e,0xb2b58b8b7b228b0b,0x8b8b0b0b68beb658,0xb0b8b0b9ccb8bcb,0x3223033002207bcb,0x5b8b448b0aa03113,0x2209b9b5b5bcb2e,0x3303aa332230110,0xebab5bab5b8b448b,0x433223011012211c,0x7b9b9b53350aa034,0xc66461df100ccb0e,0xa1df66abba1df600,0xb005b5b05bfb4afc,0xf66fb005b5bad5bf,0x5b6c44fb5b5baa1d,0xcfb3af6c2e5bfb2e,0xc6b53e1df6cfb6c6,0xcec70fbcfbd6bdb2,0xec1b1b0eecbb1df2,0xe2c60f9b9bea1df,0xf331df4af2c70f11,0xb6b4c4c7c7c0af3a,0x1df7b0e6bbd6b336,0xedb6bbd6b4c4cfa,0x6b6b5b5b6b330088,0xdb4c6b555b5b117b,0x6b005b6b331b1b88,0x88bd6b555b5b117b,0x4c4c118b8b1c6b33,0xc0fcf5c228211b55,0x91dfdc2c3b0dc01d,0xc06660ffcf11becc,0xcb61c2c3b040f0a2,0x602f6622602f60b6,0x66cb02f66562b58b,0x7ab1ad1cb69c66cb,0xc9bab9b0dab77ab7,0x2e16c0dab6c6cab6,0xb70b0e70b5e7ee17,0xb770b4c9b961df9,0xdf5c4b3b9b0b770b,0xab9b9bb91dfdc961,0xb8bcb8b961df6c66,0xe218b7b228b0b8b0,0x68beb658b2b58b10,0x119ccb8b18b10b0b,0x1220078b7bcb0b0b,0x10b0b8b78b2b10e2,0x78b0b0b11778b18b,0x8b710e01888b2b00,0xb11778b18b10b0b,0x1444b224b10e210b,0x3c99554b4b1e0b1e,0xbdb1e21e1d0f7b7b,0x6b4b4b7b1e96b2b2,0x4b7b1e99e2be11e2,0x11023b3b21e92b4b,0x48b0aa0122132230,0x5b3b3bab29b5e1b4,0x5012213223011022,0xab5b2bab8b448b05,0x3b2db03fab6bdbdb,0x52253223011023b,0xb1b0b0bbc8b330aa,0x23011023b3b21e31,0x4c35530aa0122132,0x1101e26b6bdbdb4c,0xb448b0aa04e31e20,0xc9ccb6b6b22cb2c8,0x4b14b8b7b7b229c2,0xb3c8b4b4b011014b,0xb4b8b4b4b09903c8,0xe3777b3c1e0b8b4,0x116b6b3c34a1df35,0x8b007b7b332c2c00,0x114b4bfaf4b8b14b,0x4b4b7b8b7b8b0110,0x1e0b4b8b4b4b0990,0xf61df03523777b7b,0x330022002201221,0xce61df8b448b0aa0,0xb1bc14b8b4b8b0e2,0x3c0e7b9b9b10107,0x2204b7b7b3c7b099,0xb18b4b4b224b024b,0x4b4b1e0b10104b14,0x7b3c09903c8b3c8b,0x884b084b04b04b77,0x4b4b1faf8b4b14b,0xb8b7b7b8b1e0b101,0xc3c7709904b4b7b7,0xc2c4b8b4b8b7b7b3,0xb2c2c1010bc1bc12,0x9907b7b0e3c7b3c7,0xb3c3c4b228b85230,0xf1b1b8b4b4b8b7b7,0xdf9d9d7d09d0ebe8,0x17d10d7dab19da81,0xf09b9b7d7d1b1bab,0xd1af371df7d0c71d,0x8fc21df770e7d2d7,0x1df70771b1b0e7d9,0x1b12e70708d1df7d,0x7f1b1b0d1bab1ab1,0xf7d4e70700b0b6c7,0xb8f757f7d45f381d,0x5b0f6f757f0e7b3f,0xb1ab15b12af5b7e0,0x75be81df0d461dfa,0x8f1e0d9f0d9f0e07,0xe77d18f6af7d96fd,0xb9b2e7070770b0b1,0x7dab16c10d7dab19,0xdf7d2e70700b0b6c,0x77dd71df7dc6f281,0x5b7e05b07d1e77d7,0x1dfab15b191df88f,0xd0e077ab15b10d49,0x111df681df007d07,0xe11dfa3f6afa8f,0xc02e2cd5fdcdc1e7,0xf2c2cb81df0e2c02,0xc12c2c8af7af2c67,0xdf2c0dfcfab1ab12,0xcf681df0cfd8f961,0x481dfa41df06af05,0xe7d72f7d98f851df,0x71df72f2da9fb8f0,0xd2f77181dff2fd,0x361df2e5b08fe05b,0x3e70e5b391df5b5b,0x4f481df371df77e0,0x70df3232b9e77bf6,0xb0fbf98f1b20f7b9,0x571df13b7be0f302,0x3c5c3c5c36f1df4b,0xbcb0b0b95fb8f9af,0xbe1df6d8b7b227bc,0xc61df8b6d6d2f1df,0xbcb6ebeb652b2b5,0xcdcd0b0b9b9bcb0b,0xd871df02f6d02f6d,0x8b03f1df0cdcd6d6,0xf0b0b3b18bfdfd8b,0x3b17bfd7b220971d,0x7b5c55c7bdbcdc8f,0x5c8b05c0d71df20f,0xb080e71df0b13b8b,0xb05c05af13b3c5cd,0x7b2181df3b18b5c8,0x81df3b17b5c7b220,0x1df3c5c3c0803c82,0x3b4b4b381df3b1a9,0x110b110b0e4bab3b,0xfd0f0b3b3b000bbc,0x4b0b1b1b0b0b881d,0x5b5bbe01de05b5e0,0x5b0dab5b0dab5bab,0x81df7ab7ab77ab5b,0x15e78bfc3fb81dfa,0x1df5b3e10dae10d1,0x5b191df5b1cf5be8,0x41df0dab0dab5b7d,0x80df5b391df6c5b2,0x5f8af7af7d951dff,0xbabc81df0d68f7d6,0x1cbf6c6c77f0d0da,0x1df0d07f6c6c7d0e,0x9d3b3b0dab6cab09,0x119b9dabab1b9d1b,0x3b1b1bc81df13f1b,0xb0b1b001b0e11b3b,0xf1b1b791df691df1,0xbcda91df77f1df1d,0xab1e2c3b3b9af3b1,0x1df70f2c112c2cab,0x3b3b111b1b2c2cf8,0x4b3b3b0b0b009b9b,0xfd0f0b110e4bab4b,0x1b1b9b9b0b0b091d,0x3b3b000b4b110b4b,0x91dfcd7afe61df15,0xc20f0e2c6b6b3b16,0x70f1e2c70ff61df2,0x91df20f1b2c2c8af,0xdbf9afcd1d20f1b7,0x12e09b9b1b112c1,0x91df9bbe09e108fe,0xb770b0b770b4c9bb,0xdf102c0b22058320,0xf2c22058322cb91,0xfe012e0c91df2c02,0xc7cbe04e1ec3e106,0x31b311db5e77cece,0xaa00220322303301,0xddbdb1b1b8b448b0,0xb0b3b114bdbdb2d2,0xa004403223011013,0x4b5670df0e04b50a,0xdf1e70e4b2a1df9b,0xf411df1a1df77f91,0x4b670df774b0a1d,0x1bbe09e106fe012e,0xb71b511df1b3a1df,0xdf10312205832e71,0x30220022012213a1,0xe45a1df8b0aa0300,0xc4cc61df8bb61df0,0x2201221cdcd1d1d4,0xe30aa0588502200,0x1221337333c0e0b,0x30aa058850220022,0x74b4b3a61df0e04b,0xa1df7775f7a1df1e,0x27b9b0b0b7b224b6,0x1df2b7b58b7b7b8b,0x9b67beb6557b2bfe,0xb9b6dcc0e7b0e29b,0x109c2ab12b17b29,0xdb09900e22b9dfb1,0xb8b6d8b22b222b44,0x58b8b7b228b0b8b0,0x6558b8b0f1df2b8b,0xf0e8bcb0b0b68beb,0x3db07b3c0b0b6d02,0xbbc3db2d3b0aa010,0xb1df011bab1fbab7,0x61b11b1b011001bc,0x2d0d0b441b111b1b,0xa1df1bab1bab1b0d,0x7c0e1b9baa1df1bb,0x11023b3b29b1bec,0xaa0334b444b33223,0xc4b0e7b1e9b53350,0xb8db1c2c4b4bd0fc,0xb882c2c85b2c1c86,0xb64b885b112b5c82,0xb69c662269c60b6e,0xe6cb9c6d66562b58,0x8b0b8bfd8bfb69c1,0xb0e23b8b7b228b0b,0xb8b0f1df2b8b58b3,0x8b3b0b0b68beb658,0xb3c0b0b6d02f3b8b,0x33b88331b1b5c8b7,0x3b8b8b3b0b0b3b0e,0x37b7b0b0ba80dfcc,0x1df7b7b55336b6b3,0x1ab1dbbd0e546fea,0xf0abab0b6c6c0dab,0x11b661b011000b90,0xb9b9b0b6c1eab144,0x50e253b3b7c0b9b0,0x4b0e0b6b448b228b,0xa1df3c6b58b8b54b,0x36b6b86b03f0e6bf,0xb6b559b9b55bd7b3,0x3bbd7b7b6bfa1df7,0x10b1df0b004b104b,0x522532230110212,0x2121330b0b330aa,0x30aa052253223011,0x1d1e24bdb6c6c311,0x1101d1c6b6b221c,0x8b448b0aa04e31e2,0xd61ab17b7b221d1d,0xb0b881df0b6c6c0,0x1011000b90f0abab,0xb1b1b7c0b4c0b144,0xb6c0b1b1b0b6caba,0x838b39ccb3b3b0b0,0xb7b331e0b8b888b3,0xdf4b3b9ccb4b4b7,0xb7b24f0b004b1078,0xb8b20b227b27b6dc,0x7beb652b2b58b7b7,0xb9b9b7b7b0b0e26,0x2ad080db827b7b22,0xbfb02b1b302b04c2,0xb228b0b8b8b6dcb8,0x8beb658b2b58b8b7,0x17b3c0b0b0e8b0b6,0x1b071dfacac1b1ab,0x601b1b011001bac0,0xbac0b441b001b1b6,0xc7c661b9bac1bac1,0x321123b13b19b1be,0x750050aa00440322,0x11e077b0b70b7b1e,0xefe05e10d2e14e0,0xe767676d3f62b1df,0x11e02b1df0130101,0xfe00b770b5e5b4e0,0x70b4c9b5b1df9b0e,0x1b22080b770b0b7,0x6dc1b2205b1df0b,0xefe09e14e011e0eb,0x5e77d74f6b1df7d0,0xb1df0181b22083b1,0x7b5c269f23c5cad6,0x72705c8b5c105c07,0x5b7b1df5b6b2c9b,0x8b1e05b885b1e21e,0x1e09e2be01e28b77,0x13e01016e08788b,0xe075e10d110d2e10,0x7c5f52fd5fe8f0df,0x1dfacd60dfacac5e,0x1ab1280df171dff2,0xcaf1e1b280dfacab,0x601b001b10100eac,0x60bf1e60b440b0ac,0x1570df271df031df,0x2e605f570df661ab,0xb00606601010667c,0xbfb62cf0b60e4661,0x1df5b5bab5b0d5ba,0x6ab05b06605b5b98,0x41df5b1e1babab6,0x10d10c51df9b0e5b,0x1d1df7c100110ab0,0xd5bab0b440b7c35f,0xb0fbab05b5bab5b0,0xdf5b1eab5bfbab05,0x1df4c0e5b7c5b831,0x661b10ab01fb10d5,0xb1df0b440b10011b,0x1880dfa81df9dfbb,0x5bab1b1be8fab1ab,0xf270dfb81df2c1b,0xfb41df0ab16160f6,0xfab665bec60fdcd5,0xb9d6acac2d1b2b1d,0xbac5baa1b1be8f1a,0xf5b090df371dffbf,0xfb0a70dffbfb5b90,0xcfbad0ad09b9bfb0,0x6fbfb6a0f44fb66a,0x98f66a0ffba0fa0f,0x4e61b661b1b60f1b,0xb1bb21df61b61b1b,0x71dfa0fa0f61b669,0xf01ba0f1b1ab11b5,0x1b10109ba0f1b0a0,0x1b0b441b61b0e41e,0x13f9d3b0b0e1baaf,0x1ab7bbc302b09d0d,0xb0d9d0d1c1df0aa0,0x1b1ab11b1bc81df1,0xb0ec1df01bab1bab,0x1e1b10109bfb1df1,0xdf1b0b441b61b0e1,0xfbfb1b1b2c1df0c1,0x4c1df1b1ab11ba8f,0x1bfb1b0fb01bfb1b,0x60e01e1b10109bfb,0xb1b61bfb60b441b6,0x8d0aa91910e98d9,0xaa10109b8d1b8d1b,0xb7c1b0b441b01b60,0xaa0e91910e9fb9b1,0x109bfb1bfb1b0fb0,0x41b6001baa1b1b10,0xc1b1b9b1b1bfb0b4,0x6c1b75b111b74bf6,0xd1df1b75b11ab77f,0xdfc11df1bab1bec4,0x1bed1b1b5bfdc5c1,0xcb8ffcfc649b661b,0x4cfc4cfc4c5c1df4,0x1b770e4cfc444cfc,0xb1b6678f4c7c1b7c,0x644679f9b4c4c9b1,0x606066aa91910e96,0x6064c67caa10100e,0xdfdb1df66440b01b,0x1df6d6e21df6daf1,0xb669b6d51f0b0b87,0xec7c0b6d7c1df0b9,0xf2e64dc2f51f7cec,0x62cf0b6fc1df8c1d,0x51f0e0b669b7c6fb,0xb0b7c0b7c0b3bf0b,0xb6ec9bec69b69b60,0xbf1df6cb67c0b4c0,0x651f02f6131df66d,0xf0e6226eb666dbaf,0x3cf8b664f1dfce1d,0xb501df51f66562b5,0x2e6fb66c2f651f60,0xed67cfb660bac1df,0xbab1ab10b971dfed,0xb0ed00bed0beded0,0xb010b100b6ed60,0x60b9b4c64641e0b1,0xc4c0b667c441b69b,0x6ab1619bc8f660b7,0xb0e610100e60609b,0xec0b66441b660b69,0x990dfb71df0e6464,0xe6060664d6ab161,0x1b6064c67c661010,0x1ab62c2c0e6440b0,0xe606066ab6ab16,0x11b6164c67c66101,0xab10b6c6c0d6440b,0x6c0b090f01eab1b1,0x4c0b66141410100b,0xb71ab0b6c667c0b,0xc0b31df0608f60b,0xb0e625f6fb64c1df,0x60605b665b0e60e5,0x60606c6c31df660,0xd6f6fb66c66ad65b,0xac6ac06c6c6446c6,0xc70dfc71dffbfb66,0xe1bc70dffbab1ab1,0x109bfbfb9b7c7c1,0x7c6fbfb601b01b1,0xdf0e81df0b440b60,0xdc1df6d1df0c0441,0xf9bd71dffcfc6ab6,0x9bfc9bfc9bfc9b60,0x9b1b9b1b779bfc44,0x49b9b49f0e9b7c9b,0x6066aa91912e964,0x606610108d8d0e6,0x3d3d6440b9b9baa6,0xd0bab1ab10be71df,0xb3d0b03d00b3d3,0x1b41b9b9b1b1b101,0x1b0b4c644c41b1b4,0xb1ab14c5af3d3d1b,0x4c3d4c03d04c3da,0x63d4c41b41b66101,0x81df661b440e0b6,0x161ecf2d1df480df,0xe606066480df6ab,0xb9b61b6060661010,0xc0d70f2c3b6440b9,0xabdcfbccb080cb82,0xcf81df0e2c0d0aa0,0xdf0eab161abab2c2,0x7cf01d1df06cf3d1,0x1b1b1010ccf0d1df,0x440b9b9b1b1b6161,0xb091df0b6c6c0d0b,0x90f02eab1ab10b0,0x1b9b9b10100b6c0b,0xb6c14140b9b61b6,0x8cf0ab1191dfabab,0xab1ec7af01ab00c0,0x160c1dfecdc6b1df,0xe5b391df1e5b1b16,0xb05b05b5bfb5bfb2,0xb06c5be9f90f5b05,0x5d1dfad6c5b05b05,0xc6c690f6fb1df9bf,0x1df6c440e6c5b5b6,0xc15b0c08cfab5b49,0x606fb6fbc41df0e,0x4c1bac6fbc41df1b,0xffcfc6649b1b9b66,0xbfcab1ab10b181d,0x6410100bfc0b0fc0,0xe60b4c1b44c40e64,0x9b6ab1619b281df1,0xe69b10100e606066,0xfc6440b1b46460b0,0x4c4d1df4c381dffc,0xc04cfc4cfcab1ab1,0x1b1b10104cfc4c0f,0xc6440e0b1b1b6464,0xd5fd41df0ab160f2,0xfbe41df056aa5bdc,0x90df481df660aa06,0x90f665b3af5d1df1,0xcf66060601e687f6,0xc1e6fb6ad060fc69,0xaf0e6440efc6ac6f,0x600f6ab161690df6,0x6440b6ac6610101e,0x6b2b2c60f70f2c6b,0x70ff51df5c741df8,0x8af0e2c60f11c1df,0xf60f12c1ecec2c2c,0xf731df6d1df2c70,0xb51df5d1df341df6,0xb2c1df60f1b2c60f,0xb9f5c1dfecec60f1,0x1df669b9b1b112c1,0xdf660f60fd70df68,0xe60060ec0e6d70,0xb600606fc1e6fb60,0x1df490dfd8f669b9,0x60601e600f64af6d,0x4c60060667c6000e,0x13b13f6bfcfc6ac6,0x10107be0f1b302b0,0x23b120f70f6ebe8f,0xdf5c6941df220583,0xba040fd5f1010351,0xb16b13b6b3b113f6,0x6b13f6b6bcb0e6b3,0xd1dfebe8f6b030f0,0xaa0cb0e6b151dfc,0xe6bcb6b30f6b76b,0x6b3b6b3b13b16b17,0xb0706b76b6bd0f0e,0xcb6b1c0e6b2e76b6,0x6b76b6bbd76b0aa0,0x1cc5b0030f76b6b7,0x5bcc3bcc3b13b15b,0x3e06b06b0e0775b0,0xe0cb1c1ccb00cccc,0x3b1cbcc3e70a08d1,0xc7cbcb3b1cb13bcb,0xb6bcc6b4e7070778,0x3e7cb0aa077cbccc,0xc3b15b1c1c5b00cb,0xe0775b03b15b13b1,0x6b30f1c1e0cb0cb0,0xe70a01c5e0cc6b1c,0xf1c6b1ccc70f1c1,0x1c3b13b11c16b1c2,0x31dfcc1cbd1c1c3b,0x5f841df01c0cc1c2,0x6bcb6b251dfbd2cd,0x1ccc6b6bccbd0ecb,0x1c77bd0aa1ca001c,0xbbc5b5bbc2e5b3e0,0x7de03e705b1e00e5,0xe0811dfbdbdcd1df,0xb072e03e71e03e71,0x1b2208eb02b1b302,0x8b8b6dcb8ba040f6,0xb10e218b7b228b0b,0x8b168beb658b2b58,0x6b2207b3c0b0b18b,0x13b1cccc17bad080,0x80dfac3030cccc3b,0x1b300db022032232,0xdb1b1b668b448b03,0xe0b320203b13b1db,0xaa0522502201b1b0,0xe720203b13b11e30,0x30aa0122102201,0xdfc90df0b0b7db3,0x20200bf63b13b157,0x3022005f6570df66,0x60e4660262006300,0x3b07c0e6fb63cf8b,0x132235b5b12123b0,0xc6b8b448b0aa0100,0x305b5b20205b5b4,0xaa0133132235b5b3,0xab5b9bcb8b448b0,0xb0dabab66205b062,0x53223ab5b3030aba,0x448b031b3005b588,0xb0ab5bab5b1b1b8b,0xbab5bab3b05b0ab3,0x13223ab5b1010a,0x8b448b05ab5005b1,0xbab5bab5bfb3e1df,0x22beb9d112211ab5,0x3204a4822bdbaa0e,0xfaaf1b881c2b2b34,0xb87b335383233256,0x87b33638322eb688,0x9d10102b2b3030e0,0x8b0aa021123223eb,0x1b86b82b2b8b44,0xc332b38323237c7c,0xb9ccb11cb2c87b87,0xb332b383229c2c85,0x881c1c691df85b87,0xb88cc42f1c3b3b6b,0x320e32334f0c1df1,0xc87b8cc8cc332b38,0x6b1b1b791df20f85,0xb20f6b881c1e320f,0x6b7b6b62f20f20f6,0x1b887b1df1e36b5c,0xf01f1b2c1df1c1df,0xdf331b9b1b7b1be4,0x5e1df921df6e3821,0xc5c7b85c87b801f8,0x2b5252bc891df7b5,0x3c1df1010a2fbc2b,0x30aa021123223a7f,0x2b2b6e1df2b2b344,0xb2bab52522b2ab5b,0x23223ab5b10100ea,0xb2b8b448b0aa0211,0x69b0b67b266dcb62,0xb58b67b6269b627b,0xb26227b227b22562,0x40ffb88d1b8ab867,0x7baa87b332b38322,0x2bd1f10103b13b18,0x2552200232238cfb,0x214f0f4b1e2b3aa3,0xb0b8b8b6dcb8b13,0xb50e28b0b0b20b8b,0x228b2268beb658b2,0x7d1df0e1b4427b7b,0x5ceb383eb824ebf0,0x2b23c4c4c24c2b32,0xd22b0e22b0e244db,0xcb11df383cd80e23,0xa55440b40b0b8b45,0xb8b2447b3c25252a,0xc6c271122111e428,0x35c0e2aadbdb24b8,0x28c8c4c272b4b422,0x2b240e2330e2aa55,43]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:=[[w1,w2,w12,w115,w3,w5,w4],[w1,w2,w12,w243,w3,w5,w4],[w1,w2,w12,w124,w3,w5,w4],[w1,w2,w12,w3,w126,w5,w4],[w1,w2,w12,w3,w75,w5,w4],[w1,w2,w12,w3,w7,w5,w128,w4],[w1,w2,w12,w13,w7,w5,w4],[w1,w2,w0,w399,w3,w5,w4],[w1,w2,w0,w400,w3,w5,w4],[w1,w2,w0,w401,w3,w5,w4],[w1,w2,w0,w179,w3,w5,w4],[w1,w2,w0,w402,w3,w5,w4],[w1,w2,w0,w403,w3,w5,w4],[w1,w2,w0,w404,w3,w5,w4],[w1,w2,w0,w405,w3,w5,w4],[w1,w2,w0,w237,w3,w5,w4],[w1,w2,w0,w406,w3,w5,w4],[w1,w2,w0,w407,w3,w5,w4],[w1,w2,w0,w123,w22,w5,w4],[w1,w2,w0,w408,w16,w3,w5],[w1,w2,w0,w16,w184,w3,w5],[w1,w2,w0,w16,w184,w3,w5,w4],[w1,w2,w0,w16,w3,w43,w5],[w1,w2,w0,w16,w3,w5,w29],[w1,w2,w0,w16,w3,w5,w29,w4],[w1,w2,w0,w16,w3,w5,w190],[w1,w2,w0,w16,w3,w5,w190,w4],[w1,w2,w0,w58,w3,w5,w77,w4],[w1,w2,w0,w412,w3,w5,w4],[w1,w2,w0,w146,w3,w13,w5,w4],[w1,w2,w0,w413,w3,w5,w4],[w1,w2,w0,w414,w3,w5,w4],[w1,w2,w0,w415,w3,w5,w4],[w1,w2,w0,w417,w3,w5,w4],[w1,w2,w0,w418,w3,w5,w4],[w1,w2,w0,w35,w3,w5,w4],[w1,w2,w0,w183,w3,w5,w4],[w1,w2,w0,w422,w3,w5,w4],[w1,w2,w0,w423,w3,w5,w4],[w1,w2,w0,w424,w3,w5,w4],[w1,w2,w0,w426,w3,w5,w4],[w1,w2,w0,w427,w3,w5,w4],[w1,w2,w0,w185,w3,w5,w4],[w1,w2,w0,w431,w3,w5,w4],[w1,w2,w0,w432,w3,w5,w4],[w1,w2,w0,w437,w3,w5,w4],[w1,w2,w0,w22,w86,w5,w4],[w1,w2,w0,w22,w125,w5,w4],[w1,w2,w0,w22,w36,w5,w4],[w1,w2,w0,w22,w66,w5,w4],[w1,w2,w0,w22,w75,w5,w4],[w1,w2,w0,w3,w438,w5,w4],[w1,w2,w0,w3,w439,w5,w4],[w1,w2,w0,w3,w440,w5,w4],[w1,w2,w0,w3,w441,w5,w4],[w1,w2,w0,w3,w442,w5,w4],[w1,w2,w0,w3,w443,w5,w4],[w1,w2,w0,w3,w444,w5,w4],[w1,w2,w0,w3,w445,w5,w4],[w1,w2,w0,w3,w446,w5,w4],[w1,w2,w0,w3,w447,w5,w4],[w1,w2,w0,w3,w449,w5,w4],[w1,w2,w0,w3,w450,w5,w4],[w1,w2,w0,w3,w451,w5,w4],[w1,w2,w0,w3,w452,w5,w4],[w1,w2,w0,w3,w454,w5,w4],[w1,w2,w0,w3,w455,w5,w4],[w1,w2,w0,w3,w63,w5,w189,w4],[w1,w2,w0,w3,w457,w5,w4],[w1,w2,w0,w3,w116,w5,w4],[w1,w2,w0,w3,w458,w5],[w1,w2,w0,w3,w459,w5,w4],[w1,w2,w0,w3,w460,w5,w4],[w1,w2,w0,w3,w461,w5,w4],[w1,w2,w0,w3,w36,w43,w5,w4],[w1,w2,w0,w3,w462,w5,w4],[w1,w2,w0,w3,w463,w5,w4],[w1,w2,w0,w3,w466,w5,w4],[w1,w2,w0,w3,w467,w5,w4],[w1,w2,w0,w3,w468,w5,w4],[w1,w2,w0,w3,w469,w5,w4],[w1,w2,w0,w3,w470,w5,w4],[w1,w2,w0,w3,w247,w5,w4],[w1,w2,w0,w3,w471,w5,w4],[w1,w2,w0,w3,w248,w5,w4],[w1,w2,w0,w3,w473,w5,w4],[w1,w2,w0,w3,w474,w5,w4],[w1,w2,w0,w3,w475,w5,w4],[w1,w2,w0,w3,w476,w5,w4],[w1,w2,w0,w3,w477,w5,w4],[w1,w2,w0,w3,w478,w5,w4],[w1,w2,w0,w3,w251,w5,w4],[w1,w2,w0,w3,w479,w5,w4],[w1,w2,w0,w3,w481,w5,w4],[w1,w2,w0,w3,w254,w7,w5,w4],[w1,w2,w0,w3,w76,w7,w5,w4],[w1,w2,w0,w3,w76,w5,w4],[w1,w2,w0,w3,w256,w5,w4],[w1,w2,w0,w3,w483,w5,w4],[w1,w2,w0,w3,w484,w5,w4],[w1,w2,w0,w3,w40,w5,w128,w4],[w1,w2,w0,w3,w7,w5,w155,w4],[w1,w2,w0,w3,w7,w5,w258,w4],[w1,w2,w0,w86,w7,w5,w4],[w1,w2,w0,w62,w7,w5,w4],[w1,w2,w0,w153,w7,w5,w4],[w1,w2,w0,w247,w66,w5,w4],[w1,w2,w0,w66,w7,w5,w4],[w1,w2,w0,w248,w5,w4],[w1,w2,w0,w186,w7,w5,w4],[w1,w2,w0,w47,w7,w5,w4],[w1,w2,w0,w154,w7,w5,w4],[w1,w2,w0,w13,w75,w5,w4],[w1,w2,w0,w13,w117,w7,w5,w4],[w1,w2,w0,w13,w127,w5,w4],[w1,w2,w0,w13,w40,w5,w4],[w1,w2,w0,w13,w7,w43,w5,w4],[w1,w2,w0,w28,w7,w5,w4],[w121,w2,w18,w0,w3,w5,w4],[w6,w20,w26,w0,w3,w4],[w6,w2,w26,w18,w0,w3,w4],[w6,w2,w26,w0,w3,w7,w4],[w2,w26,w18,w0,w3,w5,w4],[w2,w26,w0,w3,w7,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 354) (nx := stop_x_6) (decHints stop_P 3336 [0x5526b4c4c26b3b3b,0x112b2b240e2430e2,0x524b6c6c27114b4b,0xb2b4b240e2430e25,0x2775520e72700cbc,0xf72b2b7240e2430e,0xb1e23e1b331b1b89,0x7720e76b6b1e42b2,0xf72b2b0e7332b2e3,0x5f5c3c2b442b4448,0xb6b5c2e6b9af244a,0x36b3f4f5c1dfa1f6,0xb7b332b2b5c6b6b3,0xb8b8c3b13b12b2b6,0xb2e28b0e0b101020,0xb2b220aa03443227,0xb101026b4343668,0x20aa058853e28b0e,0x104b4b31318b2b2,0xaa058853e20b0b1,0x304b0f0f4b8b4b22,0x100e4bcf1dff0f30,0xa0588523238c6c10,0x10103b13b121120a,0x20aa053353e20b0b,0xc10103b13b18b2b2,0x20aa0033023238c4,0x106b8b3b33b3255,0x83226b2e28b0e0b1,0x8bbc8b2b220aa038,0xb101020b4b4b3131,0x8830e27b7b2e20b0,0xb31318b4b220aa03,0x36c6c10106c6c4b4,0x3b3b39c9ccbcb232,0x3b12b4b21120aa03,0x8b0e0b303020b3b1,0x20aa03883227b2e2,0x30773b13b18b2b2,0x2b7c7c7232373773,0xb20020aa031132b,0xb9b1e755770b2b2b,0xdcb62b2b1e4adad9,0x626260b660b0b666,0xe68b66562b58b67b,0xb0e8bcb8bcb7b7b0,0xcb0b3b1df6d6dcbc,0xb27b27b9c7c1df0b,0xcb652b2b5cb6dcbc,0xdcb218b8b3b8b6eb,0xb660b0b666dcb62f,0x2a8b2a2626267b60,0x2fcb0e652b56aa8b,0x6cb61ecb02fcbcc0,0xdfcbad1dfebbaf0e,0xcb51fcb0bcb0bdd1,0xdf8bcb8b27b27bcb,0x3b1cbeb2b52b5801,0xaa8b0bed1dfcb02f,0xebcb9c8bfdcb8b5b,0xfebac1df97f97fcb,0x7bebeb0beb0bfd1d,0x68b2eb27b2fdeb0e,0xeb2b52b5eb50e68b,0xfd50a8b27b8b8bfd,0x24a427b26eb28b8b,0x5b52521b1b2beb23,0x1b23231b1b10105b,0x8b441b0aa021121b,0xb08b2b73b3b1b13b,0xab5b10105bab3b03,0x552100103f6b2323,0x103b33b38b448b2,0xaa053353e20b0b1,0x3c6b3b33b38b2b22,0x133123234c4c1010,0x31311b1b25520aa0,0x1e2b23239d9d3030,0x318b448b0aa02002,0x2e20b0b303020b31,0x220aa058850e277b,0xb31314b11b1b8b4b,0x3030770e4bdf1df1,0x1df2323778d1df77,0x5885ebf4b77a6f6f,0x2201df0e04b20aa0,0x1031312b2bb5f4b,0xb2b2323c7fcc1df1,0x6652250aa024422,0xa22020ab61010303,0x1e3226448b02202a,0xb0aa07e29d9d1010,0xb5b202030308b448,0x48b0aa0211220205,0x20b0b101031318b4,0x8b4b220aa053353e,0x10104b4b1c4b3131,0xaa0533523236c6c,0xfb30303b13b12112,0xb62b2b62323c70df,0x31b3002b20021b1,0xb19b9b2b2b8b448b,0x20b0b303020b3b13,0x8b2b220aa053353e,0x23773030773b13b1,0xb20020aa0133123,0xcd1f10103b13b10b,0x33024421e2b23238,0x2b8c6c771e152250,0x5588aa4b4bdbdb2b,0x8c9b779b7babab44,0x445588aa8c7b5533,0x9b779ccb3b3bcb9b,0x484488cb7b55339b,0x4bcc4b14b19b4b84,0x32b39b9b7715b15b,0x885b995b4b4b552b,0x55331e7006b6b1e4,0xb13b1844844883e7,0x37b7b8b0e0b10103,0x1880aa0882525232,0xb0e0b10100b0b414,0x80aa088a5a523238,0xb7b0b0b101051518,0x80aa088151523237,0xc6c10104b4b50508,0xaa015152323eb5c8,0xb0b3b13b18114b0,0x353523230b0b1010,0x9b3b13b1880aa088,0x53520208c610109b,0x3b16b88338b02203,0x338c610108d1f3b1,0x22087b6833632020,0xcb8b3b13b18228b0,0x237b7b8b0e0b1010,0x51880aa088252523,0x237b7b0b0b101051,0x53880aa088252523,0x236b6b6c6c101053,0x4b0aa02b4b252523,0x100b0b3b13b1822,0x3237b7b1b1b0b0b1,0x3b1880aa08825252,0x31e1b10101b1b3b1,0x1b25251b50b1b232,0x3b18228b0aa02b2b,0xb1e088b5e25e03b1,0x1b85e03b13b18558,0x13b18118b3e02323,0x235e2c0ffb10103b,0x33b38b448b03302e,0x26b3e25b5b10103b,0xa48628448b0aa00e,0x1b83b13b16b805a4,0xb3202033adad2020,0x28b0aa08ad85d332,0x620203b13b16b882,0x87b33202033480df,0xb1e31e08448b0220,0x4fe08b76b8b6b885,0xb5e08788b1e05e30,0xbab205b062066ab5,0x5352323ab5b1010a,0x8b448b0330f5fcb3,0x109ccb3b13b10b0b,0x88353523230b0b10,0x217b7bcb9b880aa0,0x239b9b10109ccb21,0xb8338b0aa0353523,0x16b8bc2c08c802c3,0x32c2c10102cbc212,0xaa087b332b32320e,0x121ab8ab2c8228b0,0x202033ab61010662,0xb88448b022087b33,0x332c2c202021216,0x448b0aa087b33202,0xb0b10100b0b51518,0x877050523237b7b0,0x74b4b5151880aa08,0x52323cd5c7710107,0xb4b0aa05c4b77050,0xe03b13b185c0e04,0xe023232b80083e08,0x3b13b18114b0a085,0x3231b80083e080e0,0xb4b8448b0a083e02,0x100b0b4bbd51510,0xb4b23237b7b0b0b1,0xb85c3c34b534b358,0x7b9b4b880aa084b4,0x109b9b4bcc52524b,0x3523237b7b9b9b10,0x4b4b5ccc34b534b,0x884b1c4b8334b0aa,0x886c4b1c3b23b24b,0x2322e36c6c10101b,0x4b84b8cc8cc334b3,0x3b13b18224b0aa08,0x23230b0b10100b0b,0x13b1880aa0880505,0xb2323771212773b,0x88008b0aa005050b,0x320e35e03b13b16b,0x18558b1e088b1e02,0x802020280e03b13b,0x18b0a083e0232300,0xe0202003b13b181,0x13b18448b3e02323,0x83e02323685e03b,0x80e03b13b18448b0,0x5e023232b80083e0,0x3b13b18448b008,0x83e023230e0202,0x3b13b16b6b8448b,0x303235e240f6101,0xfdc08b4461e27b7b,0xdf135ebff1df0c40,0x101c1c20202cef1,0x1df2323ebeb2c2c1,0x5f1df3131621df8e,0x6b88b448b2aa217f,0xc0c20201b83b13b1,0xb80c332b32020330,0x216b88448b2aa287,0xe380e32c2c101021,0xaa287b332b382320,0x83b23b26b88448b2,0x2320e35b5b10101b,0xb2aa287b85b332b3,0x8b05a4a483c38448,0x15524b28b85dc272,0x2b83832c2c118118,0xcaa87b313312b5c8,0x1b9b9b5c7b6b6b85,0x57b1e3db37b0e31b,0xc00818155db7b335,0x302b5c82b83832c2,0x14b19b4b0087b300,0x1e9b15b15b4bbd4b,0x4b2b4b7b7b2b32b3,0x85cd0f885b995b4b,0x6b181551c2c84b4b,0x1e32c2c1815b2c1c,0x8995b87b332b3838,0x4b1b1b4b4b84b87b,0xd0f0e4b884b1e36c,0xc6c1b886c1e34e4b,0xb4b1b4b1b6c6c1b6,0x4b8d0f8d0f4bae31,0x11551c2c1e4b84b8,0x65c8683832c60066,0x559b9b0087b30030,0x7b39b9b6b6bf3fbd,0x7b2b2b7b3c7b7b33,0x551c2c1e85c7bc9f,0x82b833830e2c1c11,0xb88b87b313312b3c,0x5b6b818186b6b5,0x10012b6b55335b5b,0xf1c5b2c6b87b5b80,0x8186b6b5b85b5e1d,0x5335b5b1b85b6b81,0xf87b0e010012b6b5,0xf6b818186b6ba91d,0x31553393f4d1dfa4,0x6b897b2c6b88b313,0x5c868383d70df600,0x800887b88300306,0xb26b6b02b03b93b9,0x446b09900e22b9cf,0x1de0112e022b222b,0xb0dab5bab5b5bbe0,0x7ab77ab5b5b0dab5,0xb6f9f1df8f1df7ab,0xb09dfb9cfb5e7abf,0x880df8f1df0efb0f,0xacfbab5bab5b1010,0x66fbfb6a0f44fb66,0x60601e62c6270df,0x70df9f1df66acf66,0xb665b60f60f10102,0xefc6ac6fc1e6fb6a,0x9cfb10106b6b6440,0x90661e6b3b6b3b6b,0xc66bcb630f446b09,0xb6b270df610101c1,0xe6cb61c63b63b5b6,0x690061ccc66b6fc1,0x644fc099]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 892 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w262,w11,w1,w2,w0,w3,w5,w4],[w17,w10,w1,w2,w0,w3,w5,w4],[w17,w11,w1,w2,w0,w3,w5,w4],[w17,w14,w1,w2,w0,w3,w5,w4],[w17,w15,w1,w2,w0,w3,w5,w4],[w17,w19,w2,w0,w3,w5,w4],[w17,w31,w2,w0,w3,w5,w4],[w17,w1,w2,w18,w0,w3,w5,w4],[w17,w1,w2,w12,w0,w3,w5,w4],[w17,w1,w2,w0,w22,w3,w5,w4],[w17,w1,w2,w0,w3,w7,w5,w4],[w17,w2,w0,w3,w13,w5,w4],[w9,w10,w1,w2,w0,w3,w5,w4],[w9,w10,w1,w2,w0,w3,w4],[w9,w70,w1,w2,w0,w3,w4],[w9,w11,w1,w2,w0,w3,w5,w4],[w9,w11,w1,w2,w0,w3,w4],[w9,w14,w1,w2,w0,w3,w5,w4],[w9,w14,w1,w2,w0,w3,w4],[w9,w56,w1,w2,w0,w3,w4],[w9,w15,w1,w2,w0,w3,w5,w4],[w9,w15,w1,w2,w0,w3,w4],[w9,w19,w1,w2,w0,w3,w4],[w9,w25,w1,w2,w0,w3,w4],[w9,w31,w1,w2,w0,w3,w4],[w9,w1,w6,w0,w3,w4],[w9,w1,w2,w18,w0,w3,w5,w4],[w9,w1,w2,w18,w0,w3,w4],[w9,w1,w2,w37,w0,w3,w4],[w9,w1,w2,w141,w0,w3,w4],[w9,w1,w2,w12,w0,w3,w5,w4],[w9,w1,w2,w12,w0,w3,w4],[w9,w1,w2,w0,w144,w3,w4],[w9,w1,w2,w0,w23,w3,w4],[w9,w1,w2,w0,w74,w3,w4],[w9,w1,w2,w0,w436,w3,w4],[w9,w1,w2,w0,w22,w3,w5,w4],[w9,w1,w2,w0,w22,w3,w4],[w9,w1,w2,w0,w3,w151,w4],[w9,w1,w2,w0,w3,w13,w4],[w9,w1,w2,w0,w3,w7,w5,w4],[w9,w1,w2,w0,w3,w7,w4],[w9,w1,w2,w0,w3,w43,w4],[w9,w1,w2,w0,w3,w155,w4],[w192,w1,w2,w0,w3,w5,w4],[w45,w11,w1,w2,w0,w3,w5,w4],[w45,w14,w1,w2,w0,w3,w5,w4],[w45,w56,w1,w2,w0,w3,w4],[w45,w15,w1,w2,w0,w3,w5,w4],[w45,w1,w6,w2,w0,w3,w4],[w45,w1,w2,w0,w22,w3,w5,w4],[w45,w1,w2,w0,w3,w7,w5,w4],[w264,w1,w2,w0,w3,w5,w4],[w87,w15,w1,w2,w0,w3,w5,w4],[w87,w1,w6,w2,w0,w3,w4],[w87,w1,w2,w12,w0,w3,w5,w4],[w69,w1,w2,w0,w3,w7,w5,w4],[w103,w10,w1,w2,w0,w3,w5,w4],[w103,w14,w1,w2,w0,w3,w5,w4],[w103,w1,w2,w18,w0,w3,w5,w4],[w103,w1,w2,w0,w3,w7,w5,w4],[w266,w1,w2,w0,w3,w5,w4],[w67,w11,w1,w2,w0,w3,w5,w4],[w67,w1,w2,w0,w3,w5,w4],[w129,w11,w1,w2,w0,w3,w5,w4],[w195,w11,w1,w2,w0,w3,w5,w4],[w50,w10,w1,w2,w0,w3,w5,w4],[w50,w11,w1,w2,w0,w3,w5,w4],[w50,w15,w1,w2,w0,w3,w5,w4],[w50,w1,w2,w12,w0,w3,w5,w4],[w50,w1,w2,w0,w3,w7,w5,w4],[w196,w2,w0,w3,w5,w4],[w273,w1,w2,w0,w3,w5,w4],[w198,w11,w1,w2,w0,w3,w5,w4],[w198,w1,w2,w0,w3,w5,w4],[w41,w10,w1,w2,w0,w3,w5,w4],[w41,w11,w1,w2,w0,w3,w5,w4],[w41,w11,w1,w2,w0,w5,w4],[w41,w15,w1,w2,w0,w3,w5,w4],[w41,w19,w1,w2,w0,w3,w5,w4],[w41,w31,w1,w2,w0,w3,w5,w4],[w41,w1,w2,w176,w0,w3,w5,w4],[w41,w1,w2,w12,w0,w3,w5,w4],[w41,w1,w2,w0,w123,w3,w5,w4],[w41,w1,w2,w0,w23,w3,w5,w4],[w41,w1,w2,w0,w22,w5,w4],[w41,w1,w2,w0,w3,w13,w5,w4],[w41,w1,w2,w0,w3,w7,w5,w4],[w275,w1,w2,w0,w3,w5,w4],[w276,w1,w2,w0,w3,w5,w4],[w68,w11,w1,w2,w0,w3,w5,w4],[w68,w1,w2,w0,w3,w5,w4],[w10,w70,w1,w2,w0,w3,w5,w4],[w10,w11,w1,w2,w0,w3,w5,w4],[w10,w55,w1,w2,w0,w3,w5,w4],[w10,w34,w1,w2,w0,w3,w5,w4],[w10,w14,w1,w2,w0,w5,w4],[w10,w56,w1,w2,w0,w3,w5,w4],[w10,w15,w1,w2,w0,w3,w5,w4],[w10,w15,w1,w2,w3,w5,w4],[w10,w39,w1,w2,w0,w3,w5,w4],[w10,w107,w1,w2,w0,w3,w5,w4],[w10,w31,w1,w2,w0,w3,w5,w4],[w10,w8,w1,w2,w0,w3,w5,w4],[w10,w360,w1,w2,w0,w3,w5,w4],[w10,w110,w1,w2,w0,w3,w5,w4],[w10,w93,w1,w2,w0,w3,w5,w4],[w10,w1,w170,w2,w0,w3,w5,w4],[w10,w1,w140,w2,w0,w3,w5,w4],[w10,w1,w6,w2,w0,w3,w5,w4],[w10,w1,w6,w2,w0,w3,w4],[w10,w1,w42,w2,w0,w3,w5,w4],[w10,w1,w2,w12,w3,w5,w4],[w10,w1,w2,w0,w23,w3,w5,w4],[w10,w1,w2,w0,w3,w244,w5,w4],[w10,w1,w2,w0,w3,w62,w5,w4],[w10,w1,w2,w0,w3,w13,w5,w4],[w10,w1,w2,w0,w3,w7,w5,w4],[w10,w1,w2,w0,w3,w43,w5,w4],[w10,w1,w2,w0,w3,w5,w188,w4],[w10,w1,w2,w0,w3,w5,w29,w4],[w10,w1,w2,w0,w3,w5,w44,w4],[w10,w1,w2,w0,w3,w5,w59,w4],[w10,w1,w2,w0,w3,w5,w4],[w10,w1,w2,w0,w7,w5,w4],[w88,w1,w2,w0,w3,w5,w4],[w202,w1,w2,w0,w3,w5,w4],[w54,w1,w2,w0,w3,w5,w4],[w70,w19,w1,w2,w0,w3,w5,w4],[w70,w1,w2,w0,w23,w3,w5,w4],[w70,w1,w2,w0,w3,w13,w5,w4],[w70,w1,w2,w0,w3,w7,w5,w4],[w131,w1,w2,w0,w3,w5,w4],[w104,w1,w2,w0,w3,w5,w4],[w11,w55,w1,w2,w0,w3,w5,w4],[w11,w34,w1,w2,w0,w3,w5,w4],[w11,w14,w1,w2,w0,w5,w4],[w11,w39,w1,w2,w0,w3,w5,w4],[w11,w19,w1,w2,w0,w3,w5,w4],[w11,w8,w1,w2,w0,w3,w5,w4],[w11,w52,w1,w2,w0,w3,w5,w4],[w11,w226,w1,w2,w0,w3,w5,w4],[w11,w1,w94,w2,w0,w3,w5,w4],[w11,w1,w32,w2,w0,w3,w5,w4],[w11,w1,w65,w2,w0,w5,w4],[w11,w1,w83,w2,w0,w3,w5,w4],[w11,w1,w6,w2,w0,w3,w4],[w11,w1,w2,w49,w0,w3,w5,w4],[w11,w1,w2,w12,w0,w3,w5],[w11,w1,w2,w0,w58,w3,w5,w4],[w11,w1,w2,w0,w23,w3,w5,w4],[w11,w1,w2,w0,w3,w13,w5,w4],[w11,w1,w2,w0,w3,w7,w5,w4],[w11,w1,w2,w0,w3,w5,w77,w4],[w11,w1,w2,w0,w3,w5,w29,w4],[w11,w1,w2,w0,w3,w5,w44,w4],[w11,w1,w2,w0,w3,w5,w59,w4],[w11,w1,w2,w0,w7,w5,w4],[w55,w19,w2,w0,w3,w5,w4],[w55,w1,w2,w18,w0,w3,w5,w4],[w55,w1,w2,w12,w0,w3,w5,w4],[w55,w1,w2,w0,w22,w3,w5,w4],[w90,w1,w2,w12,w0,w3,w5,w4],[w302,w1,w2,w0,w3,w5,w4],[w34,w15,w1,w2,w3,w5,w4],[w34,w19,w1,w2,w0,w3,w5,w4],[w34,w25,w1,w2,w0,w3,w5,w4],[w34,w31,w1,w2,w0,w3,w5,w4],[w34,w1,w32,w0,w3,w5,w4],[w34,w1,w2,w18,w0,w3,w5,w4],[w34,w1,w2,w12,w0,w3,w5,w4],[w34,w1,w2,w12,w3,w5,w4],[w34,w1,w2,w0,w411,w3,w5,w4],[w34,w1,w2,w0,w22,w3,w5,w4],[w34,w1,w2,w0,w3,w126,w5,w4],[w34,w1,w2,w0,w3,w13,w5,w4],[w78,w1,w2,w12,w0,w3,w5,w4],[w78,w1,w2,w0,w3,w5,w4],[w159,w1,w2,w0,w3,w5,w4],[w303,w1,w2,w0,w3,w5,w4],[w14,w39,w1,w2,w0,w3,w5,w4],[w14,w19,w1,w2,w0,w3,w5,w4],[w14,w107,w1,w2,w0,w3,w5,w4],[w14,w31,w1,w2,w0,w3,w5,w4],[w14,w8,w1,w2,w0,w3,w5,w4],[w14,w52,w1,w2,w0,w3,w5,w4],[w14,w110,w1,w2,w0,w3,w5,w4],[w14,w93,w1,w2,w0,w3,w5,w4],[w14,w1,w32,w2,w0,w3,w5,w4],[w14,w1,w6,w2,w0,w3,w5,w4],[w14,w1,w6,w2,w0,w3,w4],[w14,w1,w42,w2,w0,w3,w5,w4],[w14,w1,w2,w37,w0,w3,w5,w4],[w14,w1,w2,w12,w0,w3,w5,w4],[w14,w1,w2,w0,w3,w43,w5,w4],[w14,w1,w2,w0,w3,w5,w29,w4],[w14,w1,w2,w0,w13,w5,w4],[w160,w1,w2,w12,w0,w3,w5,w4],[w91,w1,w2,w0,w3,w5,w4],[w56,w19,w1,w2,w0,w3,w5,w4],[w56,w25,w1,w2,w0,w3,w5,w4],[w56,w1,w2,w18,w0,w3,w5,w4],[w56,w1,w2,w0,w3,w13,w5,w4],[w207,w1,w2,w0,w3,w5,w4],[w118,w1,w2,w0,w3,w5,w4],[w15,w39,w1,w2,w0,w3,w5,w4],[w15,w19,w1,w2,w0,w3,w5,w4],[w15,w25,w1,w2,w0,w3,w5,w4],[w15,w8,w1,w2,w0,w3,w5,w4],[w15,w52,w1,w2,w0,w3,w5,w4],[w15,w353,w1,w2,w0,w3,w5,w4],[w15,w138,w1,w2,w0,w3,w5,w4],[w15,w1,w72,w2,w0,w3,w5,w4],[w15,w1,w32,w2,w0,w3,w5,w4],[w15,w1,w32,w2,w3,w5,w4],[w15,w1,w112,w2,w0,w3,w5,w4],[w15,w1,w65,w2,w0,w3,w5,w4],[w15,w1,w6,w2,w0,w3,w4],[w15,w1,w2,w18,w0,w3,w5,w4],[w15,w1,w2,w392,w0,w3,w5,w4],[w15,w1,w2,w12,w0,w3,w5],[w15,w1,w2,w0,w3,w63,w5,w4],[w15,w1,w2,w0,w3,w13,w5,w4],[w15,w1,w2,w0,w3,w5,w189,w4],[w15,w1,w2,w0,w3,w5,w29,w4],[w15,w1,w2,w0,w3,w5,w59,w4],[w15,w1,w2,w3,w7,w5,w4],[w71,w1,w2,w0,w3,w5,w4],[w46,w6,w2,w0,w3,w4],[w46,w2,w0,w3,w5,w4],[w323,w1,w2,w0,w3,w5,w4],[w38,w1,w6,w2,w0,w3,w4],[w38,w1,w2,w0,w3,w5,w4],[w164,w1,w2,w0,w3,w5,w4],[w64,w1,w6,w2,w0,w3,w4],[w21,w1,w6,w2,w0,w3],[w21,w1,w2,w0,w3,w5],[w135,w1,w2,w0,w3,w5,w4],[w331,w1,w32,w2,w0,w3,w5,w4],[w106,w1,w2,w0,w3,w5,w4],[w39,w1,w2,w18,w0,w3,w5,w4],[w39,w1,w2,w12,w0,w3,w5,w4],[w39,w1,w2,w0,w22,w3,w5,w4],[w39,w1,w2,w0,w3,w7,w5,w4],[w19,w8,w2,w0,w3,w5,w4],[w19,w1,w65,w2,w0,w3,w5,w4],[w19,w1,w6,w2,w0,w3,w5,w4],[w19,w1,w6,w2,w0,w3,w4],[w19,w1,w42,w2,w0,w3,w5,w4],[w19,w1,w2,w0,w74,w3,w5,w4],[w19,w1,w2,w0,w22,w3,w5,w4],[w19,w1,w2,w0,w3,w7,w5,w4],[w19,w1,w2,w0,w3,w43,w5,w4],[w334,w1,w2,w0,w3,w5,w4],[w335,w1,w2,w0,w3,w5,w4],[w215,w1,w2,w0,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 892) (nx := stop_x_7) (decHints stop_P 18093 [0x41f0b884b8bc8044,0x42b82b84e1df0b88,0x98ab99f1df48480e,0x80e42b82b80b80b8,0x2b80b480b480e4aa,0xdb2d3310e480e48b,0xcac332d1db13a1df,0x88532232d1b1b2da,0x12d7b5c5c7b6b6b5,0xb011013b3bf0f3b1,0xcc0eacc02c91febe,0xf0e2d56f4481fbb0,0xdac6b6bac2d32ff0,0x43f91feb2d2d22f2,0x1df4b18112f92feb,0xdf84b14b1502df6c,0x2b4b74b0b4b44ab1,0x4b8cf1df84b57b4b,0x71f3b114b2e44b55,0xf24f81f011013b3b,0xb040ea8c044c4f61,0xa4fa2f4b4b6c4ebb,0xf3f8c4771e44b44b,0x210e4eb0e4a1f62f,0xeb1eb1b32dfebeb2,0x2eb31d7c7ceb6622,0xf2beb5d22df3eb0e,0xebcbcb55eb2be22d,0x1eb0e3beb13cebfd,0xeb0ebeb2ceb01101,0xb0e4ebebbb0eb0ea,0xc9c1d1d9c36f46fe,0x6cbcb6ebebb4feb9,0xbeb43f0eeb1d9c1d,0xdf742df4b22162fe,0xb4b44224b14b1862,0x2df34b0e24b374b0,0x12e44bdb4b2b4bc5,0x40110114b0e3b14f,0xea8c0eb61f34feb4,0xf4b4b6c4b1fbb040,0x4771e44b44b63f04,0xe4b1f4412f53f8c,0x13b4e12125e13b11,0x3b01e3b05f3b3bae,0xc00fe1b7f2e3b00e,0xbf0f1e99cf0f73f9,0xf4b4b9c1e904f4b4,0x14114de14111e9a2,0x3b4b3b3b4b2e3b6e,0xf9c05fe100e4040e,0xfbfb02fe49c22f83,0xf2beb3319d1b1beb,0x2eb0e3eb12b1a83d,0x52b2b533eb2683df,0xd9c7bebe0f7b6b6b,0x9d3b1eb13beb3b19,0x9dfb6b6bfbebeb9c,0xeb2debeb9d10109c,0xb2fc1f44eb0aa0eb,0x33171b1b4b440eeb,0x14b18a3df493df4b,0x4b2c93df24b0e34b,0x44b3c4b893df4b33,0xf3b13b14b14b6c2e,0xb44b93ff0f4b3bf0,0xb448c47710101e44,0xb1f0aa0eb81ff4fe,0x1f4b1f2e492fd4f4,0x4bdb4b74b0b4b44a,0xb14d3dfeb4b1517b,0xcc3dfeb4b0e54b14,0xb4b6c2e44b554b4b,0x3b14b13beb3b19c4,0x7710101e44b44beb,0xc2feb42fa7feb8c4,0x6eb3e4eb0aa044eb,0x2c532232cdcdc2c6,0xc12c1552c8504df8,0x3dfdf3df2c221222,0x4df5c5c2c1c1cef,0x29fd2f2c73f0e2c4,0x26f3b13b12c12c2c,0x1083f2c61c1c63b,0xeeb91febb2f2c2c1,0xfc2f91f2d53fd4f0,0xe161f44e4f0aa0f3,0xb0afe13b113b115c,0xbb4feb32f29fd2fe,0x4b93f1e91e3bc7f3,0xb4beb1e90e163f4b,0x5f3b00e3b03ba4f4,0xcdb0c0301e91e3b1,0xd6b6b2d330c0db00,0xb1b58853223acac2,0x1abab17b5c5c7b1,0x1bdc74febeb011,0x4f001bfaa1baac0f,0xf2dc0f2db21df444,0xac1b1bb3fac80f23,0xbc0f1beb66f74feb,0xdc0f4d76f64f39f1,0x1b9b19fc0f9b54f4,0x2d0c1b0c0f0c45f0,0xfb3f80f2dc0f23f,0x65f4d1bc0f96f1b8,0xb9bc0f19f9b4dc0f,0x1b12dab1bab86f11,0x4d4d1b01b11b11b0,0x49b35f1bdc52fd3f,0x1b1b2dc21df9b41b,0x75f4d1b2dc3f1b2d,0xe1b9b2d19f9b4d2d,0x9b1b9b1b80f1b4d1,0x5f4d52fd3f4d1b1b,0x7f9b1b9b72f1b4d5,0x501fe09b4d19f9bd,0xe11df8e010e094e0,0x40e0a00411df0e0,0xb9e01e45e91e040e,0x70807e4eb54ff7fe,0x7bc4b0c870700c5d,0x5d8757b2b2b7444b,0x1abab12e40b5578,0x11dfa3fdbf44f011,0x4aa0baa8c000e41,0xb0e47748c8c44eb0,0xf48c8c485f28f440,0xe4eb0e48c8c1e4e2,0xd70c0b070c5d00b4,0x5d79b75d70e46c75,0x10b0b440b5d4c75d,0xb00b16cab0bab08f,0xf9b35f0b00b10b10,0xb0e48bf9b25f0bb9,0x84f9b70b0b74d4d0,0x40b4c6ce6f6c9b6c,0xb770b770b70b70b4,0xbf6f59f9b0b440b0,0x31f4418f0bd6f4c9,0xc22044d0e44d0b0b,0xbeb220c0eb00ceb0,0x2b2b53223669ccbc,0xab13cebfdeb7c7c5,0xceb00eb0e1eb01ab,0xa7caaeb007cebebd,0xbfeb0e4ebeb00eba,0x9cebeb9ceb9ca9fb,0xebeb67c7cf2f611f,0xc00febeb95feb66f,0xeb4c85febeb7ceb7,0xc0eb0ceb07cebf8f,0x2f11f9ceb9ceb0c7,0xb7c07feb00febecf,0x7c4cebf8feb7cebe,0xc07c19cab7cab9c1,0x1df04d7c17c114d7,0x7c4d4d7cdc4d4db0,0xd4c47c31f44d4c4d,0xd9c7c7c1d57fcbf4,0x9c38f9c7c9c1d9c1,0xc11f4c1d9c4c4d7c,0x7c4c7c4c2e7c00f7,0xf4c4d55f1e4d7c,0xf4c7c4c4d7c4cf8f,0x241df99e03ce0d6,0xe0fbf0e0a7e0111e,0xe91e040e040e04d0,0x39f00f89f9e01e45,0x700c5d72207e400f,0x273444b7bc4b2270,0x40bdb2b2b75d370e,0x70e15d01abab12e,0x4eba3fd21dfeb440,0xb5f004aa0baa8c00,0x440b0e47748c8c44,0xe48c8c0e476f27f,0xb2e48c8c1e4b5f,0x6c75d70c0b070c5d,0x5d75d9b75d5d70e4,0xb48f10b0b440b4c7,0x94f0b00b16cab0ba,0xa01df099f0b10b11,0xbe21df4c4d0b0e4,0x731fa5f0b4d4c25f,0x6c9b6c00f9b70b0b,0xb770b440b4c6c17f,0xb440b0b70b70b770,0x4cd7f9b2bf00f9b0,0x440b431f0e4a5f0b,0x1191e19900e9090b,0x102e1011ab1be919,0xb1bf21dfabab1b0e,0xb41b4abab1b4daba,0x5fe1ab6e1901dfa,0xb9b1b9c1b201df1b,0xe9099b6c6c9b9b1,0x11ab1be9192e1990,0xeabebf0eab02e10,0xab4ab40eab0e15bf,0xc01fe1ab8e1801df,0x6c4c4d7c4d3bf4d7,0xe9094c7c6c7c4c6c,0x46e9141191e19900,0xeab02e1011419949,0xb6c0eab6c0eab6c0,0x9bee1402fe16c0ea,0x40b0b440b4c9b4bf,0xa0a0110110a100b4,0xbb1bbbb0a0a0a0a0,0xbb04141919191910,0xb0bbbb0bb0bb0bb0,0x4f2fb3f47f37fbbb,0x30fbfb9c6b6beb5e,0xe30c02b00c2b0c0,0xf7b1b1b52b2b5322,0xeb9cab1ab17bebe0,0x37ffbe1f10109ceb,0xbebeb80febfb1b1b,0xb00ebaa1baaeb001,0xb0eeb58f001df44e,0xeb7ceb7c89f1beb1,0xb9ceb9ba70dfeb9b,0xeb01bec37fe1f9ce,0xeb6bf1b0c1b0eb0c,0x70df9b7cebeb7c1b,0x11b9c1b1b9d9beba,0xd9c1bab1b19cab9c,0xd9c9b7c9c9c7c1b9,0xb11b01b11b01b9b9,0xb1b9b1b7c1b7c1e1,0x4d4d7c80f4d1b1b9,0x1df9b41b49b4d1b,0x4d7c4d1b4d7bf4d1,0x9b7c4c9b9b1b9b1b,0xe900109de02029e0,0x1cf0e0a04fe01e45,0xf1b40e040e04d0e0,0xa0a0a07e495f1bc5,0xa0a000ca000caa0c,0x10e9190990a0a0a0,0xb0011b0011b00de9,0xb01b01b01b01b001,0xb731df0c0c1b0e01,0x41b470c1b4d0c0c1,0x1b07f1b9bf1b5d0c,0xb9b779b5d9b1b75d,0xc5d7030444b6b6b4,0x33725d270e370700,0xb1ab12e41b3c75d7,0xe477101048c8c4a,0x4eb44f4cfeb1e41b,0xb5f004aa1baa8c00,0x1b8c0e464fc11df4,0xe2f448c8c4b5f3e4,0xd01b0e46c75d71e4,0x75d5d1b0c1b070c5,0xb440b4c75d75d1b,0xab811df11b71b1b7,0x1b6cabf1bab1b16c,0xb0b440b4c6c78f6c,0x1b71b11b01b11b01,0xb440b1b71b71b71b,0xf1b5cf4c4d1b0e41,0x1b31fa5f0b4d4c35,0xc72f1bd11dfb11df,0x40ba5f0b0e431f44,0xca0a0a018f0b431f,0xa00caa0ca00a000,0x91914e90990a0a0a,0x5e9301df0c9910e,0xc0010c000c000c0,0xbf0e070700c00c01,0x775d5d00f96f00f6,0xcc6f0e0c4d0c5d5d,0x75d0c0c47475d0e0,0xe904e9192e15d7,0xae1ab11ab7e17e9,0xcc3f00f9cae100e1,0xb4dab00f6c6cabf9,0xb621df0eabe7f0ea,0xf6c6c9cabab4ab4a,0xe01e98e00cde084,0x1e9001010341df09,0xe0df00cf05fe01e4,0x1e47c4d4d7c005,0xa0a04e40e040e0a,0xca000c0ea0a00ca,0x912e90990a0a0a00,0x9e91919441df0c9,0x10c0010c000c00c,0xf0e0c70700c000c0,0xd4d7c0c0c49f0cd9,0xc0c0e04c774c7c4,0x4c775d7c5d0c4747,0xb7db7444b7cb4b5d,0xe570700ceb70507,0xb12e40b55775deb7,0x77101048c8c4ab1a,0x6fb31dfeb440b0e4,0x1e48c8c4ebc9feba,0x4eb004aa0baa8c00,0xc71e4eb3e48c8c1e,0xb9b75d70e46c79,0x75deb70c0b070ceb,0x70b0b70b440b5d7c,0xcab9c10b9b6c9c9b,0xb7c6c9c7cab0b16,0x10b00b0b70b70b44,0xb0b770b7710b00b,0xbc31df9b4d0b0b44,0x21df4d9b4d0bb6f9,0xe40b440b4d7c9b8,0xd0b0e44d431f4d0b,0xa00a0a00ca0a0a04,0x990a0a00caa0ca00,0xc03e910e918e90,0x10c000c000c000c,0xf921dfeb707010c0,0x69f2e0c68f0ceb65,0xd775deb0e05d775d,0x10c0c47475d0c5d5,0x900e908e9191191e,0x10ae1ab11abde13e,0x7cf131df9c3e100e,0xb511dfab38f9c75f,0x17f6c6c78f79f2ea,0xdfabe6f6c6c9c0e1,0xc2cabab4ab4ab031,0x58853223662c1c1,0x3df0c220220c040f,0xf5c5c40fdcdc0ccf,0xab1ab170f70f304d,0xdc101070f2c40f2c,0x4feb58f6dcdc47f6,0xf40f40fc5f0eeb7,0xd74f80f27fc11df0,0xf28fc9ff7f4d40f4,0xaa40faa40f00231d,0x6cfa3f442cf0000f,0xf70f2c40f87f40f,0xf40fdc47fdc2c4,0x40f921df4d9bf40f,0xf040f0c00f040f4d,0xf40f87f40f0c331d,0xf2c00f2c1edc041d,0x2c7cf131df2c201d,0x12cab00f12c3bf4d,0xbf2c87f2cab501df,0xc1dc0dc1dc06edc4,0x52fd3f4d7bf4d1ed,0xfd11dfb11df2e4d,0x80fd3f2bf00f87f0,0xf4d87f821df4d52f,0xf3cf831dff6f59,0x2fe025f00f487f4,0x4001090e05e94e04,0x4c9b6cf9b02fe01e,0xe01e4008c08c0e0,0xa0a001e4008c08c,0x40ea0a0a0a04a0a,0xe916e90990a004a0,0xb00b0994940e910,0x10b0014000b00b0,0xc9b041df9b0b0040,0x440b0c0b1e70c0b4,0x40b0c0b1e70c0b0b,0x23e010e03b3e00b4,0x5e050e00c0e03020,0x5e5b1e0a0e012e01,0xbb4e00c2e01e41e0,0x1e04c9b8cf9b47e0,0x30e04001e41e01e4,0x8637b3602df7b638,0xb0b74b7bbc4bd5f,0x57b8df1df87b5447,0xb1b09abab92e42b5,0x40ea7b044322301,0xb47b7b8c47747bbb,0xf230e47b0e47b442,0x632363636363c32d,0x1b292ab263632253,0x22442202a230e202,0x30e2eb66b6be9f7b,0x962df2327b7b0e23,0x25e32020033001e3,0x1e23209908e28d8e,0x1b01b01e21e41e9,0x63634231e45e2404,0x3432263634236363,0xdf0e2021b292ab24,0xc4233202a2eb2741,0x10ea9a1a33e23328,0xea2e01a1a00bbabb,0xa40eaec0ea653df0,0xe901e9001ebb040e,0xbb202bb0abb01e45,0xbbbb0bbbb0bb0bb0,0xb40401b01b01b060,0x4b7bcb4b5e461b61,0xdf7b63534470b0b7,0xfeb7b0e5637b36d3,0x92e47b557b7bdc3d,0x8c4771b01b0ab9ab,0xa01e47b47b7b2323,0x36363637b3e47b0a,0x22bf3df235383236,0x32ab2296b6b6363,0xe231e23240f61b22,0x27b2a207b7b23230,0x3130010e33b0e324,0x50e37d3df0e32e03,0xa0e320e300332300,0xb5b6b5b1e301b1b0,0xb030301e40bbbb06,0x404008c00bb01b01,0xbb042e30033001e3,0xc225bb0bb01e40bb,0x228c58c5b62dfdb8,0xc370b0b74b8cbc4b,0x2b44b52df38c0e28,0x400c0c09abab92e4,0xb040ea8c05dbdb54,0xb44dbdb8c4774dbb,0x10ea9a1a442b1e4d,0xea001a1a00bbabb,0xe0043df0ea743df,0x9001ebb040ea40ea,0xbb0abb01e45e901e,0xbb0bbbb0ecbb0bb0,0xc00c00c0bbbb0bb,0x47cecec7c40400c0,0x71b1b74b6b6b4b5e,0x58c5aa3df3c8c335,0x8c2d93df28c0e38c,0x93df48c3e48c4433,0x4770c00c0ab9ab9b,0xdb0aa053c3c5448c,0xe48c4db2e43c3c4,0x26dc640f61c62c3c,0xc640f2202653851e,0x61cab22970f70f65,0xeb240f6f70df228d,0xf882c0f2a41df3e2,0x1df3e26941dfb41d,0x47b433a65c28c2c4,0xb3d6b6b7b334a7ba,0xb588532239b1b1b7,0xb09abab97b7b5c7,0x48b0aa0fc0e7b00b,0xe7beb1e7b0e9b8b4,0xaeba4eb422a7bac1,0xc7ceb9ccbcbeb224,0xbeb52b2b532234c7,0xb00b0b09abab966e,0x4eb8b0aa07b7bfce,0xceb9cd41df8beb0e,0xbeb7beb7b3c4ceb4,0xc6b6b7b3c6eb67b7,0x42b433a9b1b1b7b9,0x2b2b53220e34a2ba,0xab9ab97b7beb7b5,0xeb1e7b0e9b0b00b,0x8b448bbb07b0ea7b,0x1c2c7bfb1e7beb7b,0x223fcdcdc40f2c1c,0x22a224a40fa58853,0x70f70f665c5c4fc4,0xffc0b00b0ab9ab9,0xeb7beb7b470dffc4,0x8b0aa01e7b3c3c0e,0x23b0e25c65c68b44,0xe280f2e202210e,0x21e070e240e200e2,0xe21e71e05b885b1e,0x771e01e276e2be01,0xdfbc883881e07878,0xb884d1df4b88402,0x82b8dd1df0b8841f,0x488af1df8c84b0f8,0x81c81c87f1df8b84,0x51df2b822880b80b,0xb8b868251df0e81,0xe83c2b8b2b80b0b8,0x2111e23b3b1e28b1,0x2e2e23df01e2111e,0x22bb01e2aa1e2b0f,0xb1e21c0b0b9cf10f,0x1c8b661f1c6db88d,0xcf60b88db1e28b5c,0xb0b8b625fa3f0ba,0x8db88b8db86be28b,0xb88bc81888b65c6,0x82b8bd1df0b8841f,0x8bf1df8c844b882b,0xb3b886f1df8b8448,0x2b80b80b8bcf4b83,0xb8b882f8ab0e82b8,0x80b0b80b71fbc0b0,0xb884b1e83c2b8b2b,0x2b82b80b80b84b83,0xf1df4b8488c4bc88,0x1181188c51df4b85,0x85b990e82b82b80b,0xb0b80b4b1c0b4b4b,0x14b1e83c4b8b2b80,0x55333b2213b83b33,0x82491df283cc81b8,0x7b85c8cc8cc85833,0x555b1181180e3b81,0xc2d5c84b85b99858,0xe5850e2d1c55851,0x3b141443b1812b5c,0x2b82b8780b8553b8,0xf4b80e488488c458,0x1181180e3b815f1d,0x55b998582b82b85b,0xc854b1c55851c4b5,0x15585854b2b586c6,0xb14b1e62df2b4b22,0x322374b0b0e4b224,0x4b444b44b8c42b4b,0x4b4b5b112b13b3b1,0x4b4b2b5b992b5885,0x2b6c4bcc2b0e4b6c,0xb2b2bd0f2b2b6c6c,0x3df4b33171b1b3e4,0xe34b14b1da3df59,0x44b44b8c46b4b322,0xbd51df3b16c4b4b4,0xd0f3c0e4b3b14b13,0x4b4b1e6c15b15b4b,0x5c4b2b5b995b5885,0x4b2b0e4bd0fd0f5c,0x80e283cc8cc8552b,0x3b33120f58c83df3,0x868cc83b83b22122,0x18155851c2c5c85c,0x815b2c1c3b83b13b,0x2b5c0e580e52c2c1,0x84b85c8995b8585,0x101e101105e1011,0x5101001001010101,0xbbbb01e40bbbb01e,0x3b0e0bb0bb01e50,0x449e0dc0032e010e,0xb1e31e04e3df71e0,0xe06b76b71e06b885,0x1e072e31e01e300f,0x4b8bc81881e08787,0x874ad882b82b80b8,0x85b81c84f1df8b84,0x82b82b8008841f0b,0x80b0b80b8b808708,0xb0e08b1e872b8b2b,0xd00302023e010e03,0x5b2b2b5b1e077e0a,0x8b778b1e05b885b,0xb8b1e02b882b00fe,0x32e08788b1e08b72,0x1c86b83312201810,0xf85833828af28355,0x181c17b85c8ac8c0,0x88d058550080e180,0x80f80f55855c8780,0x41080852b5c0e585,0x8554b8bc81810401,0xe4884874582b82b,0x180181c14f1df8b8,0x870582b82b80080e,0x85775581e5880e50,0x5580e585852b2b58,0xe57878184814188,0x87482b78ee1df2b8,0xc81c870b48477847,0x2b870b18141f0b81,0x70b0b70e578782b8,0xb770b1e79b2b2b9b,0xb770b770b2b2b70,0x72b2af0b2b72b72e,0x2b2b2200b770b2b7,0xc4b222b02b0072df,0x22b2732b72b4b2bb,0x42b8b42b742b2b32,0x2b1c1f52df8b2b0e,0xb7058852b2b01101,0x772b0b0e2b772b02,0x302b0b71e2b72b2b,0x5b05b04b2df1c5b0,0x5b11322315b1e133,0x12b7b4b4b5b5b99,0xc05b5b0588511011,0xb15b112b0e14c771,0xb4b703b09b9b2e15,0xb171e13b3b704b04,0x478b4994116b74c6,0x11017ec2df8b70e,0x77058856c2b2b1c,0xb0b4e171171171e1,0xe022b0e05b06b00,0x2b17072e01b1e02b,0x51151e02b6e05b1,0xb4b2b7882b72b71e,0x3df4c7030774b6b6,0x37272337337070fa,0xc18b448b47741b1b,0xc1b1b0e710101c11,0x2b2b077058851e73,0x2b0b2b772b775c5c,0x3e05b05b02af0b2b,0x72e02b032b02b22,0x81e02b6e05b12b17,0xb72b72b71e051158,0xb02b0322312b1e12,0x15c3df2b2b220222,0xe1bd4b4b2b69961,0x2b0e10102b02b12b,0xb4c05b2b058854e1,0x770e51e72bbd2b72,0xe7475750e70b3df,0xb70b0b70b47470b4,0x70b1e71e59b6cbd9,0x71551550b70b70b7,0xb1e71e52e0b770b7,0x10b770b73e50b770,0x12b82b8151e13b18,0x9980e10100e10101,0x5b5153e15c84b85b,0xb582e1010800e151,0x5b808558112b882,0x283551c81c88785c,0x2103058b83df380e,0x5c86840f81812202,0x8055851c181585c8,0xe5855dcdc181010,0xc08d808585852b5c,0x3e010e03b0e08785,0x8e050e010e030202,0x1e51e5b1e070e01,0x78e056e00b770b1e,0x51e00b770b1e01e5,0x23e010e03b4e01e,0x15e050e010e0302,0xe51e5b1e040e042e,0x52e00c2e01e41e01,0x41e01e547e0bb0e0,0x81e042e50e05001e,0xb80b80b84b8bc828,0xdf8b8488c410f882,0x80b81b81c86b83f1,0xdf0e83388461df2b,0xb0b80b8b83d8361,0xe38b1e83c2b8b2b8,0x300e3130310e33b0,0xf3300e3a30310f2e,0x1c1e36b1b1b88fb0,0xb8b6b81f6b3d6b88,0x3d1b883c1e38b5c6,0xb8b1b35f44f1b67f,0x8b83c83cbe31b0b1,0x80038b5c5c8b83c8,0xc098ab92023a3aa,0x480080ea80585508,0x1df81b81c86b85c4,0x583382691df283d7,0x58554fac7b85c80e,0x838380e5852b5c0e,0xb84b8bc828234344,0x8488c410f5855780,0x86b83f1df8b80e48,0x791df2839b81b81c,0xe5ac8c0f8583382,0xcf7b2b0e5859b9b8,0x2df235585852b2be,0xe235b313133b3d0,0x21b232db34b36393,0xb26b26b25280e26b,0x1e232d2d23226b26,0x31013db3e1f2323,0xb29b37303db00e23,0x21b25280e2321b21,0x1b1b23221b21b21b,0x33172df232231e23,0x22df6e32324e3f1f,0x26b1b1b3af03fe2f,0xf6b7b643f6b61e23,0xb4af61e2326bb70d,0x1b9b1b7b655f66f1,0x6b70df61e232e232,0xc093ab3272df237b,0xdb34303a00e23030,0x1dfcc22a91df6b22,0x280e2b71df21b297,0x2339fac7b25c2325,0x4b3db3e0f232334e,0x43438c30e23730b3,0x29b21b2cc26b28b3,0x2332ac2c0f25280e,0x233e239b9b322332,0xfd61df2b32233223,0x79b39b73db3db3e0,0x347b34db3db430e2,0x29b29b2cc2cc27b4,0x3d2c61df252b22b5,0xdbcc9b9ba61df0e3,0xbcc12fcc3ddb2b2b,0xd9b2b2bdb7b5c5c7,0x9bd7f76f9bb61df3,0x2bdb2bdb7b9b9b7b,0x7b5c5c7b2bdb2b7b,0x1b006b313116b003,0xb011013b3b1b3b11,0xc4b4b6b09901c0e6,0x88532232d6b1b1bc,0xb6b5c6bac6b2d6b5,0xd1c6b0e1b6b1b6b7,0xb0e6b2d2d6b9b6b2,0xb393996b003cc6bc,0xb6b011013b3b1006,0xe6bcc446b0aa0666,0x5885322323f1b1b0,0xb23f7b6b5c6bac6b,0xcb666b23facac1e6,0xb34b4b6b33b3cc6b,0x6b13b3b13b3b6b34,0x48b49941c0e6b711,0x2239b1b1b0e6b8b4,0x6bac6bc0f6b58853,0xb0e6b22f6b6b9b7b,0xb6bcb0e6b7b0e9b7,0x2d3003df2ddb0037,0xb3b1b3b111b00db3,0xcdcd00cc0e1cc013,0x4b4b88f0990dca8f,0x2d36b6b1b1bee2df,0xc5885332d2891df2,0xf5c2d7bac2dc0fa,0x1b6b371df7b2d5cb,0xf2d2db8f1b1b6b1b,0x2d98f23f2d9b9b23,0x71dfcd3afa8fcd2d,0x6b0e33b6b3a61df5,0xb393db0e35b311e3,0xb1b1bdb33db34b35,0xbdb6bdb528532236,0xd2d88336bdb6b7b6,0xabdb003db3db0e32,0x13b3b100db3ab3ab,0xeacc066fbfb0110,0xac2dac3d443d00cc,0x6b588532232d1b1b,0x6b2d2d7b5c5c7b6b,0xfb66fb2dac6bacac,0x7b3bc7b7b3133d3d,0xb711713b3b0e17b3,0xe47b8b49942c0e7,0xb7b5c7b013df8b7b,0xd7b588532239b1b1,0xdbd9b9b6b6bac7bb,0xe7b9b9b6b7b7b6b2,0x16b36b3e37b7b3c0,0xb320fdb0e3db3db3,0xf881e3db3db3db3a,0x2532236b1b1b871d,0xc6b7b6bc0f6bac58,0xb3cb0e386fc8f6b5,0x1b00311b35b3db3d,0xb9b37303db0db3e3,0x220e31bcc6b1b1bd,0xb7b1bdb1bdb52853,0xe31b1b88331b9b1,0xdb0031abab19b3db,0xe0db3ac3e73dfac,0x1df001b66fbfb011,0x443d00acaa1baa88,0xc2dc91dfac6bac3d,0xac80f23f6bf61dfa,0xc380facac2d981df,0x1b588533ac29af2a,0xbac5cb0f5cac7b1b,0xfac80fac1b271df7,0x81df1bfb66fb1bb3,0xb81dfac3d3dac1ba,0xf11b9bac3d9bacec,0xdf01b12d0d1b0dc8,0xacf9f1b033df081,0xec1b01b11b11b01b,0xb67f1bdc77fd8fec,0xdfac753df9b41b49,0xce61df2db91df181,0xb2d80f1b1b98f2da,0xd6afec1b2d381df1,0x3f80f9b3d3d9bec2,0xe81df481df1b80fb,0x681dfac071df1bac,0xbacc81df3d9becac,0xf1bec1e1b171df9,0xfec1b1b9b1b9b1b8,0xdf1bec4afec77fd8,0x9bb61df9b1b9b281,0xb00317bbc19bec3d,0x110e07b3ad3adad7,0x48b07b8c0dc0e7b0,0x39b7b6b2d6b7b8b4,0xac7bc0f7b5885322,0x1b7b7b1b9b9b1b1b,0xe376e37b7b3c0e7b,0x40e342e310f3e351,0xe36b1b1b571df1e3,0x92f6b3d6b5c6b3c1,0xb3c1e36b5c6b7b6b,0x4f1b281df3d1b5c1,0xe31b9b1b7b1b72f6,0x5c3c5c3cb0f3e354,0x7becf7b3cb0f3c7b,0x5b313133b37b5c5c,0x36393224c3df2323,0x1df32230e23db34b,0x22c3f381df1b22c7,0xc0f2ac2825230e23,0xc05b3db325c27b2,0x3db003adb360e303,0x91dfdb6bdbdb341e,0xcccc6bb51dfdbccd,0x1bfac1bf51df1bdb,0x85db0e32323db0e3,0xb37bdb5c7b338825,0xfdb0e39b30b3db3d,0xe3db3db347b3604d,0x7b6b5c6b7b0e37b0,0x1b9b9b1b9b1b7b5c,0xf7b2320e3db0e31b,0xc7b8825857b1e3b0,0x1180e3b81335c7b5,0x231320f58555b118,0x85b99811833b323b,0xe58556bb8f5c84b,0xaf1b88e71df32f6b,0xf8232383558575f6,0xb8c0f8ac852b6bfc,0xb3db3db3db385c87,0x5db3db363db3523d,0x5af58856b221c588,0x2e2332d3fd8f1b22,0xf2ac85858585235,0xb09abab925c27b2c,0xb7b003667b7b00b0,0xb0aa0e07b37b38c7,0xb7b6b2d6b7b8b448,0x3fb667b9b9b1b9b1,0xb5c7b85857b7b232,0xb393ab30e7bac7b7,0xb3db3e3db0e3db3d,0xdb6b0eccdb38c30d,0xbf81dfc0f881df6b,0x2320e3db0e31bdb1,0xcdb7b33852588db3,0x13b3b6b3b116b7b5,0xb30aa01c0e6b0110,0xb5b6b6b3a3aa6b36,0x1c0e6b23f6bcc446,0x81df6bbd1e6bac6b,0x191df6b091dfc0f9,0xb0e6b80f6b1b6b1b,0xb2d8585cc6b2323c,0xc093ab36b5c6b7b6,0x3df2303a00e23030,0xf326b22ccdb343fd,0x231b227afc0fa81d,0x7b238225231e231e,0x55080c098ab925c2,0xa2003bb080ea8058,0x1c5c448bbbb83a32,0x91dfc0fb81df6b88,0x823238355851b883,0x58581e52b5c961df,0x10e33b0e385c87b5,0x30e20e300e31303,0xb0f0e340e300e3a3,0xc1e532236b1b1b2d,0x36b5c6b7b6b2d6ba,0x80f1b80fac1e5322,0x2331b9b1b7b1b80f,0x5b0f23233232351e,0x320f337b5c5c7b5e,0x4df6e312322324e,0x6b65e26b1b1ba8f6,0x65e26b5c6b7b691f,0x1b7b652f74f1b77f,0xb65c69e235e21b9b,0xe3130310e33b0e37,0x3a303551e324e300,0x1dfb0f0e320e300e,0x3d1e51e36b1b1be9,0x36b5c6b7b6b42f6b,0x6f1bf91df3d1e51e,0xe31b9b1b7b1bb6fa,0xc5c7b7e5b0f6e354,0x130010e33b0e37b5,0x30050e320e32e033,0x1b040e340e300332,0x40bbbb01e51e301b,0xbb050503300c301e,0x52e3404005e0df00,0xbbbb042e3003300,0xe3b13bbb0bb01e5,0x380cb181cb0813b3,0xa8aab080e232b1e2,0xcb484cb9a1df80cb,0xfce3b222e3b8d3df,0xdfcb88cb2d22ca1d,0xde7fababea1dfda1,0x222b2dbcbcfa1df2,0xb1df2ab20b1df228,0xcb8cb8ab8cb2bc21,0xb030abbcab2b1df8,0x33ab0ab05b2dfab5,0x5b115b1190e3bab1,0xb4b4b5b95b993223,0x5885990ab5b0967,0xe969ab9bd44ab0aa,0x3b11c9c0e95b95b1,0x606032235b11613b,0x96993c3df6622022,0xb0606960e99c64b6,0xaa9a00658850e965,0x812b9c0e96644bd0,0x82b85b1181190e3b,0xa03b0a3ba010592b,0x955ab95c84b85511,0x895b5b08058990e5,0x880e595956882b5,0xc81c88445c0aa9a0,0x80e283623df8dc81,0x2022a03058983df3,0x89585c85c855a8a2,0x55f7f60c08085ab9,0x880e5858565c0e58,0xb13b8445c0aa8a00,0x1815b0813b03bbb3,0x1ea32b2822b3805b,0xb4845b5b80a1a1a0,0xe3b1eabe3b2d3df5,0xb5b880e5b2b2b5b1,0xb882b1e5b1ea5ba5,0xa2b8c2bcb1df1ea2,0x1df88c8db1dfcb3e,0x8193b93b9191eabb,0x2b1e2380db181db0,0xaaf80a30ea0a0e23,0x22e91d3dfdb4848c,0xdf228d1e91ea2e92,0xa2c1dfadb88db180,0x8222bd1f8c8c8d1e,0xa28c23c1df2a2a22,0x1df88c84c1dfdb3e,0x2df4b2b2281ea1c,0x3b1224b5a1df4b8e,0xb4b32235b112b13b,0x74b0b1e4b2b69964,0x4b44b8c458852b4b,0x4b0f1df4b4b0e44b,0xe2b6c6c2b6c2b0e,0x2280e4b2b2bd0f4b,0xa1df1b8812df1b2b,0x3011012bcc1222b4,0xb72b02b702b2b322,0x550e2b72b4b2b9b4,0x42b8b42b745782b8,0xb2b2bfe1df8b2b0e,0xdf0b0e2b772b72b0,0xf571e2b72b2b8c1,0xff1f2bf1f30f2b5e,0xe2b32b9b2b9b2b30,0x9e5ed2bcc1df2b30,0x5440e542e510f557,0x2b7b30f9b9bbaf1e,0xb30f62f30fed7b2b,0x7b2b2b7b7bfd30f7,0xbd6f85f9bac1dfed,0xb7b2b7b7b9b9b7b9,0x2bfd7b2bbc1df7b2,0x8111c0087bfdfd7b,0xb3b0b3b110b00711,0x4b6b1ccc6b011013,0xb4b0b0b7cb09904b,0x477458857b2b2b74,0x9b0b4b0b4b8b448b,0xc1e70b0b771cbc9b,0xb74bcb0e730f30f1,0x7b86b2df7b7b3384,0x7b0e3b7b1337bdcf,0x4b4b32235b115b11,0xb72b2b7b7b5b995b,0xf1df87b54b4b70b0,0x448b47b8c4557b8e,0xbc2b4b2b4b9b9b8b,0x1cf5f1e7b1e9ba2f,0x3d1df0084bcb4b7b,0x4bccf4b8103df4b,0xc013b3b0b3b114b0,0xfce2df88f0070e16,0xd09904b4b8e2df9c,0x857b4b2b4b71e4bc,0x4b0e44b4b44b7458,0xb0e4b0b4bec1df4b,0x74b4b74b4b2d1df9,0xaf1d1df77fc1df1e,0xe4bcd774b0d1dfb,0xf4b8c03df4b7b338,0x14b0e3b7b1334b1a,0xb4b4b32235b115b1,0x74b0b1e4b7b5b995,0x4b8ff1df84b57b4b,0x4b4b444b44b8c455,0xb4bd0f4b4b2b4b9b,0xbd0fd0f4b0e7b1e9,0x4b1183b4bbc0e4b7,0xf1c5b115bbcf4b8,0x5b995b4b4b30f1c3,0xb4b74b0b4b884b1c,0x544b8c454457b4b2,0xc6c4b4b887b4b544,0xf4b30f30f1c6c6c1,0x1df4b80e4b1c1cd0,0x6c1c10e4b3b3b8c5,0xb6b1ccc6b513df1c,0xcbcb03fabab1c4b4,0xb0b78b8b887b7b88,0xc454457b2b2b7b70,0xf1c5d1df544548c8,0xc30f30f1c08f6d1d,0xb14bcb4bcb1c03fb,0x8123df77b00816b6,0x70e17b0e070af7,0xc4b77b0770773223,0xf8750b0b2b2b74bb,0x448b47745578002d,0xe7b1e70b2b2b0b8b,0x77b770b77d1df0b0,0xad56c0b5d1df0b0e,0xb9b0b0b10b10b0b5,0xb0b74e570b70b9b0,0x1e79b6c9d1df9b70,0x2f1df557550b770b,0xb70b70e545545e5,0xf0b1e72e0b770b77,0xb0b770b0b0e78d1d,0x810b0b5b0b513df0,0xb9b0b41f0b80b00,0x4b0b0b00b7070b9b,0xb2b2b7880b774b0b,0x470b45440b4550b0,0xb780b80b0b75445,0x9b8b8b0b0bad1df7,0xb0b70b0b0e70b9b,0x416c0d0b0d6d1df1,0xb1141f0b00b02e40,0xb423df0ad1df0b10,0xacf0bb43df9b67f0,0x74e4ec1e4c33df9b,0xf9b741f0b0bfc1df,0xc0e1df6c9b6cfd1d,0x70b7de431f3e44c6,0xf9b1e40b770b770b,0xac1df4c9b2e1dfca,0x2b2e4ec2e4ed1df4,0xb9b1b1b2b30f2b6b,0x51df2b82b33822b2,0xba0f2b783df0e2b1,0x2b2b77b4b2b4b7b2,0x42b5889b9b2b9b0b,0x552b47b2b4552b0e,0xb86e1df82b5442b4,0xf8b2b5e1df8b2b2,0xf8b30f8b7b1e2ba,0xdf58b8b0b8b0b8b3,0xdf2b8b58b28b5693,0xe45e1df2b28b2be1,0xb0d1df48b7e1df1,0xb7c1df30f8b30f0b,0xc2b2b3c7b2b2b7b8,0xb0b0b8b4a1f30f43,0xc1df2b2b7d1df7b8,0xaf2b2b8d1df3c0b8,0x8fe2f0bed1df40b2,0x8b9e1df2b58b1e41,0x8b8e1df45dc1df3c,0xfce1dfae1df2b2b4,0xbc1df2becf2bde1d,0xb443c2b1e47b2b44,0x9b2b9b2b30f2bcc2,0x30e2b228461df2b8,0xb2b62b9b3df62b2b,0xb2b2b77b4b2b4b7,0x2df82b889b9b2b9b,0x2bbe1df8b2b2b830,0xb2b4552b0e42b58b,0x2bed5442b4552b47,0x5b112b13b3b17b1e,0x222b9a1df2b83223,0x4b4b2c3df2b2b228,0x2b4b2b4bcb2b6996,0x9d1df0b2b2b72b7b,0x2b4b4b84ffd1df2b,0x8b2b48c2b458851e,0xbe5f8b442b41f1df,0x80e3b814b2b4b2b2,0x8582b82b85b11811,0x981143b3b843b411,0x5855bc2d1df555b9,0xdf0b88785a4fbc0e,0xe2b882b58e6f0e1,0x8b848c8455858585,0x1c81c8844846f1df,0x380e283523df8dc8,0x22822433858883df,0xb5880e56840f8484,0xaf0b8875885bc884,0xf3c2b2e580e559fc,0xe58585852b2bce1d,0xf1df8b848c845580,0xd5d79abab9844847,0x51df9b3df361df75,0xe4aa82e4783df2,0x77bc4b8c4b8c44eb,0xdf202df0b70b78c4,0xdf2b7b2b7b7b4cc1,0xe4545450e48447e1,0x11c54454481e4eb0,0x6b011013b3bbc3b1,0xb5b80aa0446b1ccc,0xcb5b5b1caa8aa8c5,0x441cbcbcd0f5dbc4,0x1df8c78c4772e44b,0xf1c41f8c0b70b3e,0x50e430f2b7b2b7b3,0x4cbbb1df8c85858c,0xc09abab91e44b1e,0x2b80aa044322302b,0xdf2b2b228222baaf,0xb7bc4b2b4b42bbc3,0x42b2b0b2b2b78c42,0x852b50e42b0e42b4,0x2b1e42b1c1df2b85,0x98ab92e48f1df42b,0xa80542b82b8080c0,0x4aa4aa4004bb040e,0xc485bc884b55bbbb,0x2b2b882b580b8878,0xf481e54544540e54,0xf820f1c82e49f1d,0x2df2b389b89b81c2,0x8483836e1df2b830,0x5fc8202df8410f48,0xb7b1c9b9b1d1df0e,0xf1cfc1c881c7b2b2,0x2b7b7b5c1c7b1cf3,0xc9b7887cd1df7b2b,0x9bf6f28f9b2e1dff,0xb2b7b0e57b9b9b7b,0x1df10fae1df7b2b7,0xfc10f2b10f7b2bde,0x102df7b48941df84,0xb5c5c7b8410f5c48,0x6e212e20d2df3227,0x1e29e32321e34e29,0xb4b4b7b1e99e2be1,0xdf326b21b2321e92,0x6b26b2522b0e24c3,0x32322313b36b26b2,0x63930e239d9d32b1,0x1b232230e22b34b3,0x26b26b0e2bc326b2,0x22313b34b242426b,0x3236c6c2335b1323,0xe2330e26393db32b,0x74b0b0e4b2b4b230,0xad3dfdb4b252cb4b,0xc454bdb0e54b24b2,0xb17b1e4b444b44b8,0x5b15b3b14b13bdb3,0xbdbdb23230e6cdb1,0xd0fdb4b2b69964b4,0x6b1b1b4b332b0e4b,0xb4b6b4b32233b34b,0xb0e34b44244b6b46,0x335b130e4b6b2e34,0x2df3c02df0e30e6c,0x3b02df4b35b393a0,0x7c1df4b334b3d0f3,0xf3e202210e23b0e2,0xe200e250e2dd3d,0xb2b2b5b1e21e0722,0xbe01e28b778b1e05,0x1e08b72b8b1e09e2,0x2262df2277e211e2,0x77be218e240e245e,0x776db2b2bdb70b0b,0x760b2b2b70b770b6,0xb672b61e0b6770b,0xe21320b6762b72b,0x21b21b0e23210e21,0x310221b21b21b29,0x373035b0db32b323,0x1232215b0e23119b,0xd2dfdb1b25223231,0xe16b1e1551b25b21,0xb5b5b995b55bdb50,0x3223011012b3c4b4,0xb19b779b05b5b011,0xdb4cdbdb2e16b112,0x1b24b24b4b1b23b2,0x79b70e16b1e13b3b,0xf8b70e478b4994cb,0x9b3223011017dc2d,0x1171e10770db2b2b,0x3e20b0b4e16b117,0x6b12b11e21e0ce21,0x29e02026b16b11e0,0x2b72b71e01e236e,0x280f32321b21b21e,0x21b21b21b2521b0e,0x322301032312b31b,0xb3032b00e231b1b2,0x21b2232323222b32,0x1b21b0e2ad32321b,0x331cc31b242421b2,0xb1b2323233010322,0x3220370db32b3231,0xb2b0e230e2323232,0x2ad71b0e31b21b22,0x21b421b721a3df1b,0x1b1b71b4241b241b,0x12df6c36c012df37,0xb30b770b1e74c6c1,0x1b771b71b7131b11,0x34c31b0b1b0b1b77,0xe70b1e70e273734c,0xb20b770b8c1df0b0,0xe280f1b0e2021b21,0x11b21b20201e21b0,0xb3e25e020221b12b,0xb2b1b2b1b1e00e21,0xb2520b0b774b7cb4,0x7551b272cd3df9b1,0x448b477450e79b55,0x7b0b0b79b1cc18b,0xb9b9b23231e7101,0x2b772b2b0770770b,0xb5e2021b21b22b77,0x11b21b2020251b21,0xb3e25e020225b11b,0x1e11b71b71e00e21,0xb1b22b258850e12b,0xab3df2b1b23b23b3,0xb3df4b4b2b5b992b,0xe12b15b2b12b2e1b,0x232b2b2e10102b00,0x5b2b0112b112df23,0x1b6b1b4b2b72b9b0,0x73721b20e3131b33,0x31b442471b41b71b,0x3e31b03035b412df,0xb1b1b212df71b31b,0x303704c34c0e31b8,0xb7330b37334c0b,0x302023e010e03b0e,0x26e050e0ed3df0e0,0xb35b5b31e070e010,0x32e00b770b1e01e5,0x2df377e0312df4e0,0x1e00b3731e04c351,0x10e03b4e00b770b,0x50e00c0e0302023e,0x40e042e012e0200,0x41e01e5b35b5b31e,0x347e0bb4e032e01e,0x8d00612df3712df,0xe01e41e04434430e,0x302023e010e03b4,0x70e048e050e0102,0xe71e01e532b2b31e,0x53537e052e032e01,0x1e51e02b32b31e0,0xcb21211cb2021e,0xb011011cb0e3bcb1,0xbcbcb09906b6b1cc,0x9a2dfaa2dfcb4b74,0x52b2b532231d0ecb,0xcb3ccb1dcb6cbeb6,0xbf1fcb6bcbcc7c0e,0xb9c1dcb4ccb9c6bc,0xdf3230fcbcb6bcb6,0xe25b212123b25d2,0x7b22bc4b225b2923,0x322df37c3221b2df,0x63eb350e32b0e323,0xe23cbe12df3c3fd3,0xf12df239ccb6b6b0,0x62027b7b2330e29c,0x1013b3b100629299,0xe4660aa06b0e601,0xf67c6cb68c2dfed6,0xfd0e6562b5322333,0xcb666b6bcb33f3c6,0xb230fcbcb0e69c66,0x3bcb24b24b4bcb23,0x11711cb0e3bcb13b,0xb8b49946b6b1ccb7,0xecbcc2df8bcb0e4c,0xb556b32234ccb7c0,0xb6cbeb65f1f2b6b2,0xb9ccb6b6bcb4c3cc,0xbcb6b3c0e4c3c0ec,0xdf1dcd2027b7bcb6,0x3bcd1001d21d2403,0xcd0e11d0111d0e,0xcdcd0990cdcddccd,0xae2dfbe2dfcd0e4b,0xb1d53223cbcb7c7c,0xbeb6551d2b032df2,0x3c1d1dfdfd1d3c6e,0xf1dcb7c7ccb022df,0xe1d222dfcd1de12d,0x2df33f1d4c4c33f0,0xdcd3afcdcd1d1d12,0x123b2813df32bafc,0x225b29230e25b212,0x322703df7b224b4b,0x132df2b3323cc37c,0xd3c3cc363eb35533,0xe1dcc6b6b30e2cc1,0xb662027b7b330e20,0x11013b3b1006262a,0x660060ea60fb0e60,0xc6eb6e03dfed60e4,0x32df2b6532239c67,0xc1d3c69c0e655662,0xb0e69c1e6cbfb9c9,0xc2bcbc3c212edfbf,0x13c0e3b3c0e13c2b,0x9947b7b2c3c71171,0x3df8b3c0e43c8b4,0x2234c7c7c3c1d3cf,0x53c2b432df2b3c53,0xd4c4ccbcb6ebeb65,0xcb3c3ccb1d33f3c1,0x7b7b3c7b3c7b4c4c,0xe20212dc32126b2,0xdf7b227722028d23,0x26b6b3231dcb3c13,0xfd363eb3532b3232,0xe211f11f30e23c3,0x216ab17b7b2320e3,0xe06262183df6620,0xa6aa6006fb0e6011,0x43dfed60e466006a,0x2df61d832df6cb69,0xfb722df11f33f6b1,0x3223eb661d522df6,0x1e65566632df2b65,0x67cd12df3c66fdfd,0xb2e6fb1e6f2f611f,0x164c6ed6edfb67cf,0x3df6061ecec60dec,0x7c1617c0606ec613,0xcec6ecec7cdcec60,0xa43dfec4c4644ec4,0x732df422df6843df,0xc122df1d6a12df1d,0x12df661d1d11f7c7,0xec7cec822dfec7cf,0x4df2f11f4c1ded4c,0x6ec7c6922dffb2e6,0xfc12df4c6622dfed,0x7c4c7c4c2e7c6611,0x4cec4afecec6ec7c,0xdf4c7c4cec7c6ed6,0xad3c2021bcbc1ac1,0x3c0110e03c2ad2ad,0x3c8b08c8c07b7bdc,0xcb3ca73df8b3c0e4,0x34c3c3cc22dfcb1d,0xc6ebeb652b2b5322,0xb7c3c3c7c4c4c7c7,0x92ab27b7b3c7b3c7,0x30e2bf3df32021b2,0x93df7b22442202a2,0x7c36b6b3231dcb31,0xb32395f6233612df,0x330e23c3fd322532,0x4b26b27b7b232322,0x210f2210f32721b2,0xdf8b224422428c23,0x7c36b6b31dcb3693,0x2b0e3234c4c2334c,0x20e32e263eb350e3,0xc1df7b2b2b7b230e,0x7b0e6060b096ab9b,0xaa0e062628c66202,0xdf4b3df8b60e4660,0x4c7c661dcb6fb532,0x2b52323fb0e64c66,0x663c6eb0e67b7b65,0xb011011cb0e3bcb1,0xb25b20aa06b6b1cc,0xcbcb5b5bcb2a2aac,0xb5b3df6b3dfcb0e4,0xbf1fcb6bcbcc33fc,0xcb33f0e6cb6cb6bc,0xdfcba22dfeb522df,0x6b11fcb7ccbcbb22,0x2b52b52323cb6bcb,0xbfdcb3ccbeb30fcb,0xf5520f3e510e515c,0x1d6b222df1d7e5f1,0xe56b2b2b6bf1f6b,0x1d6bb4f9cf1f6b9c,0x1f6b2b2b6b6b1d6b,0x22df722df1d2b2bf,0xdc22df1d38f9c9c8,0x32b2b32b1dc60df1,0x6b2b6b2b6b2b6b2b,0x2dff1f2b9c2b9c2b,0x32dff1f2bf1f2b33,0x6b6b4b9cc60df9c5,0xc310f33c71b1b74b,0x248c8c42e3210f23,0xb3693df8b3c0e43c,0x4c7c36b6b3a02dfc,0xeb1e33c2e30e4c33,0xc3ed1e33c3db3fb3,0xdc1df8b3c3c8b333,0xe210e230e250e2,0xe2a0e230e213e2,0x1e3bba3df0e240e2,0x2b2bdb1e2ae3b2e2,0x679fababd32df6db,0xcf1e21dbcbce32df,0xdb2bdb6abab66e2f,0xb3b22932ab6ab62b,0x21c0e25b21211223,0x35b0227b24b232cb,0x34303a0db32b3230,0x5b32990e23ab9f5f,0xfab5b2522331e239,0xbab155ab2ab22d2d,0xb5995b115b1190e3,0xb3c4b4b5b96b55bd,0xa09932230ab5b09a,0x5b99ab903f44ab0a,0x2db03f0e96bdbdb9,0x3dfcc22414df6b2,0xd3df32e13df21b28,0xb2e0f232522b0e2f,0xb23302b03239ab37,0xb34303a00e2389ff,0xe3bab12331e23222,0x5885995b112b1190,0x2b23b23b3bab2ab2,0x4b4b2b92b093dfab,0x99ab9ab0e9ab982f,0x3232b2b95b5b0ab0,0xab992b82f0e92b2,0x1e2ab4482f0aa9a0,0xe210e231e2bbbb,0x10e250e20e3df3e2,0x6a3df0e240e200e2,0xea1e3b23b3e21e3b,0xb2b5b1e25b21e3b1,0x5e21e5b1ea5ba5b2,0xdb1ea1e2242df22a,0xe23b0e21ea2b8c2b,0x2bb3e200e210e210,0x240e200e250e230e,0x2e92e21e95a3df0e,0x2bdb1e28d21e91ea,0xc8d1ea342dfadb2b,0xe2961df1e2d1f8c8,0xb1ea1e2442df22a2,0x16c2021ea2b8c2bd,0x6c0e3bbc10072121,0x1c1ccb4b4b011011,0x4b0b0b6b6b0990cb,0x774db2b2b732234b,0xb0b4b0b4b8b448b4,0x1e70b0b776cbc9b9,0x324b6b4b6b77cccc,0xc0e25b212123b24b,0xb322325b292cb21,0x3438c3db32b32373,0x4fbc0e239b9b8b34,0x5231e23329b9b230,0xdb2db24d2dfdbdb2,0x15b11db0e3bdb155,0x95b5dbdb54b4b5b1,0xb0b72b2b6b6b5b9,0xb352df3db0e2db37,0xb8b448b48c8c44b4,0xb4c4cdb4c2b4b2b4,0xb03fdbdba42dfdbd,0x52df2024b6b4b6bd,0x4b24b2603df4b2,0xc0114b0e3b052df1,0x2dfcd4b4b0070e16,0xe42df0990cd9cffe,0xb4b2b4b322371e4b,0xb4b0e44b4b44b74d,0x9b0e4b0b4bc42df4,0xe74b4b74b4b152df,0x1dff42df77d42df1,0xc320e4be42df77a6,0xcc0e25b212123b2b,0x30b322325b292cc2,0xdb33162df2b33237,0xb4b343438c3b42df,0xb9b234bcc30e29b4,0xe23b4b2331e23329,0x2cc0e25b211e24b0,0xb4b224b25b292cc,0xc4db4b2b4b1e274b,0xb226c4b4b44344b8,0x6c6c26c0e4bccdb4,0xdb2124b1e2d0fcc2,0xe14b24b2713df4b,0x5b115b114b0e3bdb,0x5b995b5dbdb54b4b,0xe24b374b0b1e4bdb,0x8c4db4b942df34b0,0xb4b2b4b4b444b44b,0xd0fdbdb6c6cdb6c4,0x4b24b3e20e4bdbdb,0x21c0e2b13df26c21,0xdf226b2f5f2ab2cb,0x14fbcdbdb22bc052,0xbdb1e270b0b78b8b,0x3448b48c8c4db2b2,0xc248f552df2452df,0x32126b24b1e2f5fc,0xf2d13df0e20212ad,0x2334bbc332027209,0x4373db32b3232232,0x323237732e28b343,0x2452df2322332232,0xc20b1210b27ad76c,0xb73771e372724c24,0x74c6c652df6c70b0,0x2df730e20b770b1e,0x4347347374377336,0xb770b770b70b70b,0xb770b0b770b1e72e,0xe210b25b2b13df20,0x202724c24c3e20b0,0xb220b774b0b4b0b,0x70b40b2b2b72e272,0x1e0b71e20b8b4434,0xb1e279b28b8b99f7,0x3df7db2021cbcb10,0x70e1db0e0727208,0x7db07705dbdb5770,0xe2732b2b74bbc4b,0xb47740b0b842df37,0x70b2b2b0b778b448,0xb0b0e7db77dbdb7,0x416c0d60d552df16,0x400b1610b0602e40,0xacf6853df4cec60e,0xdf74e4752df4ec4c,0xb669b794f0b0bd42,0xf3e44c6c852df6c9,0x70b70b76677de431,0xf9b952df69b1e40b,0xb26e4752df46b61d,0x2b0f329b21b2cc26,0xb332fb2eb2522b0e,0x9b9b2332b2b334b2,0xb343432b322b0f23,0xc2cb231e23230e28,0x2e2b0f2b24c27c2c,0xb4b3c2fb2eb1e22b,0xc24c0b2b2b7db4b2,0xb422b0f22b2e24c4,0xf22b0e28b44348c2,0x137e28b8b3c1e2a0,0xe42df4e2993df2e2,0x2bdb1e21e36b1b1b,0x321e34b1f6b46b2b,0x52df41b2b1bdb1e2,0x5e32324a5fb5f1b7,0x4db2b41e232231e2,0xb5e24c24c2cc21c2,0xc23d21e3df252b22,0x4cdb4b2b4b993df3,0xb0e24c4c0b2b2b72,0xc1e23d2b0f2b3e22,0x48b48c2b48b8b223,0x4b5b112b13b3b134,0x3b3b2b22b258854b,0x92bf83df2b2b23b2,0x4bbc152df6b2b5b9,0xf63fbc2bdb2b4b2b,0x2df0b2b2b72b652d,0x2b462df2b2b17f85,0xb4b2b2b82f23232b,0xf8b2b48c2b40e4b2,0x92ab28b442b4062d,0xeb21e3df0e2725d2,0xb8c68c44204243e2,0x1df2670b68c42764,0x68c445e2442e24c6,0x3bbc132e42268c2b,0x1ccb44011011cc0e,0xaa8c25b20aa0cb1c,0x5dbc46b5b5bcc2a2,0x72e44b44ccbcbccc,0xb70ba52df8c78c47,0xf8c344cccc94f8c0,0xb0e46b28c232d52d,0xab91e44b42b8c2bd,0x58854402b0c09ab,0x2b2a2aa2b22b20aa,0x4b2b4b42b393df2b,0xb0b2b2b78c42b7bc,0x232e52df2b3442b2,0x42b1e42b2e42b22b,0x10f3e255e25ce21e,0xf2bdbcc4c4cf42df,0x1e2a42dfdb2b462d,0xb3c5c5c3c653fcc6,0x2df61e272db2b2bd,0xc5c3c62bf27f4c95,0xdb6db2b62b0f23c5,0xe24210f2bdb2b10f,0xb30f18b3c65c6247,0xb10b08b130f3b8b3,0x53328b22b3300b18,0xa8ba572df08b3e52,0xb0b372df0e30a0f,0xfa0f1e532b2b330f,0xe0f30f8b30fc1f30,0xdfa0f1e532b2b38b,0xb101df001df0b472,0x672df538b0b0b8b0,0x32b332b32b30e535,0x8be0fe0f8b7e58b3,0x1bb09e101e10bb11,0xbbb0bb0bb0bb0bb0,0x1010101010bbbb0b,0x61df872df772df10,0x5e101105e4a12dfe,0x101010102e100e10,0xf972df1010010010,0xb0b12dff61dfa72d,0x1e40bbbb01e40bbb,0x10e33b0e3bb0bb0,0x2e3df0e32e033230,0x20e30033a30050e3,0xb5b1e301b1b010e3,0x76b5b05b6b06b5b6,0xd01b01b03003006b,0x1e31b01b00ad00a,0xad08d8d0ad2e3033,0x1b0d611b7070ad77,0x600bb082dfbb160d,0x53df6ec1b2e011b1,0xebb05e4ec6f9f1b9,0x60df1b1bd72df001,0xbe72df5b1b661b09,0x60dfbb01e4c72df5,0xb0bb00082dfbb009,0xbbbb0bbbb0bb0b,0xb40401b01b01b006,0x46071df1bf72df61,0x3230010e33b0e35e,0x50e33e3df0e32e03,0x340e310303323300,0x6b5b1e301b1b040e,0x3001e40bbbb06b5b,0xdf00bb01b01b0300,0x3182df3340400960,0xbb01e30300e3000e,0xb0e3bb0bb01e40bb,0xe32e033230010e33,0xe30033a30010e320,0x1b1b0f73df0e340,0x6b01e50e3282df33,0x3003006b76b5b05b,0xb0080f0080f05050,0x30338d3052e31b01,0x701e50550842df2e,0x15bec7c0dec15b70,0x10c10c00bbecbb,0xcec7cc43dfecec7c,0xebb05e40e0023dfe,0x70df5b5b882df001,0x782df5b982df5b01,0x4dbb01e47c5bec5b,0xbb00ecbb00bb0bb0,0xc00c0bbbb0bbbb0,0xec7c40400c000c00,0xbb9e4ec7ceca82df,0x1ebb05e40440bb4,0x70df5b5b692df0,0x5b292df5b892df5b,0xfbb0492df5b992df,0xbb0bb0bb0bb0070d,0x92df0c00c00c00c0,0xc12df171dfa92df7,0xbb4bb05e404401e4,0xc92df5b05b5b0bb0,0x5bd92df5b392df5b,0xc00c00bbbb0592df,0x70df00bb00c00c00,0x71dfe92dfb92df00,0xbbb00bbbb0d12df2,0x173b8b3b718b0b,0x28b2738b0018b10b,0xa8ba70012e51537,0x5b2a2df5b00b0b3e,0x8b0e78b07701e57b,0x50500b00b00a2df,0x1e58b000b0e07007,0x8b0e71a2df8b0770,0xb178b07703e50550,0x230e02dc009f16b6,0x6b05b5b01e73e032,0x75e009f0e030e06b,0xb770070e33e03070,0x10b20173b8b3b718,0x8b3328b27330018b,0x8ba700570af8b775,0xb5a2df300b0b3e0a,0x7703c5b7a2df5b35,0xb04a2df8b0e78b0,0xe0700700b00b030,0x3c38a2df38b000b,0x8b07708b33733037,0x8b07708b0e76a2df,0x12b1030cd6b1b1b7,0x2b2b53220e3102b0,0xb6b9d6bfb6beb6b5,0x3b6b3b11b6b1b6b7,0x9ccb6b1b1b3b16b1,0x6b9c9d10106b9b6b,0xf4b4b6b0990cb0e,0xb4b1b1b6b6bcb6b3,0xe3106b016b10304,0x46b743c6b6c6b322,0xb11b4b1b4b8b448b,0xb1b1b3b1b3b13b11,0x6b10106b0b6b76c6,0xcb6b1c6b4b4b0e7,0xb6b76b6bbd76b099,0xb4b0b0b30f76b4b4,0x701cb10507b7db74,0x48b477457cb51510,0x1cb9b0b4b0b4b8b4,0xcbcb3b1cb13bcb3b,0xc6b1e710100b0b77,0x9904b4bcbcccb6bc,0xe1ccb4b4b1e7cb0,0x2101c058853223dc,0x1c61c2c611c12202,0x1cccdc0e1c2c1c5c,0xb11c16b1c20f1c6b,0x1c2c1c2c3b1c3b13,0xcb6bcb6bdcdc1010,0x901ccc6b6bccbd0e,0x7e13b11c4b4bbd09,0x3b01e3b8f2df3b3b,0x22e13f2df2e3b00e,0xa2df901fe194e121,0x2df1bca2df1b6e1b,0x1e99b1b4b1b1e9e1,0x31cb1e99b4b4b9b,0x5b35b3383df5bcb0,0xbcb511005b1e10e0,0xe13c77cb05b5b05c,0xf25b315b15b11cb4,0xb995b11335b22b2d,0xe15b117b4b4b5b5,0x3df5bab003169bcb,0xab1e10e0ab3ab348,0xbfbaba53dfab1100,0x4ab00abaa9aa9001,0xe193e13bab11f5f4,0x223191e10d91e160,0xb5b5b11cb5b1c5b3,0xe1392df7b5b4bbc4,0x5b995b5b991b1990,0xf0d01b10d195b95b,0x4e10105b0d1b233d,0xdec1b0e1203df00d,0x1bec0d0d1bb53df0,0x1913df9b41b49b0d,0xd5e1ba2df3e10d1,0x1b5bda2df1b199e1,0x5b782df5bea2df5b,0x292df9b5b0b2df6c,0x12df1bfa2df1b9e1,0xb6c6c9b9b1b9b1bf,0x5b3ad5b7b00317b9,0xb11005b1e10e05b3,0x5b5b03c7bc73df7,0x15b117b4e18b448b,0xbcb5b1c5b322314b,0x5b09614b3e15b995,0xe3df5bab003990ab,0x5abcb500ab3ab35,0xb93c44ab00ab0ea9,0xb1913bab3b19969a,0x232395b15b15b993,0xe97b4b4b5b95b99,0xb0b7cb7bf5fcb5b,0xe3df7b7b3534b4b7,0xdfcb7b0e57b37b37,0xb47b8c4557b7bec3,0xba13df8b7b0e47b8,0xb13b17b4b7b4bcb9,0xe9bcb15b15b9ccb3,0x95b4b4b7b7b23230,0xb4bcb9ccb7b7b5b9,0x23303df3dc3227b4,0x3813df2350e380e3,0xca2dfbd35c36340f,0xc3b2216b6b0e231c,0xfa2df1225b3273f1,0x7b23231e232201df,0x9624b27b2925b7b,0xab8e3dfab990ab0b,0xb3ab38c5bab003fb,0x448b00ab0ea90e0a,0x3bab3b19969ab98b,0x95b15b15b993b191,0xe94b5bcb1c5b2323,0x130310e320e394b2,0x50e39e3df3e300e3,0xb0e320e300e3a303,0x4e193e1311e33e13,0x7b1e9bcae3be11e3,0xe320e31e97b4b4b,0x3df0e32e03313001,0xe30033230050e3ae,0x11e300110040e340,0x301e1011bb101e13,0x1010010010101030,0xbbb01e30033001e3,0x320e3bb0bb01e40b,0x323e300e3130310e,0x340e300e3a30350e,0x1311e31e1613df0e,0x352e3be10e31339e,0x1e95e5942df6e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w25,w1,w32,w2,w0,w3,w5,w4],[w25,w1,w6,w2,w0,w3,w5,w4],[w25,w1,w6,w2,w0,w3,w4],[w25,w1,w42,w2,w0,w3,w5,w4],[w25,w1,w2,w37,w0,w3,w5,w4],[w25,w1,w2,w12,w0,w3,w5,w4],[w25,w1,w2,w0,w3,w43,w5,w4],[w25,w1,w2,w0,w7,w5,w4],[w81,w1,w2,w0,w3,w7,w5,w4],[w107,w1,w2,w18,w0,w3,w5,w4],[w107,w1,w2,w0,w3,w7,w5,w4],[w31,w8,w2,w0,w3,w5,w4],[w31,w1,w32,w2,w0,w3,w5,w4],[w31,w1,w65,w2,w0,w3,w5,w4],[w31,w1,w6,w2,w0,w3,w4],[w31,w1,w2,w18,w0,w3,w5,w4],[w31,w1,w2,w0,w3,w7,w5,w4],[w217,w1,w2,w0,w3,w5,w4],[w165,w1,w2,w0,w5,w4],[w346,w1,w2,w0,w3,w5,w4],[w166,w1,w2,w0,w3,w5,w4],[w48,w1,w2,w0,w3,w5],[w48,w1,w2,w0,w3,w5,w4],[w8,w1,w6,w0,w3,w4],[w8,w1,w2,w18,w0,w3,w5,w4],[w8,w1,w2,w12,w0,w3,w5,w4],[w8,w1,w2,w0,w22,w3,w5,w4],[w8,w1,w2,w0,w3,w7,w5,w4],[w8,w2,w0,w3,w13,w5,w4],[w137,w1,w2,w0,w3,w5,w4],[w224,w1,w2,w0,w3,w5,w4],[w108,w1,w2,w0,w3,w5,w4],[w52,w1,w2,w0,w22,w3,w5,w4],[w52,w1,w2,w0,w3,w7,w5,w4],[w52,w2,w0,w23,w3,w5,w4],[w354,w1,w2,w0,w3,w5,w4],[w168,w2,w0,w3,w5,w4],[w82,w1,w2,w0,w3,w5,w4],[w138,w1,w2,w12,w0,w3,w5,w4],[w227,w1,w2,w0,w3,w7,w5,w4],[w110,w1,w2,w18,w0,w3,w5,w4],[w110,w1,w2,w0,w3,w7,w5,w4],[w93,w1,w2,w18,w0,w3,w5,w4],[w93,w1,w2,w0,w3,w7,w5,w4],[w1,w111,w2,w0,w3,w5,w4],[w1,w95,w2,w0,w3,w5,w4],[w1,w370,w2,w0,w3,w5,w4],[w1,w32,w2,w12,w3,w5,w4],[w1,w32,w2,w0,w23,w3,w5,w4],[w1,w32,w2,w0,w22,w3,w5,w4],[w1,w32,w2,w0,w3,w13,w5,w4],[w1,w32,w2,w0,w3,w75,w5,w4],[w1,w32,w2,w0,w3,w7,w5,w4],[w1,w112,w2,w0,w3,w5,w4],[w1,w171,w2,w0,w3,w5,w4],[w1,w139,w2,w0,w3,w5,w4],[w1,w113,w2,w0,w3,w5,w4],[w1,w65,w2,w12,w0,w3,w5,w4],[w1,w65,w2,w0,w23,w3,w5,w4],[w1,w83,w2,w0,w3,w5,w4],[w1,w172,w2,w0,w3,w5,w4],[w1,w140,w2,w0,w3,w5,w4],[w1,w114,w2,w0,w3,w5,w4],[w1,w57,w2,w0,w3,w7,w5,w4],[w1,w57,w2,w0,w3,w5,w4],[w1,w6,w2,w26,w0,w3,w4],[w1,w6,w2,w18,w0,w3,w5,w4],[w1,w6,w2,w18,w0,w3,w4],[w1,w6,w2,w12,w0,w3,w4],[w1,w6,w2,w0,w23,w3,w5,w4],[w1,w6,w2,w0,w23,w3,w4],[w1,w6,w2,w0,w27,w3,w4],[w1,w6,w2,w0,w22,w3,w4],[w1,w6,w2,w0,w3,w13,w5,w4],[w1,w6,w2,w0,w3,w13,w4],[w1,w6,w2,w0,w3,w28,w4],[w1,w6,w2,w0,w3,w7,w5,w4],[w1,w6,w2,w0,w3,w7,w4],[w1,w6,w2,w0,w3,w29,w4],[w1,w6,w2,w0,w3,w44,w4],[w1,w6,w2,w0,w3,w59,w4],[w1,w6,w2,w0,w3,w24],[w1,w378,w2,w0,w3,w5,w4],[w1,w380,w2,w0,w3,w5,w4],[w1,w20,w2,w0,w3,w5,w4],[w1,w20,w0,w3,w5,w4],[w1,w173,w2,w0,w3,w5,w4],[w1,w174,w2,w0,w3,w5,w4],[w1,w42,w2,w18,w0,w3,w5,w4],[w1,w42,w2,w0,w23,w3,w5,w4],[w1,w42,w2,w0,w3,w13,w5,w4],[w1,w42,w2,w0,w3,w7,w5,w4],[w1,w2,w18,w0,w23,w3,w5,w4],[w1,w2,w18,w0,w3,w43,w5,w4],[w1,w2,w18,w0,w3,w5,w29,w4],[w1,w2,w18,w0,w3,w5,w44,w4],[w1,w2,w18,w0,w7,w5,w4],[w1,w2,w49,w0,w3,w5,w4],[w1,w2,w175,w0,w3,w5,w4],[w1,w2,w176,w0,w3,w5,w4],[w1,w2,w234,w0,w3,w5,w4],[w1,w2,w30,w0,w3,w5,w4],[w1,w2,w37,w0,w23,w3,w5,w4],[w1,w2,w37,w0,w3,w13,w5,w4],[w1,w2,w37,w0,w3,w7,w5,w4],[w1,w2,w37,w0,w3,w44,w4],[w1,w2,w178,w0,w3,w5,w4],[w1,w2,w141,w0,w3,w5,w4],[w1,w2,w142,w0,w3,w5,w4],[w1,w2,w235,w0,w3,w5,w4],[w1,w2,w143,w0,w3,w5,w4],[w1,w2,w12,w0,w99,w3,w5,w4],[w1,w2,w12,w0,w23,w3,w5,w4],[w1,w2,w12,w0,w3,w13,w5,w4],[w1,w2,w12,w0,w3,w40,w5,w4],[w1,w2,w12,w0,w3,w7,w5,w4],[w1,w2,w12,w0,w3,w5,w29,w4],[w1,w2,w12,w0,w3,w5,w128,w4],[w1,w2,w12,w0,w3,w5,w44,w4],[w1,w2,w12,w0,w3,w5,w59,w4],[w1,w2,w12,w3,w7,w5,w4],[w1,w2,w0,w180,w3,w5,w4],[w1,w2,w0,w144,w3,w5,w4],[w1,w2,w0,w145,w3,w5,w4],[w1,w2,w0,w238,w3,w5,w4],[w1,w2,w0,w123,w3,w5,w4],[w1,w2,w0,w181,w3,w5,w4],[w1,w2,w0,w16,w3,w5],[w1,w2,w0,w16,w3,w5,w4],[w1,w2,w0,w58,w3,w5,w4],[w1,w2,w0,w146,w3,w5,w4],[w1,w2,w0,w115,w3,w5,w4],[w1,w2,w0,w241,w3,w5,w4],[w1,w2,w0,w416,w3,w5,w4],[w1,w2,w0,w242,w3,w5,w4],[w1,w2,w0,w243,w3,w5,w4],[w1,w2,w0,w428,w3,w5,w4],[w1,w2,w0,w147,w3,w5,w4],[w1,w2,w0,w429,w3,w5,w4],[w1,w2,w0,w23,w74,w3,w5,w4],[w1,w2,w0,w23,w22,w3,w5,w4],[w1,w2,w0,w23,w3,w43,w5,w4],[w1,w2,w0,w124,w3,w5,w4],[w1,w2,w0,w27,w3,w5,w4],[w1,w2,w0,w435,w3,w5,w4],[w1,w2,w0,w22,w3,w5,w29,w4],[w1,w2,w0,w22,w3,w5,w44,w4],[w1,w2,w0,w22,w7,w5,w4],[w1,w2,w0,w3,w86,w5,w4],[w1,w2,w0,w3,w151,w5,w4],[w1,w2,w0,w3,w125,w5,w4],[w1,w2,w0,w3,w448,w5,w4],[w1,w2,w0,w3,w126,w5,w4],[w1,w2,w0,w3,w245,w5,w4],[w1,w2,w0,w3,w62,w5,w4],[w1,w2,w0,w3,w63,w5,w4],[w1,w2,w0,w3,w152,w5,w4],[w1,w2,w0,w3,w36,w5,w4],[w1,w2,w0,w3,w246,w5,w4],[w1,w2,w0,w3,w465,w5,w4],[w1,w2,w0,w3,w153,w5,w4],[w1,w2,w0,w3,w66,w5,w4],[w1,w2,w0,w3,w186,w5,w4],[w1,w2,w0,w3,w47,w5,w4],[w1,w2,w0,w3,w154,w5,w4],[w1,w2,w0,w3,w13,w7,w5,w4],[w1,w2,w0,w3,w13,w43,w5,w4],[w1,w2,w0,w3,w75,w5,w4],[w1,w2,w0,w3,w28,w5,w4],[w1,w2,w0,w3,w480,w5,w4],[w1,w2,w0,w3,w117,w7,w5,w4],[w1,w2,w0,w3,w255,w5,w4],[w1,w2,w0,w3,w127,w5,w4],[w1,w2,w0,w3,w53,w7,w5,w4],[w1,w2,w0,w3,w53,w5,w4],[w1,w2,w0,w3,w101,w5,w4],[w1,w2,w0,w3,w40,w5,w4],[w1,w2,w0,w3,w7,w43,w5,w4],[w1,w2,w0,w3,w7,w5,w29,w4],[w1,w2,w0,w3,w7,w5,w59,w4],[w1,w2,w0,w3,w7,w5,w4],[w1,w2,w0,w3,w5,w257,w4],[w1,w2,w0,w3,w5,w488,w4],[w1,w2,w0,w3,w5,w155,w4],[w1,w2,w0,w3,w5,w258,w4],[w1,w2,w0,w3,w5,w490,w4],[w1,w2,w0,w3,w5,w260,w4],[w1,w2,w0,w3,w5,w493,w4],[w1,w2,w0,w3,w5,w261,w4],[w1,w2,w0,w3,w5,w494,w4],[w1,w2,w0,w66,w5,w4],[w1,w2,w0,w13,w7,w5,w4],[w121,w2,w0,w3,w5,w4],[w6,w2,w26,w0,w3,w4],[w2,w26,w0,w3,w5,w4],[w2,w0,w3,w249,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 892) (nx := stop_x_7) (decHints stop_P 14417 [0x5283df6b6b00516b,0x3006b1e10e06b56b,0x6b76b06b5b011322,0xb50e16b116b2e17b,0x6b556b6bfb2df1c6,0x6b113c4b4b6b5b99,0xb0051ab4c0e6b0e1,0xe0ab5ab5583df5ba,0x3df66ab00ab1e10,0xabaa9aa900ab11a,0xe13bab1103f44ab0,0x6b5bdb6b193e1ab4,0xbc4b5b5b1155b1c5,0x990e1592df3c5b4b,0x5b5b995bfbbb2df1,0xab1ec195b95b5b99,0x105becab333dffb0,0xecabff2df0ec4e10,0x3dfececabd43dfec,0xc4ab46cecab0e1b0,0x1ecde10d11213df4,0x2df5b9b2df5b195e,0xdf6c5b7c5bfb5bc7,0xc9e1492df4c5bab2,0x4cec7ceccb2dfec7,0xbc4c7c6c7c4c6c6c,0x5b55b5ad5bbc0051,0x73df7b005b1e10e0,0x48b05b5b0117bbcb,0xb6b14b11bc2e18b4,0xb995b55b1c56b5bd,0xab3cdb2df14b3e15,0xdf6bab00501b1b09,0x9322300ab5ab5cb3,0x7b44ab00ab0ea909,0x5b16b99ab93b13b1,0x1c2df1c6b50e95b1,0xc4b4b6b96b556b6b,0xb03f6b6b0e96b6b3,0xf6b6b33571b1b0e6,0x26b0e36b56b5eb3d,0xc44b4b336b2e93df,0xf8b6b0e46b8b46b8,0x4b6b4b3b13b1313d,0x4b0e4c6b15b16b3c,0x6b6b2c2df1c6b54b,0x3c6bdb6b5b996b55,0x4b6b03f0e6beb2df,0xab0b09ab3cbc6b4b,0x5bab005997b66ab0,0xb0ea90e0ab5ab58c,0xb199ab98b448b00a,0x2df95b15b15b3b13,0x51c55b6bdb6bfb3c,0x520f5594b2e94b5b,0xe5113df5530e532e,0x2e6b2c6b2c413df6,0x2c6b2c6b1db6b11c,0xdbdb6b6b2c6b2c6b,0x2df2cdbdb8b2df6b,0xc3bf70f2ccb2dfbb,0xb0e52cbd2cdb2df2,0xdbeb2df6bdb6bdb6,0xdb0c2dfa42dfdb6b,0x2dfdbbddbbddb70f,0xcdc1c2270fbdbd3c,0x6b8556b1e2ef2df1,0x1c61c40f6121c533,0xb221c4c2dfbd1c5c,0xf1c3e21c6b820f86,0xf2c225c2df5c1c26,0xd1e2cb2501df6c2d,0xb27c2df1ccc26b2b,0x1b1b0e6b2bc2bd2a,0x3902b092b903013f,0xbfb6b52b2b53220e,0x3b16b13f7b6be0f6,0xcfb1010fb0e6b3b1,0xf446b0aa0666b6b9,0xf6dc61c666bcb630,0x2290605885322370,0xffc65c0e6969220,0xc663b13b16b6b1c7,0x1e6cb670f6101061,0xa6a0061ccc66b6fc,0xe3b4e13b1644fc0a,0x3b01e3b4b3b3b4b2,0x9be1443e19de100e,0xbac2df9b8e19c2df,0xe4b1e91e4b1e94c9,0xb6b4b003b16b1e91,0xb1e10e04b3b6b3b4,0x6c6b6c6b3223006,0xb116b116b5e106b7,0x4994cb6b1c6b0e16,0x4a2df8b6b0e46b8b,0x3b170b6b2e16b11,0xe04b3b73b4b74b0,0xb56ccbdbcb0071e1,0x171175e107705cbc,0x4994116b7cc6b171,0x110a2df8b70e478b,0x2e4041410b0b2e17,0xabcf2df06c4e1010,0xab6c9b0dab6c9b0d,0xe16c6c0dab6c6cec,0xe14de19c2df3e142,0xbc2df9bbe1be4141,0xb1b1b0e6b5e44c9b,0xb2b3b4b2b4b333b9,0xb52b2b53220e34b3,0x16b9b7b6bfb6beb6,0xb7b0e6b9c6b3b13b,0xcb0e6b7b0e9b1716,0x6bcb6b8b448b4994,0x3df2df1cdc0e1c6b,0xb520f86b8556b322,0xc4b223b224b3b1c3,0xdf2c1c61c40f64b1,0xc3b13b16b6b1cac2,0xdf17175c0e1c83f1,0x6bcb6b2c2c4bfbc2,0x7b7b6b6b3c3c0ecb,0xe106e18b448b4994,0xe534b24b24b34b02,0xe51bfe109a9a9095,0x51e4bfc2df4b1e91,0x15e535535e13e97e,0x7e131135e131131e,0x1e9b42df34b39393,0xb24b3302e104e121,0x4b1af0e4b54b3324,0x33e10e309a9a9095,0xe131136e193e1311,0x34b3393933c3cc3d,0xe31e91e4b1e94b3,0xe32e033230010e32,0x33a30050e3be3df0,0x10503df0e340e300,0xe101101e1311e301,0x1001010103003001,0xe37d2df3310100,0x4b7b09901e300330,0xf01101e190907b4b,0x2df4b702df4b6d2d,0x9904b951df4b8d,0x10101001105e1011,0x2dfbd2df01001010,0x990022df371dfed,0x4b001e1005e10990,0xe4b54b34b24b24b3,0x3e0a9a90054bccf0,0x105e101105e1011,0x110e01001010101,0x903c7bfd2df7b110,0x2df2e4bcd2df4b09,0xe4bdd2df4b0990c4,0xe199009900ec1df2,0x1010010f23df000,0x4f2df10110110101,0x2df11ba2df2e1011,0x2e2df09c2df5e15f,0x2df04e2df0d72df0,0x692df706e2df7088,0x2df98f5e2df0e2df,0xdfd42df771e2df12,0x6b1b1bfc1df773e2,0xb0fb3df2b9d0306b,0x52b2b53220e3cd02,0xfe0f9d7bfbebebfb,0xb6bbd2df7b9d9de0,0x1cd13bcd3b16b1b1,0xb13f9dcdcd1b1b3b,0xe2df13f9d10109b9,0x9901dcd2dcd9d9d0,0xe2df372df4b4bcd0,0x306b4b1b1b0ecd7,0x4b01c3df793df4b,0xba93df4b3220e34b,0xb0e44b4b44b743c4,0x4b1b1b4bcd2df4b4,0xb1b3b1b3b13b11b1,0x4b4b74b4b7f2df1,0xb4b771e2df1e7101,0x990cd88f2f2dfcd4,0x1df9e2df4be42df0,0xf4be42df0e4b7757,0xb4bdb4b70e4b0d1d,0x4b0de3df5c4b0507,0x44b7454b5c0e54b0,0xdd2df4b4b0e44b4b,0xbcd3b19b0e4b0b4b,0x4b74b4bcd3b14b13,0x773e2df1e710104b,0xdfcde91df1f2dfcd,0xbcd09904b4bcdde2,0xc1cdcdccd0e4b774,0x57d2df32c0e22c31,0x2c0552c8704df82c,0xf9d2df2c220222c0,0xc2c2c62c40f6ad2d,0x2dffd2df2c5c10f5,0xa2df2c1cdcdc1ced,0xc2cbf2dfaf2df2cc,0xb4c2df3b13b12c12,0x10ac2df2c70f2c3,0xfdcdc5e2df70fdc1,0xfcd1dcda8fcd7e2d,0xdfa8f2df42df9e2d,0xf2df09901d1dfde2,0x3b1159e19cf4b4b0,0xe15f2df907fe1911,0xb8fbf2dfaf2dfcd6,0x3b6f2df3b222dfcd,0xdf4b4b7f2df1e91e,0xf4b4bcd1e90e1152,0xdf3b00e3b03b2d1d,0xe010e01e91e3b9f2,0x3df0e0302023e010,0x111e019e050e0ee,0xe01e11e05e10e010,0xe0cf2df0e012e012,0xe04c9bdf2df9b119,0x14e01e4b1e01e4b1,0x10e0302023e010e0,0x10070e048e010e0,0x1e11e00e153e10e,0xff2df0e012e012e,0x51e01e71e01e517e,0x2023e0102014e01e,0xe050e0fe3df0e030,0x31130e010070e048,0x2e032e01e11e01e1,0xdf317e0203df0e01,0x73731e0322df3303,0xb0b0e4b1e01e71e0,0x3df7b4b3537b4b74,0xf5c4b0e54b34b31f,0x44b8c4554b4bfc3d,0x4b7b4b9b4b4b444b,0xb15b4bcc3b13b14b,0x4b7b7b23231e9b15,0xfcc4b7b5b995b4b,0x3cc3cc3227b0e4bd,0xf235533904df8332,0xccc35c363cc35d2d,0x3b2216b6b30e2cc2,0x3322c2c1225b2ccc,0x2925b7b7b23231e2,0xf2322321e324b27b,0xe11e212e2be30d2d,0xb7b1e92e2905fe2b,0x20e340e31e92b4b4,0x2f3df4e300e31303,0xe3a303551e3a04df,0x3b4b3b10e320e300,0xb4b5e3b0e33b331e,0x6c1b6c1b6c1e32e3,0x4b1b4b1b6cab1b6c,0xd0fababcc4bae31b,0x102e122101105e4b,0x10101012201e101,0x1df2803df1010010,0xbbb024242bb20297,0x3b0e3bb0bb01e40b,0x24e300e3130320e3,0xe300e3a303111e3,0xb331e3b3d2df0e34,0xe51e35e3b1e50e33,0xfab1bb03dfa03df1,0x54e31b9b1b7b1b5b,0xab7b5e5352df6e35,0x33171b1b0e4babbc,0x34b14b17c3df3c4b,0xb334b2f93df24b0e,0xe44b4b44b8c46b4,0xb3b13b1fc2df4b4b,0xe6c15b15b4b4b3c4,0xb995b51c1c54b4b1,0xbd0fd0f3c3c4bdb5,0xc1c2c223c4bdb0e4,0x3904df81c51e21cd,0xc62c1c63b21c551c,0x81c221c2c1c5c1c2,0xc1c1c3e21c8d03df,0xc22c2c1225b5c1c2,0x5b1ccc21c2bd1e21,0xbfbebfb24b2bd292,0xb0ab2bab0309c1b1,0x52b2b53220e3ab02,0x9c9d7bfb9c7b6b6b,0x106bfbfb6b3b13b1,0xaa066acfb9cfb10,0x2c66fbfb6a0f44fb,0x4df86532232c6dc6,0x62202260605568b0,0x11e2cfc65c0e6ab6,0xc610100e61c3b13b,0xcfc6ac6fc1e6fb62,0x7b9d7b644fc0aa0f,0x1bc2b7b3319b1b1b,0x2b2b53220e37b12b,0xb9b6b6bfb7beb7b5,0x7b6b9d13f3b13b19,0xe7b9b9b17176b7b,0x3c7b8b448b49943c,0x2cdcdc2c5c5c7b7b,0x2c8d04df82c53223,0xdbc22122bc12c155,0xe2c1c1c62cbd6bcb,0xc5c1c2cbd3b13b11,0xb3c7b2c2c17171c5,0x48b49941e7b2e3c7,0x57e3b10e3b13b8b4,0xb18b10b08b7e3b1e,0x1537b28b27b38b00,0xbca8baab08b12e5,0x3f1e50b9b0b7b0e5,0xb801dfabab213df0,0x413df558b4b4b8b0,0xdf8b03fabab7b0e5,0x8b7e58bbc4b4b313,0x3b10e3b13b8b4b4b,0xb3b31e3b3f2df3b2,0x8b4e3bb7f5e3b33,0x8b24b3300b18b10b,0xcdcf8bbcbc58b332,0xe30bca8baab08b5b,0x5f0b4c0b3c39b0b1,0xb901dfabab913dff,0x33c3bd38b4b4b8b0,0x3c8b334b33f5f3ab,0xb4ba13df8bbdabab,0xe08b4b4b8b8bbc4,0x5b6b5b1e33e0103b,0x32e08b76b8b1e06b,0x77e050e05f3df0e0,0xe01e31e01e300fe0,0x1b71e31e08b778b1,0x76b6c6b6c1e36b1b,0x37336b76b0b6b76b,0x345e32a3df3e311e,0x1b71b72e313e340e,0x1b0b1b0b1b771b77,0x1df0b0e70b2e77e3,0xe2331130b770b7d,0x3cb32b3123230e23,0x30e25a2df34b3639,0x209f2323220e1220,0x2727b25b202ca1df,0xb776b16b174bcb4b,0x704f3df7b70500b0,0x5770d3df5c70e570,0xdf8b70e478b47745,0xe710100b77b0b6a2,0x770b0b7b7b23231,0x16b6e17b3e77b077,0xdf86b50e12b16b6b,0x3b6b06b0556b8e04,0xb3a2df6b6b03b03b,0x7a2df4b4b6b5b996,0x36b6b0e101012b11,0xb6b011652df6b232,0xb05b5b06b76b7b05,0x3e030e06b16b16b6,0x307072e0509f009f,0x732320e30e023e0,0x32c1c31e71e0771e,0x38323226b2216b6b,0x35c36340f311f235,0xcdc122030e28a2df,0x207b7b23231e232d,0x103b0e02727b28d,0x1e02e5b225b05b3e,0x301e2000e20b770b,0x18e050e06f3df0e0,0xe094f3e01e2070e0,0x29b29b73e0a01df4,0x770b1e02720b2020,0xe05b1e0103b4e00b,0x21e41e02e5b225b0,0xe00c0e0301e2000e,0x2040e042e015e050,0x44e0bb3e00c0e01e,0x2b71df2e13df0e0,0x41e042424428d020,0xb05b3e0103b4e01e,0xe21e71e01e55b225,0x50e010e0301e2000,0x53e01e2070e048e0,0x25252e0b01df4e0,0xe072e51e02727202,0x122110e011e01014,0xe21e11e01e13b,0xe07f3df0e0301e2,0xe01e2070e048e05,0xe014e0223df3e01,0x20202c71df2323df,0xb4b1e01e71e02727,0x3077cb1cb16b4b6,0x70e37070ac3df3c7,0x741b1b33720a3df2,0x1a2df8b70e478b47,0x1e71b73c1b771010,0xc3c7db077053c3c5,0x1df0b3c70bdb2e73,0x5b312bcb1cb4e18d,0xb05b0282df35b0e2,0x1582dfcb5b220225,0x2a2df4b4b5b69961,0xcbcb52e12b0e1010,0xfcbcb773c05b5b05,0x5b3e0103b0e09d1d,0xe00b770b1e05e5b0,0xe010e040e0302023,0x1f0041f2e050e018,0xf9b77e0423df3e04,0xb770b1e04c9b523d,0x3b4e00b770b1e00,0xe01e41e05e5b3e01,0xe010e0a0e0302023,0xc3e040e042e015,0xdf623dfeb6e0bb3e,0x8d1e01e41e0ebd71,0x5b3e0103b4e03e40,0xe71e01e5b35b5b30,0x80f0e0302023e01,0x32e070e048e0102,0x1e0db3db3ae080f0,0x14e01e71e0773773,0x11e05e10e011e010,0xe010e0302023e01e,0x2e010070e048e010,0xe014e0723df3e01,0xe0cde71df823dfcd,0xc2c1e01e71e01e71,0xb8b2dfd23df1c2c1,0xc53853e25c2df225,0x923df640f40f612d,0x3e28822f92df5c5c,0xf1e209f25c5c0edc,0xdfb23df25af2a23d,0x272c23df28d20cd1,0x5b225b3e0103b0e0,0x1e2000e21e71e02e,0x48e010e0dc0e030,0x78e0dc0e01e2070e,0x7202025af209f0e0,0x12e03e71e072727,0x2e14f2df010e01e1,0xe10d0e12e0f60df,0x40e10d0e10d0e10d,0xbb0bb01e1bb040e1,0xbbbb0bbbb0bb0bb0,0x1e10011f23df5b00,0x5b5b101010101010,0x5b5b0dab5b5b0dab,0xf5e4ecab5b5b0dab,0xdf181df533df433d,0x14dffb6bfb5e4422,0xf13f6b972dffb9d8,0xd833dffbab1ab1e1,0xdf2bfb030ebfbfb9,0x53220e3fb02b08c3,0xe0ffb7b1b1b52b2b,0x10b92df7bfbfbe0f,0x1b37ffbe1ffb1b10,0x1baafb001b66acfb,0xfb6a0f44fb00fbaa,0x7cfb1b933df1b6fb,0xb9bfba0f9bfb7cfb,0x2df9d614df433dff,0xf1b1b0e2df9dfb77,0x1b1ec0dec11b9de1,0xc7c1b9d633df1bec,0x1f9b9da0f9b7cece,0x353dffb01b4d37fe,0xfb733df1bec1b0fb,0xfa0f9b7cfbfb7c1b,0x1b792df9bfba33d,0xb7c1e1b11b01b11b,0xc1b1b9b1b9b1b7c1,0x9bec1becec7c80fe,0x3dfec472df9b41b4,0x9b1bec7cec1becb3,0x73e49b7c4c9b9b1b,0x11b706f1b1b1e2df,0x1b0d1b16c0d243df,0x443df6c1b6c343df,0xe40431f3e44c6c,0xb106f11b01b00fe4,0xb11b312df212df01,0x41b71b71b71b1b71,0xf1b663df4cec1b4e,0xf1b4752df4ec4c67,0x281df1b643df543d,0x1df2e4752df3e44c,0x1e16166e13b611ed,0x6220226060322319,0x6611cb62b6482df6,0x60c92dfe5f66bc4b,0xb69960e1993e1010,0xa9aa90066da1df6f,0x966996644e5f006a,0x10d110dce10d1196,0xdf6060d602e6196e,0x6982df6053df6382,0x892dfe5f6153df6c,0x100e1223df0d02e1,0xdf6381df6633dfce,0xd0d6ec0d66c6343,0x6e43df0dec6ea1df,0x6c6cf43df0d646c4,0xe2df001ebb0fd1df,0xf665b0860df5b5b2,0xb2df160d615bda2d,0xb2df5b453df5b0d7,0xbb00860dfbb01e49,0x2dfbbbb082dfbb00,0xbb0bbbb0bb0bb008,0xc0016000c00600bb,0xf0e040400c00c010,0xf481dfe63df6733d,0x6ec253df1e46e81d,0x66b1df5b1dfa63df,0xb0b3e2df700fe4ec,0x9b6cf43df9b7daf0,0x7cec0b16c0dec10b,0x402e44d3e47c6cec,0xb00b0b70b7be400e,0xb770b7710b00b10,0x9b563df9bec0b1e4,0x3dfec9bec0bf91df,0x4e4ec5e4ec7c9b55,0xb2e193e13bab11ec,0x6b191e10d911ab1a,0xab0ab058856b2b2b,0x82dfab5b03b03b3b,0xf5b4bbc4b5b5b11c,0x3e1010ab0d92df82,0x3df722dfb63df199,0x5b115b995b6ab6d3,0xabaa9aa900ab5b99,0x195b95bab4482f00,0xecce15f2df3e10d1,0x453df5b192e1ec11,0x5bd53df5be72df5b,0xdf0d0ab0dab05bec,0x2f5bf53df6c5bb82,0x23df0d06e1992df8,0xfe53dfec5e100e17,0xd822dfec6afc63d,0xf0d0dab0dabe33df,0x2df6c6c443dfd32d,0xe1df6c6cec0e185,0xdab46c4abc53df0d,0xb5b4e2df001ebb00,0xdf5b053df5b0eaf5,0x5bfb5bd53df5bea2,0x40dfb15b0d063df1,0xbb0bb0eafbb01e,0xb0ecbbbbecbb00bb,0xc00c0bbbb0bbb,0x10c0010c000c000c,0xd63df163dffb4040,0xdffb922dffb681df,0x1dfa63df263dff33,0x1e4142dffbf9f35,0x2c914df61c69e40e,0x63dfdc70f6a72df6,0x63df6ab161bb2dfb,0xdf360e263dc662c7,0x5568314df865182,0x6f82df6622022606,0xe92dffc6610f5c1e,0xb6647f6dc6dc1010,0x863df66ac6fc5e6f,0xaa6aa6006fcfc6ec,0xf6fc6fc6644fc006,0x872df2c714df533d,0x662c1edc5e2dfdc6,0x63dfe53dfecfa2df,0xd612ccb2dfec2cc,0xf2cfc2c0d6c2df16,0x3df66dc47fdcbc2d,0xf163df6f72df66e6,0xf606a82dfec6d63d,0xffc6e82df606a63d,0x66dca92dffc6963d,0x1edc1dc061603edc,0x677fd8fecb33dfec,0x43df543dfecec6ec,0x80fd8f952df6fc66,0xafecfc553dfec77f,0x463df363df2e1dfc,0xe1bb110acf64fc46,0xd110d2e103e1001,0xb01bb042e10e00e1,0xbb00e1bb0bb0bb0b,0x10101010bbbb0bb,0x101e10011f23dfa0,0x81df763df833df10,0xe45b2ea5ba522df9,0xea4a1e45b2ea5ba1,0x901e9001ebb0aa40,0xbb01e49a10ea1a5e,0xebb0bb03bb0bb30a,0xc060bbbb0bbbb0a0,0x1a001a000c00c00,0x6a81df6933df404,0x2c1df2eaeca1e40e,0x1ebb0aa40ea4a1e4,0xa10ea1a5e901e900,0xb0bb0bb0abb01e49,0xbbb0abbbb5bb0bbb,0xc00c00c0bbbb0b,0xfb40401a001a000c,0x3dfafbb81df863df,0xe01e4342df2ea14,0x1ebb0aa40ea4a1e4,0xe80df5b5b6e2df00,0xb0b2df5b153df5b0,0x1e4ab2df5bf53df5,0xbb0bb0bb031fbb0,0xd0ad0ad0ad040ebb,0xf963dfa33df4040a,0xb0e09e4622dfc81d,0xe01e51e9093e0103,0x10e0302023e01e91,0xe047e010e0bb0e0,0x1e52e0a4e056e07,0xe01e50e05001e71e,0xe93993093e0103b4,0x302023e01e91e01,0x10e050e08f3df0e,0x32e070e042e021e,0x63630e070e0a8e,0xe01e71e063630e0a,0x9010013e010bb014,0xe00e13b113b2e100,0x2023e03b2e10012,0xe050e09f3df0e03,0x192df71e0448e01,0x10e010e010e010e,0x12e0a2e0f23df0e,0x1df073dff63df10e,0x1e01e71e0a22df09,0xb910913b3b2e01e7,0x3b913b3b13b3b13,0xf03b3b13b91011a1,0x573df0b72df0373d,0x100f23df0682df0,0xdf092df70773df70,0x2df191df673df173,0x2df77273df0aa0b2,0x1df77473df0aa0a5,0x3e0103b0e0a0a03e,0xe21e91e02e922909,0xaf3df0e0301e2000,0x70e047e010e050e0,0x873df2e0a9e01e20,0x27272a020027af2,0x93e0103b4e01e71e,0x2023e01e91e05e90,0x10e010e0bb0e030,0x7e0eaf3e070e047e,0xf973dffb0e070e0a,0xa1e01e71e0fb391d,0x16b9d6b7b1e01e70,0x2bad0309b7b7b1bc,0xb53220e3ad02b0ad,0x1b1bfb7beb7b52b2,0x1b7b7b1b9b9b1010,0x448b07b8c03c0e7b,0x17b4e17b7b3c7b8b,0x25b05b0322314b7b,0x2b2b5badbc5b2202,0x4b2e1010116996cb,0xb0bcfa1dfbc3c0e1,0x1bc6e18b448b05b5,0x6b2b2b6b14b15bbc,0xb03b3b5b05b05885,0x115b995badbc5b03,0xdfd73df14b2e1010,0x11e32df7bbc7bc22,0x1c2c8b448b05b5b0,0xc1db2dfd73df1c2c,0x588532235c5cbc1b,0xad22022ad0923df0,0xc640f40f6add82df,0xc5c5c0edc1010dcd,0x1e7b2e3c7b3c7bd,0x313b38b448b08c8c,0x3df2332b13230e23,0x3239c633df1b2232,0x34b3639322d02df2,0xfb22b2523231e22b,0xb9ab92e0f27b2eb2,0xb0b00b06b9d6b7ba,0x67b7b9b9b1b9b1b7,0x2b37b38c7b2b0036,0x448b007b0ea7b0e0,0x52b5232367bfb68b,0xe7bfb7b7bfb7b2b,0x16b13b6b3b113f6b,0x1e6bfb6bcb0e6b3b,0xeb833df10106b13f,0x6b1b173df6bf63df,0xaa0cb0e6be1f6b1b,0x6b2b3a3aa2b36b30,0xb6bcb6b30f446b5b,0xb6beb2b52b523236,0x29c39ab36be0f6b7,0xfeb933df302b06b2,0x3a00e231b22873d,0x23222b343272df23,0xf27b232b2251e232,0x336b1b1b7e2df2e0,0x2f6b65e2320e320f,0x1e36b970df6b7b6b,0xf1bb33df61e232e2,0x321b9b1b7b67bf58,0x72df6e3172df2322,0xb6970df69e235e26,0xb0e36b1b1b8e2df7,0xf6b2b2b30f3e3133,0xe0f6b7b6bc4f6ba0,0x870df3e30313036b,0x1bc33dfa0f1b2b1b,0x9b1b7b1b8bf111df,0x3a30321e3444e31b,0xdf0e350e320e300e,0xdf2ba0fe0fae3883,0x7b2be0f2b7b2b870,0xe301b1b07be0fe0f,0x6b2b2b5b3e3133b0,0x30013001e40bbbb0,0xbb01b01b030303,0xe30e040400411df,0xe30033230020e3a,0xe3983df3340e34,0xe40bbbb01e300330,0xe301b1b0bb0bb01,0x6b2b2b5b3e3133b,0x23006b76b5b05b6b,0x1b01b03003003300,0x1b01b00e1f00e1f0,0x3a30020e310e30e0,0x3f62df0e340e3003,0x1e303300e3b83df3,0x702b72b7b07c2b0,0x1313e31320e33e17,0x13e30313034e193e,0x30320e33b3e3be13,0x62df0e340e300e3a,0x91e395e3c83df33d,0xf3b1e92b4b4b7b1e,0xe32350e31e3b6f2d,0xe3bc7f5e3b0e33b1,0x2b1bcc3e30313032,0xab1be33dfd33df1b,0x31b9b1b7b1b511df,0xe3a30321e3114e,0xf0e3c62df0e340e3,0xabcc9e3e83dfd83d,0xab7b2bbc2b7b2bab,0x3230e23313b3abbc,0x323961b2203235b1,0x5f34b322cb32b392,0xdf2fb23230e2322e,0xab92427b2a2020b1,0xb0e93b1913bab3b1,0x1b015b16b99ab9a,0x14df86b50e95b1b,0x3b3bab0ab0556b8,0xb92b042dfab6b03b,0x23236b6b82f4b4b6,0xaa09982f6b2b0e9,0x6b6b32c1c3ab447b,0x203712dfdc3ab229,0xf23538323c5f61b2,0xe232fc35c322c32d,0xb2a207b7b2323233,0x91e2033009902427,0x208d00301e41e21e,0x401e2021b01b01e,0x962df23230302324,0x1e91e21e4ce23030,0x1ea1e53e3133b0e3,0xa1e53e30313031e9,0x1b8c1b7b1ea043df,0x3a303bb0e32301e3,0x3a62df0e340e320e,0xe5b52df5e3a3352e,0x3133b0e309901ea5,0x1e90aa01e90e391e,0xb030030033002300,0xb01b00a000c01b01,0x50e3ff3df0e30e01,0x340e323033113300,0xe3033a3301e35d0e,0xa07b777b0aa05d3,0x1313e31323031e1a,0x10e311e30313039e,0x350e3004df3e3be,0x2df0e340e320e3a3,0x5e3a33d22df2e376,0x7b4b4b7b1eac52df,0x323bb0e31e3b1ea,0x3b1ea1e3b0e33b33,0x5b35b3e30313031e,0x1b5b1ea5ba1b5b1b,0x50e3104df3e31b5b,0xf0e340e320e31303,0xd52df5e3a3e3662d,0xe91ea7b8c8c7b1ea,0x90e391e3133b0e31,0xe30313031e91ea1e,0x3dfa1b2b1bfb38d3,0x3e31b8c1b7b1ea14,0xe320e353032303bb,0x93df33562df0e340,0x1eae52df5e3a2e32,0x4b0e31ea2b8c2b7b,0xc38b8bd51df6b4e3,0x1b7012df33412df6,0xe3811df243df1b6b,0x5f3ab3cb31c314b0,0x3e5f33bd2323bc3e,0x46baa1df6b3c334b,0x330fbc2448b48c6b,0x335b13230e23313b,0x23abf343df1b2272,0xe26393cb32b34b23,0x1b1df23c230e2332,0xf2b2b2428b28c242,0x6b13b6b3b16b7f2d,0x93f1e6b4b3c4b3b1,0x1b7112df6b15b16b,0x4b4b78f443df1b6b,0xb3556b8114df86b5,0x6b6b33b33b3b6b36,0xb2b2b5b996bf32df,0x23236b6b4a3df5c6,0xb4b2b4b4b2b82f6b,0xb448b48c6b42b2b4,0x4b6b6b3c02df1c38,0x74c334c4c36b4b6b,0xc33c5e34c4c1b71b,0xc32b3fc3204df353,0xc320e310f3c21e33,0xf8b2b2b8b1e33c3f,0xe42b8b48c8c49e1d,0xb322332c1c3222b0,0x12dfdc36b224b6b6,0x543df1b227322335,0x350e380e323b11df,0x32330e26340f3fd2,0x230e231e23230e23,0xc24ae1df7b2b2b7b,0x15d6b0e240e28b28,0xe6b3b6b3b13b16b,0x6b10102e44b44d0f,0x6b1b273df6b78c47,0xb6b1c6b4406f6b1b,0x3a3aa6b36b30aa0c,0x3446bbd46b5b6b6b,0xe4242df6b23236b,0xf4cb1df6b6b3c6b,0x6b4b39ab31e44b43,0xb78c473375d36b4b,0x3eb3204df0e31b71,0x2e33a3df4304343e,0xc3c3343442320e34,0x338e1df40c1df8c8,0x6b224b39ab322e4,0x231b2278c423300c,0xe242303a0db32b3,0xf223c232241e2323,0xab92424232b43c1d,0xc00c06b4b6b4bab9,0x85441b71b78c4770,0xa3aa8c38c30aa058,0x42b642df8c542df3,0xf8c23238c3445c5c,0x1e48c442b0e4442d,0xc4c9e2df1e48c42b,0x5c3c3b02dfbd3bd4,0xbdeb2df3c5c4a3df,0xc3cfcd4fbdfcbd22,0xc5c3c34c4c33c5c5,0xfc4c7227a23df3c5,0x11dfc11df4c643df,0x3c5333c5c5c3c4cd,0x32dffd932df53c33,0xe30e2fc33a3df3a,0xf3c10f3c5c3c5c3c,0xdf10fce1df3c3c10,0x3c42a41df24fcde1,0x3c5c5c3c2245c422,0x232e21214e2121e1,0x2ce12e20212e29e1,0x3df22a5e2683df1e,0xe21a1df0e252e2c9,0xe27a3df0e2a0e200,0xa2b4b4bdb1ea2240,0xe2121292e209901e,0x1e90aa01e93b23b2,0xc02b032e202e202,0x2aae270700a000c0,0x22a1df0e252e25d2,0xe25d0e2111e201e,0xa02b72bdb0aa0224,0xe53b2e212e21e9a0,0x512e202e21e91ea1,0xc8c8d1ea743dfa1e,0xdf22a5e251e2d1f8,0xe230e2bb2e2d93,0x40e29a3df0e2a0e2,0x2e2121e11ea5e522,0xe202e212be132e21,0x2922491df4e2ce12,0xa0e200e23b0e236e,0xe92240e2ca3df0e2,0xb5b01e92b4b4bcb1,0xb2b5b3b2e212e205,0x24c775b05b5b0db2,0xdb02b032e202e20,0x4e27070011f0011f,0x200e210e237e28af,0x240e2ea3df0e2a0e,0x2b0b3dfdb0db2b02,0xb5b07070ee1df2b7,0xb2b5b3b2e212e205,0x2e21e40bbbb0db2,0xf00bb00c02b012e2,0x91df4e240400e11d,0xe2a0e236e20226,0xb02240e240e230e2,0x2dfbb0bb03e40bbb,0x3df9a2df51f51fae,0xdf903df1b2df2270,0x1e53b2df802df2b3,0x2df36f5b3dfe03df,0x13df51f22c13df8c,0xf1e551ff02df51ff,0xfa9f51f843df943d,0x252fd2693df51f57,0xe52e9f2193df20e5,0x841df7b3df1b3df1,0xb0bbe2df1e5912df,0xf18b7b227baa2df0,0x3b8b1902df3b3b3d,0xbed46f6b3dfed1e5,0xc2df8b1efdf03df8,0xb10b08b0b227bc,0xf0ba43dfed1e518b,0xba73df8b0bcbfbb,0x2238b51f8bfd0bfd,0x7b27b20e5252237b,0x22fd7b22693df8b2,0x8ba8b3df08b3e535,0xb3df8b9e50e20eda,0xe2dfd41df8b1efd4,0x3b2e212e2cc9b9bc,0xb624fcc6db2b2bdb,0xb12e202e27bfdcc7,0xf9bb43df69b2b2bd,0xe27b9b9b7b6b9fdb,0x233e2fd4e2791df4,0x551e2a0e200e240e,0x2b7b6db2b62231e2,0x1b1b07b6fd62bdb,0x1b173b711b1b221b,0x7703c5bbb3df5b3b,0x220dc2df8b0e78b0,0x1b011b0011b001b,0x1b001b0e0700701b,0x21b21b2231b2231b,0x51b221b221b21b20,0xba700574a1df1b77,0xe78b07700e200a1,0x3b78b0770fe1df8b,0xe53b2e2323b2e21e,0x1e512e202e25e3b1,0xdf6ebfababd43df6,0x6e251e22cbcbcb73,0xe230e212e2e93df,0xe2db3df0e2a0e20,0x22e1ab6ab65e5224,0xe10112203fe13112,0x234b2234b00fe100,0xb224b292926b26b2,0xb5a1df0e4b54b224,0x1e90e209a9a90954,0x1e3b3e90f1df2e4b,0x29e3b42e2323b2e2,0x69b2b2bdb12e202e,0x9e21e4b66cabab6c,0xe26a1df0e252e24b,0x2230e210e2a0e200,0x4b64b61e4b6abab6,0x32e21214e2120110,0x2e2021e101101e12,0x10010101032e20,0xe2022891df4e2101,0xe200e27a1df0e256,0x2240e20c3df0e2a0,0x90902b4b4bdb0990,0xbe132e212e2121e1,0x51e2ce12e20212e2,0x30e252e2f93df6e2,0x6c3df0e2a0e200e2,0x1101e95e52240e2,0x1101e132e212e212,0x101012e202e21e10,0xe205e21010010010,0xe200e28a1df0e256,0xbbb02240e240e230,0x22e3bbb0bb01e40b,0x3b33b10e3b13b3b2,0xb10b08b0b227bbe,0xfe5f0b4c0b3c18b0,0xb0b621dfababe43d,0x234b2238b8b4b4b8,0x28b2ab27b27b27b2,0xdf8bbcbc58b224b2,0xca8baab08b5bc9a1,0xb8bbdabab3c0e20b,0x4b8b1f1df8b4bbc4,0x2e212e2121e18b4b,0xe2ce12e202e29e13,0x2ba1df0e252e2bc9,0x30e23b0e2a0e200e,0x4e92b4b4b7b1e922,0x603b1913b63b1696,0x23230e9615b165b0,0x2024b1df66262006,0x996443c0aa05cb65,0xfcb60e9e5f64b696,0xb3b10e7b4b7b4be5,0xb0b70b73b1cb13bc,0x9cf43dfbdcb15b15,0x55cbcbdb23234b4b,0x2523b1dfcbcb2cb2,0x448b48c8c45cbcb5,0xcb2b2b69964b4b8b,0x6960e92b4b4b2b9c,0x15b160b0603b13b1,0x2b1df6fb23230e96,0xa02028c662620066,0xe966cb2b66448b0a,0xb2df2e205b5b0962,0x5b5b01e53b2e2122,0x2e202e202cc775b0,0x700dc00dc050503,0xa3df228d5e251e27,0xe200e230e212e20,0x2240e29c3df0e2a,0x70702f1df2e5055,0x5b3b2e212e205b5b,0x21e40bbbb0db2b2b,0xc02b032e202e20,0xe240400860df00bb,0xf0e257e200e29af4,0xe231e2101e27b1d,0x1e40bbbb02240e24,0x12e205b5b0bb0bb0,0x5b0db2b2b5b3b2e2,0x202e202ad775b05b,0xad00ad0ad02b032e,0xe252e2ad9e270700,0x10e2a0e200e2e8f0,0x2bad0db2b02230e2,0x1cbcc5dcb70702b7,0xcbcb3b1cb13bcb3b,0x8c47710102e44b44,0xf8c0b70b473df8c7,0x7bcbcccb6bcc6bda,0x55b50aa044db7b8c,0x4cb5b5bcb5a5aa8c,0x1df8ccb58c58c50e,0xab91e44b4cb0e4db,0xc00c0cb4b8c4bab9,0x23230b70b78c4770,0x50aa02e47b44dbdb,0xdf8cdb225228c58c,0xb58c58c50e42b5c1,0x7b42b0e44c1df8cd,0x7bcc9b9bde2df1e4,0xcc0e520f557bdbdb,0xbccc2fccfcccdbdb,0x57b9b9b7b7b5c5c7,0xc9b7db9b7b23df1e,0x821dfc9f9b553dff,0x30e5357b9b9b7b9b,0x10f7bdb7bdb7b2e5,0xe50a1df5510f0e7b,0xdbb41dfdb4fc10f3,0xc5c7b7b45c4db7b4,0x1003fe1001fe17b5,0xb8504df82b9e100e,0x22b382832be22df2,0xe12b4b4b893df1ea,0xf84b8cc3dfeb3ea0,0xd3dfeb02ea0acf1d,0x1eaab1df844b483,0x3b9193b918e9099,0x8000c02b01e90aa,0xc010c0018000c0,0x32b2b882b70700a0,0x72b5d0aa022b3828,0x85deb02ea0c1e02b,0x11aa1a00c05d87,0x9a0a00c847485d0c,0x9193b914e939931e,0x8deb36631e91ea3b,0x1eb08180ebeb8d88,0xf8c8c8d1ea653dfa,0x26032833633833d1,0xeb3ea0e36363a3a3,0xadf1df88c8dc3df,0xc485d3dfeb00ea2a,0xe1222e11ead5f848,0x100e103e1228e139,0x382232b228222b9e,0xe91e24b26b292922,0xb09a9a90984b8db1,0xa1df844b489d3dfd,0x1b221b01b1b01e95,0xdb183b815bdb885b,0x209b775b05b5b03b,0x18001b008001b2,0x1b0080f0080f011b,0x82231b228221b1b0,0x21a3df1b21b20223,0xdb800e2262df21b,0x9b00adba8008789b,0x4a1df84748bd3df,0xb1c225b05b5b0707,0xbdb183b815bdb885,0xc2201e40bbbb03,0xbb010c0018000c08,0x28222b40400fbf00,0x42bb2022382232b2,0xbbbb000e242424,0xb05e4001ebb001e4,0x3cc0b0bee2dfbb0b,0x18bdb5c5cdb3dbdb,0xfcc3d3b8b15c3b5c,0xf5c5c013df8bcc56,0x5c0bdb39b0b38bb0,0x3d18b00b10b08b0b,0x21dfb21df0b753df,0xdf8b0bb0f0b8b0bc,0xdfdb3604dfdb3890,0xdb328b3327b33f22,0xdb58b8b337b33db3,0xcdb5cdb28b5dbb0f,0xf1df8bdbb0f3c8b5,0xe305ca8ba5c08b3,0xc1cfe2df8b5c5c8b,0xbdb88db1c22cc1c4,0xf1c3d3bdb183b81d,0x13df1c5c1c3c1c34,0x180dbdb88db4c22d,0xdf4c853df3d1db08,0x5c5c3c4ce21dfd21,0x382232b228222b3c,0x3df3c2741df23d22,0xdb8db1e2b0f5c299,0xdbb0f8db8b0fdb8,0xdb58b0fdb08adba8,0xb0b03c5c5c3c385,0xc5b5c5b7b5bbd5b0,0x7703b8b173b718b7,0xb0ec2df8b0e78b0,0x10b000b00b00b0,0xb000b0e07007018b,0x372738b7c7b5c7b8,0xdf8b0e78b077028b,0x77018b571758bf52,0x7004f1df8b0e78b0,0xf3b78b0773e0a8ba,0x3b33b3b31e3b8f2d,0x5f3e3b13b23b14e,0xcb88cb32b2b32e3b,0xfa53df1cb08180cb,0xf2cf21dfababb53d,0xb338332cbcbcc73d,0x2b3ab322b3328332,0xb8ab8cb0e32b32b3,0xbef1df8cb8ec3dfc,0x6e3dfcb08aaba80c,0xab8e3dfdcf84cb48,0xfe1906fe1abbc,0xbcb7b5c7bbe100e1,0x4b1e924b34b24b34,0xe93b4b54b3b4b52e,0xa9a9095f1df2e4b1,0xce3b4b3b1e90e109,0x4b1e3b43b13b43b1,0x88cb6c2b2b6c2e3b,0x6c6c14b081804bcb,0x882b1e4b6c6cabab,0xbd0f24b382834b2b,0x8cb0e3b1e4b2baba,0x4b4b84b84b4b8ab,0x854b5814b08a4ba8,0x1000fe101101e4b1,0x10010010101e101,0x100100101100110,0x32df2b8704df82b1,0xf099022b382832b0,0x992e02b4b4ba93d,0xc00a9a90084b85c0,0xccf844b48ce3df5,0xe12ae131133e1909,0xe106e131134e191,0x2b33904df8339e10,0x9322b332833132df,0x5c5e90e32b34b393,0xff1df80e4b8fc3df,0x80f3df5c09a9a909,0x11001e91af844b4,0x1e1011bb1000fe10,0x11001001001010,0xf82b101001001011,0x83ab232df2b8b04d,0x1e40bbbb02ab382,0xebb001e400bbbb2e,0xdf3bbb0bb05e4001,0x3b13b53b1ae3b9f2,0xb7b4e3b15f1e3b5,0xb08b0b5c0b3c0b9b,0xc53df82f18b00b10,0xb4b8b0b031dfabab,0x3c7bc04df5c7b8b4,0x8b37b27b38b332df,0xbc4b8b82fabab7b2,0xb1bc58b062df8b4b,0xb8b5cabab3c14b54,0xb08b6f1df8b4bbc4,0x4b8b0e3b0bca8baa,0xe10de1908fe18b4b,0x2b8d04df82b9e100,0x922b382832b432df,0x1e90e12b4b4bbc1e,0xa9a909bc84b8bcbc,0xe93b854b583bbc09,0x812e58551caf2df1,0x85d2f1c3b83b13b1,0x1815bdc88823df58,0xe5855131dfe53df,0x5c5528232d83df83,0x818585858585852b,0xf86333b221223b1,0x85c8995b85c85c84,0xb1ab9ab0e9ab984b,0xab0993b1913bab3,0x214df95b15b15b0b,0xb2b6b6ab67b532df,0xb3b00ab8585992b6,0xaa0e03b8c5bab3ba,0x94b2e94b8b448b0,0xdf85b32b2b305b5b,0xb815bfb2df1c8e04,0x75b05b5b03b1c183,0xdc00800302b01c7,0xdc00dc01dc20180,0x328332b338337070,0xb2a3df3032b022b3,0xe8d81e0362df2b32,0x2df8780d3df5c00,0xf3df5c00a8da8000,0x5b070700af847483,0xc885b1c2b2b5b05b,0xbb03b1c183b815b1,0x8000c02b01e40bb,0xbb010c0018000c0,0x14df82b40400eaf0,0x382832b632df2b83,0xb1e01e40bbbb022b,0xbb01e400ecbbbb0b,0x5e400bbec0ebb10,0xb2b5b05b5b0bb0bb,0x83b815b1c885b1c2,0xd775b05b5b03bad1,0xad00800ad02b0a,0xad00ad01ad0018,0x382832b2b882b707,0x2b72bad08d2b022b,0xad878adad08d81e0,0x57581ad00aada800,0xc2dff04df707018,0xc7c2df225b62c1c6,0xc2206e41dfdc661,0x52fc7e2fb2231df6,0x2a26fcfc882ac358,0xfc0e260e2fc65c62,0x51e205b5b065c242,0x40bbbb03b2e2121e,0x2e20250500c2e21e,0x52404000cf00bb01,0x32e252e242e205e2,0x30e20242e50bbbb0,0xbb0bb02240e240e2,0xf85b32b2b305b5b0,0x815b1c2df1c8014d,0xe40bbbb03b1c183b,0xc0c00c80302b01,0x1cf00bb010c00180,0x28332b3383340400,0x44344303bb022b33,0xbb003e400bbbb2e0,0xd5cbb0bb05e4201e,0xfbd22bd1c5c1c2cb,0x2c23dfdc5c5c923d,0x3c2831df363df0b2,0x1e23c4e210f3c0e2,0x87b27b37b35857b5,0xf5c6425c102df7b8,0x1e2c41df2fc22640,0xbd0b0b0f2df0e25c,0x8b3c5c5c3c7b227b,0xbdfc3b8b15c3b5c1,0x27b8b5c5c8bfce4f,0xb08b0b5c0b3c0b2,0xb463dffc18b00b1,0x8b0b0b8b0b3cf2cf,0x2237b2238b27b27b,0x8b227b228b27b27b,0x5c3c38b53c10f3c5,0xf8b3c10f3c8b5c3c,0x5ca8ba5c08b7f1d,0x1f2df8b5c5c8b0e2,0xe2121e51e2cc9b9b,0x5c5c7b6a7fcc63b2,0xf612e2021e51e27b,0xc31dfb31df9b563d,0xf9e2527b9b9b7b6,0xe2025e532e252e21,0xc62230e210f0e2a0,0x31c4c1c2f2df7b65,0x1c8114df81c32b2b,0xb1c183b811c2c2df,0x5c1c3c1cf4f1cfc3,0x3c3c883c32b2b31c,0xc663dffc13c08180,0xc5c5c3c4c5cf4cf4,0x2b3328332b338333,0xe32b32b32b32b32,0xf83c810f3c83c83c,0xf3c08a3ca803c10,0x3c5c5c3c2853c581,0x6ab9693c2df214df,0x8cfdc60b06062c1c,0xc23231e6fb66cf66,0x67b7b858567b63,0x8b0aa02028c66262,0xf1c665c6fc1e644,0x6b1c20f1c6b1ccc7,0x61c3b1c3b13b11c1,0x3df10101cbd0e61c,0x73df1c073df40f76,0xbcb6bdc1cdc1c1c6,0xb6bccbd23230ecb6,0xcabb01c1ccc85856,0xa1c2a25b5b1c0aa1,0xd1c2c1c44bd25b2a,0x1cab989581c5c1cb,0x863df0c080581c88,0x5855dc88973df40f,0x5c28232293df830e,0xbb08858580e5852b,0x3a32a2bbbb80aa8a,0x85c85c558445c202,0x20f551e21cdc1cdc,0x62c1c63b2e2120e5,0x21e51e21c5c1c2c,0x5c5cdc61edc612e2,0x232e210f9e2522dc,0xf0e2a0e20210f6e5,0xe9fc65c62240e210,0xb9193b9191ea1e55,0xa4a1e50b70b71e43,0xe418b00b10b08b1e,0x37b27b38b1ea1e51,0xa2e51e4b93df428b,0xea0a5e5bb0e505,0x1e939931e90e55ea,0x1e43b9193b9191ea,0x61ea4a0b70b73663,0x63631e41600b10b0,0x3324332403aa3aa3,0xf650e8c561ea4334,0x3ea2a00ea0a1e4d5,0x190aa05e909900e3,0xb092e43b9193b9,0xe0a00400b00b00b,0xdf7b400400140014,0x2738b0aa03c7b304,0x758b0aa01e428b37,0x1a1a001e40c8b50e,0xe0aa400ea01a400,0xe100e1009fe10ee1,0xb1ea3c7b404df7b5,0xea1e424b34b24b34,0xab1df4b50e4b54b1,0xb0e15ea00ea0a1e4,0x40414bb4141ea9e3,0xb70b70b70b73b2e,0x8b00b10b08b1ea4a,0xa3c7bbd7b1e45b41,0xe428b35b25b38b1e,0x8b55b8c5b58b1ea1,0x6ea1a0a1a0a1e45b,0x3b9191ea2e9222e9,0xb70b2271e43b919,0xb10b08b1ea4a0b7,0x2aa27b27b1e418b0,0x2422422342234a2a,0xaf8b50e8c58b1ea2,0xa00ea0a8f1df2e4a,0x1e205b5b00e23ea3,0x120bbbb0db2b2b5b,0xc02b01e21e43b2e2,0x12e20208c00bb00,0xb01e245e202e2404,0xe4fb1df2e2520bbb,0x2a2bb0bb032e2021,0x3b9191ea9e92230e,0xb70b70b71e43b919,0xb10b08b1ea4a0b70,0xfb7b5c7b1e418b00,0x428b37b27b38b1ea,0xe40454bb4543ea1e,0xea5a0a5a0a9f1df2,0xb1c2b2b5b05b5b06,0xb815b0bbbb01c885,0xc02b01e43b8c183,0x80e08c00bb00c080,0x2b882b404018c001,0x22b382832b0bbbb0,0x3e42e0bbbb001e4,0xb0bb0bbbb00bbbb0,0x31133e1a45454a4b,0xf3be131134e193e1,0xb39393132df3904d,0xb804df1e9162df34,0x2df2c1e9851df4b4,0xb2b6b20f6b2c6bbf,0x88d03df11c0e56b2,0xf2c20f6b2c20f6b1,0x2b6b6b5c6b2c6b29,0xd23df2c8820f6b2b,0x2cc63dfb63df2c88,0xc5cd73df2c7cf70f,0x88e83df20f32b2c5,0xb6b2b6b0e520f2b3,0xdf2b6b2b4a3df6b2,0x381881904df18462,0x8c04df5c820f820f,0x870f8f04df20f85c,0xf5c5c214df85c85c,0x2e3b223b03b3b070,0xc00c2201e40bbbb0,0x241df00bb00c00,0x2a91df2414df404,0xe40bbbb024242bb2,0x1f60dfbb0bb0bb01,0xb0bb0bb0bb0bb00e,0x1514df0bbbb0bbb,0x1010101010f60df1,0x5b0d5b0d5b0d5b10,0xf714df614df1e40d,0x13b05e4732dfb91d,0xbb0101010103b10,0x5e3b10100f60df0,0xf814df1e4011bbbb,0xb0832dfc91df914d,0x1e40bbbb01e40bbb,0x50500c00c0bb0bb0,0x341df00bb03b03b0,0xbbb01e3b1e540400,0xe50bbbb01e51e40b,0xbb0bb01e40bbbb01]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 452 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w17,w1,w2,w0,w3,w5,w4],[w9,w1,w2,w0,w3,w5,w4],[w9,w1,w2,w0,w3,w4],[w45,w1,w2,w0,w3,w5,w4],[w87,w1,w2,w0,w3,w5,w4],[w103,w1,w2,w0,w3,w5,w4],[w50,w1,w2,w0,w3,w5,w4],[w41,w1,w2,w0,w3,w5,w4],[w10,w1,w2,w0,w3,w5,w4],[w70,w1,w2,w0,w3,w5,w4],[w11,w1,w2,w0,w3,w5,w4],[w55,w1,w2,w0,w3,w5,w4],[w34,w1,w2,w0,w3,w5,w4],[w14,w1,w2,w0,w3,w5,w4],[w56,w1,w2,w0,w3,w5,w4],[w15,w1,w2,w0,w3,w5,w4],[w39,w1,w2,w0,w3,w5,w4],[w19,w1,w2,w0,w3,w5,w4],[w25,w1,w2,w0,w3,w5,w4],[w107,w1,w2,w0,w3,w5,w4],[w31,w1,w2,w0,w3,w5,w4],[w8,w1,w2,w0,w3,w5,w4],[w52,w1,w2,w0,w3,w5,w4],[w138,w1,w2,w0,w3,w5,w4],[w110,w1,w2,w0,w3,w5,w4],[w93,w1,w2,w0,w3,w5,w4],[w1,w32,w2,w0,w3,w5,w4],[w1,w65,w2,w0,w3,w5,w4],[w1,w6,w2,w0,w3,w5,w4],[w1,w6,w2,w0,w3,w4],[w1,w42,w2,w0,w3,w5,w4],[w1,w2,w18,w0,w3,w5,w4],[w1,w2,w37,w0,w3,w5,w4],[w1,w2,w12,w0,w3,w5,w4],[w1,w2,w0,w23,w3,w5,w4],[w1,w2,w0,w74,w3,w5,w4],[w1,w2,w0,w22,w3,w5,w4],[w1,w2,w0,w3,w13,w5,w4],[w1,w2,w0,w3,w7,w5,w4],[w1,w2,w0,w3,w43,w5,w4],[w1,w2,w0,w3,w5,w29,w4],[w1,w2,w0,w3,w5,w44,w4],[w1,w2,w0,w3,w5,w59,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 452) (nx := stop_x_8) (decHints stop_P 3935 [0xa02df0e1712dfbe1,0x1a1150e1232df0e1,0x2f8e1652df0e140e,0x2f2e1bb6e1a2f112,0xf71f62f91f00fe19,0x12f4432fbbaabb43,0xbb81f4442fbbaabb,0xbb011a03ba10abba,0x2dfaa0812dfaa0bb,0x105aa0332dfa5090,0x110552dfaa04aa01,0x11aa10919191910,0xf01010101091419,0x1010bb1010b2fbb5,0x36f0b1fa1f05fc4f,0x63f4424f14f01ea,0xf44f4fa4f01eae4f,0x91aa31f0aad2f0b4,0xa56fa50fb2f50f1a,0xa31faa7fac7fa46f,0x3f173f134f2e129f,0x50f83f131f126f19,0x50f150f150f150f1,0x3ff3f15fd4f150f1,0xb7fc1f31f31fc2f5,0xa33ba1304f31f31f,0xb31f1dfa131aa31a,0xa5aa3432dfa53bbb,0xe9452dfaa34aa30e,0x49bbaabb1e939931,0xdf8d38d960df394,0xea54fbb960df8d96,0xf355f3d1f448dbb0,0x43bb35fbbaabb344,0xf4466fbbaabb45f3,0xe53b515abbabb25,0xe50f1df51510e51,0xebb802df0e5912df,0x352df0e540e5a550,0x9449bbaabb1e55e9,0xe5170df8d170df8d,0xf448dbb0ead7fbb1,0x4486fbbaabb1e5d1,0xe5bb5bb55bbbb76f,0xa10ea4a1aabbabb1,0xa40ea40ea4a1a10e,0xe90ebb0ea50ea4a5,0x5d75d71e4bbaabb9,0xe4bb0ea4bb5d75d7,0xf64fc3f96f070df2,0xbaabb1e4bbaabb72,0x14bbbbaabbbb1e4b,0x1202df0e1a12dfbe,0x40e1bb0e1a0e13b1,0x19115de1c32df0e1,0xf1e9552f49f507fe,0x4b59595b6f4b4bc6,0x3b03b5b101e9a6f5,0x12dff6fe7f055011,0xe1102df59f65f0b,0x4785f0bb0a0a0bb0,0xf2f10110a32df740,0x1015b05107f184f1,0x51e1501010e6f17,0x8f51010050f0050f,0x7728f08d8d05d6f3,0x8f5795f5058d0e2f,0xb901df13707018f0,0x180fe7f314bf3b33,0xf553bd1dfa01df13,0x1dfbb3252df78f68,0xf48f3bb7bfa3a51,0xdf832df111df434b,0xf3201df80f80f501,0xbf552f8bf53b5f58,0x1df301df71fc5f5,0x7f80f33bfb0fb0f8,0xfb01df5d6f80f531,0x7f80ff3fa1f80f37,0xf68f5380fb0f80f4,0x32bf39bf3527f578,0x1df001df3b0f6bf,0x5b0f599f5811df51,0x4fb0fb0f411dfa5f,0xbb01bbbb03bbb106,0xfbbbb0ad1df01010,0xbb002dfbbbb0c12d,0xb04bbbb0bbbb0abb,0xdf957f9095b04bbb,0x40bbbb059a9f5e11,0xbb0500c00c00c01e,0x9fbbf540400a4f00,0x1ebb01e40bbbb059,0xfbb0bb0445445bb5,0xf3bd3f3bc21df174,0xf141f85ff7f1b21d,0x89f9d1dff21df141,0x1bff12df331df48f,0x1e4ff1df131df75f,0x5bb4a61fa731dfbb,0xc9f41f41f921df0e,0xf5821dfb9f0cffbf,0x481f831df45a6fd9,0xbf41fd21dfdd44dd,0x8f41fe21df541fe,0xb4f41f031df4518f,0xdf1cf5dd44dd404f,0x2cf4621df5a5fb31,0xddd44231dfdd425f,0x45544554453cf45d,0xb120e120e120e12e,0x1125112532df1123,0x2df1124112bb112a,0xe1c31df0e123e122,0x292b5f24cfce122a,0xb6cf1e924b25cf29,0x23b5b121e9b9f4b4,0x5211250fe9f0113b,0xdf65f2632dfc41df,0xf2bb0a2a0bb25a41,0x110022df742477c,0xf1d41df1341df221,0x8cf171015b0441d,0xf0101050f0e12e9f,0x41df1010050f0050,0x841df28d20217f27,0x8d0241df272941df,0x70ebf77b41df08d,0x12155215523b5127,0xe5252df525d1df5,0xd40e52bb552a5bb2,0xfd12dfe12df0e52d,0x1af251df11f11fbc,0xf0e567f55351df22,0x1dff9f43f88f851d,0x1f22ccf0affdfd95,0x1fc51dfb51df1e51,0xdd51df11f53fb1f1,0xf527f5525511ffdf,0x2fd2f51df244f2dc,0xffdfd2af621df6e5,0x2e52df3bbbbb1272,0x210bb22c1df10ebb,0xbbbb2abb24d1df01,0xbbbb05bbbb2732df,0x95b04bbbb24bbbb2,0x3af9fcf9ecf2290,0xc00c2201e40bbbb,0x4040014f00bb00c0,0xbbbb2bb022bf24af,0xbbbb0424244bb35f,0x71df12bb0bb01e40,0x7cf21071df3b23b2,0x3d1df571df12194f,0x2932dfb71df52442,0x71dfbb25971df75f,0xdfddc8fddbb4a2ad,0xdfb61df94f94fe61,0xf171dfc61df22f61,0x1df4d61dfb6fc71d,0x71dfdd44dd412fe7,0x8f94f241df2298f3,0x4fb8f494fe2f94fa,0xdfdd44dd4c1f63f9,0xdf001df081df2871,0x8fdd4245f2442101,0xd476f5af44dd442c,0xb01100e11e4dd44d,0x13b01150113b0113,0x113b010a010bb01,0xe13b113b8e10114,0x10103b2e1001100,0x1df1010010010101,0x51df201df191dfe8,0x61df77f81df09902,0xc9f77091df0990b,0x3b13113b30e3b909,0x32df3b53113db1df,0xba3a3bbb353b3b3b,0x1df3b4343b3b3bb3,0xb3b133b0e17af1bc,0xb13b13b1c31df113,0x33b13b13b22f13b3,0x84f1391df3341df1,0xf173f918af491df1,0x1df39af31bc1691d,0x61df3bc3ecf39335,0x1dfe11df99791dfc,0xa91df821dfbcbc89,0xdf51e1553b559bc9,0xdf0e5122df0e5cb1,0xbb0e5a5bb50e13c1,0xb2e1ac1df0e540e5,0xb13b151155113b13,0x1df1e91df3b13b13,0xa1dff91df1515144,0x1bc11a1df126f910,0x92a1df0e55a1df55,0x1dfbcbc3a1df3af9,0xbb9bc94a1df5e5d6,0xbbb0901010bb0abb,0xb09bbbb09bbbb09b,0xbb04bbbb01105bbb,0x13b13b10011004bb,0x1bb11bbbb103b13b,0xbb010101010414,0x8a1df7a1df101009,0xe40bbbb0f9f301df,0xbb0bb01e40bbbb01,0xb1df3b1e13b3b0e4,0xdf0e3b322df0e3bb,0xe3bd32df3b53b1c1,0xe1bb4a3ba3bbb450,0xb13b13b0e19a1df1,0x92f13b3b13b13b13,0xcf1aa1df41144114,0x1df41e6f1ba1df18,0xf11411dd183f91ca,0x40af3bfea1dfda1d,0x4dd4994dd44dd499,0xf1101100e11e4dd4,0xf1102b1df110422d,0xb010a0105110e32d,0xb1df0e10dd40e10b,0x7af3e102e13b1df4,0x11000e1ab1df11,0x101010109a1df2e1,0x10101005b1df910,0xcf501dfd5f6b1df1,0xdf4b4b7b1df0990b,0xdf4b4be8f0990e61,0x130e130e19090921,0xff32df0e133b130e,0x130b1df50e13c52d,0xdf1134113bb113a1,0xe13110c1df5e11b1,0x1df3be131134e194,0xdf34b393931af3fb,0xfbf4b4baaf1e9f61,0xdf0e1522dfbe11e9,0x1bb0e1a0e1511d91,0x157e1fa1df0e140e,0xb4c1df1e91e50cfe,0xe11e95e5171df4b4,0x22df110101010100,0x42df110c91df1106,0x1104110bb1051100,0x1011bb7e10011004,0x10010101010102e,0xbf7c1df6c1df1010,0x1e40bbbb0851df5,0xe1bb0bb01e40bbbb,0xe1b91df0e1822dfb,0xe1a0e150e1242df0,0x142e19de13b11bb0,0x1dfbaf8c1df04fe,0xdd44dd4994951df8,0xb101e4dd44dd4994,0x1df301103b0113b5,0xe91df10d1df131ec,0x9f0aa1df171015b0,0xdf1d1df5011350fe,0xbb05c81dfe7f0542,0x47cc1df0bb0a0a0,0x13e9f050f1177f74,0x10050f0050f01010,0x38d0ccf32d1df310,0x8f371df37dc1df30,0xdf77fc1df08d8d09,0x50113b5107070d21,0x391df18d1df10110,0xa1df171015b05151,0x50c22df55050f50b,0xb050a0bb00e1d8f5,0x10b81df5504550b,0xf0050f0115050e1,0xf08d8d01e5101005,0x2e50550a8f777d1d,0xb3bbb107070e21df,0x381dfbb11062dfb,0xf13e1df1091190bb,0xf91df17e1df1491d,0x41bb011ce1dfbb10,0xd22dfbbbb0abb041,0xfbbbb0681dfbbbb0,0xbb01105bbbb0642d,0xa81df40ebb0dd40e,0x50f0bb1010101010,0xe1df101010b2fbb,0xb51dfb01dfae1df,0xb054fbbde1dfbbbb,0xbbee1dfbbbb01e4b,0x4bbbb01e4bb0d7f,0xf52dffd1df14bbbb,0x115b1df1bb281df1,0xf18af14e1df1150f,0x1df1410a1df18e1d,0x1dfbb50fb2f50fca,0xbb9e1dfbb6afbb5e,0x4bbfe1df4bb881df,0x50f150f150f981df,0xdfcaf14150f150f1,0x2e1dfc51df37fbe1,0x31df446e1dfb8f44,0x1103b0113b5b100,0x1df1691df17f1df1,0x141015b01a1df18f,0x2dfadcc1df0440dd,0xd50481dfad7cf0e2,0xbb05ad85f0742dfa,0x1010100e1bb0a0a0,0x411050f0050f010,0x47f9f1df6f1df114,0xd44dd08d8d0d51df,0x40dd44dd08d8d0d,0x81dfe1fe1f6b1df4,0xaf1df353153b513e,0xf1df6c1df1e534cf,0xf8c1df7a1df91fc,0xdf51553da1dfe0fe,0x53741dfe1f313151,0xc4fe1fcaf0e1df1e,0xfe0f6f1dfe1fd4f,0x5bb30e5abf53e1fe,0x1df5534553bb553a,0xdf30e535ef1df518,0x71df3e0f34af3df1,0xfe0fe0fbf1df5e58,0x1bb3bbb10095b096,0x2df939402df3bb0,0x1e40bbbb02a1df95,0x300c010acf010bb0,0x36f00bb00c00c0,0x42dfbbbb0abb3404,0xbbb0bbbb05bbbb0a,0xf3602df34bbbb04b,0xb0bb3bb702dfbbdc,0x1e40bbbb0443443b,0x6f06f7b1dfbb0bb0,0xf3bd02df13f81df0,0xcfe02df33b31041d,0xfc6ff02df4c1df35,0xdd432f212df43a1d,0xdf106fcc1df3dd44,0x6fdc1df3139cfe41,0xd1df3941df841df0,0x2e1df406f28f06f7,0xdd44dd4c2f24f06f,0x3e42df012df53443,0x12dfbb35361df48f,0xf3ddc8fddbb4a3a3,0x1df6bf3612df112d,0x4dd0e43412df43f5,0x86f512df4c8fdd43,0xe4231dfdd4dd4dd4,0x12e3b120c1df3e11,0xb13b13b13b13b13b,0x6d1df3b122ec1df3,0xf2f18d1df113b212,0x34f914e1df3e1df1,0x1df1121bc17f1df1,0xf292402df258f2af,0x3b3b253b2bc2e02d,0xa3ba2bb3b52d11df,0x243b42722df3bbb2,0x22df57f99922df3b,0xbc9b22df0cfbcbca,0x1df9922df9095b09,0xb162dfbb3bbb1079,0x1e5bb05e0dfbb1b,0xb00c00c01e40bbbb,0xbb050501079f010b,0xfbbbb040400e4f00,0xe5bb0c11dfbb942d,0x5bbbb1e40bbbb01,0x4bbbb04bbbb0bbbb,0xb042e5bb00ebb5bb,0x1dfdafdafe8fbb0b,0x1df6cfa22dfaaf09,0x2df43e5153b51589,0xc1dfdd44dd442ff2,0x10e5dafb41dfdaff,0xdf4595f1e51569f5,0x4dd4b7ff4fdaf6e1,0x11df5d42df0e5dd4,0x2df40e5132df1e5b,0xb1e5dd44dd466f03,0x42e5dd55bb0e5a5b,0x1ab1df11e41e5455,0x5115113b13b13b0e,0x3b13ba2f13b3b12e,0x51d41df10d1df3b1,0x3b11cd1df3b107f1,0x918e1df7e1df113b,0xdf51bc18f1df193f,0xb67f58bfd52df342,0xf461df2e3b302df3,0xbcf02dffcf99502d,0xa9f5950e1c71dfbc,0x3ba3bbb3bd9f5bc5,0xb43b142df3bbb3ba,0xf9bc9442df3b3b43,0xfb1df191dfdcdcd5,0xd52df342df59af22,0x215c1df5a1df549f,0x7c1df3b6a1df123b,0xbaf8a1df62f052df,0x2d1dfea1df10f10f,0xdd1df538fdc5dc22,0xdf1dc65f212ed1df,0x15f05fdcbe1dfae1,0xf5dc10fdc9f1dfdc,0x5525278f68f5ef1d,0xf112df255f2602df,0x8f081df210f2612d,0xbf5152df578fabf6,0xdf1cf510f132df5b,0xab3fa2bb842dfb31,0xf42c42dfb42dfbb2,0xf10ff42df75f2410,0xb22df9095b0c3f10,0x1df9442df9a91df9,0xb0bb01bb3bbb104a,0xc00c00c01e40bbb,0xb010a3f010bb00c0,0xbf1df40400d2f00b,0xbb02af411dff42df,0xbb039fbb952dfbb,0x2dfbbbb01e40bbbb,0xe40bbbb0bb05bbb5,0xebb04bbbba1ebb01,0xb3b13b911913b110,0x11bb113b913b3b13,0xb15b3b3b14912ebb,0x1ce1dfbb15b15b15,0x13f1dfa2f1dfa1aa,0xdf1415b50fa11aa1,0xbb88fc5f052dfcf1,0x1df2eab02dfabbaa,0xbbe71df44212df96,0xdfcbfa50ea5abbaa,0xabb0e1831df44f22,0x9aa40ea752dfaabb,0x21abbaabb2e9222e,0xdf228d94493ba12a,0x60df8d860df8d860,0xdfabb0eade1dfbb8,0xd1f448d1aa2124f1,0x2dfbb29bf2df1df,0x2dfbbbb2bb2aabb7,0x2a25abbaabb24241,0xa2cf44032dfdbfa5,0xa2852dfaabbabb0e,0xbaabb59955e9a24a,0x8d94493ba10ea1ab,0xb58deaf5eaf8deaf,0xf1dfabb0eaee1dfb,0xf5d1f448d10ea1a5,0xbbaabb5811df152d,0xdfa61df2eac02dfa,0xb55bb5bb5af44512,0xbabb0e53cf5452eb,0xaa40eaa52dfaab]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 43 = stop_d_9.length := rfl
def stop_d_10:=[[w1,w2,w0,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 43) (nx := stop_x_9) (decHints stop_P 62 [0xf73f04f50f50fc1f,0x2fb7f26fb1fa2fe4,0x14f61f05f83f53f9,0x50fc4f63fddddb2f,0xf91f50fd4f50fa1f,0x1f71f50f46f36f50,0xf50fdd50f24f50f8,0x5f56ff3f32fc7fc2,0x4fdddd34fa4f43f1,0xf4f42f12fd2fa7fb,0x2fdddd93f62fdddd,2]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14974476805479823223
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 34) (p2 := 38) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128693__k13

theorem PEqualNP.Outside.V_meta_128693__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974476805479823223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974476805479823223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128693__k13.upper, PEqualNP.Outside.V_meta_128693__k13.lower⟩
