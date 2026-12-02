import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127198__k13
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
def b0:=0xaaaaaaaaaaaaaaaa
def b6:=0xf0f0f0f0f0f0f0f0
def c8:=0xffff0000ffff0000
def c9:=0xcccccccccccccccc
def d0:=0xff00ff00ff00ff00
def d2:=0xffffffff00000000
def d3:=0xf0f0f0f00000000
def d6:=0xcc00cc00cc00cc00
def e2:=0x22aa22aa22aa22aa
def e3:=0xffffff00ffffff00
def e4:=0xffff00000000
def e7:=0xfffff0f0fffff0f0
def e9:=0xf000f000f000f0
def f1:=0xcc00cc00cc00cc
def f3:=0xffff0f0fffff0000
def g3:=0xc0c0c0c0c0c0c0c
def g7:=0xfff0fff0fff0fff0
def g8:=0xf000f000f000f000
def h0:=0xffffcc00ffffcc00
def h2:=0x4444444444444444
def h4:=0xfcfcfcfcfcfcfcfc
def i0:=0xf0f00000000
def i1:=0xf0fcf0fcf0fcf0fc
def i2:=0xf000f000f000f00
def i3:=0x3333000033330000
def i4:=0xfc00fc00fc00fc
def i5:=0x3333330033333300
def i6:=0xff33ff00ff33ff00
def i7:=0xff000000ff0000
def i8:=0xcc0ccc0ccc0ccc0c
def i9:=0xff00f000ff00f0
def j2:=0x33ff000033ff0000
def j3:=0xf0f00000f0f0000
def j8:=0xffffccccffffcccc
def j9:=0xf0f00000f0f0
def k1:=0x5500550055005500
def k4:=0xffaaffaaffaaffaa
def k6:=0xccfcccfcccfcccfc
def k7:=0xffffaaaaffffaaaa
def l0:=0xff0fff0fff00ff00
def l1:=0xfafafafafafafafa
def l2:=0xc0c0c0c0c0c0c0c0
def l3:=0x404040404040404
def l4:=0x33ff33ff00000000
def l5:=0xcccccc00cccccc00
def l6:=0x3300330033003300
def l7:=0xf0f0f000f0f0f00
def l8:=0xaaaa0000aaaa
def l9:=0xf0f0fffff0f0f0f0
def n8:=0xf030f030f030f030
def n9:=0xf3f3f0f0f3f3f0f0
def o2:=0xff000000ff00
def o4:=0xfc00fc00fc00fc00
def o6:=0x30f030f030f030f0
def o7:=0xf0f0f000f0f0f000
def p3:=0xff00f000ff00f000
def p4:=0xfffff000fffff000
def p9:=0xf4f4f4f4f4f4f4f4
def q2:=0xfcf0fcf0fcf0fcf0
def q4:=0x3333303033333030
def q7:=0x5555000055550000
def r0:=0x3030303030303030
def r2:=0xcf0fcf0fcc00cc00
def r4:=0xffff00f0ffff00f0
def s0:=0xff000000ff000000
def s1:=0xff0fff0f00000000
def s2:=0xeeaaeeaaeeaaeeaa
def s3:=0xff0fff00ff0fff00
def s4:=0x22aa000022aa
def s5:=0x5555505055555050
def s6:=0xffff0f0f00000000
def s7:=0xf0f00000f0f00000
def s8:=0xffccffccffccffcc
def s9:=0xfff0f0f0fff0f0f0
def t2:=0xff00ff00ff00ff0
def t3:=0x33ff00000000
def t4:=0xffaa0000ffaa
def t6:=0x30fc30fc30fc30fc
def t8:=0x33ff030f33ff0000
def t9:=0xaaaaffaaaaaaffaa
def u4:=0xf000f000ff00ff00
def u5:=0xfafa0000fafa
def u6:=0xf030f000f030f00
def u7:=0xcc00cf0fcc00cc00
def u8:=0xf0f0ffff00000000
def v2:=0x22aa000022aa0000
def w0:=0x33ff30f033ff30f0
def w1:=0xccc0ccc0ccc0ccc0
def w2:=0xf030f000f030f000
def w3:=0x5050505050505050
def w4:=0xaeaeaeaeaeaeaeae
def w5:=0xcccc0000cccc0000
def w6:=0xcfcfcccccfcfcccc
def w7:=0xf0f0f3fff0f0f0f0
def w8:=0xf0f0c0c0f0f0c0c
def w9:=0xaaaaa0a0aaaaa0a0
def x8:=0xc0ccc0ccc0ccc0cc
def x9:=0xf0fff0f0f0fff0f0
def y0:=0xffaaf0a0ffaaf0a0
def y1:=0xaa00aa00aa00aa
def y2:=0xccccc0c0ccccc0c0
def y5:=0xcfcfcfcfcccccccc
def y6:=0xfffffafafffffafa
def y7:=0xa0a0a0a0a0a0a0a
def y8:=0x3c3c3c3c3c3c3c3c
def y9:=0xccccffff00000000
def z0:=0xffffff0fffff0000
def z2:=0x33f300f033f300f0
def z4:=0xcccc0000cccc
def z5:=0xcc00fc00cc00fc
def z6:=0xcc00ff00cc00ff00
def aA:=0xff00cc00ff00cc
def aB:=0xa0a0a0a0a0a0a0a0
def aC:=0xaaaaaa00aaaaaa00
def aD:=0xf3f3f3f0f3f3f3f0
def aE:=0xff00ffff00000000
def aF:=0xff33cc00ff33cc00
def aG:=0xfff0ff00fff0ff00
def aH:=0xffff0f00ffff0f00
def aI:=0xfff0f0f00ff0000
def aJ:=0x3f003f003f003f00
def aK:=0xaaaa0000aaaa0000
def aL:=0xaaaa0a0aaaaa0000
def aM:=0xf3f3f300f3f3f300
def aN:=0xf5f5f0f0f5f5f0f0
def aO:=0xff330000ff330000
def aP:=0xff33f030ff33f030
def aQ:=0xfffffc00fffffc00
def aR:=0xff000f00ff0000
def aS:=0xfff0fff00000000
def aT:=0x30f033ff30f030f0
def aU:=0x8888888888888888
def aV:=0xa0a0aaaaa0a0a0a0
def aW:=0xaa00aa00aa00aa00
def aX:=0xaafaaafaaafaaafa
def aY:=0xc0c0c0f0c0c0c0f0
def aZ:=0xcc00ffffcc00cc00
def bA:=0xf0ff0f00f0ff0f0
def bB:=0xfff00000fff0000
def bC:=0xcc00ffff00000000
def bD:=0xcf00cf00cf00cf00
def bE:=0xf0f0fafaf0f0fafa
def bF:=0xff00fff0ff00fff0
def bG:=0xff30ff30ff30ff30
def bH:=0xffff00ccffff00cc
def bI:=0xfcfc0000fcfc
def bJ:=0x3f3f3f3f00000000
def bK:=0xcc0ccc00cc0ccc00
def bL:=0xcc0ccc0ccc00cc00
def bM:=0xccccfcfcccccfcfc
def bN:=0xf300f300f300f300
def bO:=0xf3f0f3f0f3f0f3f0
def bP:=0xfcfcf0f0fcfcf0f0
def bQ:=0xffaa0000ffaa0000
def bR:=0xffff0c0cffff0c0c
def bS:=0xfff00000000
def bT:=0xfff00000fff0
def bU:=0xc000c000c000c
def bV:=0xcccccc00cccccc
def bW:=0xc0ccccc0c0ccccc
def bX:=0xcfc0cfc0cfc0cfc
def bY:=0x3303330033033300
def bZ:=0x8c8c8c8c8c8c8c8c
def cA:=0xcccc0c0ccccc0c0c
def cB:=0xccf0ccf0ccf0ccf0
def cC:=0xccffccccccffcccc
def cD:=0xcfcfcfcf00000000
def cE:=0xf0f0fff0f0f0fff0
def cF:=0xf0fff000f0fff000
def cG:=0xf3fff0f0f3fff0f0
def cH:=0xfcfcfc00fcfcfc00
def cI:=0xff0cff0cff0cff0c
def cJ:=0xff33ff03ff33ff00
def cK:=0xffaaff00ffaaff00
def cL:=0xfc00f000fc00f0
def cM:=0xccc0ccc0ccc0ccc
def cN:=0xfff0f000fff0f00
def cO:=0x3f3f0f0f33330000
def cP:=0x5550555055505550
def cQ:=0xaaffa0f0aaffa0f0
def cR:=0xc0f0c0f0c0f0c0f0
def cS:=0xf333f000f333f000
def cT:=0xffaafaaaffaafaaa
def cU:=0xffffcc0cffffcc0c
def cV:=0xffffcf0fffffcc00
def cW:=0xccf0fc00ccf0fc
def cX:=0x30f030f00000000
def cY:=0x3330333033303330
def cZ:=0x33cc33cc33cc33cc
def dA:=0x3f3f3f003f3f3f00
def dB:=0xaaaafafaaaaafafa
def dC:=0xc0c0c0c0cccccccc
def dD:=0xf0f00000ffff0000
def dE:=0xf5f0f5f0f5f0f5f0
def dF:=0xff0f0000ff0f0000
def dG:=0xff0fcc0cff0fcc0c
def dH:=0xff0ff000ff0ff000
def dI:=0xfffaf0f0fffaf0f0
def dJ:=0xffff4444ffff4444
def dK:=0xfffffff0fffffff0
def dL:=0x44004400440044
def dM:=0xf300f000f300f0
def dN:=0xc0c0f0f00000000
def dO:=0xf0fffff00000000
def dP:=0x3303330333003300
def dQ:=0x3333030333330000
def dR:=0x33f333f033f333f0
def dS:=0xaaffaafaaaffaafa
def dT:=0xcccceeeecccceeee
def dU:=0xcf0fcf0f00000000
def dV:=0xf0f00f0ff0f00000
def dW:=0xf400f400f400f400
def dX:=0xff000f00ff000f00
def dY:=0xff00cc00ff00cc00
def dZ:=0xffaaaaaaffaaaaaa
def eA:=0xffff5050ffff5050
def eB:=0xffffc0c0ffffc0c0
def eC:=0xa0a00000a0a
def eD:=0x22aa00000000
def eE:=0xccfc0000ccfc
def eF:=0xff0f00000000
def eG:=0xc0c0c000c0c0c
def eH:=0xf00fff00f000f0
def eI:=0xffff0000ffff00
def eJ:=0xc000c000c000c00
def eK:=0xf0c0f0c0f0c0f0c
def eL:=0x2222222222222222
def eM:=0x22aa22aa00000000
def eN:=0x33f330f033f330f0
def eO:=0xc4c4c4c4c4c4c4c4
def eP:=0xcccc4444cccc4444
def eQ:=0xf0f000f0f0f000f0
def eR:=0xf0f00f0f00000000
def eS:=0xfafa0000fafa0000
def eT:=0xfafaf0f0fafaf0f0
def eU:=0xfcfcccccfcfccccc
def eV:=0xff33ff30ff33ff30
def eW:=0xffc0ffc0ffc0ffc0
def eX:=0xfffcfffcfffcfffc
def eY:=0xffff030fffff0000
def eZ:=0xffff3300ffff3300
def fA:=0xffffcf0fffff0000
def fB:=0xcf0f0000cc00
def fC:=0xf0fc0000f0fc
def fD:=0x40c0c00040c0c
def fE:=0xf0ffff00f000f0
def fF:=0xff0f0f00ff0000
def fG:=0xc000f0f0c000c00
def fH:=0xf00ff000f00ff00
def fI:=0xfcf0fcf00cc00cc
def fJ:=0xfff00f00fff00f0
def fK:=0x22aa000022aa22aa
def fL:=0x22aa020a22aa0000
def fM:=0x3333333033333330
def fN:=0x33ff00f033ff00f0
def fO:=0x3fff0f0f33ff0000
def fP:=0xa0a0a0a0aaaaaaaa
def fQ:=0xa2aaa2aaa2aaa2aa
def fR:=0xcc00cc0ccc00cc0c
def fS:=0xcccc0c0ccccc0000
def fT:=0xcfcf0f0fcccc0000
def fU:=0xdd55ffff00000000
def fV:=0xf0f0fcfcf0f0fcfc
def fW:=0xf0fcf000f0fcf000
def fX:=0xf0ff0000f0ff0000
def fY:=0xff000f00ff000000
def fZ:=0xff00ff0fff00f000
def gA:=0xfff000f0fff000f0
def gB:=0xffff0404ffff0404
def gC:=0xffff0a0affff0a0a
def gD:=0xfffff000ffffff00
def gE:=0xfffffcf0fffffcf0
def gF:=0x30f00000000
def gG:=0xa0a00000aaaa
def gH:=0xf4f40000f4f4
def gI:=0xf00f0000f00f0
def gJ:=0xcf00cc00cf00cc
def gK:=0xcf00cf00cc00cc
def gL:=0xf0ffff00000000
def gM:=0xffffff00000000
def gN:=0x3030f0f00000000
def gO:=0x3ff03ff00000000
def gP:=0x500ff000500ff00
def gQ:=0xc0c04040c0c0404
def gR:=0xfcf0fff00000000
def gS:=0x22aa20a022aa22aa
def gT:=0x33f3000033f30000
def gU:=0x33ff00cc33ff00cc
def gV:=0x4404440444044404
def gW:=0x5555005055550050
def gX:=0xa0f0a0f0a0f0a0f0
def gY:=0xaaaa8800aaaa8800
def gZ:=0xaaaaa0a0aaaaaaaa
def hA:=0xafafaaaaafafaaaa
def hB:=0xc0c0f0f0c0c0f0f0
def hC:=0xc0fcc0fcc0fcc0fc
def hD:=0xcc00fc00cc00fc00
def hE:=0xcc00fc00cc00ff00
def hF:=0xcccc00cccccc00cc
def hG:=0xcccc0404cccc0404
def hH:=0xcccc0f0fcccc0000
def hI:=0xcf0fcc00cf0fcc00
def hJ:=0xf000f0f0f000f0f0
def hK:=0xf000ff00f000ff00
def hL:=0xf000ff0ff000f000
def hM:=0xf0f05050f0f05050
def hN:=0xf0f0f2faf0f0f0f0
def hO:=0xf0fcf0ccf0fcf0cc
def hP:=0xf333f000ff33ff00
def hQ:=0xf4f0f4f0f4f0f4f0
def hR:=0xfbfbf0f0fbfbf0f0
def hS:=0xff00fa00ff00fa00
def hT:=0xff00ff0f00000000
def hU:=0xff0fff0cff0fff0c
def hV:=0xff0ffff0ff0ffff0
def hW:=0xfff3fff0fff3fff0
def hX:=0xffffa0f0ffffa0f0
def hY:=0xfffffcfcfffffcfc
def hZ:=0xf0000000f0
def iA:=0xc0c00000c0c
def iB:=0x20a0000022aa
def iC:=0x444400004444
def iD:=0x44cccc0044cccc
def iE:=0xc000f000c000f0
def iF:=0xcc0ccc00cc0ccc
def iG:=0xccc0cc00ccc0cc
def iH:=0xccffff00000000
def iI:=0xf0f0f000f0f0f0
def iJ:=0xf400f400f400f4
def iK:=0xff00fc00ff00fc
def iL:=0x4040c0c04040c0c
def iM:=0x505000005050000
def iN:=0xa0a0a0a00000000
def iO:=0xcff0c0c0cff0c0c
def iP:=0xf000f0f00000000
def iQ:=0xf030f030f030f00
def iR:=0xf0f0a0a0f0f0a0a
def iS:=0xf0f0c000f0f0c00
def iT:=0xfcf00cc0fcf00cc
def iU:=0xfcf0fcf00000000
def iV:=0xfff000000ff0000
def iW:=0xfff0ccc0fff0ccc
def iX:=0xfff0ff00fff0ff0
def iY:=0x20a020a022aa22aa
def iZ:=0x22aa20a022aa20a0
def jA:=0x3300ff003300ff00
def jB:=0x3333300033333000
def jC:=0x3333ffff00000000
def jD:=0x3f303f303f303f30
def jE:=0x3f330f003f330f00
def jF:=0x3f3f00003f3f0000
def jG:=0x3f3f0c0c3f3f0c0c
def jH:=0x4040404040404040
def jI:=0x4444040444440404
def jJ:=0x5500ff005500ff00
def jK:=0xa0a0aaaaa0a0aaaa
def jL:=0xaaa8aaa8aaa8aaa8
def jM:=0xaaaa0a0aaaaa0a0a
def jN:=0xaaaaaa0aaaaaaa0a
def jO:=0xaaffaaaaaaffaaaa
def jP:=0xc0ffc0c0c0ffc0c0
def jQ:=0xcc00cf00cc00cf00
def jR:=0xccccc4c4ccccc4c4
def jS:=0xccccffffcccccccc
def jT:=0xcf00cf00cc00cc00
def jU:=0xcfcccfcccfcccfcc
def jV:=0xf000fffff000f000
def jW:=0xf0f0c0c0f0f0c0c0
def jX:=0xf0ffc0ccf0ffc0cc
def jY:=0xf0fff0fcf0fff0fc
def jZ:=0xf2faf0f0f2faf0f0
def kA:=0xf300f000f300f000
def kB:=0xf3f30000f3f30000
def kC:=0xf3f3c0c0f3f3c0c0
def kD:=0xfaaafaaafaaafaaa
def kE:=0xfcfcf4f4fcfcf4f4
def kF:=0xff0fff0ff000f000
def kG:=0xff0fff0ffc00fc00
def kH:=0xff330f03ff330000
def kI:=0xfff3f0f0fff3f0f0
def kJ:=0xfff3ff00fff3ff00
def kK:=0xffff0044ffff0044
def kL:=0xffff3030ffff3030
def kM:=0xffff30f0ffff30f0
def kN:=0xffffccfcffffccfc
def kO:=0xffffcfcfffff0000
def kP:=0x3c3c00003c3c
def kQ:=0xcc000000cc00
def kR:=0xfaaa0000faaa
def kS:=0xf0000000f0000
def kT:=0xf0f00000f0f00
def kU:=0x44044400440444
def kV:=0x55005000550050
def kW:=0x8800aa008800aa
def kX:=0xaa0a0a00aa0000
def kY:=0xc000c000c000c0
def kZ:=0xc0f0f000c0f0f0
def lA:=0xcc000c00cc000c
def lB:=0xcc00c000cc00c0
def lC:=0xcf000f00cc0000
def lD:=0xf000fc00f000fc
def lE:=0xf0aafa00f0aafa
def lF:=0xf0ccfc00f0ccfc
def lG:=0xf4f4f400f4f4f4
def lH:=0xf500f000f500f0
def lI:=0xfa00f000fa00f0
def lJ:=0xfafafa00fafafa
def lK:=0xfc00cc00fc00cc
def lL:=0xff00c000ff00c0
def lM:=0xff00fa00ff00fa
def lN:=0x20a020a020a020a
def lO:=0x300030003000300
def lP:=0x3ff000003ff0000
def lQ:=0x3ff030f03ff0000
def lR:=0x400ff000400ff00
def lS:=0x404f4f40404f4f4
def lT:=0x444044404440444
def lU:=0x500050005000500
def lV:=0x808080808080808
def lW:=0xa0a0f0a0a0a0f0a
def lX:=0xc000f0f00000000
def lY:=0xc0c0f0f0c0c0c00
def lZ:=0xc0cc0c00c0cc0c0
def mA:=0xccc0ccc00cc00cc
def mB:=0xccc0fff00000000
def mC:=0xcf00cf00cf00cf0
def mD:=0xd050f0f00000000
def mE:=0xfcf0fcc0fcf0fcc
def mF:=0x20a020a020a020a0
def mG:=0x20a022aa20a020a0
def mH:=0x22aa2aaa22aa2aaa
def mI:=0x22fa00f022fa00f0
def mJ:=0x2aaa2aaa2aaa2aaa
def mK:=0x2faf0f0f22aa0000
def mL:=0x3030f0f03030f0f0
def mM:=0x3333cccc3333cccc
def mN:=0x33f033f033f033f0
def mO:=0x33f333ff00000000
def mP:=0x33fc33fc33fc33fc
def mQ:=0x33ff330f33ff0000
def mR:=0x3f333f003f333f00
def mS:=0x4400440044004400
def mT:=0x4400ff004400ff00
def mU:=0x4444000044440000
def mV:=0x44444c4c44444c4c
def mW:=0x5454545454545454
def mX:=0x5500500055005000
def mY:=0x8888aaaa8888aaaa
def mZ:=0xa0a0a2a2a0a0a2a2
def nA:=0xa0a0a2aaa0a0a0a0
def nB:=0xa0a8a0a8a0a8a0a8
def nC:=0xa0a8a0aaa0a8a0aa
def nD:=0xa2a2a0a0a2a2a0a0
def nE:=0xaa00aaaaaa00aaaa
def nF:=0xaa22aa00aa22aa00
def nG:=0xaaa0aaa0aaa0aaa0
def nH:=0xaaaa00a0aaaa00a0
def nI:=0xaaaa0a00aaaa0a00
def nJ:=0xaaaaaaaa00000000
def nK:=0xaaaaf0f0aaaaf0f0
def nL:=0xaaaeaeaeaaaeaeae
def nM:=0xb0b0b0b0b0b0b0b0
def nN:=0xbbbb0000bbbb0000
def nO:=0xc000c000c000c000
def nP:=0xc0c00c0cc0c00c0c
def nQ:=0xc0c0c0ccc0c0c0cc
def nR:=0xc0c0ccccc0c0cccc
def nS:=0xc0ccc0c0c0ccc0c0
def nT:=0xcc00c000cc00c000
def nU:=0xcc00ccc0cc00cccc
def nV:=0xcc00cccccc00cccc
def nW:=0xcc00cf0f00000000
def nX:=0xcc00fcf0cc00fcf0
def nY:=0xcc0cccc0cc0cccc0
def nZ:=0xcc0cff0fcc00ff00
def oA:=0xccccccc0ccccccc0
def oB:=0xccccffccccccffcc
def oC:=0xccccffffcccccc00
def oD:=0xccfc00f0ccfc00f0
def oE:=0xccffc0f0ccffc0f0
def oF:=0xccffcc00ccffcc00
def oG:=0xcfcfcf00cfcfcf00
def oH:=0xcfcfcf0fcccccc00
def oI:=0xeeeeeeeeeeeeeeee
def oJ:=0xf000f030f000f030
def oK:=0xf000f0fcf000f0fc
def oL:=0xf000ffff00000000
def oM:=0xf030f000ff33ff00
def oN:=0xf0c0f0c0f0c0f0c0
def oO:=0xf0f03030f0f03030
def oP:=0xf0f0fffff0f0f000
def oQ:=0xf0fc0000f0fc0000
def oR:=0xf0fc00ccf0fc00cc
def oS:=0xf0ff000ff0ff0000
def oT:=0xf333f300f333f300
def oU:=0xf500f500f500f500
def oV:=0xfa00fa00fa00fa00
def oW:=0xfafaaaaafafaaaaa
def oX:=0xfbfb0000fbfb0000
def oY:=0xfcccfcccfcccfccc
def oZ:=0xfcf0fff0fcf0fff0
def pA:=0xfcfc00fcfcfc00fc
def pB:=0xfcfcfcf0fcfcfcf0
def pC:=0xff003300ff003300
def pD:=0xff005500ff005500
def pE:=0xff00ff0aff00ff0a
def pF:=0xff00ffccff00ffcc
def pG:=0xff040404ff040404
def pH:=0xff0f0f0fff000000
def pI:=0xff3f0f0fff330000
def pJ:=0xff3fff0fff33ff00
def pK:=0xffccccccffcccccc
def pL:=0xffccff00ffccff00
def pM:=0xfff00000fff00000
def pN:=0xfff0fcf0fff0fcf0
def pO:=0xfff0ffc0fff0ffc0
def pP:=0xfff3fcf0fff3fcf0
def pQ:=0xfffafafafffafafa
def pR:=0xffff00aaffff00aa
def pS:=0xffff0808ffff0808
def pT:=0xffff0ff0ffff0ff0
def pU:=0xffffa0a0ffffa0a0
def pV:=0xffffaafaffffaafa
def pW:=0xffffccc0ffffccc0
def pX:=0xfffff030fffff030
def pY:=0xffffffffcc00cc00
def pZ:=0xffffffffffff0000
def qA:=[d0,c8]
def qB:=[c8,d2]
def qC:=[b6,c8]
def qD:=[b6,d0]
def qE:=[e3,d2]
def qF:=[e7,d2]
def qG:=[c8,f3]
def qH:=[c8,e7]
def qI:=[d0,e3]
def qJ:=[d0,f3]
def qK:=[h0,d2]
def qL:=[g7,c8]
def qM:=[i6,c8]
def qN:=[b6,e3]
def qO:=[d0,h0]
def qP:=[d0,d2]
def qQ:=[l0,c8]
def qR:=[d0,e7]
def qS:=[k4,c8]
def qT:=[j8,d2]
def qU:=[c8,e3]
def qV:=[c9,b6]
def qW:=[c8,k7]
def qX:=[s1,c8]
def qY:=[c8,s6]
def qZ:=[p4,d2]
def rA:=[k7,e7]
def rB:=[p3,c8]
def rC:=[c8,j8]
def rD:=[s9,c8]
def rE:=[r4,d2]
def rF:=[b6,d2]
def rG:=[s3,c8]
def rH:=[c8,y6]
def rI:=[aE,c8]
def rJ:=[f3,j8]
def rK:=[h4,c8]
def rL:=[s8,c8]
def rM:=[c8,z0]
def rN:=[o4,c8]
def rO:=[aQ,d2]
def rP:=[d0,p4]
def rQ:=[i1,c8]
def rR:=[bR,d2]
def rS:=[b0,b6]
def rT:=[y0,c8]
def rU:=[d0,r4]
def rV:=[l1,c8]
def rW:=[b6,h0]
def rX:=[aH,d2]
def rY:=[dK,d2]
def rZ:=[b6,k4]
def sA:=[p9,c8]
def sB:=[g8,c8]
def sC:=[d0,k7]
def sD:=[aG,c8]
def sE:=[cT,c8]
def sF:=[s0,d0]
def sG:=[i1,d0]
def sH:=[b6,f3]
def sI:=[l9,d0]
def sJ:=[l9,c8]
def sK:=[l9,e3]
def sL:=[b6,p4]
def sM:=b6::qA
def sN:=d0::qB
def sO:=b6::qB
def sP:=c9::qD
def sQ:=c9::qC
def sR:=c8::qF
def sS:=d0::qG
def sT:=c8::qE
def sU:=d0::qH
def sV:=g7::qB
def sW:=b6::qI
def sX:=b6::qJ
def sY:=d0::qL
def sZ:=b6::qP
def tA:=b6::qO
def tB:=d0::qE
def tC:=i6::qB
def tD:=i1::qA
def tE:=h4::qA
def tF:=c8::qT
def tG:=c9::qN
def tH:=b6::qM
def tI:=d0::qK
def tJ:=l1::qA
def tK:=d0::qF
def tL:=c9::qA
def tM:=b0::qC
def tN:=d0::qW
def tO:=b6::qQ
def tP:=b6::qS
def tQ:=p9::qA
def tR:=d0::qX
def tS:=d0::qU
def tT:=d0::qY
def tU:=d6::qC
def tV:=e7::qE
def tW:=h4::qB
def tX:=b6::qR
def tY:=d0::qQ
def tZ:=b0::qV
def uA:=b6::qE
def uB:=l9::qA
def uC:=s3::qB
def uD:=d0::rC
def uE:=b6::qK
def uF:=c8::rE
def uG:=b6::rB
def uH:=d0::rA
def uI:=g8::qC
def uJ:=c9::rF
def uK:=b0::qA
def uL:=d0::rD
def uM:=d0::rJ
def uN:=b6::qG
def uO:=l9::qI
def uP:=c8::qK
def uQ:=d0::rI
def uR:=d0::qS
def uS:=b6::qU
def uT:=i1::qB
def uU:=d0::rG
def uV:=u8::qA
def uW:=d0::qZ
def uX:=b6::rN
def uY:=n9::qA
def uZ:=aN::qA
def vA:=p3::qH
def vB:=b6::qL
def vC:=d6::qN
def vD:=d0::rM
def vE:=b6::rP
def vF:=o4::qB
def vG:=s8::qB
def vH:=b0::qD
def vI:=b6::rU
def vJ:=s0::qA
def vK:=d0::rH
def vL:=w7::qO
def vM:=n8::qA
def vN:=d0::rL
def vO:=q2::qA
def vP:=bE::qA
def vQ:=b0::qR
def vR:=b6::qH
def vS:=g8::qA
def vT:=c9::qM
def vU:=u8::qI
def vV:=u4::qC
def vW:=b6::qZ
def vX:=b6::qX
def vY:=d0::qM
def vZ:=c8::rY
def wA:=bF::qB
def wB:=b6::sC
def wC:=b6::sE
def wD:=s0::qR
def wE:=k4::qH
def wF:=eT::qA
def wG:=e2::qV
def wH:=l5::qD
def wI:=c9::sB
def wJ:=b6::sI
def wK:=k6::qC
def wL:=aF::qB
def wM:=b6::rK
def wN:=b6::sK
def wO:=i1::qQ
def wP:=c9::sL
def wQ:=q2::qB
def wR:=c8::rX
def wS:=c8::rR
def wT:=[b6,h4,d0]
def wU:=s7::qD
def wV:=b6::sD
def wW:=b0::qH
def wX:=b6::qW
def wY:=l1::qR
def wZ:=c9::sG
def xA:=eR::qD
def xB:=c9::rW
def xC:=c9::rQ
def xD:=[b6,u8,c8]
def xE:=b6::sJ
def xF:=w2::qM
def xG:=cJ::qG
def xH:=[b6,d0,j8]
def xI:=o7::qD
def xJ:=bN::qA
def xK:=aP::qB
def xL:=c8::qZ
def xM:=j8::qE
def xN:=[b6,d0,g7]
def xO:=p9::qL
def xP:=[c9,b6,s0]
def xQ:=s5::qC
def xR:=hR::qA
def xS:=c9::rZ
def xT:=b6::sF
def xU:=b6::rV
def xV:=cE::qA
def xW:=dT::qD
def xX:=[c9,b6,cK]
def xY:=[b6,d0,fA]
def xZ:=[b6,d0,cV]
def yA:=d6::sH
def yB:=d6::qD
def yC:=d6::qV
def yD:=i1::qJ
def yE:=i8::qD
def yF:=[c9,b6,l0]
def yG:=cB::qC
def yH:=dV::qD
def yI:=b6::rG
def yJ:=[d0,aF,c8]
def yK:=w7::qA
def yL:=l9::qO
def yM:=[d0,c8,eY]
def yN:=[d0,f3,e7]
def yO:=dH::qB
def yP:=l0::qG
def yQ:=i6::qK
def yR:=n9::qJ
def yS:=[b6,d0,aH]
def yT:=g8::qD
def yU:=[d0,bG,c8]
def yV:=[d0,aP,c8]
def yW:=x9::qA
def yX:=dF::qB
def yY:=n9::qB
def yZ:=bP::qA
def zA:=g7::qG
def zB:=[d0,aO,c8]
def zC:=[c8,hY,d2]
def zD:=bG::qB
def zE:=aG::qB
def zF:=d0::qT
def zG:=eX::qB
def zH:=[c8,bH,d2]
def zI:=b6::sN
def zJ:=c9::sM
def zK:=b0::sM
def zL:=c9::sO
def zM:=b0::sP
def zN:=d0::sR
def zO:=b0::sQ
def zP:=b6::sS
def zQ:=d0::sV
def zR:=d0::sT
def zS:=b6::sU
def zT:=b6::sY
def zU:=h4::sN
def zV:=c9::sX
def zW:=c9::sW
def zX:=c9::sZ
def zY:=b6::tE
def zZ:=b6::tB
def A0:=c9::tA
def A1:=b6::tC
def A2:=b6::tK
def A3:=b0::tL
def A4:=b6::tI
def A5:=b6::sT
def A6:=i1::sN
def A7:=d0::tF
def A8:=b6::tN
def A9:=d6::sO
def B0:=b6::tS
def B1:=b6::tJ
def B2:=c9::tD
def B3:=b0::tU
def B4:=d6::sQ
def B5:=n9::sN
def B6:=b6::tR
def B7:=e2::sQ
def B8:=r2::sM
def B9:=b6::tT
def C0:=b6::tW
def C1:=b6::uB
def C2:=b0::sU
def C3:=d6::sM
def C4:=b6::tY
def C5:=b6::uD
def C6:=k1::tM
def C7:=g8::sO
def C8:=i8::sM
def C9:=d6::tG
def D0:=c9::uI
def D1:=c9::tH
def D2:=b6::tQ
def D3:=c9::tX
def D4:=c9::uA
def D5:=k6::sO
def D6:=x9::sN
def D7:=g8::sM
def D8:=e2::sP
def D9:=c9::tO
def E0:=b6::uO
def E1:=k6::sM
def E2:=b6::uQ
def E3:=d0::tV
def E4:=b6::sV
def E5:=b0::tG
def E6:=b6::uM
def E7:=q2::sN
def E8:=b6::sR
def E9:=y5::sM
def F0:=c9::sN
def F1:=b6::uV
def F3:=d0::uC
def F4:=b6::uR
def F5:=c9::tP
def F6:=c9::uX
def F7:=y9::sM
def F8:=b6::vD
def F9:=b6::vF
def G0:=d0::uF
def G1:=s7::sM
def G2:=c9::uG
def G4:=b0::tP
def G5:=b6::uF
def G6:=b6::uY
def G7:=b6::vN
def G8:=b6::vO
def G9:=b6::uT
def H0:=b6::tF
def H1:=aD::sN
def H2:=b6::uU
def H3:=cD::sM
def H4:=d0::uP
def H5:=b6::uW
def H6:=b6::vK
def H7:=l1::sU
def H8:=b0::vC
def H9:=c9::uE
def I0:=d6::tH
def I1:=b0::vT
def I2:=b6::vU
def I3:=i1::sS
def I4:=c9::vM
def I5:=d6::sP
def I6:=b6::uC
def I7:=n9::tB
def I8:=c9::uS
def I9:=d0::wA
def J0:=d0::vG
def J1:=b6::vJ
def J2:=e2::uJ
def J3:=b0::sW
def J4:=c9::vV
def J5:=b6::tD
def J6:=n8::sM
def J7:=u4::sM
def J8:=dD::sM
def J9:=d0::vZ
def K0:=d0::tC
def K1:=c9::wU
def K2:=c9::wB
def K3:=b0::uL
def K4:=c9::vI
def K5:=h2::tM
def K6:=b6::uH
def K7:=b0::xC
def K8:=c9::uN
def K9:=d6::sX
def L0:=dU::sM
def L1:=c9::vE
def L2:=c9::vW
def L3:=b6::tV
def L4:=o7::sO
def L5:=i8::sO
def L6:=c9::vX
def L7:=b6::vY
def L8:=d0::xK
def L9:=d0::wS
def M0:=bP::sN
def M1:=c9::wT
def M2:=c9::xN
def M3:=b6::vP
def M4:=c9::wV
def M5:=b0::uG
def M6:=t9::sM
def M7:=b0::tQ
def M8:=eO::sM
def M9:=c9::wY
def N0:=w4::sM
def N1:=b6::xV
def N2:=b6::uL
def N5:=c9::sU
def N6:=c9::vB
def N7:=c9::vR
def N8:=b0::yA
def N9:=s2::tA
def O0:=b0::wI
def O1:=b0::yE
def O2:=j2::sP
def O3:=b0::tD
def O4:=u7::sP
def O5:=s2::sM
def O6:=b0::wH
def O7:=c9::xA
def O8:=c9::vL
def O9:=c9::yH
def P0:=c9::sS
def P1:=b6::yJ
def P2:=b0::sO
def P3:=b6::vL
def P4:=b6::yL
def P5:=b6::yN
def P6:=b6::yQ
def P7:=d6::uE
def P8:=c9::xH
def P9:=c9::yS
def Q0:=c9::yT
def Q1:=b6::yU
def Q2:=b6::yV
def Q3:=l5::sM
def Q4:=b6::yZ
def Q5:=c9::tE
def Q6:=h4::sS
def Q7:=d0::zA
def Q8:=c9::vS
def Q9:=cB::sO
def R0:=d0::zC
def R1:=bO::sN
def R2:=b6::zF
def R3:=o4::tW
def R4:=d0::zH
def R5:=c9::hM::qA
def R6:=c9::vP
def R7:=c9::o7::qA
def R8:=[b6,d0,c8,gC]
def R9:=b0::wC
def S0:=b0::xP
def S1:=s5::sM
def S2:=b0::uZ
def S3:=b0::vA
def S4:=b0::uH
def S5:=b0::tJ
def S6:=g3::uK
def S7:=c9::uH
def S8:=dS::sQ
def S9:=eP::sM
def T0:=c9::wC
def T1:=b0::xS
def T2:=h2::uK
def T3:=b0::tX
def T4:=[b6,d0,c8,dJ]
def T5:=b0::vR
def T6:=[b0,c9,b6,e7]
def T7:=c9::wX
def T8:=c9::b6::rH
def T9:=b6::l1::qS
def U0:=[b6,d0,c8,gB]
def U1:=p9::tJ
def U2:=b6::wF
def U3:=b6::kD::qA
def U4:=b6::uZ
def U5:=b6::vA
def U6:=e2::xX
def U7:=[b0,l5,o7,d0]
def U8:=u7::tG
def U9:=[c9,b6,fZ,c8]
def V0:=r2::tH
def V1:=[b6,d0,aF,f3]
def V2:=b0::wZ
def V3:=q4::sM
def V4:=b0::yC
def V5:=c9::wJ
def V6:=b6::h4::qO
def V7:=b0::yB
def V8:=c9::yD
def V9:=[b0,c9,w2,c8]
def W0:=b6::wL
def W1:=l4::tZ
def W2:=c9::xF
def W3:=b0::d6::qM
def W4:=u7::sM
def W5:=l5::sW
def W6:=b0::c9::qJ
def W7:=c9::yI
def W8:=c9::wO
def W9:=c9::wN
def X0:=aZ::tG
def X1:=y5::tO
def X2:=g8::xD
def X3:=g8::xE
def X4:=g8::uN
def X5:=u4::uN
def X6:=b6::yK
def X7:=b6::yM
def X8:=[b6,d0,f3,h0]
def X9:=[b6,d0,h0,cV]
def Y0:=b6::yO
def Y1:=b6::yP
def Y2:=b6::yR
def Y3:=r2::tA
def Y4:=n9::tI
def Y5:=q2::tC
def Y6:=[c9,b6,o4,aQ]
def Y7:=l2::sP
def Y8:=bD::sM
def Y9:=g8::sW
def Z0:=g8::sY
def Z1:=b6::xJ
def Z2:=b6::o4::qA
def Z3:=[b6,d0,cI,c8]
def Z4:=[b6,d0,eW,c8]
def Z5:=b0::wP
def Z6:=d6::wP
def Z7:=c9::uT
def Z8:=i1::tT
def Z9:=d6::wK
def a0a:=d6::wM
def a0b:=c9::yG
def a0c:=[c9,b6,q2,d0]
def a0d:=b6::h4::qI
def a0e:=d6::tO
def a0f:=cC::sM
def a0g:=c9::b6::qY
def a0h:=fT::sM
def a0i:=b6::uP
def a0j:=b6::yY
def a0k:=d6::uJ
def a0m:=o7::sZ
def a0n:=b6::o4::rO
def a0o:=d0::s9::qE
def a0p:=[b6,d0,c8,h0]
def a0q:=bC::sP
def a0r:=cG::sN
def a0t:=p3::sR
def a0u:=aM::sN
def a0v:=d0::wL
def a0w:=h4::tI
def a0x:=bN::sN
def a0y:=b6::wQ
def a0z:=cH::sN
def a0A:=[d0,c8,kN,d2]
def a0B:=d0::dG::qB
def a0C:=b6::p3::qA
def a0D:=[d0,c8,cU,d2]
def a0E:=d0::wR
def a0F:=g7::tF
def a0G:=p3::sN
def a0H:=eU::sN
def a0I:=s0::tB
def a0J:=w5::sM
def a0K:=g7::sR
def a0L:=g7::sT
def a0M:=d0::zG
def a0N:=dX::sN
def a0O:=d0::aO::qB
def a0P:=cE::sN
def a0Q:=d0::zD
def a0R:=b0::zJ
def a0S:=c9::zI
def a0T:=b0::zL
def a0U:=c9::zP
def a0V:=b6::zN
def a0W:=b0::zI
def a0X:=b6::zQ
def a0Y:=b6::zU
def a0Z:=b6::zR
def a00:=c9::zT
def a01:=c9::zS
def a02:=e2::zJ
def a03:=d6::zJ
def a04:=b0::zX
def a05:=b0::zW
def a06:=b0::zV
def a07:=b0::B2
def a08:=c9::A2
def a09:=b6::A7
def a1a:=h2::zK
def a1b:=d6::zL
def a1c:=b0::B4
def a1d:=b0::A9
def a1e:=b0::A0
def a1f:=k6::zI
def a1g:=b6::A6
def a1h:=c9::B0
def a1i:=c9::zZ
def a1j:=c9::B9
def a1k:=b0::C3
def a1l:=c9::B6
def a1m:=c9::A8
def a1n:=b0::C8
def a1o:=c9::C1
def a1p:=c9::C4
def a1q:=g8::zI
def a1r:=c9::B1
def a1s:=c9::A4
def a1t:=e2::zL
def a1u:=b0::C9
def a1v:=i8::zI
def a1w:=c9::B8
def a1x:=c9::A5
def a1y:=d6::zI
def a1z:=c9::zY
def a1A:=b6::B5
def a1B:=c9::A1
def a1C:=b0::D2
def a1D:=b0::D3
def a1E:=b0::D1
def a1F:=c9::C7
def a1G:=c9::C5
def a1H:=b6::F3
def a1I:=g3::zK
def a1J:=b0::F6
def a1K:=b6::D6
def a1L:=b6::E3
def a1M:=b0::E1
def a1N:=d3::zO
def a1O:=c9::E9
def a1P:=c9::F7
def a1Q:=c9::F1
def a1R:=c9::E2
def a1S:=b6::G0
def a1T:=b6::E7
def a1U:=b0::F5
def a1V:=c9::D7
def a1W:=c9::E0
def a1X:=c9::E6
def a1Y:=b0::D0
def a1Z:=b0::F0
def a10:=l5::zI
def a11:=c9::F4
def a12:=c9::G1
def a13:=h2::C6
def a14:=c9::F8
def a15:=b0::I4
def a16:=b0::I5
def a17:=i5::zK
def a18:=c9::G8
def a19:=c9::E8
def a2a:=c9::F9
def a2b:=c9::zN
def a2c:=c9::H3
def a2d:=l2::zJ
def a2e:=o7::zI
def a2f:=c9::H5
def a2g:=b6::J0
def a2h:=g3::C2
def a2i:=b0::G2
def a2j:=b0::B1
def a2k:=j2::zM
def a2l:=b0::I0
def a2m:=c9::I2
def a2n:=i7::zM
def a2o:=l6::zK
def a2p:=d6::zY
def a2q:=i8::zJ
def a2r:=c9::A6
def a2s:=d3::A3
def a2t:=bM::zI
def a2u:=c9::H0
def a2v:=d6::C0
def a2w:=c9::J7
def a2x:=c9::J8
def a2y:=b6::J9
def a2z:=b6::H4
def a2A:=c9::E4
def a2B:=b6::I9
def a2C:=b6::K0
def a2D:=s7::zI
def a2E:=b0::K2
def a2F:=b0::K4
def a2G:=k1::zO
def a2H:=e2::A0
def a2I:=e9::B7
def a2J:=b0::D9
def a2K:=d6::A0
def a2L:=b0::L1
def a2M:=c9::G9
def a2N:=c9::J6
def a2O:=c9::C0
def a2P:=c9::G5
def a2Q:=c9::H2
def a2R:=d6::A5
def a2S:=c9::I6
def a2T:=b0::D4
def a2U:=b6::I7
def a2V:=b6::L8
def a2W:=n8::zI
def a2X:=b6::L9
def a2Y:=b6::H1
def a2Z:=c9::zQ
def a20:=w6::zI
def a21:=b6::M0
def a22:=b0::K1
def a23:=bW::zK
def a24:=dB::zJ
def a25:=b0::M4
def a26:=i9::zO
def a27:=g3::C6
def a28:=b0::N0
def a29:=s5::zO
def a3a:=b0::A8
def a3b:=b0::zS
def a3c:=c9::H6
def a3d:=s4::D8
def a3e:=v2::D8
def a3f:=e2::O2
def a3g:=t8::zM
def a3h:=b0::O4
def a3i:=c9::O5
def a3j:=d3::K7
def a3k:=b0::O8
def a3l:=b0::P0
def a3m:=c9::P5
def a3n:=b0::K9
def a3o:=l4::B3
def a3p:=b0::P7
def a3q:=l4::zK
def a3r:=b0::A4
def a3s:=b0::J4
def a3t:=b0::P9
def a3u:=c9::I3
def a3v:=b0::Q0
def a3w:=c9::Q2
def a3x:=b0::zY
def a3y:=b0::Q3
def a3z:=c9::D5
def a3A:=b0::D5
def a3B:=d3::zM
def a3C:=b0::zZ
def a3D:=b0::A1
def a3E:=d6::A1
def a3F:=b0::Q8
def a3G:=d6::I8
def a3H:=i1::zN
def a3I:=g8::E4
def a3J:=d6::D4
def a3K:=b6::R0
def a3L:=c9::G7
def a3M:=c9::J5
def a3N:=s7::A2
def a3O:=cC::zI
def a3P:=c9::R2
def a3Q:=b6::R3
def a3R:=i2::zM
def a3S:=b0::M2
def a3T:=b0::R5
def a3U:=b0::R6
def a3V:=jO::zJ
def a3W:=b0::R7
def a3X:=w5::zJ
def a3Y:=s5::zJ
def a3Z:=l3::zK
def a30:=b0::M9
def a31:=h2::G4
def a32:=b0::T4
def a33:=h2::C2
def a34:=b0::T7
def a35:=b0::T8
def a36:=k1::zK
def a37:=q7::zK
def a38:=b0::J1
def a39:=b0::U0
def a4a:=b0::H6
def a4b:=b0::H7
def a4c:=b0::N5
def a4d:=c9::K6
def a4e:=c9::H7
def a4f:=b0::N6
def a4g:=b0::D7
def a4h:=c9::N1
def a4i:=c9::N2
def a4j:=i9::B7
def a4k:=i4::B3
def a4l:=t2::A3
def a4m:=e2::V3
def a4n:=e2::D0
def a4o:=cZ::zK
def a4p:=e2::zV
def a4q:=b0::V8
def a4r:=b0::O7
def a4s:=d3::B3
def a4t:=d3::O0
def a4u:=v2::J2
def a4v:=d3::B7
def a4w:=d3::I1
def a4x:=b0::W2
def a4y:=b0::W4
def a4z:=b0::W5
def a4A:=b0::W8
def a4B:=u7::zJ
def a4C:=c9::X1
def a4D:=c9::X2
def a4E:=c9::X3
def a4F:=c9::X4
def a4G:=c9::X5
def a4H:=c9::P3
def a4I:=c9::P4
def a4J:=c9::Y0
def a4K:=c9::Y1
def a4L:=b0::zP
def a4M:=b0::P8
def a4N:=b6::Y4
def a4O:=b6::Y5
def a4P:=e2::zX
def a4Q:=b0::Y6
def a4R:=b0::Y7
def a4S:=r0::A3
def a4T:=x8::zJ
def a4U:=d6::D0
def a4V:=d6::G7
def a4W:=w1::zJ
def a4X:=c9::Y8
def a4Y:=c9::Z0
def a4Z:=c9::Z1
def a40:=c9::Z2
def a41:=c9::Z3
def a42:=c9::Q1
def a43:=c9::Z4
def a44:=b0::Z6
def a45:=b0::Z7
def a46:=c9::Z8
def a47:=b0::Z9
def a48:=b0::a0a
def a49:=i5::J3
def a5a:=b0::L2
def a5b:=b0::a0e
def a5c:=d6::zP
def a5d:=c9::a0h
def a5e:=l4::zO
def a5f:=b0::H9
def a5g:=b0::L5
def a5h:=b0::a0k
def a5i:=d6::G6
def a5j:=b0::Q5
def a5k:=d6::zV
def a5l:=c9::L3
def a5m:=d6::D5
def a5n:=bC::zJ
def a5o:=aZ::zJ
def a5p:=c9::L0
def a5q:=g8::E8
def a5r:=b6::a0t
def a5s:=b6::a0u
def a5t:=b6::a0v
def a5u:=b6::a0w
def a5v:=w1::zI
def a5w:=b6::a0x
def a5x:=w2::A1
def a5y:=b6::a0z
def a5z:=b6::a0A
def a5A:=b6::a0B
def a5B:=y2::zJ
def a5C:=c9::a0C
def a5D:=c9::zU
def a5E:=z6::zL
def a5F:=b6::a0D
def a5G:=b6::a0E
def a5H:=dC::zJ
def a5I:=b6::a0G
def a5J:=b6::a0H
def a5K:=b6::a0I
def a5L:=d0::a0K
def a5M:=h4::zR
def a5N:=h4::zN
def a5O:=b6::a0M
def a5P:=b6::a0N
def a5Q:=b6::R4
def a5R:=b6::a0P
def a5S:=b6::R1
def a5T:=b6::a0Q
def a5U:=b0::a0S
def a5V:=d3::a0R
def a5W:=c9::a0V
def a5X:=c9::a0X
def a5Y:=b0::a00
def a5Z:=b0::a0U
def a50:=b0::a03
def a51:=c9::a0Z
def a52:=b0::a01
def a53:=b0::a1b
def a54:=e2::a0S
def a55:=d6::a0S
def a56:=c9::a0Y
def a57:=b0::a1v
def a58:=b0::a08
def a59:=b0::a1i
def a6a:=b0::a1j
def a6b:=c9::a09
def a6c:=b0::a1l
def a6d:=b0::a1f
def a6e:=b0::a1s
def a6f:=b0::a1r
def a6g:=b0::a1h
def a6h:=i5::a0W
def a6i:=b0::a1y
def a6j:=b0::a1p
def a6k:=b0::a1z
def a6l:=c9::a1g
def a6m:=c9::a1q
def a6n:=b0::a1m
def a6o:=b0::a1B
def a6p:=l4::a0R
def a6q:=b0::a1V
def a6r:=b0::a1w
def a6s:=d3::a07
def a6t:=c9::a1K
def a6u:=c9::a1H
def a6v:=c9::a1L
def a6w:=i4::a0T
def a6x:=b0::a1G
def a6y:=b0::a12
def a6z:=e9::a0R
def a6A:=d3::a1E
def a6B:=aI::a0R
def a6C:=i3::a06
def a6D:=b0::a1F
def a6E:=b0::a2a
def a6F:=b0::a1o
def a6G:=c9::a1A
def a6H:=c9::a1S
def a6I:=b0::a0Y
def a6J:=b0::a2d
def a6K:=b0::a10
def a6L:=c9::a1T
def a6M:=b0::a2f
def a6N:=l2::a0S
def a6O:=b0::a11
def a6P:=b0::a2q
def a6Q:=b0::a1O
def a6R:=b0::a2w
def a6S:=b0::a2b
def a6T:=b0::a1P
def a6U:=b0::a1R
def a6V:=b0::a1Q
def a6W:=i3::a0R
def a6X:=c9::a2D
def a6Y:=i2::a0R
def a6Z:=b0::a2K
def a60:=b0::a2p
def a61:=y8::a0W
def a62:=b0::a2r
def a63:=bA::a04
def a64:=d3::a17
def a65:=cO::a0R
def a66:=b0::a1X
def a67:=i2::a0T
def a68:=b0::a2M
def a69:=b0::a2N
def a7a:=b0::a2v
def a7b:=b0::a1x
def a7c:=b0::a2Q
def a7d:=c9::a2y
def a7e:=b0::a0Z
def a7f:=r0::a0R
def a7g:=b0::a2A
def a7h:=b0::a2c
def a7i:=c9::a2e
def a7j:=d6::a1x
def a7k:=c9::a2z
def a7l:=bJ::a0R
def a7m:=c9::a2B
def a7n:=q7::a0R
def a7o:=j9::a0R
def a7p:=b0::a3u
def a7q:=e9::a1c
def a7r:=e2::a01
def a7s:=j2::a16
def a7t:=b0::a3w
def a7u:=d3::a02
def a7v:=i4::a1N
def a7w:=d3::a15
def a7x:=i5::a1d
def a7y:=d3::a1c
def a7z:=b0::a1W
def a7A:=b0::a14
def a7B:=i5::a3D
def a7C:=l6::a0W
def a7D:=b0::a2u
def a7E:=b0::a2R
def a7F:=b0::a3J
def a7G:=g3::a0R
def a7H:=l6::a0R
def a7I:=d6::a01
def a7J:=b0::a3L
def a7K:=b0::a2Z
def a7L:=b0::a3M
def a7M:=b0::a18
def a7N:=b0::a2x
def a7O:=dO::a0R
def a7P:=c9::a3N
def a7Q:=d6::a0Y
def a7R:=aS::a0R
def a7S:=c9::a2W
def a7T:=c9::a2g
def a7U:=e4::a0R
def a7V:=y1::a0R
def a7W:=u5::a0R
def a7X:=w3::a0R
def a7Y:=l8::a0R
def a7Z:=y7::a0R
def a70:=aB::a0R
def a71:=aK::a0R
def a72:=b0::a3X
def a73:=b0::a4h
def a74:=b0::a4i
def a75:=e2::a0U
def a76:=t8::a0R
def a77:=e2::a03
def a78:=w0::a0R
def a79:=aJ::a0R
def a8a:=b0::a4T
def a8b:=b0::a4U
def a8c:=b0::a4V
def a8d:=b0::a4W
def a8e:=b0::a4X
def a8f:=b0::a4Y
def a8g:=b0::a4Z
def a8h:=b0::a40
def a8i:=b0::a41
def a8j:=b0::a42
def a8k:=b0::a43
def a8l:=e2::a08
def a8m:=b0::a46
def a8n:=j3::a06
def a8o:=l7::a2s
def a8p:=d3::a1M
def a8q:=b0::a5c
def a8r:=q4::a0W
def a8s:=b0::a5d
def a8t:=d3::a3s
def a8u:=d3::a1J
def a8v:=d3::a2J
def a8w:=t2::a0T
def a8x:=b0::a2m
def a8y:=b0::a5i
def a8z:=d3::a5j
def a8A:=bY::a0W
def a8B:=b0::a3E
def a8C:=b0::a5k
def a8D:=d3::a3F
def a8E:=d6::a0U
def a8F:=d6::a2P
def a8G:=c9::a5q
def a8H:=c9::a5r
def a8I:=b0::a1q
def a8J:=b0::a5v
def a8K:=b0::a0V
def a8L:=b0::a2S
def a8M:=c9::a2V
def a8N:=f1::a0R
def a8O:=b0::a5B
def a8P:=b0::a5C
def a8Q:=j3::a04
def a8R:=b0::a3G
def a8S:=cY::a0W
def a8T:=b0::a2O
def a8U:=b0::a19
def a8V:=d6::a0V
def a8W:=b0::a3P
def a8X:=j2::a04
def a8Y:=b0::a5E
def a8Z:=c9::a20
def a80:=c9::a21
def a81:=c9::a2X
def a82:=c9::a5G
def a83:=b0::a5H
def a84:=c9::a3I
def a85:=c9::a5I
def a86:=c9::a2t
def a87:=b6::a5M
def a88:=c9::a5R
def a89:=c9::a5S
def a9a:=c9::a5T
def a9b:=b0::a5X
def a9c:=b0::a5W
def a9d:=b0::a55
def a9e:=b0::a51
def a9f:=b0::a6l
def a9g:=b0::a6m
def a9h:=b0::a56
def a9i:=b0::a6b
def a9j:=r0::a5U
def a9k:=b0::a6N
def a9l:=e9::a5U
def a9m:=i2::a5U
def a9n:=g3::a5U
def a9o:=d3::a6j
def a9p:=i3::a5U
def a9q:=f1::a5U
def a9r:=d3::a6W
def a9s:=d3::a6Q
def a9t:=d3::a6x
def a9u:=d3::a6g
def a9v:=b0::a6v
def a9w:=b0::a6L
def a9x:=l6::a5U
def a9y:=j3::a5U
def a9z:=cW::a5U
def a9A:=b0::a7I
def a9B:=d3::a5Y
def a9C:=l7::a5U
def a9D:=d3::a7N
def a9E:=d3::a5Z
def a9F:=b0::a7i
def a9G:=b0::a6t
def a9H:=b0::a6G
def a9I:=q4::a5U
def a9J:=b0::a7j
def a9K:=b0::a7S
def a9L:=b0::a7m
def a9M:=b0::a6u
def a9N:=b0::a6H
def a9O:=b0::a7T
def a9P:=b0::a6X
def a9Q:=b0::a8M
def a9R:=e4::a5Y
def a9S:=e9::a5V
def a9T:=e9::a6d
def a9U:=i4::a5U
def a9V:=i7::a5V
def a9W:=i7::a58
def a9X:=d3::a6k
def a9Y:=b0::a8V
def a9Z:=b0::a7P
def a90:=w8::a5U
def a91:=i5::a5U
def a92:=b0::a8Z
def a93:=b0::a80
def a94:=b0::a81
def a95:=b0::a82
def a96:=b0::a7k
def a97:=b0::a7Q
def a98:=d3::a83
def a99:=d3::a50
def b0a:=d3::a6R
def b0b:=b0::a84
def b0c:=b0::a85
def b0d:=j3::a59
def b0e:=i5::a7e
def b0f:=b0::a86
def b0g:=b0::a88
def b0h:=b0::a89
def b0i:=b0::a9a
def b0j:=i7::a5U
def b0k:=l8::a5Y
def b0l:=b0::c9::b6::d0::g7::qW
def b0m:=j9::a62
def b0n:=i4::a5V
def b0o:=i9::a53
def b0p:=w0::a5U
def b0q:=f1::a52
def b0r:=e9::a52
def b0s:=b0::l2::a01
def b0t:=b0::c9::g8::zS
def b0u:=[b0,c9,g8,b6,d0,c8,p4]
def b0v:=e4::a6z
def b0w:=e9::a6c
def b0x:=e9::a7g
def b0y:=e4::a8N
def b0z:=e4::a7G
def b0A:=e4::a6Y
def b0B:=e4::a50
def b0C:=bU::a5U
def b0D:=f1::a5V
def b0E:=f1::a6a
def b0F:=z5::a5U
def b0G:=eK::a5U
def b0H:=b0::x8::a0S
def b0I:=b0::c9::b6::d0::cI::qB
def b0J:=b0::l2::a1h
def b0K:=b0::d6::a1h
def b0L:=b0::c9::g8::C5
def b0M:=b0::c9::g8::B0
def b0N:=b0::c9::b6::d0::g7::rC
def b0O:=e9::a68
def b0P:=i4::a68
def b0Q:=j3::a5V
def b0R:=d3::fI::a0R
def b0S:=d3::a7f
def b0T:=d3::a6y
def b0U:=d3::a7L
def b0V:=d3::a52
def b0W:=l6::a8K
def b0X:=b0::hB::a0S
def b0Y:=b0::c9::hJ::zI
def b0Z:=b0::c9::n8::zN
def b00:=b0::c9::a3H
def b01:=i4::a8T
def b02:=i7::a8W
def b03:=d3::a72
def b04:=d3::a7J
def b05:=b0::a8F
def b06:=b0::d6::a19
def b07:=b0::i8::a5F
def b08:=b0::i8::a09
def b09:=b0::c9::a3O
def b1a:=b0::c9::b6::fV::sN
def b1b:=b0::c9::a3Q
def b1c:=b0::c9::a5A
def b1d:=[b0,c9,b6,d0,c8,eZ,d2]
def b1Y:=10995706271387654296
def b3Y:=[0,1,2]
def c0v:L N3:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem b1y:baseOK b1Y b3Y c0v=true:=by decide+kernel
def c0x:L SliceD:=[]
theorem b7h:∀ s∈c0x,SliceProp true b3Y b1Y s:=fun _ h=>by cases h
def c36:List (Nat×L N3):=[]
def b4q:Tabs:=(c36.map (mkCut true c0x),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem c2X:TabsP true b3Y b1Y b4q:=mkTabsP (cutsGood b7h (by decide+kernel)) (by decide+kernel)
def c2V:=[8,16,128]
def c2W:=[1,2,4,32,64]
def c0u:=toC16 b4q.cuts
def c0w:=toC16 (b4q.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b3Z:DagCfg true b3Y b1Y c0v b4q 0 0 31 3 5 32 1057 32767 c2V c2W c0u c0w:=mkDagCfg b1y c2X (by decide+kernel)
def b5S:L LN:=[[0,1,2,3]]
def b30:=[[0x3232323232323232,b0],[mW,c9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0z:LevelN true b1Y 1 b30:=levelStep_fast (nl:=0) (nx:=[]) (decHints b5S 0 []) b3Z (LevelN_nil true b1Y 0) rfl rfl (by decide+kernel)
def c0E:=toC16 b30
theorem c0C:2=b30.length:=rfl
def b31:=[[r0,b0,c9],[w3,b0,c9],[b0,c9,l1],[b0,c9,h4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0A:LevelN true b1Y 2 b31:=levelStep_fast (nl:=2) (nx:=c0E) (decHints b5S 2 [16]) b3Z c0z c0C rfl (by decide+kernel)
def c0F:=toC16 b31
theorem c0D:4=b31.length:=rfl
def c0y:=[tZ]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0B:LevelN true b1Y 3 c0y:=levelStep_fast (nl:=4) (nx:=c0F) (decHints b5S 4 [786]) b3Z c0A c0D rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b1J:LowN true b3Y b1Y 4:=lowSearch b1y c0B (by decide+kernel)
def b13:=1880844493789993498
def b32:=[0,1,2]
def c1b:L N3:=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem b1t:baseOK b13 b32 c1b=true:=by decide+kernel
def c1d:L SliceD:=[]
theorem b8A:∀ s∈c1d,SliceProp true b32 b13 s:=fun _ h=>by cases h
def c37:List (Nat×L N3):=[]
def b4D:Tabs:=(c37.map (mkCut true c1d),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem c3l:TabsP true b32 b13 b4D:=mkTabsP (cutsGood b8A (by decide+kernel)) (by decide+kernel)
def c3j:=[2,8,16]
def c3k:=[1,4,32,64,128]
def c1a:=toC16 b4D.cuts
def c1c:=toC16 (b4D.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b33:DagCfg true b32 b13 c1b b4D 0 0 31 3 5 32 1057 32767 c3j c3k c1a c1c:=mkDagCfg b1t c3l (by decide+kernel)
def b53:L LN:=[[0,1,2,3]]
def b34:=[[b0,nM],[0xeaeaeaeaeaeaeaea,b6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1f:LevelN true b13 1 b34:=levelStep_fast (nl:=0) (nx:=[]) (decHints b53 0 []) b33 (LevelN_nil true b13 0) rfl rfl (by decide+kernel)
def c1k:=toC16 b34
theorem c1i:2=b34.length:=rfl
def b35:=[r0::rS,h2::rS,[b0,l2,b6],[b0,oI,b6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1g:LevelN true b13 2 b35:=levelStep_fast (nl:=2) (nx:=c1k) (decHints b53 2 [16]) b33 c1f c1i rfl (by decide+kernel)
def c1l:=toC16 b35
theorem c1j:4=b35.length:=rfl
def c1e:=[tZ]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1h:LevelN true b13 3 c1e:=levelStep_fast (nl:=4) (nx:=c1l) (decHints b53 4 [531]) b33 c1g c1j rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b1w:LowN true b32 b13 4:=lowSearch b1t c1h (by decide+kernel)
def b16:=3182967604875373612
def b36:=[0,1,2]
def c1O:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem b18:baseOK b16 b36 c1O=true:=by decide+kernel
def c1Q:L SliceD:=[]
theorem c0j:∀ s∈c1Q,SliceProp true b36 b16 s:=fun _ h=>by cases h
def c38:List (Nat×L N3):=[]
def b4N:Tabs:=(c38.map (mkCut true c1Q),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem c3K:TabsP true b36 b16 b4N:=mkTabsP (cutsGood c0j (by decide+kernel)) (by decide+kernel)
def c3I:=[4,8,32]
def c3J:=[1,2,16,64,128]
def c1N:=toC16 b4N.cuts
def c1P:=toC16 (b4N.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b37:DagCfg true b36 b16 c1O b4N 0 0 31 3 5 32 1057 32767 c3I c3J c1N c1P:=mkDagCfg b18 c3K (by decide+kernel)
def b6q:L LN:=[[0,1,2,3]]
def b38:=[[c9,0xe0e0e0e0e0e0e0e0],[0xdcdcdcdcdcdcdcdc,b6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1S:LevelN true b16 1 b38:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6q 0 []) b37 (LevelN_nil true b16 0) rfl rfl (by decide+kernel)
def c1X:=toC16 b38
theorem c1V:2=b38.length:=rfl
def b39:=[eL::qV,w3::qV,aB::qV,[c9,oI,b6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1T:LevelN true b16 2 b39:=levelStep_fast (nl:=2) (nx:=c1X) (decHints b6q 2 [1]) b37 c1S c1V rfl (by decide+kernel)
def c1Y:=toC16 b39
theorem c1W:4=b39.length:=rfl
def c1R:=[tZ]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1U:LevelN true b16 3 c1R:=levelStep_fast (nl:=4) (nx:=c1Y) (decHints b6q 4 [0x1203]) b37 c1T c1W rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b3m:LowN true b36 b16 4:=lowSearch b18 c1U (by decide+kernel)
def b2o:=12442509728149187756
def b4a:=[0,1,2]
def c10:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem b1o:baseOK b2o b4a c10=true:=by decide+kernel
def c12:L SliceD:=[]
theorem c0k:∀ s∈c12,SliceProp true b4a b2o s:=fun _ h=>by cases h
def c39:List (Nat×L N3):=[]
def b4O:Tabs:=(c39.map (mkCut true c12),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem c3N:TabsP true b4a b2o b4O:=mkTabsP (cutsGood c0k (by decide+kernel)) (by decide+kernel)
def c3L:=[4,8,32,128]
def c3M:=[1,2,16,64]
def c1Z:=toC16 b4O.cuts
def c11:=toC16 (b4O.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c13:DagCfg true b4a b2o c10 b4O 0 0 15 4 4 16 4369 65535 c3L c3M c1Z c11:=mkDagCfg b1o c3N (by decide+kernel)
def c4a:L LN:=[]
def c14:=[tZ]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c15:LevelN true b2o 2 c14:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4a 0 []) c13 (LevelN_nil true b2o 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b1q:LowN true b4a b2o 3:=lowSearch b1o c15 (by decide+kernel)
def b17:=9404222468949967490
def b4b:=[0,1,2]
def c17:L N3:=[(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem b4P:baseOK b17 b4b c17=true:=by decide+kernel
def c2a:L SliceD:=[]
theorem c0l:∀ s∈c2a,SliceProp true b4b b17 s:=fun _ h=>by cases h
def c4b:List (Nat×L N3):=[]
def b4Q:Tabs:=(c4b.map (mkCut true c2a),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem c3Q:TabsP true b4b b17 b4Q:=mkTabsP (cutsGood c0l (by decide+kernel)) (by decide+kernel)
def c3O:=[2,128]
def c3P:=[1,4,8,16,32,64]
def c16:=toC16 b4Q.cuts
def c18:=toC16 (b4Q.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b4c:DagCfg true b4b b17 c17 b4Q 0 0 63 2 6 64 65 4095 c3O c3P c16 c18:=mkDagCfg b4P c3Q (by decide+kernel)
def b6r:L LN:=[[0,1,2,3]]
def b4d:=[[y7,aU],[eL,aB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2c:LevelN true b17 1 b4d:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6r 0 []) b4c (LevelN_nil true b17 0) rfl rfl (by decide+kernel)
def c2h:=toC16 b4d
theorem c2f:2=b4d.length:=rfl
def b4e:=[[y7,b0,c9],eL::rS,aU::rS,[aB,b0,c9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2d:LevelN true b17 2 b4e:=levelStep_fast (nl:=2) (nx:=c2h) (decHints b6r 4 [0x1010]) b4c c2c c2f rfl (by decide+kernel)
def c2i:=toC16 b4e
theorem c2g:4=b4e.length:=rfl
def c2b:=[tZ]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2e:LevelN true b17 3 c2b:=levelStep_fast (nl:=4) (nx:=c2i) (decHints b6r 4 [786]) b4c c2d c2g rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c19:LowN true b4b b17 4:=lowSearch b4P c2e (by decide+kernel)
def b19:=9403659510406480512
def b3n:=[0,1,2,3]
def c2k:L N3:=[(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b4R:baseOK b19 b3n c2k=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c2p:SliceProp true b3n b19 (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) b4R b1y b1J (by decide+kernel)
def b6s:L SliceD:=[(12297829382473034410,4,[1,2,3],false)]
theorem c0m:∀ s∈b6s,SliceProp true b3n b19 s:=fun s h=>by unfold b6s at h;rcases mc.mp h with rfl|h;exact c2p;cases h
def c4c:List (Nat×L N3):=[(0,[])]
def b4S:Tabs:=(c4c.map (mkCut true b6s),[],[[]],[7,9,15],[0,1,2,3,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem c3T:TabsP true b3n b19 b4S:=mkTabsP (cutsGood c0m (by decide+kernel)) (by decide+kernel)
def c3R:=[128,512,32768]
def c3S:=[1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384]
def c2j:=toC16 b4S.cuts
def c2l:=toC16 (b4S.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c2m:DagCfg true b3n b19 c2k b4S 1 1 8191 3 13 8192 67117057 549755813887 c3R c3S c2j c2l:=mkDagCfg b4R c3T (by decide+kernel)
def c4e:L LN:=[[0]]
def c2n:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2o:LevelN true b19 4 c2n:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4e 2 [0x7e0]) c2m (LevelN_nil true b19 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c4d:LowN true b3n b19 5:=lowSearch b4R c2o (by decide+kernel)
def b2q:=9845019008500271264
def b4f:=[0,1,2,3]
def c2r:L N3:=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem b4T:baseOK b2q b4f c2r=true:=by decide+kernel
def c2u:L SliceD:=[]
theorem c0n:∀ s∈c2u,SliceProp true b4f b2q s:=fun _ h=>by cases h
def c4f:List (Nat×L N3):=[]
def b4U:Tabs:=(c4f.map (mkCut true c2u),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem c3W:TabsP true b4f b2q b4U:=mkTabsP (cutsGood c0n (by decide+kernel)) (by decide+kernel)
def c3U:=[32,128,2048,32768]
def c3V:=[1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def c2q:=toC16 b4U.cuts
def c2s:=toC16 (b4U.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c2v:DagCfg true b4f b2q c2r b4U 0 0 4095 4 12 4096 68736258049 281474976710655 c3U c3V c2q c2s:=mkDagCfg b4T c3W (by decide+kernel)
def c4g:L LN:=[]
def c2w:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2x:LevelN true b2q 3 c2w:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4g 0 []) c2v (LevelN_nil true b2q 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c2t:LowN true b4f b2q 4:=lowSearch b4T c2x (by decide+kernel)
def b2a:=12310777428973234904
def b3o:=[0,1,2,3]
def c2z:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b2r:baseOK b2a b3o c2z=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c2E:SliceProp true b3o b2a (3689348814741910323,4,[0,3,2],false):=mkSlice (w:=0) b2r b1y b1J (by decide+kernel)
def b6t:L SliceD:=[(3689348814741910323,4,[0,3,2],false)]
theorem c0o:∀ s∈b6t,SliceProp true b3o b2a s:=fun s h=>by unfold b6t at h;rcases mc.mp h with rfl|h;exact c2E;cases h
def c4h:List (Nat×L N3):=[(0,[])]
def b4W:Tabs:=(c4h.map (mkCut true b6t),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem c3Z:TabsP true b3o b2a b4W:=mkTabsP (cutsGood c0o (by decide+kernel)) (by decide+kernel)
def c3X:=[8,16,64,128,512,2048,8192,32768]
def c3Y:=[1,2,4,32,256,1024,4096,16384]
def c2y:=toC16 b4W.cuts
def c2A:=toC16 (b4W.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c2B:DagCfg true b3o b2a c2z b4W 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c3X c3Y c2y c2A:=mkDagCfg b2r c3Z (by decide+kernel)
def c4i:L LN:=[[0]]
def c2C:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2D:LevelN true b2a 4 c2C:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4i 2 [0x5e0]) c2B (LevelN_nil true b2a 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4V:LowN true b3o b2a 5:=lowSearch b2r c2D (by decide+kernel)
def b2t:=12306273760625339080
def b4h:=[0,1,2,3]
def c2G:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b4g:baseOK b2t b4h c2G=true:=by decide+kernel
def c2I:L SliceD:=[]
theorem c0p:∀ s∈c2I,SliceProp true b4h b2t s:=fun _ h=>by cases h
def c4j:List (Nat×L N3):=[]
def b4X:Tabs:=(c4j.map (mkCut true c2I),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem c32:TabsP true b4h b2t b4X:=mkTabsP (cutsGood c0p (by decide+kernel)) (by decide+kernel)
def c30:=[8,64,128,512,2048,8192,32768]
def c31:=[1,2,4,16,32,256,1024,4096,16384]
def c2F:=toC16 b4X.cuts
def c2H:=toC16 (b4X.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c2J:DagCfg true b4h b2t c2G b4X 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) c30 c31 c2F c2H:=mkDagCfg b4g c32 (by decide+kernel)
def c4k:L LN:=[]
def c2K:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2L:LevelN true b2t 3 c2K:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4k 0 []) c2J (LevelN_nil true b2t 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6u:LowN true b4h b2t 4:=lowSearch b4g c2L (by decide+kernel)
def b2b:=9845581967043758242
def b3p:=[0,1,2,3]
def c2N:L N3:=[(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b2u:baseOK b2b b3p c2N=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c2S:SliceProp true b3p b2b (12297829382473034410,4,[3,2,1],true):=mkSlice (w:=1) b2u b1t b1w (by decide+kernel)
def b6v:L SliceD:=[(12297829382473034410,4,[3,2,1],true)]
theorem c0q:∀ s∈b6v,SliceProp true b3p b2b s:=fun s h=>by unfold b6v at h;rcases mc.mp h with rfl|h;exact c2S;cases h
def c4l:List (Nat×L N3):=[(0,[])]
def b4Z:Tabs:=(c4l.map (mkCut true b6v),[],[[]],[1,5,7,11,15],[0,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem c35:TabsP true b3p b2b b4Z:=mkTabsP (cutsGood c0q (by decide+kernel)) (by decide+kernel)
def c33:=[2,32,128,2048,32768]
def c34:=[1,4,8,16,64,256,512,1024,4096,8192,16384]
def c2M:=toC16 b4Z.cuts
def c2O:=toC16 (b4Z.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c2P:DagCfg true b3p b2b c2N b4Z 1 1 2047 5 11 2048 17600780175361 36028797018963967 c33 c34 c2M c2O:=mkDagCfg b2u c35 (by decide+kernel)
def c4m:L LN:=[[0]]
def c2Q:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2R:LevelN true b2b 4 c2Q:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4m 2 [0x7e0]) c2P (LevelN_nil true b2b 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4Y:LowN true b3p b2b 5:=lowSearch b2u c2R (by decide+kernel)
def b1r:=276975603395593176
def b1G:=[0,1,2,3]
def b6R:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem b1F:baseOK b1r b1G b6R=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7s:SliceProp true b1G b1r (6148914691236517205,4,[2,1,3],false):=mkSlice (w:=0) b1F b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7t:SliceProp true b1G b1r (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) b1F b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7u:SliceProp true b1G b1r (3689348814741910323,4,[3,0,2],false):=mkSlice (w:=0) b1F b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7v:SliceProp true b1G b1r (1085102592571150095,4,[0,3,1],false):=mkSlice (w:=0) b1F b18 b3m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7w:SliceProp true b1G b1r (71777214294589695,3,[1,2,0],false):=mkSlice (w:=0) b1F b1o b1q (by decide+kernel)
def b4s:L SliceD:=[(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[3,0,2],false),(1085102592571150095,4,[0,3,1],false),(71777214294589695,3,[1,2,0],false)]
theorem b5T:∀ s∈b4s,SliceProp true b1G b1r s:=fun s h=>by unfold b4s at h;rcases mc.mp h with rfl|h;exact b7s;rcases mc.mp h with rfl|h;exact b7t;rcases mc.mp h with rfl|h;exact b7u;rcases mc.mp h with rfl|h;exact b7v;rcases mc.mp h with rfl|h;exact b7w;cases h
def c2Y:List (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(4,[]),(3,[]),(2,[(1,0,1)]),(2,[(3,0,1)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(0,[(1,0,1)]),(0,[(3,1,2)]),(1,[(1,0,1)]),(1,[(3,1,2)])]
def b3t:Tabs:=(c2Y.map (mkCut true b4s),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem c0I:TabsP true b1G b1r b3t:=mkTabsP (cutsGood b5T (by decide+kernel)) (by decide+kernel)
def c0G:=[8,16,64,128,256,512]
def c0H:=[1,2,4,32,1024,2048,4096,8192,16384,32768]
def b7i:=toC16 b3t.cuts
def b7j:=toC16 (b3t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b2c:DagCfg true b1G b1r b6R b3t 13 13 1023 6 10 1024 1127000493261825 1152921504606846975 c0G c0H b7i b7j:=mkDagCfg b1F c0I (by decide+kernel)
def b3s:L LN:=[[0,3,1,2,4,13,14,5,6,15,23,7,8,16,17,18],[19,24,25,26,27,28,9,10,11,12,20,21,22]]
def b22:=[[c9,b6,0xfc54fc54fc54fc54,d0],[c9,b6,0xfca8fca8fca8fca8,d0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7l:LevelN true b1r 3 b22:=levelStep_fast (nl:=0) (nx:=[]) (decHints b3s 0 []) b2c (LevelN_nil true b1r 2) rfl rfl (by decide+kernel)
def b7x:=toC16 b22
theorem b7p:2=b22.length:=rfl
def b23:=[y1::M1,[y1,c9,b6,d0,s8],y1::M2,i4::zM,eK::zM,cY::zM,mW::M1,0xa8a8a8a8a8a8a8a8::M1,b0::c9::jU::qD,[b0,c9,b6,bO,d0],[b0,c9,b6,d0,eX],[b0,c9,h4,d0,g7],[b0,b6,h4,d0,s8],[c9,b6,h4,d0,k4],[c9,b6,d0,k4,s8],[c9,b6,d0,k4,g7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7m:LevelN true b1r 4 b23:=levelStep_fast (nl:=2) (nx:=b7x) (decHints b3s 12 [0x261320202050]) b2c b7l b7p rfl (by decide+kernel)
def b7y:=toC16 b23
theorem b7q:16=b23.length:=rfl
def b24:=[y1::sP,a3R,l6::zM,b0::M1,[b0,c9,b6,d0,s8],a3S,[c9,b6,d0,k4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7n:LevelN true b1r 5 b24:=levelStep_fast (nl:=16) (nx:=b7y) (decHints b3s 140 [0xb9118611b85829e0,0x1310c30010e21011,0xe210141e14eb114,0x1cb0e3411c131001,0x20fb04dbbb0e3131,0x7b4340e358b25b20,0x2069b12ba146b0e3,0x33b4a41311e37b20,0x4b3a346b20209ab3,0xb10b78b7440e1414,0x1e210bab13e2179,14]) b2c b7m b7q rfl (by decide+kernel)
def b7z:=toC16 b24
theorem b7r:7=b24.length:=rfl
def b7k:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7o:LevelN true b1r 6 b7k:=levelStep_fast (nl:=7) (nx:=b7z) (decHints b3s 26 [0x32505b2020202020,0x644b4933b3432b]) b2c b7n b7r rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4r:LowN true b1G b1r 7:=lowSearch b1F b7o (by decide+kernel)
def b1K:=12304021926451391168
def b2d:=[0,1,2,3]
def b6S:L N3:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b3u:baseOK b1K b2d b6S=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7F:SliceProp true b2d b1K (14757395258967641292,3,[0,2,3],false):=mkSlice (w:=2) b3u b1o b1q (by decide+kernel)
def b4t:L SliceD:=[(14757395258967641292,3,[0,2,3],false)]
theorem b5U:∀ s∈b4t,SliceProp true b2d b1K s:=fun s h=>by unfold b4t at h;rcases mc.mp h with rfl|h;exact b7F;cases h
def c2Z:List (Nat×L N3):=[(0,[])]
def b3v:Tabs:=(c2Z.map (mkCut true b4t),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem c0L:TabsP true b2d b1K b3v:=mkTabsP (cutsGood b5U (by decide+kernel)) (by decide+kernel)
def c0J:=[64,128,512,2048,8192,32768]
def c0K:=[1,2,4,8,16,32,256,1024,4096,16384]
def b7A:=toC16 b3v.cuts
def b7B:=toC16 (b3v.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b7C:DagCfg true b2d b1K b6S b3v 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 c0J c0K b7A b7B:=mkDagCfg b3u c0L (by decide+kernel)
def c21:L LN:=[[0]]
def b7D:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7E:LevelN true b1K 3 b7D:=levelStep_fast (nl:=0) (nx:=[]) (decHints c21 1 [0]) b7C (LevelN_nil true b1K 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c20:LowN true b2d b1K 4:=lowSearch b3u b7E (by decide+kernel)
def b1L:=11004713608083445944
def b2e:=[0,1,2,3]
def b6T:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem b3w:baseOK b1L b2e b6T=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7L:SliceProp true b2e b1L (17361641481138401520,4,[3,1,0],true):=mkSlice (w:=4) b3w b18 b3m (by decide+kernel)
def b4u:L SliceD:=[(17361641481138401520,4,[3,1,0],true)]
theorem b5V:∀ s∈b4u,SliceProp true b2e b1L s:=fun s h=>by unfold b4u at h;rcases mc.mp h with rfl|h;exact b7L;cases h
def c22:List (Nat×L N3):=[(0,[])]
def b3x:Tabs:=(c22.map (mkCut true b4u),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem c0O:TabsP true b2e b1L b3x:=mkTabsP (cutsGood b5V (by decide+kernel)) (by decide+kernel)
def c0M:=[8,16,32,128,2048,4096,32768]
def c0N:=[1,2,4,64,256,512,1024,8192,16384]
def b7G:=toC16 b3x.cuts
def b7H:=toC16 (b3x.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b7I:DagCfg true b2e b1L b6T b3x 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) c0M c0N b7G b7H:=mkDagCfg b3w c0O (by decide+kernel)
def c24:L LN:=[[0]]
def b7J:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7K:LevelN true b1L 4 b7J:=levelStep_fast (nl:=0) (nx:=[]) (decHints c24 2 [0x5e0]) b7I (LevelN_nil true b1L 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c23:LowN true b2e b1L 5:=lowSearch b3w b7K (by decide+kernel)
def b1Z:=16918030148870662856
def b2F:=[0,1,2,3]
def b6U:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b2f:baseOK b1Z b2F b6U=true:=by decide+kernel
def b6V:L SliceD:=[]
theorem b5W:∀ s∈b6V,SliceProp true b2F b1Z s:=fun _ h=>by cases h
def c25:List (Nat×L N3):=[]
def b3z:Tabs:=(c25.map (mkCut true b6V),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem c0R:TabsP true b2F b1Z b3z:=mkTabsP (cutsGood b5W (by decide+kernel)) (by decide+kernel)
def c0P:=[8,64,128,512,2048,8192,16384,32768]
def c0Q:=[1,2,4,16,32,256,1024,4096]
def b7M:=toC16 b3z.cuts
def b7N:=toC16 (b3z.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b7O:DagCfg true b2F b1Z b6U b3z 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c0P c0Q b7M b7N:=mkDagCfg b2f c0R (by decide+kernel)
def c26:L LN:=[]
def b7P:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7Q:LevelN true b1Z 3 b7P:=levelStep_fast (nl:=0) (nx:=[]) (decHints c26 0 []) b7O (LevelN_nil true b1Z 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b3y:LowN true b2F b1Z 4:=lowSearch b2f b7Q (by decide+kernel)
def b1u:=11002461773909498032
def b1N:=[0,1,2,3]
def b6W:L N3:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem b1M:baseOK b1u b1N b6W=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7Z:SliceProp true b1N b1u (17361641481138401520,4,[3,1,0],true):=mkSlice (w:=4) b1M b18 b3m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b70:SliceProp true b1N b1u (18374966859414961920,4,[0,1,2],false):=mkSlice (w:=8) b1M b1y b1J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b71:SliceProp true b1N b1u (12297829382473034410,3,[1,2,3],false):=mkSlice (w:=1) b1M b1o b1q (by decide+kernel)
def b4x:L SliceD:=[(17361641481138401520,4,[3,1,0],true),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false)]
theorem b5X:∀ s∈b4x,SliceProp true b1N b1u s:=fun s h=>by unfold b4x at h;rcases mc.mp h with rfl|h;exact b7Z;rcases mc.mp h with rfl|h;exact b70;rcases mc.mp h with rfl|h;exact b71;cases h
def c27:List (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def b3A:Tabs:=(c27.map (mkCut true b4x),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem c0U:TabsP true b1N b1u b3A:=mkTabsP (cutsGood b5X (by decide+kernel)) (by decide+kernel)
def c0S:=[16,32,128,2048,4096,32768]
def c0T:=[1,2,4,8,64,256,512,1024,8192,16384]
def b7R:=toC16 b3A.cuts
def b7S:=toC16 (b3A.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b25:DagCfg true b1N b1u b6W b3A 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 c0S c0T b7R b7S:=mkDagCfg b1M c0U (by decide+kernel)
def b4w:L LN:=[[0,1,2,5,3,4,6]]
def b26:=[[0x50f050f050f050f0,aW,b0,c9],aU::aW::qV]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7U:LevelN true b1u 3 b26:=levelStep_fast (nl:=0) (nx:=[]) (decHints b4w 0 []) b25 (LevelN_nil true b1u 2) rfl rfl (by decide+kernel)
def b72:=toC16 b26
theorem b7X:2=b26.length:=rfl
def b27:=[eL::zM,aU::zM,aW::tZ]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7V:LevelN true b1u 4 b27:=levelStep_fast (nl:=2) (nx:=b72) (decHints b4w 9 [0x242354113]) b25 b7U b7X rfl (by decide+kernel)
def b73:=toC16 b27
theorem b7Y:3=b27.length:=rfl
def b7T:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7W:LevelN true b1u 5 b7T:=levelStep_fast (nl:=3) (nx:=b73) (decHints b4w 16 [0x11e01e1611e02523,0x1e01e]) b25 b7V b7Y rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4v:LowN true b1N b1u 6:=lowSearch b1M b7W (by decide+kernel)
def b1H:=200976200024851146
def b11:=[0,1,2,3]
def b6X:L N3:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem b10:baseOK b1H b11 b6X=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8a:SliceProp true b11 b1H (12297829382473034410,3,[3,2,1],true):=mkSlice (w:=1) b10 b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8b:SliceProp true b11 b1H (71777214294589695,3,[1,0,2],false):=mkSlice (w:=0) b10 b1o b1q (by decide+kernel)
def b4z:L SliceD:=[(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem b5Y:∀ s∈b4z,SliceProp true b11 b1H s:=fun s h=>by unfold b4z at h;rcases mc.mp h with rfl|h;exact b8a;rcases mc.mp h with rfl|h;exact b8b;cases h
def c28:List (Nat×L N3):=[(0,[]),(1,[])]
def b3B:Tabs:=(c28.map (mkCut true b4z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem c0X:TabsP true b11 b1H b3B:=mkTabsP (cutsGood b5Y (by decide+kernel)) (by decide+kernel)
def c0V:=[2,8,64,128,512]
def c0W:=[1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def b74:=toC16 b3B.cuts
def b75:=toC16 (b3B.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b4m:DagCfg true b11 b1H b6X b3B 2 2 2047 5 11 2048 17600780175361 36028797018963967 c0V c0W b74 b75:=mkDagCfg b10 c0X (by decide+kernel)
def b6Y:L LN:=[[0,1,2,3]]
def b28:=[f1::tZ,y7::sP]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b77:LevelN true b1H 3 b28:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6Y 0 []) b4m (LevelN_nil true b1H 2) rfl rfl (by decide+kernel)
def b8c:=toC16 b28
theorem b79:2=b28.length:=rfl
def b76:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b78:LevelN true b1H 4 b76:=levelStep_fast (nl:=2) (nx:=b8c) (decHints b6Y 4 [0x2130]) b4m b77 b79 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4y:LowN true b11 b1H 5:=lowSearch b10 b78 (by decide+kernel)
def b12:=12154274953883855020
def b2G:=[0,1,2,3]
def b6Z:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem b3C:baseOK b12 b2G b6Z=true:=by decide+kernel
def b61:L SliceD:=[]
theorem b5Z:∀ s∈b61,SliceProp true b2G b12 s:=fun _ h=>by cases h
def c29:List (Nat×L N3):=[]
def b3D:Tabs:=(c29.map (mkCut true b61),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem c00:TabsP true b2G b12 b3D:=mkTabsP (cutsGood b5Z (by decide+kernel)) (by decide+kernel)
def c0Y:=[4,8,32,128,2048,8192,32768]
def c0Z:=[1,2,16,64,256,512,1024,4096,16384]
def b8d:=toC16 b3D.cuts
def b8e:=toC16 (b3D.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b8f:DagCfg true b2G b12 b6Z b3D 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) c0Y c0Z b8d b8e:=mkDagCfg b3C c00 (by decide+kernel)
def c3a:L LN:=[]
def b8g:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8h:LevelN true b12 3 b8g:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3a 0 []) b8f (LevelN_nil true b12 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b60:LowN true b2G b12 4:=lowSearch b3C b8h (by decide+kernel)
def b1O:=12311903346060208860
def b2g:=[0,1,2,3]
def b62:L N3:=[(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b3E:baseOK b1O b2g b62=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8n:SliceProp true b2g b1O (3689348814741910323,4,[0,3,2],false):=mkSlice (w:=0) b3E b1y b1J (by decide+kernel)
def b4A:L SliceD:=[(3689348814741910323,4,[0,3,2],false)]
theorem b50:∀ s∈b4A,SliceProp true b2g b1O s:=fun s h=>by unfold b4A at h;rcases mc.mp h with rfl|h;exact b8n;cases h
def c3b:List (Nat×L N3):=[(0,[])]
def b3F:Tabs:=(c3b.map (mkCut true b4A),[],[[]],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem c03:TabsP true b2g b1O b3F:=mkTabsP (cutsGood b50 (by decide+kernel)) (by decide+kernel)
def c01:=[4,8,16,64,128,512,2048,8192,32768]
def c02:=[1,2,32,256,1024,4096,16384]
def b8i:=toC16 b3F.cuts
def b8j:=toC16 (b3F.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b8k:DagCfg true b2g b1O b62 b3F 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) c01 c02 b8i b8j:=mkDagCfg b3E c03 (by decide+kernel)
def c3d:L LN:=[[0]]
def b8l:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8m:LevelN true b1O 4 b8l:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3d 2 [0x5e0]) b8k (LevelN_nil true b1O 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3c:LowN true b2g b1O 5:=lowSearch b3E b8m (by decide+kernel)
def b1P:=10991202603039758472
def b2h:=[0,1,2,3]
def b63:L N3:=[(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem b3G:baseOK b1P b2h b63=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8t:SliceProp true b2h b1P (17361641481138401520,4,[0,1,3],false):=mkSlice (w:=4) b3G b1y b1J (by decide+kernel)
def b4B:L SliceD:=[(17361641481138401520,4,[0,1,3],false)]
theorem b51:∀ s∈b4B,SliceProp true b2h b1P s:=fun s h=>by unfold b4B at h;rcases mc.mp h with rfl|h;exact b8t;cases h
def c3e:List (Nat×L N3):=[(0,[])]
def b3H:Tabs:=(c3e.map (mkCut true b4B),[],[[]],[3,7,11,12,15],[0,1,2,4,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem c06:TabsP true b2h b1P b3H:=mkTabsP (cutsGood b51 (by decide+kernel)) (by decide+kernel)
def c04:=[8,128,2048,4096,32768]
def c05:=[1,2,4,16,32,64,256,512,1024,8192,16384]
def b8o:=toC16 b3H.cuts
def b8p:=toC16 (b3H.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b8q:DagCfg true b2h b1P b63 b3H 1 1 2047 5 11 2048 17600780175361 36028797018963967 c04 c05 b8o b8p:=mkDagCfg b3G c06 (by decide+kernel)
def c3g:L LN:=[[0]]
def b8r:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8s:LevelN true b1P 4 b8r:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3g 2 [0xae0]) b8q (LevelN_nil true b1P 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3f:LowN true b2h b1P 5:=lowSearch b3G b8s (by decide+kernel)
def b1Q:=12305147843538365124
def b2i:=[0,1,2,3]
def b64:L N3:=[(0,2,3),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b2H:baseOK b1Q b2i b64=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8z:SliceProp true b2i b1Q (14757395258967641292,4,[3,2,0],true):=mkSlice (w:=2) b2H b1t b1w (by decide+kernel)
def b4C:L SliceD:=[(14757395258967641292,4,[3,2,0],true)]
theorem b52:∀ s∈b4C,SliceProp true b2i b1Q s:=fun s h=>by unfold b4C at h;rcases mc.mp h with rfl|h;exact b8z;cases h
def c3h:List (Nat×L N3):=[(0,[])]
def b3I:Tabs:=(c3h.map (mkCut true b4C),[],[[]],[2,6,7,9,11,13,15],[0,1,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem c09:TabsP true b2i b1Q b3I:=mkTabsP (cutsGood b52 (by decide+kernel)) (by decide+kernel)
def c07:=[4,64,128,512,2048,8192,32768]
def c08:=[1,2,8,16,32,256,1024,4096,16384]
def b8u:=toC16 b3I.cuts
def b8v:=toC16 (b3I.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b8w:DagCfg true b2i b1Q b64 b3I 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) c07 c08 b8u b8v:=mkDagCfg b2H c09 (by decide+kernel)
def c3i:L LN:=[[0]]
def b8x:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8y:LevelN true b1Q 4 b8x:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3i 2 [0x5e0]) b8w (LevelN_nil true b1Q 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b65:LowN true b2i b1Q 5:=lowSearch b2H b8y (by decide+kernel)
def b1R:=12162156373492672712
def b2j:=[0,1,2,3]
def b66:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem b14:baseOK b1R b2j b66=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8G:SliceProp true b2j b1R (17361641481138401520,3,[0,1,3],false):=mkSlice (w:=4) b14 b1o b1q (by decide+kernel)
def b4E:L SliceD:=[(17361641481138401520,3,[0,1,3],false)]
theorem b54:∀ s∈b4E,SliceProp true b2j b1R s:=fun s h=>by unfold b4E at h;rcases mc.mp h with rfl|h;exact b8G;cases h
def c3m:List (Nat×L N3):=[(0,[])]
def b3K:Tabs:=(c3m.map (mkCut true b4E),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem c1o:TabsP true b2j b1R b3K:=mkTabsP (cutsGood b54 (by decide+kernel)) (by decide+kernel)
def c1m:=[8,64,128,2048,8192,32768]
def c1n:=[1,2,4,16,32,256,512,1024,4096,16384]
def b8B:=toC16 b3K.cuts
def b8C:=toC16 (b3K.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b8D:DagCfg true b2j b1R b66 b3K 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 c1m c1n b8B b8C:=mkDagCfg b14 c1o (by decide+kernel)
def c3n:L LN:=[[0]]
def b8E:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8F:LevelN true b1R 4 b8E:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3n 2 [0]) b8D (LevelN_nil true b1R 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b3J:LowN true b2j b1R 5:=lowSearch b14 b8F (by decide+kernel)
def b15:=182961526633267850
def b2I:=[0,1,2,3]
def b67:L N3:=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem b3L:baseOK b15 b2I b67=true:=by decide+kernel
def b69:L SliceD:=[]
theorem b55:∀ s∈b69,SliceProp true b2I b15 s:=fun _ h=>by cases h
def c3o:List (Nat×L N3):=[]
def b3M:Tabs:=(c3o.map (mkCut true b69),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem c1r:TabsP true b2I b15 b3M:=mkTabsP (cutsGood b55 (by decide+kernel)) (by decide+kernel)
def c1p:=[2,8,128,512]
def c1q:=[1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def b8H:=toC16 b3M.cuts
def b8I:=toC16 (b3M.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b8J:DagCfg true b2I b15 b67 b3M 0 0 4095 4 12 4096 68736258049 281474976710655 c1p c1q b8H b8I:=mkDagCfg b3L c1r (by decide+kernel)
def c3p:L LN:=[]
def b8K:=[zM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8L:LevelN true b15 3 b8K:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3p 0 []) b8J (LevelN_nil true b15 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b68:LowN true b2I b15 4:=lowSearch b3L b8L (by decide+kernel)
def b1S:=12153153434843393192
def b2k:=[0,1,2,3,4]
def b7a:L N3:=[(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem b3N:baseOK b1S b2k b7a=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8R:SliceProp true b2k b1S (18374966859414961920,4,[0,1,2,4],false):=mkSlice (w:=8) b3N b3C b60 (by decide+kernel)
def b4F:L SliceD:=[(18374966859414961920,4,[0,1,2,4],false)]
theorem b56:∀ s∈b4F,SliceProp true b2k b1S s:=fun s h=>by unfold b4F at h;rcases mc.mp h with rfl|h;exact b8R;cases h
def c3q:List (Nat×L N3):=[(0,[])]
def b3O:Tabs:=(c3q.map (mkCut true b4F),[],[[]],[3,5,7,10,11,13,15,19,21,23,27,29,31],[0,1,2,4,6,8,9,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem c1u:TabsP true b2k b1S b3O:=mkTabsP (cutsGood b56 (by decide+kernel)) (by decide+kernel)
def c1s:=[8,32,128,1024,2048,8192,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def c1t:=[1,2,4,16,64,256,512,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def b8M:=toC16 b3O.cuts
def b8N:=toC16 (b3O.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b8O:DagCfg true b2k b1S b7a b3O 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) c1s c1t b8M b8N:=mkDagCfg b3N c1u (by decide+kernel)
def c3s:L LN:=[[0]]
def b8P:=[a0R]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8Q:LevelN true b1S 4 b8P:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3s 1 [0]) b8O (LevelN_nil true b1S 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3r:LowN true b2k b1S 5:=lowSearch b3N b8Q (by decide+kernel)
def b1T:=10991228956959092864
def b2l:=[0,1,2,3,4]
def b7b:L N3:=[(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem b3P:baseOK b1T b2l b7b=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8X:SliceProp true b2l b1T (18374966859414961920,6,[0,1,2,4],false):=mkSlice (w:=8) b3P b1M b4v (by decide+kernel)
def b4G:L SliceD:=[(18374966859414961920,6,[0,1,2,4],false)]
theorem b57:∀ s∈b4G,SliceProp true b2l b1T s:=fun s h=>by unfold b4G at h;rcases mc.mp h with rfl|h;exact b8X;cases h
def c3t:List (Nat×L N3):=[(0,[])]
def b3Q:Tabs:=(c3t.map (mkCut true b4G),[],[[]],[7,12,13,15,19,23,27,28,31],[0,1,2,3,4,5,6,8,9,10,11,14,16,17,18,20,21,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem c1x:TabsP true b2l b1T b3Q:=mkTabsP (cutsGood b57 (by decide+kernel)) (by decide+kernel)
def c1v:=[128,4096,8192,32768,524288,8388608,134217728,268435456,2147483648]
def c1w:=[1,2,4,8,16,32,64,256,512,1024,2048,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,536870912,1073741824]
def b8S:=toC16 b3Q.cuts
def b8T:=toC16 (b3Q.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b8U:DagCfg true b2l b1T b7b b3Q 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) c1v c1w b8S b8T:=mkDagCfg b3P c1x (by decide+kernel)
def c3v:L LN:=[[0]]
def b8V:=[a0R]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8W:LevelN true b1T 6 b8V:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3v 2 [0x1cfe0]) b8U (LevelN_nil true b1T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3u:LowN true b2l b1T 7:=lowSearch b3P b8W (by decide+kernel)
def b1j:=12154309691579353156
def b1l:=[0,1,2,3,4]
def b7c:L N3:=[(0,2,3),(1,0,2),(2,10,14),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem b1m:baseOK b1j b1l b7c=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9a:SliceProp true b1l b1j (14757395258967641292,7,[2,4,3,0],true):=mkSlice (w:=2) b1m b1F b4r (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9b:SliceProp true b1l b1j (71777214294589695,6,[4,0,1,2],false):=mkSlice (w:=0) b1m b1M b4v (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9c:SliceProp true b1l b1j (1085102592571150095,5,[1,0,4,3],false):=mkSlice (w:=0) b1m b2u b4Y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9d:SliceProp true b1l b1j (17361641481138401520,5,[0,1,3,4],false):=mkSlice (w:=4) b1m b2H b65 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9e:SliceProp true b1l b1j (18374966859414961920,5,[0,1,2,4],false):=mkSlice (w:=8) b1m b14 b3J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9f:SliceProp true b1l b1j (281470681808895,5,[1,3,2,0],false):=mkSlice (w:=0) b1m b2u b4Y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9g:SliceProp true b1l b1j (6148914691236517205,4,[1,2,3,4],false):=mkSlice (w:=0) b1m b3L b68 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9h:SliceProp true b1l b1j (12297829382473034410,4,[1,4,2,3],false):=mkSlice (w:=1) b1m b2f b3y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9i:SliceProp true b1l b1j (18446462603027742720,4,[0,1,2,3],false):=mkSlice (w:=16) b1m b3C b60 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9j:SliceProp true b1l b1j (868082074056920076,4,[3,4,0],true):=mkSlice (w:=2) b1m b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b59:SliceProp true b1l b1j (13889313184910721216,4,[4,3,0],true):=mkSlice (w:=6) b1m b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6a:SliceProp true b1l b1j (57421771435671756,4,[2,0,4],true):=mkSlice (w:=2) b1m b18 b3m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6b:SliceProp true b1l b1j (67555025218437360,4,[0,4,1],false):=mkSlice (w:=4) b1m b1y b1J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6c:SliceProp true b1l b1j (225176545447116,4,[0,2,3],true):=mkSlice (w:=2) b1m b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6d:SliceProp true b1l b1j (16557098929935,4,[1,0,3],false):=mkSlice (w:=0) b1m b4P c19 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6e:SliceProp true b1l b1j (4919131752989213764,3,[4,3,2],true):=mkSlice (w:=2) b1m b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6f:SliceProp true b1l b1j (17294086455919964160,3,[0,1,4],false):=mkSlice (w:=12) b1m b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6g:SliceProp true b1l b1j (71776119077928960,3,[0,1,2],false):=mkSlice (w:=16) b1m b1o b1q (by decide+kernel)
def b4H:L SliceD:=[(14757395258967641292,7,[2,4,3,0],true),(71777214294589695,6,[4,0,1,2],false),(1085102592571150095,5,[1,0,4,3],false),(17361641481138401520,5,[0,1,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,5,[1,3,2,0],false),(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,4,2,3],false),(18446462603027742720,4,[0,1,2,3],false),(868082074056920076,4,[3,4,0],true),(13889313184910721216,4,[4,3,0],true),(57421771435671756,4,[2,0,4],true),(67555025218437360,4,[0,4,1],false),(225176545447116,4,[0,2,3],true),(16557098929935,4,[1,0,3],false),(4919131752989213764,3,[4,3,2],true),(17294086455919964160,3,[0,1,4],false),(71776119077928960,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem b58:∀ s∈b4H,SliceProp true b1l b1j s:=fun s h=>by unfold b4H at h;rcases mc.mp h with rfl|h;exact b9a;rcases mc.mp h with rfl|h;exact b9b;rcases mc.mp h with rfl|h;exact b9c;rcases mc.mp h with rfl|h;exact b9d;rcases mc.mp h with rfl|h;exact b9e;rcases mc.mp h with rfl|h;exact b9f;rcases mc.mp h with rfl|h;exact b9g;rcases mc.mp h with rfl|h;exact b9h;rcases mc.mp h with rfl|h;exact b9i;rcases mc.mp h with rfl|h;exact b9j;rcases mc.mp h with rfl|h;exact b59;rcases mc.mp h with rfl|h;exact b6a;rcases mc.mp h with rfl|h;exact b6b;rcases mc.mp h with rfl|h;exact b6c;rcases mc.mp h with rfl|h;exact b6d;rcases mc.mp h with rfl|h;exact b6e;rcases mc.mp h with rfl|h;exact b6f;rcases mc.mp h with rfl|h;exact b6g;cases h
def c3w:List (Nat×L N3):=[(2,[]),(3,[]),(5,[]),(4,[]),(1,[]),(9,[]),(6,[]),(8,[]),(10,[]),(7,[]),(14,[]),(0,[]),(12,[]),(13,[]),(17,[]),(11,[]),(15,[]),(16,[]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(1,1,2)]),(1,[(0,0,1)]),(1,[(0,0,3)]),(1,[(2,0,1)]),(9,[(3,1,2)]),(12,[(3,1,2)]),(0,[(1,2,1),(3,3,4)]),(0,[(1,3,2),(2,4,1)]),(9,[(1,0,1)]),(0,[(2,3,2),(1,4,1)]),(1,[(0,0,3),(0,0,1)])]
def b3R:Tabs:=(c3w.map (mkCut true b4H),[],[[]],[2,6,11,14,15,18,19,21,23,27,29,31],[0,1,3,4,5,7,8,9,10,12,13,16,17,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem c1A:TabsP true b1l b1j b3R:=mkTabsP (cutsGood b58 (by decide+kernel)) (by decide+kernel)
def c1y:=[4,64,2048,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648]
def c1z:=[1,2,8,16,32,128,256,512,1024,4096,8192,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def b8Y:=toC16 b3R.cuts
def b8Z:=toC16 (b3R.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b1X:DagCfg true b1l b1j b7c b3R 33 33 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) c1y c1z b8Y b8Z:=mkDagCfg b1m c1A (by decide+kernel)
def b2J:L LN:=[[0,2,1,3,5,10,7,8,6,4,13,12,9,14,11,16],[15,17,18,19,33,34,41,35,39,20,36,38,40,44,50,21],[42,43,45,46,47,48,49,51,22,23,24,25,26,37,52,53],[54,55,27,28,29,62,63,67,68,74,75,76,81,30,31,32],[56,57,58,59,60,61,64,65,66,69,70,71,72,73,77,78],[79,80,82,83,84,85,86,87]]
def b29:=[[l8,bW,b0,bE,d0],t4::bW::vH]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b81:LevelN true b1j 4 b29:=levelStep_fast (nl:=0) (nx:=[]) (decHints b2J 0 []) b1X (LevelN_nil true b1j 3) rfl rfl (by decide+kernel)
def b9k:=toC16 b29
theorem b86:2=b29.length:=rfl
def b3a:=[l8::bW::vH,l8::cP::zJ,[l8,b0,c9,s7,bE,d0],[l8,b0,c9,s7,l1,d0],l8::b0::c9::0xf0f0aaaaf0f0aaaa::qD,j9::aC::zM,[u5,b0,c9,s7,d0],t4::a22,y1::a23,y1::a24,0xaaf0fa00aaf0fa::a0R,bW::b0::F4,0xf0affaa0f0affaa::a0R,0x5555aaaa5555aaaa::zM,0x5a5a5a5a5a5a5a5a::A3,nG::a1m,jM::a11,aC::a22,b0::c9::hM::uR,b0::c9::b6::0xf0fa00aaf0fa00aa::qA,[b0,c9,b6,d0,0xffaa0f0affaa0f0a,c8],[b0,c9,b6,d0,0xfff05550fff05550,c8],[b0,c9,b6,d0,0xfff0aaa0fff0aaa0,c8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b82:LevelN true b1j 5 b3a:=levelStep_fast (nl:=2) (nx:=b9k) (decHints b2J 41 [0x761559b32aa59b11,0xb17023ab55775722,0x2040f144aa6b0a]) b1X b81 b86 rfl (by decide+kernel)
def b9l:=toC16 b3a
theorem b87:23=b3a.length:=rfl
def b3b:=[l8::j9::zM,l8::q7::zM,l8::a22,l8::a3T,l8::b0::c9::M3,l8::a6f,l8::a6O,b0k,l8::a2E,l8::a3U,j9::a7V,j9::a6O,j9::a05,u5::zM,a7W,t4::a0R,bT::a0R,y1::a7X,y1::a7n,y1::a6y,y1::a6n,y7::w3::A3,y7::a6n,0xa0aaaaa0a0aaaaa::a0R,a23,iR::a6n,l7::A3,cP::a0R,0x5555550055555500::a0R,aB::a6O,aB::b0::c9::tJ,jK::a0R,nE::a0R,nG::a0R,aK::a6O,aK::a2E,jM::a0R,aC::a0R,b0::a24,b0::a3V,b0::hA::zJ,b0::c9::s7::F4,b0::c9::s7::sW,b0::c9::s7::tJ,a3T,a3W,[b0,c9,b6,eS,d0],b0::c9::b6::oW::qA,b0l,[b0,c9,b6,d0,c8,pR],b0::c9::R8,[b0,c9,b6,0xff50ff50ff50ff50,c8],[b0,c9,b6,cK,c8],a25,a3U]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b83:LevelN true b1j 6 b3b:=levelStep_fast (nl:=23) (nx:=b9l) (decHints b2J 1077 [0x2b62261d61160e26,0x81d2b111d0e61b66,0x1aa51a18188118c1,0x6b6b50e2cb12daa1,0xea59b1a115fb11b,0x584b440e82b51161,0xb2b60e8682b82b82,0x616cb052860e5654,0x2ec39cc0b61fb502,0x81161ab85d228390,0x86564b4b2b110118,0x80b82b80584b870e,0x6cb64b4b2b60e86,0xbc1b619385c306c,0x29966911616b4d03,0xf6b0b60c0b6b292,0x6561b61162265562,0xe70b60b6db2e2767,0x71e21b0b1b0b1e21,0xe20744610011e23e,0xe71b665229339061,0x156651e2db627660,0x133102209d446199,0x3361c69d32b1b633,0x102207446861b8,0x30b3322673765221,0xb102033d01b2b1b9,0x9c020dfc93bb5b6,0x54400402052240,0x211293392e0801e4,0xe02e410e40110080,0xbb2c7d1e01e13e41,0x201e15e019b1e17d,0x56651e31e700fe26,0x47221e376671e373,0x6131b0e033022074,0x7ab1b1e31b227716,0x2208d441b330b33,0x66331b8d19913113,0x4509c2004200b30d,0x2074481e24424004,0xe27801109339081e,0x811227727110b880,0x3581e11e30220a44,0x220744822513a113,0xc332278186130030,0xc1b0e1812b93378a,0x1b51b0ea111b88,0x44122193391e01e4,0xb448331e4868bc00,0x1991380e13302204,0xcec334b8680e34b8,0x61b5c1b0044000c3,0x11b93391e01e461b,0x31b51150441221b2,0x11e302201b44a113,0x1b0b227722113a1e,0x1093390220744711,0x7c030932c5b7701,0xb3c0b6b50b1c16b2,0xe1610ea0b0b5116,0xb225fc0b0e50b199,0x704fb500801120,0x1e20b20e0201e424,0x8cc81e01e450bdb6,0x57e09e41e058682b,0x56651e31e01e4566,0xe37e01e41e3431e0,0xb1b0b1e11e21e71,0xe15e23e71e11e21b,0x91e03e411b111e03,0x91bac211b1221933,0xb1919882b32626d3,0x320202b346430f32,0xe71010880e31313,0x9395620202246476,0x51b51e31e01e4223,0x5e01e41e3431e01b,0xe11e35858a8a81e3,0x11e31e11e3a31e51,0x11e31e01e42e151e,0x2e01e11e3431e01e,0xb81e278781e11e03,0x664e71e258680b80,0x56657e27]) b1X b82 b87 rfl (by decide+kernel)
def b9m:=toC16 b3b
theorem b88:55=b3b.length:=rfl
def b3c:=[a7Y,a7o,a7V,a6z,i7::a0R,a7Z,j3::a0R,a7X,a7n,a70,a71,a6y,a6f,a6O,a5Y,a6n,a52,a6g]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b84:LevelN true b1j 7 b3c:=levelStep_fast (nl:=55) (nx:=b9m) (decHints b2J 1074 [0x88b4b484a8b80e1,0x1f0fb528c1f25c2d,0x7bbb692b3832b983,0x2b8db8580c84b8a8,0x2b58ba51ab1bb611,0x18b668b1a8b8ba8b,0x6119b66cb12b51c5,0xe0e0f0e001f0e016,0x90e033e040e040,0x10b6c2c0b1e01e42,0x1e413e41e019b665,0x39335167c6117e01,0x32323034c0e340e,0x85b810e371f311e3,0x4d8392e33c80b84b,0x1e3935b0b0b4ccc8,0xb3d92e35b4c5b4c,0xb0e00b0e01e30b6c,0xe022e040e040e00,0xe51e31e01e410e05,0x33e01e41e3931e01,0xf0e111f0e11e31e0,0x212101a0e140e1c0,0xe31e51ea0e131101,0x31e11e3931e51e11,0xe20e0133e151e11e,0xe290e233e270e240,0x2200744810e281f0,0x586d80b80b805d0,0x474747747700e27,0xe250b0b52020202,0xe240e2b0f0e221f,0x74470e090e233e27,0x2701e11e0b500e20,0x2501e147747700e,0xe02002e100220022,0x1e091f34e040e040,0x2e03e410e050e099,0xb51b51b3c1b0b05d,0x2e56e07e40e04001,0x2101a0e140e17b11,0xa0e190e130e10121,0xb0d1b51b5a1ba1ba,0xea1e51ab2e11bcc1,0xe02005e11e51e13,0xe090e033e040e04,0xd82e0bd03e410e05,0x7e4041e058580b8a,0xe140e18b111e55e0,0x1f31e101212101a0,0x8aa8aa80e1991e1a,0x52e1dd1ec8cd8585,0x1e11e51a1e13ea1e,0xf061f0e01e42e15,0x3ded0b0e000f1e05,0x3b040e01cb1e10b,0x1e13e4043e060f04,0x991e0b1f34e014,0xfd111e0100fc2e02,0x2e0220bd074470e1,0x1b0c1b51b0b1b0b,0x7747742e272700e2,0xf020200e247474,0x1f11e230e290e202,0x50b0b5228c9c1e25,0x1b0b1bad1b5b1beb,0xb1bdb1bcd393e393,0xe3eb2e3935b0b0be,0x2302e35beb5beb42,0x94e30b2c0bed2303,0x20744713ac0e3133,0xf2e2d0f21e39302,0xe393022051c10f59,0x300474742e2721,0x2391e30e020202e2,0x51ba1b7b22bc0e21,0xd11b4d1b2b1b6d1b,0xb2b57ba52e1bb61d,0x67b7b1661a7b7ba7,0x6612b510f54a7b64,0xb1661270f0626051,0x47bb8b632b963692,0x5216611e0b022074,0x41477477022052e2,0x100202042e27216,0xe032e29216612e20,0x2e350b0b5dcaadc0,0x5a0f2e3f0f316619,0xc316611e39350b0b,0x7c66fd192e342e3d,0xf323032341f3031,0x3932e1331318]) b1X b83 b88 rfl (by decide+kernel)
def b9n:=toC16 b3c
theorem b89:18=b3c.length:=rfl
def b80:=[a0R]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b85:LevelN true b1j 8 b80:=levelStep_fast (nl:=18) (nx:=b9n) (decHints b2J 34 [0xb8c91c0c7c5c1e3b,0xb91e3bbb9bac6c9c,0x2c9fb9c91e3b91e3,0x2d93c9dbabbc]) b1X b84 b89 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3x:LowN true b1l b1j 9:=lowSearch b1m b85 (by decide+kernel)
def b1s:=12153183499614472192
def b1x:=[0,1,2,3,4]
def b7d:L N3:=[(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem b1I:baseOK b1s b1x b7d=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9w:SliceProp true b1x b1s (18374966859414961920,5,[0,1,2,4],false):=mkSlice (w:=8) b1I b14 b3J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9x:SliceProp true b1x b1s (12297829382473034410,4,[1,4,2,3],false):=mkSlice (w:=1) b1I b2f b3y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9y:SliceProp true b1x b1s (14757395258967641292,4,[0,3,2,4],false):=mkSlice (w:=2) b1I b4g b6u (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9z:SliceProp true b1x b1s (17361641481138401520,4,[0,1,3,4],false):=mkSlice (w:=4) b1I b3u c20 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9A:SliceProp true b1x b1s (13889313184910721216,3,[0,3,4],false):=mkSlice (w:=6) b1I b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9B:SliceProp true b1x b1s (17294086455919964160,3,[0,1,4],false):=mkSlice (w:=12) b1I b1o b1q (by decide+kernel)
def b4J:L SliceD:=[(18374966859414961920,5,[0,1,2,4],false),(12297829382473034410,4,[1,4,2,3],false),(14757395258967641292,4,[0,3,2,4],false),(17361641481138401520,4,[0,1,3,4],false),(13889313184910721216,3,[0,3,4],false),(17294086455919964160,3,[0,1,4],false)]
theorem b6h:∀ s∈b4J,SliceProp true b1x b1s s:=fun s h=>by unfold b4J at h;rcases mc.mp h with rfl|h;exact b9w;rcases mc.mp h with rfl|h;exact b9x;rcases mc.mp h with rfl|h;exact b9y;rcases mc.mp h with rfl|h;exact b9z;rcases mc.mp h with rfl|h;exact b9A;rcases mc.mp h with rfl|h;exact b9B;cases h
def c3y:List (Nat×L N3):=[(0,[]),(2,[]),(1,[]),(3,[]),(4,[]),(5,[])]
def b3S:Tabs:=(c3y.map (mkCut true b4J),[],[[]],[11,14,15,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,8,9,10,12,13,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem c1D:TabsP true b1x b1s b3S:=mkTabsP (cutsGood b6h (by decide+kernel)) (by decide+kernel)
def c1B:=[2048,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def c1C:=[1,2,4,8,16,32,64,128,256,512,1024,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def b9o:=toC16 b3S.cuts
def b9p:=toC16 (b3S.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b3d:DagCfg true b1x b1s b7d b3S 6 6 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) c1B c1C b9o b9p:=mkDagCfg b1I c1D (by decide+kernel)
def b4I:L LN:=[[0,1,3,2,4,7,6,8,15,5,9,10,11,12,13,14],[17,16,18,19,20]]
def b3e:=[l8::o2::tZ,kQ::zO,o2::aK::tZ,a23,fH::zO,mL::A3,jA::zO,jJ::zO,0x7070707070707070::A3,aU::B3,jM::zJ,b0::d6::w5::qC,b0::hF::sQ,a3T,[b0,c9,b6,c8,h0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9r:LevelN true b1s 4 b3e:=levelStep_fast (nl:=0) (nx:=[]) (decHints b4I 4 [0x404]) b3d (LevelN_nil true b1s 3) rfl rfl (by decide+kernel)
def b9C:=toC16 b3e
theorem b9u:15=b3e.length:=rfl
def b3f:=[a7Y,z4::a0R,a7o,o2::zO,aU::a0R,a70,a71,a1c,a72,a6y]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9s:LevelN true b1s 5 b3f:=levelStep_fast (nl:=15) (nx:=b9C) (decHints b4I 40 [0x7007b596b30568b2,0x59b001873b084b26,0xa15b2b01b215b41,0x90b]) b3d b9r b9u rfl (by decide+kernel)
def b9D:=toC16 b3f
theorem b9v:10=b3f.length:=rfl
def b9q:=[a0R]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9t:LevelN true b1s 6 b9q:=levelStep_fast (nl:=10) (nx:=b9D) (decHints b4I 36 [0x32b1e03231b3110b,0x514b1e03b0121436,0xa1e027281e01]) b3d b9s b9v rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3z:LowN true b1x b1s 7:=lowSearch b1I b9t (by decide+kernel)
def b1U:=9838292058921017984
def b2m:=[0,1,2,3,4]
def b7e:L N3:=[(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem b3T:baseOK b1U b2m b7e=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9J:SliceProp true b2m b1U (12297829382473034410,5,[1,2,3,4],false):=mkSlice (w:=1) b3T b2r b4V (by decide+kernel)
def b4K:L SliceD:=[(12297829382473034410,5,[1,2,3,4],false)]
theorem b6i:∀ s∈b4K,SliceProp true b2m b1U s:=fun s h=>by unfold b4K at h;rcases mc.mp h with rfl|h;exact b9J;cases h
def c3A:List (Nat×L N3):=[(0,[])]
def b3U:Tabs:=(c3A.map (mkCut true b4K),[],[[]],[7,9,13,15,19,23,27,31],[0,1,2,3,4,5,6,8,10,11,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem c1G:TabsP true b2m b1U b3U:=mkTabsP (cutsGood b6i (by decide+kernel)) (by decide+kernel)
def c1E:=[128,512,8192,32768,524288,8388608,134217728,2147483648]
def c1F:=[1,2,4,8,16,32,64,256,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def b9E:=toC16 b3U.cuts
def b9F:=toC16 (b3U.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b9G:DagCfg true b2m b1U b7e b3U 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) c1E c1F b9E b9F:=mkDagCfg b3T c1G (by decide+kernel)
def c3C:L LN:=[[0]]
def b9H:=[a0R]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9I:LevelN true b1U 5 b9H:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3C 2 [0xde0]) b9G (LevelN_nil true b1U 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3B:LowN true b2m b1U 6:=lowSearch b3T b9I (by decide+kernel)
def b1i:=12299036620470809764
def b1n:=[0,1,2,3,4]
def b7f:L N3:=[(0,2,3),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem b1p:baseOK b1i b1n b7f=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9Y:SliceProp true b1n b1i (14757395258967641292,7,[3,4,2,0],true):=mkSlice (w:=2) b1p b1F b4r (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9Z:SliceProp true b1n b1i (6148914691236517205,5,[1,3,2,4],false):=mkSlice (w:=0) b1p b10 b4y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b90:SliceProp true b1n b1i (1085102592571150095,5,[4,0,1,3],false):=mkSlice (w:=0) b1p b3w c23 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b91:SliceProp true b1n b1i (281470681808895,5,[2,3,1,0],false):=mkSlice (w:=0) b1p b2r b4V (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b92:SliceProp true b1n b1i (3689348814741910323,4,[0,2,3,4],false):=mkSlice (w:=0) b1p b4g b6u (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b93:SliceProp true b1n b1i (868082074056920076,4,[3,0,4],true):=mkSlice (w:=2) b1p b18 b3m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b94:SliceProp true b1n b1i (57421771435671756,4,[2,4,0],true):=mkSlice (w:=2) b1p b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b95:SliceProp true b1n b1i (14699973487531969536,4,[4,2,0],true):=mkSlice (w:=10) b1p b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b96:SliceProp true b1n b1i (1080880403494997760,4,[0,4,1],false):=mkSlice (w:=8) b1p b1y b1J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b97:SliceProp true b1n b1i (225176545447116,4,[0,3,2],true):=mkSlice (w:=2) b1p b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6k:SliceProp true b1n b1i (1095216660735,4,[0,2,1],false):=mkSlice (w:=0) b1p b1y b1J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6l:SliceProp true b1n b1i (4919131752989213764,3,[4,2,3],true):=mkSlice (w:=2) b1p b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6m:SliceProp true b1n b1i (3674993371882992384,3,[0,2,4],false):=mkSlice (w:=8) b1p b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6n:SliceProp true b1n b1i (4222189076152335,3,[4,1,0],false):=mkSlice (w:=0) b1p b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6o:SliceProp true b1n b1i (93823560602965,3,[3,1,2],false):=mkSlice (w:=0) b1p b1o b1q (by decide+kernel)
def b4L:L SliceD:=[(14757395258967641292,7,[3,4,2,0],true),(6148914691236517205,5,[1,3,2,4],false),(1085102592571150095,5,[4,0,1,3],false),(281470681808895,5,[2,3,1,0],false),(3689348814741910323,4,[0,2,3,4],false),(868082074056920076,4,[3,0,4],true),(57421771435671756,4,[2,4,0],true),(14699973487531969536,4,[4,2,0],true),(1080880403494997760,4,[0,4,1],false),(225176545447116,4,[0,3,2],true),(1095216660735,4,[0,2,1],false),(4919131752989213764,3,[4,2,3],true),(3674993371882992384,3,[0,2,4],false),(4222189076152335,3,[4,1,0],false),(93823560602965,3,[3,1,2],false)]
set_option maxHeartbeats 0 in
theorem b6j:∀ s∈b4L,SliceProp true b1n b1i s:=fun s h=>by unfold b4L at h;rcases mc.mp h with rfl|h;exact b9Y;rcases mc.mp h with rfl|h;exact b9Z;rcases mc.mp h with rfl|h;exact b90;rcases mc.mp h with rfl|h;exact b91;rcases mc.mp h with rfl|h;exact b92;rcases mc.mp h with rfl|h;exact b93;rcases mc.mp h with rfl|h;exact b94;rcases mc.mp h with rfl|h;exact b95;rcases mc.mp h with rfl|h;exact b96;rcases mc.mp h with rfl|h;exact b97;rcases mc.mp h with rfl|h;exact b6k;rcases mc.mp h with rfl|h;exact b6l;rcases mc.mp h with rfl|h;exact b6m;rcases mc.mp h with rfl|h;exact b6n;rcases mc.mp h with rfl|h;exact b6o;cases h
def c3D:List (Nat×L N3):=[(1,[]),(2,[]),(8,[]),(5,[]),(6,[]),(7,[]),(3,[]),(4,[]),(10,[]),(9,[]),(0,[]),(12,[]),(11,[]),(14,[]),(1,[(2,0,2)]),(10,[(3,1,2)]),(8,[(3,0,2)]),(13,[]),(1,[(2,1,3)]),(0,[(1,2,3)]),(5,[(2,0,1)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2)]),(10,[(3,0,2)]),(5,[(1,0,1)]),(0,[(1,1,3)]),(0,[(1,1,2),(1,1,3)]),(6,[(3,1,2)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(1,3,2),(2,4,1)]),(0,[(3,2,3)]),(8,[(1,0,2)]),(0,[(3,1,3)]),(0,[(1,2,1),(0,0,4)]),(0,[(1,2,3),(2,0,3)]),(0,[(1,3,2),(1,4,1)]),(6,[(1,0,1)]),(7,[(1,0,1)]),(0,[(1,1,2),(2,0,3)]),(0,[(1,2,1),(3,3,4)]),(5,[(0,0,2)]),(8,[(3,1,2)]),(0,[(2,3,1),(1,4,2)]),(0,[(1,3,0),(1,2,1),(0,4,5)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,2,1),(3,0,4)]),(9,[(1,0,1)]),(0,[(1,0,3),(1,2,3)]),(5,[(3,0,2)]),(8,[(1,1,2)]),(9,[(3,0,1)]),(0,[(1,1,3),(1,0,3)]),(0,[(1,1,3),(2,0,3)]),(0,[(1,3,1),(3,2,4)]),(0,[(2,3,2),(1,4,1)]),(5,[(1,1,0),(0,3,2)]),(0,[(3,3,0),(1,2,1),(3,4,5)])]
def b3V:Tabs:=(c3D.map (mkCut true b4L),[],[[]],[2,7,10,12,14,15,18,19,25,27,31],[3,4,6,8,9,11,16,22,26,28,30])
set_option maxHeartbeats 0 in
theorem c1J:TabsP true b1n b1i b3V:=mkTabsP (cutsGood b6j (by decide+kernel)) (by decide+kernel)
def c1H:=[4,128,1024,4096,16384,32768,262144,524288,33554432,134217728,2147483648]
def c1I:=[8,16,64,256,512,2048,65536,4194304,67108864,268435456,1073741824]
def b9K:=toC16 b3V.cuts
def b9L:=toC16 (b3V.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b1v:DagCfg true b1n b1i b7f b3V 58 58 2047 11 11 2048 (ofL [36046397799139329,1126449931223104]) (ofL [1152921504606846975,1152921504606846975,1]) c1H c1I b9K b9L:=mkDagCfg b1p c1J (by decide+kernel)
def b1V:L LN:=[[2,0,4,3,1,5,8,6,9,11,7,12,13,15,14,16],[10,17,18,19,21,23,20,22,432,25,68,26,58,69,71,73],[168,67,70,74,77,24,61,62,63,64,72,76,78,80,136,143],[184,196,28,29,30,60,75,81,105,130,31,32,79,82,85,118],[119,120,121,122,123,131,135,172,34,35,59,66,83,106,107,108],[112,127,137,166,169,170,171,179,183,185,187,195,208,228,232,266],[36,37,65,84,90,97,110,116,117,128,132,139,141,144,146,147],[149,150,151,152,154,155,162,175,177,180,190,192,198,200,202,210],[215,222,225,243,246,27,33,38,39,40,89,96,98,99,100,102],[109,111,113,115,124,125,126,129,133,134,148,153,156,158,176,197],[201,204,206,207,211,212,213,214,216,220,223,226,227,229,233,240],[242,248,42,43,44,86,87,88,91,92,93,95,101,104,114,138],[142,157,159,160,161,163,164,165,167,178,181,182,186,188,189,193],[194,199,203,209,217,218,224,230,231,235,237,241,244,245,247,250],[254,255,256,259,271,286,350,376,392,45,46,94,103,140,174,191],[205,219,221,234,236,238,239,252,253,258,260,262,263,264,265,267],[268,270,273,321,356,380,441,41,47,48,145]]
def b3g:=[[l3,q7,y0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9N:LevelN true b1i 2 b3g:=levelStep_fast (nl:=0) (nx:=[]) (decHints b1V 0 []) b1v (LevelN_nil true b1i 1) rfl rfl (by decide+kernel)
def b98:=toC16 b3g
theorem b9T:1=b3g.length:=rfl
def b3h:=[kR::kU::rS,[0xff0c0000ff0c,eG,b0,s9],[t4,fD,b0,dI],[t4,eG,b0,s9],[fD,b0,bQ,y0],fD::b0::rT,[dL,t9,b6,dJ],[e9,lG,b0,c8],[lR,l3,b0,e7],[l3,gP,b0,e7],[l3,q7,k4,e7],l3::w9::rB,l3::b0::rT,l3::t9::qR,[g3,q7,b0,y0],[g3,b0,y0,k7],[h2,q7,b6,y0],[h2,b0,s9,r4],[h2,t9,g7,e7],k1::w4::rA,[q7,c9,l1,y0],b0::w4::rT,[b0,p9,gA,c8],[b0,d0,pG,e7],t9::xO,dS::w4::qH]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9O:LevelN true b1i 3 b3h:=levelStep_fast (nl:=1) (nx:=b98) (decHints b1V 6 [0x2e1c4bac6230df]) b1v b9N b9T rfl (by decide+kernel)
def b99:=toC16 b3h
theorem b9U:26=b3h.length:=rfl
def b3i:=[eC::g3::b0::rB,[l8,b0,c9,b6,gA],l8::aX::xP,[j9,l3,k1,b0,c8],j9::gQ::uK,gH::iJ::tM,gH::l3::uK,[kR,b0,c9,b6,cT],u5::bV::vH,u5::l3::vQ,u5::g3::vQ,[u5,b0,c9,b6,p3],[u5,b0,c9,b6,hS],[u5,b0,c9,d0,s9],[o2,dL,b0,b6,dJ],o2::l3::vQ,[o2,h2,b0,g7,e7],o2::b0::w4::qR,[o2,b0,b6,kE,d0],o2::b0::xO,t4::iD::rS,t4::bV::rS,t4::h2::q7::rZ,t4::h2::t9::qD,t4::h2::t9::rZ,[t4,b0,c9,s9],[t4,b0,c9,dI],0x4040400040404::K3,[fD,b0,bQ,k4,dI],[fD,b0,k4,dI,c8],eG::b0::cI::rD,eG::b0::k4::rD,dL::h2::t9::qC,kU::R9,0x440c4c00440c4c::b0::b6::rT,kV::h2::xQ,0xaeaeae00aeaeae::zK,bV::b0::aX::qC,[bV,b0,b6,r4],e9::h2::b0::rD,e9::k1::b0::sA,e9::b0::dW::sA,[e9,b0,p9,s0,c8],lE::S0,lG::zK,[lH,g3,b0,aN,c8],lJ::b0::c9::qR,i9::l3::wW,[i9,g3,q7,b0,e7],i9::g3::b0::rA,i9::h2::xQ,i9::h2::w9::qC,[i9,w9,c9,b6,k7],i9::b0::w4::qH,0xff0afa00ff0afa::zO,0xffaafa00ffaafa::zO,lR::l3::tM,l3::lS::uK,l3::gP::tM,l3::mT::tM,l3::k1::wW,l3::q7::vQ,l3::q7::tP,l3::S1,l3::s5::sU,l3::w9::sU,[l3,b0,b6,dW,c8],l3::M5,[l3,b0,b6,hS,c8],l3::S2,l3::b0::eS::qR,l3::b0::oX::qR,l3::b0::xR,l3::b0::wD,l3::S3,l3::K3,[l3,b0,d0,gB,e7],l3::S4,l3::b0::wE,l3::M6,lS::S5,[gP,b0,c9,l1,e7],0x505fafa0505fafa::zM,y7::g3::b0::rB,lW::S6,gQ::C2,g3::k1::b0::rA,g3::0x55005d0c55005d0c::tM,[g3,q7,b0,k4,e7],g3::s5::uH,g3::w9::b0::rB,g3::w9::uH,g3::b0::nK::qR,g3::b0::t9::qR,g3::b0::cQ::qC,g3::b0::cQ::qH,g3::b0::dS::qH,g3::R9,g3::b0::aN::qS,g3::b0::p3::rA,[g3,b0,d0,dZ,e7],[g3,b0,d0,c8,0xfffff8f8fffff8f8],[g3,b0,d0,gB,e7],[g3,b0,d0,pS,e7],[g3,b0,d0,gC,e7],g3::b0::rT,g3::b0::y0::qH,g3::b0::cT::qH,g3::b0::k4::rA,0xf0404040f040404::zK,gV::C6,gV::C2,jI::C6,h2::w3::q7::qR,h2::w3::uZ,h2::0x5151505051515050::xR,h2::mX::xQ,h2::k1::xQ,[h2,k1,b0,b6,kK],[h2,k1,b0,b6,r4],[h2,k1,b0,b6,hX],[h2,q7,b6,d0,eA],[h2,q7,b6,k4,e7],h2::gW::sM,h2::gW::vI,h2::s5::uG,h2::S1,h2::s5::tP,h2::nH::vI,h2::w9::uG,h2::b0::cQ::qC,h2::b0::dS::qC,[h2,b0,b6,s0,r4],h2::b0::b6::rT,h2::R9,[h2,b0,b6,gA,c8],[h2,t9,b6,d0,dJ],h2::t9::tX,h2::t9::tP,h2::t9::vB,mV::M5,w3::q7::tQ,[w3,b0,cQ,c9,c8],k1::bZ::wW,k1::gX::b0::sA,k1::b0::w4::qH,k1::b0::hG::qC,[k1,b0,c9,l1,hX],[k1,b0,p9,dE,c8],k1::b0::xO,k1::w4::wX,cP::M7,cP::S7,q7::bZ::vQ,q7::b0::w4::qR,[q7,b0,c9,b6,y0],[q7,c9,l1,k4,e7],q7::b6::p9::qS,s5::S8,s5::M8,s5::S9,s5::jR::sM,s5::T0,s5::D2,0x55555a5a55555a5a::zJ,bZ::S2,bZ::S3,bZ::S4,w9::S8,w9::T0,w9::c9::l1::rB,[b0,t9,c9,g7,e7],b0::nL::sM,b0::nL::uL,b0::aX::c9::rD,b0::aX::tQ,b0::0xaaff0050aaff0050::sQ,[b0,0xaaff00f0aaff00f0,c9,b6,r4],[b0,cQ,c9,b6,hX],[b0,cQ,c9,b6,k7],b0::cQ::c9::rV,b0::w4::uZ,b0::w4::wD,b0::w4::vA,b0::w4::uL,b0::w4::uH,b0::w4::wE,b0::eO::uG,b0::i8::uH,b0::jR::uG,[b0,c9,b6,0xff00fa0aff00fa0a,c8],[b0,c9,b6,0xff0afa0aff0afa0a,c8],[b0,c9,b6,dZ,r4],[b0,c9,b6,y0,k7],[b0,c9,b6,0xfffaaafafffaaafa,c8],b0::c9::l1::rT,[b0,c9,bQ,y0,dI],[b0,c9,y0,dI,c8],[b0,c9,s9,r4],b0::b6::0xf0f4f4f4f0f4f4f4::qA,b0::b6::p9::rB,b0::b6::kE::sF,b0::b6::0xfefe0404fefe0404::qA,[b0,b6,d0,pG,c8],b0::cE::tQ,b0::dW::hQ::sA,b0::dW::xO,b0::0xf404f404f404f404::tQ,b0::hQ::tQ,b0::p9::dE::qA,b0::p9::uL,[b0,d0,s9,0xfff4f4f4fff4f4f4,c8],t9::M8,t9::M9,t9::D2,[aX,c9,b6,dZ,c8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4n:LevelN true b1i 4 b3i:=levelStep_fast (nl:=26) (nx:=b99) (decHints b1V 149 [0xd20f90d3c6ec1c92,0xb9a4f91b977f91b2,0x1b1b0066bca4f0e1,0xdcccad230dfadc4f,0x1c2ec1bbc6bf0fad,0x72f2dbd96b962fdc,0x6c4b301fac11f72f,0xb2ccd01f6c2cfbfb,0xcfcfb9c26c03c7cf,0x306b11f2b3c2b002,0x30dfdcc4f7c10f2b,0x2b0e0fc4c830df8,0x4b7cbd92c8cfb84c,0xd20f1b0d3cec2d8c,0xfbfc1d8c99c9c4b0,0x910f9c396b0d2c1d,0x62f0dc00cc7c1d4c,0xf3c0e9cd996b6bbd,32]) b1v b9O b9U rfl (by decide+kernel)
def b4p:=toC16 b3i
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4o:216=b3i.length:=by decide+kernel
def b3q:=[eC::a26,eC::a2h,eC::a3Y,eC::a2i,iA::a27,iC::a13,iC::a1C,0x550000005500::t4::T1,0xaa0a0000aa0a::a2F,l8::j9::S6,l8::o2::g3::vH,[l8,o2,b0,c9,b6,g7],l8::bT::zM,l8::e9::S0,l8::a26,l8::g3::b0::xT,l8::a2h,l8::cP::zJ,l8::a3Y,l8::a1n,l8::b0::cA::sM,l8::a2F,l8::a24,l8::aX::zJ,0xaafa0000aafa::a0R,j9::l3::T2,j9::l3::S5,j9::l3::uK,[j9,g3,k1,b0,c8],j9::g3::b0::tN,j9::a13,j9::h2::S5,j9::k1::b0::c9::rV,j9::b0::S9,j9::a3U,gH::a1a,gH::a1C,u5::o2::zM,u5::a3Z,u5::iM::zM,u5::a1I,u5::j3::zM,u5::a1a,u5::a2G,u5::q7::zM,u5::b0::hG::sM,u5::b0::c9::xT,a7W,u5::a2E,u5::a1D,[u5,b0,c9,b6,d0,y6],u5::a1U,u5::a30,o2::dL::K5,o2::a3Z,o2::g3::vQ,[o2,h2,b0,b6,d0,dJ],o2::h2::T3,o2::a31,o2::h2::b0::vB,o2::a28,o2::b0::M8,o2::b0::eP::qD,[o2,b0,c9,b6,bE,d0],o2::a30,[o2,b0,c9,g7,e7],o2::a1C,0xff440000ff44::a1a,t4::h2::vH,t4::a1a,t4::h2::b0::rZ,t4::a31,t4::k1::tZ,t4::q7::T1,t4::b0::t9::sP,t4::b0::t9::xS,t4::S0,t4::a2E,[t4,b0,c9,b6,bQ],[t4,b0,c9,b6,k4,k7],bT::a1a,eG::zK,eG::K3,dL::a13,dL::a32,0x44444400444444::zK,[iD,b0,b6,bQ,k4],iD::G4,kV::a29,bV::e9::tM,bV::a2j,bV::G4,e9::a13,[e9,h2,b0,b6,s0,c8],e9::a33,[e9,b0,c9,b6,dZ,c8],e9::b0::S7,e9::b0::c9::rD,e9::M7,lE::a0R,iI::T2,iJ::K5,iJ::b0::b6::sA,[lH,b0,c9,b6,aN,c8],lJ::a0R,i9::g3::wW,i9::K5,i9::h2::T5,i9::q7::T6,i9::a29,i9::w9::zO,i9::a34,i9::a35,i9::b0::c9::b6::rA,i9::b0::c9::l1::qH,lM::a34,lM::a35,l3::lU::zK,l3::iM::zK,l3::a27,l3::a2h,l3::j3::zK,l3::a13,l3::a33,l3::k1::b0::xU,l3::a36,l3::C6,l3::a37,l3::b0::nN::sM,l3::a1C,l3::b0::b6::oV::qA,l3::b0::b6::eS::qA,l3::b0::T9,l3::b0::b6::oX::qA,l3::a38,l3::a39,l3::a32,l3::a3a,l3::a3b,l3::a4a,l3::G4,l3::b0::U1,l3::M7,l3::a4b,l3::C2,iL::b0::U2,iL::zK,iL::b0::wF,0x404444404044444::zK,0x404cccc0404cccc::a2j,0x40c040c040c040c::zK,lT::b0::U3,lT::zK,0x4cc04cc04cc04cc::a2j,gP::b0::c9::xU,lV::a2h,0x80c080c080c080c::a27,y7::a2h,y7::a3Y,y7::a2i,y7::t9::zJ,lW::a0R,0xa0aff0a0a0aff0a::a0R,gQ::b0::M3,gQ::zK,g3::j3::b0::wB,g3::iR::zK,g3::k1::b0::xU,g3::k1::b0::wX,g3::k1::T5,g3::k1::wW,g3::jJ::tM,g3::q7::T3,g3::q7::G4,g3::q7::vQ,g3::s5::zK,g3::s5::C2,g3::w9::C2,g3::b0::0xaaaaaeaeaaaaaeae::sM,g3::b0::M6,g3::b0::0xaeaaaeaaaeaaaeaa::sM,g3::b0::0xaeaeaaaaaeaeaaaa::sM,g3::b0::hA::sM,g3::b0::M3,[g3,b0,b6,oU,c8],g3::b0::U4,[g3,b0,b6,0xf700f700f700f700,c8],g3::b0::U2,[g3,b0,b6,pD,c8],g3::M5,g3::b0::U5,[g3,b0,b6,0xff00f300ff00f300,c8],[g3,b0,b6,d0,dZ,c8],g3::a39,[g3,b0,b6,d0,c8,pS],g3::b0::R8,g3::a4a,g3::b0::K6,g3::b0::b6::k4::qW,g3::S2,g3::b0::wF,g3::a4b,g3::b0::wD,g3::S3,g3::K3,g3::b0::d0::c8::rA,[g3,b0,d0,c8,e7,y6],g3::S4,g3::b0::wE,fH::K5,j3::a1C,0xf0f04040f0f0404::a1a,jH::a13,jH::a33,0x4040f0f04040f0f0::T2,mS::a1C,mT::K5,gV::b0::aX::sM,gV::zK,mU::a1C,jI::b0::dB::sM,jI::zK,h2::w3::q7::sM,h2::w3::C2,h2::k1::gX::tM,[h2,k1,b0,b6,dE,c8],h2::k1::b0::vB,h2::k1::T5,h2::k1::tP,h2::cP::zK,h2::q7::T3,h2::q7::tP,h2::s5::zK,h2::S1,h2::s5::zS,h2::w9::zS,h2::b0::dB::sM,h2::b0::M6,h2::b0::aX::sM,h2::b0::0xb0f0b0f0b0f0b0f0::qA,h2::b0::b6::0xf0f0f4f4f0f0f4f4::qA,h2::b0::N1,[h2,b0,b6,dW,c8],h2::b0::b6::hQ::qA,h2::b0::b6::0xf4f4f0f0f4f4f0f0::qA,h2::b0::b6::dE::qA,h2::b0::U4,h2::b0::U3,h2::b0::b6::xR,[h2,b0,b6,s0,d0,dJ],h2::b0::b6::wD,h2::M5,h2::b0::U5,[h2,b0,b6,d0,dF],[h2,b0,b6,d0,bQ],[h2,b0,b6,d0,0xffbb0000ffbb0000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5h:LevelN true b1i 5 b3q:=levelStep_fast (nl:=216) (nx:=b4p) (decHints b1V 1306 [0x1cb3f2b04d39551f,0xf1c67f3af26bf64f,0x1b9330df330df2fc,0x2b902b0cc360936,0xff0fad918f90f0f9,0xc2b04d32b0995075,0x2b0a320a3a9f0980,0xf30b1a3ad0046093,0xbc4b339b385f3348,0xb0c00bcbb2b0bb0,0xccca0bbc30bbca1f,0x38900bdcec0bec3c,0x66f238fb4a32bf6c,0x12cfb11a33c01f93,0x1ffc8292f6c9207c,0x44082b73f334c3b7,0x59f02b2b002b4cbd,0x16d8c7b4c302ffc5,0x6cfbd8c9c49f46f8,0xaf9ab990d887bab1,0x62f4406627f704c9,0xb011df0706b6b08c,0x1b57bcd189c30cf0,0xb124b57b55994b55,0xb0e51b7b20f1bab7,0x6d4b557b4b4b5994,0x55000e67b1b2d7b1,0x6606cd2d6007b500,0x61b51b55006620f,0x10011f6010f60e50,0x61b51b551e00e6,0x1b10082f601d60e5,0xe8290e292a22ac9f,0x4f0e2c7f30fd9f20,0x1b36f288286b1e2f,0xa101df22fc68a4f2,0x5977f91b2892290e,0xf921d56577f66565,0x1d61e577f5655977,0x8f929252f7fd6f2,0x52a2665505f65225,0x61e56b22929201f7,0xf15f1bd3f5c0b10f,0x891fa2f935ff3f49,0xb94f094afcbf7cf2,0x2007af6021e032f1,0x933cf3337f6b2a2f,0xa3935f925f15f933,0xe525521b3e318f41,0xb4b990b0b90b90b2,0xc0b99550b0b4b4b0,0xe093f28f4a31bf2d,0xdf130dfdd65f2b1,0x539f0021f31f5513,0x1f41f55fdd294b2e,0x9507f0641fd6f202,0x1fb2f67fb2f55f06,0xfbb0b61f4b26dd03,0x30bbb9b1e380b888,0xb0b3bbb920bbb0b8,0xf60f361fbc40f990,0xf5995f3d2f93ed50,0xbacc2f9e2f33bfb,0xdf38f9c5f3eda4b2,0xbe5fa0f3d5fa501,0xa5f3370f3bb0f0b3,0x3b0b93b99b5f70f9,0x4b3d9960f3b93b4b,0xc0b90b0b9a93e399,0x5fe5f333b6ce2f3e,0x50fb0f40f3ded0bc,0xddf2f4ca0f80f90f,0xe8993b98a0e3833,0x2b2b80e3b883b3b9,0x22e381b91e32b0e8,0x1e392332b2b0e292,0xb09b03fc2f203329,0x9b30e2878f898f2,0xaf299f13f88b3f2b,0x2126cf13f29f0df2,0x3b90ba0e30b0158f,0x12f3b2bb0c99cc4d,0xb40f79f0083f223f,0x3f06f0e2b00222bb,0x82200223b3b002b2,0xf3333f016f60f448,0xf63f82b80c850fa6,0xf02870f21f2b2b33,0x90f8343f4802b80,0x1f203af5f53f842b,0x23a73f20058f427,0x2b0e023b3ba32b3a,0x2b2b220022a3b020,0xf2b2b00223b3ba38,0xa3f13f02202a5fcc,0xa1e2accf1e02b022,0x26f2a32b2b0e296,0xf478f98f40b88fa0,0x1fbbf81f0e4024b3,0x421bf22b2b16f336,0x2280e3b38833b3b4,0xf47f8fb89b32b844,0xb0826f2b038383a0,0x2bf2f0af02b0e082,0x8f2bc8f222bccf2b,0x57f2e02b1cf5f2b6,0xe02020322320d5f,0x3b0f84ffb02b8442,0xb43f53f8823f81f3,0x3d1af4431f68f2b2,0x33f81f02b52acac,0x4b1b21e0a8fb8f0e,0x9b9be0f3b0b4e322,0x25525342f0b0b1e3,0x35c537f33d2f0b1e,0x4b0e391f5c50e3a3,0xc1f5d69f8a1f91e3,0xb1b1f4b9bb1fc0f,0xf76f1be8f4b34f5c,0xb25c3f129f240f86,0x9f551b2114b0e294,0xf251e3fb1f50f518,0x6d24b1b0b0b60f54,0xe1f522d1b1be3f11,0x7f3bf70f7bf33c3f,0x5d90f41fd1f180ff,0x17b26d4b3355ff1f,0xf3a291e31537f335,0xf0e252295f0b220c,0x1f14cf523a293a42,0xed0b1233525dc0f6,0xebf22531ba0fa313,0x1ff2f0e204f22a5f,0xb55381b51e35d1ff,0x8854b1b54b1b8894,0x4b1b5a855a4b5585,0x85885]) b1v b4n b4o rfl (by decide+kernel)
def b3r:=[h2::b0::N2,[h2,b0,b6,d0,c8,kK],[h2,b0,b6,d0,c8,r4],h2::a39,[h2,b0,b6,d0,c8,0xffff4040ffff4040],[h2,b0,b6,d0,c8,eA],[h2,b0,b6,d0,c8,0xffffb0b0ffffb0b0],h2::a4a,[h2,b0,b6,d0,kK],h2::b0::vI,h2::b0::K6,[h2,b0,b6,bQ,k4],h2::b0::b6::wE,[h2,b0,b6,0xffbbff00ffbbff00,c8],h2::b0::wV,h2::b0::hQ::qA,h2::a4b,h2::b0::xR,h2::K3,h2::b0::d0::g7::qH,h2::M6,mV::a3b,0x4444f4f44444f4f4::zK,0x44f444f444f444f4::zK,0x4c0c4c0c4c0c4c0c::C6,w3::k1::b0::c9::qH,w3::q7::b0::c9::qR,w3::b0::c9::uZ,w3::b0::c9::vA,w3::b0::S7,w3::M7,mX::a29,k1::a29,k1::bZ::tM,k1::gX::b0::c9::rV,k1::b0::dB::sQ,k1::b0::aX::sQ,k1::a28,k1::b0::w4::qC,k1::b0::i8::qC,k1::b0::cA::qC,[k1,b0,c9,b6,c8,eA],k1::a35,[k1,b0,c9,b6,r4],[k1,b0,c9,b6,hX],k1::b0::c9::b6::rA,k1::b0::c9::dE::rV,k1::b0::c9::l1::qH,k1::a1C,k1::b0::b6::sA,cP::a4c,cP::a1m,q7::bZ::zK,q7::a28,[q7,b0,c9,b6,d0,eA],[q7,b0,c9,b6,k4,e7],q7::a30,q7::a1C,q7::c9::T9,gW::a0R,gW::a2F,s5::a2i,s5::a0R,s5::a1U,s5::a1r,s5::a1m,s5::a3c,s5::a4d,s5::a4e,bZ::a3a,bZ::C2,nH::a2F,w9::a2i,w9::a3c,w9::a4d,w9::a4e,b0::nK::D3,b0::t9::D3,b0::t9::F5,b0::t9::N6,b0::0xaaaafffaaaaafffa::zJ,[b0,aX,c9,b6,s0,c8],b0::aX::N5,b0::cQ::sQ,b0::cQ::N7,b0::S8,b0::dS::N7,b0::w4::J1,b0::w4::A8,b0::w4::tP,b0::w4::sU,b0::eO::zS,b0::i8::A8,b0::i8::sU,b0::hG::B1,b0::hG::sM,b0::cA::A8,b0::eP::xT,b0::eP::zS,b0::0xcccc8c8ccccc8c8c::A8,b0::jR::zS,b0::0xcccccc88cccccc88::A8,b0::c9::b6::bE::sF,b0::c9::b6::aN::qS,[b0,c9,b6,eS,d0,y6],b0::c9::b6::0xfafa00fafafa00fa::qA,b0::c9::b6::l1::rB,[b0,c9,b6,l1,hS,c8],b0::c9::b6::0xfafafffafafafffa::qA,[b0,c9,b6,s0,r4],[b0,c9,b6,0xff005000ff005000,c8,eA],b0::c9::b6::p3::rH,b0::c9::b6::p3::rA,b0::c9::b6::hS::rH,[b0,c9,b6,d0,dZ,e7],[b0,c9,b6,d0,pQ,c8],[b0,c9,b6,d0,c8,0xffff5550ffff5550],[b0,c9,b6,d0,c8,pV],b0::a3c,[b0,c9,b6,d0,r4,k7],[b0,c9,b6,d0,r4,pV],[b0,c9,b6,d0,gC,e7],[b0,c9,b6,d0,eA,k7],b0::c9::b6::rT,b0::c9::b6::y0::qH,b0::T0,b0::c9::b6::cT::qH,b0::c9::b6::k4::rH,b0::c9::b6::k4::rA,[b0,c9,b6,gA,c8],b0::c9::bE::sU,b0::c9::dE::tJ,b0::c9::aN::tJ,b0::c9::eS::wY,b0::c9::l1::wD,b0::c9::l1::vA,b0::c9::l1::uL,b0::c9::l1::uH,b0::c9::l1::wE,[b0,c9,d0,s9,pQ,c8],b0::c9::d0::g7::rA,[b0,c9,bQ,k4,dI],b0::c9::k4::rD,[b0,c9,k4,dI,c8],b0::b6::dW::tQ,b0::b6::dW::sA,b0::b6::0xf444f444f444f444::qA,b0::b6::0xf4f40000f4f40000::tQ,b0::b6::0xf4f44444f4f44444::qA,b0::b6::U1,b0::b6::p9::vJ,b0::b6::p9::tN,b0::b6::p9::sU,b0::b6::p9::qS,b0::b6::kE::qA,[b0,b6,d0,0xff444444ff444444,c8],b0::U1,b0::p9::sY,dB::a1m,t9::a1r,aX::a1m,hA::a1r]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5i:LevelN true b1i 5 b3r:=levelStep_fast (nl:=216) (nx:=b4p) (decHints b1V 827 [0xf12a2f2a0bd5f5cf,0x1525dc1f355f3ff8,0xe336f5a4b0e525d8,0xf3309f19fd3f5591,0x91b94b5511b0f5f3,0x54b1b1b50e1b4b1b,0xbfe1f1e3f4b3d51b,0x35525885590b0e54,0xa22a42f22381b51e,0xed0b8819b2992296,0x80e0bda0df0b8866,0x21b30fd01df22ab8,0x11df3328c28a2f2,0xb26dab59f92f271f,0x81b2ab02f246fcd7,0xb30e0b30b1e3914f,0x5c50b5592e34b0b0,0x96f24f56f02b2e02,0x174fb9fc0ff6fb1f,0xb69f0e0b390b30b3,0xc3f023bfe6f00b0,0x25bf056f1e03b3b0,0xb00f00f5c20a1f20,0x223b12f3bbbbb3b3,0xe02b005c500bb79f,0xe028bf200a1fbb0,0x61e0d3f5e9f60055,0x5bfe8fbb9bf600bb,0x1abf12123ff9f0e0,0x15f86f4b34cf140f,0x221e0b34f76f0b4b,0x6f44f06b44f00b3b,0x1fa6f3b3bbf96f4f,0xc6fb6f33fc6fe3fc,0xf60f054f869f150f,0x1f0209f06f8f40c6,0xf1e1f025d02e6fd,0x74f80f43f1b11b17,0x96f74f56f0339b3,0x19f604693440b9f0,0x7f22ff1f020614f2,0x90fb2f53f64ff5f1,0x3f69af02f663f22f,0x6b6b46f6026d27f7,0x8fcbfad7cf027f0,0xf930df00791f032f,0x69bf6f9f24fabf29,0xf50006f283f930df,0x393f26d6f07f0039,0x84f12f47f357f0bf,0xfac5200f3b3bac99,0x39b00f00fac1af00,0x7f33a6f84f79f1af,0xb99f13365f0afbd4,0xf2b091f394f92af9,0x30b44002b0e02b94,0xaf1b0e9a0b66f91e,0x4da9f1989ab1e898,0x6f993af4d6bf19ab,0x6a5f22a362bf06b1,0x5f3f5507c6b5f22c,0xf6005f60e50064af,0xc0068f2c51f2e07a,0x13a02a30426f1b67,0x7f11b3f061060200,0x220dbf97f4bf97f9,0x8f097f00b6fbf0df,0xb8f2e06afe7f97fa,0xf0e2660e204f2200,0x6f17f672f6d7f2a3,0xf0df81f10200c8fe,0xf66bcbf249f221b,0xd1e06000e26b200f,0xf03fe2f161f1214,0xd5f26f2f22f728fa,0x3dc6f11b0f13c102,0x44f3c00230f2dbf1,0xa7fc4f660660e1b6,0x21b205af0082f06,0xb1b11f61e06bf4f2,0x6afb7fc4f61b061,0xf2cf342f0082f61e,0x25f1cf221e0b4b25,0x3320b330b4b0b95f,0xcf4e30b0b330b232,0xb7bf0b45f0b35f35,0x520b4b0e0b4bebf9,0xb1e954f0b4b0b50b,0xe0b330e0b4b4b0b0,0xb0d8af0b0b99aa0,0xb0b330b3d8f0b332,0x9f986f0e90b0ba30,0x419c933a42f92cf8,0x1429af71f]) b1v b4n b4o rfl (by decide+kernel)
def b3j:=b3q++b3r
theorem b9P:LevelN true b1i 5 b3j:=LevelN_append b5h b5i
def c0a:=toC16 b3j
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9V:418=b3j.length:=by decide+kernel
def b3k:=[eC::a52,iA::a1I,iC::a1a,0x505000005050::a6n,l8::a7o,l8::o2::zM,l8::a6z,l8::a1I,l8::b0::c9::xT,b0k,l8::a52,j9::S6,j9::a1a,j9::a2G,j9::a6n,j9::b0::c9::tJ,u5::a6f,a7W,o2::a7Z,o2::a1I,o2::a1a,o2::a6f,o2::a1D,o2::a1U,o2::a4f,t4::zM,t4::a0R,t4::T1,t4::a1U,bT::a0R,dL::a1a,bV::zK,e9::a1a,e9::a2G,[e9,b0,c9,b6,s0,c8],e9::a6n,e9::a4c,iI::A3,i7::a1a,a26,i9::b0::N7,l3::a1I,l3::a1a,l3::a2j,a3Z,lU::a6f,iM::a6f,lV::a1I,y7::a1I,y7::a52,eJ::a1I,0xc0c00000c0c0000::a1I,g3::i2::uK,g3::j3::zK,g3::a36,a27,g3::a37,g3::aW::zK,g3::aK::zK,g3::b0::vS,g3::a2j,g3::a38,g3::a3a,g3::a3b,g3::G4,a2h,a23,cM::zK,i2::a1a,fH::zO,j3::a1a,j3::a6f,j3::a2E,j3::a1U,iR::a0R,jH::a1a,mS::a1a,mU::a1a,h2::w3::zK,h2::a36,a13,h2::a37,h2::b0::nM::sM,h2::b0::0xbb00bb00bb00bb00::sM,h2::b0::nN::sM,h2::a4g,h2::b0::G1,h2::a1C,h2::a2j,h2::a38,[h2,b0,b6,d0,0xff44ff44ff44ff44,c8],h2::b0::F4,h2::b0::zT,h2::a32,h2::a3a,h2::a3b,h2::b0::B0,a31,0x4444cccc4444cccc::zK,0x44cc44cc44cc44cc::zK,0x4c4c4c4c4c4c4c4c::zK,w3::a2G,w3::a7n,w3::a6n,w3::a4c,0x5050f0f05050f0f0::A3,k1::gX::zO,[k1,b0,c9,b6,dE,c8],k1::a6f,k1::b0::c9::xU,k1::a1U,k1::a4f,k1::a34,k1::b0::N7,k1::F5,jJ::zO,cP::a0R,q7::a6f,q7::a1D,q7::a1U,s5::a0R,s5::a52,0x5f005f005f005f00::zO,0x5f5f00005f5f0000::zM,bZ::zK,nE::zJ,w9::a52,b0::a24,b0::t9::zJ,b0::aX::zJ,b0::a3V,a28,b0::hA::zJ,b0::M8,a1n,b0::0xcc44cc44cc44cc44::sM,b0::cA::sM,b0::S9,b0::c9::M3,a73,[b0,c9,b6,oU,c8],b0::c9::b6::dE::qA,b0::c9::U4,b0::c9::b6::oV::tJ,b0::c9::U3,b0::c9::b6::0xfaf0faf0faf0faf0::qA,b0::c9::b6::eS::tJ,b0::c9::b6::oW::qA,b0::c9::U2,b0::c9::b6::l1::vJ,b0::c9::b6::l1::tN,b0::c9::b6::H7,b0::c9::b6::l1::vK,b0::c9::T9,b0::c9::b6::wD,b0::c9::b6::s0::qS,[b0,c9,b6,pD,c8],a2i,b0::c9::U5,[b0,c9,b6,d0,dF],[b0,c9,b6,d0,bQ],[b0,c9,b6,d0,dZ,c8],[b0,c9,b6,d0,k4,c8,k7],a74,b0l,[b0,c9,b6,d0,c8,pR],[b0,c9,b6,d0,c8,r4],b0::c9::R8,[b0,c9,b6,d0,c8,eA],[b0,c9,b6,d0,c8,pU],[b0,c9,b6,d0,c8,k7,e7],[b0,c9,b6,d0,c8,k7,y6],[b0,c9,b6,d0,c8,k7,0xffffffaaffffffaa],[b0,c9,b6,d0,c8,e7,y6],b0::a3c,a2F,[b0,c9,b6,d0,pU],b0::a4d,[b0,c9,b6,0xff00ffaaff00ffaa,c8],[b0,c9,b6,0xff0aff0aff0aff0a,c8],[b0,c9,b6,0xffa0ffa0ffa0ffa0,c8],[b0,c9,b6,bQ,k4],b0::c9::b6::bQ::qS,[b0,c9,b6,cK,c8],b0::c9::b6::k4::qW,b0::c9::b6::wE,a25,b0::c9::wF,b0::a4e,b0::c9::uL,b0::c9::d0::g7::qH,a1C,a3V]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9Q:LevelN true b1i 6 b3k:=levelStep_fast (nl:=418) (nx:=c0a) (decHints b1V 5210 [0x1df60cb1dfe91df3,0x3a1cbcf0fad1db3b,0xa0e0a283a3ba9bfa,0x3aa0e3a0e39f0df2,0x80ea993cb93cc90e,0xba25523aa21df38,0x1dfdc981ea9aec8a,0x4db4b1dfd91df88d,0x4e7fd7f341dd11b,0x760e07b6c1d812d6,0xb7b70f60f97b7b97,0xf0e7b77667b66007,0xa4f6fba4f667b6a4,0x1cd20934168f162c,0xb0e33ba3c710f9c8,0xb243b0af48864fa3,0x3beb3b94f23b0e03,0x83b3b82b0e3b883b,0x8877fb4c6c8c2b2b,0xb1b0a1dfb91df81b,0x1b781b8860e01b71,0xc61e74c80e61b677,0xcbd16b1012093673,0x4cb1dfc91df37c72,0x68c0d1741db10c60,0x1e3cb4406e4344fc,0xa7f2e01e31e0330f,0xdf0b331e086cb7f8,0x21df1711dfa33051,0xf1e3cb32350e3136,0xbc7f4b3f4f30f311,0xd51df1206081e34,0xe0261dfbb0022001,0xe092fc7fbb060060,0x8d1df60e0a7f0bb0,0x7f14db10ca91df81,0x9b41b430e4111b4b,0x82f0e392f044f4f3,0x714891df3770030f,0x41a2f41fb2f05f9d,0x91dfa1bf0e39da14,0x9ddb41f200241149,0x21f18f55f9d35f9d,0x1f9d9d15f0e9d45f,0x12e6f108f28f25f3,0x3327b72050f21a9f,0x420204403b2f9f2a,0x99020251f40f0e02,0x75f2b021e0fb2b20,0x1df21a20b20e0200,0x21df31122e41df72,0x251f95f2250e232b,0x7b7b2c2fab38f65f,0x1df80e2ab85f2d2f,0x23a1df26a1df219d,0x81df08f72080f51f,0x62f4400407406467,0xb60080f62f85f62f,0x990675f062f007b7,0xaf10e0670e090f00,0xf220e021e01e212d,0xe02202007b6022c2,0x242402981df00772,0xb02d2f2200bb1df0,0xf60e02202002c66,0xe566f2f7b0e07009,0xe05b5f3e5e5f6e01,0x3512217e055e0ed7,0x50e060e100400453,0x67bb0f60600561f5,0xe0e5f64e01e50500,0xe01e57b72fd5f7b1,0xed2e05e2f3e503d2,0x22512daf17e055e0,0x65c5f550e061e05,0xe50500a0f7b71f7b,0xa81df10e03d64e01,0xe04404004533516b,0x55007c660548f550,0xdf1e5354b32e21e0,0x931df855241dfb31,0x3f5a58f2a52a4b22,0x2e24d1e265f554b1,0x26b1bf5f1b6e203f,0x43f1e21e70e253f2,0x1df9330e27221e72,0x821df1411dfa3315,0x1dfc31df3350e313,0x6f3933731df83334,0x83f20e363f559331,0x20010baf120573f3,0x1df61e0161df2002,0xf262002200660056,0xf23e0b81df060063,0xf22007a1df60bb1d,0xf1e2003c6206f273,0x1e060e0a3f202243,0xb1df691df81ad1df,0x293f1b4fa1df471,0x4791df31e4c81df,0x93f6083f364770e4,0x4fe400260e060036,0xe01e722e026f2e30,0x151b1a5951e01e31,0x1b594b1e255354b3,0xe0f81df00825254b,0xc91f61e05b8f3e5e,0x91df1e01e53e06f,0xafc8ffaffaf263e0,0xa1f5c81fb1f0c0ff,0x59a8f0faf00d8f1c,0x3a0e3a006060e059,0x3a8abf0dfa2002fd,0xd3f90e3a3a3a3a4e,0xa25520ba3e3e8f93,0x4ff1fa0e38ad31df,0x919fa59fa9a9a3a2,0xf69f0e311ff8fe3f,0xb33b0e36d1dffc1d,0x6f3b3b09ff3f0e33,0xf39fc3f9929f82f5,0x4ff1f0e336f05f46,0x34bfa49fa9a9afd2,0xdd1f914f93b33b8b,0x4b393e1f3b02f3b5,0x4fc1f30f334f6d3,0xc3f20db1df0951f9,0xf8dbeb1dfbd1df02,0x8b3a338b3aa2f736,0x8acbfa1af2a0e0a2,0xe3b6f933b92e3a33,0x3b2e043b448b33b3,0x3b0e383bdbf857f0,0x54f043b0443b4433,0x3b1df609b591df34,0x99f54fd6f171db17,0x2035023b2abf20e0,0x203a31e03a3822b,0x3babbfa3a2002b1e,0x3a33a0e32002cb3a,0x2e09838932b93a0e,0x1e0393932e039393,0x1e2b23e021e00e4,0xf83343c1f2e3021e,0xb0441e0cb483b847,0xa32004484048f6f2,0x200202d1ff51df3,0x2e02822b20240040,0x2020202b23e02b2b,0xf061dfbb3b2c6fbb,0xbccbb2b0e23b5dd3,0xf02b22b2026b1e02,0xf02b3b07f3b03b74,0xf3a3a2ba7f022f17,0x4f84eb0e8e1ff61d,0x8820024488101df8,0x9f2b2b83b882bd9f,0x12f2a32328832f8c,0xd0240040e023b3b3,0x3b2b20e0822b28,0xb3b366f8a383a02b,0x88ebf2af843b0e83,0x3b8827f280e08244,0xe32b0e82b2b0e80e,0x1e01e41e31e04341,0xe00e42b440441e2b,0x8b8b2e34338b0e31,0x43b474f00e43b443,0x815f5af81e048af0,0x2a32320204f191df,0x23b4af29820303f,0x3e04040cf2044c82,0x91df022e0200fbf8,0xf7af2b3a3a8802f2,0x2b2b0e83b83b2b07,0x4f6fb7f3cf1cf6af,0x33b3b0202b9f45af,0x454f8af43e3436d,0x3b5af3bc9f6af17f,0xe08483e4040437f,0xdfac9442e03af67f,0xc92e0503b14f9391,0xb7af3b08d2e0ac9a,0xb6f6e042f5e0d9f3,0x2b334fe8f491df3,0x33cb33833cb33830,0x1cf822f2b042f02b,0xf2cfe9f32f88c3cf,0x75f2b0fbf88bff0,0xa8f022b0501df22b,0x1e03e4376f1e30e4,0x3e41e762e01e41e3,0xe4344f1e31e00e47,0xe622e01e41e31e03,0x4b21a20b21e05e41,0x3824b2335211224b,0x1e024b232320e4b3,0x4cf3e31e01e42e02,0x3e41e33e41e71e43,0x552cb8181b1a80ba,0x380e1bc1f5cf1e32,0xb19b1bd1dfab8838,0xc71125f7c1f317d,0x6f87761b81b881b7,0x69226161b16644f,0xe061b06dcf0e1b4e,0xb1ba33a17711e060,0xdf0e1b41142002d,0x1bb9f630df1e1b63,0x350e38b8b38ba31b,0x90e3a3383e31df32,0xdf235525239af6cf,0x921df322941dfd21,0xe2aa7cf2282ab0e2,0xeb1b0ea2992296a0,0x8a8a25523ae21df3,0x31b9aa8a6aa511df,0xf30b1338b3a5b35b,0xf323530e10e3851d,0x14b4b0e13183f31d,0x5b23911df811df0e,0xf0b2d1fa61df1235,0x21132f21df312213,0x1df211aaf21182ab,0xf0b21b2ab2263fc1,0xb61df0b6cf121213,0x10bdc0b1b0b5de3f,0xa11df2b11df21aaf,0xd11df1b5e11b2ab2,0x71df183a5ba1bc7f,0x8031df31880be1f3,0xab1811df0e125523,0x21df1180e1121df,0x15b13a33fd30b338,0xf32350e30b0b30b3,0x290b25223983041d,0x329329315b1662a2,0x19f0b80b0e8290e2,0x80e0b315b18a8a66,0xf388b41df231df83,0xf285741df582011d,0xf30b0e3ab8aa211d,0x14b20e344f3acc1d,0xb320e324b31131df,0x30b0e34b2332383a,0x1b10e376f3aec1df,0x3841df51e31b1b31,0xfa3a1e383834cf23,0xb4b0b7cf0e324ff1,0x310e0bec0b511df0,0xdf20b99aa0b0b5b1,0x7f0b8278f50b5c21,0x6d1dffc1df0b138f,0xe15b8b8ba1e30b8b,0x2f4fa41df1e13130,0x1df22835f8cf8255,0x2a5d1df20b204f0d,0x1b211b18331df24d,0xc41df2a31df31b82,0x8431df73f2226f23,0x252a90b1e28250e2,0x3535b1310b590b0e,0x994b125a5f58554b,0xf22e14b15b532955,0x3534b554bab121aa,0x1df855c2f51b114b,0x4b9335b5f61f5583,0x11df5955a997d1df,0xf0e2323f11df151c,0x8f58d2f5334bd41d,0x8a58f0b59f0b8854,0xb35b1311e0b0e8a,0x5238f331dfd01df3,0xb02f1d1df18aa52,0x1df8182e15ba3a0b,0x152521b38cf31b44,0x6df8f2d1df9af331,0xdfa41df0ba0ba34f,0x1dfd11df641df911,0xcf1521df1021df44,0x21df421df221df18,0xf0e838383fd41df3,0x1df631df285f431d,0xb2233b8fc8f52553,0x1ab56595565a5994,0x52824b3534b5ab15,0x93d1df0b9151220e,0x10b90b995590b14f,0x21df2e1aaf114b2e,0x4b641df1b4b554b1,0xe2fc5f5541df1b1b,0x6a6a866fa88a3e15,0xe1765e71e6be11e7,0x1e2be16e212f1e23,0x31e03e43e11e21e6,0x206b2e05e4be11e,0x11b51dfbb0022001,0xe106b1060361df0,0x40351df0bb000e10,0x71dfe61df874caf,0x1df1811df4551df7,0xb474b1dff71df845,0xe49b41b4751df74d,0x31b471e40081df30,0x1df351df03911df3,0x1df003311451df75,0x134e1be41e144065,0x20e021e01e31e07e,0x20010baf16202002,0x1df61e0251df2002,0x51dfa11df2660066,0xe02020e06002020c,0x6b861dfb11df2260,0x3e64e26b0e26b101,0x2d1f2040044db1df,0xc51df861df10200,0x100e1e0f0e1baf20,0xe0f2e0f74f0ee0f0,0x61df1125d09fe0f2,0x1e2618f9cf692f9,0xaaf211221162621e,0xe020020061610101,0x602440e0ed600662,0x6b1012c11df0e2,0x6616060606002002,0xf530df6162e16202,0x761df2530df21b07,0x21e600111b09cf06,0xfd81dfe81df62626,0x51df961dfd11dfd4,0x51df19cf16761df3,0x2d4f22f17f0ed4fa,0x3e2000e60602d4f,0xe01e27e01e20e11e,0x27f1e2be19e23e1b,0x10015335001e72e2,0x6bea1df71404116b,0xdf6b3e05f11df557,0xb00c61df1e0bdd61,0x71df47db44eb1df6,0x745f7271dfe1f814,0x88681df76747470c,0x451df271df8021df,0x2fc9f0e8116171df,0x92261681f677663,0x2e1daf002061a1df,0x611471df121dfdcf,0x6171dfd9fdcf1161,0x771a33adbacfa0f6,0x120033f022951df1,0x4f221dfe4fe4f144,0xdfd6fa71df321dfe,0xf0db71dfa51df971,0xdf147067437f0ee4,0xacfd71dfe71df421,0x3e1d8f771df8bfad,0x5e134e11e01e41e0,0x41e31e11e41e33e4,0x3e47e134e11e01e,0xe03e438b3e31e41e,0xbb51df2e03e41e31,0x3e4e61df3bf71df3,0x154e11e00e4081df,0x41df3be01e57e0be,0xf521dfcaf746047f,0xf1381df481df581d,0x1df33445c281dfe9,0x1dfd51df1e044362,0x1df3611df2e32d8d,0x41dddb11e0411471,0xdf2721df1e20e434,0x2daf2a9f9d1dfe41,0xa1df4233267b660e,0x16220e1daf246bf6,0x1df22f9f2100f2f0,0xf3344626781df298,0x1dfbaf1e0443821d,0x1df3311df2e3cdad,0x711baf0e01411441,0xf440344720ffa1df,0x2e50e0b81df4c81d,0x453351e7066e051b,0xe021121160e01400,0x1df00f3b4e38b372,0x3b061dff51df3b39,0x2fe3f61df3b291df,0xf191df0e3491df0,0xdf81b887700f40f0,0xa33a77661b61bbd1,0xf84114200211bdb1,0xbafd0b304fe17747,0xb3930ba0ba9a9a38,0x50f91b1b3591df34,0xf2e01e4411df2e39,0x42b9c691df2b161d,0xdf4402e41e31e03e,0xe002fe11e00e4791,0x4711df2e39e01e57,0xa91df8261df2e01e,0x5e41e31e03e481d,0xa4d1df0ba02fe11e,0xab8a0ba9a9a0b64f,0xf88d7fc91df8ab99,0x7f0e1860fab9b91d,0x7f3a0af0e87f7e18,0xb1df11364f7bfa38,0xdf4dddb42002e7fc,0xf12b21df2270f0a1,0x323200206b16a1d,0xfe14004044006002,0x205e2057f0e2002,0xdf2f21df3e260602,0x2002022001010db1,0x404112061e020323,0xf8031df882076671,0xcaf1db1551dfeb1d,0x1df84f0e861a1df,0xf02267766773a3a1,0x9f296f3144120098,0x1e43131df332002,0x89f2e34344662020,0xe10044141403344f,0x5e120e1027667020,0x1312f6b232320200,0x6f37667044006001,0xf0ddfb1df4139f88,0x1e431b3372a1dfa6,0x76f1b2e344770600,0x72062e0447414143,0x2af2e89e180e1711,0x366f79fa383a8ebf,0x744720021e71e611,0x42c1dff5f304f267,0x22b3fda1df20c1df,0xb43c1df02f828f70,0x71df1474db421f71,0x131f7446d38af9ba,0xfa71df04a1df71db,0x741f2a1df1b46f52,0xe1ecf0e105a1df,0xecf00471df10101,0x11214ff3f95ecf29,0x5fbcf62e04c1df00,0xc1df8431df880065,0x1b1b607ca1df00,0xe0404748877fbf08,0x121b221e060e0772,0x250e2001b602211b,0x8c1df2000e253f2,0xe124e1e5f63e025e,0x7e21e6ae294f1e2b,0x99f4a1df02531df,0xe201e60e27b1df22,0x602202207e203af2,0x31dfd0fd0f002260,0xdf651df1c1dfd0f6,0xf281df6aa1df68b1,0xed0f771dfbc9a1d,0xf2d0f66501df67f,0x3e33e01e6060662d,0x1e762e01e43731df,0xe473e41e31e03e4,0x66e05831df3e51e0,0x75e0571e57e01e7,0x72e21b221b22074e,0xd1b232324af271b7,0xf1b4da1df406f234,0x72712211b127ca1d,0xf7020266011b100,0xdf02a31df220202b,0xb1da1df12001b2c1,0x2323200cf0220206,0xa3f0e0200303f6b,0x200404220707020,0x206c1dfd61df1044,0xe100e150e106b01b,0xe0404003530e5003,0xdf6603c31df33114,0xdf1fa1df1610f1b1,0xf607e45e30344571,0xe1442e063e07a1d,0xdbf730df7e1730df,0xb4db41b3b1df3a3a,0x3f31df331102021,0x1071df4b1df361df,0x1441e34344caf1db,0x42e028a1df0e0414,0x5e45e3449e130e14,0x71cfb71df17115e0,0x1df41db191f61b47,0x421fda0df61b1bb7,0x1df2b0f068f91df6,0xf9a1df1b2cfacf38,0xcf52f52f131f06a1,0xacfcaf9cfbcf52f8,0x1b1b3a3a5af0e52f,0xdd03bf0202ba1df2,0x1e43341df3e341f,0xb1df181df561df2e,0xe0303e4671df01f2,0x1e07a1df07e41e31,0x1e31e03e4de134e1,0xc441df0c0c1e05e4,0xab1df751df3c1df0,0xdf1481df177761df,0x1df3cf6af0e0cd71,0xf66771b41b493f6c,0x54e141141b1faa1d,0xbe01e57e01e108e1,0xbe01e57e0be154e1,0x1e31e03e4be134e1,0x5541df3e51e05e4,0x1e54e06061b1b61e,0xd7e07c1df3e0523f,0xb606211b151b5503,0x2fcf60e5250061b1,0x67e09c1df6001e5,0x7e0be154e103d63e,0x61430df0e1be01e5,0x297af430df6160e1,0x1b0bcf01bab1df29,0xfeaf110201b71f1b,0x4c1dfeaf641dfea,0xbcf1171dfab1df06,0x942f0eaf00971df1,0xb1df0e06062e0292,0x41df3e34e05b1df6,0x3e41e762e01e438,0x11e00e473e41e31e,0xe71e685bf1e804fe,0xa41df9b765e71e61,0xc1df961df4c1df44,0x1df1581df1271df3,0x9b9b34f56f0e9be7,0x11717b2f7fb1df00,0xf1c1df80f0c1df7,0x1df02c41df2e244c,0x6b1b5c1df1b2208c,0x4e22bf2e20021e7,0xf0077022702a3f02,0xfc61df060d41dfc4,0xf60e0440c4f66c1d,0x400270e070e06090,0xf30b6d1dffc1df34,0xb0b5b0b0b0e3851d,0x1dfa61df0b3d1df4,0x371df0b1d1df0bb6,0x7d1df4b324f8bf1f,0x5cf32d1df34b16f3,0x8f4b0bbc1dfac1df,0xf0b0bf0bdc1df0b8,0xe03e54b95f4b0d1d,0x9e01e57e01e75]) b1v b9P b9V rfl (by decide+kernel)
def c0b:=toC16 b3k
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9W:193=b3k.length:=by decide+kernel
def b3l:=[a7Y,a7o,o2::a0R,a7V,a6z,i7::a0R,a7Z,a1I,a6Y,j3::a0R,a1a,a7X,k1::a0R,a2G,a7n,a70,aW::a0R,a71,a6q,a6y,a6f,b0::c9::J1,a6O,a5Y,a6n,a52,a6g,a1U]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9R:LevelN true b1i 7 b3l:=levelStep_fast (nl:=193) (nx:=c0b) (decHints b1V 1698 [0x102fb4f1e15b34e1,0x19bf01e140e16d0e,0xb4f4e1eb11c6f21e,0xfb4f8b4f73e168e1,0x78876b4f86872fb4,0x1f77ccfb76ec6c6,0x410e4e1f4147dc66,0x3e459f31e45b31e,0x4437c3e3cb4400e4,0x7ccfc73c2e00e44c,0x441e31e042c432e4,0xe219f2121e076e40,0x46f240223230e210,0x21d3e20e00e24022,0x67220cd0200d10f0,0x2209c0e207dc0e,0x2d6020020f005e2,0xe15b34e171e02267,0x1140e100e149f51,0x54e170e1f6f0e17d,0xe025257e01e107e1,0xb31e410e4f1f4149,0xf1e402e404f31e45,0xf3e399f71e437fb9,0xf7f6d7f2e01e4392,0xe41e31e0303e46ec,0xe0e7f00e40bf4403,0x1f11e04af29f0012,0x42e04050e030e0d,0x6e0505f52525522e,0x17de025257e01e76,0xb114bffd1e15b34e,0x114f21e1f9f01e18,0xe1fd4e170e174f0e,0xfd421f3fd347e143,0x1f404043fd31b300,0x39f3dd00d01b1b43,0x41f5b5b3345f25f,0x1f40f43f0f355f30,0x75f51f080f085f42,0xd2f438f72f60fc2f,0x2c490f70f4b2f040,0x20e01009c050f65f,0x200e42e030e02010,0x2b5f2323220020e0,0x21e041e622e04004,0x4432321e04b2f0,0x3f717022e0404044,0xcb77871e37710e7f,0x8383880e4271e027,0xa0f0641bc5f48e2f,0x5f38340e7ed77660,0x4404043737300646,0xf0e5b06700e74477,0x45f35f9f0dffcfd5,0xf13fc7ff5fe5f2bf,0xd133f158fad73fb0,0x148f71f1a3f53f13,0xf92f63f4d03f183f,0x43fe2f7c06f23fb5,0x31e48b4405f1d93f,0xe40e109f31e45b,0x3170e407f0e400e4,0x1411441133d310e,0xe488f198f178f010,0xb3f3e41e31e04432,0x40223230e24e00e4,0x260e20e1402269f2,0x1f1271f210e2170e,0x1011c0f05c011018,0x22051f0e2066166,0xd7f091f0204e202,0xf5c6022602260602,0x62b8f2c8f2e27dc0,0xd8f148f8d18d2162,0xd8d28d61a1f178f1,0x3cb1f628d26275f8,0x747873730e7eb776,0x12707072740e724f,0x1c3f1803f810e81e,0x17711661d3f6188f,0x61e71e6838f1e871,0x5b34e14e736f771e,0xbf01e141126f31e1,0xbf17f1e1e3f01e1a,0x141134e1f8f71e18,0xe05e41e31e03e4be,0xe168f21e15b34e11,0xe18d21140e179f0,0x3e103e124e170e16,0x2002085f0e200e16,0x34e102026062e02e,0xf76f1e116f81e15b,0xaf01e1a8f41e12a,0x84e1711da0df21e1,0xe68c2f1e81e179e1,0xd3e3765e71e61e71,0x2e03e41434f41434,0x5f4345b430e41e62,0x31e0304d2f434e4a,0x4470e460e402e41e,0x323f3e31e0205e40,0x762e03e4145bf414,0x495f4345b430e41e,0x41af04e41e31e05e,0x1e473e474461f01e,0xb33f8b18b38b11e0,0xf196f012e4114118,0x8b4c3f112f1d8f81,0x338b8b440f8b38b3,0x3345f18f8b8b5b8b,0x40e138b38b3008b,0xfc5f4c494f89f404,0x4f766f21bf1e0256,0x86f728fbd8c32f4,0xb86f0243f3e2010f,0x6f00e2126bf21201,0xf0e20701f1e7220b,0xf4f0e25b230e2050,0xf27bf2404e200232,0x7f00202208f2403a,0x2e00e2770a6f700e,0x1553f51525100227,0xc0f05c011011010,0x52e054e061e6f102,0xe046e0252532e050,0xd0e0b6f00e13e040,0x1f82f1e0a9f71e0c,0x4563f535355001,0xbf010e01091f2e04,0x2e041e0466c64f63,0xe044044353532e05,0xf1e00e400467f042,0xeb100b7f0e070020,0x112f1eb83feb1eb8,0xa1f6157fe6f6198f,0xebeb8eb2e7117116,0xb1b78876eb86860f,0xf7f64f638ebeb38e,0x41bed7fce9f22f76,0x67f2f1b4bc32f27f,0xe101b260c9f2676,0x4cb06fcb3cb3cbcb,0xf06b3f431f94f89f,0xfbe9f22f7b1f6084,0x11c32fd9f15d36f7,0xfcb3cb3cb4e8fc1f,0xcb38373006490f70,0x467f0433cbcb33cb,0xa6f3e74474400bf,0x260054fd6f2602d6,0x252550e4a2f15f00,0x10766766e0593f5,0x25251e054e06010e,0xe048e06032e06050,0xd57d1025e071e040,0xc0196f17da3f7d17,0x50d3f157f1c0f8d5,0xd57d5005080f7d7d,0xf47fa0f084f2e057,0x30fa7f0bb]) b1v b9Q b9W rfl (by decide+kernel)
def c0c:=toC16 b3l
theorem b9X:28=b3l.length:=rfl
def b9M:=[a0R]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9S:LevelN true b1i 8 b9M:=levelStep_fast (nl:=28) (nx:=c0c) (decHints b1V 35 [0x2cec1d4c5bfb3e5b,0xfbd3c7cbc30f2d8c,0xe5b72f1e5bfc1c20,0xf11f9c01fcccd0d6,0xdcad82f10f6cf0]) b1v b9R b9X rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3E:LowN true b1n b1i 9:=lowSearch b1p b9S (by decide+kernel)
def b1W:=2428305790247048
def b2n:=[0,1,2,3,4]
def b7g:L N3:=[(0,2,3),(1,1,3),(2,9,13),(3,3,11),(4,7,23)]
set_option maxHeartbeats 0 in
theorem b3W:baseOK b1W b2n b7g=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c0i:SliceProp true b2n b1W (12297829382473034410,5,[1,2,3,4],false):=mkSlice (w:=1) b3W b10 b4y (by decide+kernel)
def b4M:L SliceD:=[(12297829382473034410,5,[1,2,3,4],false)]
theorem b6p:∀ s∈b4M,SliceProp true b2n b1W s:=fun s h=>by unfold b4M at h;rcases mc.mp h with rfl|h;exact c0i;cases h
def c3F:List (Nat×L N3):=[(0,[])]
def b3X:Tabs:=(c3F.map (mkCut true b4M),[],[[]],[3,7,13,15,19],[0,1,2,4,5,6,8,9,10,11,12,14,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem c1M:TabsP true b2n b1W b3X:=mkTabsP (cutsGood b6p (by decide+kernel)) (by decide+kernel)
def c1K:=[8,128,8192,32768,524288]
def c1L:=[1,2,4,16,32,64,256,512,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def c0d:=toC16 b3X.cuts
def c0e:=toC16 (b3X.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c0f:DagCfg true b2n b1W b7g b3X 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) c1K c1L c0d c0e:=mkDagCfg b3W c1M (by decide+kernel)
def c3H:L LN:=[[0]]
def c0g:=[a0R]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0h:LevelN true b1W 5 c0g:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3H 2 [0x9e0]) c0f (LevelN_nil true b1W 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3G:LowN true b2n b1W 6:=lowSearch b3W c0h (by decide+kernel)
def b1e:=16188437396929961984
def b1f:=[0,1,2,3,4,5]
def b5j:L N3:=[(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19),(5,1,33)]
set_option maxHeartbeats 0 in
theorem b1g:baseOK b1e b1f b5j=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b6E:SliceProp true b1f b1e (18446744069414584320,9,[2,0,1,4,3],false):=mkSlice (w:=32) b1g b1m c3x (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6F:SliceProp true b1f b1e (12297829382473034410,9,[2,5,4,1,3],false):=mkSlice (w:=1) b1g b1p c3E (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6G:SliceProp true b1f b1e (281470681808895,7,[3,2,0,5,1],false):=mkSlice (w:=0) b1g b3P c3u (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6H:SliceProp true b1f b1e (4294967295,7,[2,0,1,4,3],false):=mkSlice (w:=0) b1g b1I c3z (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6I:SliceProp true b1f b1e (12297829379609722880,7,[1,3,4,2],true):=mkSlice (w:=33) b1g b1F b4r (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6J:SliceProp true b1f b1e (3689348814741910323,6,[0,2,3,5,4],false):=mkSlice (w:=0) b1g b3T c3B (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6K:SliceProp true b1f b1e (1085102592571150095,6,[0,5,1,4,3],false):=mkSlice (w:=0) b1g b3W c3G (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6L:SliceProp true b1f b1e (281470681743360,6,[3,2,0,1],false):=mkSlice (w:=32) b1g b1M b4v (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6M:SliceProp true b1f b1e (18374966859414961920,5,[2,0,1,5,4],false):=mkSlice (w:=8) b1g b3N c3r (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6N:SliceProp true b1f b1e (4294901760,5,[2,0,1,3],false):=mkSlice (w:=16) b1g b14 b3J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5n:SliceProp true b1f b1e (2459565876494606882,5,[2,3,5,4],false):=mkSlice (w:=1) b1g b2r b4V (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5o:SliceProp true b1f b1e (9838263505978427528,5,[2,4,5,3],false):=mkSlice (w:=3) b1g b3E c3c (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5p:SliceProp true b1f b1e (47851476196393130,5,[4,1,5,2],false):=mkSlice (w:=1) b1g b2r b4V (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5q:SliceProp true b1f b1e (14355442858917939,5,[0,2,4,5],false):=mkSlice (w:=0) b1g b4R c4d (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5r:SliceProp true b1f b1e (225176545447116,5,[2,3,0,5],false):=mkSlice (w:=2) b1g b3G c3f (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5s:SliceProp true b1f b1e (3689348813882916864,5,[0,2,3,4],false):=mkSlice (w:=32) b1g b2u b4Y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5t:SliceProp true b1f b1e (14757395255531667456,5,[2,0,4,3],false):=mkSlice (w:=34) b1g b2H b65 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5u:SliceProp true b1f b1e (71777214277877760,5,[0,4,1,2],false):=mkSlice (w:=32) b1g b2u b4Y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5v:SliceProp true b1f b1e (18446462598732840960,5,[2,0,1,3],false):=mkSlice (w:=48) b1g b14 b3J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5w:SliceProp true b1f b1e (723401728380766730,5,[5,1,4,3],false):=mkSlice (w:=1) b1g b10 b4y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5x:SliceProp true b1f b1e (4042322160,4,[0,3,1,4],false):=mkSlice (w:=4) b1g b2f b3y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5y:SliceProp true b1f b1e (4222189076152335,4,[0,1,5,4],false):=mkSlice (w:=0) b1g b4T c2t (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5z:SliceProp true b1f b1e (56294136361779,4,[0,3,5,2],false):=mkSlice (w:=0) b1g b4T c2t (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5A:SliceProp true b1f b1e (280375465148160,4,[2,0,5,1],false):=mkSlice (w:=8) b1g b4g b6u (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5B:SliceProp true b1f b1e (1085102592318504960,4,[0,1,4,3],false):=mkSlice (w:=32) b1g b3L b68 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5C:SliceProp true b1f b1e (17361641477096079360,4,[0,3,1,4],false):=mkSlice (w:=36) b1g b2f b3y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5D:SliceProp true b1f b1e (9570295239278626,4,[2,4,5],false):=mkSlice (w:=1) b1g b1y b1J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5E:SliceProp true b1f b1e (150117696964744,4,[2,3,5],false):=mkSlice (w:=3) b1g b1y b1J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5F:SliceProp true b1f b1e (2459565875921944576,4,[4,3,2],true):=mkSlice (w:=33) b1g b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5G:SliceProp true b1f b1e (9838263503687778304,4,[3,4,2],true):=mkSlice (w:=35) b1g b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5H:SliceProp true b1f b1e (47851476185251840,4,[2,1,4],true):=mkSlice (w:=33) b1g b1t b1w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5I:SliceProp true b1f b1e (14355442855575552,4,[0,2,4],false):=mkSlice (w:=32) b1g b4P c19 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5J:SliceProp true b1f b1e (187647121162240,4,[1,2,3],true):=mkSlice (w:=33) b1g b18 b3m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5K:SliceProp true b1f b1e (225176545394688,4,[2,3,0],false):=mkSlice (w:=34) b1g b1y b1J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5L:SliceProp true b1f b1e (3435921408,3,[2,0,3],false):=mkSlice (w:=18) b1g b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5M:SliceProp true b1f b1e (2814792717434890,3,[1,5,4],false):=mkSlice (w:=1) b1g b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5N:SliceProp true b1f b1e (37529424241186,3,[3,5,2],false):=mkSlice (w:=1) b1g b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5O:SliceProp true b1f b1e (2290649224,3,[2,4,3],false):=mkSlice (w:=3) b1g b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5P:SliceProp true b1f b1e (723401728212336640,3,[3,4,1],true):=mkSlice (w:=33) b1g b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5Q:SliceProp true b1f b1e (14757170078986272768,3,[2,0,3],false):=mkSlice (w:=50) b1g b1o b1q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5R:SliceProp true b1f b1e (280375465082880,3,[2,0,1],false):=mkSlice (w:=40) b1g b1o b1q (by decide+kernel)
def b4i:L SliceD:=[(18446744069414584320,9,[2,0,1,4,3],false),(12297829382473034410,9,[2,5,4,1,3],false),(281470681808895,7,[3,2,0,5,1],false),(4294967295,7,[2,0,1,4,3],false),(12297829379609722880,7,[1,3,4,2],true),(3689348814741910323,6,[0,2,3,5,4],false),(1085102592571150095,6,[0,5,1,4,3],false),(281470681743360,6,[3,2,0,1],false),(18374966859414961920,5,[2,0,1,5,4],false),(4294901760,5,[2,0,1,3],false),(2459565876494606882,5,[2,3,5,4],false),(9838263505978427528,5,[2,4,5,3],false),(47851476196393130,5,[4,1,5,2],false),(14355442858917939,5,[0,2,4,5],false),(225176545447116,5,[2,3,0,5],false),(3689348813882916864,5,[0,2,3,4],false),(14757395255531667456,5,[2,0,4,3],false),(71777214277877760,5,[0,4,1,2],false),(18446462598732840960,5,[2,0,1,3],false),(723401728380766730,5,[5,1,4,3],false),(4042322160,4,[0,3,1,4],false),(4222189076152335,4,[0,1,5,4],false),(56294136361779,4,[0,3,5,2],false),(280375465148160,4,[2,0,5,1],false),(1085102592318504960,4,[0,1,4,3],false),(17361641477096079360,4,[0,3,1,4],false),(9570295239278626,4,[2,4,5],false),(150117696964744,4,[2,3,5],false),(2459565875921944576,4,[4,3,2],true),(9838263503687778304,4,[3,4,2],true),(47851476185251840,4,[2,1,4],true),(14355442855575552,4,[0,2,4],false),(187647121162240,4,[1,2,3],true),(225176545394688,4,[2,3,0],false),(3435921408,3,[2,0,3],false),(2814792717434890,3,[1,5,4],false),(37529424241186,3,[3,5,2],false),(2290649224,3,[2,4,3],false),(723401728212336640,3,[3,4,1],true),(14757170078986272768,3,[2,0,3],false),(280375465082880,3,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem b5k:∀ s∈b4i,SliceProp true b1f b1e s:=fun s h=>by unfold b4i at h;rcases mc.mp h with rfl|h;exact b6E;rcases mc.mp h with rfl|h;exact b6F;rcases mc.mp h with rfl|h;exact b6G;rcases mc.mp h with rfl|h;exact b6H;rcases mc.mp h with rfl|h;exact b6I;rcases mc.mp h with rfl|h;exact b6J;rcases mc.mp h with rfl|h;exact b6K;rcases mc.mp h with rfl|h;exact b6L;rcases mc.mp h with rfl|h;exact b6M;rcases mc.mp h with rfl|h;exact b6N;rcases mc.mp h with rfl|h;exact b5n;rcases mc.mp h with rfl|h;exact b5o;rcases mc.mp h with rfl|h;exact b5p;rcases mc.mp h with rfl|h;exact b5q;rcases mc.mp h with rfl|h;exact b5r;rcases mc.mp h with rfl|h;exact b5s;rcases mc.mp h with rfl|h;exact b5t;rcases mc.mp h with rfl|h;exact b5u;rcases mc.mp h with rfl|h;exact b5v;rcases mc.mp h with rfl|h;exact b5w;rcases mc.mp h with rfl|h;exact b5x;rcases mc.mp h with rfl|h;exact b5y;rcases mc.mp h with rfl|h;exact b5z;rcases mc.mp h with rfl|h;exact b5A;rcases mc.mp h with rfl|h;exact b5B;rcases mc.mp h with rfl|h;exact b5C;rcases mc.mp h with rfl|h;exact b5D;rcases mc.mp h with rfl|h;exact b5E;rcases mc.mp h with rfl|h;exact b5F;rcases mc.mp h with rfl|h;exact b5G;rcases mc.mp h with rfl|h;exact b5H;rcases mc.mp h with rfl|h;exact b5I;rcases mc.mp h with rfl|h;exact b5J;rcases mc.mp h with rfl|h;exact b5K;rcases mc.mp h with rfl|h;exact b5L;rcases mc.mp h with rfl|h;exact b5M;rcases mc.mp h with rfl|h;exact b5N;rcases mc.mp h with rfl|h;exact b5O;rcases mc.mp h with rfl|h;exact b5P;rcases mc.mp h with rfl|h;exact b5Q;rcases mc.mp h with rfl|h;exact b5R;cases h
def c2T:List (Nat×L N3):=[(9,[]),(6,[]),(5,[]),(13,[]),(14,[]),(7,[]),(15,[]),(8,[]),(20,[]),(17,[]),(10,[]),(21,[]),(12,[]),(11,[]),(3,[]),(16,[]),(23,[]),(19,[]),(34,[]),(31,[]),(22,[]),(26,[]),(33,[]),(27,[]),(0,[]),(28,[]),(24,[]),(30,[]),(1,[]),(4,[]),(29,[]),(35,[]),(40,[]),(18,[]),(6,[(2,1,3)]),(38,[]),(6,[(2,2,4)]),(19,[(2,0,2)]),(7,[(0,0,3)]),(32,[]),(2,[(0,0,1)]),(2,[(2,0,1)]),(3,[(0,2,4)]),(7,[(0,0,1)]),(37,[]),(3,[(0,2,4),(2,1,5)]),(25,[]),(36,[]),(3,[(2,2,4)]),(0,[(1,0,4)]),(26,[(3,0,2)]),(26,[(3,1,2)]),(19,[(2,1,3)]),(33,[(3,1,2)]),(3,[(2,0,4)]),(7,[(2,0,1)]),(0,[(2,0,4)]),(3,[(0,0,4)]),(27,[(3,0,2)]),(3,[(2,3,4)]),(3,[(0,0,2)]),(2,[(0,0,1),(0,0,4)]),(1,[(1,0,4)]),(0,[(2,0,4),(0,2,4)]),(1,[(1,0,2),(3,4,5)]),(1,[(1,4,2),(3,0,5)]),(3,[(0,2,4),(3,5,3)]),(3,[(2,0,4),(3,5,2)]),(0,[(1,3,4),(0,2,4)]),(1,[(1,0,2)]),(1,[(1,2,4)]),(1,[(3,0,1),(1,5,2)]),(7,[(0,0,1),(0,0,3)]),(39,[]),(3,[(2,2,4),(3,5,0)]),(1,[(1,3,0),(3,0,1),(2,5,4)]),(1,[(3,3,2),(1,5,4),(3,0,1)]),(1,[(1,3,0),(2,5,4)]),(1,[(2,0,4),(0,3,4)]),(1,[(1,0,2),(3,5,1)]),(1,[(3,0,1),(0,3,4)]),(1,[(2,1,2),(2,0,4),(0,3,4)]),(0,[(0,0,4)]),(0,[(3,0,4)]),(1,[(3,0,1)]),(0,[(1,0,2),(0,2,4)]),(1,[(1,2,4),(2,1,2)]),(1,[(2,3,4),(3,0,1)]),(1,[(3,3,2),(1,5,4)]),(1,[(2,3,4),(1,5,0),(3,0,1)]),(0,[(0,2,4)]),(1,[(0,3,4)]),(1,[(3,0,3)]),(4,[(1,1,2)]),(0,[(1,2,0),(2,5,4)]),(0,[(2,0,3),(2,2,4)]),(0,[(2,0,4),(1,5,2)]),(1,[(1,0,2),(0,3,4)]),(1,[(3,0,1),(1,5,4)]),(1,[(3,0,1),(1,5,2),(3,4,6)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(2,2,4)]),(0,[(3,0,2)]),(1,[(2,0,4)]),(0,[(1,3,4),(2,2,4)]),(1,[(1,0,4),(1,5,2)]),(1,[(1,0,4),(3,0,1)]),(1,[(1,2,4),(1,0,2)]),(1,[(2,1,2),(0,3,4)]),(1,[(2,2,4),(3,0,1)]),(1,[(1,0,2),(3,4,2),(3,5,1)]),(0,[(2,0,3)]),(1,[(1,0,3)]),(0,[(2,0,3),(3,0,4)]),(1,[(0,3,4),(1,5,2)]),(1,[(1,2,4),(0,3,4)]),(1,[(1,4,2),(3,3,5)]),(1,[(2,1,2),(1,0,4)]),(1,[(2,1,2),(2,0,4)]),(1,[(0,3,4),(3,0,1),(1,6,4)]),(1,[(3,0,1),(1,4,2),(3,0,6)]),(1,[(0,0,3)]),(1,[(0,0,4)]),(1,[(2,1,2)]),(1,[(2,3,4)]),(1,[(3,0,4)]),(0,[(1,0,3),(0,2,4)]),(0,[(2,2,4),(2,0,4)]),(1,[(1,0,2),(2,2,4)]),(1,[(2,1,2),(0,0,4)]),(1,[(2,3,4),(1,5,0)]),(1,[(3,0,1),(1,5,3)]),(1,[(3,0,3),(3,0,1)]),(1,[(3,0,4),(3,0,1)]),(1,[(0,3,4),(3,0,1),(1,6,2)]),(1,[(0,3,4),(3,0,1),(1,6,5)]),(1,[(1,2,4),(2,1,2),(0,3,4)]),(0,[(1,0,3),(2,2,4)]),(0,[(2,0,3),(3,0,2)]),(1,[(1,0,3),(3,0,1)]),(1,[(1,2,4),(3,0,1)]),(1,[(1,3,2),(3,0,5)]),(1,[(1,3,4),(3,0,1)]),(1,[(2,1,2),(0,0,3)]),(1,[(2,1,2),(2,3,4)]),(1,[(2,1,2),(3,0,4)]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1),(3,3,4)]),(1,[(3,0,1),(3,5,3)]),(1,[(3,0,1),(3,5,4)]),(1,[(3,0,2),(1,5,4)]),(1,[(3,3,2),(1,5,0)]),(1,[(3,4,2),(1,5,0)]),(1,[(0,3,4),(1,0,2),(3,4,6)]),(1,[(0,3,4),(1,0,2),(3,5,6)]),(1,[(0,3,4),(1,0,2),(3,6,1)]),(1,[(3,0,1),(2,2,3),(0,3,4)]),(0,[(1,2,4)]),(0,[(1,3,4)]),(0,[(3,2,4)]),(1,[(1,2,3)]),(1,[(2,0,2)]),(1,[(2,0,3)]),(1,[(2,2,4)]),(1,[(3,3,4)]),(0,[(1,2,3),(2,0,4)]),(0,[(2,0,3),(1,0,4)]),(0,[(2,0,4),(3,5,2)]),(1,[(0,2,4),(3,0,1)]),(1,[(0,3,4),(3,5,1)]),(1,[(1,0,2),(2,3,4)]),(1,[(1,0,3),(0,3,4)]),(1,[(1,2,3),(2,0,4)]),(1,[(1,2,3),(3,0,1)]),(1,[(1,3,2),(3,4,5)]),(1,[(1,4,2),(0,3,5)]),(1,[(2,0,2),(1,5,4)]),(1,[(2,0,2),(2,3,4)]),(1,[(2,1,2),(3,0,3)]),(1,[(2,2,3),(0,3,4)]),(1,[(3,0,1),(0,2,3)]),(1,[(3,0,2),(3,0,1)]),(0,[(0,2,4),(2,1,5),(2,0,4)]),(1,[(0,3,4),(3,3,2),(1,6,0)]),(1,[(0,3,4),(3,5,2),(3,0,1)]),(1,[(2,3,4),(3,0,1),(1,6,4)]),(1,[(3,0,1),(1,5,3),(2,6,4)]),(1,[(3,0,1),(3,4,2),(1,6,5)]),(1,[(3,0,2),(1,5,4),(3,0,1)]),(1,[(3,3,2),(1,5,4),(3,0,6)]),(0,[(1,0,3)]),(0,[(0,2,4),(2,1,5)]),(0,[(1,2,0),(0,5,4)]),(1,[(0,0,4),(3,5,1)]),(1,[(0,3,4),(1,5,0)]),(1,[(1,0,2),(3,0,1)]),(1,[(1,2,4),(2,3,4)]),(1,[(1,2,4),(3,0,2)]),(1,[(2,0,4),(3,5,1)]),(1,[(2,1,2),(2,2,4)]),(1,[(2,3,4),(2,0,4)]),(0,[(0,2,4),(1,0,3),(3,4,6)]),(0,[(0,2,4),(1,0,3),(3,5,6)]),(1,[(0,3,4),(3,2,1),(1,6,0)]),(1,[(0,3,4),(3,3,2),(1,6,4)]),(1,[(1,0,2),(3,0,1),(3,4,5)]),(1,[(1,2,4),(3,0,1),(0,3,4)]),(1,[(1,3,2),(3,0,1),(3,4,5)]),(1,[(1,4,2),(3,0,5),(3,2,1)]),(1,[(1,4,2),(3,2,1),(1,6,0)]),(1,[(2,3,0),(3,0,1),(1,6,2)]),(1,[(2,3,4),(3,0,1),(1,6,2)]),(1,[(3,0,1),(1,4,2),(3,3,6)]),(1,[(3,0,4),(3,0,1),(1,6,2)]),(1,[(3,3,2),(1,5,4),(0,0,6)]),(1,[(3,3,2),(3,0,1),(1,6,2)]),(0,[(2,2,3)]),(1,[(0,2,4)]),(1,[(1,3,4)]),(1,[(2,2,3)]),(1,[(3,0,2)]),(1,[(3,2,3)]),(1,[(3,2,4)]),(34,[(2,1,2)]),(0,[(0,2,4),(1,5,0)]),(0,[(1,0,3),(3,4,5)]),(0,[(1,2,3),(1,0,4)]),(1,[(0,3,4),(3,5,2)]),(1,[(1,2,3),(1,0,4)]),(1,[(1,2,4),(2,2,3)]),(1,[(2,0,2),(3,5,1)]),(1,[(2,0,4),(3,5,3)]),(1,[(3,2,1),(1,5,0)]),(1,[(3,2,3),(3,0,1)]),(1,[(3,3,0),(1,5,4)]),(1,[(3,3,4),(1,5,0)]),(0,[(0,2,4),(2,1,5),(1,0,3)]),(1,[(1,0,2),(1,4,2),(3,5,1)]),(1,[(1,0,2),(2,2,4),(3,0,1)]),(1,[(1,2,4),(2,1,2),(2,3,4)]),(1,[(1,3,0),(0,3,4),(2,5,4)]),(1,[(2,3,4),(1,0,2),(3,5,6)]),(1,[(2,3,4),(1,0,2),(3,6,1)]),(1,[(2,3,4),(2,0,2),(1,6,5)]),(1,[(2,3,4),(2,0,2),(3,6,1)]),(1,[(3,3,2),(1,5,0),(1,4,2)]),(1,[(3,3,2),(3,0,1),(1,6,5)]),(0,[(0,2,4),(3,5,0)]),(0,[(1,4,3),(0,2,5)]),(0,[(2,0,3),(0,2,4)]),(1,[(0,0,4),(1,5,2)]),(1,[(0,3,0),(3,5,1)]),(1,[(0,3,2),(1,5,0)]),(1,[(1,0,2),(0,4,5)]),(1,[(1,2,4),(1,0,4)]),(1,[(1,4,2),(0,0,5)]),(1,[(0,3,4),(1,5,2),(3,0,1)]),(1,[(0,3,4),(1,5,2),(3,6,1)]),(1,[(1,0,2),(0,4,5),(3,5,1)]),(1,[(1,0,2),(3,4,5),(3,5,1)]),(1,[(1,0,4),(3,0,1),(1,6,2)]),(1,[(1,3,0),(3,0,1),(0,5,4)]),(1,[(1,3,2),(3,0,1),(1,6,2)]),(1,[(1,4,2),(0,0,5),(3,2,1)]),(1,[(1,4,2),(0,3,5),(3,2,1)]),(1,[(2,0,4),(2,2,3),(0,3,4)]),(1,[(2,0,4),(3,5,3),(3,2,1)]),(1,[(3,0,1),(1,4,2),(0,3,6)]),(1,[(3,0,1),(1,5,2),(0,4,6)]),(1,[(3,0,1),(3,5,4),(3,6,2)]),(0,[(1,2,3)]),(0,[(3,3,4)]),(1,[(0,0,2)]),(1,[(0,2,3)]),(9,[(1,0,3)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,2,4),(1,5,3)]),(0,[(2,2,4),(1,5,0)]),(0,[(3,2,0),(1,5,4)]),(1,[(0,4,2),(3,5,1)]),(1,[(1,0,2),(1,0,4)]),(1,[(1,0,2),(3,0,3)]),(1,[(1,0,2),(3,0,4)]),(1,[(1,0,4),(2,2,4)]),(1,[(1,2,4),(2,0,4)]),(1,[(1,3,0),(0,5,4)]),(1,[(2,0,4),(1,5,3)]),(1,[(2,0,4),(2,2,3)]),(1,[(2,0,4),(2,2,4)]),(1,[(2,4,2),(1,5,0)]),(1,[(3,0,1),(3,5,2)]),(1,[(3,0,2),(3,5,1)]),(1,[(3,2,4),(3,0,1)]),(1,[(3,3,0),(3,5,1)]),(1,[(3,3,2),(3,5,1)]),(1,[(3,4,2),(3,5,1)]),(0,[(1,2,0),(0,2,4),(2,5,4)]),(0,[(2,2,4),(1,0,3),(3,5,6)]),(0,[(2,2,4),(1,5,0),(2,0,3)]),(1,[(0,3,4),(1,5,0),(3,2,1)]),(1,[(0,3,4),(1,5,2),(3,2,1)]),(1,[(0,3,4),(3,5,1),(3,3,2)]),(1,[(1,0,2),(3,0,1),(1,6,2)]),(1,[(1,2,4),(1,0,2),(0,3,4)]),(1,[(1,2,4),(2,3,4),(3,0,1)]),(1,[(1,2,4),(3,0,1),(2,2,3)]),(1,[(1,2,4),(3,0,2),(3,0,1)]),(1,[(1,3,2),(3,0,5),(1,4,2)]),(1,[(1,4,2),(0,3,5),(0,0,5)]),(1,[(1,4,2),(0,3,5),(3,0,5)]),(1,[(1,4,2),(3,3,5),(0,0,5)]),(1,[(1,4,2),(3,3,5),(3,0,5)]),(1,[(1,4,2),(3,3,5),(3,2,1)]),(1,[(2,3,0),(1,0,2),(3,6,1)]),(1,[(2,3,4),(1,5,0),(2,0,2)]),(1,[(2,3,4),(1,5,0),(3,2,1)]),(1,[(3,0,1),(0,4,2),(1,5,6)]),(1,[(3,0,2),(3,0,1),(1,6,2)]),(1,[(3,0,4),(1,0,2),(3,6,1)]),(1,[(3,3,2),(3,5,4),(3,0,1)]),(0,[(2,0,3),(1,5,4)]),(0,[(2,0,4),(1,0,2)]),(0,[(2,2,4),(3,5,0)]),(1,[(0,0,2),(1,5,4)]),(1,[(0,0,4),(3,5,2)]),(1,[(0,4,2),(1,0,5)]),(1,[(1,0,2),(0,3,5)]),(1,[(1,0,2),(2,1,2)]),(1,[(1,0,4),(1,0,3)]),(1,[(1,0,4),(1,3,5)]),(1,[(1,0,4),(2,2,3)]),(1,[(1,2,4),(1,2,3)]),(1,[(2,0,4),(1,5,2)]),(1,[(2,3,0),(1,5,2)]),(1,[(2,3,4),(1,5,2)]),(1,[(3,0,4),(1,5,2)]),(1,[(3,0,4),(3,0,2)]),(1,[(3,3,2),(3,5,4)]),(3,[(2,0,4),(2,3,4)]),(0,[(2,2,4),(2,0,3),(1,6,5)]),(0,[(2,2,4),(3,5,0),(1,0,3)]),(1,[(0,3,4),(2,0,4),(1,6,2)]),(1,[(1,0,2),(0,3,5),(3,5,1)]),(1,[(1,0,4),(1,0,2),(3,6,1)]),(1,[(1,2,4),(2,1,2),(2,0,4)]),(1,[(1,3,0),(2,5,4),(1,6,0)]),(1,[(1,3,2),(2,0,4),(3,4,5)]),(1,[(1,3,2),(3,0,5),(1,6,4)]),(1,[(1,3,2),(3,0,5),(3,0,1)]),(1,[(1,3,2),(3,4,5),(1,6,0)]),(1,[(2,0,4),(1,4,2),(3,3,6)]),(1,[(2,0,4),(3,5,1),(1,6,2)]),(1,[(2,1,2),(1,0,4),(2,2,4)]),(1,[(2,1,2),(2,0,4),(2,2,4)]),(1,[(2,1,2),(2,3,4),(2,0,4)]),(1,[(2,3,0),(3,2,1),(1,6,0)]),(1,[(2,3,4),(1,0,2),(3,4,6)]),(1,[(2,3,4),(3,2,1),(1,6,0)]),(1,[(3,0,1),(3,4,2),(1,6,0)]),(1,[(3,0,1),(3,5,4),(1,6,2)]),(1,[(3,0,2),(1,5,4),(0,3,6)]),(1,[(3,0,2),(3,5,1),(1,4,2)]),(1,[(3,0,4),(3,0,2),(3,0,1)]),(1,[(3,0,4),(3,2,1),(1,6,0)]),(1,[(3,3,2),(1,5,0),(2,0,4)]),(1,[(3,3,2),(1,5,0),(2,6,4)]),(1,[(3,3,2),(1,5,0),(3,0,1)]),(1,[(3,3,2),(1,5,0),(3,6,1)]),(1,[(3,3,2),(1,5,4),(2,0,4)]),(1,[(3,3,2),(1,5,4),(2,0,6)]),(1,[(3,3,2),(2,0,4),(1,6,5)]),(1,[(3,4,2),(1,5,0),(3,6,1)]),(20,[(1,1,3)]),(0,[(1,2,3),(3,0,5)]),(0,[(1,2,3),(3,4,5)]),(0,[(1,4,3),(3,0,5)]),(0,[(1,4,3),(3,2,5)]),(0,[(2,4,3),(1,5,0)]),(0,[(3,2,4),(1,5,0)]),(1,[(0,0,2),(3,5,1)]),(1,[(0,3,2),(3,5,1)]),(1,[(1,0,4),(2,5,2)]),(1,[(1,0,4),(3,0,2)]),(1,[(1,0,4),(3,5,2)]),(1,[(2,0,2),(2,1,2)]),(1,[(3,2,4),(2,1,2)]),(7,[(0,3,0),(2,2,4)]),(1,[(0,3,2),(1,5,0),(3,0,1)]),(1,[(0,3,2),(3,0,1),(1,6,5)]),(1,[(0,3,4),(1,5,2),(3,3,2)]),(1,[(1,0,4),(1,4,2),(3,3,6)]),(1,[(1,0,4),(3,2,1),(1,6,0)]),(1,[(1,2,4),(2,1,2),(1,0,4)]),(1,[(2,0,4),(1,4,2),(3,0,6)]),(1,[(2,0,4),(3,4,2),(1,6,0)]),(1,[(2,0,4),(3,4,2),(3,6,1)]),(1,[(2,3,4),(1,5,0),(1,0,2)]),(1,[(3,0,1),(1,5,2),(0,3,6)]),(1,[(3,0,4),(1,0,2),(3,4,6)]),(1,[(3,0,4),(1,5,2),(3,2,1)]),(1,[(3,0,4),(3,0,2),(3,6,1)]),(1,[(3,3,2),(1,5,4),(1,0,4)]),(1,[(3,3,2),(1,5,4),(1,0,6)]),(1,[(3,3,2),(3,5,1),(1,4,2)]),(1,[(3,3,2),(3,5,1),(2,0,4)]),(20,[(0,1,2)]),(0,[(1,0,3),(0,0,2)]),(0,[(1,0,3),(0,0,4)]),(0,[(1,0,3),(2,0,4)]),(0,[(1,0,4),(0,0,4)]),(0,[(1,0,4),(2,0,2)]),(0,[(3,0,2),(2,0,2)]),(1,[(0,3,0),(1,5,2)]),(0,[(0,2,4),(2,0,4),(1,6,5)]),(0,[(0,2,4),(2,1,5),(2,0,3)]),(0,[(1,2,3),(2,0,4),(3,6,5)]),(0,[(2,0,4),(1,0,2),(0,2,4)]),(0,[(2,0,4),(3,5,2),(1,0,3)]),(1,[(0,0,4),(1,5,2),(3,2,1)]),(1,[(0,0,4),(1,5,2),(3,6,1)]),(1,[(0,3,0),(1,5,2),(3,2,1)]),(1,[(0,3,2),(1,5,0),(3,6,1)]),(1,[(1,0,2),(3,4,5),(3,2,1)]),(1,[(1,0,2),(3,4,5),(3,6,1)]),(1,[(1,0,4),(1,0,2),(3,4,6)]),(1,[(1,0,4),(1,4,2),(3,0,6)]),(1,[(1,0,4),(1,5,2),(3,3,6)]),(1,[(1,0,4),(3,0,2),(1,6,4)]),(1,[(1,0,4),(3,0,2),(3,6,1)]),(1,[(1,0,4),(3,4,2),(1,6,0)]),(1,[(1,0,4),(3,4,2),(3,6,1)]),(1,[(1,0,4),(3,5,2),(3,6,1)]),(1,[(1,2,4),(1,0,2),(2,3,4)]),(1,[(1,3,0),(1,0,4),(2,5,4)]),(1,[(2,0,2),(1,5,4),(3,2,1)]),(1,[(2,0,4),(1,5,2),(3,4,2)]),(1,[(2,0,4),(3,5,1),(3,4,2)]),(1,[(3,0,2),(1,4,2),(0,3,6)]),(1,[(3,0,4),(1,5,2),(3,0,2)]),(1,[(3,0,4),(3,0,2),(1,6,4)]),(1,[(3,3,2),(1,5,0),(1,0,4)]),(1,[(3,3,2),(3,5,1),(1,0,4)]),(0,[(1,0,2),(0,0,2)]),(0,[(1,0,4),(2,0,4)]),(0,[(1,0,4),(3,2,5)]),(0,[(1,2,3),(0,0,5)]),(0,[(1,4,3),(0,0,5)]),(0,[(2,0,4),(3,0,4)]),(0,[(2,2,0),(1,5,3)]),(0,[(2,4,3),(3,5,0)]),(0,[(3,2,4),(3,5,0)]),(3,[(0,0,4),(3,5,3)]),(0,[(0,0,4),(1,0,4),(3,5,6)]),(0,[(0,2,0),(1,2,0),(3,5,6)]),(0,[(0,2,4),(1,4,3),(0,0,6)]),(0,[(0,2,4),(2,0,3),(1,6,5)]),(0,[(0,2,4),(2,0,4),(1,6,2)]),(0,[(1,2,0),(0,2,4),(1,6,3)]),(0,[(1,2,3),(2,0,4),(3,0,5)]),(0,[(2,2,4),(1,4,3),(0,0,6)]),(1,[(0,3,4),(1,5,0),(1,4,2)]),(1,[(0,3,4),(1,5,0),(1,6,2)]),(1,[(0,3,4),(1,5,0),(3,3,2)]),(1,[(0,3,4),(1,5,0),(3,6,1)]),(1,[(0,3,4),(1,5,2),(1,0,2)]),(1,[(0,3,4),(1,5,2),(1,0,6)]),(1,[(0,3,4),(3,3,2),(1,6,5)]),(1,[(0,3,4),(3,5,1),(1,0,2)]),(1,[(1,3,0),(0,3,4),(1,6,2)]),(1,[(1,3,0),(0,3,4),(3,6,1)]),(1,[(2,4,2),(1,5,0),(3,2,1)])]
def b21:Tabs:=(c2T.map (mkCut true b4i),[],[[]],[13,19,29,30,33,35,41,45,46,47,51,53,55,62,63],[1,3,5,9,17,27,28,34,37,39,40,42,43,44,49,50,52,54,57,58])
set_option maxHeartbeats 0 in
theorem c0t:TabsP true b1f b1e b21:=mkTabsP (cutsGood b5k (by decide+kernel)) (by decide+kernel)
def c0r:=[8192,524288,536870912,1073741824,8589934592,34359738368,2199023255552,35184372088832,70368744177664,140737488355328,2251799813685248,9007199254740992,36028797018963968,4611686018427387904,9223372036854775808]
def c0s:=[2,8,32,512,131072,134217728,268435456,17179869184,137438953472,549755813888,1099511627776,4398046511104,8796093022208,17592186044416,562949953421312,1125899906842624,4503599627370496,18014398509481984,144115188075855872,288230376151711744]
def b6w:=toC16 b21.cuts
def b6x:=toC16 (b21.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b1h:DagCfg true b1f b1e b5j b21 473 473 1048575 15 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) c0r c0s b6w b6x:=mkDagCfg b1g c0t (by decide+kernel)
def b1k:L LN:=[[0,3,4,1,2,5,8,6,9,18,11,16,10,7,17,19],[12,13,15,22,23,21,25,27,26,20,32,31,34,38,35,37],[14,30,36,40,41,42,43,45,33,50,48,49,28,44,51,47],[53,24,55,39,56,52,64,65,58,54,59,71,61,79,62,63],[46,66,86,488,57,67,483,68,77,484,510,604,473,60,72,97],[119,485,489,493,496,511,715,1006,29,74,75,76,80,122,475,481],[486,498,500,584,78,87,92,136,480,490,492,495,497,515,518,531],[1002,1069,81,476,479,487,499,502,507,521,533,534,545,547,618,69],[70,82,83,84,85,88,89,491,494,504,506,517,543,91,95,96],[98,99,501,505,508,513,516,525,529,530,574,651,670,684,800,870],[73,100,101,102,105,106,107,108,109,110,111,112,115,116,118,239],[503,509,512,514,519,526,527,532,541,542,548,549,550,579,585,603],[612,615,631,693,700,765,767,783,796,799,804,90,94,117,120,121],[129,132,137,144,149,162,180,477,478,523,524,528,537,538,544,546],[551,562,580,582,587,590,598,613,616,617,638,640,642,665,725,786],[794,795,836,837,876,880,1127,103,123,124,125,126,127,130,131,133],[134,135,138,143,155,156,474,482,599,602,607]]
def b2v:=[fL::xW]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6y:LevelN true b1e 3 b2v:=levelStep_fast (nl:=0) (nx:=[]) (decHints b1k 0 []) b1h (LevelN_nil true b1e 2) rfl rfl (by decide+kernel)
def b6O:=toC16 b2v
theorem b6B:1=b2v.length:=rfl
def b2w:=[[i0,f1,b0,c9,fW],i0::U6,[i0,b0,d6,i1,e3],[i0,b0,c9,i1,cK],iB::e2::xW,s4::e9::fK::qV,[s4,e9,e2,c9,hN],s4::fL::sP,s4::gS::sP,s4::e2::0xcc0cee0ecc0cee0e::rF,t3::i4::s2::rW,l8::fL::sP,l8::gS::sP,l8::aL::wZ,l8::gZ::wZ,e4::e2::t6::qN,[e4,e2,d6,b6,cH],0xffff000000f0::i9::wG,0xffff0000f0f0::i9::wG,y1::eL::u7::qC,kX::w9::sP,f1::aV::aC::qV,[f1,b0,w6,g8,f3],[e9,e2,c9,hN,c8],[e9,e2,c9,w7,h0],eH::B7,i9::0x22aa22aa22aa20a0::sQ,g3::b0::u7::qN,lY::U7,mD::U6,[i2,jK,aL,c9,d0],[j3,e2,c9,g8,f3],[j3,t8,b0,c9,g8],[w8,aB,aL,c9,d0],[d3,s2,b6,i6,h0],e2::aT::tG,e2::i3::xY,e2::i3::xZ,e2::q4::sX,e2::i5::r2::qC,e2::z2::l4::qC,e2::z2::uE,e2::U8,e2::c9::hL::qC,[e2,c9,b6,0xff00ff0ff000f000,c8],e2::U9,e2::dT::sX,[e2,k6,b6,0xff0fff0fff0f0000,c8],e2::V0,i3::t8::s2::qD,[i3,aW,aL,d6,b6],i3::b0::0xcc00eca0cc00eeaa::qD,q4::t8::vH,i5::aV::aC::qD,z2::N8,t8::b0::xW,[t8,b0,b6,d0,aF],aU::aV::vC,aU::b0::u7::qN,mY::aL::yB,[aB,aL,c9,n9,d0],mZ::aL::sP,nA::gY::sP,aV::nI::sP,aV::gY::sP,aV::aC::yC,aV::aC::wH,nD::aL::sP,aC::b0::u7::qV,[b0,d6,b6,cS,f3],[b0,d6,b6,hP,f3],b0::u7::xX,b0::nY::xA,[b0,l5,o7,0xfafaf0f0fafafafa,d0],[b0,r2,b6,i6,h0],b0::0xeeeecccceeeecccc::yD,u7::c9::s2::qN,s2::V1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b2C:LevelN true b1e 4 b2w:=levelStep_fast (nl:=1) (nx:=b6O) (decHints b1k 12 [0xf9b9b0e11f31f31f,0x911f11f931f31]) b1h b6y b6B rfl (by decide+kernel)
def b2E:=toC16 b2w
theorem b2D:78=b2w.length:=rfl
def b2K:=[0x22aa22aa::a4j,[0xaa000000aa,b0,d6,c9,b6,l9],0x20a00000000::a3d,gF::a2H,gF::a2k,gF::c9::N9,i0::a3d,i0::l8::V2,i0::gI::zM,i0::f1::aC::tZ,i0::f1::H8,[i0,f1,b0,c9,n8,e3],[i0,f1,b0,c9,i1,e3],i0::a2I,i0::a4k,i0::i4::O0,i0::i7::D8,i0::i7::O1,[i0,i7,b0,c9,g8,g7],[i0,i7,b0,c9,n8,d0],i0::i7::V2,i0::a4j,[i0,i9,b0,c9,b6,aG],i0::g3::H8,i0::i2::b0::k6::qA,i0::a4l,i0::cN::zM,i0::a3e,i0::a4m,i0::a3f,i0::e2::C9,i0::e2::y2::sM,i0::a4n,i0::e2::G2,i0::a2H,i0::e2::zW,i0::mH::zJ,i0::l6::O3,i0::a4o,i0::aU::H8,i0::aK::V2,i0::aC::V4,i0::b0::d6::g8::rK,i0::b0::d6::tD,i0::b0::i8::sW,i0::b0::c9::n8::qI,[i0,b0,c9,b6,cF,d0],[i0,b0,c9,b6,d0,hV],i0::b0::c9::i1::qI,i0::d6::c9::s2::qN,i0::c9::N9,iB::a3d,iB::a02,eD::s4::e9::wG,eD::s4::fK::sP,eD::s4::e2::0xcccceeeecccccccc::qD,eD::a2I,s4::e4::e9::wG,s4::e9::v2::uJ,s4::e9::e2::dT::rF,s4::i9::J2,s4::d3::v2::sP,s4::d3::e2::yF,s4::d3::e2::xW,s4::fK::sP,s4::iZ::zX,s4::e2::q4::sZ,[s4,e2,c9,b6,hN,d0],s4::e2::V5,s4::a4p,[s4,e2,c9,b6,pE,d2],s4::e2::0xcccccececccccece::sZ,t3::a2I,t3::e9::e2::xB,t3::e9::j2::tZ,t3::a4k,t3::i4::b0::d6::rW,t3::e2::jS::tA,t3::t6::zK,t3::t6::b0::tA,t3::jS::N9,t3::s2::V6,kP::e4::y8::vH,[gG,i2,j3,b0,c9,d0],gG::i3::V7,[gG,b0,c9,b6,n9,d0],gG::a07,0xa0a0aaaaaaaa::a07,[l8,i4,d3,b0,c9,i1],[l8,u6,d3,b0,c9,d0],[l8,u6,d3,b0,c9,i6],[l8,d3,b0,d6,b6,i6],[l8,d3,b0,c9,w2,i6],[l8,d3,b0,c9,i1,l0],l8::aT::zM,l8::z2::b0::d6::rF,l8::dR::b0::sZ,l8::a3g,l8::a3h,[l8,b0,c9,i1,d0,s6],l8::a4q,eE::e4::O1,fB::a02,fB::a2k,fB::a3i,bI::e4::O1,eF::a2I,[e4,f1,b0,l5,o7,b6],[e4,f1,b0,c9,b6,fW],e4::e9::i7::wG,e4::e9::v2::wG,e4::e9::e2::j2::qV,e4::e9::e2::i8::qC,e4::e9::e2::xB,e4::e9::e2::tG,e4::e9::e2::wK,e4::i4::e2::tU,e4::i4::b0::d6::rW,e4::i7::t2::tZ,e4::a4j,e4::i9::J2,e4::y7::U7,e4::0xa0a0aaa0a0a0aaa::O6,e4::bX::B3,e4::t2::E5,e4::cN::i5::vH,e4::e2::o6::tG,e4::e2::t6::sM,e4::e2::i5::vC,e4::e2::i5::sW,[e4,e2,d6,b6,h4,e3],e4::t6::H8,e4::t6::b0::tA,[e4,i5,b0,b6,cF,d0],e4::y8::J3,e4::0xa0a0a000a0a0a000::O6,e4::aB::U7,[e4,b0,l2,b6,cH,d0],e4::b0::aY::wH,[e4,b0,d6,l5,o7,b6],[e4,b0,d6,b6,i1,e3],[e4,b0,d6,b6,aM,e3],[e4,b0,d6,b6,aD,e3],[e4,b0,d6,b6,cH],[e4,b0,d6,b6,cH,d0],e4::b0::i8::yG,e4::b0::c9::oK::qD,[e4,c9,s2,b6,q2,e3],gI::a4r,kW::a4s,kW::d3::V9,y1::fF::T6,y1::aT::zO,y1::i3::N8,y1::t8::zO,y1::b0::u7::sQ,kX::a1D,f1::eH::zO,[f1,j3,b0,c9,g8,f3],[f1,d3,b0,c9,fW,c8],[f1,d3,b0,c9,hO,c8],f1::d3::b0::w6::sB,f1::aV::E5,f1::gZ::E5,[f1,aC,b0,c9,b6,l9],[f1,b0,c9,b6,l9,p4],f1::b0::c9::fW::qF,f1::b0::w6::sX,z5::a3j,z5::b0::c9::i1::qY,0xcc0fcf00cc00c0::a0R,gJ::a4t,e9::gL::B7,e9::fE::B7,e9::g3::b0::d6::sJ,[e9,v2,e2,c9,fU,b6],e9::fK::B7,e9::e2::i3::l4::qC,e9::e2::i3::uE,e9::e2::q4::sO,e9::e2::i5::sO,e9::e2::j2::bC::qV,e9::e2::bC::sQ,e9::e2::aZ::sQ,e9::e2::c9::y9::qC,e9::e2::c9::fU::qC,e9::e2::c9::xD,e9::e2::c9::xE,e9::e2::c9::b6::rI,e9::e2::K8,e9::e2::c9::b6::rM,[e9,e2,k6,b6,c8,pZ],e9::i3::N8,e9::t8::zO,e9::mQ::zO,[e9,b0,d6,c9,w7,c8],[e9,b0,d6,c9,w7,h0],e9::b0::aZ::xB,e9::a3k,e9::s2::W0,eH::a1c,eH::a05,0xf033ff00f000f0::a1e,dM::a1t,lI::a4u,lI::a1t,cL::gN::B3,cL::a4s,i4::a4v,[i4,d3,nB,b0,c9,c8],[i4,d3,aK,b0,c9,i1],i4::d3::b0::d6::rQ,i4::d3::b0::bL::qC,i4::d3::b0::k6::rQ,i4::e2::t6::sO,i4::t6::l4::tM,i4::t6::b0::uE,i4::j2::l4::rS,i4::l4::s2::qC,i4::fP::K7,i4::b0::d6::uN,i4::b0::c9::r2::qC,i4::b0::c9::g8::qG,i4::b0::c9::i1::qG,i4::b0::r2::wM,[i4,b0,b6,h0,pY],i4::s2::uE,i7::t2::b0::c9::qF,i7::a3h,aR::b0::hH::sP,aR::b0::O9,0xff00a000ff00a0::a1t,i9::fF::zM,i9::a4v,i9::a4u,i9::eM::B7,i9::e2::q4::sO,i9::e2::j2::uJ,i9::e2::l4::sQ,i9::e2::y2::sO,[i9,e2,c9,b6,hT,c8],[i9,e2,c9,b6,0xffff000000000000,d2],i9::a1t,[i9,e2,c9,b6,c8,0xffffffff00ff00f0],[i9,e2,c9,b6,c8,pY],[i9,e2,c9,b6,c8,0xfffffffff0f0f0f0],[i9,e2,c9,b6,c8,pZ],[i9,e2,c9,b6,c8,0xfffffffffffff0f0],i9::e2::H9,i9::j2::W1,i9::l4::c9::s2::qC,i9::b0::O9,i9::c9::s2::uE,fF::aW::T6,fF::w9::zM,cX::a2l]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b40:LevelN true b1e 5 b2K:=levelStep_fast (nl:=78) (nx:=b2E) (decHints b1k 176 [0x32f32f9a3f42f42f,0x1f7bcf72f862f11f,0x3f33fb5f6c5d23fa,0x2f32f31fd7f983f4,0xfd9fc9fd2f08fbc3,0xcfd9f91f5dbb5d93,0x93fd9fcbbb4dc9fc,0xf8b8b2d13fd2f97f,0xfebb0f9eb9eb8bb0,0x952f61f9e0f0aff9,0x8b5d4b9b9b10f11f,0xfeb9b5d80f4b09b,0xb702280f2971f9b8,0xb10f32f2931f31f8,0x1f9b0e98b98b8b98,0xf95d4b8d9b2299b7,0x1f11f31f03f81ff2,0x11f10fd4fd4f03f3,0xa5fd9f5d9b03f62c,0xf802dfb5f5d9b87f,0xabab62f913ffb8b7,0x2d4baa4b0eab8b4b,0x4baa4b1eaba2eaba,0xc4f05fe2f8db9b0f,0x2d81fc4fb3f33f]) b1h b2C b2D rfl (by decide+kernel)
def b2L:=[lQ::a1J,lQ::a0R,0xa020a000a020a00::a4w,0xa0a08000a0a0a0a::a1e,iN::u6::I1,iN::a2l,iN::a4x,y7::d3::W3,y7::a3k,0xa8a0aaa0a8a0aaa::a4w,lX::a3f,fG::a02,fG::o6::A3,fG::a1u,fG::a1e,g3::aT::zK,g3::w0::b0::uA,g3::b0::d6::wN,g3::a4y,dN::a1n,lY::a4z,lZ::a4r,[mB,b0,d6,b6,cS,c8],bX::d3::b0::d6::rK,mD::a3e,[i2,j3,aL,b0,c9,d0],i2::d3::bY::uK,i2::jK::W6,i2::b0::c9::w6::qJ,i2::b0::c9::dV::qJ,i2::b0::k6::sS,u6::d3::l6::uK,u6::d3::i5::uK,u6::d3::i5::b0::qM,u6::d3::b0::d6::qA,u6::d3::W3,u6::d3::V9,[u6,d3,b0,c9,oM,c8],[u6,d3,b0,c9,pJ,c8],u6::fP::A3,u6::fP::I1,[iQ,d3,b0,c9,cJ,c8],iQ::a3l,iQ::b0::c9::xG,j3::d3::e2::wI,j3::a4p,j3::a3g,[j3,b0,d6,c9,g8,f3],w8::aI::zM,w8::aB::W6,w8::aL::zM,w8::b0::c9::g8::qJ,[w8,b0,c9,d0,kF,c8],l7::d3::e2::tL,l7::d3::b0::bK::qA,l7::d3::b0::i8::qA,l7::b0::c9::r2::qA,d3::mE::A3,d3::v2::e2::yF,d3::v2::U6,d3::e2::i3::tA,d3::a4m,d3::e2::i5::tU,d3::e2::i5::sM,d3::e2::j2::yF,d3::e2::j2::tG,d3::e2::I0,d3::e2::W7,[d3,e2,c9,b6,kF,c8],[d3,e2,c9,b6,l0,h0],d3::e2::D1,d3::bY::b0::vS,d3::dP::O3,d3::dP::b0::wO,d3::i3::N9,d3::i5::b0::w2::qA,d3::i5::b0::xF,d3::i5::b0::vM,d3::i5::O3,d3::z2::B3,d3::dR::zK,d3::0xa020a000a020a000::I1,d3::aB::W3,d3::nB::b0::c9::qQ,d3::nC::A3,d3::nC::I1,d3::nF::B3,d3::nF::V9,[d3,aK,b0,c9,i1,l0],d3::b0::d6::xF,[d3,b0,d6,b6,cS,c8],[d3,b0,d6,b6,hP,c8],[d3,b0,d6,b6,aM,c8],[d3,b0,d6,b6,i6,h0],[d3,b0,d6,b6,cJ,c8],d3::b0::d6::wO,d3::b0::d6::i1::qU,d3::b0::bK::tO,d3::b0::bL::tH,d3::b0::bL::wO,d3::b0::i8::tH,[d3,b0,i8,b6,kJ,c8],d3::b0::w1::tH,[d3,b0,c9,w2,i6,p4],[d3,b0,c9,w2,cJ,c8],d3::b0::c9::n8::qM,d3::b0::c9::hO::qA,d3::b0::c9::i1::qM,d3::b0::k6::tD,d3::b0::cC::tD,d3::d6::s2::tH,d3::s2::P1,bA::b0::nY::sZ,0xfc30ff00fc30ff0::a0T,iT::a06,fI::a4A,gR::a2l,t2::i5::P2,t2::a3l,fJ::a1t,iW::a06,aI::a02,aI::a07,iY::e2::D9,mG::a02,mG::a0R,eL::a4y,0x22a822a822a822a8::mP::zI,v2::e2::mI::uJ,v2::e2::mK::sP,v2::a4p,fL::a02,fL::a0R,iZ::eM::zJ,gS::a02,gS::a0R,0x22aa222a22aa2222::a0U,eM::a4m,e2::mI::zL,e2::mK::zJ,e2::o6::i5::sO,e2::o6::A1,e2::o6::B5,e2::aT::zJ,e2::t6::A5,e2::i3::K9,e2::i3::zV,e2::i3::L0,e2::i3::B8,e2::q4::l4::sM,e2::q4::C7,e2::q4::b6::p3::qB,e2::q4::A4,e2::q4::zZ,e2::i5::l4::qC,e2::z2::A9,e2::z2::zL,e2::eN::zI,e2::j2::fN::uJ,e2::j2::fO::sP,e2::j2::zV,e2::j2::c9::b6::rE,e2::fN::zL,e2::t8::zJ,e2::w0::D4,e2::l4::wK,e2::cO::zJ,e2::fO::zJ,e2::d6::W9,e2::d6::b6::cH::qB,e2::a4B,e2::X0,e2::i8::G5,e2::c9::r2::tO,e2::c9::r2::uS,e2::a4C,[e2,c9,fU,b6,cK],e2::a4D,e2::a4E,e2::a4F,e2::a4G,e2::c9::b6::hN::qA,e2::c9::X6,e2::a4H,e2::a2m,e2::a4I,e2::a1W,[e2,c9,b6,jZ,cK,d2],e2::c9::b6::0xf2faf0f0f2faf2fa::qA,[e2,c9,b6,d0,c8,0xffff020affff0000],e2::c9::X7,a75,[e2,c9,b6,d0,c8,0xffff20a0ffff22aa],[e2,c9,b6,d0,c8,fA],[e2,c9,b6,d0,c8,cV],[e2,c9,b6,d0,c8,0xffffdf5fffff0000],e2::a14,e2::c9::X8,e2::a1X,e2::a3m,e2::c9::X9,e2::c9::b6::pE::qB,e2::a4J,[e2,c9,b6,kF,c8],e2::a4K,0x22aaa2aa22aaaaaa::a0U,o6::l4::b0::tH,o6::l4::b0::uY,o6::b0::X0,o6::b0::c9::yK,o6::a3k,o6::b0::P6,aT::aU::zK,aT::aW::zO,aT::a1u,aT::a1e,aT::a05,aT::a3i,t6::b0::b6::rO,l6::b0::Y2,l6::b0::I3,i3::t8::V7,i3::a3g,i3::aW::N8,i3::aL::V7,i3::b0::d6::g8::sH,i3::b0::d6::u4::sH,[i3,b0,d6,b6,d0,eY],i3::b0::d6::xY,i3::b0::d6::xZ,[i3,b0,d6,b6,l0,f3],i3::b0::nU::sX,i3::b0::bL::sX,i3::b0::i8::sX,i3::b0::w1::sX,i3::b0::c9::n8::qJ,i3::a4q,i3::b0::Y3,i3::d6::s2::sX,dQ::b0::bL::sM,q4::a3n,i5::aV::J3,i5::aC::b0::wJ,i5::b0::d6::r2::qC,i5::b0::B8,0x333f030f333f0000::a0R,cZ::a4L,gT::b0::i8::sX,z2::a3o,z2::nJ::B3,z2::a3p,z2::a06,z2::d6::s2::sO,eN::a3q,eN::a3r,dR::aW::P2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b41:LevelN true b1e 5 b2L:=levelStep_fast (nl:=78) (nx:=b2E) (decHints b1k 139 [0x3f75f2c72f8b8d99,0x5fe4fe4f857f57fc,0x4ff4f985fe4f31f8,0x1ff0f0cc3f00f4f0,0xd3fae3fa5d5d77fa,0xfd3f24f15fe7fb7f,0x14f18fd3f2d31f32,0xf7e0fd2f9f2f5d5d,0xf0f80f9b95f61f42,0x87fabebf0fe3f67f,0xf9b5d95fabab1a5f,0x77f5d4bcbcb23f71,0x2fc3f5d9bebcbcba,0xc3f5b13f91f8e4f6,0xcbcbf0fa1ff0f67f,0x22fb8bfb95f4b97b,0xfd5f0e90ea4b99ab,0xe7fe9fc7fe9fa02d,0x24ff0f67f15f931f,0xfc5fa1f0a02df18f,0x87ffba5f77fa7fa7,0xb7f]) b1h b2C b2D rfl (by decide+kernel)
def b2M:=[dR::nJ::zK,j2::fN::W1,j2::a3g,j2::b0::nW::sP,j2::a3h,j2::b0::c9::r2::qN,[j2,b0,c9,b6,w7,d0],[j2,b0,c9,b6,d0,eY],[j2,b0,c9,b6,d0,0xffffcf0f33ff0000],j2::b0::c9::xY,j2::b0::c9::xZ,gU::a06,t8::aW::zO,t8::aK::zM,t8::b0::hE::sQ,t8::a1Y,t8::a3s,a76,t8::a1e,t8::a4M,t8::a1D,t8::a2J,t8::a3i,w0::aU::b0::uA,w0::aC::b0::uJ,w0::a06,w0::b0::c9::xY,w0::c9::s2::uA,mQ::a0R,l4::s2::G6,l4::s2::tH,0x3c3c3c003c3c3c00::a0W,jG::a06,cO::a07,0x3ff30ff03ff30ff0::a0T,fO::a1e,0x88008a0a88008800::a0R,0x8800a8a08800aaaa::a0R,0x8808aa0a8808aa0a::a1d,0x88880a0a88880000::a06,aU::b0::d6::wN,aU::a4y,mY::a3n,0x8a0a88008a0a8a0a::a0R,aB::a3k,aB::b0::c9::yR,fP::a2l,fP::a4x,mZ::a06,nA::a1e,aV::a1u,aV::a4z,aV::a3t,aV::a1e,nD::a06,fQ::a0U,0xaa00a0a0aa00aaaa::a1D,aW::b0::u7::sQ,aW::b0::U9,0xaa00aa0aaa00a000::a0R,aK::a3h,[aK,b0,c9,i1,d0,s6],aK::a4q,0xaaaa0000aaaaaaaa::b0::l5::xI,nI::b0::V5,aL::b0::hH::sP,[aL,b0,c9,b6,n9,d0],aL::a07,[gY,b0,c9,b6,w7,d0],gY::b0::V5,gZ::a1u,gZ::a07,[aC,b0,d6,c9,b6,l9],aC::b0::l5::wJ,b0::0xc000cf0fc000cc00::zJ,b0::nP::O7,b0::x8::E6,b0::0xc3c3c300c3c3c300::zI,b0::d6::U8,b0::d6::hH::sX,b0::d6::c9::hL::qC,[b0,d6,c9,b6,w7,e3],[b0,d6,c9,b6,l9,p4],b0::d6::U9,b0::d6::dU::tH,b0::d6::V0,b0::d6::g8::h4::qG,b0::d6::Y2,b0::d6::b6::n9::qZ,b0::d6::b6::aM::qF,b0::d6::V1,b0::d6::b6::xG,b0::d6::b6::0xfff3ccf0fff3ccf0::qB,b0::d6::I3,b0::d6::i1::tV,b0::0xcc00cf0fcc00c000::zJ,b0::u7::A0,b0::u7::c9::xZ,b0::u7::zW,b0::U8,b0::u7::zY,[b0,aZ,c9,b6,q2,e3],[b0,i8,b6,d0,f3,cU],b0::i8::E6,[b0,i8,b6,d0,cU,z0],[b0,i8,b6,d0,j8,z0],b0::i8::b6::kJ::qF,b0::nZ::zV,b0::fS::O9,b0::y2::O9,b0::l5::oC::xI,[b0,l5,o7,b6,oP,d0],b0::l5::o7::wJ,b0::l5::o7::n9::qP,b0::c9::hI::sX,b0::c9::V0,b0::c9::w6::g8::qJ,b0::c9::g8::i1::qG,b0::c9::u4::i1::qG,b0::c9::w2::xG,[b0,c9,n8,d0,aO,f3],[b0,c9,n8,d0,bH,f3],b0::c9::n8::uM,[b0,c9,eR,b6,d0,hV],[b0,c9,b6,w7,o4,aQ],b0::c9::b6::cS::qJ,b0::c9::b6::hP::qJ,b0::c9::b6::kC::qJ,b0::c9::b6::0xf3ff030ff3ff0000::qA,[b0,c9,b6,o4,0xfc00ff0ffc00fc00,c8],[b0,c9,b6,d0,dG,f3],[b0,c9,b6,d0,dG,z0],b0::c9::V1,[b0,c9,b6,d0,aP,f3],[b0,c9,b6,l0,kH,c8],b0::c9::w7::q2::qO,[b0,c9,w7,d0,g7,h0],b0::c9::0xf0fcf0fcf0fcf0f0::sS,[b0,c9,i1,d0,aO,f3],[b0,c9,i1,d0,pI,c8],[b0,c9,i1,d0,c8,0xffff0f0ff0f00000],[b0,c9,i1,d0,c8,0xffff0f0ff0fc0000],a7p,[b0,c9,i1,d0,bH,f3],b0::c9::i1::uM,b0::c9::0xf0fcf0fcf0fcfcfc::sS,b0::r2::P1,d6::c9::s2::wN,u7::a3i,c9::s2::X6,c9::s2::P3,c9::s2::P4,c9::s2::X7,c9::s2::X8,c9::s2::X9,s2::a4N,s2::a4O,s2::b6::d0::pP::qB,s2::P6,s2::n9::E7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b42:LevelN true b1e 5 b2M:=levelStep_fast (nl:=78) (nx:=b2E) (decHints b1k 96 [0x9a02dfc5f985f1e9,0xabeb4b2d4b4babfb,0x7f43fe5f0babeb1e,0xd712df04f2df3f9c,0x12dfb12df2afe5f8,0xf3affb9c12df1af8,0xdff3f9812df4aff7,0x3f1af712df52fc12,0x923f08fb12df2afa,0x31f24fe3f033fb5f,0x3f9932f10fd5f18f,0x1f52e972f99d7f94,0x7f014f03f1e075f3,0x1eab2d08f8d915fe,0xb4bd3f4b4bababeb,14]) b1h b2C b2D rfl (by decide+kernel)
def b2x:L LN:=(b2K++(b2L++b2M))
theorem b1z:LevelN true b1e 5 b2x:=LevelN_append b40 (LevelN_append b41 b42)
def b1D:=toC16 b2x
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b1B:672=b2x.length:=by decide+kernel
def b2N:=[0xfc000000fc::e4::i4::tZ,0x20a0000020a::s4::a4P,0x20a0000020a::a54,gF::a6Z,0x3ff00000000::a1J,0x3ff00000000::a4Q,i0::lB::a0R,i0::f1::e9::zO,i0::f1::a2n,i0::f1::a26,i0::f1::a2o,i0::f1::a1k,i0::f1::a1Y,i0::f1::a15,i0::f1::a2i,i0::f1::a05,i0::f1::E5,i0::f1::a07,i0::iF::a0R,i0::e9::a2n,i0::e9::i2::A3,i0::a7q,i0::e9::a05,i0::i4::a0R,i0::i4::zO,i0::i7::i9::zM,i0::i7::g3::zM,i0::i7::a3R,i0::i7::a4R,i0::i7::a16,i0::i7::b0::y2::sP,i0::i7::a3v,[i0,i7,b0,c9,b6,p3,d0],i0::i7::a3S,i0::i9::a1c,i0::i9::a22,i0::g3::a2o,i0::g3::a1k,i0::g3::a05,i0::cM::a0R,i0::i2::a4S,i0::i2::a05,i0::bA::zM,i0::fJ::a0R,i0::a77,i0::a02,i0::a7r,i0::q4::a1k,i0::a7s,i0::a78,i0::a79,i0::b0::l2::zW,i0::a8a,i0::b0::nT::zJ,i0::b0::d6::y2::sM,i0::a8b,i0::b0::d6::G2,i0::a6Z,i0::b0::d6::zW,i0::a1u,i0::a60,i0::a8c,i0::b0::fR::zJ,i0::b0::jQ::zJ,i0::a6P,i0::a1n,i0::b0::i8::zS,i0::a8d,i0::b0::y2::K1,i0::a8e,i0::b0::c9::Y9,i0::b0::c9::g8::tE,i0::a8f,i0::a15,i0::b0::c9::n8::sU,i0::a8g,i0::a8h,i0::a1J,i0::a8i,[i0,b0,c9,b6,d0,dH,c8],i0::a8j,i0::a7t,[i0,b0,c9,b6,d0,eV,c8],i0::a8k,[i0,b0,c9,b6,d0,aG,e7],[i0,b0,c9,b6,d0,g7,e3],i0::a07,i0::a1M,bS::f1::Z5,bS::bB::zM,bS::bB::a2L,bS::a44,bS::b0::c9::jV::vE,[bS,b0,c9,b6,d0,g7,p4],eD::a3d,eD::a02,s4::e4::D8,s4::e9::a1t,s4::e9::J2,s4::d3::D8,s4::a7u,s4::v2::zX,s4::a8l,s4::e2::dT::sZ,t3::a7q,t3::e9::b0::d6::xB,t3::e9::a1e,t3::a02,t3::a2H,t3::o6::a0R,t3::o6::a1e,t3::a2k,t3::a1u,t3::b0::d6::jS::tA,t3::a60,t3::b0::d6::V6,t3::b0::aZ::A0,[t3,b0,c9,b6,q2,d0,h0],[t3,b0,c9,b6,d0,g7,h0],kP::a61,eE::e4::e9::zM,[eE,e4,e9,b0,k6,b6,d0],eE::a57,fB::a50,fB::a6r,j9::e4::a02,j9::e4::a07,j9::z5::a45,j9::i4::a45,j9::a6s,j9::a8m,b0m,fC::e4::f1::zM,fC::a6s,[fC,b0,c9,b6,d0,aO,d2],bI::e4::e9::zM,bI::e4::a3v,bI::b0::x8::zI,bI::a57,eF::a7q,eF::a6P,eF::a1n,eF::a1M,e4::f1::l7::E5,e4::f1::i5::b0::qN,e4::f1::H8,e4::f1::b0::l5::qN,[e4,f1,b0,c9,n8,b6,e3],[e4,f1,b0,c9,o7,b6,c8],[e4,f1,b0,c9,o7,b6,e3],[e4,f1,b0,c9,b6,i1,e3],e4::f1::Z5,e4::cW::a0R,e4::e9::i7::i2::tZ,e4::e9::i7::V4,e4::e9::g3::B3,e4::e9::i2::E5,e4::e9::e2::B4,e4::e9::a02,e4::a2I,e4::e9::j2::V4,e4::e9::b0::x8::sQ,[e4,e9,b0,d6,i8,b6,c8],e4::e9::b0::d6::xB,e4::e9::a1u,e4::e9::a47,e4::e9::a48,e4::e9::b0::w1::sQ,e4::e9::b0::a0b,e4::e9::a1J,[e4,e9,b0,c9,b6,dY,c8],e4::e9::a3t,[e4,e9,b0,c9,b6,d0,eZ],e4::e9::a1e,e4::a4k,e4::i4::a1Y,e4::i4::E5,e4::i7::D8,e4::i7::o6::zM,e4::i7::O1,[e4,i7,b0,c9,g8,b6,g7],[e4,i7,b0,c9,n8,b6,d0],[e4,i7,b0,c9,b6,i1,d0],e4::i7::b0::a0c,e4::lL::zM,e4::aA::a1Y,e4::i9::a1c,e4::lN::a02,e4::g3::r0::J3,e4::g3::a49,e4::g3::H8,e4::bX::a0R,e4::i2::a17,e4::i2::a49,e4::i2::a1M,e4::l7::i5::zM,e4::l7::a1u,e4::l7::b0::c9::xI,e4::t2::a0R,e4::t2::zO,e4::a4l,e4::cN::zM,e4::cN::a05,e4::mF::a02,e4::a3e,e4::e2::o6::zJ,e4::a3f,e4::e2::C9,e4::e2::a2p,e4::a4n,e4::e2::a18,e4::e2::a00,e4::a7r,e4::e2::a1h,e4::a2H,e4::e2::zW,e4::mJ::zJ,e4::o6::a2k,e4::o6::a1u,e4::o6::a1e,e4::o6::a05,e4::t6::a1k,e4::l6::b0::J5,e4::i5::b0::l2::sW,e4::i5::b0::aY::sW,e4::i5::b0::d6::sW,e4::i5::H8,e4::i5::O6,e4::i5::a4g,e4::i5::b0::Y9,[e4,i5,b0,b6,aD,d0,e3],[e4,i5,b0,b6,i6,e3],e4::a4o,e4::mN::a0R,e4::j2::b0::a0c,e4::a78,e4::y8::zK,e4::aJ::a3x,e4::jD::a0R,e4::dA::zM,e4::dA::a0R,e4::dA::a05,e4::fQ::zJ,e4::b0::l2::a0d,e4::b0::aY::zW,e4::b0::cR::zW,e4::b0::jP::sP,e4::b0::d6::l5::qN,e4::b0::d6::a0b,[e4,b0,d6,c9,eQ,b6,c8],[e4,b0,d6,c9,o7,b6,c8],[e4,b0,d6,c9,o7,b6,e3],[e4,b0,d6,c9,b6,q2,e3],[e4,b0,d6,c9,b6,g7,e3],e4::a44,e4::b0::d6::g8::wM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b43:LevelN true b1e 6 b2N:=levelStep_fast (nl:=672) (nx:=b1D) (decHints b1k 1569 [0xb90b29b0b227b7b,0xaf2af20b2298b8b9,0x46bbb32f5b15f1b3,0x9f934df7cc12a3df,0x682e6cb69c9f83fd,0x554df99cb98898b8,0x980e989cb888b899,0xf6672df91c5382df,0xf0f0fa1f089f2f81,0x6fbe0f696fbb0fb5,0x2df0e9b0f33fe3f9,0xf61f9b0f998b9c7,0x1f1cb5f2e9ccf55e,0xf62fe2f8bbc91c66,0x2a2df52f91a2df13,0xb980fa3f056905f9,0x80f6a3f990e62d68,0xb3f081c2df98b98b,0xb71f8d990db2df8b,0x8c4f00c4f97ffb8,0xf03f42f4d2df0d4f,0x1c91f91f4c1cbe2d,0xdf4c4c504c05097f,0xc383df5db842f802,0xdfcc57fc3fd3f4cc,0x3df0ecc5d0eccf53,0x5f52f85f93f72f89,0xfe4f70a3df5d71f9,0xf9c3df07d4ff4f75,0xf8d9060fdd3df075,0xf68b50952f3df7c3,0xf7b095067f4c834d,0x3f685f924df900e4,0xdf900f4fc24df092,0x34df95d3fe9f0934,0xdf9b0f8b95f47f0b,0xe9c34df724df9f14,0x77f57fa02df998b2,0x91f998b9b0f987f9,0xa3f23f4cd34df1e9,0xb4c4c95095a1f92c,0x2f05f1e4cdbdbfbf,0x644df8b08b7dbfbe,0x80f8b23fb3ffb950,0xfbfb4c4cc4f62fbc,0xfbf2f33f1e4cdbdb,0x62d68b9500fb50db,0x96998b966a54df1e,0x54df791c0db81c8b,0x42f03f5961c091ce,0x5fbbf0e655024df6,0xe3f1e6f0fb5fd2fa,0x2e98b998b94c981f,0x89faf3d98b913f1c,0xbcb55cbcb8893d1e,0x8cb958cb8cbcb00c,0xb94b1e89b24df998,0xfb805994b988989c,0xb0af1afbbb7fbbbb,0xb4dbb4d32fc12dfb,0xbbccbbcca7f0ecbb,0xd5fcb1ebbcce83df,0x4debeb7bb7bbcbcb,0xafbb5dbbbbcb9bbb,0x1dfe5fcb93fd7f1,0x3fe5fcb43f8d5f1b,0xb0ccba7fabc7f5b4,0xccb5b5b0ccb5b5ba,0x12dfbb04ff9f32f0,0xccbcb712df2ebb8,0x3fe7f7e90dfc5fcc,0xbb4d1b9b1b1b04f9,0xfbb43f5bebeb5beb,0x5bb12df1b2af1b04,0xab0e1b9b93fbbf3f,0x4d4dab1b1bbb4dab,0xdf812dfbbc7fabbb,0x2df16f24f14f9c92,0xf03a2df24f4af9d9,0xcbbbb451df79f92d,0x7bbeb77ccf83df7c,0x718fbbbb8814f8eb,0xb7bbeb7783f093df,0x7aa3df08b884af8e,0xbb0e7ba3df00b3df,0xbeb60ffd3df78bbb,0x8bbb88b78009eb7b,0x9589cb924f877877,0x89cb94b889a24df9,0x22df8b994b98b989,0x7f8b5af2d98b18f9,0x822dfa22df8b9ebf,0x9700578b9eb08f8b,0xdf164df808b064df,0xf5f98bf5f208bb22,0x32df142df0acf5f3,0x265dcc709042df0f,0x42df208b062661bf,0x28f9242df608b022,0xb4c0bdb1cfbfb4c,0xb998bfb90b0b4c0b,0xc91e0b90b0b990b0,0xb1e20b98b8b90b99,0xb88cbcb0b8b0b9b0,0x20bcaf22cb0bb0ff,0xfb90b9220bcb880b,0xc0b0b2298229fb99,0xf98b0b7af220b4d2,0xf61f7af998b0e9e0,0x89faf3d92542dfca,0xdff42df90293d889,0x52df782df8af2451,0xf092df4b552dffb4,0xcc5d82fa42df9b14,0xf682df8af9af879b,0xf492df982dfd5f28,0xdf8838fc42df8852,0x34f82f224fe5f742,0x98ba42df216f38f2,0xc42df98b9af4b2fb,0x24b268b34f0b4b0b,0x208b4b208b4b907d,0xba3f8bf7f8b8b9b7,0x2df9b0b0e29b0b27,0x980f68b2aaf9b2d4,0xb227b7b98b8b9552,0xbcb8820b0b9b2e20,0x9b88ebcbeb71f5dc,0xd0b4b0b058af884b,0xb0b4d0be2ffbfb4,0x2f05f42dfc4f0b4b,0x28052b62df281ff,0xb4b004d0bfb0e,0xcb873f5dcc0052df,0xb4d4d4b8b4b4bfcf,0xb4d4b91fae2df4b4,0x4b4b662df4b220b4,0x52df02e24b4b1e4d,0xc4b2913fe52df204,0xf62ffb0e024b97d9,0x80e64c6f42df552d,0x88cb0b88cbcb4c4c,0xcbcbb3f7dcbcb55,0xbaf4b088cb8cbcb0,0xbbbebbbcb79bcc5d,0xcfcbebbbeb72f5db,0xcc5d742dfcbebeb7,0x5d77bbbbdcf873f7,0x70e8eb9b8bbebc3f,0x83df85dcbcb82f87,0xf183df4b481df884,0x4b8cb9bcb4b89b57,0x4b4b48f9b9b8dcf8,0x42df852df9b952df,0x83df88cbcb48febd,0x8873f81ecb8885fb,0xc75d73f73f88cc5d,0xeb89b7052df89b7c,0xf293df7481dfbbbb,0x2df8eb7bbeb1e7d3,0x95f393dfcbcb88a4,0xb4b8cb9b89b7785d,0xcbbbbeb89af8ecf4,0x760f588bbeb771c1,0x4bdcf4b29a3df98b,0xdf225af20b05708b,0xb2f0f01fd52df852,0x8b362df8b08b008,0xb98b92922ecf9b0b,0x29b27b7b98b998b8,0xb952df9b92268f0b,0x8b00908b0e02299,0xb2362df2009b20e,0xb2008b1e294b222c,0x98b8b968f8bbaf08,0xb2c0b20b27b7b90b,0x27a1f8b8b9b220b9,0x92052860f57289b2,0x9b2b22df227668b6,0x3d4b221e3d552fcf,0x6bb64b00204b4b0e,0xdffcf8866bbeb776,0x5362df4b08b05262,0x4b9beb558b9b28b0,0x92c924b22009b9b2,0x4b92c992c1e92c4b,0x8f224b92e294d90e,0x988bbc9810f92295,0xdf98be34df58f4b2,0xba81dffb0b24bc62,0xe89b24df9988cb90,0x994b922989cb94b1,0x10f9452df23f]) b1h b1z b1B rfl (by decide+kernel)
def b2O:=[e4::b0::d6::J5,e4::b0::d6::V6,e4::b0::d6::a0d,[e4,b0,d6,b6,h4,e3],e4::b0::nX::zJ,e4::b0::i8::E1,e4::b0::i8::zY,e4::a1n,e4::b0::i8::zS,e4::b0::i8::sW,e4::b0::l5::c9::xI,e4::b0::l5::xI,e4::b0::c9::cB::sM,e4::b0::c9::oF::qD,e4::b0::c9::bD::qN,[e4,b0,c9,g8,b6,g7,e3],e4::b0::c9::n8::sW,e4::b0::c9::n8::sU,[e4,b0,c9,b6,i1,d0,e3],[e4,b0,c9,b6,cF,d0],[e4,b0,c9,b6,cF,d0,e3],[e4,b0,c9,b6,bO,d0,e3],[e4,b0,c9,b6,aM,d0,c8],[e4,b0,c9,b6,aM,d0,e3],[e4,b0,c9,b6,aD,d0,e3],e4::a4Q,[e4,b0,c9,b6,o4,e3],[e4,b0,c9,b6,q2,d0,h0],[e4,b0,c9,b6,q2,d0,e3],[e4,b0,c9,b6,cH,d0],e4::a7t,[e4,b0,c9,b6,d0,g7,eZ],[e4,b0,c9,b6,d0,g7,eB],[e4,b0,c9,b6,d0,g7,h0],[e4,b0,c9,b6,d0,g7,pW],[e4,b0,c9,b6,d0,g7,p4],[e4,b0,c9,b6,bG,e3],e4::b0::k6::sW,bU::a5Z,0xcf0fc000cf0fc::a5U,gI::a63,gI::a58,kT::eI::a04,kT::a59,0xffff0000ffff0::a04,0x3c003c003c003c::a61,iE::u6::a0T,iE::a6A,kZ::a62,0xcc000c00cc0000::a5Z,lA::a6a,f1::iH::E5,f1::e9::a3j,f1::e9::b0::K8,f1::a7v,f1::i4::a3j,f1::i9::a1N,f1::j3::a4t,f1::j3::d3::E5,[f1,j3,b0,c9,b6,d0,s6],f1::a8n,f1::j3::a5a,f1::a8o,f1::d3::dP::zK,f1::d3::dP::b0::tO,f1::a64,f1::d3::a5b,f1::d3::b0::d6::uS,f1::d3::b0::bL::tO,[f1,d3,b0,c9,n8,l0,c8],[f1,d3,b0,c9,n8,c8,e3],f1::d3::a3W,[f1,d3,b0,c9,o7,c8],f1::d3::b0::W7,[f1,d3,b0,c9,b6,aO,e3],f1::a6A,f1::d3::a25,f1::d3::Z5,[f1,d3,b0,c9,b6,gD],f1::d3::a4A,[f1,d3,b0,c9,i1,c8,e3],f1::a8p,f1::d3::b0::a0f,f1::d3::b0::w6::sM,f1::a63,f1::fI::a2J,f1::a6B,f1::l6::a4L,f1::a6C,f1::a65,f1::jN::zL,f1::a8q,f1::b0::d6::L3,f1::b0::l5::L4,f1::b0::c9::y9::qN,f1::b0::a4C,f1::b0::a4D,f1::b0::a4E,f1::b0::a4F,f1::b0::a4G,f1::b0::c9::n8::tT,f1::b0::c9::n8::sS,f1::b0::c9::n8::tV,[f1,b0,c9,b6,u8,e3],f1::b0::W9,[f1,b0,c9,b6,fW,c8,d2],[f1,b0,c9,b6,hO,c8,d2],[f1,b0,c9,b6,n9,e3,d2],[f1,b0,c9,b6,d0,aO,f3],[f1,b0,c9,b6,d0,pI,c8],[f1,b0,c9,b6,d0,c8,0xffff0fcfffff0000],[f1,b0,c9,b6,d0,bH,f3],[f1,b0,c9,b6,d0,s6,e7],f1::a66,f1::b0::a3m,f1::b0::a4J,f1::b0::a4K,[f1,b0,c9,b6,aP,e3,d2],[f1,b0,c9,b6,aG,e7,d2],[f1,b0,c9,b6,kI,e3,d2],f1::a8m,f1::a7p,f1::b0::c9::i1::tV,f1::b0::w6::C7,f1::b0::w6::uA,z5::cW::a0T,z5::a67,z5::a5V,z5::a1N,z5::a1d,z5::a68,[z5,b0,c9,b6,dX,c8,d2],z5::a6a,z5::b0::a0g,iF::a8r,0xcc0fcf00000000::a7t,iG::a6a,iG::b0::a2t,0xccc0cc00cccccc::a5Z,cW::a5V,cW::a6a,a9z,iH::a69,lC::a5V,lC::a8s,gJ::a5V,gJ::a6D,gK::a7w,gK::a5Z,e9::gL::a1c,e9::fE::a1c,[e9,i7,i2,b0,c9,e7,d2],e9::i7::a1t,e9::i7::a5e,e9::i7::a5f,e9::aA::a1N,e9::g3::b0::c9::uB,e9::i2::i5::P2,e9::i2::a3l,e9::iP::b0::c9::yW,e9::j3::a1t,e9::a8o,e9::a4v,e9::d3::i3::B3,e9::a64,[e9,d3,b0,d6,w5,b6,c8],e9::d3::a3y,e9::a6A,[e9,d3,b0,c9,fV,d0,c8],e9::a6s,e9::d3::b0::c9::yW,e9::d3::b0::c9::uY,e9::v2::a1t,e9::a4u,e9::eM::B7,e9::e2::i3::A9,e9::e2::i3::zL,e9::e2::j2::zL,e9::e2::j2::uJ,e9::e2::l4::sQ,e9::e2::L5,e9::e2::a3z,e9::e2::a2O,e9::e2::c9::b6::yX,e9::e2::L6,e9::e2::a2P,e9::e2::c9::a0i,e9::e2::a2u,e9::e2::a19,e9::e2::a1x,e9::e2::H9,e9::e2::D5,e9::i3::a3o,e9::i3::a3p,e9::a6C,e9::q4::a1d,e9::a7x,e9::j2::W1,e9::j2::a5e,[e9,j2,b0,d6,bC,c9,b6],e9::j2::a5f,e9::jE::a0T,e9::fQ::zL,e9::b0::x8::H0,e9::b0::d6::bC::sQ,e9::b0::d6::aZ::sQ,[e9,b0,d6,c9,y9,b6,c8],e9::b0::d6::c9::xD,e9::b0::d6::c9::xE,[e9,b0,d6,c9,b6,aE,c8],e9::b0::d6::K8,[e9,b0,d6,c9,b6,c8,z0],e9::b0::d6::a0j,[e9,b0,d6,b6,bP,c8,d2],e9::b0::d6::W0,[e9,b0,c9,b6,jX,c8,d2],e9::a66,[e9,b0,c9,b6,d0,j8,z0],e9::b0::c9::W0,0xf000f000fc00fc::a7v,lD::a5V,[0xf00fff00000000,b0,c9,b6,d0,dH,c8],eH::a0R,eH::a52,lF::a6c,gL::a1n,fE::a6P,fE::a1n,dM::dN::a0R,dM::a5V,dM::a53,dM::b0::d6::a0j,lK::a5V,cL::gN::a0R,cL::a5V,[cL,b0,d6,b6,bP,c8,d2],cL::a1d,cL::b0::l5::sO,i4::0xfcf0fc00fcf0fc::a0T,i4::gO::zO,i4::bX::a0T,i4::i2::a3A,i4::d3::0xfff0fff00fc00fc::zO,i4::a7y,i4::d3::a48,i4::a4s,[i4,d3,b0,c9,g8,h4,c8],i4::a4t,i4::a8t,i4::a8u,b0n,i4::a8v,a7v,i4::a6s,i4::a3j,i4::a8p]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b44:LevelN true b1e 6 b2O:=levelStep_fast (nl:=672) (nx:=b1D) (decHints b1k 1278 [0x52df9b8bcaf22b5f,0x9eaf0b29b2ebaafd,0xb48f9b9298b98b8b,0x9224b0e201f99b29,0xf0b0b29220522daf,0xbbb242df0b0b4bf5,0xbbb0b0b4b771cfbb,0x5ffbfb3d1c7fb0b0,0xb0b3d0b4b774b0b0,0xbc0b0b4b0b20b0b4,0x14df07af58f22920,0xe0844df00744df8,0x2df062df2e0944df,0x9929252df162df35,0x50b0b20b0010f58f,0x4b98b5885928b920,0x8b900824b2299eb2,0x4b0e299b24b98b55,0x33f05552dffb0e29,0xcb08c2cafe3f1c52,0x81ecb588597fbccb,0xe52df4b0500884b,0x8b4b662df00eb08b,0xe88b8998b8b968f0,0x98b8b90e292299b3,0xe292299b8858585,0x99598b8b9205208b,0x92262df99b9b2995,0xfb9053e2dafeaf22,0xb220b9b5598b8b9,0x7b7b90b98b8b90e2,0xbf1e22c0b0e20b9b,0xc42f0d62df0550b,0x7bbca43df660c60b,0x505264df6bcd33df,0xb9b98b8b90e20b36,0xc26f7c6a899620b0,0xc0e978fa72df8807,0xbfdb65b43df7c367,0x3df64bf9981978f0,0x23df723df223df12,0xb0f2c933df833df6,0xf243dfe1f6c33dfa,0x2df0ea3343df7ce0,0xad7c99fb9ad97c97,0xdf7bf2c9567c99ad,0xec94b4b88937c243,0xb880e9ecec7c9988,0xe90eec9988ec94b4,0x33df6833dfc43df0,0x38bf872df61f7bf9,0x2df0bf62c643df2c,0xdb353dfc43df9a7,0x3df8b5b3dffc3df5,0xdf4c3df5c3df2c4e,0x990b2b2ba2bdbaf3,0x4df00b0b9fb0b9fb,0x991b0f1734df2c63,0xb0b9b8b90e20b7af,0xfaf672df9ac98b20,0xf44df878f99e44df,0x154df254dfbbf690,0xb0b9b8b90e20be0f,0xb72df558bfb98b20,0xbfb8b8bfbd72df8b,0x872dff72df10f998,0xdf2c9972df542df1,0xdb464df0154df364,0x964df5254df864df,0xdf0db6d54df354df,0xf3a0e9f54df01e54,0x364df864dfdb634d,0x10f61ff72df734df,0x90b9b0e20ba72df9,0xfa7ba37098b20b8b,0xc997b7b6c97c182d,0xb2aa226b2b98b6c6,0x182df221ea2a0e6,0x2d998b7c1bfa9a36,0x4df1365997b7b8b9,0x1f052967b7508ba6,0xdf9482df354b365e,0xdf8b582df2db6482,0x2df8a9bb1f98f682,0x20fb451df808af59,0xf782df8b4b0451df,0x7d7f2dff43dfe43d,0x2df8053dfbc8bbc8,0xc88aa0e8013df939,0xc0c52f692df880c0,0x3df4b2bf823df4b0,0x3df4b794b94b7b92,0xc7bbc8b78bf795d3,0x43f292df8a363dfb,0x5b0c953df742dfcb,0x3f0ccb5b5bab0c0c,0xcb5b5b882dfcb5b4,0xe8ab0c0c5b0ccb0c,0x5bd5fcbcb0ccbcb1,0xfa82df06f473df5b,0xb73df192df8a573d,0xf8f82df8aa73df9b,0x19b1aa773df5ba82,0x8e82df880e5ba81e,0x1e1e73df1aa85baa,0xa885b5b85ba1e0df,0x1aabaa82df114f88,0x4b0eab0ea583df0e,0x82df89b1138f4baa,0x92dfa81e0c1e8aa5,0x6f128f8583df28f7,0xa3df14f8a42df810,0xf1eb152f8c82df13,0x5ba80e1a9afad82d,0xa6b4af8a806f180e,0xa1e0c2d0ea9ba1e1,0x1d3dfc42df892dfa,0xf06f3d3dffba82df,0xf22bf2c3df954d3d,0x3dfd82df97b2c82d,0x24f82e1a5baa8aad,0xb18a0e85bfb15b5b,0xdf2fb124f8a991a5,0xf3df24f12924fe82,0x866865b5b680e1ab,0x6f092df8bf82df26,0xf8b392df2192df21,0xf2782df492df924d,0x92df692df899592d,0xb92df792df992bfa,0xa2df534df1110f0b,0x54df0044df9fb0b0,0x7b1c54df0244df9b,0x4c0507364b6da2df,0xdf1a2df1e4c1e04c,0x31e0bc2a2df66672,0xb0b4c771cfbfb4c,0x771cfbfb4c0b0b4c,0x2df80b0b4c0b0b4c,0x987c734a2df308ce,0x18a2df53087a2df5,0xe12bab2b7a2df4b,0xe14babab0b112b2b,0x2b4b0e0b8a2df4b1,0x1e14b990b2b2b0e1,0x7babab6690e0b94b,0x9ab17b6966164b61,0x2dfa98b4b0e62161,0xdfa8b99a2df6c66b,0xa26fa7b0c0c6c9b2,0xaa3f88fa7baa0c0c,0xcecec8b0ea0e0c0e,0xb2df4bfbecec66a7,0xb64b4b0eec4b80f7,0x38b94ba6fb6a8b94,0xb4b7bda2df064ba7,0xb66c69666c64b6a7,0x2df664b26f78bf98,0x664b2df664b26fea,0xa2df6aa2df68b2df,0x7ca38bf132dfb]) b1h b1z b1B rfl (by decide+kernel)
def b2P:=[i4::d3::b0::wK,i4::0xffc0ffc0ffc0ffc::a0T,i4::aS::zO,i4::e2::a2v,i4::e2::A9,i4::a1t,i4::t6::a1d,i4::j2::b0::d6::rF,i4::l4::a48,i4::a3o,i4::a5e,i4::a61,i4::y8::P2,i4::aJ::b0::C0,i4::bJ::zO,i4::b0::hC::zL,i4::b0::hC::C0,i4::b0::d6::G9,[i4,b0,d6,b6,h4,h0,d2],i4::b0::d6::a0i,i4::b0::d6::E8,i4::a1d,i4::a3p,i4::b0::i8::D5,i4::b0::i8::C0,i4::a5g,i4::b0::w1::sO,i4::b0::l5::sO,i4::b0::c9::g8::sR,i4::a6a,i4::a5Z,[i4,b0,c9,b6,0xff03f000ff03f000,c8,d2],i4::b0::L6,i4::b0::a0g,i4::b0::K8,i4::a5f,i4::a5a,i4::b0::c9::b6::rO,i4::b0::k6::G9,i4::b0::k6::vX,i7::w8::a3B,i7::a7u,i7::d3::a1n,[i7,d3,b0,c9,g8,g7,c8],i7::a7w,i7::a6s,i7::a8w,i7::a8l,i7::w0::a04,i7::b0::i8::A2,i7::a6r,[i7,b0,c9,g8,g7,e7,d2],i7::b0::c9::n8::tK,[i7,b0,c9,b6,d0,aP,d2],[i7,b0,c9,b6,g7,p4,d2],i7::b0::c9::i1::tK,aR::j3::a3B,aR::a8n,aR::d3::i3::zM,aR::a6B,aR::a6C,aR::dQ::a0R,aR::a6Q,aR::a6R,[aR,b0,c9,b6,fY,d0,c8],aA::d3::a1Y,[aA,b0,c9,b6,0xf0fff0ccf0fff0cc,c8,d2],i9::0xff0fff00ff00f0::a0R,i9::g3::a1d,i9::a7y,i9::a63,i9::iX::a0T,i9::0xfff0fff00ff00f0::a0R,i9::e2::a1b,i9::a54,i9::e2::a19,i9::a1t,i9::q4::a1d,i9::j2::a5h,i9::l4::a1c,i9::aJ::a0T,i9::b0::x8::zL,i9::b0::d6::y2::sO,[i9,b0,d6,c9,b6,hT,c8],b0o,i9::b0::d6::H9,i9::a7a,i9::b0::jQ::zL,i9::b0::w1::zL,i9::b0::c9::bD::sO,i9::a6E,[i9,b0,c9,b6,aG,e7,d2],iK::a6D,fF::a1D,eI::l7::a04,eI::a3B,eI::i5::b0::sZ,0x20a020a00000000::a02,gN::b0::d6::Q4,cX::a02,cX::i3::a1k,cX::a2k,cX::j2::a0R,cX::a1J,[lP,d3,b0,c9,b6,o4],0x3ff00f003ff00f0::a6E,eJ::a5Z,lX::a7s,fG::a50,g3::d3::dP::zK,g3::a64,g3::d3::a5b,g3::d3::b0::d6::uS,g3::a6A,g3::d3::b0::a0f,g3::a6B,g3::l6::a4L,g3::a6C,g3::q4::a3C,g3::w0::a0W,g3::a65,g3::b0::d6::C1,g3::a8q,g3::b0::d6::G5,g3::b0::d6::L3,g3::a8x,g3::a7z,[g3,b0,c9,b6,kB,d0,f3],g3::a7A,[g3,b0,c9,b6,d0,bR,f3],g3::a66,g3::b0::oE::zI,g3::b0::B8,g3::b0::w6::zZ,g3::b0::oG::zI,dN::l6::b0::G6,dN::a8y,[dN,b0,c9,b6,kA,d0,c8],[dN,b0,c9,b6,n9,d0,e3],lZ::a63,0xccc0c0c00cc0000::a6B,mA::a5Z,cM::a8r,cM::a6F,cM::a5Z,[mB,b0,c9,b6,cS,d0,c8],mC::a0T,mC::b0::c9::wQ,0xcfc0cfc00fc00fc::a5V,bX::a8z,bX::a7a,bX::a1d,bX::a6S,iO::a5V,iO::a58,0xcff0cfc0cff0cfc::a5U,[i2,j3,d3,b0,c9,d0,e3],i2::j3::W6,i2::a64,[i2,d3,b0,c9,w6,d0,c8],i2::a6A,[i2,d3,b0,c9,eU,d0,c8],i2::d3::b0::c9::uU,i2::d3::b0::k6::qA,i2::a6B,i2::r0::a3l,i2::a8A,i2::bY::b0::I6,i2::a6C,i2::a7B,i2::z2::a0T,i2::a65,i2::b0::bK::I6,i2::a8x,i2::a7z,[i2,b0,c9,b6,d0,c8,kO],i2::a7A,i2::a66,i2::b0::c9::Q6,i2::b0::c9::Q7,i2::b0::k6::tR,i2::b0::k6::zN,iP::b0::nS::zJ,[0xf000fff00000000,b0,c9,b6,cF,d0,c8],u6::a6A,u6::d3::b0::c9::vY,u6::a2s,u6::a4w,u6::a7C,u6::a6h,u6::a7B,u6::a6i,u6::a8B,u6::b0::c9::w2::sO,eK::a5Z,j3::a7u,j3::d3::b0::d6::wI,j3::d3::a1u,[j3,d3,b0,c9,g8,d0,e3],j3::e2::a1F,j3::e2::a1i,j3::i5::b0::a0m,j3::a8C,j3::b0::d6::L2,j3::b0::fS::zV,j3::b0::l5::a0m,j3::a6r,j3::b0::c9::g8::qJ,[j3,b0,c9,b6,aM,d0,d2],[j3,b0,c9,b6,fY,d0,f3],[j3,b0,c9,b6,d0,z0],0xf0f030f0f0f0000::a0R,iS::b0::c9::a0n,w8::a8D,w8::a06,l7::d3::b0::l2::tL,l7::d3::b0::nQ::tL,l7::d3::b0::d6::tL,l7::a8D,l7::d3::b0::c9::uU,l7::iX::a1Z,l7::a54,l7::o6::a1Z,l7::a8A,l7::i3::b0::l5::sZ,l7::i5::b0::aY::sN,l7::a7x,l7::a7B,l7::i5::b0::H1,l7::b0::aY::F0,l7::b0::cR::F0,l7::b0::z6::D4,l7::b0::bK::zI,l7::a57,l7::a7z,l7::b0::c9::I7,l7::b0::c9::a0o,l7::a6d,d3::iT::a0R,d3::fI::a07,d3::a4l,d3::iW::a0R,d3::cN::a0R,d3::iY::a02,d3::a3e,d3::v2::a02,d3::e2::i3::C3,d3::e2::i3::zJ,d3::a3f,d3::e2::j2::zJ,d3::e2::d6::D9,d3::e2::a3G,d3::e2::a1w,d3::e2::a1O,d3::a4n,d3::e2::J4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b45:LevelN true b1e 6 b2P:=levelStep_fast (nl:=672) (nx:=b1D) (decHints b1k 1116 [0x7b7b6c97cea2dfaa,0x619abab98b6c6c99,0xdf6b9ab6ab69664b,0xeab16b16b6babfa2,0x42df4baa1e1a14b0,0x14b0eab16b0e16bd,0x2df29b4b9a2df4ba,0xab0b0b2df1b2dffa,0x14bab112212ab212,0x2df6caa2b2df4b0e,0xb4bab17babab8b0b,0xb2df1abf7f4baa17,0xdf8b0e1a1abab113,0x6164b617babab2b2,0x137b1619ab17b696,0x7b122666b66b217c,0xab6ab691e64b60e1,0xb1b2df9b26f11219,0x7f7baaf4b8b219b8,0x126b2ba3f7b10f1f,0xab22aa1e10e6b20e,0xab11bb2df1ab12ab,0xab2df4b121a14b0e,0x2ab2b1108f4baa11,0xb7c4b4babab0b0e1,0x66114b6ab0b120b0,0x94b1e14b9921260b,0xbf97ca6380f290e2,0xb110f7b2df88f50b,0xb6690bfb61e2b67,0x91e62d698b7c6a96,0x97b2df8b2df88f96,0x2123e60e9dd98b8b,0x94b1221214b99ab1,0xe94b4b99ab11910e,0x14b99ab10e211210,0xa2bea2df0e94b212,0xb7b7b90bfb92b2b,0x1fcc253df903df0b,0x1fdbc4fe2fa0fdb7,0x7643df6353dff2fe,0x19bf42df98f6881f,0xf98f0ac9e2f0971f,0x56db0581f00f2fc4,0xc3df9005dbfb2df,0xe0fb3e053feb2df,0x502c2df080b008,0x6c2df1d2df0e050f,0xdf1cc77c2dfdc2df,0xd4f0d2df5c2df8c2,0xc2df9c2dfcc2df11,0xc2df11f4c2dff3f3,0xfc2dfac2df2c2dfe,0x5c2df152df052df,0xd2df2d2df6c2df0e,0xc2df2d2df07c2df3,0xb1f009c2df0e08,0x68010dc1d2df3bf,0xdf572df07b2003f0,0xf072df6d2df05114,0x1c2df0058b007d2d,0xbabcba50cb0cbcb0,0xc0ebbcc0e04b4b00,0xcbbbbbcc693dfcbc,0x77bbbb7a2df4b70c,0xa8bbbbcc793df8cc,0x3df02d8d2dfcb3df,0xb860f77bbbb60fbd,0xdf053fa8bb889bbb,0x980e6cb69860f0e3,0xcb89cb0e8b889cb6,0x69681cb8cba1e8cb,0xf954df050014df3c,0x3e2df8d9060fdd3d,0x5e2df64e2df8d0ac,0x3df6e2df8b57e2df,0x19f3df8b50a91f53,0xdf8e2df4cfb9e2df,0xb3c2cdbae2df782,0x1f1a9e2df234df0b,0xdf50b009ae2dfeb9,0x4df0ebbaa7bb7854,0x34df7b4b3df7b62,0x58bee2df00e50fb,0x9fe2df550db50db5,0x866865b5b680e1a0,0xfa673865b5b0e1a6,0xbab0f2df7c4b0f2d,0xaa3e14b1eaba1e1a,0x6db600bc0452df4b,0x2df1e65f2df4f2df,0xf2dfc22df2f2df6f,0x33baa7b3f2dfbc35,0x13f7f2dfadb3b3b3,0x3f2df4b7d7d63b3b,0xfbbc8c10f6bf3df6,0x306bbf6524df90e6,0x3f20b0b3b0b3b3b3,0xcf2df3a8f08557b1,0x3df6559f2dfbf2df,0xd67d66003df0e6d2,0x558f2dfbf2df6af7,0xfbca8fe23dfbd2df,0xf2dfb8f103dfdd2d,0xfcf2df332df0e7de,0x9f2df28f2df2af2d,0xcf2dfbf2df2af2df,0x3df8d8fcc766a8f1,0x803df31f8503df60,0xa3df7da0e96503df,0xdf1503dfaa83df83,0xf3c2c5b44df00193,0x1803df703df0603d,0x71e0544df950e989,0xcd44df3c3c0324df,0xfdb0e3cdb1cdbbcb,0xbeb1edb6678f803d,0xb2e03c0600693c6d,0x800680bb1e0bb660,0xf60c03dfd03df9a9,0xf6a03df1e055904d,0xf006c03df960b03d,0x7d0e03df22f0113d,0x3df1eb09c8f7d0fb,0xfc8f91e0990090e0,0xf73b43df91e0013d,0x8db3b3b88635c43d,0xe3b83ba62ff43df,0xbcc7d30b3f3153df,0x2dfa53dfcb453dfb,0x4fcb313df1ebb1f,0x3df0ccbcb413dfbb,0xd0df72fb53dfcc46,0xfa63dfd63df04f80,0xdfccf73df513df6b,0x873dfbbbb8e8fb63,0xbbb8913df773e2df,0x83dfa87785bfbb8b,0x85bf8c3f973dfcc0,0x13dfe13dfcc683df,0xdf5d5bf57f783df9,0x83dfcc8683dfa713,0x4a3df8d13dfcbcb8,0xb0ecba85fc83df88,0xcbcb503dfa88a8a4,0xcbcbccd83df0e8cc,0x88a8]) b1h b1z b1B rfl (by decide+kernel)
def b2Q:=[d3::e2::a2x,d3::e2::a1z,d3::e2::a1p,d3::a75,d3::e2::c9::a0p,d3::e2::a1G,d3::a7r,d3::e2::a1h,d3::a2H,d3::e2::D9,d3::0x2aaa2aaa22aa22aa::zJ,d3::r0::a07,d3::t6::a0R,d3::t6::a3x,d3::l6::b0::G6,d3::l6::b0::L7,d3::l6::O3,d3::bY::b0::H2,d3::bY::zK,d3::i3::b0::d6::uI,d3::i3::b0::d6::vV,d3::i3::a3n,d3::i3::b0::d6::tA,d3::i3::b0::d6::sW,d3::i3::a5b,d3::i3::b0::bL::sM,d3::i3::a1n,d3::i3::b0::w1::sM,d3::i3::O6,d3::i3::a15,d3::i3::a07,d3::dQ::a1k,d3::q4::a1k,d3::i5::b0::l2::sM,d3::i5::b0::aY::sM,d3::i5::a1k,d3::i5::B3,d3::i5::a4g,[d3,i5,b0,b6,aD,d0,c8],d3::i5::b0::L7,d3::i5::b0::zT,d3::i5::b0::tH,d3::mM::zM,d3::cZ::zO,d3::a4o,d3::gT::a1n,[d3,0x33f3000033ff0000,b0,c9,b6,d0,l0],d3::z2::a0R,d3::j2::b0::d6::yF,d3::j2::a1u,[d3,j2,b0,c9,r2,b6,d0],[d3,j2,b0,c9,b6,d0,l0],d3::j2::a1e,d3::gU::a0R,d3::a76,d3::a78,d3::y8::A3,d3::jE::a0R,d3::jG::a0R,d3::dA::a0R,d3::fQ::zJ,d3::jL::zJ,d3::b0::l2::D1,d3::b0::x8::D9,d3::b0::x8::C5,d3::b0::0xc0cfc0cfc0ccc0cc::zJ,d3::b0::jP::zJ,d3::b0::d6::w5::tO,[d3,b0,d6,c9,o7,c8],d3::b0::d6::W7,[d3,b0,d6,c9,b6,l0,h0],d3::b0::d6::D1,d3::a44,[d3,b0,d6,c9,b6,gD],d3::a47,d3::b0::d6::g8::rK,d3::a8y,d3::b0::d6::Q4,[d3,b0,d6,b6,h4,l0,c8],d3::b0::d6::P1,d3::b0::d6::L7,d3::a2l,d3::b0::d6::tD,d3::b0::hD::sQ,d3::b0::hE::sQ,[d3,b0,z6,c9,0xcf0fff0fcc00ff00,b6,c8],d3::b0::z6::D9,d3::b0::z6::tG,d3::b0::bK::H2,d3::b0::bK::sM,d3::b0::bL::zY,[d3,b0,i8,b6,d0,c8,cU],d3::b0::i8::C5,d3::b0::i8::B0,d3::b0::nZ::zJ,d3::b0::w1::D9,d3::b0::l5::zT,d3::b0::c9::hI::sM,d3::b0::c9::Y3,d3::b0::c9::w6::vS,d3::b0::c9::y5::tD,d3::b0::c9::g8::tH,d3::b0::c9::g8::rQ,d3::b0::c9::g8::uU,d3::b0::c9::u4::yI,d3::b0::c9::u4::tH,d3::b0::c9::u4::rQ,d3::b0::c9::hK::tO,d3::b0::c9::0xf000ff0ff000ff00::sM,d3::b0::c9::w2::tH,d3::b0::c9::w2::vY,d3::a4x,d3::b0::c9::oM::tH,d3::b0::c9::n8::tD,d3::b0::c9::n8::zB,[d3,b0,c9,n8,d0,c8,bH],d3::b0::c9::n8::uD,d3::b0::c9::n8::tS,d3::b0::c9::s7::tD,d3::b0::c9::dD::tD,[d3,b0,c9,b6,oR,d0,c8],[d3,b0,c9,b6,oS,d0,c8],[d3,b0,c9,b6,jX,d0,c8],[d3,b0,c9,b6,cF,d0,c8],[d3,b0,c9,b6,0xf303f303f300f300,d0,c8],[d3,b0,c9,b6,cS,d0,c8],[d3,b0,c9,b6,hP,d0,c8],[d3,b0,c9,b6,kC,d0,c8],[d3,b0,c9,b6,n9,d0,e3],[d3,b0,c9,b6,aM,d0,c8],[d3,b0,c9,b6,o4,kG,c8],[d3,b0,c9,b6,o4,l0,c8],a8u,d3::a4Q,[d3,b0,c9,b6,d0,dG,c8],[d3,b0,c9,b6,d0,0xff0ff000ff0fff00,c8],[d3,b0,c9,b6,d0,hU,c8],[d3,b0,c9,b6,d0,kH,c8],d3::b0::c9::P1,d3::a7t,[d3,b0,c9,b6,d0,cJ,c8],[d3,b0,c9,b6,d0,eV,c8],[d3,b0,c9,b6,s3,l0,c8],[d3,b0,c9,b6,l0,i6,c8],[d3,b0,c9,b6,i6,pJ,c8],[d3,b0,c9,b6,i6,g7,c8],[d3,b0,c9,b6,i6,hW,c8],[d3,b0,c9,b6,cJ,c8],d3::b0::c9::oQ::tD,d3::b0::c9::i1::tY,d3::b0::c9::i1::zB,a6s,[d3,b0,c9,i1,d0,c8,bH],d3::a7p,d3::b0::c9::i1::uD,d3::b0::c9::i1::tS,d3::a4A,bA::b0::nP::zX,bA::b0::y2::zX,bA::a4r,[bA,b0,c9,b6,d0,hV,d2],dO::a02,mE::a5U,iU::b0::c9::b6::zB,gR::b0::c9::w2::tH,gR::b0::c9::L7,gR::a1E,t2::i3::a0T,t2::b0::c9::0xcffccffccffccffc::sO,t2::b0::c9::0xf00f0000f00f0000::sO,[t2,b0,c9,b6,fX,c8,d2],t2::b0::c9::b6::wR,[t2,b0,c9,b6,c8,pT,d2],t2::a7D,t2::a7b,t2::b0::c9::tR,[t2,b0,c9,d0,c8,pT,d2],t2::a6S,t2::b0::k6::sN,fJ::a53,0xfff0cfc0fff0cfc::a5U,cN::a6h,cN::a58,aI::a50,aI::a5Y,aI::a4M,aI::a1D,iX::a5U,aS::a7c,aS::a1E,iY::a02,v2::e2::c9::fU::qD,[v2,e2,c9,b6,jZ,d0,d2],v2::a8l,[v2,e2,c9,b6,cK,d2],fK::a02,iZ::a54,eM::a7r,e2::o6::i3::zI,e2::o6::a1x,e2::t6::a0Y,e2::t6::zI,e2::i3::l4::sM,e2::i3::A4,e2::q4::a1y,e2::q4::a0V,e2::q4::zI,e2::i5::a2R,e2::i5::A9,e2::i5::a0Z,e2::i5::zI,e2::j2::a0q,[e2,j2,c9,b6,cG,d0,d2],e2::j2::a08,e2::j2::D4,e2::w0::a0S,e2::l4::a01,e2::l4::I8,e2::d6::a1o,e2::a8E,e2::a8F,e2::d6::a5l,e2::a5m,e2::d6::a1A,e2::d6::b6::h4::sT,e2::a3E,e2::a5n,e2::a5o,e2::y2::a0V,e2::a1P,e2::a5p,e2::a1w,e2::a2c,e2::c9::fU::sM,e2::c9::0xdf5fdf5f00000000::sM,e2::a8G,e2::a1Q,e2::a1o,e2::a6t,e2::c9::b6::jZ::sN,e2::a6G,e2::c9::b6::a0r,e2::a8H,e2::a1R,e2::a6u,e2::a1l,e2::a6H,e2::a1j,a75,[e2,c9,b6,d0,c8,0xffff20a0ffff20a0,d2],[e2,c9,b6,d0,c8,kM,d2],[e2,c9,b6,d0,c8,gE,d2],e2::a7d,[e2,c9,b6,d0,h0,e7,d2],[e2,c9,b6,d0,h0,gE,d2],e2::a6v]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b46:LevelN true b1e 6 b2Q:=levelStep_fast (nl:=672) (nx:=b1D) (decHints b1k 1598 [0xf89a2df84b7893df,0xe93dfccd83df5a3d,0x7513dfccb93dfd3f,0xdf7cc70a3dff93df,0x3df795f2c2df8613,0xdf77bbbbe03dfa81,0xbbbb83f1a3df8e13,0xf453dfcca8513df7,0xcc5a3df1e8cc883d,0xbbbba8712df313df,0xc4b677bbbbccdb77,0x8f2df2c2c4b3dfa7,0xc77f0f5b3df0c0c,0x997b7b6c9936f71e,0xdf36f98b6c6c7b7b,0xf333dfab3dffb3f2,0x3df433dfbb3df931,0x3df06c3dfbb3dffb,0x13df323df633dfeb,0xf1c3dfdbfb3df8b5,0xf2c3dfa0fdb0b33d,0x9f33df3c3dfad33d,0xb9900bb97007bb00,0x3df4c3dfe1fdbbbb,0xbf5c3df6af3dfa24,0xdf006c733dfdb4b7,0x3df7b7b0613df9c3,0x98b0813df6c2c0dc,0x7b997b7b9cc3df6c,0xc6c713df6c2c7b6c,0x8f2c8b0fb8b998b6,0xb997b7b6c99f2dff,0xf523df98b6c6c2c7,0xbbbb8b950bb0af2d,0xcb98bbbbb9977bb9,0xecbaa1ffc3df77cb,0xe33df0d3dfa0fdb0,0xf823df534d3df08a,0x8d9ed3df9913df60,0xe3df0cf3dfa8b5bf,0x9554e3df578060f3,0x75860f9e3dfc1f50,0x7b3b3b77952f3df0,0x563b3b7b73b3b997,0xdf6677bb6009f3df,0x66c691e6bbbb6014,0x7b6524df667b6ec,0xa90caa99a9aa0c90,0x8faa991ea9a90c0c,0x9c44dfe13df07b5d,0x1e8cb9a7b59e8f6c,0x8989cbcba94b8899,0x8991e8cb99a99aa8,0xaa88989cbcba94b8,0xaa99a7baa6c99a99,0xcaa7ba98b6ca7b6c,0xf24dfa2a1dfaa0c0,0xea7ca2e0c0ea23f,0x4df31f31faa0f2df,0xfb64dfa8a2df4b03,0xdf02c2c843df334d,0x4df704dfed2dfbf2,0xf2c2c7b7b8d2dfe2,0xe2dfb23df6bf743d,0x2df2ce62dff23df0,0x3df2c633df7b7b43,0x3df77bbbbcf2df23,0xbbb77b5f634dfa83,0xdf26fa77a70ebbab,0xbcba991e8cb9a933,0xba991e8cb99a8898,0xcbcba55cb98898bc,0xbbbbc8f7b9a99559,0xbb2c2c4ba33df1e7,0xda2dfa770ebb4bbb,0x8b705f044dff34df,0x7055444df0013df3,0x2dfd44df07b44df0,0xc6659fb77482dfa7,0xcec6ec6e44df4b6e,0x54b036f4b4b64be,0xc6f44df4b6ec6659,0x3db04b4b66ecec6e,0x6f8f233dfa8f59fb,0xbcfbfb804dffd2df,0x33df2e2dfa23dfbc,0xdfa532dfbcf62df0,0xf7da8f523df7c233,0xef2df595bcbc043d,0xdf154dfe1fdb7c67,0x33f354df254df243,0xbf564df7d3623df7,0xbc097f0db657c7b,0x53333df654df0db0,0x553433df754df00,0x533df00854df07b,0x98b6a696866cb606,0xbcba991e8cb9886a,0x3b54df989a0e989c,0xb5f54df07b300db0,0xdf07095d54df0db7,0xf630730733df3e54,0x3df06b33df00a33d,0xbf33df5bcb8f7bb3,0x7b6c97d7bf33df37,0x733df98b6c6c997b,0x64df203df143df7b,0x123df7833df4b676,0xb67bf364df6464df,0xbbbb6bb6bbf6655b,0x6f44df5864df66a7,0xdf7933dfe3f964df,0xf6c23df4b66bc723,0xdfc33df632df133d,0xc4c050424df66223,0xf0e05424dfee2df4,0xdf054c0d62df454d,0x70c0c032943df454,0x590db4bfaa0ceb1e,0x552d90d43dfbc9bc,0xf9d43df9bc1e2d99,0xdf10e686868abf3d,0x3b0b3b3b552dfe43,0xb0b3362f898f0b0b,0xf130053df0b0b0e3,0x253df3c09b3f3ba,0x502edd0fddddd2c5,0xcdb05db3c903df00,0x54b9913058b001e3,0x77bbcc9192eab995,0xbbbb0cbbc5f993df,0xcbebbbebbbeb0ccb,0xf5dbbbbebeb983df,0x493df882dfcb1f2d,0x2dfbb5a2df5b9b1b,0x2df5b9b1b131df1f,0xfebeb5beb72fbb3c,0xcb0eeb5b5beb493d,0xc0c9beb5b5b983df,0x93dfbbcc413dfcb0,0xf4d0ebb7bb7bb5d5,0x71bcbcb982dfcb1a,0xdfccbbe53df2afcc,0xc2df8263df71be53,0x6f763df9bf673df4,0xdf1dcfa563dfa114,0x1fa2df171e1b1fa2,0x1852df71963dfa7a,0x1eb7441ebeb70e1b,0x1eb71b11eb1a82df,0x7513df706f1eb744,0xe63df6c9b173dfeb,0x9b75f6c5c2dfabf4,0x6b6b6c263dfb12df,0x13df6cc82dff63df,0xf1e0df2e9b273df6,0xbabeb16bab6b952d,0xb0e1563df116b4ba,0xf4b373df4b0e19be,0x6becfeb4eb4b713d,0xd82df116b4b0eab1,0xb4b4b1eb1813df4b,0xe8eb779b80ebbeb9,0xe82df8773e2df5d0,0x43e2df76c2df19b4,0xe5bc3f76c2df19b,0xa9b9b0e18eb88118,0xdfcc74b1f6b5bf8a,0xe0dfe63df4cc7d73,0xe1881e5b7c2df11,0xf373df1e0df0e1eb,0xdf5d4c11aaeb1e0d,0xc183df5d293df863,0xb93df973dfe93df3,0xfa73dfa63dfc73df,0x9bd73df1e0dfb73d,0x6bab16b57f11e0df,0x9b0e1a16b14b0eab,0x4baae73df4b0e19b,0x63df673df763df9b,0x6b16b48f283df9b9,0xb146f14bababebab,0xbbbeb4b6bf4b1e16,0x2df81e7cc5dbbebb,0xdbbebbb8bbbb88f8,0x8092df83e74e2df5,0xc2df16b88483dfeb,0xc6cbbebbbbbe4f78,0xbb4b4b192df4b77c,0xa93df8cc779bf71e,0x7a0ebb80ebb7a8cc,0x83df77d63df0e787,0xdfa8f32dfb93df86,0x76b7bb9bbbbb8783,0xdbbebbbbbaa9b9b7,0x292dfcbeb77bbcc5,0xcc93df771ebbebcb,0xf8053dff63df1aac,0xdfcc5d4deb4dcc85,0xb193df77392dfa83,0xcccd7f5d5d553dfe,0x71e5d492dfb83dfc,0x7b1f16b45d393df7,0xcc71b6a2df16b4cc,0xf16b4cc74a2df16b,0x4f8b1fabf1cc74b1,0xd592df8cbebcbcbf,0x77a81ecb6b477cc5,0xcc7b1fccd93df8cc,0xdfccc2f771ea1e0c,0xdfc5fc53dfe7fb53,0x2dfc83dfb63dff93,0xcc77603df0a3df69,0x1f16bcc70c2df1cc,0xb4cc7b1f16b4cc7b,0x1d2df1173df4b1f6,0xd2df1173df4d3f74,0x95f1273df83f71]) b1h b1z b1B rfl (by decide+kernel)
def b2R:=[e2::a2S,e2::a1B,e2::a1f,mH::a5W,r0::b0::a5s,0x30303f3f30303030::a0R,o6::i3::a3q,o6::i3::a3r,o6::a7x,o6::a6h,o6::j2::b0::a0q,o6::j2::a2T,[o6,j2,b0,c9,cG,d0,d2],o6::a8B,o6::b0::d6::B5,o6::b0::a5n,o6::b0::a5o,o6::a6T,o6::a6U,o6::a6o,o6::b0::c9::D6,o6::b0::c9::B5,o6::b0::c9::a0r,o6::b0::a5t,aT::a50,aT::a0R,t6::l4::a3x,t6::a3q,t6::a7E,t6::b0::F9,t6::b0::a5u,t6::b0::a2z,t6::a3r,0x30ff30f030ff30f0::a5U,l6::i3::b0::sX,l6::b0::a2U,l6::b0::a2V,l6::b0::a3H,bY::a8I,i3::l4::b0::G8,i3::b0::l2::zV,i3::a8C,i3::b0::d6::Q9,i3::b0::d6::L0,i3::b0::d6::B8,i3::a3n,i3::b0::d6::vW,i3::b0::l5::a0m,i3::a6r,i3::b0::c9::g8::sX,i3::b0::c9::u4::sX,[i3,b0,c9,b6,fY,d0,f3],[i3,b0,c9,b6,d0,l0,f3],[i3,b0,c9,b6,d0,g7,f3],[i3,b0,c9,b6,d0,z0],i3::b0::b6::q2::tI,dQ::a8q,dQ::a6j,jB::b0::d6::vW,jB::b0::a0n,q4::l4::a1k,q4::b0::d6::C7,[q4,b0,d6,b6,p3,c8,d2],q4::b0::d6::A4,q4::b0::d6::zZ,q4::b0::fR::zI,q4::a57,q4::a8J,q4::a06,q4::b0::a5w,i5::dR::a0W,i5::a3o,i5::mR::a0W,i5::dA::a0W,i5::0x3f3f3f0f00000000::b0::aY::sM,i5::b0::aY::o7::sN,i5::b0::d6::L4,i5::b0::d6::a0y,i5::b0::d6::E4,i5::a3p,i5::b0::z6::uA,i5::b0::0xccc0ccf0ccc0ccf0::zI,i5::b0::g8::A1,i5::b0::a3I,i5::b0::w2::zI,i5::b0::a5x,i5::b0::a2W,i5::b0::o7::A1,i5::b0::o7::H1,i5::b0::E0,i5::b0::a1g,i5::b0::b6::cF::sN,i5::b0::b6::oT::sN,i5::b0::a2U,i5::b0::a5s,i5::b0::a1T,i5::b0::b6::a0o,fM::a8J,fM::a8I,0x333c333c333c333c::a0W,cZ::a8K,gT::b0::i8::A2,z2::a53,z2::a1d,eN::a6i,eN::a57,eN::a5U,dR::a5U,dR::a0W,mO::b0::bK::H2,mO::a7c,mP::a0W,j2::fN::a5h,j2::w0::a04,[j2,l4,b0,c9,b6,cG,d0],j2::l4::a1D,j2::l4::E5,j2::l4::b0::wT,j2::fO::a16,j2::a8C,[j2,b0,d6,c9,b6,r4,d2],j2::b0::bC::a0c,j2::b0::c9::dU::qD,j2::b0::a5p,j2::b0::c9::r2::qD,j2::a6r,[j2,b0,c9,b6,q2,e3,d2],[j2,b0,c9,b6,d0,s1],[j2,b0,c9,b6,d0,kM,d2],[j2,b0,c9,b6,d0,gE,d2],[j2,b0,c9,cG,q2,d0,d2],gU::a2T,fN::a53,t8::a50,a76,t8::a5Z,w0::a6p,w0::a7F,w0::b0::nW::zJ,b0p,w0::a6e,w0::a59,w0::a2T,w0::a6I,0x33ff33f033ff33f0::a5U,l4::a47,l4::a8y,l4::a2l,l4::b0::a0b,[l4,b0,c9,b6,q2,c8,e3],l4::a7c,l4::a1E,l4::a25,l4::a1M,y8::b0::F9,[y8,b0,b6,d0,0xff3cff3cff3cff3c,c8,d2],y8::b0::a2X,[y8,b0,b6,d0,c8,0xffff3c3cffff3c3c,d2],y8::a7e,aJ::a6V,aJ::a6F,aJ::a5Z,aJ::a8L,0x3f0f3f003f0f3f00::a5U,jD::a6S,mR::a6o,0x3f333f303f333f30::a5U,cO::a50,cO::a5Y,dA::a6I,0x3f3f3f303f3f3f30::a5U,bJ::a7c,bJ::a1E,fO::a50,jN::a1b,b0::l2::a2m,b0::l2::a1W,b0::l2::a1X,b0::l2::c9::l9::sY,b0::l2::a5y,b0::aY::a10,b0::aY::a2Y,b0::hB::a2r,b0::x8::a1o,b0::x8::a1j,b0::x8::a0U,b0::x8::a2t,b0::0xc0ccf0fcc0ccf0fc::a0S,b0::hC::a1f,b0::hC::a0Y,b0::0xcc000c00cc000000::a0U,b0::d6::a4B,b0::d6::bC::tG,b0::d6::X0,b0::d6::i8::G5,b0::d6::fS::zP,b0::d6::l5::L4,b0::d6::c9::y9::qN,b0::d6::c9::r2::tO,b0::d6::c9::r2::uS,b0::d6::a4C,b0::d6::a4D,b0::d6::a4E,b0::d6::a4F,b0::d6::a4G,b0::d6::c9::X6,b0::d6::a4H,b0::d6::a2m,[b0,d6,c9,b6,u8,e3],b0::d6::a4I,b0::d6::a1W,b0::d6::W9,[b0,d6,c9,b6,n9,e3,d2],[b0,d6,c9,b6,cG,e3,d2],b0::d6::c9::X7,[b0,d6,c9,b6,d0,c8,fA],[b0,d6,c9,b6,d0,c8,cV],b0::d6::a14,b0::d6::c9::X8,b0::d6::a1X,b0::d6::a3m,b0::d6::c9::X9,b0::d6::a4J,b0::d6::a4K,b0::d6::oD::sO,b0::d6::k6::vX,b0::d6::k6::uE,b0::d6::g8::a0j,b0::d6::g8::h4::sR,b0::d6::a5x,b0::d6::b6::i1::sT,b0::d6::b6::kA::yY,b0::d6::b6::cS::qB,b0::d6::a4N,b0::d6::a2U,b0::d6::b6::aM::sT,b0::d6::b6::aM::qB,b0::d6::a2Y,b0::d6::b6::aD::sT,b0::d6::a4O,b0::d6::b6::pA::qB,b0::d6::a5y,b0::d6::b6::cH::qB,b0::d6::b6::Q6,b0::d6::b6::h4::qZ,b0::d6::b6::h4::rO,b0::d6::a2V,[b0,d6,b6,d0,0xff33fc30ff33fc30,c8,d2],[b0,d6,b6,d0,s8,c8,f3],[b0,d6,b6,d0,pP,c8,d2],b0::d6::P6,b0::d6::a3H,b0::d6::n9::E7,[b0,fR,c9,b6,d0,hT,c8],b0::nU::a0U,b0::a4B]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b47:LevelN true b1e 6 b2R:=levelStep_fast (nl:=672) (nx:=b1D) (decHints b1k 1569 [0x8f5d119beb0e4deb,0xababeb16b5d0eebd,0xbe8f4baa6b16b14b,0x16b14b0eab16beb4,0x7f79b4b4b19b10ea,0x94c1e04c91624df6,0xdf76d3df8b96698b,0xf077d3df7a3df8a3,0xb12b563df97bca3d,0x63f7b9519760f507,0x3df7a3dfca3df46f,0xdf7ac57058a3df76,0x1052b0579a3df5e2,0xb863df2b3df51295,0x3dffa3df8b0b3dff,0xdf1e02c8b404df65,0xb172dfea3df8bda3,0xb8b8e2df8b732df8,0x2df18b1b3df8b8bf,0x771bebeb0b2df10b,0xf219a10e1b15af7a,0xe6b26b101f99963d,0x1e13b3df217b0ea0,0xdf7190e21b2df122,0x1eb21b2df15afd52,0xdf7197a77a171e1b,0x3df2d92c90e05822,0x29f0f42c92d2e94b,0x9854df1136f2b97b,0x3df0b63df8dd54df,0xf09bf63f534df97b,0xdfe24dfb64dfdb3d,0xf2ceb3df6c3dfd63,0x34df334df2c304d,0xdf7c3df824df1e2c,0x3df272df8b3dfa63,0xdfeb3df99d22df9b,0xab0e92bfab3df6b3,0xab1199119134df19,0x4df10e94b1e14b99,0x8c44dfacdb0070a4,0x50ab3dfbc5654df0,0x44df5bb3df5754df,0xc3df91c3dffb3df4,0xd00e0b66002d0b93,0x4df071000b0b0e02,0xb98c3df8003c2c43,0xb1199119134df19a,0xe120e94b1e14b99a,0x21994b94b99ab220,0xdf8b0e63df6c9911,0xdf9b900abf962f63,0xf702273df08b173,0x2d92d0055002d90a,0xb12b2e099c3df660,0xe94b17b4b917bab7,0xe19eb373df1ab110,0x97b1997b11007b20,0x1214b99eb0e12ab2,0x14b90bab110e94b1,0xf97b2907b12b94b2,0x9f8f2b07b202e43d,0xf07b2523df2b97b2,0xdf02e8b997b9623d,0x8b0e0bc3df8bac3,0x21e52df07b0723df,0x7b2007b007b0e10,0xa1f760b664b6ab0b,0x3df0b573df7344df,0x3df0b0b534df0bff,0xdf832df0b473df5d,0xdffb0b3d3dffb2d3,0xdf0b0b823dffb1d3,0xf76d3df7d3df673,0xf0b2b8d3df30053a,0x3dffbfb9d3df932d,0x853df94fb90b0b92,0xf922aa0e6b22b16b,0xdf60f59ad3df773d,0x2df18b48b60f7671,0x82d2df18b460f72d,0x11eb671df915b5b9,0xa91e190e5b19885b,0xb1b19ebeba8b8b7a,0x2df18b11a1441b11,0xdf3e3df2ccf3df2b,0xf8d2c0873df8dbd3,0xdfbd3df3e3df973d,0xdfbbbb2860f59a73,0x5bb8bbbb8960f1e3,0xb8960f2e3df80db5,0x3dfdd3df3e3dfbbb,0x557abb80ebb78ed,0x3df042df3e3df8ac,0xb0b80bcb0b952aed,0x1460f0e5cbcb0b80,0x14b90bab0e1460f5,0xe3df099b73df94b2,0xbd3dfbe3dfc73dff,0x7ef3dfd53df6b3df,0x60f0bd3df7e3df97,0x6e3df372df5e3df0,0xf7b3dfce3dfa32df,0xdfde3dfa92df8e3d,0xe0760f99050e9703,0xfd73df4f3df91940,0x493f3dfcd3df5956,0x6f11011907400905,0xf991f3df90f3df95,0x9956f1e99e2df956,0xab1199aa17b4b940,0x7b19ab7babe73df1,0xd3df8a3df6f3df11,0xd2df4b17b4bab2c6,0xb117f3df1abeb4b8,0x7b17a3df1abebaba,0xe5ba5b1882ceb0e1,0x4b17b4b97b4aeba0,0x7b19ebabab17b0e9,0xbeb0ceb0ca7b17b1,0xab19917baa4b9aae,0xb66b26a7b97b19ab,0xdf8f3df7221e1666,0x1224508b20fcf624,0x3df50f73df6c0db0,0xbab99554b97b408f,0x3df3c53f07b19eba,0xc90caa2c5cf3df08,0xb0b3ea2b2b0c990,0x3df9f3df905991ea,0x362df0740262df8f,0x221524df50bbf660,0xdf53f506a3df3c11,0xdf934df0383dfd64,0x24b8b988724dfdd3,0x98b91e2880e5899b,0xdf8cb8d8cb8294b2,0xcbcb8b4b8bcb8483,0xa3df8e34df84b898,0xb6e2df8b4b8b8b89,0xb0b583df8b4b4b8,0xf9919210f2c0e03c,0x20b99b8b920e4b58,0xf98b294b290e294b,0xed3df783df90683d,0xdffc883dfa9cc3df,0x2df66b83df962a83,0x3df9c83dfb24df1a,0xdf99ab3dff24df8e,0xf9e3df0d83df8803,0x6f83dfe64df9bb3d,0xdffd3df08b5aa3df,0x3dff64dfa24dfc92,0xdf8bba3df064df09,0x4dfd92dffd3df0b3,0xeb0b205193df9ba2,0x29eb20b99b8b920e,0x74df98b2992eb0e,0xd8b50b3df8b293df,0xfb8b1b3df5393df8,0xb104df183dfc64df,0xbcf124df8bb04df8,0xf0e8bfa3df8b8bfb,0x92998b2c8b8bae2d,0x174df912671df99b,0xf53f00e3df0793df,0xe3df0a93df3ccb3d,0x93df3cdb3df53f02,0xceb3df53f3e3df0b,0xb5f3df00b0d93df3,0xe3df0e93df274df0,0xe3df0f93df2d2c5b,0xa3df3c2c4e3dfc,0x9c3df2f3df0de3df,0xf3e3df1a3df374df,0x123a3dfeb3dfbe3d,0x119fb3dfc1f5a3df,0xb0b3e14b990b90b,0xc990caa90e0b94b,0xab11993ea2b2b90c,0x9aa1121214b99ab2,0x123f110f134df0b9,0x4df233dfd43df7b2,0x4dfcaf10f933df73,0xf4b5e14b4eab1113,0xf4bfe2df4b11333d,0xf22c7d3df474df10,0xababeb1eab11662d,0xdf4beb234df5e14b,0xf68f12b6beb4b533,0x90b118d2df7b574d,0xaf9b22aa3e14b992,0x8b99299b283df9be,0x20e98b92998b2922,0xf24df3cdaf90e299,0xb99ab9ab112c88f7,0xab112e90ea3e1914,0x213b3df214b99ab2,0x3df6b992990ea1e1,0x1774df1ab674dffc,0xdf14bababebabab1,0x633df4b112121ca3,0x4dfb5f734df4eb4b,0x53f50163df3c0b87,0xf063dfdf3df0c3df,0xdf214df753df204d,0xf55b32df514df472,0xd34dfdd3df00a34d,0xc34df9b34dfbe2df,0xdb2df9]) b1h b1z b1B rfl (by decide+kernel)
def b2S:=[b0::u7::a01,b0::hD::a0g,b0::hE::a0U,b0::hE::K8,b0::z6::c9::0xcf0fff0f00000000::qC,b0::z6::L6,b0::aZ::a18,b0::aZ::A0,[b0,bK,b6,d0,s3,h0,d2],b0::bL::a0U,b0::i8::0xcc0cffff00000000::sM,b0::i8::a1o,b0::i8::a0U,b0::i8::a14,b0::i8::F7,b0::i8::Q9,b0::i8::F1,b0::i8::C1,b0::i8::a1K,b0::i8::a1A,b0::i8::E2,[b0,i8,b6,d0,s1,c8,cU],[b0,i8,b6,d0,s1,c8,j8],b0::i8::zP,b0::i8::a5z,b0::i8::a3K,b0::i8::F8,[b0,i8,b6,d0,r4,cU,d2],[b0,i8,b6,d0,cU,e7,d2],b0::i8::a1L,b0::i8::A1,b0::i8::b6::kJ::qB,b0::w1::a1o,b0::w1::a0U,b0::w1::A1,b0::hH::zV,b0::l5::a1W,b0::l5::oC::sW,b0::l5::oH::sM,b0::l5::E0,b0::l5::a2U,b0::l5::a2Y,b0::c9::y9::J6,b0::c9::jT::zP,b0::c9::bD::zP,b0::c9::0xcf0f0000cc000000::B8,b0::c9::hI::zZ,b0::c9::r2::zY,a6r,b0::c9::r2::a0p,b0::c9::r2::C5,b0::c9::r2::zS,b0::c9::r2::B0,b0::c9::Y3,b0::c9::fT::zT,b0::c9::fT::xH,b0::c9::w6::sX,b0::c9::oH::sM,b0::c9::g8::I2,b0::c9::g8::E0,b0::c9::g8::E6,[b0,c9,g8,b6,eV,c8,d2],b0::c9::g8::Q6,b0::c9::g8::Q7,b0::c9::hJ::A6,b0::c9::oK::zI,b0::c9::hL::sM,b0::c9::hL::zS,b0::c9::jV::vE,[b0,c9,w2,b6,i6,p4,d2],[b0,c9,w2,b6,hW,c8,d2],b0::c9::n8::E2,b0::c9::n8::A1,b0::c9::n8::D6,b0::c9::n8::B5,[b0,c9,n8,d0,kI,c8,d2],b0::c9::n8::sS,b0::c9::n8::E3,b0::c9::0xf033f030f033f030::zI,b0::c9::0xf0ccf0fcf0ccf0fc::zI,b0::c9::dV::sX,b0::c9::dV::tX,[b0,c9,o7,b6,oP,d0,e3],b0::c9::o7::E0,b0::c9::o7::I7,b0::c9::o7::H1,b0::a4H,b0::c9::b6::u8::xJ,b0::c9::b6::l9::xJ,[b0,c9,b6,l9,d0,aH],b0::a4I,b0::c9::b6::l9::rP,b0::c9::b6::hO::sN,b0::c9::b6::I3,b0::c9::b6::i1::tC,b0::c9::b6::oS::sS,b0::c9::b6::cF::tK,b0::c9::b6::0xf0fff030f0fff030::sN,b0::c9::b6::x9::tI,b0::c9::b6::x9::uW,b0::c9::b6::bN::sS,b0::c9::b6::0xf303f300f303f300::sN,b0::c9::b6::cS::sV,b0::c9::b6::0xf333f030f333f030::sN,b0::c9::b6::oT::tC,b0::c9::b6::bO::sS,b0::c9::Y2,b0::c9::a4N,b0::c9::b6::n9::uW,b0::c9::b6::aM::tK,b0::c9::b6::cG::tI,[b0,c9,b6,o4,h4,kG,c8],b0::c9::b6::o4::sS,b0::c9::b6::o4::qX,[b0,c9,b6,o4,kG,c8],b0::c9::b6::o4::qY,b0::c9::b6::o4::qG,b0::c9::b6::q2::yM,b0::c9::b6::q2::sS,b0::c9::a4O,[b0,c9,b6,p3,d0,fZ,c8],[b0,c9,b6,p3,eV,c8,d2],[b0,c9,b6,d0,fZ,c8],[b0,c9,b6,d0,cI,c8,s6],[b0,c9,b6,d0,cI,c8,f3],[b0,c9,b6,d0,dF,z0],[b0,c9,b6,d0,dG,s1,c8],[b0,c9,b6,d0,dG,e3,d2],[b0,c9,b6,d0,0xff0fcf0fff00cc00,c8],[b0,c9,b6,d0,dH,e3,d2],[b0,c9,b6,d0,0xff0ff300ff0ff300,c8,d2],[b0,c9,b6,d0,0xff0ffc0cff0ffc0c,c8,d2],[b0,c9,b6,d0,s3,bR,d2],[b0,c9,b6,d0,s3,h0,d2],[b0,c9,b6,d0,s3,p4,d2],[b0,c9,b6,d0,l0,gD],[b0,c9,b6,d0,hV,e7,d2],[b0,c9,b6,d0,bG,c8,f3],[b0,c9,b6,d0,aO,pX,d2],[b0,c9,b6,d0,kH,c8,f3],a9Q,[b0,c9,b6,d0,aP,e3,d2],b0::c9::b6::d0::xG,[b0,c9,b6,d0,0xff3fff0f33330000,c8],[b0,c9,b6,d0,eW,c8,f3],[b0,c9,b6,d0,0xffcfff0fcccc0000,c8],[b0,c9,b6,d0,0xfff00f00fff00000,c8,f3],[b0,c9,b6,d0,g7,c8,kO],[b0,c9,b6,d0,g7,f3,j8],b0::c9::b6::s1::qM,b0::c9::b6::aF::qE,[b0,c9,b6,i6,0xff3fff0f00000000,c8],b0::c9::P6,b0::c9::b6::i6::qZ,b0::c9::b6::xG,b0::c9::i1::tR,a8m,a7p,b0::c9::i1::E3,b0::0xccfcccf0ccfcccf0::zI,b0::k6::a1g,b0::k6::a5A,b0::k6::zP,b0::k6::F8,b0::k6::A4,b0::cC::a1g,b0::r2::zY]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b48:LevelN true b1e 6 b2S:=levelStep_fast (nl:=672) (nx:=b1D) (decHints b1k 1021 [0x8892ea0c998b90e0,0xb99dd98b953f5099,0xe9888b0e97e3df98,0xb90b0b558890bcb0,0x80560b0b558890bc,0xbb88b78bbbe34df8,0x57e2df8b78bbbeb,0x16f8eb0e78778b50,0xdf1c3df050258595,0xbbb0b0b4bbbbb8c3,0x4df500b0b1e7a0ff,0xb244df0b02c3df04,0xffbbb0b0b4bbbbb0,0xa4b1eaba0b0b77a0,0xb0b4cfb4c34f4b1e,0xb4c0b0b771cfb4c0,0x70efb1c4cfbfb4cf,0xb4ba0f7a0f7fbfb7,0x77a0ffb4d0bfb4d2,0xdb2e3c244df144df,0x77dbdb0d3dff34df,0xc0b0b3c2b12bdb1c,0xdb0b144df0edb3c3,0x327373db0b770b0e,0x4babab0b2bab05f3,0xbab0b0bd33df4b21,0x344df214babab0b2,0x950b0be33df4b0b,0xab0b3c3dfec3df05,0xbf33df4b11214bab,0xe0a14df9004df0b0,0x5909824df00e50,0x8bfb2c58b95eb2df,0xe92c4b90e03d93d,0x744df7099de2df90,0x790e0bb9bb9704b0,0x4dffbc04df000e70,0xdf0e08b8b2c99022,0x1a44df08b0fb0944,0xe700b080e1f05400,0xebb80ebb76b2df80,0xe076c3df700557a0,0xb7113dfa0dc3df75,0x3df7787a0ebb80eb,0x2d050bb9bb00776c,0x90bf9665592d92d9,0x75f2dfd44df99009,0x5570790e0bb9bb9,0xf0507d2a2df9c050,0xbf24df9c03df153d,0x326f43dfbc7b2df8,0xcfbfb4cfb4cb62df,0xfb00db00fb924df4,0xcb81ecb1e0fbfb66,0xe81c5005004b80e,0xa43df043df94b255,0x1f243df9529e1f05,0xdf354dfdb2e3c0ee,0x33fdb1c77dbdb4c3,0x544df9900e3c205,0xdf0506f2dfdb050e,0x1e0644df00e4cfb2,0xe0844df4d2df0055,0xf0a44df0e0944df0,0xdfa04df1e2df504d,0x164df2e0d14dfcd2,0x506620fd2e0f92df,0xf51e0914df6d04df,0xc55e0e14df8be04d,0xfafb24df01e4c1,0x4df343df52e0fbfb,0x97f627bf509766e4,0x5a12eb2080702405,0xf6f04df6604df120,0x4df0096e22dfb14d,0x4df0703e54b3df03,0xa074004234df0813,0xbcb6ad2df0508fb6,0x82ecb8698868669c,0xa0c698b99883e64b,0xe9dd98b6960ea4e6,0x2df98b9896699661,0x170509770609669d,0xffb314df91e0952a,0xfbc24df0fbfb414d,0x3c3c0bdb33e05566,0xb0bdbdb0b90edb,0xcbcb8c54df3db0b0,0x1240320e0550cbdb,0x8a4b80cbdbcbcb89,0xe9db802df33e00e,0x3dfdb0434df00505,0x550e00bdb90530,0xb900550b1e00b93c,0xb2b2b552b2b90bf,0xb1194b214b99ab0b,0xb551e2b90bfb994,0x2121214b99eb120b,0xb90e14b99ab0e94b,0x9434df9dd98b0e94,0xb8b9403df054df0e,0xbec0bfb60e98b7b7,0xdf614df60b2b62b2,0x1df66aa032df6c32,0x4dfd32df714df6c2,0xb3df634dff22dfc1,0xe44df5c3df964df5,0xf8c734df1e68b2df,0xb11992b14b990be3,0x98b1328bf90e0b94,0xb8b97f2dfdb2e93c,0x90b1e93c90b997b7,0x97b7b0b90b0b990b,0xa29214b99ab90b0b,0xa0c0c2643df9921a,0xb2df0ea77db70e0c,9]) b1h b1z b1B rfl (by decide+kernel)
def b2y:L LN:=((b2N++(b2O++b2P))++(b2Q++(b2R++b2S)))
theorem b1A:LevelN true b1e 6 b2y:=LevelN_append (LevelN_append b43 (LevelN_append b44 b45)) (LevelN_append b46 (LevelN_append b47 b48))
def b1E:=toC16 b2y
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b1C:1447=b2y.length:=by decide+kernel
def b2T:=[hZ::f1::a0T,hZ::a53,0xfc000000fc::a6w,i0::a8N,i0::b0q,i0::a6z,i0::b0r,i0::a2n,i0::i7::a1D,i0::i9::a0R,i0::a7G,i0::a6Y,i0::a7f,i0::a7H,i0::q4::a0R,i0::a6J,i0::b0s,i0::a50,i0::a9A,i0::a8O,i0::a6q,i0::b0t,i0::b0::c9::s7::tX,i0::a6k,i0::a8P,i0::a7J,i0::a5Y,i0::a05,bS::a6q,bS::b0u,bS::b0::c9::g8::vE,bS::a2L,s4::a54,s4::a4P,t3::a50,t3::a6Z,t3::a1e,0x3f3f00000000::a6J,z4::b0v,z4::a9R,z4::a9S,z4::b0w,z4::b0x,z4::a9T,z4::d3::i3::zM,z4::a9B,eE::a9l,eE::a9T,0xf0300000f030::a9q,j9::b0y,j9::b0z,j9::b0A,j9::b0B,j9::a9R,j9::b0C,j9::lA::a5U,j9::f1::a8Q,j9::b0D,j9::f1::b0::c9::n8::sN,j9::b0E,j9::f1::a58,j9::f1::a62,j9::b0F,j9::z5::a0T,j9::iG::a5U,j9::a9z,j9::a9U,j9::a6w,j9::g3::a7K,[j9,i2,j3,b0,c9,d0,d2],j9::i2::b0::a5D,j9::b0G,j9::a54,j9::b0H,j9::b0::hD::zL,j9::a9f,j9::a6E,j9::b0I,b0m,j9::b0::c9::R1,fC::a9q,fC::a9f,bI::e4::zM,bI::a9l,bI::a9m,bI::a9g,bI::a9b,o2::e4::f1::zO,o2::e4::a1c,o2::f1::a1N,o2::a6w,o2::i7::a3B,o2::a7y,o2::a7a,o2::b0::c9::b6::zD,o2::a6d,eF::a6z,bT::kS::a04,bT::i7::a04,bT::a9n,bT::a8Q,e4::bU::a0R,e4::kY::a0R,e4::f1::e9::zO,e4::f1::a2n,e4::f1::a2o,e4::f1::a1k,e4::f1::a1Y,e4::f1::a69,e4::f1::a7L,e4::b0q,e4::f1::a05,e4::f1::b0::I8,e4::f1::E5,e4::e9::a2n,e4::e9::a7G,e4::e9::a6Y,e4::e9::i2::zO,e4::e9::i2::A3,e4::e9::a7H,e4::e9::a50,e4::a7q,e4::e9::a6P,e4::e9::a1n,e4::e9::b0::c9::E1,e4::e9::a3F,e4::e9::a6k,e4::e9::a6x,e4::b0r,e4::e9::a05,e4::e9::a4f,e4::e9::a1M,e4::i4::a0R,e4::i4::zO,e4::i7::g3::zM,e4::i7::a3R,e4::i7::a4R,e4::i7::a16,e4::i7::a3v,e4::i7::a3S,e4::aA::a0R,e4::i9::a0R,e4::eJ::a0R,e4::g3::r0::zK,e4::g3::a2o,e4::g3::b0::l2::sM,e4::g3::a1k,e4::g3::a6g,e4::g3::a05,e4::cM::a0R,e4::i2::a7f,e4::i2::a1Y,[e4,i2,b0,c9,b6,fX,d0],[e4,i2,b0,c9,b6,d0,c8,aH],e4::i2::a6x,e4::i2::a6g,e4::i2::a3t,e4::i2::a05,e4::i2::b0::c9::sY,e4::eK::a0R,e4::w8::a0R,e4::l7::a0R,e4::l7::a05,e4::bB::a3v,e4::a77,e4::a02,e4::r0::a5Y,e4::r0::a05,e4::o6::a50,e4::o6::a0R,e4::l6::a5Y,e4::l6::a05,e4::cY::a5Y,e4::i5::a05,e4::a17,e4::a49,e4::a7s,e4::a79,e4::jF::a4R,e4::b0::nO::zJ,e4::b0::l2::a00,e4::b0s,e4::b0J,[e4,b0,l2,c9,b6,d0,eB],e4::b0::l2::zW,e4::b0::l2::zY,e4::a8a,e4::b0::cR::zJ,e4::a8b,e4::b0::d6::a18,e4::b0::d6::a00,e4::a9A,e4::b0K,e4::a6Z,e4::b0::d6::zW,e4::a8R,e4::a1u,e4::a60,e4::a8c,e4::a6P,e4::a1n,e4::b0::w1::a00,e4::a8d,e4::b0::hF::zJ,e4::b0::cA::zJ,e4::a8O,e4::b0::l5::zJ,e4::b0::l5::zW,e4::a3y,e4::a4z,e4::a8e,e4::b0::c9::g8::zY,e4::b0::c9::g8::zT,e4::b0L,e4::b0u,e4::b0t,e4::b0M,e4::b0::c9::g8::vE,e4::b0::c9::Y9,e4::b0::c9::g8::vB,e4::a8f,e4::a69,e4::b0::c9::oN::sM,e4::b0::c9::eQ::sM,e4::b0::c9::jW::sM,e4::b0::c9::o7::sM,e4::b0::c9::o7::sW,e4::a73,e4::a7L,e4::a8g,[e4,b0,c9,b6,bO,d0,c8],e4::a8h,e4::a1J,e4::a7M,e4::b0::c9::a0d,[e4,b0,c9,b6,dX,d0,c8],[e4,b0,c9,b6,dY,d0,c8],e4::a8P,[e4,b0,c9,b6,d0,bF,c8],e4::a8i,e4::a8j,e4::a8k,[e4,b0,c9,b6,d0,s8,e3],e4::b0N,[e4,b0,c9,b6,d0,g7,e3],e4::a3t,[e4,b0,c9,b6,d0,eZ],[e4,b0,c9,b6,d0,eB],e4::a1e,e4::a2L,e4::a1M,bU::e9::a5g,bU::e9::a0T,bU::a6w,bU::a5V,bU::a8S]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b49:LevelN true b1e 7 b2T:=levelStep_fast (nl:=1447) (nx:=b1E) (decHints b1k 7356 [0x333dfad1e2b0e22b,0x2b0b2b7c2b2b222b,0xb9fb990b2b2ba0e,0x86df0c0ea0b0b9fb,0xc1ea91ea0e20ea7,0xb3ea2b2b0c990c9,0xb2b6b2b22991ea0b,0x62b4f3df12b1e219,0xb2262b7b2b22b7c1,0x29228b990e22b222,0xfc0fc011f90e298b,0xf0efc8b8b4f0dffc,0x4f0df4c4c4f0df35,0xf22df6e2f1cace0f,0xf5005994af1c52f6,0x1fb0f99e0f1e4f0d,0xb42f971f980fd2f6,0x93f24f67b43df8,0x1cedccfa3f9a22df,0xbdbfbfb4c4c7b3df,0xdf91c1c4c1c4c1cd,0x1c1c2af1af1c9032,0xd2fd4f1e4c500566,0x3dff2f03f81f661c,0xf05b12df98dbfb8b,0xfd08dfd05fd5822d,0xfd00e5fd08b007f,0xdd0e05e507f2e5fd,0x8d07f8d07f8d8b8b,0x8d07f07f8d07f07f,0xf8bc3f8bb3f8b75f,0x72ff2ff4fe4f8b42,0x55007f0634df50,0xe07f05001c507f5,0x85f058b0057f8d00,0x1df08c14df062f00,0xc4c501df1e0fb050,0x712df9993f501df4,0x1e05062f001c551c,0x66ccfd3f00e501df,0xdf6505062f2e095f,0xf64c6c80df2e6b31,0x7f65af0e61c6b31d,0xf6b31df4c4c5005f,0xf0f6966b31dfb31d,0xdf65050b3fa1f67f,0x1df64c617f2e6041,0x651c0e6c5f69604,0x41df6041df5560e,0xd81f0e6a5f6041df,0x9ed5df9972f87f67,0x9664c94c0e98b94c,0x5005e7f9922df91c,0x9a5f1c696998b94c,0x8b0e92d990908b0e,0x91c660e92d94c0e9,0x98b92d5590e095ac,0x8b0e9b0f0e967f9,0x16df008b0e02d079,0xf91c559002d94c9d,0x92d1e0812df9b22d,0x8b2e09802df6608b,0x4c1cdbdb2e8b4c4c,0x660e4c1c4c4c1c4c,0x5e9f1cc22df1c99,0x8b8b75ff9f966950,0xfac0d90dfac8b7db,0xeac0ac08d6df896d,0x90dfc2f0eac8b8b0,0xd90df20fd90df4cd,0xf3ed90df4c33f05f,0xe5f5991c661cfce0,0xf9f0ff3f55e3f0e0,0xd4f0af2c2c9e0f04,0x9d6dfc3f9c7f943f,0x97f20f75b6df8b0,0xdfb7fa02df00a7f5,0x851df0d3fd5f9802,0x851df008b0e07b90,0x851df9851df4c99,0x993f9a7f9551c0e,0xf00d7f009b7f661e,0xb17df1c90f4c4c57,0x1c4c4c1cdbdb1cbc,0x3af977f91c2e4c1c,0xc5661c1c61f0af1c,0xc61c14f6551c0e01,0xbcc17dfe4f15fbc1,0xf504c0bcb5f508db,0xf04c4c500550a27d,0x23f055d22df0e0d7,0x50501e62d695f005,0x6998b4c662d4c996,0x6963af669f3f690e,0x613f91f6618f08f6,0x1df08b950060556,0x357df157df0bc04,0x4c401df4c401df1e,0x9c4f9a7f00e401df,0xe06651c51ca3fd5f,0x92d985f1e05085f6,0x8b4c992d0e90908b,0x9fc6961c1e904f99,0x1e6951df650058b9,0x6951df8a0df65050,0x2df951df951df4c6,0xf61c1e614f6966c1,0x7f2e05005f4fe22d,0x47f9947f9e053e04,0xa1f9f9f1e047f06e,0x971f80f9c7f43f9,0x87f03fe22df15f3e,0xc1c58bccbcb054e0,0xcb8cbcb8cbcb0e81,0x8661c84b884b980e,0x8868866afbc80e08,0xbcbbc332df00e8bc,0x1c1cd17df8532dfc,0xecb8cbcb8cbcb0e8,0xf0e81c84b884b980,0xf2e02e81c6af332d,0xb7e0437df3e05a1d,0xcb8cb4ccb1c4b994,0xb94b1e05a1df08cb,0x132df4b9432df894,0x6e081c632df81e08,0x5b0df1b4d41bebfd,0x5b1a32f4da441b1b,0x832dfbb4d1b1b15b,0x1bf5feb1bbb77bb7,0xf32df0ca32df5b6e,0xb1e5bd32dfbb4d0c,0x5f1b932dfbb4d2eb,0xc0e1b042df0e1bf,0x2dfbb1e5b0cbcf4d,0x1e5b0cfe1b1ebb73,0xc32df2ebb5bb32df,0xf72c578bbbbb1e5b,0x1df7bb0e7ac6a6d,0xebbb8bb777af7bb3,0xe077878af760e7bb,0xe78779af82feb70,0xb8838f98142df8eb,0xdf0e6df7d42dfbbb,0xb0e783f7a6df7a42,0x7542df7bb301df7b,0xaaf0e7bbebbb8bb7,0xdf82feb787742df7,0x42df8eb0e7877c42,0x301df2e08838f982,0xf79977e0f27df5e0,0xbb8bb301dfbb301d,0x97971e0301df08cb,0x28ff42df83e08797,0x8b578bbbbbfd6e08,0xb0ebb77bbbb0e71c,0x74b74b790e7bbe,0x520204b4b7767eb,0xf308b00220200272,0x9b3df0794b3183d,0xe097b43123054b93,0x4b00508b0305df50,0x500bb550e0bb0050,0x33010a06036bbbb5,0x152df07b20352df2,0xdf97b29352df3123,0xf0fc7fc72146f252,0x1cdcf8b0b970172d,0x7d0b68028b267902,0x87270dd2df0ac720,0xb92c20baf9b8b059,0xf67003df20fb9c6f,0x1fb03df72b146f01,0x36413df0bd23df30,0xcf998b70463df07c,0x1fd33df2b4433e,0x3df99b03df0563df,0x36943df49348f794,0x46f03a153df2b44,0x3df7bc53df2b2b94,0x9653df2ba301f0d5,0x99293e29b6b6b92b,0x2dfa2e53df990e7b,0x98b22928b9927c85,0x914263df4046f022,0x1df994301f163df7,0xb0102301f563df55,0xf36f3df7b12b2b12,0x92b17c3df2b7ca01,0x96262212219b6b6b,0x2dfa2af3df690e7b,0x98b22628b9927c95,0xe3a3b363632a4b22,0x63b2e63b63300661,0x40c1b1ba267b201f,0xaa41fa1aa1aa4a6b,0xa1e0c0d5dfcca0e7,0xf0baf0a1dfaaeb2e,0x6df74396df40496d,0x11aa19ba5ba01f19,0xdf9a0e8aa2a22122,0x22a2aa2a8b992ad6,0x21df667c670b22aa,0x212219ba5ba2ecfc,0xdf6a0e8a6261aa12,0x90ea22628b992c47,0xdf7102012b22aa2a,0x44c31dfc31df3457,0xc21df0e62b2b0b0b,0xec31df577df648f,0x22952df7caac21df,0x1e29badcfc21df00,0x228b992a0e8a2611,0xdffcf0214046f0e0,0x9e52df62401fd52,0x8b5e027e028e066,0x9b669b1e24e08b3e,0x62df6162df5e22e,0x7b20362df230106,0x6262df21020062df,0x10162df07b203020,0x20b0b9220b922620,0xe282898b8b955a6f,0x82d2df885e29b891,0x8b92585858b9c0f2,0xe282289224b88289,0xb7bec0e94b9224b1,0x9554b4b881e97c97,0x6b12190eec9988ec,0x17b1210b162e10b1,0x294b4b990e211216,0x4bcb0e0834df502,0x50cb0e0cb505500a,0x58585cb889cb8cba,0x2e89cb998a0e87b8,0x5989cbcba94b8899,0xe1a0e1ab199aa588,0x922ab11219c6df20,0x11e290ea3e1214b9,0x14b992212133110b,0x21210b16b11e2aa1,0x920b17b120e131a3,0xbfb0e20e1aa214b9,0xb0bdb1cfbfb4c50,0xb68f90b0b4c0b4c,0x661c0b662dfcaf0b,0x8f4c0b0b4c0b000b,0xdf2ba0e0b660b0b5,0xb62b0c2b660ba503,0x2b0662b2b0c61e2,0xb60c2b001001020b,0x200a0c02ba02b002,0x60e0330e00b06040,0x66a0c0062b2b000c,0x79b0e766bb650500,0xb0b20020b760e7bb,0x7057500b0b660b7b,0x79b0e71cfbbbbb50,0x20b71c70e2df77bb,0xbbb0b0b4b2270e07,0xbd2ffbfb461df1e0,0x461df0b2620b20b4,0x1df0b0b660b40f0b,0xe0b4b0b0b220b46,0xb8b9b285050461df,0x9b0b9b0b202242f8,0xe82df0bf82df0b28,0xb4ba6f0b0e29b0e2,0xb9b0b8b0b4b0e280,0x1c2df20b27b0f8b8,0x272e20b7b2df9b0b,0xb77bbbb78b289b0e,0xd2df022bb0e7e0ff,0x22bb0b0b8771e279,0xd3d8834f0b80b877,0xb8861fa33df4b4b3,0xe3d4b664b4b883d4,0x9072df94b0b0b222,0xb24b77652ffc8b4b,0x779d2dfe2fc62df0,0x2dfd52df224b0b1c,0x720ae2df6fc78bf6,0x50500b4b97f2df00,0x4b0b0b980ffbfb3d,0xdf0b883d0b9b0b77,0x5000e29e2df0bbe2,0xf84b0b3d4b0b0b4b,0xb0b0b4b0b0b82234,0x20b2998b8b955224,0xb9b2996e20b0b1e,0xd62df2991e20b1e2,0xf950b958b0b0b20b,0x291f0df8b98b1f0d,0x8b71f9143df8b992,0x4b4d0b9b0b90b0b9,0xf0bf62df0bc0f34f,0x224b50b0b0e2c62d,0x9b1f0df9b1f0df4b,0xdf0b0b1f0df1f0df,0x62df924b24b9b1f0,0xb0be62dfeaf20b2b,0x85fd0b050b50daf0,0xbfbf2ffbfb361df8,0x61df0b9b0b200b20,0x82df4b0b0e20b0b3,0x1e0b361df0e0b88c,0xb80b372df0b361df,0xf573df68b8272df0,0x67d472df6672892d,0xbb92dff92df81ffb,0xf572df680b482df4,0x1c80e64c661c272d,0x64c6681c1c0a2df6,0xb0b4c4c1e6a72df,0xb1a2df80b88cbcb,0x8cb0b1e8660b0bcb,0xf40f4b22c2df98b8,0xdfedfbac8b0b582d,0xb682df78f4c725e2,0xdf372dfd72df80b0,0xa3df73f73f58ff63,0xf9a3dffbfb142df6,0xf182df73f73f88d4,0x8b72df0e2faf1d2d,0x2df672df0e73f998,0x2df660b0b1e73f87,0x72dff72df972dfc7,0xf72cafbb3df0b0b4,0xbb72df640f0bed2d,0xbfbcb3df0bfb0b0,0xb1cfbfb4c0b662df,0x2df0b4c0bbb0b0b4,0xb0b4c3e0b4b0b2ed,0xb1c0e0bb72df4c0,0xaf7ed2df20b98b0e,0xb152df0b0b40f0bf,0xbcb0b1e8cbcb0b0,0xb8cb0b0b880b080e,0xf4bfd2df268b3e80,0x62df0b0b1bff72d,0xf0beb000b20eb205,0xdf21c8fb050b382d,0xb050b508c021e2,0xb0b03ffbfba51df5,0xba51df0b9b0bfb8f,0xdf4b0b2ef2df20b0,0x1df50020b0b882e2,0xd72df0ba51df0ba5,0xe0b8572df0b80e0b,0x60b61e0b0e6fb662,0xb0e60bf4c0b64c0,0x4c0b68f0b98b0b8b,0xb9b0b0bdb1cfbfb,0xb0e2dfed2df0b4c,0xb4c20b0b20b0b1c,0x252df0b0bfaf4c0b,0x9b50500e0b1c0b0b,0x27b8b60b691f8b8b,0xb20b2e29b0b9b0b,0xb9b2000b02e2876,0x2782df0b29b29b0b,0xf20b260b6882df1e,0x9b60b68b61e2982d,0xf68b661e28b8b68b,0x29b0b9b0b27b2613,0x882df660b782df2e,0x29b669b2e211f1e2,0x9b505024bae29b1e,0xb0e29b2e2b3f8b8b,0xb80e24b9b4b9b4b4,0xb9b4b9b9b4b280b0,0xbcb50508824b0e24,0xcb2a2df89c72f7dc,0x4b228cb89b889ccb,0xdf88cb8cbcb880b8,0x54b508b9b24b8272,0x229b275f8b5fd4b0,0x9b4b4b2e2fc2df4b,0xb9b4b9b9b24b4b9b,0x824b2280b0b80e24,0xb25fd8058508b9b2,0x6e2df829b2c3f8b4,0x89b9b89b8c0f80e2,0xf8289b824b8a82df,0x8224b0e206f8092d,0x850cbcb88372df82,0xcbbc8e4fbc5fd805,0x9b888cce2df88ccb,0x824b28cb8cbcb8cb,0xf2e8d82df880b84b,0xb5050f4ffbfb261d,0xf0b2021e0b261df0,0xb0b0b261df0b261d,0x80b8d82df20b24b9,0xe08b8b2e00b0b0e,0xc660b1e29b0b9b0b,0x2020b9b1e0202001,0x21e0200b292df00e,0xb2e0fbfb2e050b00,0xb72278a1df0b9b0,0xa1df1e0200b00822,0xb00b392df00b0b8,0x7057500b2e00b66,0xb779b9b1e766bb65,0x70e0728760e7b1fb,0x6228866bbeb6bb22,0x9b65c2df2627668b,0x2df9b24b27229b22,0x67f8b8b9b4b8b259,0x20b0b229b4b24b27,0x29b9b22721c229b2,0xb0e76677bb624b9b,0xbbeb6bb79b22022b,0xbb78b4b4b774b722,0xb0e7f0f254df77bb,0x70b722770e2df77b,0xbbbbb77b9f79b227,0x77221c0e7bbebbb4,0x792dfeb4b472df4b,0xfe2df00720024b4b,0xdf3d3d50500e27eb,0x9b4b774b8ba1f754,0x80b0b8224b4b3d4b,0xe3d4b3d0f2df004b,0xdf4b4b592df224b1,0x5022692df0e4b792,0xe777f864dfbbbb50,0x2271c220e7bb79b0,0xbb4bbbbb7bb20028,0x67d4b4b871c7bbeb,0xe68cb6297c2dfa5f,0xcb1e60864b6cb681,0xcb656568868cbcb6,0x64b226cb69b680e6,0xe6cbcb6cb8609c0e,0x620eb229c060e80,0x2bf4b8c20024beb0,0x6cb2e6cb660609c8,0xb29c680e64b696cb,0x50500e80e6cbcb6c,0xe87d87f784dfcbcb,0xe80b84b228cb89b1,0x80ecbce2dfde2df0,0x88a92df4b4b8cbcb,0x8686cb69c88572df,0x8868cb0b6cb66066,0xb69b620e68b65050,0x69b2002870b63e29,0xe024b0b624b229b2,0x1e29b69b60e068b2,0x20269b1e0860b600,0x62e0607d2e020e02,0x260072272d0df69b,0x9c62d0df062e082,0xf2e09c1e060b69c0,0xdf4e03c4df02d0d,0xb224b2d0df9b9b2d,0x2d0df016f8258004,0x2df00dafd92df00e,0x9c0e016f0b0b0c9,0x6af8bc5858cbcb88,0xe8088ccbcb1c1c5,0x4b28cb8cbcb8cb9b,0xbb0e81c880b84b82,0xaf7cccb5df75d7bb,0x5f3b5df7481df77,0xbebbb8bb79b79b77,0x76a2df7ba2df0e7b,0xdfeb77fa2dfeb778,0xeb0e78779a2df7a2,0x888a2dfeb8672df8,0x5df5dbbbb832dfcc,0xc5df5dcc79b9b7c9,0xe78cc5d85d33fcc6,0x2dfbb4a2df79b9b1,0xa2dfeb8cb9b8bb49,0x79b7eb932df4dbb5,0xdf8eb7eb7874b79b,0xb8872df78f26faa2,0xa2df8ebbafda2dfe,0xfba82dfeb80b2dfe,0x8b8b9202052504b6,0xb0e29b29b27b70e9,0x7e2df822a8f0b224,0x2df0e299b29b9002,0xe5dfac8b0e292259,0x2df4c40f27268af9,0x872b2df4b2df776a,0xc501c051c503b2df,0xc9b9b1c771c1c4c4,0x770e2df71c221c74,0x1c73e4c200220b62,0x5e2df06f88f881c7,0xb920500b20b8f2df,0x9b29b2878998b928,0x82ec2df2ee2df0e2,0x99b24b6e2df92c0f,0xe06270e2980e24b2,0xb29b22e08b1e08b2,0x2dc2df21f2df2009,0xb229b02c0f822552,0x2692df28b2df09b9,0xf0b22bb2dfab2df2,0xc92df1e098f022ea,0xbe27e08b008b7e02,0x209b0b0b2e9b22e0,0x2bf0b0bdb2df1e0,0x6df00a31df6e026e,0xb2df29b29b2ce023,0x20c2df0b29b2df2f,0xf098f0bb2dfab2df,0x1df9ba31df9ba31d,0xe0a31df09b0b0ba3,0xa92df0b0beb2df1,0x8b57578b9b27022e,0x29b2e3f8b72582f7,0xb79b722c0f80e207,0x79b82777a2df79b9,0xe22b2df73c2df72,0xb5050972df827227,0x9b877e9f976dfcbc,0x827726627227cb8,0x6c2df2ecb4b2280e,0x78b9b27881c8774b,0x9b724b0729b258b5,0xb70e279b9b2779b,0x5750bbbb27224b7,0xb9b79b0e71c1c507,0xbb80ebb771b2df7b,0xe072871c0e7bbeb,0xb86df6fb8871c227,0x8b050b9f2df7c2df,0xf0072002052201c7,0x8b0bbbb0e279c2d,0xbeb0ebb77bb9b1e7,0x1c1e24b74b72277b,0x54b503d3d4b4b27,0x4b8bf9f986df504b,0x2e3d4b4b3d9b4b77,0x4b4b80b0b8224b4b,0x28c2dfac2df4b0e0,0xb2df0e4b24bcc2df,0xe9b270e68b8b6228,0x2df21c229b229b60,0x2e2721c6c2df1c5c,0x675050bbbb2cc2df,0x7bb9b0e7c5f096df,0x7276277bbeb0ebb7,0x4b7eb87762002822,0xb508b9b4b4ba72df,0x88b1c0e8b501c058,0x2e29b29b9b22e9b2,0xe200280b670e21c,0xbcb2ec2df880e21c,0xf3a6df884b31f88c,0xb4baa2df8cb1e80a,0x68262824b82ecb8c,0xb4b8d2df28820e86,0x87d2df9840f810f4,0xd21dfac8b6fd6df8,0xdf4f2df1c77ba2df,0xfb3bf40f287273c2,0xf2df2c2df26f51f6,0xb056d2df40f720ba,0x720da2df9bac78,0x5392df89274c2df,0xe0b22002ea2df9b,0x6df78b0bbbb28227,0x5faa6df72c70700e,0xf7bbe21df79b2e7e,0x7bbebbb8bb77fa2d,0x2e24b2df74f2df0e,0xdf8eb727827ad2df,0x50cbcb22c0f98c72,0xfba6df4bfb508058,0x70f89b877898b843,0x9b8cb4b80b2df8cb,0x5f2df80b8cbcb8cb,0x824bbd2df2e288f8,0xf8ab2df4b234f84b,0x58b9228d72df6d2d,0xeeb2898b92595eb,0x2891e20b99b29922,0x92e291e22c22eb3e,0x8b7cf98293d2df29,0x5a96df58b87cf8b9,0xb92c922c295838f9,0x99888bc7f9ca6df8,0x4b88a2dfcb7cf9b8,0xf9b7cf4b7cf227cf,0xb7cf997cf7cf9b7c,0xdf83bf8a6f34f4b9,0x4bcd2df24b0e23b2,0xf2920d2df92792df,0xd92df994d2dfbb2d,0xb2f3f8b9af8b8b9b,0x9b9b9a2df0e9b278,0xb2df1c1c9b29b9b2,0xd2df272ad2df0e26,0x782df0b0e2f72df8,0xd2df2bd2df222c22,0xb204f8b888b9b22c,0x229b224b0b0e8274,0x28274b2281c2df28,0xa0ffb75050bbbb0e,0xbb9b0e71af4e6df7,0x7bbebbb4b7bbbb77,0x72002270b21c220e,0xb74b70b71c7fd2df,0xc01dfa0f4b4b0b7e,0xffb7c01dffbbbbb,0xafa0fae6dffb1c7a,0xbb1e74b0b0b4bfb2,0x1df4bbb4cbb1c7bb,0xf0b4bc01df0b0bc0,0x70bc01df4dbbc01d,0xb74b70b71c7fd2df,0xdf0b4b0b0b4b0b7e,0xb2e2df0e0b1c1e2,0xbf2df26fbc82df0b,0x5750bbbb0bf760b,0xc12df9f6df7fb507,0x7bbebbb77bb9b0e7,0x70e072270b227627,0xb0bf4b0b770b7622,0x970e08b3e08b04b4,0x1e01e297670e0279,0xe08b3e08b020e027,0xb71e20e027279970,0xb020e027271e0870,0x9970e08b3e057008,0x870b71e20e02277,0x200221e02772022e,0x70e08b5e057008b0,0x297670e027227799,0x27272727022e01e,0x9003d020022c022e,0x994b2e0df6df5e05,0x94b0e03d4b994b4b,0x94b02e25c0f8994b,0xb90b0d2df4b994b,0xdf98f021e09b62df,0xe02c002c3e0203e2,0xba01df79977e02c2,0x4b0b0b4b9ba01df9,0x220b797971e02c0,0x2c04b0b0b4b2c2e,0xdf00a01df2e02c6e,0x4bce0007df2e0ef6,0xa01df3da01df4b99,0xa01df04b0b0b4b3d,0xd2df4b94b94b1e0,0xb4b098f092c0b0b,0x2c2e04e2df04b0b,0xb28e7f8b50508b9b,0xe29b29b889b9b824,0xe080e21c667224b2,0x227e2df281c80e20,0xdf8d2df21c3af68b,0x2df8c882df829892,0xff92df14ffb6fb16,0xdf8e2df60b0bcf2d,0xf8eb008204b05d82,0x528c01e80bc292d,0xf4b051c0b201c8bc,0xbcb8c89c2002db2d,0x1c8080d17df8bc0c,0xb8cbcb8cbcb2e81c,0xe81c84b884b980ec,0x850cbcb2e81c28c0,0x8bc15f417df50805,0xecb8cbcb8cb9b1e,0x8eb2df4b4b824b28,0xf2a2df3a2df0e80b,0xe61c4c68c1e88e2d,0xb64b4c4c64c61c81,0x661c1c0a2df61c60,0xb0b0bcb0b2e8cbcb,0xb0e81a2df0b866c,0x501c051c504c4c88,0x1c774af1ce1f1c1c,0x27272e4c1c9b4c9b,0xf0b0b200262281e7,0xe82df9e2df1cae2d,0x8b504b054b508b9b,0xb9b4b9b9b4b27b1c,0x4b2670b87e29b29,0xfb024b0b0b0e20e,0x9b0b0e0fb1e050b0,0x2d2df272700b0b4c,0xe0881e020b62000b,0x8b1e05eb008b00b0,0x29b9beb9b9beb0e0,0x2e080b0b80e04e20,0x51c004c02021e02,0xc9b4c9b1c2e01c2e,0xf3d2df272704c4c1,0x2e062280e08cd62d,0x8c01c1e00b0b01c,0x2e05b27df00901df,0xf9b901df4e0c27df,0x4b00e901df9b901d,0xdfe62df4d2df24b2,0x82581e04e2df03e2,0x8c16f1e00b0b016f,0xb668d1df4e06fb00,0x62006800272700b9,0xe6d31df60b2e020b,0x31df775050f22df1,0xd31df9b66d31df6d,0x9d2df2720e7d31df,0xdcf60b0e6777b2df,0xf200602266226286,0x7dfcbcbf82dfbe2d,0x8cbcb775050f7f13,0x7727270ecb88cb9b,0x280e082776620b28,0x5050668b668b6882,0xe29b29b669b69b26,0xe2df200270b68685,0x585008f8b8b9b2e,0x89b9b828868b6508,0xb685e29b289b9b8,0xe20e080e261bf687,0x8b9b61e23f2df281,0x18f68b661e28b8b6,0x2e2828c9f68b8b66,0xb1e289b9b89b669b,0x2df3e261bf68ae29,0x65066d21df60e22f,0x9b66d21df7750605,0x2720e7d21dfd21df,0x220b66220e68677,0xb8b9092df5f2df20,0x9b9b27b799502098,0x2e2cc2df299b9b22,0x4b2922cd2dfbd2df,0x82df0b223f2df822,0xe200206f2df9229,0xb88cb9b84e07dcb0,0x1c8626227270cbc,0x8b008b081e02084e,0xb889b9b83e0580e0,0xdf861c68003e2029,0xcb021e02024e0382,0x8cb9b85e0580e0bc,0xb284b827270cbcb8,0xb081e02084e06620,0x1df0b4b1df4e0fbf,0xb272700b9b0b0b4b,0x3e00b062620b1c00,0xffbfb3d200b1e00b,0xb4b0b4b7750505a,0xb70b70b73d0b4b0b,0xb28660b2720e2df0,0x8b9b20020b0b7720,0x9b27b5050922df8b,0x3e29b29b0b0b9b0b,0x8f20b226761c0b1c,0x2dffbfb3d2000e2a,0x4b0b0b4b775050c2,0x620b4b2720e73d0b,0xb0e00b20b0b7762,0x7502090b98b8b922,0xe2820b9b4b224b7b,0xa6f20b4b224b20b1,0xf600eb200b200522,0xb0be22dffbfba81d,0xfa81df0bfb85050f,0xba81df9b0b0ba81d,0xb20b24b0b6d2df0,0xe0b0e80b88e2df0b,0x3e0191df2e020053,0xdf4b994bae0237df,0xdf08cbcb8cb66191,0x84b989664b1e0191,0x26e06482df681e0,0xb1e2ae08b5e08b2e,0xe21e02089b9b81e9,0x8582df8f2df83e07,0xfe06a1df2e026e0,0xb4b9b4c9b1c72270,0x271e06a1df04b3d9,0x9f2df4b1e0272727,0xf2e0192df6e04b1c,0x7ce0337df5e0e21d,0xbe21df9be21df722,0x1e0e21df08cb9b89,0xf2df83e027272727,0xdf2e026e08682dfa,0x4bce0437df3e04a1,0xbcb8cb4ccb1c4b99,0x4b94b1e04a1df08c,0x8072df4b97d2df89,0x26e081ccf2df81e0,0x8b91e28b8b98b9b9,0xb0b0b98b032df98b,0xb0b0b2e9b2e27b28,0xf0b0b1cee29b1e29,0x10e2ef2df3e2b92d,0xb7c0e1ab12f3df2b,0xb0e2b0b0e12bab2,0xb10b0b7c4b4babab,0x2b0e12b60e1ab122,0xb160b664b6ab0b2b,0x613f3df11ab16b12,0xb2e12b6161210b1,0xb7055060b664b6ab,0x4b7075df60e7bb73,0xb6b8f6677bb65005,0x36dfa166a7bbbb6b,0xab0b4420e161ab1c,0x60b664b6]) b1h b1A b1C rfl (by decide+kernel)
def b2U:=[0xf000c000f000c::a5U,0xf0f0f00000000::a74,0xfffff00000000::a5Y,0xc000c000cc00cc::a5V,iE::a6o,kZ::a9q,lB::a9c,f1::a9z,f1::iH::a0R,f1::a9S,f1::e9::a1N,f1::e9::a1d,f1::e9::a5g,f1::e9::b0::a3z,[f1,e9,b0,c9,n8,c8,d2],f1::b0O,f1::e9::a8T,f1::e9::b0::L6,f1::e9::a7D,f1::e9::a8U,f1::e9::a45,f1::e9::a3A,f1::b0P,f1::a6w,f1::a9V,f1::a9W,f1::i9::a8U,f1::i9::a0T,f1::b0Q,f1::j3::a6D,f1::j3::a2T,f1::a9C,f1::l7::a7b,f1::b0R,f1::b0S,f1::d3::l6::zO,f1::d3::a2o,f1::a9r,f1::d3::a1k,f1::a9s,f1::d3::a1Y,f1::a8t,f1::d3::a69,f1::a7w,f1::b0T,f1::a9D,f1::b0U,f1::a9X,f1::a9o,f1::d3::b0::c9::b6::zB,f1::a9B,[f1,d3,b0,c9,b6,d0,c8,bH],f1::a9E,f1::a9t,f1::b0V,f1::a9u,f1::a8v,[f1,d3,b0,c9,b6,s8,c8],f1::d3::b0::I8,f1::a6s,f1::a7O,f1::iU::a69,f1::iU::a0R,f1::b0W,f1::a8S,f1::i3::a2T,f1::a6h,f1::i5::b0::A5,f1::b0X,f1::b0::cR::zL,f1::a9Y,f1::a7E,f1::b0::l5::A5,f1::a6T,f1::a7h,f1::b0::a8G,f1::b0Y,f1::b0::c9::n8::A5,f1::b0Z,f1::a9Z,f1::b0::c9::eQ::sO,f1::a9F,f1::b0::c9::o7::A5,f1::b0::c9::L4,f1::a6V,f1::a6F,f1::b0::c9::b6::i1::sT,f1::a9G,f1::a9H,f1::b0::a8H,f1::a6U,f1::a6c,f1::a9Q,[f1,b0,c9,b6,d0,kI,c8,d2],b0E,f1::a5Z,[f1,b0,c9,b6,d0,c8,pX,d2],[f1,b0,c9,b6,d0,c8,0xfffff0fcfffff0fc,d2],f1::a9v,f1::a8L,[f1,b0,c9,b6,aO,e3,d2],f1::a6o,f1::b0::c9::b6::zE,f1::b0::a2P,f1::b0::c9::b6::xL,[f1,b0,c9,b6,bH,e3,d2],f1::b0::c9::b6::xM,f1::a5a,f1::b0::a5l,f1::b00,f1::a6d,f1::b0::a3O,f1::b0::a20,b0F,z5::a0T,iF::a9c,bV::a5V,a9z,gJ::a5U,gK::a9s,gK::a5V,e9::lF::a5U,e9::gL::a0R,e9::fE::a0R,e9::i4::b0::a3z,e9::b01,e9::a6w,e9::i4::a3A,e9::i7::a67,e9::a9V,e9::i7::a53,e9::b02,e9::a9W,e9::aA::a7D,e9::aA::a0T,e9::gM::a0R,e9::eJ::a0T,e9::g3::a1d,e9::g3::a6S,e9::i2::a2s,e9::i2::i3::a0T,[e9,i2,b0,c9,b6,fX,c8,d2],e9::i2::b0::c9::b6::wR,e9::i2::a7D,e9::i2::a7b,e9::i2::b0::c9::tR,e9::i2::a6S,e9::i2::b0::c9::sV,e9::i2::b0::k6::sN,e9::j3::a53,e9::a90,e9::a9C,e9::l7::a1Z,e9::a9r,e9::a7y,e9::b03,e9::b04,e9::a9t,e9::a9u,e9::t2::a1Z,e9::e2::a1b,e9::a54,e9::a1t,e9::i3::a53,e9::i3::a1d,e9::a9I,e9::a91,e9::a6h,e9::jC::a0R,e9::j2::a53,e9::j2::a5h,e9::a8X,e9::l4::a1c,e9::a6p,e9::b0::x8::zL,e9::b0::d6::L5,e9::b0::d6::w5::sO,e9::b0::d6::a3z,e9::b0::d6::a2O,e9::b0::d6::c9::b6::yX,e9::b0::d6::L6,e9::b05,e9::b0::d6::c9::a0i,e9::b0::d6::a2u,e9::b06,e9::a9J,e9::b0::d6::H9,e9::b0::a5m,e9::a7a,e9::a8Y,e9::b07,e9::b08,e9::b0::w1::zL,e9::a6K,e9::a6T,e9::b0::c9::Q9,e9::b09,e9::a92,e9::b1a,e9::a6V,e9::a6F,e9::a9f,b0O,e9::a9G,e9::a9H,e9::b1b,e9::a6E,e9::b0::c9::a0y,e9::a93,e9::b0::c9::b6::dY::tF,[e9,b0,c9,b6,dY,c8,d2],e9::a6U,e9::b1c,[e9,b0,c9,b6,d0,s1,c8,j8],[e9,b0,c9,b6,d0,0xffcfccccffcfcccc,c8,d2],e9::a94,e9::a95,e9::a5Z,e9::b1d,e9::a96,e9::b0::c9::a5F,e9::b0::c9::a5z,e9::b0::c9::a3K,e9::a7A,e9::a6e,e9::b0::c9::b6::d0::xM,e9::a9v,e9::a6o,e9::b0::c9::b6::a0F,e9::a62,e9::b0::c9::D6,e9::b0::c9::B5,e9::b0::k6::a09,e9::b0::k6::a5z,lD::a5U,0xf030f000f030f0::a9i,0xf0fff000f0fff0::a5U,dM::a9H,dM::a5U,lK::a5U,cL::a93,cL::a5U,i4::g3::a0T,i4::a67,i4::a9X,i4::d3::b0::c9::wM,b0n,a7v,i4::a7C,i4::b0::l2::zL,i4::b0::l2::a0Y,i4::b0::l2::C0,i4::a53,i4::a97,i4::a7a,i4::a6i]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5a:LevelN true b1e 7 b2U:=levelStep_fast (nl:=1447) (nx:=b1E) (decHints b1k 5786 [0xb62b42244d2b1b2b,0x64d0b055020022b2,0x5e50c660b662b6fb,0x1e568a66a0c5a66a,0x660c650055aa060,0x62a0c0ba66a68505,0xb72002aa6a1e6a62,0x370e57377bb73b7d,0xdb1e7bbbb5005973,0x2b990ebb4bbbbbfc,0xb0e22b1371df2b6b,0x12b2b8c2b7f6df12,0xf92b0e52b2b22b0b,0x1df0b2b371df077d,0xdf2e2bafb371df37,0xb0b803dffb2b703,0x3dffc72b14046f3,0x93f7905567df3239,0x279b79b7055021a0,0x9b2000e2763df767,0x79b20b4b22fc8b8b,0x2c03df20b0b4b0e2,0x83283df373d3df32,0xdf7cc8f4ba7a23df,0x3dfaaadad7b65d3,0xb7cad7c0e4b7c66d,0xbadad994b4b7c7b7,0xead7cd2fe03df4b4,0xa0e15b0e1c1f2b10,0xb0e12b5b2b0b0e1,0xa81e180e5b110e2b,0xab0e12f3df2b10b8,0xe12bab2b117c2e1,0x4b4babab0b0e2b0b,0x2b97b12aa20b0b7c,0x12bab2b7c0e1ab11,0x4babab0b0e2b0b0e,0x4b17c1a60b0b7c4b,0x3df2b2b1aa2d03df,0x2b62ba2bad0e2b9f,0xb2b4b0e2b92bad0e,0xc4bad0bfbad2b0b4,0x921223b3df20b0b7,0x1ab12bd2f4bc43df,0xb0e12bab2b617c1e,0xb0b4babab0b0e2b0,0xba2bad2b22b22b20,0xb90e2b1e12b2b7c2,0xf0b0b7cfbfbadad0,0x121013df117c1153,0x17c161c1f116b16b,0x2e126b2b617b1212,0x522c8f7b0e6b0e2,0xdf50504df604df50,0xf42f97b23dffcf23,0x9e04df0d04df014d,0x2ccffb19006042f1,0x63f2b661df2b20e0,0x61df2b1e02b2b62b,0xb0e2b0b112b222b6,0xffbfb661df661df0,0x7c4df5fb0e0b113d,0x3df7c23dffc73657,0x13df4bf513df4b22,0x3df8c43df1453df3,0xb20b4bf7c613df93,0xe2553df229b1e20,0xb9b043df90e20b29,0xdf8b0b7c20b8b9b0,0x3df1264b75df4313,0x77daf997c129c71,0x7b77e23dfdb8c4df,0x7b734e4df5e4df4b,0x91e7405df7b74b7b,0x77bbb7b9977bb97b,0x4b98bbbbb7b97c7b,0x4dfa4bcb4b505df8,0x7cbcb8b4b87baa9e,0xecba77b0f033df7,0xf4df7f4df2ce05df,0xf133dffc233df056,0x5dfa7077bb794bf8,0x1e7bbbb2c780e7b2,0xba77e0f433df86bf,0x8d8fa877870ebb8b,0x33df7dbd35dfac70,0x60e4b88ec4b7b7b8,0xb59fecec4b6f35df,0x4b61fb33df8859f4,0xe4b7b7b0eec7cec,0xf7c4b9623df94b7c,0xf64b9988ec4b004b,0xbfcecfc004b6345d,0x2eec4bfcc33df884,0x723df94b7c4b7b7b,0x7b4b77a45df364b9,0xb73b7e1f7db77c4b,0xb7075dfa45df0e7b,0xbbbb45df7c45df74,0xfe33df4be13df77b,0xa0e70ebb4bbbbb52,0x7155df34be8f7c4b,0xb523df35f3f45df3,0x50db055df50057c4,0x4b3a45df77a9935f,0x4ba36ac8f4bd03df,0xdbe65df0dbc8f4b,0xc813df76bf4b077b,0xdf750b45dff65df2,0x23df9f8f8bffc643,0x5df7c4ba73763363,0x9843df507c45df17,0xdb275df0dbdb097b,0xfd43df265df00750,0x5df375df99fcc33d,0xb9a43df365df05d4,0x3df465df007367b7,0x5df113df4b9fc7b4,0x80f500550e45df47,0x9713df36f5bf7d8f,0xdfbb0df0fce23df0,0xdf6823dfac6bfbb0,0xe0fc7b0e13df6575,0xbfc833dfbb0dffc1,0xebb0dffcd43df1e4,0xb913df7b7bd13df3,0x77bb907b2e7997c4,0x98b7b4bbbbb0e97b,0x9d8f0e97b7b4b7b7,0x5323df95e8f923df,0xb9231df955f8f7b5,0xe231df9971f1e94,0xf997b7b1e9231df9,0x71e9123df97c313d,0xf77bb7bb7678c4df,0xf74b73a45df7b25d,0x77bbbbf65df7175d,0xbe2f253df4b823df,0x4b4b0e70ebb4bbbb,0x5504b923df013df,0xe236632a9b0b3b0b,0xb9b22778b9b2000,0x736220b7c0e2a9b2,0x73b707db07c94b0e,0x5df00797376377bb,0x43df4bfc77bbbbc7,0xe70ebb4bbbbbfc7,0xf5dfd36df997c4ba,0x6df21b0f7df5df4e,0x22b14421e166b184,0x56df212212aa0e6b,0x1127bf12ab220e1c,0x4b90bab733df90e2,0x16b16b12194b2121,0xe1f26df1336df,0x6b22b14124017b02,0x2b222b1125bf7b0e,0x2b9b920e15e22b22,0xaf90e21198b298b9,0x86df34496df32b9e,0x21e6b3e1fc72b13f,0xe17c7b221e10e6b,0x44d6df0227c887b2,0xf72b1533dffc6df,0x121e1fb6df115b1e,0x5b2b0e5b112c2b0e,0xba0b533df1120e18,0x134f80b8811d8f82,0xbab90b2c2b0e124e,0x3df0b91120e14b92,0xdf90e0b1194b2b63,0x70550276b76b7b62,0xe6b2000e2307df76,0x4b22fc7b0e276b21,0x76b722733df20b0b,0xe23763077b0276b,0x770e276b21e6b200,0xb96227c4b227b7b,0x17df34827df061f8,0x7df122bfc712b139,0xbf33df94b27c2912,0x33df446c62dfe8f2,0xd23dff43df52f2bf,0x14babab0bab0b3e1,0xb7c4b1e0b2b0b1e,0xc7121a34537df30b,0xb21633df8c36f2bf,0x3dfaae62df92b994,0x222ead7cad7c7c34,0xc991e7c0e17c2b2b,0xc1df123df97c7c97,0xb9b0b9b0bd62dfd,0xe205501c660b2,0xe20b9b20b9b8b9b2,0xb220b933dffc8b0,0xdffb4cfb22043df2,0x58b1c66fb8bfb761,0x8b761df50050e8b5,0x8b761df8bfb761df,0x33df8bfc0e8bfb8b,0x3df8bfb771e8bfba,0x737dffb6df8b8b14,0xdf29923df2b353df,0x4227df6f62df2243,0x62cfc72b1727df06,0x2b1047df463327df,0xa3f82b90067bffc7,0x2b62b22b9b2b9b2b,0xb2002055022027df,0xb0e22b9b28b9b2b4,0x2b3b2b1e2fc8b2b4,0x2b477df62b382bec,0x2b02bdb02b2b332b,0xec0bfbfc2b4b0b00,0xb2b772b4b2b92b2b,0xf210fc6df0e0b2b4,0x3427df62cfc7e43d,0x7053df2b1567df40,0x6f0df3b3b6f0dffc,0xf6577df6153df3aa,0xbdb050059933d33d,0x6f0dffc1e6f0df0d,0x3df943df7c7ca99a,0xffc35ffcfc997741,0x3df5d0df3c3c5d0d,0x37df253dfdbc2f43,0xdbe33dfb8f677df6,0xe0843df599527df,0x67df00a03df558bf,0xf99433df3e5d0df4,0xdf133dfa43df033d,0x3dfb43dfe03dfb33,0x67df0fcfc1e97751,0xffc7219567df0043,0x27df777df219567d,0xf11533df667df06,0x554e22b622b9b2b8,0xe22b8b9b9b22b9b,0x8b0e211223df8b11,0xb2babab2912120e1,0xf4b2053df20e14ba,0x1c03df90e211323d,0x1737df12c116b16b,0x7b151212121127df,0xb7c20e10e6b22b6b,0x2b2b3b2211f8f7b2,0x9b8b2b2233220e32,0x7c0e22b8b9b9b22b,0x1523df8b2f43df2b,0xb90b220b0b90b221,0xb9fb1190b22fb990,0xb95bab5e11e0b2b2,0xdf997c3e14b99ab5,0xb8991194b2b7c613,0x120e199072df9984,0xb0e14b92bab90b2b,0x20e190b1194b0b92,0x99ab2eb1221f67df,0x1194beb22121214b,0xb5bab5bab05fe129,0xb88ab95bab95baba,0x9613df997c9e15b4,0x984b89623df984b8,0x353df9533df132df,0xf529e43df99f33df,0x256f992b1df92b1d,0x19956f0e97c22992,0x434d6df71f1e9191,0x16b1e2f2b353df0e,0x20e131977df3216b,0x2410e6b27b17b121,0x222b1a23df7b2b14,0x21e1e77df2c216b1,0x23df7b2b1440e6b2,0xe2662c20b6b6b22b,0xdf12210e6b26b6b1,0xf20bc23df7b0b453,0x46b2b1b2b1e2553d,0x422344342b0e02,0x6b26b2b2b6b05504,0xb7c1e2a53df2b20e,0x2853df7b753df2b2,0x6b2b222b7b2b7b1e,0xdf2ba53df2e26b2b,0x2b7b2b1e27c2bb53,0xb26b1e21e6b1e27b,0x2953df2e7bde23e6,0x53df4567df00434e,0xb73b7078b0c4f79f,0x77b033778b673558,0xb1e578bbbbb50050,0x7a7bb5bb4bbbbb78,0xdf1b1b5f0df1e58,0x3df209344340045f,0xdf0550400402265,0x551df97c7caa3e5f,0x2df551df0e9463df,0x6342246b2b1b2b17,0xb6b05502000e232b,0xb2bb63df220e6b22,0xdb4b8701e2a63df7,0xcb0df07db07b7bdb,0x4b37007cb0df3b3b,0x50057b7b339bf686,0xfdbdb7b7bcb0dffc,0xb7b3ecb0dffcd63d,0xb3df4b12099dbdb7,0x9b0b000b0e50b039,0xfeb0b0e20b0b4c0b,0x4c2002661c0bab3d,0xc0b0b4c0b81cfbfb,0x1e0b660b0be63df4,0xb0b0b4c0b4c0b0fb,0xb3dfbb3df0b0b8b8,0xc50b0b50b0b1c0bc,0xb0b4c0b81cfbfb4,0xe0b1c0e0bf63df4c,0xa2b97b10f3df22b0,0xb0e1a67b11f3df21,0x12b0e22b1ad2b6b2,0xb2b22b0b2112f3df,0xb9f3df62b2b7b7b2,0xb1162b12b2b1ad2,0x2b0b0b7cfbfbadad,0xf0f3df2bad2b6b0e,0x2b22b0b27c2b2f3d,0x4df92b2b7b7b2b,0xb2b2b7c2ba2bad2b,0x60b0b7cfbfbadad0,0x272dfabf683704df,0xdb50304df8b85003,0x2a63ff2f3383dfed,0x3df173dfaa3df8a1,0x12372df0b273df37,0x8ca04df203105eb0,0x2b10020f2fabf305,0x222bc51df2b2b0e0,0x1c51df0e2b00112b,0xfc51df0b2b2b62b1,0xb0b473dffbfbc51d,0x15ba5ba00a0e5800,0x885b2002163e121a,0x1e160e10e5b10b8a,0xe1680e1ab64df1a,0x5b1e160e13a3df5b,0xa074df1a6866865b,0xb10ea454df0e1aab,0xb1eaba110b1a0e1a,0x472df4baa4ba3e14,0x39c4df830b2174df,0x60e3c74df4b33b38,0xb3b3b333b88db7d3,0xf0e3b881f773df8d,0x12a3df3384df085d,0x6485df668385df68,0xb3df14a3df685df,0x30b673df161785df,0x33b3885df83572df,0xb3832b0e3d84df4b,0xf0b0b3b0b3b3b330,0x81abf2be84dfa85d,0x5b5b1e310e31381f,0x133b3b85df136886,0x33d84df4b1e30b13,0x2c85df0b0b0e3b0b,0xf973df8a3df80b1a,0x1df2b107beb2d85d,0xc4df6c4df495dfcc,0x2ba73dffb2b30dc2,0x1e2bb81df2b5b4df,0x1df0b33002b2b0e0,0xb60b0b6fbb81dfb8,0x3f4df7b53805df34,0xf3483dfb93dfeddb,0xca0e8c73dfa083d,0xa988aa325df7b0ea,0xd4fba3df88aa0c0c,0xca0c0cb73dfa0caa,0xe73df1ea667ca0e0,0xddb7953934bc73df,0x4b3634b7b8e73dfe,0x3535df7b4b7c4b3,0x73dfa1b3dff55df0,0x3f500350635df984,0x73df3d73dff73df0,0x85df1335b35b313a,0x8330b30b3131133b,0xe5b1e3885df8338,0x7b5df1a1a5ba0b88,0xb115ba8a5b5df1e1,0x93df11a1a0e181e5,0x3dfa83df11793df3,0x3df8118b0df811b8,0x2df8a8883df11ac8,0xd5df1a45b1b1ba67,0xafc5dfa1a114411b,0xb1ec5df8a0e788eb,0x811a4e180e5b15b5,0x181173df1693df1a,0x83df10ca5ba78f88,0xe1d83df1a893dfe,0xdf8a093dfa293dfa,0xb1193df8b0df88b0,0xf583dfa0c5ba1ab5,0xb32dfa32df5b683d,0x8b0df88783dfcb5b,0x493df1a1f83df15b,0x93dfa4b181983df1,0xf88b0df8a973dfa5,0xf88b0dfb73df8b0d,0xf872df8b0df88b0d,0xa3df83b3df2af36d,0x46df0b0b1983df7,0x306df0bb01df0e0b,0x3df0bb01df2e0b11,0xf0b0b110bda3dffa,0xb01df0b883dfb01d,0xfb0ba93dffbb01df,0xb0bc73dffb993df,0x7bb16df223346df3,0xf3c93dfed812b0b0,0x12b07b122123446d,0x6dff16df2b2d93df,0xdf2b6b2b222b2b54,0x2b020022b2b11061,0x93df2b002b2b7b7b,0xf061df0b2b061dfd,0xb1673df2b1fb061d,0xe50b00b0bd73dff,0x10b4ab1b1b0b000b,0xbab2002161144112,0x1ab0b0b10b8ed4b4,0x56df2ad56df1160e,0xa83df5a3df80b1a1,0xf80b1f93df11a3df,0xa1a5baa946df972d,0x1a3df5b5ba81e121,0xf15b110a3df80b11,0x1e1a1185b5b1b83d,0xa2a0b2a81ae93df8,0x11441121a45b1b1b,0x5b856df8a0e5881a,0x5b5b10b810ba0b5b,0x5baa881a811a0e18,0xe1a66df1ad66df1a,0x2df88a881885ba91,0xe5b1c83df15b1114,0x93dff93df1e16110,0xa0e780993df11ae,0x276df1a45b1b1ba0,0x85beb00a16114411,0xe10e5b1ed8188a0e,0x17c273df0e161fb0,0xeab1ab17c4b0e17c,0x114a3df1616114b1,0xaabaa72df4b7c4b6,0xb96df1121a8e6df1,0xab1d83df1ab110ea,0xa0b11a2e1a114b1e,0xb10bab0bb72df4ba,0xe11e0b1e19b6df10,0xdf3e14babab0bab0,0xe73df4b110b11ea3,0x83df97b1214b0e0b,0x217cf83df122b2be,0xe63df80b1093dfa9,0xe8aaab6df90ea0ca,0xe0c193dfa0c0ea91,0xa80b0b3ea662b2b3,0xfab96df958fca3df,0x258f80b1293df956,0xf11a3df393dfa9a9,0xdf8c72df80b1a93d,0x20b0b493df0e2142,0x93df1593df7b6dfa,0x3df982a2912d4f8c,0xd72dfad93df10b69,0x91e1bb6df1a1a5ba,0x5b1793df15b11a8a,0xa111a3df11a1181e,0xa242df8a8a93df11,0xaa2a921e1aa0ca6b,0xcaaab6df9aa7b7b,0xea2b2b3e0c893dfa,0xfafac1dfaa0b0b14,0x3e0c2ea92e1aa0ca,0xdf0b0baa111ea7ca,0x1a5ba5baf72df2a1,0xe5882a0b23e121a1,0x1181e5b1ed6df8a0,0xb4f6df90b8a80e16,0xee6df7eb31f6df3e,0x7eb31f6df324b2b1,0xaa0e1a1a2b1fe6df,0xe16114b1eab1ab1,0x1b2b0bf4baa0b116,0x411877df12b4ab2b,0xe72b0200212b114,0x14babab0b2b1002b,0x2b1f73df4b112b4e,0xf6b6b0b4b0e0b12b,0x6df70b0e20b7691d,0x4b0b000b0e50b07e,0xb691dffbed200266,0xb0b7a3df691df0b0,0xa10e0b660b0b8edf,0x1df0ea2e18e6df1a,0x2b1a12e0ca0c0cf9,0xf91df1ea160b0baa,0x2b95eb02312182df,0x10b95eb323eb22b1,0x9b0b183df071422b,0xfeb0b0e20b0b4c0b,0xb0e50b01c0b9e6d,0xb4cfb4c20026600,0xb1cfb0b8a3df4c0b,0xfb4cfb0e0b80b660,0xe6dffb0e8bfbfb4c,0xdffbfb1cfbae6df4,0xb4cfb4c500566b17,0xa3df573df1c4cfbf,0x80efb66fbfb1cfb9,0xb1a6714977df0efb,0x17c7c32b283df4b2,0x6adad6adab667c2e,0xdf2650f1e63e150f,0x383dffb2b658cbe6,0xdf658cce6df2ed83,0x2ed812b483df6da3,0x15ba5ba2b1a67b11,0x1e862a92163e121a,0x2e181e5b1a47df6a,0xaa1bf81e18a88116,0xe10c60c0c6a6a3e1,0xdf651142650f3e63,0x5ba2b0b002ed8ea3,0xe5b1a8001a1e121a,0xf81e1a8160b0e181,0xbd81df2b9b2b382d,0xbde6df4b2b0e22b2,0x2b0e52b02b2b82,0xbfbed2bd81df2002,0x60e2baa3dfd81df0,0xeba77df0b8edfb2b,0x92b13757df1a1df0,0xba757df0035fe6df,0x95eb303eb22b3df2,0x2b107200320422b1,0x2b089c0039c0194b,0xdb3cdb3cdb482df3,0x5e6dfdb9b77df9db,0xb58a0df0edb0f6df,0x5db0e080e5db0e0d,0x3dfba3dfdb2e3c5,0xf0edbb93df1b3dfe,0xb1c0edb8dbdb773d,0x2df2b0820032012d,0xb107200320024258,0xd8682df81373df10,0xb1307eb003eb049e,0xb107beb1f6df24b2,0x107bc57df2f6df22,0xf90b0b3c0b3c0b2b,0x6df6e6df0b0bc77d,0xb0b0e01e0bdb0b3f,0xdb0b0e080b657df0,0xedb3c3c0b0b3c9d,0xdb0b2b3df0bca3df,0xb80bdb0bdb0b0bdb,0x5b1b1badb0b0bdbd,0x1a114411d77df1a4,0x5b100a0e780eb002,0xf1a811a10b0e181e,0x857df01228f8373d,0x3a57df6f6df9105,0x1df2b6b2b03f3305,0x17f6df12b222b127,0x2b22b0b0e21e2b21,0x1dfe67df92b0e52b,0x271df271df0b2b27,0xffb2b60e2b12b1fb,0xab2b2ba00b0b083d,0xe2b0b12b114412b4,0xabab0b12b477df61,0xb0b2b132b32e14b,0x2b2b0e22bc81df2b,0xf0b60e2b222b2b8c,0xffb33fbc81dfc81d,0x61df0b60b0b6873d,0x22668c0b0b0e20be,0xf0b0be61df60b0b6,0x10b0bfbe61dfe61d,0xba397ba77df32341,0xba97ba77df1f6df2,0x410e324ab2b1b2b2,0x1055030031230034,0x4b12b114babab22b,0x4260e212b215b3df,0xb1b1baeb305eb003,0x30330300341145,0x1a81181e5b105503,0x65120bce6df20b81,0xdb3dffb62b60c3df,0x222b3f61df2b1b2b,0x10012b2b3220e32b,0xbf61df002b0e52b0,0xffbf61dff61df0b2,0xeb3dffb61e2bfb3d,0xe3246b2b1b2b0b0b,0x502000e2344342b0,0xe22b0e6b22b6b05,0x442e21c3df7b2b7c,0xf4b12b14c3df6511,0x32b4ab2b1b2b2c3d,0x212b310e413410e,0xb2b1002b0e52b020,0xe15c3df114babab0,0x112b3c3df4b112b0,0x2b9c3df160b0b62b,0x2120e16b16b1e121,0xb66b266b12616121,0x1ad3df221e620e16,0xe1ab16b1331ac3df,0xab6ab616121912b2,0xf836a364b664b6ab,0xd3df6fc3df7bdc3d,0xfc3df6dc3df7b662,0xe66c6d55df62d3df,0x6c666c66c6c7b695,0x9690e67b0e67b98b,0xf3b3bf1f0db80696,0xdf37a0e38d3df7f1,0x56634b7075df66d3,0xdf67b7bf1ff1f500,0x1f7f3df1d3df64d3,0xf1f6cf1f6c0ef1f9,0x7bec3dfacc3dff1f,0x60d3df4b7ca7bc8f,0xc3df68b998b4b67c,0x1f6c6cf1f64b3dfb,0x3df7b9d3df7bc8ff,0x67d3df67cec3dfcc,0x1f68b998b0d3df7c,0xb6967b6f1f2d66cf,0xc913f6bf3df967b7,0x1f66f1f7c6c7b7b6,0xc8bf1f99f1f8b6cf,0x6968b7b97b97b667,0x12416b2b846df12b,0xb0e6b22b1c1f1122,0xe3df1222b112aa12,0xb2116b6b1e1212b8,0x212120e10e6b26b6,0x217e3df6117b7b11,0xdf227c0e7b211211,0x6e3df7c4e3df3696,0xb60e6b117c9e3df1,0x3df27c226b66b226,0xb0e2622661167b5e,0x1220e122121126b6,0x211ed3df16b6b16b,0x117c160e10e6b212,0x7b7b112211cf3df2,0x212121213e3df611,0x6b322cc3df7b2121,0x220e1a226b6b1212,0xb226b6bcd3df0e6b,0x2fd3df7c7c0e6b26,0xb111e3df7b2be3df,0x27b1e27bdc3df7b7,0x1244312ab2b0e27b,0xabab0b12b2b0e122,0x12b1aa12b2b4e14b,0xb0b2b12b12]) b1h b1A b1C rfl (by decide+kernel)
def b2V:=[i4::a1d,i4::b0::c9::g8::C0,i4::a6D,i4::a9f,b0P,i4::a6E,i4::a9c,a9U,i4::a7g,[i4,b0,c9,b6,c8,0xffff00fcffff00fc,d2],i4::a8U,i4::a7b,a6w,i4::a6d,i4::a3A,i7::i9::a58,i7::g3::a5V,i7::g3::a58,i7::i2::a5V,i7::i2::a58,i7::w8::a04,i7::d3::a6J,i7::a98,i7::a99,i7::d3::a6q,i7::b0a,i7::a9o,i7::a9B,i7::d3::a4M,i7::d3::a1D,i7::a7R,i7::a54,i7::o6::a5U,i7::a6p,i7::a7l,i7::b0::l2::a08,i7::b0::d6::a08,i7::a57,i7::b0::y2::a08,i7::b0::c9::g8::A2,i7::b0b,i7::a9K,[i7,b0,c9,b6,cE,d0,d2],i7::a9f,i7::a9w,i7::b0::c9::b6::p3::tK,i7::a6c,[i7,b0,c9,b6,d0,g7,j8,d2],[i7,b0,c9,b6,d0,g7,e7,d2],[i7,b0,c9,b6,d0,bH,d2],[i7,b0,c9,b6,d0,r4,d2],[i7,b0,c9,b6,d0,bR,d2],[i7,b0,c9,b6,d0,eB,d2],i7::a6e,i7::a6M,0xff000c00ff000c::a5U,aR::a5V,aR::a5Z,lL::a5U,aA::a5V,aA::b0::c9::g8::H0,aA::a6D,aA::b0::c9::oJ::zI,aA::b0::c9::b6::jY::sN,aA::a5U,i9::a9n,i9::a9m,i9::a67,i9::a5V,i9::a9j,i9::a9x,i9::a9I,i9::a9k,i9::a9d,i9::b06,b0o,i9::b0::fR::a0S,i9::b0::y2::a0S,i9::b0::c9::0xccffccfcccffccfc::zI,i9::a9g,i9::a9Z,i9::a9G,i9::a9h,i9::b0c,[i9,b0,c9,b6,d0,hT,c8],i9::a5U,i9::a7g,iK::a5U,iK::a0T,eI::a59,eI::a04,gM::a5Y,gM::a05,lN::a54,lO::a5V,gN::b0::c9::Q4,cX::a50,cX::a7M,[lP,b0,c9,b6,o4,d2],[gO,b0,c9,b6,o4,h4,c8],gO::a1J,gO::a6k,eJ::a5V,g3::0xc0cffff00000000::a0R,g3::b0d,g3::d3::a4S,g3::d3::a2o,g3::a9r,g3::d3::b0::dC::sM,g3::d3::a1k,g3::a9s,g3::a9D,[g3,d3,b0,c9,b6,kB,d0,c8],g3::a9o,[g3,d3,b0,c9,b6,d0,c8,bR],g3::a9E,g3::a9t,g3::a9u,g3::a8z,g3::d3::b0::E9,g3::a7O,g3::r0::b0::a2X,g3::r0::a7e,g3::b0W,g3::a8S,g3::a8r,g3::b0e,g3::a6h,g3::a61,g3::a9Y,g3::a7E,g3::a6T,g3::a7h,g3::a6V,g3::a6F,g3::a9L,g3::a6U,g3::a9M,g3::a6c,g3::b0::c9::b6::d0::zE,g3::a9N,g3::a6a,g3::a5Z,g3::a9v,g3::a6o,g3::a6d,g3::b0::a3O,g3::b0::a20,dN::b0::c9::G6,bW::a5V,0xc0f0c0c0c0f0c0c::a5U,mA::a5V,cM::a5V,cM::a9c,bX::a9h,bX::a5U,iO::a5U,i2::0xf00ffff00000000::a0R,i2::j3::a2s,i2::b0d,i2::d3::a4S,i2::a9r,i2::a9s,i2::a8t,[i2,d3,b0,c9,s7,d0,c8],i2::a9D,[i2,d3,b0,c9,b6,fX,d0,c8],i2::a9o,[i2,d3,b0,c9,b6,d0,c8,aH],i2::a9E,i2::a9t,i2::a9u,i2::a8v,i2::a8z,i2::d3::b0::c9::sY,i2::a7O,i2::a8w,i2::r0::a6S,i2::a9I,i2::b0e,i2::a6h,i2::b0f,i2::a6T,i2::a92,i2::a7h,i2::a6V,i2::a6F,i2::b0::c9::a5J,i2::a6U,i2::a9M,i2::a6c,i2::a9N,i2::a6a,i2::a5Z,[i2,b0,c9,b6,d0,c8,kL,d2],i2::a9v,i2::a8L,i2::a6o,i2::a6d,iP::b0::c9::b6::yW,fH::a5V,0xf00fff00f00fff0::a5U,u6::b0::c9::a2C,u6::a5U,u6::a6o,eK::a5V,j3::l7::a59,j3::a98,j3::a99,j3::a8D,j3::b0a,j3::a9o,j3::d3::a06,j3::d3::a05,j3::a7R,j3::a54,j3::i5::a3C,j3::a6p,j3::aJ::a5U,j3::a7l,j3::b0::l2::a1i,j3::b0::d6::a1F,j3::b0::d6::a1i,j3::a7F,j3::a57,j3::b0::l5::a1i,j3::b0::l5::zZ,j3::b0::c9::g8::zZ,j3::b0::c9::o7::zZ,j3::b0::c9::a5w,[j3,b0,c9,b6,d0,bF,d2],j3::a6c,[j3,b0,c9,b6,d0,bR,d2],[j3,b0,c9,b6,d0,aH,d2],[j3,b0,c9,b6,d0,s6],a8n,j3::a6e,j3::a6M,0xf0f000c0f0f000c::a5U,iS::a5U,iS::a6e,w8::a5V,w8::a9g,w8::b0::c9::0xf000f300f000f300::zI,[w8,b0,c9,b6,d0,hU,c8,d2],a90,w8::a59,l7::a5V,a8o,l7::a9j,l7::a9x,l7::i3::a59,l7::a91,l7::a6h,l7::a9k,l7::b0::nQ::a0S]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5b:LevelN true b1e 7 b2V:=levelStep_fast (nl:=1447) (nx:=b1E) (decHints b1k 6242 [0x2f0df2b6b2f0df2b,0x21153f2b0e22f0df,0x6b1fb2b7b2b22b0b,0x6ba1dd3dfab2f0df,0xdf9b6b2f0df2a0c,0xdf7b6b2f0df6c22f,0xfce3df1a1a16b2f0,0xdf7b10e3df21fe3d,0xe3df22e3df4b1a21,0x21dfaa21df7ba2ad,0xb2a21df7b2ec3dfa,0xc3df27c0e1782df8,0xababfc3df167b299,0xab1ab6b3e16117c1,0xf3df9112b4e14b2e,0xdf6117b7b112211d,0x7c4b4b7c5f3dfbd3,0xdf882df4b0d3df4b,0xdf2b2b53f3414977,0x2b53fff3df1216d3,0x6b51df6b51df1e16,0xf6b51dfb51df6b6,0x6952df6112120e15,0xf1e629627d3df1e,0xe121216b5b5b6b65,0xb6b11268861e2124,0xc1f1120e10e6b216,0x2d3df7b7b12b62e1,0x112211ef3df2117b,0x63228c3df6117b7b,0xf3dfde3df8c00102,0x2b91f7b2b12b1295,0x443410e3246b2b1b,0x2b2b105502002123,0x2b2e1c1f110e6b21,0xb121213d3df7b12b,0xb312b32b2b222b12,0x2b2b3b1df0311232,0xf2b1fb63b1df0b6b,0x2b266112b2123f3d,0xb2260b2b62b620b,0x6b96b0b91e22b0e2,0x298b6160b21218b9,0xde3df267b7b6222b,0xf3df162b925f3df6,0x21218b66b669b928,0x1e60e262660e260e,0x2b212b2113f0e67b,0x28b96b2b2b9b97e2,0xc2922124f3df2b12,0xf90e21198b62b2b7,0xb6b2b2b7b2b6982d,0x1162bc1f10e216b2,0x6b122162b7b2b1e2,0x61e6b626b1e26b66,0x662e212121212121,0x6b2b3e25d3df667b,0xe231977df3116b2b,0xb2b2b6b7b2b7b2b3,0x7c122c1f120e6b26,0x8d3df7bac3df2b2b,0xb2b222b7b2b7b1e2,0xf3df2b2c1f26b2b6,0x7b2b7b2b1e27c2bf,0xe6b26b1e21e6b1e2,0x3e29d3df2e7bde23,0x5274df562f051a00,0xf507b44df6c44df7,0xdfb3f2202374dfb3,0x72f05636d74dfbc4,0x72f1abf01f85df7d,0x29beb2200229b211,0xb228b2e9b0011002,0x15df321fdb104df8,0x5950db5075f8b35b,0x2c79ac095df50fd7,0x4df8dc3f0b04df9,0x3455df90fdb2c502,0xbc404df50e4ffbbc,0xfd3e0db50fd0e0db,0x4f0503366195df05,0x295df0505404dff,0x50dd0050075dd50,0x8104df00502edd0,0x30f0df500395df05,0x1e0500f0df005003,0x8058b002e0f0df5,0x631e11e5b1e08080,0x5bfd2e0580010036,0xe01bc01005b5b15b,0xdfa41145b1b1b5b0,0xe7880e1ebaeb7c5,0xe181e5b1cc5df8eb,0xdf8eb804df173df2,0x2df8eb8811eb1204,0x3de5df32af5df3a8,0x8006f05201be5df7,0x1145b1b1b5b1e070,0xd2e08800100a66a4,0x12c01001105b5b1f,0x704b1e01eb0273df,0x34114ab1b1beb1e0,0xfd2e054b00100366,0x1eb0100ebab1abab,0x4df9b9975f0520e0,0xbc3f1205904df080,0xe6df34114ab2b1b2,0xe72b2b0e12b32bb,0xab0b2b1de6df4b2b,0xf4b0ba04df114bab,0xf4b0e0b112b1304d,0x937df57f0052c82d,0x6836e4fc04df050b,0xfc04dff04df704df,0x2a37df3d82df404d,0x520027df73227df3,0xe82df504dfd04df0,0xa0b800a0ba0b5b5b,0xa811001185b5b15b,0x917df64e77df0011,0xf014df67a17df262,0x63a6f82df202604d,0x92df05201167a2,0xf2b3b2b85f80e050,0x32b634b2b92b6b1d,0xdf02b1e0dc02b0e0,0x50b000bfb02b6b1,0xf0330afd4e02b0b0,0x44ab2f4f011c04d,0x104b000b2b102010,0xf2b0e0104b0b02b1,0x2b002b00335b1d,0x20fb000b2b5b1df,0x644ab2fd2e010fb2,0xebab10070201002,0xb20e0104b20104b0,0xb10e02001003344a,0x104b20104b00eba,0xf241145b21b2fd2e,0xe070200100a2b37d,0x10100118005b5b11,0xfd4e0108eb0373df,0x38cc37df31e11e5b,0x5b5b11e080800100,0x201f04df1011800,0xb2b1b2bfd6e01008,0x2b17e032b634114a,0xe04b0b02b14b000b,0x3b65f0e050414df3,0x366377b7b765f3b,0xe0fb00714df65f4e,0x2e65ffd1e0814df0,0x14df0dbdb314df00,0x3df65f3c3c65f001,0xdf17f57d6df99a0,0xe65f0914df3e058a,0x4df0514df0065f00,0x1df0214df0dbdb61,0x2bfd2e0914df0024,0xe032234114ab2b1b,0xb000b2b11e0502b4,0xdf1e0192df4e04b4,0x75571d0df3b3b1d0,0x7b01d0df4e03663,0xdf7b7b02e1d0df1e,0xab0e0100473dfa14,0xeab1661b14df11ab,0xb0e10e012b0e14b3,0x92df4b4ba14df4b4,0xe2b07b10012b362,0x1146b2b1b2b012b3,0xb0022b17e032b634,0x74df42e07b2b0e16,0xdf0b02b6674242b4,0x4df2b683495dfd14,0x6091df6650f33602,0x91df1e02b2ba24df,0x50f0e650f6091df0,0xdf1e080124df066,0x7b7b7fc0df3b3bfc,0xfb0fc0df4e035537,0xe14df02efc0df1e0,0xbaf5df30066113df,0xf0fb234df2b97232,0x66df263f9724966d,0xf2b07b2a16df2144,0x2230624df0fb034d,0x90fb924df2b21f73,0xb0b0324dfbdac724,0x1e0424df1a2b2b0f,0xfbc0df624dfb24df,0x22b22b999cf9cfd3,0xcfc24dfbc0dfa911,0x9cf524df224df0e9,0xe0e24df662b2b3e,0x824dfbc0df0724df,0xb0bd14dff24df00,0xfbc0dfe14dfbc0df,0x42bc0df392dfbc0d,0xb0b0063f6d6df72b,0xf0fb92b074242242,0x63f2b97b422bb24d,0x2b0fb0b0690f8320,0x4df434df05203df3,0xb602b65322b95ff1,0xf24df6712212420f,0xfb0e081002b334df,0x92b9a1df2b2d2b00,0x90f2b62b6d6df2b,0x2b9a1df1e0502b0,0xb62b2bc24df00bfb,0x4224bd2b1b2b4e0f,0xbd1e0502b4e03223,0x62b2b63ffb000b2b,0x300332b2b36e0fb,0x1df0b2baa1df2b2b,0x62b62b134dffb6aa,0x2b660b60e02b02b6,0x32b6342246b2b1b,0x26b0026b2b2b6b7e,0xe07b62b2b534df1e,0xb62b1e26b2b6b2b8,0x666b1e25e0534df2,0xbe01e206b5e0206b,0x3df0b115b5b6e07b,0x5b005b0e011e040,0xa934df01001015,0x13e5b4e0105734df,0x1100a303df0ba1e,0x1e1a5b5ba1e1055,0x1e101105e100e55b,0x860110834df00e50,0xba66a5b168505066,0x110b161e163e15b5,0x18e053e052e02002,0xe05b01e1a5b5ba1e,0xa012e01e13e05e11,0xb0c11b1b41b1b41b,0x2f0ceb115b5b92f5,0x7bb7a34dfbb0ceb3,0x5b0c0e5b6e1babb7,0x60550492dfbb0cbb,0x55df80e67b6cb63b,0x8b6a6966cb65005d,0xa1df5e57a1df66a9,0x4df90607795bb667,0x3df64b5564b559b3,0xdf7acbbbb500562c,0x7acfa6df8ac77907,0xc34df7bb1d1df7bb,0x7a760e70ebb8bb77,0x34dff34df70e0778,0x9a8d34df0e7877ae,0x6e47df6652e70c68,0x77a760e70c0ca66a,0xa6a66044df80e686,0x211e21e15b2e2600,0x1e1a5b5ba1e13e21,0xf3e8de11e85b815b,0xe6164b63e18144d,0x66abab117b691e61,0xe160e160e19ab5b,0x85b66969118c3df6,0x6044df68661e1886,0x6a1e18c9f6886181,0xade13e5b15b1e1a6,0x6067164b63e16a6,0xb15b66ab17b69166,0xf165e16160e19aba,0x70e570600918c3d,0x515dfbb773b3b770,0xb65570e0758760e7,0xbbb6a6344df6677b,0x79b79b705506677b,0x8b620024b70b70e2,0xe279b269b71e2766,0xdf9a4df02024b270,0xf3777beb654dfe54,0xb3797a7333b7115d,0x7b7733b39977b3b3,0xea7b0c4ba4b3b3b,0x4df770c0cadb8b4b,0xe0ca7733a3b67fd4,0x44df6154df315df0,0x3bb707704ba44dfe,0x6db0e76bb66730e0,0xa73773bbbb6bb73b,0xc0e7a7a737373bb7,0x1e7d54df7dbbbbb2,0x3bf0f354dfa844df,0x7730ebbabba773b7,0xf70a944dfaa77a73,0x505005377b60e721,0xf6c80df7509c80df,0x5df5db7660db854d,0x7644df7844dfdb55,0x7500550a54df50,0x54df855df6dbdb8b,0xdfa1fa55df00750b,0xbb77663744df7944,0xe76bb6974b701e3,0x7b73398b6bb77b69,0xb0e6db63c6070766,0xdb3b3b6db6db1e7d,0x550aa37b733c3c6,0x2a60b632333b63b6,0x2633b0e2333b6200,0xdf7576df2a33233b,0xf54df31dd5df4776,0x7c54df13242592df,0x1b20e1216b12167f,0x2666b66b26a44332,0xe0e16df6226b6262,0x6b66b0e2113321b1,0x1200e2f44df1e6,0xb121692df41736df,0x17b02002e1216b16,0xb26b6b41243321b0,0xb43322744df7b0e6,0x576df41414341b41,0x1133431b1b747424,0x42c36770e3761b1b,0x1554df054df43b2c,0x20e1ab1f0f7d14df,0xc6df4c6df0e120e1,0x14b1eabebabab115,0x4baaeb554df1122e,0xf4beb4b4b11944df,0x550276b76b7792d,0xb67220024b70b722,0x266270e276b266b6,0x760336b76b724b2,0x6b6722002a74b732,0x70e273323726b263,0xe269b69b6220e3,0x2002037df60b6055,0xe269b28b669beb2,0x4c62654df22662eb,0x66550668b6561df6,0x4c8b5005137df6fb,0xdf8b6561df6561df,0xb254df0e68b66561,0xdf778b6573df0e68,0xb6242424a2b8b754,0x5082b2b60e269b69,0x28b669b4b2200205,0x2b6226624b0e269b,0xb2d57dfe37df02b4,0x2b636333b63b624e,0x3b3b0b006066082b,0x363aa33630e3b663,0xaa42b4a2b6954df3,0x7454df0b0040b024,0x57df636333b63b66,0x33b3b05505005a64,0x66aa33633b63b3b6,0x3c4d0df6c80df1e3,0x4df99dbdb4d0df3c,0x5d37dfb8f557df34,0xf55854df0e0a54df,0xd0df3c3c8b00c80d,0xdf354dfdb99db3e4,0x766e44dfb54dfd44,0x554df647df050667,0x6b16b1a1f33f44df,0x121147df12b120e1,0xe6b26b6b127b1512,0x22a44df7b2120e10,0x2122e131336b16b1,0xe6b26b31b27b17b1,0x7b33213424133130,0x220e121216b12233,0xb44330e6b26b6b1b,0xb0e266b622b44df7,0x6b66b266b1b0e260,0xf60e2e54df661133,0x55347df563e5171d,0x56c66171df6171df,0xdf06021f7b6171df,0x264df1e5064df164,0x364df50056db3df6,0x70333b73b7078b05,0x3b5005874b7000e3,0x53b373b553578b3b,0x6b61b655a733733b,0x200242b2b4223223,0x1e26b66b266b0550,0x7bb73b707db02266,0x5077b033777b6737,0x64df0e7dbbbbb500,0xebb4bbbbb7bbfc6,0xb73b707db09987a7,0x5877b72e370e33,0xf964df377db3b3b5,0x8733732e3b373b77,0x7f7bbf4047df0043,0x4df6f64df3234337,0x3b1b1b3b9c3df1e6,0x24219c3df1418e3,0xe3b13b313b055020,0xdf3311074df11332,0xbeb892df4b0e3174,0x432233113ab1b1,0xab1abab055010014,0xb2374df114babab2,0x69b6055022274df4,0x6200280e64b226cb,0xe6cbcb6cb6866cb,0x69c61df65560e068,0x61df0e680e600633,0x366b74df66874dfc,0x74df7d0e6c61df63,0xd574dfc61df7d666,0xdf30b684df18c017,0xa33773ba3a77b574,0x74dfadb3b3b34b8b,0x3b7d33a633b3a5fe,0x84df5056215df51e,0xb8974df63184df64,0x366dba15df57b607,0x630e034b6cb60660,0xb6a6db6686db6006,0xa556a883863a6cbc,0x7f3b3b000e3aa93b,0xdf0e3b37d7dadb31,0x317f5005633a3a74,0xf806636617f65066,0x36650636db686890,0xbdb255df00605506,0x650915df7b6366d,0xf0563a84df355df0,0xdf774df4b87f455d,0x5df63c6060663574,0xe6dbdb600db0e681,0x3db63c3c6db6db81,0x7667ec6766dbdb36,0xc68b633075df0e67,0xec3b3b6b84df3e6e,0x7d4b0e6aa33ecec6,0xf1e6cb601e3cb1e6,0xa33a6cbcb6a6c84d,0xeb2263b63b605506,0x368333b620020e36,0x5b15b11e3633b3b6,0x385df1485df132e1,0x33865b5b33136161,0x76df1a5f2d76df68,0x436df0168202621f,0xb121126df1a92df1,0x7b02000e12b1ab16,0x114b2eab1284df01,0xb774df4b4b1673df,0x4396df22bf4b4b14,0x6b6753df1496df12,0x4b0e6055072273d6,0x9c63d3d62260e062,0xb24b4b0b1e68663d,0x6b6874df29eb021e,0x20e36076072273b6,0xdf333b3b633b6200,0x91df69b633636884,0x21c6055066eb2262,0xf66291df2260e06,0x9c60b4e6291df9c5,0x1df64c69c684df68,0x55066096df68b6d6,0x5560237df0651c66,0xdf7d6d61df6d61df,0xf80e67d6fb2e6d61,0xdfeb124eb27d784d,0x2b4b226cb69b6a74,0x66cb20020550862b,0x8c68662b62b60ecb,0xb6b74df32bf74df1,0x600e32b4b6963b63,0x360e3b6630b00606,0x4df0e60e360e32b3,0x668630b0010b0698,0xe36196df6963b63b,0x63b3b63055050050,0xf60e3662e363363b,0xd0df3c3c7d0df617,0x4df296df99344df7,0xf5005dbdb8a0dfc8,0x3e7d0df837df0017,0xfa84dfe74dfb84df,0x3dfdbc84dfdb184d,0x67d674df7d667d77,0x16820012066817f6,0xb1df687f31937df0,0xc55228c62b2beb69,0xf584df50f69b1df9,0x6b1669c0e633084d,0x121918c12b2e1ab1,0x3284df14b2eab915,0x16b19c4b974df4b3,0x910e31596df1213b,0xf1132e3b3917b121,0x1e3e84df3313ac3d,0x92df4b4b1c74df4b,0x6571df5e5571df6b,0x6571df58d66571df,0x3df655966f84df8b,0xb0500560090f5587,0x30787b73b83b808d,0xdb353b3b50053303,0x834b3b583b3b3558,0x2240b1b1ba55334b,0x5501001300303304,0x210b0b3e30e3b0b0,0x4df894df994df312,0xf61b6294df1e2b69,0xe2632b2b4224fb0d,0xfb0df05502002360,0x94df50f6fb0df9c6,0x69c62b62b6594df8,0xbfb0df69c394df1e,0x2b2b1221fb0df6b6,0xf955921928ca94df,0xfb0df9cfb0dffb0d,0x94df994df7dfb0df,0xc2b703df2ba94df7,0xdf7d194df7d7d9c9,0xc63b605509c9c494,0x5374b366367b3e,0xc6ec6b94df66ec65,0x68b4b6aa7b6ece,0x635db7595070030a,0xdf2c775a35df5ac7,0xb3a4df07a4df8e15,0x94df8b5036c94df3,0xb3bbc0e8bce94dfd,0x45df3bcbcc35df3,0xfbcdb3fb3b3b33bc,0xf392e3b3dbbc8a4d,0xdf30e03634bfd94d,0xf85065df508bcf94,0xdb065053db8145d,0xdf5db5445df765df,0x5500500536db545,0xb0db00500593c50e,0xdb0db050db08b0d,0x1e036db9603c6db0,0x431df50e050114df,0x50431df005850059,0x4df9900e431df1e0,0xdff94df00313dfe9,0xe080600500303574,0xdf10016913b65b61,0x632e033b00316595,0xb1bebbc1e0300e3b,0xb141feb46b6b44d1,0x1ebeb9d5dfdc5dfe,0xdfcceb0e7ebebaa1,0xdf0a4df0e4deb5c5,0xc94df5debaeba973,0x9b0e25d1eeb1a4df,0xb00e20e020021100,0x208b02a4df8b009,0xb44d61b61e07061e,0x616f66df100467,0x60e0eb4d4d2e064d,0x6df12c76df1eb1e0,0x706020876df71b7,0x100467b43b61b61e,0xe033b00316486df,0xdf9eb1e033603b63,0xf87b6df10f105886,0x4a4df620a4df2a6d,0xf10b2707dfd94dfa,0xb0521a4df9b8a6d,0xf90e2a293e2eb9b2,0xb8b0e9b20eeb9a6d,0xaa2ebeb2ebeb0e20,0x43b1b1b0be94df8b,0x3312b2b130b40beb,0x9e6dffb0b0e70b0b,0xb30beb0e3b0b0b3b,0xb929fb2e0b1e30,0x7b1df0b20beb0522,0xe00b000b11000b9,0xfb022ebfb007b1df,0xdf0e020fb06a4df0,0x4df3059c317dfa57,0x52a4df6a4df0e0f9,0x37df712b57df11e0,0xba0ba0b003b0b200,0xe33b3b0ba0ba0b0,0x3b63b61e033a1e3a,0x6082b2b6004b696,0x36300b3b0031e09d,0xba4df000b1e030,0x2022d57df00449b2,0xb006038b00eb0070,0x61100698b1df6000,0x3dc008b1df0e0600,0x1e53b2e50020060,0x31e3b500e501e50e,0x303b0e60a3b3ba1e,0x30660a413df8ba1e,0xdf2e50660033062e,0xe00e5117df55f31,0x3c8b8bdd927df3e5,0x1df3cf31dfdb66db,0x1df00f31df3c3cf3,0xb3a4df8b66db3cf3,0xb005a4df8b513df8,0x74df6db68a4dfdb8,0x14df00aa4df50056,0xdf10042249b21b22,0xeb1e070200212e57,0x1e02008b03008b00,0xf10019913b5b5b3b,0xe080dc00318cf57d,0xf4a4df3b003b3b31,0x21e031e0330b613d,0x10042244d61b61e0,0xfb000b5e012b2b,0x2244d61b6000b006,0x5060062e01221004,0xe06dc00eb64d1e0,0x4d1b1beb1e0eb006,0xa12e57df1004224,0xeb4d4d1e070eb0,0xe0eb00dc0e0a00dc,0x3553e51df63b65,0xe51df2e086165df6,0xe51df00fa4df0060,0x6ea4df7b60e51df6,0x61c57df104df0e0,0x620612bea4df07b2,0x32236b61b62eb12b,0x266b5e012b2b100,0x1df00200600226b0,0x1e0110022531df53,0xbeb22dc000e531df,0x2f63b62e020dc00e,0xf2e0355300767b72,0xf22f6622f1e06022,0x3b4df9660b4df022,0x2f22f67e06a73df6,0x1b4df69622f22f62,0xf6e03b4df64b4df6,0x2e22f9922fde022,0x13df92b4df1e022f,0x90dc24386df5e097,0xfb4df62436c76df1,0xdf00c4df4c4df129,0xdf612213412009b4,0xc92df0bb4df9ceb4,0xb6b931df21226df2,0xf5e0122100931df6,0xdfcb4dfab4dfdb4d,0x2bdc000e931dfbb4,0xdc2494e0dc0e02b,0x1b4df6420b4df]) b1h b1A b1C rfl (by decide+kernel)
def b2W:=[l7::a9d,l7::a9J,l7::b0::l5::a0S,l7::a6K,l7::b0::c9::0xcfcfcfcccfcfcfcc::zI,l7::a9g,l7::a9F,l7::b0::c9::a5K,l7::a9M,l7::a9O,a9C,l7::a7K,0xf0f0f0c0f0f0f0c::a5U,b0R,[d3,iV,b0,c9,u4,b6,d0],d3::iV::a6R,d3::iV::zM,d3::bB::zM,d3::a6B,d3::a77,a7u,d3::0x3000300033003300::a0R,d3::l6::i3::zK,d3::l6::a1c,d3::l6::b0::a0J,d3::l6::a6j,d3::l6::a3x,d3::l6::b0::G7,d3::jA::a0R,d3::dP::a6j,d3::dP::a0R,d3::cY::a0R,d3::i3::a6J,d3::i3::a50,d3::i3::a1k,d3::i3::a6q,d3::i3::a6R,d3::i3::a6j,d3::i3::a5Y,d3::a6C,d3::i3::a05,d3::dQ::a0R,d3::q4::a0R,d3::i5::a0R,a64,d3::a7s,d3::j2::a50,d3::a2k,d3::0x3f003f0033003300::a0R,d3::a79,d3::0x3f0f3f0f33003300::a0R,d3::a65,d3::b0::0xc000c000cc00cc00::zJ,d3::b0::l2::a1G,d3::b0J,d3::b0::l2::Q5,d3::b0::dC::a00,d3::b0::dC::zY,d3::b0::nR::zJ,d3::a8a,d3::b0::d6::a0J,d3::b0::d6::a1w,d3::b0::d6::a1O,d3::a8b,d3::b0::d6::J4,d3::b0::d6::a2x,d3::b0::d6::a1z,d3::b0::d6::a1p,d3::b0::a8E,d3::b0::d6::c9::a0p,d3::b0::d6::a1G,d3::a9A,d3::b0K,d3::a6Z,d3::b0::d6::D9,[d3,b0,d6,c9,b6,s8,c8],d3::a8R,d3::a60,d3::a8c,d3::b0::nV::zJ,d3::b0::z6::zJ,d3::b0::z6::sQ,d3::b0::bL::a1p,d3::b0::bL::zJ,d3::a6P,d3::a1n,d3::a8d,d3::b0::w5::a1p,d3::b0::w5::a00,d3::b0::w5::P8,d3::b0::hF::zJ,d3::b0::fS::zJ,d3::b0::cA::zJ,d3::a8O,d3::b0::l5::zJ,d3::a3y,d3::b0::c9::bM::sM,d3::b0::c9::oB::sM,d3::b0::c9::E1,d3::b0::c9::a0f,d3::b0::c9::jT::E9,d3::b0::c9::jT::sM,d3::a8e,d3::a6r,d3::b0::c9::jU::sM,d3::a8s,d3::b0::c9::w6::sM,d3::b0::c9::y5::zT,d3::b0L,d3::b0M,d3::b0::c9::g8::tE,d3::a8f,d3::b0::c9::u4::zY,[d3,b0,c9,u4,b6,d0,gD],d3::b0::c9::u4::vB,d3::b0::c9::hK::sM,a7w,d3::b0::c9::0xf0c0f0c0ffccffcc::sM,d3::b0::c9::dD::zT,d3::b0::c9::oO::qA,d3::a3W,[d3,b0,c9,b6,fV,d0,c8],d3::a73,b0U,d3::b0::c9::b6::yW,d3::a8g,[d3,b0,c9,b6,bO,d0,c8],d3::b0::c9::G6,d3::b0::c9::b6::o4::tE,[d3,b0,c9,b6,o4,h4,c8],d3::a8h,a8u,[d3,b0,c9,b6,oY,d0,c8],[d3,b0,c9,b6,0xfcccfcccffccffcc,d0,c8],d3::a7M,[d3,b0,c9,b6,eU,d0,c8],d3::b0::c9::Q4,d3::b0::c9::b6::h4::tY,d3::b0::c9::b6::s0::tY,[d3,b0,c9,b6,s0,d0,e3],[d3,b0,c9,b6,fY,d0,c8],[d3,b0,c9,b6,dX,d0,c8],[d3,b0,c9,b6,pC,d0,c8],[d3,b0,c9,b6,dY,d0,c8],d3::a8P,[d3,b0,c9,b6,d0,pF,c8],[d3,b0,c9,b6,d0,bF,c8],d3::a8i,[d3,b0,c9,b6,d0,0xff0f0000ff000000,l0,c8],[d3,b0,c9,b6,d0,pH,c8],d3::a7c,[d3,b0,c9,b6,d0,l0,s8,c8],[d3,b0,c9,b6,d0,l0,g7,c8],d3::a8j,d3::b0::c9::L7,d3::a8k,[d3,b0,c9,b6,d0,0xffc0ffc0ffccffcc,c8],[d3,b0,c9,b6,d0,pK,c8],[d3,b0,c9,b6,d0,pL,c8],[d3,b0,c9,b6,d0,s8,g7,c8],[d3,b0,c9,b6,d0,0xffcfffcfffccffcc,c8],d3::a74,[d3,b0,c9,b6,d0,aG,c8],d3::b0::c9::b6::Q7,d3::b0N,[d3,b0,c9,b6,d0,g7,c8,e3],[d3,b0,c9,b6,d0,eX,c8],d3::a1e,d3::a2L,[d3,b0,c9,b6,d0,gD],[d3,b0,c9,b6,l0,g7,c8],a6A,d3::b0::c9::fV::qA,a6s,a8p,d3::b0::y5::zY,bA::a58,a63,dO::a50,dO::a5Y,iT::a5U,t2::a5U,t2::a7g,a8w,t2::a7K,t2::a1Z,bB::aS::zM,bB::a7R,[bB,b0,c9,g8,oL,b6,d0],[bB,b0,c9,b6,d0,g7,d2],bB::a6M,fJ::a9c,fJ::a5U,iW::a5U,cN::a9e,cN::a5U,a6B,aS::a6W,aS::a6k,aS::a5Y,aS::a2L,mF::a54,v2::a54,v2::a4P,eM::a02,e2::r0::a0S,e2::o6::a0S,e2::i3::a1y,e2::i3::a0S,e2::j2::a0S,e2::j2::zX,e2::l4::zJ,e2::d6::a5W,e2::a7j,e2::a7Q,e2::a1F,e2::a6X,e2::a6L,e2::a56,e2::a5X,e2::a7k,e2::a6b,e2::a5W,e2::a51,e2::a1s,mJ::a0S,r0::a6p,r0::a6K,r0::a9f,r0::a5Z,r0::a6e,0x303030f0303030f0::a6K,0x3030ff303030ff30::a5U,0x30f000f030f000f0::a8Y,o6::i3::a6i,o6::a9p,o6::j2::a5U,o6::a8X,o6::a6p,o6::a9J,o6::a96,o6::a9i,o6::a9e,o6::a6e,t6::a97,t6::a6i,t6::a5U,t6::a6I,l6::i3::a3C,l6::0x3f0f3f0f00000000::a0R,l6::a6c,l6::a6a,l6::a5Z,l6::b0::a1g,l6::b0::a1A,l6::b0::a21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5c:LevelN true b1e 7 b2W:=levelStep_fast (nl:=1447) (nx:=b1E) (decHints b1k 8482 [0x66b4dfcd12243224,0x2b4df0dc9c07b4df,0xdf99bb4df9ca1221,0xdc09642243224d92,0x1b1b731df09b4df0,0x122b1004294731df,0x99dc000e731df5e0,0xe02b2b0dc9b4df0,0x9c02b3294264e0dc,0xdc003003b4df60dc,0xc4df403df116f0e0,0xc4df3260734df005,0x4b4df2b02b8b4df1,0x4224cd61b691221,0xc009c6cd5e032230,0x62b14e060e02b2bd,0xf0b2bba1df030013,0xe02b00e2bfb6ba1d,0x32236b61b0e60b61,0x266b5e032b2b300,0x2e060e02b2b226b0,0xcdbfcdb1e7db3c77,0x5737007db3b3b3cf,0x50050fc7b033db0e,0xdbcbfddb992e3cdb,0x1e0cbcb80800e8db,0x4b8cb8cba8cbcb88,0xdb8a00a5584b884b,0x50552e050e0fddb0,0xb0f01dfdb0dbfd05,0xf2e580db00e54b08,0xb4b0e50e05e5f01d,0xf0ccbf01dfa4b8b8,0xfcbcbf01df8af01d,0x4b4b8a4b8ba8f01d,0x8b4b3e3b3e58aa88,0x85c1dfdb83534b8b,0x3b1e51e31e53b2e5,0x3381e3b833b1e31e,0x501e384b4b80e38b,0xb050db08b0db0db0,0x3b3b3c0fd2e0db0d,0x51e0355377b7b7db,0x50050e3cdb1e050,0xdf75d4df7bbbb005,0xdf0e7c34df7cc0c5,0xb7bb05f4b5df83d4,0x7a7a0e70ebb8bb73,0xf771e4dfdd4df778,0xe7877a1d4df2d4d,0xfcc84d4dfa8fc4df,0x5dfcc4dfbbbba34d,0xdf81e7cc6d4df779,0x8d4df8cc2e4dfbd4,0x3fcc1d5dfcd4dfcc,0xcbba7bbbb79d4df3,0x4dfec4df8cbbb8a0,0xbbc32dfd32dfbbdc,0xdf7874b7a7ad4df7,0xa7d4df80d4df7ed4,0xdfafd4dfa8b73dfa,0x9204df80e4df8c94,0x8cb83b8991e8db98,0x5580e0858835537b,0xe7b8aa98bcba7b4b,0x9bf5df997b7b6c90,0x7b2c7b7b0e07b9,0xf7b7b7e4df6c7b7b,0x98b6c6c90e7b8e4d,0xbb8991e7bb9898b9,0xba7b0e789a878078,0x9ec97b77a1e798bb,0xcec94b00771e9779,0x807b7b4b94b998be,0x3b99a7b6c9a9acac,0xc6c0ea33aa33aa3a,0xbaa90ea7ba98b7b6,0xb0e89988cb97b9a7,0xb8aa98b7b4bcba07,0x58955cb980907b97,0x3663087b0cb83b85,0x557795cba5000e5,0xdb7b913df7ac0db8,0x997b7b97b6c98090,0x36737b7b6c7b3b7b,0xb6c500577b0e07b8,0xb644df7b98b6c6c7,0x9a0707b9813df0e7,0x3666ca3ba99a7b6c,0xa7b6c50057338366,0xdbaa7b9aa6698b6c,0xf855df106df7b21f,0xdfac086df7ba715d,0xdf365df206df0906,0x77b500d4df6c8025,0xfe90dfe90df2c2c9,0x1f4df77d34df506d,0x6df2cee4dfde4df,0x25df2ce90df0e2c6,0xf925df2c2c525df8,0xfe90df772c2ca25d,0xdf2c1ee90dffc4d,0x2c0e0fe4df7b7be9,0x90f4dfc73dfce4df,0x3a06dffb90fdb2c9,0x8e35dfbc335655df,0x5b06df0db50ce4df,0x4df8245df85755df,0x65dfd06df0db50de,0xf735df5db5f25df8,0x6df507b2f4df1f4d,0xaa65df36e06df618,0xe05007b4f4dfa565,0xf05090902d08d050,0x2d500b06df0d06d,0xee4df00e2d01e560,0xdf1e050314df0079,0xf00331df50050331,0xf05035df81e5955d,0x7990f4df900e331d,0x57b0e051e05f4df0,0x6df7b07b0e06c1e0,0x3006c7b3b7b0e021,0xc65df565df7b8367,0xc7b1e0d25df87b7b,0xb8f4df7bdb08b0e6,0xb0e06c2e077b1e07,0x7b3b7b00d16df007,0x7b665df83553006c,0x608b6c6c7b6c1e08,0x2e08b2e07b9f4df6,0xc7b3b7b007b2e06c,0x77b0e57b83663006,0x8b0e6c7b7b6c1e0,0x7b7b744df7baf4df,0xbf7b7bdf4dfcf4df,0x7b006d0dfae07b5,0xf4df7b6c7b6c7b7e,0xf005df7bbf4df7bf,0xdf4dfcf4df7b205d,0xf6c6d0df6d0df1e0,0x6d0df6c6d0df6d0d,0x6d0df06c6d0df6c,0x73df105dfef4df1e,0xdff46df5e0774dfd,0xdf7b05df7bbbb444,0xf0e7e34df760f556,0x7d05dfbbbb8905d,0xdf7bb78a05df2c7,0xbabb771d4df7bbab,0x877a87a7a0e7bb8b,0x656dfac686dfa877,0xc70e3f056dff34df,0xd05df52d4df8d892,0x60f3e58a05df2c77,0xdfab0dfbbbbab0df,0x5df80e578b8b7ab0,0xe5ab0df2e5860fc0,0xcbbab0dfa78b8b7b,0xbbbab0df8aab0df0,0x74b7a78b78ab0dfc,0x8977cb980908aa88,0x663087b0cb83b899,0x9cbcba94b5005773,0xb373b3b80db077aa,0x3b83b8e9fa76df8d,0x3b3b50053e3787b7,0x8833770e34b0e3b3,0xb3b0e91e87b7bdb9,0x8355307b7b0db3,0x993c3cdb93c50057,0x7b0db0db05099db,0xb3b91e0db0db0509,0x89db835531e0db3,0xf7dbbbbb053cdb1e,0x3b73b7acdb77907d,0x8bbabb773e4df7bb,0xe075873553770ebb,0xfa86df7b897a5570,0xdf00350f9f8b315d,0xb0b4df3af4df7415,0x3b3990e77b37b3b3,0x7b3733b3b7b3b7b7,0xb7a733934b3115df,0x777b6db6a5670e7,0xc63c6db3b3b69607,0x964b77aa69373793,0x71e5707b0bbbb0e6,0x5bb5bbbb8b778b3b,0x3874b7370e0735,0xb0bbbb5574b77673,0xdf4b815df7767707,0xebb77bb3b7c5f296,0xb3377075df673772,0x5df80e7675005377,0xdf3e7bbbb7c4b791,0xebb0e72c2c4bc15,0x79770e070ebb4b,0xb2c0e74b77625df7,0x96df7ac799e73df4,0xfb35df05d4df3c8f,0xc1a6df0db8acb05d,0xcb87b8b0fc6d4df6,0x6df8840f840f88cb,0xb7d4df8cb880af4a,0x884b80ecbacb8cb4,0x87b0e866886d55df,0xdf4baa425dfa4b0e,0xfa88125df98a8ce4,0x8ac08080cbcbd94d,0xdf8cb88ac5a6df0e,0x80ecbacb8cb4b8d4,0x87b80086680e084b,0xf98a8de4df4baa0e,0xdf3cc2f0db88225d,0x7df892c5050059d4,0xe4df73ad4df3b680,0xbcc3df84ba778b95,0x5df09bd4df3c80d,0xf8b6dfdb0db06bfc,0x750cd4df3cac5a6d,0x4df7ee4dff05df00,0xf3b6df0a07df898f,0xdf201dfac1b6dfe5,0xe4df75d05df07dd4,0xdf0b07df89892c7f,0x5df50ed4df6c4b6,0x6df0c07df87b92ce,0x750fd4df3bac75b,0xdf899f4df7015df0,0x50df43f0d07dfe14,0x4dfd8f8b500e4dfd,0xb82b4dfacf4df70f,0xe07df7b35df0bbb,0x6b6df8f15df0e707,0xf7bb201df7bb783f,0xebb8bbabb771e4d,0xa5d05df787a7a0e7,0xc89a8fe4df0e7877,0xdf0ac0f96df049fa,0xfac8b6df1e8ac1a6,0x9f2e4df3d4df0e49,0x15df9966fc6bf5e4,0x4df725df905df00f,0x1f4dfc15df7b7b84,0x70e97b1e7bb0e9a8,0x798b7b4bbbbb7b0e,0xbaa80e7405df7b0e,0x990a6df90d0df997,0xf0d0df99c7f1e988,0xe0d0df90d0df4d4d,0xdf959d8f90d0df90,0xe9944df998b55a05,0x94df9df4df97b7b2,0xc0c889ad15df9ae,0x25df77aaf77dfadb,0xa3ba3bf3fcc6dfa7,0xa37370e0ca0e0c0e,0x25dfaa771ea6e4df,0xdfadc3dfaa8b0ea4,0x788cbcba92c2cec3,0xb8cba8804f1d6df7,0x5df4b0e80ecb4bc,0xbbbb2c4b77aa885,0x8b778b3b71e5708b,0x76355bb5bb4bbbbb,0xb78b0e5007580073,0x80db0cbcb1e57574,0xb3b85589f25df855,0x7cb58cbcb8cba8c,0x80e50080e5366370,0x35df5858aa884b7b,0xf2d9cb141df90e50,0xb7b989e25df8141d,0xb7b4b8cbcb86e597,0x1df0ccb141dfa4b7,0x87b85141df1e5a14,0xe5035df55a8a84b,0xacdb0db5e5a4b7ba,0xdbd13df705df07b0,0x70907df7db0bbbb7,0x3b7ac2e6df2e7db7,0x770ebb4b0ebb77bb,0x5570e07580073763,0x92f4df774b7335df,0xa0fdb770db03b3b9,0x3b3b71af5e6df377,0x73e32e3b373b3b77,0xa74b71e35005874b,0x3e3b3f4df7535df7,0xa0fdba3737a0fdb7,0xafa0f0f6dfdba0fa,0xa33b1e373b3b7db2,0x74b71e33e3ba1e3b,0x5e3605df7435df7a,0xbbbb304dfa635dfa,0x35df0e70707b77b0,0xb3b7c12dfaf6dfa8,0x3763770ebbabb77b,0x4df77a7650058337,0x5df9595990dbaa4f,0x97a5656f07df97c1,0x9550e0017df50bb0,0x305df05590e00ebb,0x93b71e072e0bb005,0x77b537630e00ebb7,0x5700bb0e0871e05,0x79793b70070e071e,0x879737630e00ebb,0x3b070e09797072e,0xb373b73b3b70034e,0x1e087971e30e03b3,0xe07b700bb0e0a733,0xebb97793b70074,0x7761e0879735530e,0xe0217df700bb0e09,0xbb7997793b71e076,0x2e0855737630e00e,0xf071e09797979707,0xdf00d01df2e05f4d,0xdf79979e072e0ff6,0xfd01dfbbd01dfd01,0xf04becbb4bbbd01d,0x979797971e0d01d,0xdf935df4b5f4df2e,0x34e03b6e04bf73,0xb3b33b7b7b3b3b7b,0x87b1e300aa330e03,0xdf853df7b7bc25df,0xb0082e06c4e08953,0xe08b6c6c3b7b7b4,0x557b36630087b87b,0x93b3b4b2e0577b7b,0x3b9937b908097b7b,0xb33b7b7b3b3b7b7b,0x7b325dfa7b3e30e3,0xe37b97b9aa23df7b,0xd3df3d3df7b677b1,0x7b06c94b3500585,0x3b7b7b6c7b6c1e59,0xbb44df7b55956c6c,0x8007366355b23df7,0xcb87bfcdb0db5005,0x88780907df8db0cb,0xcb4bac407df0e8db,0x70ecb8cba8cb3b8,0x588366387baa07,0x3870db03b3b89a85,0x83b3be7f507df8db,0x7b70e3b83b383b3b,0xe350053e387b3367,0xdb7dbbbbb3c898b0,0xcdbac8acdb82e7ac,0xcdb3bdb3b0e3cdba,0x83553dbdb07072e3,0xb0666c0e95005800,0xb7b4b7b4b9988707,0xb881e698b6c6c3b7,0x95005377b3366397,0x50507090db0bb09,0xb3b93b3c1e04b0db,0xdf98355353e053cd,0x5707b06c91e08863,0x6c7b6c55117df595,0x6655956c6c3b7b7b,0x7b8300355c23df7b,0xfc35df30038a63df,0xdfa65a07db59874d,0x4df00350517df7a0,0xfba14df8ea4df3ac,0xc4df50ef4df4b15f,0x3b3b3b4df3f94dfb,0x17df883341df4bdb,0x7334e3b33b3b3af7,0xf3a4b425dfa4b0e3,0xb4b8b8b0e363e64d,0xcbc0d3df4bfc3df4,0x7df0e8db3fb3b3bb,0xe3ba3b83b314f81,0x39c4dfa363a4b4b8,0x730eabca404df81e,0x3df868b9d64df568,0x8080067df80db01d,0xbcb8cba8cbcb81e0,0xa8a84b884b980c,0x66a6db61e08a508,0x6a0c0c6a6a6db606,0xcbcb0066aa6a3638,0x8558445df5580db0,0xb7cb5cb8cba8cb3b,0x35530034b8a4b877,0x3e3b558566335008,0xe1fdba3737e1fdb7,0xafe1f527dfdbe1fa,0xa33b1e373b3b7db4,0x74b71e33e3ba1e3b,0x5e36f4df7d45df7a,0xbdb9504dfae45dfa,0xb3b93b4b0e94b3e7,0x55399807b093c3cd,0x58a0df500507903,0xe373b3b77e038e05,0x1e03b0a3b3ba33b1,0xae01e31e0a7971e3,0x1e31e3b7e033e03b,0x31e03b0a3b3ba33b,0x23df36f9d15dfa1e,0xd2e032e01e31e0a1,0x66ddbb66dd3e070d,0xb003535976708b3b,0x3df681e06183df64,0xa6a5e0600c2e065b,0x6800a767a600ca66,0x77b4f6a2e0533500,0x6b4f6637df665050,0xb4fb4f3b66b4fbb6,0x77aa37374e4df767,0x6283df66f35df4b6,0xdf66366ecf6f45df,0xdf6500535d3df3d3,0xf0e50500e5055861,0xf53b66861df6861d,0xf6557b7678b6861d,0xcb5005300355383d,0x7fd37df80db077cb,0xb0ecb88cb3b8cbaf,0x70e636377837b3a4,0xdf5050660c650057,0xa60c0ca66a6a6247,0x57338a66866a363,0x500e5055071df650,0x71df55347df5650,0x71df53b66071df6,0xe4df525df03037b6,0x3df6855483df6557,0x1df5955df50056eb,0xd3df64b73aa3a634,0xe66c662d3df68b93,0xc6c7b692e6847df1,0xe67b98bcb666c66,0x2d3df690e64b60ea,0xbcb69698b95d3df6,0xdf680809d8db088c,0xcba08f947df86c55,0xcbcb8cbcb88cb3b8,0x68736384b7b83737,0x85580e085668ba6a,0xf2d6cb701df68b89,0x5df6886967b6701d,0x968044df6b47dfb5,0x7b7b4b918f6d47df,0xa701df66701dfa4b,0xf99701df8b8cbcb8,0x84b7b8a66a8b701d,0x6a68ba6a687b97b9,0x44df8b8e55df988b,0xe907b03897b3b3b1,0x3b7b7b3b3b33b7b0,0xb92e387b87b1e30e,0x5677b7bd55df87,0x4b907b08897b6c95,0xb7b4b6c6c4b7b0e9,0x87b87b88aa98b3b7,0x5077b7b007b7363,0x650605750770c650,0xc0ca66a6a6f47df6,0x66a6686773730e70,0x3b50056363d55df8,0x7b55907b03597b3b,0x3b53b7b7b3b3b33b,0x74df3303055aa1e3,0xf6500581c3df7b8a,0xe50500e5055581d,0x53b66581df6581df,0xb559625df3030779,0x500563c3df685564,0x7b335df725df08db,0x54b4d3dfc55df636,0xe05050cb1e0db6db,0x5a00590cbcb5cba0,0xcb005834df051e0,0x8cba1e081e058008,0x877b70cbcb88cb3b,0x5e0303b6e0a86363,0x703b3b883b3b83b3,0xe070cb8e03e3877b,0x8bcb88cb3b8cba3,0x6e063630077857b5,0xa5e0957df80080cb,0x570cbcb88cb3b8cb,0x4e0a863630087b57,0x9d80080cb081e08,0xcbcb88cb3b8cba5e,0x6653534b8877b70,0xc3e070ec081e086e,0xb3b8b3b4bec4bece,0x63634b0857b57708,0x3ba3b35e0303b6e0,0xe3a77b703ba3b3ba,0xdb077ecec5e0303,0xc4becec5af557df8,0x7a7ecec3bec3b4be,0x636366a837b34b3a,0x52e0db0db500577,0xdb0504b08b0db0db,0xb3b1e3cdb1e05080,0x53537b77b7053bd,0xdf55eb0dfeb0df7e,0xf5580db0145df765,0x53beb0df3b2eeb0d,0x7223dfe15dfeb0df,0xf7b77b235df135df,0x66045dfbe4dfae4d,0xdf030045df3b74df,0x4b4b030031e504b4,0x6dba0a6707b0fc7b,0xadb37b3b3b30563,0x3b3922df267dfa07,0xa7b3b3ba3b3ba3ba,0xa933a3e3a1e3a767,0x5df95502f02f5005,0x55db0db0245df986,0xb02f6c02f6c0e02f,0xf025df02f53b02f3,0x7bf8f7ba25df925d,0xdf070925df78e4df,0xdfa65dfe35df0005,0x63745df3974df083,0x4e5394df294df63,0xa07b0adb373b3b50,0x3ba3b3c22df967df,0xe3877b0e73b3ba3b,0xb09977992d950055,0x3b93b4b2d2d0e907,0x776363807b07792d,0x7b05597b6c95005,0xb7b4b6c6c4b7b559,0x63631e588aa953b7,0x55ec9500559707b0,0x3b4becec55909099,0x7b090974b7953b9,0xaa5002e563635998,0x7b97b7bdb9376363,0x8b3b7b7b6c6cdb99,0x57bfc53531e7b9,0xe50500e50550c65,0x8a7676a0c5a66a6a,0x3b50055a30301e56,0xb355a0db0adb353b,0xdfa3b5a3b3baa3b3,0x3030a0e3a77b7523,0xdbdb5000e51e3a30,0xad67df600a65050,0x5df935dfe22df60,0x50666c6500305631,0x6615df66c66c6950,0x64b60ea98b3b63b6,0x55d3df63d3df0e,0x7e073e0201df2e05,0xdf0cbb201dfa7997,0x201df08cbbb8a201,0xa83e08797a7971e0,0x3b7e033e03bae08a,0xb083b3b833b1e31e,0x4b9125df81e31e03,0xfce01e31e08623df,0x67df0083e0961d,0xcb961dfa4b994b6e,0xf08cbcb8a961df0c,0x5df8a4b9a1e0961d,0xa81e08723df4b922,0x60a1e6dbdb67e08a,0xf3c3c63c6db6db60,0x300e63db36835d,0x902f2d96c02f9003,0xf9965df90e597b7b,0xf6c7b7b6c3e5945d,0xf6c02f02f6c02f02,0x502f1e56c02f6c02,0xdf7ba44df7b715df,0xf7bf8f7ba25df025,0x45df645df1e5205d,0x194df803dfb65df8,0x99706fe05e5494df,0xcbb4b8b8b66dd8b7,0x79797671e08b04be,0x4f65e068b64b1e09,0xd35df7b4fb4f6bbb,0xdfe65df656650e76,0x75df6345df4b6575,0x55dff22df6677df2,0xf66b4fb4f7bbbb70,0xfb4f4becbb4bbbb4,0xf767bbb4fb4fbbb4,0xf4b74bb25df74e4d,0x7f4df7375df79e4d,0x3df6d3df6f35df4b,0xb6e52df6d65df67d,0xe3b604df4b475df4,0xa9dba37b397b7b93,0x3b9032df9b77df99,0xb3ba33b1e33b7b7b,0xb325dfa1e33e3ba3,0x97b9a9d3df8d3df7,0xa9a1e3c74df2e37b,0xdb6060667b6db68b,0x98b66c6db3b7b696,0xdb66aa300303637b,0x67df1e03b3b0e696,0x3b0e05003203df1,0x3200775df503b0,0x50e0f14df00a003,0x22464df3e3b23f0e,0xf975dfa3300675df,0xb875df00e50a103d,0xb0a3b3ba1e33b223,0x2d23df2a1e300e53,0x550300e301e30520,0x27750a05a508b9b0,0xaa75dfa9b3ba3ba2,0x236632a9b29ba2eb,0xe2a22a1e20e0a0e,0xa685050333b622aa,0x360e3262a3b0ba66,0x49b1b1b0b2002336,0x300312213003422,0x228b9b9b20b9b055,0xb1ba0e20b7c4df8b,0x28e31313341145b1,0x5b135b5b30550200,0x31e1311380e5b15b,0xb3a85df310e310e,0x5df19c4df8338833,0x2df86181704df178,0xb3ba66a61e3133f9,0x60e313a161363b63,0x3ba5ba650f2e6a6a,0x85dfa1e31a185df1,0x3b5b16886285dfa5,0x5b3b3b5b3b3b1e31,0x85df11e363b883b6,0x867e36181085df16,0xe3110a2df686c1df,0x180e5ba2b2ba2b11,0x2b82ba2ba2b1333e,0x33e15ba5ba0b82b8,0x5e11e80ba985dfa3,0x802fe11e85b83e5b,0xe5b6af2e81a2df2e,0x1e85b81e11e31e13,0x135b1e35e13e31e1,0x801e31e11e315b1e,0x31e11e5b00bc1e,0xc2e83385b3310013,0x1e12e5b15b386afb,0xe8088ccbcb1e11e3,0xb28cb81ecb8cb9b2,0x6afbc80e5884b824,0x5b5b0e80e1c880b8,0xb10b8a20b210b30b,0xe31e185ba5b5ba5,0xe11e5b85581e3131,0xc1e8033100130031,0x33e183e5b15b3008,0x2df0e5881e186e31,0xffb30530306af833,0x342243b1b1b0bb5,0xb030300e3100130,0xe3b0b0b3b000b0e5,0x60b0b3e30bc85df0,0x113ab1b1beb60b0b,0x3010331100130033,0xbabebab1abab0550,0x4b11ac4df4b114ba,0x2df1e85df13010eb,0x341145b1b1b5b3a,0x5503010331300330,0xdf1e181e5b15b5b0,0x8118bc4df889cf85,0xdb0df3c2a2df89c8,0x564dfdb0dfdb3cdb,0x414df003e5db8b8b,0xb8bdd50fd0e055db,0xdf3c3cdb0dfdb3c8,0xcdb0dfdb0dfdbdb0,0x553cdb0dfdb0df3,0xc44df8bdb5db0df0,0x8bf23df8b095df8b,0x95dfdb550295df05,0x395df05d74dfdb1,0x4b2e0890051e00e5,0x66300ab5b5b90e05,0xbab02e1695df1913,0xb611e00e10abab1a,0x6313b69606033163,0xe31330e3b15b663b,0x91bd3df162e13110,0x86060160e3686600,0xe15b5ba66a5b1636,0xa1411df331310e33,0xe1ae033e082e0600,0x5b015b1e135b1e31,0x3e31e03e11e31e0,0x1bda0df1ba41ba5e,0x5dfa1aa11b1b441b,0x5dfbba0e7aaeba2d,0xe1bbb1e1ba1b1b3c,0xb4a2dfbb1ea5baa1,0xb8c5dfa41b1b41be,0x115b5b29f5beb1ae,0xfbbeb0e7ebeb1b1b,0xb1bf5feb0e1b2c5d,0xeb583df5b3e1bbb1,0xec4dfbbeb0ca95df,0xebebbbbbebeb1e5b,0x2e1bf5f1b5a2dfbb,0xf5b5b0ceb995dfeb,0xebbbbbeb0e5bb95d,0xe5b0cfe1b895dfbb,0xc4df2ebb5b683df1,0xebb71b1b1e71e5bd,0xbb85b5b8bba34df1,0xb71b1b7bb832df1e,0x1b73e1b81b1b81e1,0xb81b71b7871b71b7,0xe95df0c8783df0e5,0xb41e1b5b85b84d0c,0xba9ba1e10e4a71e1,0x144a41c5df7a2e7e,0x41e1b9b7a7a16b44,0x14e4a471e1b10e1b,0xba3d5dfa192f1a0e,0xe4a4fb5df7a2e7e,0xa71a0e1f95df0e41,0xe1b6a2df710a5df,0xb8b5df4eb71e1b14,0xeb74411ab5df1ebe,0x4a5dfeb414f95df4,0x7883df13a5df72e4,0xe1beb711eb1fc4df,0x9c5dfa46b70e1b42,0x41e1ad5df16b1a6b,0x46b4eb5df76b2e74,0xf7983df170e46b41,0x1b11e1beb7110d4d,0x1aebac5dfa1e473e,0x5df7eb2e7442e1eb,0xa5dfaa83df13e4bb,0xdfeb112d4df7ebae,0xa2df7eb2e71e1fa5,0xb1e11e1b1e43e1b7,0xa5dfa1e41e71b711,0xe70e1fa5df11aebd,0x83df1e1be4ca5df2,0x1b71e11d4df2e71b,0x11b1e11e1b1e41e7,0x7c34df1e71e43e1b,0x5dfce477af1e71e1,0xb5dfa1c83df1e13a,0x3b0e12b5df11eba1,0x4d5df4ea5df6d5df,0x1b5dfee0df0b5df4,0x24df16b5df5a5df4,0xe183e5b115b05f72,0xfa5dfeb0e10a5df0,0xdf2b5df80e19b9b1,0x8a5df0e1eb1e19b5,0xf8aaeb6b5df9a5df,0x8a2df8eb88114d4d,0x471e1b11b1b6b41b,0xe4142a5df1a5df4a,0x3df1cd3df11a7a13,0x2df719b5dfebebdd,0x83e5ba1e5ba5e19a,0x9e192f00fe11e85b,0xf3e80a4dfa4c5dfa,0xc1baaa2df3e87d4d,0xea46b40e0ceb1b0,0xfcca0e7aaeba1aa1,0xebeb1eaeb0eaa75d,0x1a71a0e15e476e1b,0xba4d5dfa192f1a1e,0xa2df7c34df7a2e7e,0x4a4a0e474e1b41bb,0x1ad4df7f83df1441,0xb6beb1ed3df16b1e,0xb1b5b1ba9b2e76b9,0xa80e1a0e141480e5,0x78eba5d5dfa92fa1,0xeb3e476e1b26f887,0x393df1eb3e44a5df,0xa4d5dfaeba6d5dfa,0x2e7445e1dd4df7eb,0xaf7eb2e7fa2df7eb,0xf16b46b0e474e1b7,0xed4df7eba6ba493d,0xa95df1e7eb7443e1,0xb32f1bd95dff32df,0xb5df4ee0dfe95df1,0xa5df6a5df6b46b4d,0xbaeba593df4c5df7,0x5dffd4dfee0df0ee,0xdf1bc5df1804df8d,0xdf424df324df15d5,0xfee0dfee0dfaa524,0xee0dfccee0dfda2d,0x5b15b33fcc97f0e7,0x141e185b1b5b1b0e,0xf1ba5dfaa5df1414,0xfa1a4df8d5df693d,0xe4df86b4dfa5d5d,0xdf881181eb1eb0e1,0x1e487780b2df8ea2,0xe71b73e1b1e11e1b,0xf1e11e44a5dfae41,0xe7eba7d5dfa1793d,0x42df2e75e11e4df2,0xb73e1b1e11e31e45,0x5e1be39e41e31e71,0xb00a1e701b2df2e7,0x1b900a1e10e461e1,0x4640e1b11b497a77,0xe421b21b27b4414,0x40022772020021e1,0x79772e4671b1b21b,0x24e4df34674470e2,0x67df9db0e93c93c9,0xe590e095507df92,0x93c98b93c5590e07,0x99e74dfdb1e9db1e,0x21b2997b97b7998b,0x72090021e10e421b,0x442470e1b2400227,0x491e1b977a772441,0x91e7020021e10e,0x977113e49471e1b4,0x1100b1b1ba790e7,0x550300313313003,0xba5ba2211aa4b992,0x82a0b23e121a11a5,0x1e5b1dd6df8a0e58,0x6df0b8a81e1a0e18,0xf5df406df70b1214,0xf95df6e5df7e5df0,0x46df31fd5df0e5df,0xe5df3ee5df054233,0x20466df3ae5df71c,0xf456df52a956df24,0xe5df8e5df713fe5d,0x2aa46df22b2df714,0xe5771e14e4a41e1b,0xe5df1b1b356df7a0,0xb43e5df714e5dfa5,0xa771144a471b1b11,0xe4a41e1b00a1e707,0x7a1e71beb00a1e14,0x44a40e1b11b48af7,0xa2291211fd5df441,0x5df14e5df0a5df98,0x3200243b2dfa1e,0xdf7eb340e5df4072,0x305eb00348af74b2,0x5df40520032011eb,0x41e1b88f7b4df32e,0x1e70eb0021e14e4a,0x44a471e1b11b400a,0xa77eba110e5df441,0x1a5df6b21742df77,0x143f5df7b27f5df2,0xf110e421b1bfd3df,0xf41b4422c1f1fd3d,0xf4144a71e1b12a5d,0x5df72e49f5df8f5d,0xf715f5df7a77a14f,0x434433241e1b6b2d,0x5502002321213134,0xe42471b1b21b1240,0x5e4df777c1244212,0x23244331b1b22127,0xc440e6b26b6b26b3,0x127b6e4df7b7b7c7,0x2e27b22126f5df,0xf5dfab2002c0b0e1,0xb4b90bab220e122c,0xb8cb83b808902194,0x78cb99000e836637,0xaa98bcba7b4b9988,0x2bcb83b87b987b88,0xb00808908836632b,0x92b8aa9cbcb994b0,0xca3ba99870b0b2b,0xa905005aa36639a,0x99a91ea0c998b90c,0xf0e9dd93c0e987aa,0x95005c2f9db9247d,0x4df99dd98b9dd900,0x5df1e9033df0e9d4,0x441e199878b0e9bf,0xef5df11444b3eaba,0xb122119e4df4b1ea,0xb222c2e27b2df4b4,0x220b0b220e6b21e6,0x12b2b7b7e4df7b7b,0xe2cf5df064df7b4,0xb9929ab1b1b441e1,0x2211994b92211444,0x90e299]) b1h b1A b1C rfl (by decide+kernel)
def b2X:=[l6::b0::a2C,0x3300f3f03300f3f0::a5U,bY::b0::a1H,a8A,0x3330fff03330fff0::a5U,i3::i5::a3C,i3::l4::a1k,i3::a6p,i3::a3q,i3::a7l,i3::a7F,i3::b0::d6::C7,i3::b0::d6::a1T,i3::b0::d6::A4,i3::b0::d6::zZ,i3::a57,i3::a8J,i3::b0::l5::zZ,i3::b0::l5::sZ,i3::b0b,i3::a9K,i3::b0::c9::o7::zZ,i3::a9f,i3::a9w,i3::a6c,[i3,b0,c9,b6,d0,aH,d2],a6C,i3::a6e,i3::a6M,i3::a3r,dQ::a5Z,jB::a6M,q4::a9Y,q4::a6i,q4::a9g,q4::b0c,q4::a9b,q4::a59,i5::b0::l2::a0Z,i5::b0::l2::zI,i5::b0::aY::a0Z,i5::b0::aY::zI,i5::b0::d6::a0Z,i5::a6i,i5::a7E,a7x,i5::a6K,i5::a9F,i5::a9b,i5::b0::g8::a0Z,i5::a8I,i5::b0::a2e,i5::b0::b6::aD::zR,i5::b0::a2Y,i5::b0::a5K,i5::b0::a2C,i5::b0::a0X,a6h,i5::b0::b6::i6::sT,a7B,fM::a9b,fM::b0::a0X,fM::a0W,0x333333ff00000000::a3y,mM::a04,jC::a5Y,0x333f333f00000000::a5Y,cZ::a0T,cZ::a0W,mN::a5U,gT::a57,z2::a5U,j2::l4::zM,j2::a6p,j2::b0::d6::a0q,[j2,b0,d6,c9,b6,cG,d0,d2],j2::b0::d6::a08,j2::a7F,[j2,b0,d6,b6,h4,d0,d2],j2::a9w,[j2,b0,c9,b6,q2,d0,d2],[j2,b0,c9,b6,d0,g7,d2],j2::a6e,gU::a5U,w0::a9d,w0::a9c,b0p,l4::a9A,l4::a8R,l4::a60,l4::b0::a0J,l4::a6y,l4::a7M,l4::a6k,l4::a5Y,l4::a1e,y8::a5U,y8::a1Z,y8::a6I,a61,aJ::a9c,aJ::a6I,jD::a5U,jE::a5U,jF::a7l,jG::a5U,a65,dA::a9e,dA::a5U,bJ::a6k,bJ::a5Y,fQ::a0S,jL::a5X,jL::a0S,0xaaaa22aaaaaa22aa::a0S,0xaaaa2a2aaaaa2a2a::a0S,jN::a0S,0xaaaaaa88aaaaaa88::a0S,b0::l2::0xc0c0ffff00000000::zJ,b0::l2::0xc0c0ffffc0c0c0c0::zJ,b0::l2::a1P,b0::l2::a1Q,b0::l2::a1o,b0::l2::a6t,b0::l2::a6G,b0::l2::a1R,b0::l2::a6u,b0::l2::a0U,b0::l2::a7d,b0::l2::a6v,b0::l2::a1B,b0::l2::c9::a5L,b0::l2::a3Q,b0::l2::a87,b0::dC::a1O,b0::dC::a0U,b0::aY::a51,b0::hB::a2Z,b0::nS::a6t,b0::x8::a5W,b0::x8::a0Y,b0::x8::a09,b0::cR::a1b,b0::cR::a51,b0::cR::a2b,b0::jP::a0S,b0::nT::a5W,b0::d6::a5n,b0::d6::a5o,b0::d6::y2::a0V,b0::d6::l5::A5,b0::d6::a1P,b0::d6::c9::Q9,b0::d6::a5p,b0::d6::a1w,b0::d6::a2c,b0::d6::a8G,b0::d6::c9::eQ::sO,b0::d6::c9::o7::A5,b0::d6::c9::L4,b0::d6::a1Q,b0::d6::a1o,b0::d6::a6t,b0::d6::a6G,b0::d6::c9::b6::a0r,b0::d6::c9::b6::q2::sT,b0::d6::a8H,b0::d6::a1R,b0::d6::a6u,b0::d6::a1l,b0::d6::a6H,b0::d6::a1j,b0::a8E,[b0,d6,c9,b6,d0,c8,kM,d2],[b0,d6,c9,b6,d0,c8,gE,d2],b0::d6::a7d,[b0,d6,c9,b6,d0,h0,e7,d2],[b0,d6,c9,b6,d0,h0,gE,d2],b0::d6::a6v,b0::d6::a2S,b0::d6::a1B,b0::d6::c9::b6::zE,b0::d6::c9::b6::a0L,b05,b0::d6::c9::b6::xL,[b0,d6,c9,b6,h0,e3,d2],b0::d6::c9::b6::xM,b0::d6::L2,b0::d6::a5l,b0::d6::a2t,b0::d6::a1f,b0::a5m,b0::d6::g8::C0,b0::d6::a1g,b0::d6::a1A,b0::d6::a3Q,b0::d6::a5J,b0::d6::a21,b0::d6::b6::h4::H4,b0::d6::b6::a5N,b0::d6::a87,b0::d6::a5u,b0::d6::b6::h4::sT,b0::d6::a5t,b0::d6::a2C,b0::d6::b6::d0::s8::sR,b0::d6::a5O,a8B,b0::fR::a5W,b0::jQ::a5W,b0::hD::zL,b0::nX::a0S,[b0,z6,c9,b6,oZ,c8,d2],b0::z6::a2A,b0::z6::D4,b0::bK::a6u,b0::bK::a1H,b0::bK::zI,b0::i8::a1l,b0::i8::a6H,b0::i8::a5W,b0::i8::a1f,b0::i8::a0Y,b0::i8::b6::d0::yX,b0::i8::B6,b0::i8::a0X,b0::i8::a1S,b07,b08,b0::i8::a0V,b0::i8::a0Z,a57,b0::w1::a5W,b0::w1::a7d,b0::w1::a0Y,b0::w1::a5O,b0::0xccc0fff0ccc0fff0::a0S,b0::w5::a1l,b0::w5::A4,b0::fS::a0U,b0::cA::a7m,b0::cA::a1j,b0::y2::a7P,b0::y2::a0Y,b0::l5::a7i,b0::l5::a2e,b0::l5::b6::pB::sN,b0::l5::a0Y,b0::l5::a0X,a6K,b0::l5::A4,b0::0xcccccc0ccccccc0c::zI,b0::oA::a0X,b0::oA::zI,b0::c9::bM::a5P,b0::c9::bM::a2B]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5d:LevelN true b1e 7 b2X:=levelStep_fast (nl:=1447) (nx:=b1E) (decHints b1k 8039 [0x2b6b12b2c2b12c11,0xb594df2b2b10e6b2,0x2412b121218e4df7,0x311302209b1b1ba2,0xb992055010014004,0xb2b9b42b2e2aa2a8,0x2b8b9b9b26b2b2b9,0xdf2b2bff5df084df,0xb2b1e2ae4df8b8b4,0x8b0e22b7b2b91e28,0x26b2b2b2e6b04fe2,0x2bff5df3e6b26b1e,0xdf2e7b1e2f74df2b,0xe22b7b2b7b1e2be4,0x311301100b1b1ba3,0x990b055020024334,0xf9b2000b0baa114b,0x1926df12212636d,0xb0040112210e0201,0xb1beb70208b8b009,0xdf1ebebb66df4eb1,0x4df74771b4411c66,0x1bf21df41b4eb7d3,0x6df40e1b143a5df4,0x40e04414fd5df400,0x701191993df12ceb,0x1a66a001e1b1e070,0x70041e1076df17b,0xb1b141b1b40e071e,0x40414147b47b401,0x1b1b7b0e02c0011e,0xb2cfb12c7b2c7b6c,0xf21df01fe0402c17,0xbf21df11bf21df1b,0x11e02c01f21dfab1,0xe070702c6e01fbfb,0xf17b13663001e1b1,0xe050070041e1586d,0x41447b01e1b40070,0x12f67df12ab211e0,0x96df90e2112da6df,0x120e14b99ab20e1e,0xfabab94b1221121,0x6df111c6df110f11,0xb0e110f4b1110fcb,0x6df910b6e14b3ea,0xb4bce4df4b4b1e17,0xf22d6df5d6df10f4,0xdf016df0d1df8c6d,0xb1bd34df70b11006,0xdf1ebeb2c6df4eb1,0xdf41b4eb744113d6,0xe1b144a5df41b781,0x140e5df4016df471,0x93df10044dc74024,0xbeb71191fe4df7a,0xe10b0b3c6df10bab,0xab0bab0b0e10b0b0,0xb10b00110220e14b,0xb1e1b10b210f4df4,0xf10b130bce6df340,0xf70b2e7441e17f6d,0x71e01471e1b17e6d,0xb1b1b0b7113f4df,0x74411bf6df10b664,0x440e01470e1b0b,0xb0b7114f4df70b1,0xe10b10b107df00ab,0xb01b00ab0e00b001,0x806df0e01002e14,0x1b22e0104b9b4df0,0x2c22c20e01b1b21b,0x2c0277000e12c11,0xe71b01e11e1b1e4,0xe701e1400e405e40,0xf37df01105f4df00,0x47df3085df168a63,0x71127df3327df320,0x216f4df0520307df,0x6005806df0ad27df,0x7df496df263f86df,0x3a60227f4df67173,0x5114671057dfa26,0xb83663002d0b3b0b,0x6df80b2be67df2b0,0xb1e0867df00b0ed,0xb000b0b00bfb00,0xf06df000b0050e,0x9001e1916600ab9,0x4b1e04114b00ab0e,0x50e09d0df2e510e0,0x2dcf6df8e5347df5,0x9d0df8d9d0df8d99,0x8d9d0df8d9d0df8d,0xd0df009d0df9d0df,0xf9e44df9106df8d9,0x9133df9606df206d,0xdfa06df9009bf5df,0x5184dfb93dfe06,0x1b2514df00c06df5,0x121a2447df2001b2,0xe07020041e1177df,0x1424247001b42241,0xb90010074e040414,0x139547df300ab5b5,0x809002e1277df19,0x1706df114b00ab1e,0x1b20010e04b1e041,0x122c0b12c22c29b2,0x81df0e0dc0e0402c,0x10b1b11b781df1b7,0xc3e010b0b10dc5e0,0xdf500dd93c9ee0d,0x377df767df9959c8,0x509cd6dfbd6df99,0x9db0dd08b3c9092e,0x8b1e0991e09116df,0x5b5b900614df07b0,0xf19139547df300ab,0x11e0809002e1277d,0x316df0e194b00ab9,0xf40010e04b3e00e1,0x4df716df91e06a5d,0x6df26b2802df7b62,0x6b2244222b222c0d,0x6b6b7a5df5a5df0e,0xe0816df22660e6b2,0x16df00516df7b020,0xb9f4df7b7bc93df6,0x2047df32e2916df7,0xfbbf290f81617df3,0x2567df107b20616d,0xff53df2081257df4,0x8122b1607b20716d,0x2125009b22c16df6,0x9b29b0e020e0112,0x2916df2f44df28b0,0x120402008b2e02,0x6b28b2df08b226df,0x6b6b16b6b1122612,0xb102002e1210e6b2,0x22af4df7b00117b7,0xb226df00120d86df,0xb2dfab4df426df08,0xe86df2e86df26b29,0xb1220e6b23e6b1e2,0x6df1e7b0200112b2,0x12b22bf4df7b0032,0x2108b220aa5df9b4,0x26c6df126b2ab2df,0xb6b16b144122c121,0xb216b6b11ba5df16,0x12e5df1836df10e6,0x117b7b102210e01e,0x7b1d93df726df100,0x27b17b12121cf4df,0x10e27c6df2b29b0e,0x96b9b928a5df9b1e,0xf2998b2e2928b96b,0x1198bbb4df99526d,0x297b7b9bb2df90e2,0x1e2113e22c226b2e,0x21e6b19a5df0e6b1,0x1626df13e6b26b1e,0x1221826df211e5df,0xb1e2026df7b17b7b,0xab21b4e2df4df2e7,0x24d86df2207df200,0x96b15e04014112c1,0x1e121191914b0021,0x4b22e07b010012e0,0x27df321398f4e010,0xb0526df2121a8c3e,0x1726dfa22b22b007,0xdf08be85df201212,0xb26df12536df1eb2,0x1eab1abab1ab6b11,0x102210e01e12b14b,0xe1c26df00117b7b,0x2df4b4bef4df4b4b,0xf136df12736df2db,0xdf526df036df426d,0x31df6b831df6b831,0x2e0122100dc000e8,0xb1e07b0dc002a4df,0xe0dc02a4df0e02b2,0x136df207df7c6df2,0xf100736df02db4df,0xf2e86df1e26bfb2d,0x3e6b6c6df0e2e86d,0xb1ff4df7b220e6b2,0x2207b7b0100212b2,0x6df4b00abab10121,0x934df010e04b193,0x12c122120e010e01,0xb2b2b6b6b2b2b6b1,0xf2b2bb26df0e6b26,0x4df2b2bd26df284d,0x2b7b3e2005df7b69,0x2207b2b010022b7b,0xa26df22b2726df2b,0x1df0b6b2b2b881df,0xb1c26dffb881df88,0xb2b2b105dffb0e12,0xb0b07b2b020022bf,0xe6b5e0210e215e20,0x106b5e02012b2b11,0x2b2ee07b3e012b2b,0xb2b2b9b922c2b0e2,0xf2b2b036df298b96,0x2b1e22b2298bcb4d,0x2b7b2b90c2df90e2,0x2b2b2e6b5e22c7e2,0x26df3e6b26b1e26b,0xe7b1e2794df2b2be,0xb7b2b7b1e2205df2,0xb2a36df422b13e22,0xca1dfa36df22b222,0xfb6ca1df0b6b2b2b,0x22b2b662b60e2b6,0x5e09e260b062b020,0x206b2b2b6b6b666b,0x62b2bb36df06b5e0,0x400704fe07b3e0,0xb01e11e1b1e4ce07,0x1e1043e05e41e01,0x11e244001e21b25e,0x1e11e1b1e402201e,0xe104405e400e51b0,0x60110305df00e501,0x1b66ab685050664b,0x261e160e1414ab0b,0x64b70701e64b6200,0xfb11414abab1b66a,0xe41e1600a61e1611,0x1b1e21e1b1e49e11,0x2e72e2ae41e71b72,0x5e1447e13e2405df,0xb1b5b21e11b5b1ba,0xf21e188775b825b5,0x505df878782ad36d,0xba1c2df8287286e1,0x110e30e12b35b1b1,0x5b10550200243343,0xa8110b1e1a81e5b1,0xdf340b1e1b2c2df8,0x18f6df10b130bce6,0x13e6df70b2e7441e,0xdf70e40b41471e1b,0x1e711605df70be36,0xb3471df1b1b0b0b,0xb2b0b13220e30b00,0xb0e50b04004110b2,0x71df0b0b471df000,0xf0bf36dffb471df4,0xdf0bfbfb1e0b046d,0xe71e0b805dffb384,0xfa42c1e43e1b82f2,0xe1d46df11aebb46d,0x4df1e71e41e71b70,0x1e1b41b1e41e17e3,0x3e4e46df4411b1e1,0xe701e93df1e11e41,0xeb0441e1b00eb1,0x1b440e10091a66a4,0x782feb2e7f34df77,0x5e41448b2e1b11b4,0xc46dfaf93df12ceb,0xb21e1d46df911eba,0x2996df80e2720729,0x7ca5df79b9b79b72,0xb70e5779b8278b9b,0x5df7256df72782f8,0x272444df8b70e23e,0xdf747df0a3df8272,0xfb56dfda5df9bea6,0xa46df4a56df45e5d,0x7724df1242b46df5,0xf4ea5df9b90444df,0xc46df5a46df4a56d,0x25b2e3f7724df124,0xe2112ea6df120e1,0xf15b9b15b1996df8,0xf0e180e5b211fa5d,0x5511214e5df1756d,0xaa221e12d46df811,0x212e2421b2a05df8,0x1b1b121b449b41b2,0xe46df70e41424a47,0xe3df12117a77a144,0x6df211671a203a60,0x7756dff34df52aa5,0x2ab56df1b1b3c2df,0xdf71756dfa2a56df,0x5e471b1b11e1b256,0x711a1e17a771a0e1,0xb5b5be34df7a0e57,0x5b10b8a20b210ba0,0xe141485b1b5b1ba,0x21b28558a1a80e1a,0x2747df240020441b,0x227720440e10021a,0xe4144273e1b12400,0xbaa56dfa1a3df125,0x770e12211d05df7e,0x41e1b82f7eb0e5,0xe40e1002136634,0x71b1b21b10550404,0xdf21e05df70b11e4,0x7463f12402211c56,0xf566df0b5dfacfac,0xdf166dfcc0dfa46d,0xfcc0dfa905402266,0x4acf1b1bacfa02d,0x4a46df1001322340,0xdf0e5cc0df040a04,0xf866df5eacf00366,0x15dfcc0df9aa054d,0xdf9766df9666df90,0x2dfcc0dfcc0df904,0x5d1dfac75cc0df4c,0xdf004c46df01b5df,0x824df19516df4166,0x1138f90e8981885b,0xf112e5b12b5df15b,0xb91d46df91e1e66d,0x9026df90e191e198,0xaf7a74771b11aaeb,0x11b1b447d1df41b9,0xf5df3f5df4a40e1b,0x144e46df8b0e4144,0xeb2e3df11e3df11a,0x1b1e4ee043e019eb,0x405e41e011b1e11e,0x1e07a000c6e01e10,0xeb0ca1b0c1ba0e0a,0x76dfaa11e0a47b40,0x761e7661e0611aa1,0x1b661b6770605770,0x144006df6e40e1b1,0x6df600a1162e160e,0xb6770706747761e6,0xe40e1b11b661b41,0xf161e1447b414646,0x701e686600913e3d,0x5b5b1b66a5b16870,0x61e1611fb1141411,0xe072e0600a1411df,0xb1e11e1b1e4ae073,0xe13e05e41e01b011,0xe34347e31e1b5e01,0x4224055020021e10,0x343371b1b231b1b3,0x2424242414140e34,0xf733773323231313,0xe133441e1b22115d,0x1e21e11e41e71e21,0x25e19e41e71b721b,0x63110e34331b1b3e,0x33436b66b21b226b,0xdf4e3df22376df12,0xb3b0e27261e215e3,0xdf476df11e33b1b1,0x2052df676df21603,0x3b213b1b11e36776,0x363b773b623b3b1b,0x72617121776df1be,0x12035c2df627c1df,0x11be9f7924df1200,0x34e3b0e3696df133,0xf4b4b16e3df11e34,0x341143b1b1ba6c2d,0x3b33b1055020025e,0xf4b0e3d76df1e32e,0x4004ab1b1bab7c2d,0x4311219c3362b3,0x19c114b2eab05504,0xf4b4b12a3df114b1,0xeb1e709c4b4b215d,0xe1300340041e1b00,0xb47eb0e73371b331,0x1133440e340e1b31,0x31e1300330031e1b,0x1b1b21b1b0550300,0xf92211315df71e47,0x8f0dfdb9db8f0d,0x1e05db9db93e597b,0x8f0dfdb6c7b7b6c5,0x8f0dfdb8f0df3c6c,0xdf00556c8f0df6c,0xdf7b154df7bdb58f,0x50057b233df7b086,0x5484dfdb186dfdb,0x226df13010500550,0x41ab1b1babac2df,0x31133003400226df,0xf4b3eab105503003,0x4b415df4b0e1286d,0x768c2df4b9c2df4b,0x341b6770700e3747,0x40e34330e1b661b6,0xf161e16313437b41,0xe363b6600917e3d,0x3b1b66a6364b7070,0xa331310e314143b,0x1b1e11b661b1e460,0xdf1e1de41e71b73e,0x515df2e76a6a13a3,0x2bb41dfb1f2e75e1,0x60e2b622b2ab6b2b,0xb620b2b22b2b662b,0x6b666b1e260b2b62,0x6b6b61e26b2b2b6b,0x661e262b2babde26,0xb2b61e2615df667b,0x1e11e1b1e43e22b7,0xe15e05e4075e01b0,0xe11e31e4ee073e01,0x1e41e3075e01b01,0x1e3bee033e01e35e,0xb5e03b0a2b2ba1e3,0xf2b2b786dfa1e303,0x32e01e35e0a333d,0x2b2b2e6b1e2ee030,0xbab5e05e25e0206b,0x9b7ee07b3e0ab2b2,0x9b29b9b278b9b79b,0x70b70e270070e570,0xb271e21c8b20024b,0xb8b78bbb7bbbb724,0x8b0e708b7bbebbbb,0x71c8b57eb54b74b7,0x76b6b74b4b778b0e,0xe570276b21e6b27,0xe20024b70b722007,0xbeb24b2221f7b270,0xb28b0e9b2ebeb9b9,0xb00eb0e5eb00e269,0xe2002876df0b0be,0x1c2886df221c8b26,0x4c4c1c8b4c1c4c4c,0x8b1c8b8b664c8b8b,0x976dffbfb1ced5df,0xdf8b1c8b668b5005,0x986df778b8b1cb86,0x2650221f7265228b,0x24b4b9b9b4b21f73,0x2b80e269b28b0e9b,0x4b2004b0e54b082b,0xb2221f8b262e20e0,0x5c76df32b3b76df2,0xcdb3c3cdb24486df,0xdfdbdb1e3cdb3c3,0x6dfdb967dfdb99c8,0x7b0e5db0e0db5a7,0x86df9dbdb955db0e,0xdb1c771edb106dfa,0xf33052240fb386df,0xb26b6b2116b6b1f9,0xe76df12b120e10e6,0x86df7b1155112121,0x5df7b211220e1215,0x6a16b12d76df2271,0xf20e1216b66b226b,0xe21e121661e1376d,0x86df286df3776df1,0x7bbb7b797cc2df2c,0x7977b2e098bbbbb,0xcdb99db000e77b1e,0xdb0e03c03c3cdb93,0x5092e09db9db955,0x7b0090db95091e,0xdf05100311e070db,0xadc2dfeb4df32d86,0x2233a3130e3b0b0b,0x7422650e20ba2233,0x4df14620046f84df,0xb61b61b41bc5f7a2,0x76144336433761b1,0x60e7262df6160e16,0x3df1eb420e474e1b,0x7441e1915df7664a,0xb25ba20e15ba77eb,0xa8221e12121185b5,0xe2a0e820e126e1,0xdf32105c76df0032,0x2e3b223bec2dffb4,0x33112203302320e3,0xab211bab1beb8892,0x22341144babab2ab,0xb0e54b0100130033,0xe2b15df4b112100e,0xcd5df3bfc2df4b0,0x9b7a7f7905466df2,0x8b9b7bb5df79b9b7,0x70e5709b29b827,0xe070e28e5df76727,0x2271e27ac8b71e20,0x96df285a3df80e27,0xb5df7bb8d7bb7229,0xbbebbb88b78bbb7c,0x5df7fd6df0e708b7,0x5770e6dfeb75879e,0x8b1e7544df8b78b5,0xb86a3df8eb0e7877,0x2e0db5df88a96dfe,0x90e1b7f7b24df192,0x12c22e14b99ab9eb,0xb91122121e191122,0xf1e91194b9d96dfe,0x5df76b6b76b70d2d,0x70276b21e6b277eb,0xe2ae5df7670070e5,0xe27227271e20e070,0x4b7a3df4b22ac7b0,0x5ba5b0e122e96df2,0x6df82e1a1a0e181e,0x1306df11a112a1d6,0x3b71d2df8a8a8a91,0xebb77fb5df7bb3b7,0x779fdb70770ebb80,0xf70e077873763007,0xe7877a356df456d,0xc0b6df8ac77406df,0xf7bb79f7bb789a8a,0x70ebb80ebb770c5d,0x7df7787a7a70ac0e,0xdf656df77e07dfa0,0x7506df0e7877a556,0x52df1b6df8f96df7,0xb6b76b780a6dfa84,0xba6b6b2771c5df76,0x777b7b70276b26,0x271e20e070e23763,0x22aa22a7b770e272,0x6df1db6df624c5df,0xb0e10af8c85df961,0x1a112a6e181e5ba5,0xdf8a8a9a8a9110b1,0x26dfd96df128c2d2,0xcaa4d2df9a998215,0x227ca2e0ca0ca0c0,0xa10f10faa2aa23ea,0x5df92ea91ea0e10e,0x9beb3d2df8c1dfd1,0xbeb5c5dfeb9b9beb,0x20b9b29b9b8b9b2e,0xeb0e5eb01c66eb,0xeb2eb1e20e0eb0e2,0x2a6dfac8b0e20b22,0x6df28a6df228a3df,0xdc0df4cdc0df229a,0xc5df3b5dfdc0df8d,0xbdc0df8bdc0df4c6,0xdf8bdc0dfdc0df8,0x8b8b1c661c8bfbdc,0xb2f5df8b1f5df0e5,0x337df0aa6df58b8,0xb1e8b254df8b558b,0xdf3a6df8bac0e8bf,0x8bba6df771e8b9a3,0x7c5df9b8b8bca6df,0xdfaf5df463de5df6,0xac763f1242652b37,0x463ee5df69c5df6b,0x242652447df346df,0xbda6dfac7fb3df12,0xf403fe5df6ac5df9,0x1242652747df466d,0xc1dfea6dfac7463f,0xf121e66df756df1e,0xdf3bf98a229a626d,0x63f9716df12e0bc5,0x5df89b9b89b8d5f8,0x9b28b9b9b824b8cc,0x58022be5df66822b,0x24b1e20e0820080e,0xbaa3df8224b222b2,0xdf2dc5df9b1e2ac8,0xb8242bf66df52e57,0xb4b8ec5df8cb3b83,0x8836632b2b2ecb8c,0x80e08800889ddb80,0xb82b2b9aa856df0b,0xb6df898ac77a80b0,0x40b0fc5df3bac2,0xc763f19240b0fb0b,0xa0d5dfa0c3ba3baa,0x3663fca2e0ca0c0c,0xdcdba055a0e0a5aa,0xea2c2c0ea9aa00aa,0xc2facc2faaca9771,0x4b5dfc2f00fc2f3c,0x33df5ec2f3c1d5df,0x344dff47dfdb35f4,0x6df0e03b6df599db,0xe01b6df796df5505,0xf56df066dfe56df0,0x1d6df9354dfcc6df,0x6df4b6df2c9433df,0xdfc96df606df2c20,0x6dfba3df4a6df116,0xacac1e9773a4df5b,0x4956df03d5df3b,0x763f19240dc466df,0x6df04d5dffc1dfac,0x3f19240dc466dfa5,0xf0b05d5dfb6fac76,0xd1df63f240fb966d,0xc566df00426d5df2,0x4e24df19816df40d,0xdf7d5df3d1dfe5f7,0x16df40dc566dfa56,0xfd6f83f7e24df198,0x3df052666df08d5d,0xebeb43f11916df53,0x9b9b2eb9d5dfeb9b,0xb0e26622b8b9b9b2,0x2ebeb2eb55eb0e2e,0xe211e15df8b113e,0xad5df16b6b16b18b,0xe10e6b26b6b12211,0x1121ce5df1057df0,0x1155112211177df2,0x211212121076df7b,0x5df7baa212121212,0x2ebaa3ba3b221102,0x23322b8b9b9b29ba,0x176df8b0ea0e2a0e,0x1aa20ea0e22b22a2,0x1411df0b001df221,0xf6d2dfa2a726df0b,0xf9751df5b5df751d,0xb56f99751df9751d,0xfd56df9156df90b0,0xb220e0b454df9956,0xe11e9aa956f11aa0,0xdf94e197e185e5b0,0x4a4dfa9a290e1706,0x7d2df892e81198aa,0x1220e183e5b0e198,0x6df90e191e191122,0xf89881198aaeb982,0x14b99ab2eb20e138,0x21121121c56df20e,0xb7e1291194beb221,0x85b83e5ba5b5ba15,0xf5e1dc6df03fe11e,0x84a4dfa9a1e1316d,0xf432df2e8125df2e,0xf9131df6b5df131d,0xf56f99131df9131d,0x6df9266df0e9533d,0x29554df9956f2276,0x19956f9a9a220e92,0xaa6ba6bc7f1e91a1,0x2332a0e6b26ba26b,0xe24400aa020e0a2,0xe27b2ea44a53df2b,0x1bd5df16b6b16b11,0x210e6b216b6b126b,0x211d77df21e131a3,0x276df7b117b7b112,0x1aa1221c1f121244,0xb1227b17b12121aa,0xa1e26b217b5df0e6,0x23e6b26b1e2a6b6b,0x1bb6df21a1a12c1f,0x2a66df7b17b7b122,0xdf7ba7b7ba9e2112,0x3eabaab0e13e2325,0x64df1a2e17c2e14b,0x3e1dc6df91074dff,0xf425df4b1eadb6df,0x1b448d2df4b10f10,0x13e412e471e1b11e,0x5df7a77a4d6df1a1,0x6df22c1f153f11b2,0xdf9b0df9d2df71fb,0xb0df2c3e9b0df8b5,0x5df5d6df2c9b0df9,0xdf22146df2d6df7e,0xdf22b66df2c2c2c6,0x2c220bda3df0bcb6,0x2b0c6df2c525df2c,0x164df2c442b0c3df,0xe16b16b2e2c3c6df,0xe1a10e6b226b6b0,0xb0ea11a2e16f5df2,0x1e1ec6df21c1f217,0x6ba26baa6ba6b1e2,0xa0e2a1e2a330e6b2,0x4e22b221ea44a0e5,0x12e471e1b11e1b44,0x77221ea3df0e13e4,0xdf14c3df117625df,0xc7719b34df7225c3,0x3df8b248f5df9b72,0xd2df7121920eebce,0x6df866df43b9af7a,0x4df19242cde3dfdb,0x6df0b2b29bf3f7f2,0xd1df41bbd2df12ac,0x4a471e1b11b1b446,0x7424149f5df7f5df,0x117a77a11e4bc1df,0x9ebebfe3df1be3df,0x9b9b5df9bc42df71,0x925f5df8b999b922,0x98b9aa291198b0e2,0xe21122bc6df92e29,0x44d1df41bcd2df90,0x4140f5df473e1b14,0xdf1442c742c20e42,0x825df7eb2d6dffa3,0x71e411eb0e12ceb1,0xbab12b2b0e1eb7eb,0xe1020e14babab0b2,0xf4b894df2b12b2b2,0xb12b1212b121925d,0x12b1d36df0b0b442,0xb1e26b2b0e104f72,0xa3e1846df20e10e6,0xc0df6b11e2c1f21a,0x6bec0df1ab5dfabe,0xc0dfec0df6bec0df,0xb2c26bec0df2b2be,0xec0df6c2ec0df9b6,0xf18c6df16b2c7b6b,0x13d6dfeb10e26e5d,0xc66df4b12c7b12c2,0xc2994df2b2beb6df,0xdf2c7b2c7b2c22c2,0x2b7b2bfb112b2a25,0xf004202c8b22c7b2,0x12df79a16df4466d,0x4df19466df004207,0x5b5ba5e1812df803,0xfe11e85b825b1e2a,0x3e2c25df2e81e20e,0x40042e0ca1b0c1ba,0xa00a410a011a3443,0xa994ea00a0e5a044,0xa5b5badd2df9c1df,0xa85e1a1a0e180e5b,0xb5ba0b885582a0b2,0xa85e1a13380e5ba5,0xa5e10b885582a0b2,0x11e55b53e5ba5b5b,0xba1e1926dfae127e,0x5035df2e50c4dfa0,0x46df52e57df0e21e,0xf2ba61df2422beb7,0x61df0b1b2b2ba61d,0x6df1e2ebfba61dfa,0x4df2b646dffb0b1e,0x5dffb1c4df12b158,0x7fb21128b2b1e213,0x1e1b1e4fb0e0b2b7,0x71b721e1b211b1e1,0x22c2c21e102fe41e,0x20e725e1235df2e7,0x2b2b83e3be3b72c7,0xa1e30b000b08db08,0xba0f4bdb4ba2b2b,0x6e6df330b4bfe6df,0x96df0b0040b09caf,0xcaf70b41f6df40bb,0x2f6df4346df00420,0x13b6b11af7b16df4,0x3e32e3b11b3b1b3b,0xe3917b12192e1211,0x42f3df10f3df1411,0x4b0b352df1f6df0b,0xd2df4b3310e34b77,0x3371e1b11e1b41be,0xe170e31343140e34,0xf0b12f3df11f3df1,0xdf2e70b362df2f6d,0xb1b3b1b0b0b3bfd2,0x30beb0b4eb40e3b0,0xb0b330e2b12b15e,0xe0bab3dffb0b0e7,0x2b2b3ba1e31e3bfb,0x30b1e3b0b3e3ba3b,0xf4bdb4ba2b2ba1e,0xabe30b4bee6df0ba,0xfdb0b2ba2ba2ba2b,0x2b10b662dffb3f6d,0x4110e3b0b1b2b2ba,0xa12b1e31310e3141,0x3b0b0b2b77a2ba2b,0x3b1b3b1b0b3b0b0b,0xb4f6df0bb96df3b,0x2b2b7e30b41f6df4,0xbfb0e0b332b12b1,0xb1662dffb0b0e70b,0xf6df0b40b0e475e1,0x5df7eb32f6df3eb5,0x11e7eb1e7443e143,0x2f6df30b42475e1b,0xb7443e1535df7eb3,0x3b1b3b1b2e3b1e7e,0x6df4e36df5f6df3b,0xb30b0e3246df42f,0x4df6f6df3a1df0e3,0xf791df332b12b1a0,0xf791df1e2df3a1d,0xfb12df0e73a1dfa,0xb2babab0b2b12afa,0x1414141e14bab1b2,0x32b30b6f6df12b22,0xb0e1635df4b2c4df,0xf4b0e0b0e12b2b12,0x1e31e42b774b2e2d,0x1e71b73e1b11b1e1,0xf2e75e1be39e41e3,0xc16df40520040e2d,0xfb2c12df7134df1,0x1b41b134dfa36df4,0x1e4146433761b1b6,0xb3f3df1611767761,0xb6ab0b0e2bab6760,0x661e1c36df2b0e14,0xa60b2b0b3f3df2b1,0x40040e0c0b1b0b1b,0x400413a311a3113,0xb93b0e0b3ea055,0x2b2b836630e00bfb,0xb1e0a67df00b08,0x1e40e050b2e00b0b,0x405e45e01e11e1b,0xdf04fe01e10e040e,0xf81df3c93c99f81,0x5c80df950e0f81df,0x92e09a03df9796df,0x1e09c96df9db0950,0xb00705a4df090e09,0x3b004e3b242424a2,0x5e0ab03df9a1e300,0xdf050e0332e0aa33,0x61b221b41bd7f775,0xe176771e41424337,0x39342370e21e0120,0xdfd96df24240db0a,0x2df0e070806df633,0x1b631df1b631df3e,0x92494dc000e631df,0xc806df010fd96df9,0xa4df2e0122b10e0d,0xe02b2b1e070dc006,0xe2df6e0dc06a4df1,0x49490e474e1b41b4,0xf191e17977113e41,0x91e70200216c3d,0x1b21b221b41b7977,0x79773e414243371b,0x200214f3df121e1,0xb1b2b2bab70e2072,0x12b4e14144babab0,0x20022b1935df4b0e,0xe1b1e44b0e0b0770,0x5e4075e01b01e11,0x73e01e10e040042e,0x1e11e1b1e401fe0,0x40e0405e4075e01b,0x401fe073e01e10e0,0x75e01b01e11e31e,0x33e01e35e01e41e3,0x6ab0b1b2b2babee0,0x1660e12b2e14144b,0x60b607702b000b2b,0x1b01e11b661b1e46,0x10e043e05e4075e0,0x63df201fe073e01e,0xa2ac53df1146f242,0x142a2b]) b1h b1A b1C rfl (by decide+kernel)
def b2Y:=[b0::c9::bM::a0X,b0::c9::bM::B9,b0::c9::y9::D7,b0::c9::y9::zT,b0::c9::y9::sW,b0::c9::0xcccfcccccccfcccc::a0X,b0::c9::cB::zI,b0::c9::oD::zI,b0::c9::k6::B6,b0::c9::k6::a0X,b0::c9::oE::zI,b0::c9::oF::zI,b0::c9::cC::a0X,b0::c9::bD::H3,b0::c9::bD::a0V,b0::c9::bD::A5,b0::c9::hI::zI,a6r,a8s,b0::c9::0xcfcfc0c0cfcfc0c0::zI,b0::c9::w6::a1q,b0::c9::w6::a0X,b0::c9::w6::zZ,b0::c9::oG::zI,b0::c9::cD::Q1,b0::c9::cD::zT,b0::c9::y5::C4,b0::c9::y5::zP,b0::c9::g8::oL::sM,b0::c9::g8::jV::sM,b0::c9::g8::F1,b0::c9::g8::C1,b0::c9::g8::G9,b0::c9::g8::a1K,b0::c9::g8::a1A,b0::c9::g8::a0y,b0::c9::g8::E2,b0::c9::g8::a1H,b0::c9::g8::zP,b0::c9::g8::a3K,b0::c9::g8::a2y,b0::c9::g8::a1L,b0::c9::g8::A1,b0::c9::g8::b6::a0F,b0::c9::g8::b6::a0L,b0::c9::g8::wQ,b0::c9::g8::a5N,b0::c9::g8::h4::sV,b0::c9::g8::a5L,b0::c9::u4::C4,b0::c9::u4::zP,b0::c9::oJ::a09,b0::c9::hJ::zQ,b0::c9::hK::E4,b0::c9::w2::a2C,b0::c9::a5x,b0::c9::n8::a1g,b0::c9::n8::b6::a0O,b0::c9::n8::a5Q,b0::c9::n8::a09,b0::c9::n8::a0Z,b0::c9::n8::zQ,b0Z,b0::c9::s7::a1g,b0::c9::s7::A4,b0::c9::0xf0f0c000f0f0c000::A4,b0::c9::o7::a2g,b0::c9::o7::zQ,b0::c9::b6::0xf0f0f0fcf0f0f0fc::sN,b0::c9::b6::0xf0f0f3f0f0f0f3f0::sN,b0::c9::b6::0xf0f0fcf0f0f0fcf0::sN,b0::c9::b6::0xf0f0ff00f0f0ff00::tB,b0g,b0::c9::b6::cE::tB,b0::c9::b6::u8::sY,a8x,b0::c9::b6::l9::sY,a7z,b0::c9::b6::oQ::A6,b0::c9::b6::oR::sN,b0::c9::b6::i1::a0O,b0::c9::b6::i1::R4,b0::c9::b6::i1::A7,b0::c9::b6::i1::zR,a9f,b0::c9::b6::jX::sN,b0::c9::b6::cF::zR,b0::c9::b6::cF::sN,b0::c9::b6::jY::A7,b0::c9::b6::jY::sN,b0::c9::b6::kA::B5,b0::c9::b6::bN::zN,b0::c9::b6::bN::sV,b0::c9::b6::cS::sN,b0::c9::b6::bO::zR,b0h,b0::c9::b6::0xf3f0fff0f3f0fff0::sN,b0::c9::b6::kC::sN,b0::c9::a2U,b0::c9::b6::aM::zR,b0::c9::a5s,b0::c9::b6::aD::zR,b0::c9::a2Y,b0::c9::b6::0xf3fff3fff0f0f0f0::qA,b0::c9::b6::o4::wQ,[b0,c9,b6,o4,h4,aQ,d2],b0::c9::b6::o4::zN,b0::c9::b6::o4::sV,b0::c9::b6::o4::sR,[b0,c9,b6,o4,c8,aQ,d2],b0::c9::b6::o4::sT,a6E,b0::c9::a0n,b0::c9::b6::0xfc30fc30fc30fc30::sN,b0::c9::b6::0xfcf0cc00fcf0cc00::sN,b0::c9::b6::q2::H4,b0::c9::b6::q2::A7,b0::c9::b6::q2::zR,a9w,b0::c9::b6::q2::tI,b0::c9::b6::oZ::sN,b0::c9::b6::pA::sN,b0::c9::b6::0xfcfc0c0cfcfc0c0c::sN,b0::c9::b6::eU::zQ,b0::c9::b6::0xfcfcf0fcfcfcf0fc::sN,b0::c9::a5y,b0::c9::b6::pB::sN,b0::c9::b6::h4::I9,b0::c9::b6::h4::tR,b0::c9::b6::h4::tT,b0::c9::b6::Q6,b0::c9::a5u,b0::c9::b6::h4::uW,[b0,c9,b6,h4,d0,aQ,d2],b0::c9::b6::s0::tR,b0::c9::b6::fY::sS,b0::c9::b6::dX::tT,b0::c9::b6::p3::sV,b0::c9::b6::0xff00f0f0ff00f0f0::tK,b0::c9::b6::0xff00fc00ff00fc00::qB,[b0,c9,b6,d0,0xff00ff30ff00ff30,c8,d2],[b0,c9,b6,d0,bF,c8,s6],a9L,[b0,c9,b6,d0,bF,e7,d2],[b0,c9,b6,d0,aE,g7,c8],b0::c9::b6::d0::cI::sR,[b0,c9,b6,d0,dF,s1,c8],[b0,c9,b6,d0,pH,c8],b1c,b0::c9::b6::d0::dH::sR,b0::c9::b6::d0::yO,b0::c9::b6::d0::hU::tF,[b0,c9,b6,d0,hU,c8,d2],[b0,c9,b6,d0,s1,s8,c8],[b0,c9,b6,d0,s1,g7,c8],b0::c9::b6::d0::yP,b0::c9::b6::d0::bG::sR,b0i,[b0,c9,b6,d0,0xff30fff0ff30fff0,c8,d2],b0::c9::a5t,b0::c9::b6::d0::aP::sR,a9Q,b0::c9::b6::d0::eV::sR,[b0,c9,b6,d0,eV,c8,d2],b0::c9::b6::d0::eW::sR,[b0,c9,b6,d0,0xffc0fff0ffc0fff0,c8,d2],[b0,c9,b6,d0,s8,c8,s6],[b0,c9,b6,d0,s8,c8,f3],[b0,c9,b6,d0,pM,dK,d2],[b0,c9,b6,d0,gA,c8,d2],[b0,c9,b6,d0,0xfff00f00fff00f00,c8,d2],[b0,c9,b6,d0,0xfff0ccc0fff0ccc0,c8,d2],b0::c9::b6::a0o,[b0,c9,b6,d0,0xfff0f3f0fff0f3f0,c8,d2],b0::c9::b6::d0::pN::tF,[b0,c9,b6,d0,pN,c8,d2],[b0,c9,b6,d0,aG,e7,d2],[b0,c9,b6,d0,0xfff0ff30fff0ff30,c8,d2],b0::c9::b6::d0::pO::tF,[b0,c9,b6,d0,pO,c8,d2],[b0,c9,b6,d0,g7,0xfff0ffff00000000,c8],[b0,c9,b6,d0,g7,0xfffcccccfffccccc,c8,d2],b0::c9::b6::d0::g7::wS,b0::c9::b6::d0::g7::wR,[b0,c9,b6,d0,g7,c8,s6],b0::c9::b6::Q7,[b0,c9,b6,d0,g7,c8,kL,d2],[b0,c9,b6,d0,g7,c8,eZ,d2],[b0,c9,b6,d0,g7,c8,0xffff3330ffff3330,d2],[b0,c9,b6,d0,g7,c8,eB,d2],b0::c9::b6::d0::g7::uP,[b0,c9,b6,d0,g7,c8,pW,d2],b0::c9::b6::d0::g7::xL,[b0,c9,b6,d0,g7,h0,d2],b0::c9::b6::d0::g7::xM,[b0,c9,b6,d0,g7,p4,d2],b0::c9::b6::d0::g7::tV,[b0,c9,b6,d0,hW,c8,d2],[b0,c9,b6,d0,0xfffcfff0fffcfff0,c8,d2],[b0,c9,b6,d0,c8,0xffff0fffffff0000],[b0,c9,b6,d0,c8,0xffff33ffffff0000],[b0,c9,b6,d0,c8,0xffff3f3fffff0000],[b0,c9,b6,d0,c8,kO],a7A,[b0,c9,b6,d0,0xffff0c00ffff0c00,d2],[b0,c9,b6,d0,s6,e7],a66,b0::a3m,[b0,c9,b6,d0,0xffff3000ffff3000,d2],[b0,c9,b6,d0,0xffffc000ffffc000,d2],a6e,a6M,b0::c9::b6::d0::rO,b0::c9::b6::cI::sV,b0::c9::b6::s3::sV,b0::c9::b6::bG::sT,b0::c9::b6::i6::sV,[b0,c9,b6,i6,hW,c8,d2],b0::c9::i1::zQ,b00,b0::c9::x9::zQ,b0::c9::bO::zN,b0::c9::n9::zQ,b0::0xccccccfcccccccfc::zI,b0::k6::B6,b0::k6::a0X,b0::k6::a1S,b0::k6::a0V,b0::k6::a0Z,a6d,b0::bD::a0Y]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5e:LevelN true b1e 7 b2Y:=levelStep_fast (nl:=1447) (nx:=b1E) (decHints b1k 6545 [0x4e3b241a2b132a,0xa91e31e0aa33003b,0x53dfd53df99ad6df,0xbc3d1e030037e0ae,0x3d4b3d3d6b3d6b4b,0x4b504b4b27273d8c,0xb0b8890fbc504b05,0xb6224b0e04b2660,0x6bb1dffb64b4b60b,0x662727bb1df0b6b6,0xb60b1e60b6685050,0x1e04b224b20020b0,0x9b591df9b591df05,0xe0591df04b0b0b4b,0xb2e96df4b24b24b5,0x4b8e055e02733df0,0x42b2022e04b0b0b,0xe5b1b5b1ba5b112b,0x30b3e1a3143a3480,0x580200243a341344,0xf881a81a0e100a0e,0xb990b1b91b0b5e2d,0x9b6df1131030b304,0x2411434439110b11,0xb11000b0e50b0200,0xa93e39e3b90e0b94,0xb1e9a2b92bab6df,0xdf2b92b891e30b99,0xb30b000b098089f3,0x44112b2121a99334,0x8b9921b91b9b29b3,0x322322c54df22020,0x90e59010014004,0xb5b1b5b2190e298b,0x12210101085b5b21,0x11400436632c23e,0x98290090e580110e,0xb0a126e2df80e211,0xa6b6ba6b6ba26b22,0x77b022331e26b26b,0x322a7b3320023e30,0xf19af5df00120223,0x81e5b221e7f8234d,0x292120e1223e1211,0xb7e2df80e2119833,0xb29b9b1b9b1beb2e,0xeb0e2424eb48b9b9,0xeb312213003220b2,0x200eb0e5eb0320e0,0x1e2707dfa35df8ba,0x3c779fbbbb79f78b,0xcbbabb79fdbbb79f,0x9f879fcbbb79f8a0,0xb7bb79f79fbb79f7,0x7f77df807df7ac7d,0x7df7874b7ad54df,0xb8a5db577906df7b,0x52df0db607df8acd,0xfac07dfa8aa8db05,0xb04df8d07df87a4d,0x1df99681df3c7997,0xbb4bbb3cbbdbbb68,0x975681df00554bec,0x17df059797979700,0x59963df94b5e500,0x54bdbf07df4b51e,0xb3b1b3b23b500550,0x3000e320200e3b21,0x90e590300312b2b1,0x3dfeb261e291e300,0x529b63df13eb2345,0x29b12b0162c35df9,0xe54df0e25999b29b,0x120029553df0b0e2,0xb9b29b2295002912,0xe2020908b9921b91,0x3223300322f54df0,0xe2998b905503003,0xb2a6b6ba6ba6b6b9,0x322a070a7b333e26,0xba66a3b62000e25e,0x7df60703327273b3,0xc2002336361e36c6,0x3c3cdb0e3cdb0e3,0x7833df1a6dfdbdb0,0xdb8db8dbdb8db7db,0x7dbdb0087907dfdb,0x8b3c993c93c1e07b,0xb0e0790db90e03c0,0x9d63df9407df955d,0x7b08b2e05093e09,0xecb8cb9b800714df,0x804b824b280ecb81,0xe082660b80080e5,0xe868861e81c1c228,0x80ecb81ecb8cbcb0,0x8fb80bc84b884b4b,0x1c5588d17dfbc858,0x4c9b1c2e81c1e81c,0xdf2eb2eb4e4c1c9b,0x51c00b0b933df2a6,0x1c0e01c266001c0e,0x8c60b0b6bc0e1c22,0xc4c1c8c317df881c,0x4df8b1c4e4c1c1c4,0xfba33df3a6df8b86,0x1c5667b3dfbc1cfb,0x6bc1c551c0437df0,0x417df881cbc6fbfb,0x14b6abab6ab6abbc,0xf1e67c63e126162e,0x2c37df02b64bf35d,0xb0bcb6df90f83665,0xa90f816652547df0,0x164e1865b5b6aa66,0x81e6a6a3e1b64df6,0x8cbcb8cb9b8682e6,0x2b2b4b824b282ecb,0x80e0820080e58066,0x18890fbc62b2b622,0xdf52f57df06ff5df,0xc3cdb045df32b595,0xdf9dbdb3e3cdbdb3,0x4a6dfdb717df9964,0xba06df517dfb33df,0xe5db0e0db517f0ed,0x17dfdb55db0e0db0,0x88db8a4dfbc2edb8,0x5df20db1cdbdb8db,0x36df1534df107bd8,0xdf0b0fb495df0b0b,0xb1ab6b115f305f85,0x2b1b26df4e14b4ea,0x12211277df9119c1,0xb4b66695df911551,0x85df8c4b4be35df4,0xb785dfc26df16a6,0xa5e18e2df36411df,0xe85b63e5ba5b665b,0xa9e1c64df00fe160,0x4dfdb6df6883e6a6,0x3b3af18c5f3df217,0xe33b63b3b63b63b1,0x62e11e3636360e11,0x12bc04df0ba85df6,0xbcbcb8cbacb814f8,0x2e08a4b884bcbcbd,0x3e00e8a80067df08,0xc01e3cdbdb3c3cdb,0x5a6df9664df9db03,0xb55dbb06df0c33df,0xb50db1e050db4e0d,0x814df1e080db0dbd,0x2baeb305100311e0,0x2b313220e3b0b2ba,0x5b6a0b0b2ba223e3,0x2661e1613311865b,0x1d26dfeb6df68552,0xe2be75df5216122,0xdf6b8d0df745df3,0xdf8c1e8d0df6b8d,0xdfa2121bc8d0df8d,0xdf2b2be26df7ceb6,0x77df9e17df29ca94,0x75df0e5bc9228c12,0x2b2bf17dff75df9d,0x5dfbcbc8c8ca94df,0x1448c8c845dfbc64,0x7df37ca45df7c467,0xc75df52367df2056,0x127dfb45df3427df,0xb307200320763df7,0x305eb00320c45df0,0x202f26df4d45dfeb,0x2b627df2b059c003,0xba2b19e2dfe45df3,0x310e344110e3b0b2,0xb0b2baa2b12b1e31,0x3300b323445e3b0,0x332b2bd04df627df,0xfae2df651df651df,0xf24f651dfe1f651d,0xf67003df01f4afe1,0xb00eb29b1b22f45d,0x200212a11e024248,0xb0c1ba0e0a62e070,0xe024240c00eb0ca1,0xaa4e070a00a12a11,0x2ba7c997113230e0,0xba3e32b3130e3b0b,0xb661b61b0b0b1e02,0x11003430e47001b1,0x6a9e031130e070e0,0x13131180021b66a,0xe013310080600110,0x47001b1b661b0016,0xe070e011003430e,0xba3e05072e01331,0x5a2e00ba225000c,0x5b1b66a020e0211,0x3106001100141480,0x8005b5ba0016e013,0xe0110800111e01e1,0xb9b66ea1dffb6011,0xb0e6262ebea1df0,0xb0b60b6850501e6,0xbb61df9b229b2002,0x1df051e09bb61df9,0xe0b61df09b0b0bb6,0x1e02654df2886df1,0x3df0b29a6df8a6df,0xb317df0e055e0204,0x1df02ae0684df0b0,0xdffb4c66981df698,0x669f6df6b86df981,0x50e6fb2e6fb0e68b,0x5005fbfb6fbfb650,0x3d0df8d8b8b3d0df,0x53d0df58d3d0df8d,0xdf8dfbfb3d0df1e,0x8d3d0df003d0df3d,0xe58b754df8b986df,0xffb8bca6dfba6df1,0x7dfdf6df8b143d,0x17df0e0236df8b00,0xc27df784dffbfb4,0xf41e5002e53c4df0,0xb6262670d65df601,0x348b9b9b21b9b1b0,0x8b220b7c40402a34,0x55020023223155df,0x32f65df903df6220,0x67737dffcf2246f0,0x42002022175df60b,0xeb022375df6eb4,0x77df336df4fb6df6,0x8c202475df2b2b7,0x1b661b61bbe2df60,0x1144143430e4760e,0x1075df767701f616,0x6705502002321613,0xabeb1bab1bebabab,0xdf12b06014144bab,0x13003355df4b0b3,0x436df1eb4b055010,0xe5bde2df1053100,0xe141480e5b1b5b1b,0x888c937df1120202,0x10e01130038455df,0xe100094df0e5801,0x6eb24ce2df88c0e8,0x1df6f51df1001010,0xf51dff51df1b66f5,0x62b62b2b242450f6,0x10013006032e62b,0x60b20c6df650f055,0x4df816652547df2b,0xb0012062e16df426,0x1865b5b6a6af7f70,0x611e6a60e1313441,0xbab1b0eab68b64df,0xdf1103034b1eab11,0x1f37df23231e11c6,0x8c14b655df4b4b0e,0x54b0410e0140e121,0x18c4b1100a64df0e,0x6aee2df600a026a2,0x131311865b21b66a,0x200243341e6222e,0x865b5b1b66a22055,0x2433466a62e1414,0xb1b23e1b68055020,0x2020441403034471,0x57040041e1855df7,0xe7f0df221100eb0e,0x3c6dfda6df002254,0x6df107dfcf5df7bf,0x554c4dfd27df2263,0x364df501e15955df,0x736df14c6df02200,0xb0eab1ab0f2df401,0xd5df14b0eab1bab1,0xdf110736df03013d,0xdf647df2020115c6,0x44114a55df4b9a4,0xdf0fe2df4b055040,0x16e27df2207df7c6,0x66b6b21f2df40010,0xe266b66b21b666b,0x60e26c6df0203063,0x20550400442b2b46,0x7bb7abb66bba1e72,0x7bbbb00bbbb1e83e,0x600a68680e0700ae,0xba66a800871e02e7,0x11e60e166e1865b5,0xf0e680e62a621e16,0xab5b22ab1268044d,0x1ec6df1120e14b99,0xdf21994b9112120e,0x9282929291121ef3,0x6129050b00120219,0x5ba66a08f8334df1,0x611e611331e1865b,0x9b92681e62a621e1,0x62e2121618b65b66,0x244df161291e60e2,0xf0e681e60e26268b,0x9e182e5b25b5b218,0xe189886a6a2a90e2,0xf82288221e121221,0x5b2c9f691e862f2d,0x886a6a29227e183e,0x80e21e121220e189,0xa66a1e168863f2df,0x60e85b625b1e21e1,0xdf6686861e202fe1,0x5ba1e13e29e18d55,0x1e85b83e5b1e1a5b,0xdfa9a5e1416dfce1,0x12118e55df3e8da4,0x21b11e1bd9f2e83e,0x343443430e471b1b,0x213230e17a77a14,0xba221200a0e57020,0x34348b9b9b21b9b1,0x1331aa20ea404022,0x200a0e5a0220e0a2,0x200216a14016df42,0xa1674f2df7072002,0xa1836df405600a16,0xb5f2df0520022016,0x43430e4760e1b661,0x3630e17677160e14,0xb670060e57020021,0x1144016df4e474e1,0xa11a1e17a77eba1a,0x6aaaf700a1e70200,0x62e1414865b5b1b6,0x50200213630e1661,0x9921b91b0b681105,0x119c6df1130304b,0x212120e194b404,0xb1b3b3b1e2105502,0x2a3030330e3b21b3,0x200212b2b12e3030,0x661b241a2a220550,0x4414303044760e1b,0x200212160e17677,0x21b91b9b9b267055,0x3030902c86df8b99,0x1e2bc6dfac6df22,0xe2112998b929404,0x90e590220e0921,0x661b41b6f2df92e2,0x30304060e4760e1b,0x161e176771144146,0x6770060e57020021,0xe3b12b1a2ba33247,0xe36330e3b63b660,0x47df8660e36363aa,0x66069f3df2b62ba,0x63b363b3b696000b,0xaa0e36333b60e3b6,0xa660e360e3636366,0xf3df6f3df66c47df,0xd3c969055050056a,0xe9db99dd98b3c99d,0xf9c80df0e9cc6df1,0x6799669b84df717d,0x99d47df947df97b9,0xe0659bf3df7f3df,0xb221b42669009556,0x4224142420e471e1,0xcf3df121e179770e,0x3b13b97072020091,0xe31331e3b5b3b5b,0xe31390e1dc6df11,0x90091df3df191e19,0xab5b22ab12990880,0xc6df112120e14b99,0x21e1994b91120e1e,0x1082020091ef3df1,0xbcb00b88cb3b8992,0x81e05636384b9800,0xf002b1e02b1e09d0,0x1df3ce01df3ce01d,0x796df0e01df00ee0,0xdf5c06df09363df9,0xa4df0dbdb17f58a0,0xdf3e0914df3e080a,0x3b3baa3b3ba00914,0x3e3a163df9a3b00,0x5b5b6a00fe030030,0x1e1611e611331186,0x5000c0ca0ca681e0,0xe050021e05020233,0x201e1a66a1e100a1,0xe01e15e05e1085e0,0xa2ba6e010016e084,0x424226b0021b2b2b,0xa3b3ba3bace04e32,0xe3ab03df9a3b003b,0xb2b2ba2baee03303,0x303e324243b000b1,0x3b003b3ba3bace03,0xb1dffb69e03002e3,0x4b0b1df0b9b2b2b0,0xe2b0e60e2b622b2,0x12032002685050,0x3b3b0b0b3b5af72b,0xb4b90b3b0b3b3b0b,0xb02b01e303030b30,0x3000b89ddb0b00e2,0x4b0b0b657df0bdb3,0x1df8a0ccba4b8b8b,0xdf3c8e31dfcbcbe3,0x55cbe31dfdbdbe31,0xb8a4b8ba5e31df00,0x50058b4b8b4b84b4,0x500db85004e58aa8,0x1beb4d4d51e05500,0x323eb30e4deb1b4d,0xdf1a1df03030e0b2,0xeb857df2b02b0f55,0x3300ebeb05503003,0x1b0e3b822dfbc305,0x3df7b6df1e3b1b3b,0xc2e30300e32424c4,0xe0338ca57df2020b,0x6b3df0e5bc0330,0xeb2beb2468c8c6,0xb2bd51df2bd51df3,0xbd51dfd51df0b1b2,0xb22b23232b32bebf,0xb2b165dffb030362,0xfb90b0b055030032,0xe2b990b3b2b2b4b,0x2b2b632b37b72b8,0xa3b62b000e0b902b,0x3a2b2ba3b0ba2b2b,0xb03362b2b0e32b0e,0xb0e3c2b00a60b602,0x8b6df03c03c3cdbd,0xf09db92e6dfd43df,0xb50edb216df0d06d,0xdb0e0800db0db05d,0x12b1933e050db3e0,0xba2b1922df7b2b00,0x1414110e6b21b2b2,0x12205502002127e3,0x40e3b0b1b2b2ba2b,0x2b1e313e310e3141,0x1420b0b055020021,0x10e42471b1b22e1b,0x3df14221e4204044,0x2210365df763633b,0xe04411f67df20e10,0x232200eb0e570440,0xdfa22dfb21df0549,0xdf1b3f0df1b0e3f0,0x4df5dffc6df1e3f0,0x5dfb21df92323040,0xdf99667df2020946,0xe5b21df04004e04,0xf2dfb21df00063df,0x67df2b257df96307,0xb2b6bb22df7b4005,0xe22b0e6b21b2b2b6,0x2b617df020402b40,0x41e2665df7b632b3,0x20012b1220550400,0xb0b1b2b2bac22df7,0x5010017e324240e3,0x98b3b93b2d0b0b05,0x8b963630ea9a92d9,0x99099050059fc7b7,0x6df99dd98b3c99dd,0xb9b94df99db3e91d,0x90095005935f7b78,0x2b2b0c62b0c0ca0e,0x3df2ba2b2b662b6,0xe5b1b5b1ba06a05,0xa810100e1414118,0xe580200280e1303,0xe3b1b3b1ba0b800a,0x7d3e30303324241,0xa9c9c05502002303,0x24240e0ceb1b0c1b,0x3030aa1010aa0b0b,0xeb00a0e5a02002aa,0x936df0e151e5baeb,0x1005a555c4dfa1e1,0x6a00a50403dfa512,0x662e1414865b21b6,0x6a22055020023030,0xb5b1b66a052b00a0,0x60e160e141411865,0x20021163030101e,0xe3baa3b680060e56,0xe3230033f43dfa51,0x3dfa55434dfa3350,0xb2b2bad22df50020,0x30303314140e3b21,0xa2ba22055020022e,0xe3b0b1b2b2ba2b00,0x2e30303324242ba0,0xf0b0b055020022ba,0xf0bfb69b2b2b1b1d,0x60e2b622b2eb1b1d,0x200205502b2b662b,0xb2b00a20401a2a68,0x3ba66a620030a2b4,0x36360e3a66a3b63b,0x68a0df055050053e,0xdf3c601df3c601df,0xf9b8f9af6df1e601,0x817dfdbe06dfd67d,0x6c84df17fc84dfdb,0xb67df5005dbdb1e,0x68200102668a0df0,0x22b8f2df2002022b,0x9f2df20020220010,0xf82002200210b168,0x2df200a0a168af2d,0xa1f04df30b68bf,0xba68cf2df8200a8c,0xb1141480e5b1b5b1,0x200aa1a80e1a110,0x15b10a1f42df8077,0xe33e180e5ba5b5ba,0xdf13380e30b31310,0xf808808c00a81f04,0xe22df3030113632d,0x1df0b1b2b2b491df,0xb0402b42b2bfb649,0x42b2b662b62b602,0xb2b2bab60b055040,0xb101010114b690b1,0x55020022b1661e12,0xcbdb4b994b660b60,0xcb2e0cb01e8dbcb,0xe85e01e894b94b1e,0x81ebb1e78e056e01,0x5e73e0bb2e0bb01e,0xe0ca4df6e01e89e0,0xbb01e4b1ebb1e78,0xe072e05e73e0bb2e,0xb1e28e056e01e4b3,0x5e21e09b2e0205e9,0x84dfdbc67dfdb7e0,0xc99161df8e056e08,0xb161dfdb3c3cdb3,0x1df2e0161df03c0b,0xdf9954df9db3e016,0xf06df2e090b0b2b6,0xe0984df0b0bdb3e0,0x1e48e052e0ba4df2,0x75e01b01e11b661b,0xe073e01e15e05e40,0xe0a3b3ba1e31e3be,0xf9a1e31e03b003b1,0x32e01e35e0a943d,0xf2d801df2d992dae,0x1df2d801df2d801d,0x1df2e0801df02d80,0xb54df9a86df1e080,0x4e09a43df94b6df9,0xb3dfd67df517df05,0xe0fa4df6e0a84df1,0xdb66db3c99031dfb,0xf03c031df3c031df,0xb1e0031df2e0031d,0x9b43df95b6df966d,0xe06db6dbd16df6e0,0x201e11e31e1ce054,0xe35e03e11e3085e0,0x1e31e400fe034e01,0xe41e3075e01b01e1,0xe4ee033e01e35e01,0x75e01b01e11e1b1,0xee073e01e17e05e4,0x85e05b01e11e31e1,0x4e01e35e03e11e30,0x1a5b5ba1e100fe03,0x7e07e1085e05b01e,0x2bab02fe084e01e1,0x132b414114b6ab0b,0xdf60b34034660e13,0xbfb6da1df0b2bda1,0x2b62b32b32beb2b2,0x65522b22b3203266,0x2118b92b9b92660b,0xb2298b33290e22b2,0xa8f90e2112332322,0x1df0b6b2b2b391df,0x2b12b2bfb391df39,0xb32b322b212bf6df,0x22b332a65dffb112,0xb2b55920b2b232b,0xf0b6b2b2b491df0b,0x12b2bfb491df491d,0x7df22b212bf6df2b,0x65dffb2b9c0e2bf1,0x2b55910b2b22b2bb,0x14b6ab0b2bab0b0b,0x1403412b312b4141,0x1df60b2b60b2b2b1,0xdf4d6df50f660ee8,0x244242620e644ef5,0xb2b6014df777df00,0x2df3e650f6601f62,0xfa1df0b2bfa1dff2,0x61203212b3622fb6,0x60b62b622b20e2b6,0x1262e268b669b926,0xdf0e626211002112,0xbfb6ab1df0b6ab1,0xb12112161662260b,0xb2ba1e31e2662260,0x3e21e306b5e020a2,0xe3bee033e01e35e0,0xb3e3ba2b2ba1e31,0xbab6dfa1e30b1e3b,0x990b1e9a004df2b2,0x2ba7e3d84df2e30b,0x77df90b2ba2ba2ba,0xb0ba2b2ba0b68f9c,0x1311e3112a2ba0e3,0xba2ba2a2b22ba1e3,0xb6b3b6b0b3b0e0b2,0xb32120b90b0b93b3,0x332b12b12b2b5e30,0x90b0e7b0b0b90e0b,0xb3b6b3b3b233b68f,0x84df3214e233b3b6,0x2b12990e32320e3e,0x90e7b0e90e2332b1,0x6b2b2b9b92032df9,0x3292e22c2b2e28b9,0xe212198b6c4df32b,0xb2b9ef2df90e2110,0x212b2b11e31e22b7,0x1e211e33e6b26b1e,0xb12b12121be35e21,0x6b26b126b11b3e22,0x17b2e310e324330e,0x22122]) b1h b1A b1C rfl (by decide+kernel)
def b2z:L LN:=((b2T++(b2U++b2V))++(b2W++(b2X++b2Y)))
theorem b4j:LevelN true b1e 7 b2z:=LevelN_append (LevelN_append b49 (LevelN_append b5a b5b)) (LevelN_append b5c (LevelN_append b5d b5e))
def b4l:=toC16 b2z
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4k:1511=b2z.length:=by decide+kernel
def b2Z:=[0xcc000000cc::a5U,hZ::a5U,iA::a5U,0xf0000000f00::a5U,i0::a0R,i0::a52,0x303000003030::a5U,0x330000003300::a5U,0xc0c00000c0c0::a5U,kQ::a5U,z4::a7U,z4::a9l,z4::a5V,z4::i3::a04,z4::a9b,z4::a8W,0xf0000000f000::a5U,j9::a7U,j9::a9q,j9::a9n,j9::a9m,j9::a8Q,j9::a5V,j9::a9x,j9::a9d,j9::b0::cA::a0S,j9::b0f,j9::a9h,j9::b0::c9::a5P,j9::a9L,j9::a9O,j9::a9b,j9::a6a,j9::a58,bI::a5U,o2::a7U,o2::f1::a0T,o2::a9l,o2::i7::a04,o2::a5V,o2::a9j,o2::a53,o2::b0::c9::eQ::zI,o2::b0g,o2::a9h,o2::a9b,o2::a59,0xffcc0000ffcc::a5U,bT::a9b,bT::a5U,b0y,b0v,e4::a2n,b0z,b0A,e4::a7f,e4::a7H,e4::a6J,b0B,e4::a6q,e4::a6k,e4::a7J,a9R,e4::a6x,e4::a52,e4::a6g,e4::a05,bU::a9b,b0C,kS::a9b,0x30003000300030::a5U,kY::a5U,f1::a9l,f1::e9::a0T,f1::b0j,f1::a9y,b0D,f1::a9j,f1::l6::a0T,f1::a7C,f1::a9p,f1::a6i,f1::a6D,f1::a9K,f1::a9P,f1::a9f,f1::a9h,f1::b0::c9::b6::a0O,f1::a9b,f1::b0::c9::a5Q,f1::a9i,f1::a9c,f1::a9e,f1::b0::c9::b6::vG,f1::a7b,bV::a5U,e9::b0j,e9::a9n,e9::a9m,e9::a67,e9::i2::a1Z,e9::a9y,a9S,e9::a9x,e9::a9p,e9::a9d,e9::a53,e9::b0::i8::a0S,e9::a57,e9::b0::w5::a0S,e9::b0::c9::a1f,e9::b0::c9::g8::sN,e9::a9h,e9::b0::c9::b6::s0::sN,e9::b0::c9::b6::d0::yX,b0w,e9::a9O,e9::a9b,e9::a9N,e9::a9i,e9::a9c,e9::a9e,b0x,a9T,iI::a5U,i4::a9h,b01,a9U,a6w,i7::a9n,i7::a9m,a9V,i7::a9k,i7::a9d,i7::a9g,i7::a9b,b02,a9W,aA::a9i,aA::a5U,i9::a9c,i9::a5U,gM::a0R,lO::a5U,eJ::a5U,g3::a9y,g3::a5V,g3::a9j,g3::r0::a1Z,g3::r0::a0W,g3::a7C,g3::a9p,g3::b0::l2::zI,g3::a6i,g3::a9P,g3::b0::c9::b6::kB::sN,g3::a9h,g3::a9b,g3::a94,g3::a9i,g3::a9c,g3::a9e,g3::b0::a5D,bW::a5U,cM::a5U,i2::a9y,i2::a5V,i2::a9j,i2::a9p,i2::a6D,i2::a9P,i2::b0::c9::b6::fX::sN,i2::a9h,i2::a9b,i2::a95,i2::a9i,i2::a9c,i2::a9e,i2::a7K,fH::a5U,b0G,b0Q,j3::a9k,j3::a9d,j3::a9g,j3::a9b,b0d,w8::a9i,a90,l7::a9e,a9C,b0S,d3::a7H,a9r,d3::a6J,a98,a99,b03,a9s,d3::a6q,b0a,b0T,a9D,a9X,d3::b0::c9::J1,a9o,b04,a9B,a9E,a9t,b0V,a9u,a7O,bB::a9g,bB::b0::c9::g8::sZ,bB::a04,aS::a6q,a7R,e2::a55,a54,0x3000300030003000::a5U,r0::b0::l2::F0,r0::a9d,r0::b0::c9::bD::zI,r0::a7h,r0::b0i,r0::a9b,r0::a9c,r0::a9e,r0::a6I,mL::a5U,o6::a9d,o6::a5U,l6::i3::a0W,l6::b0::cR::a0S,l6::a53,l6::b0::w5::zI,l6::b0h,l6::a9b,l6::a9c,l6::a9e,l6::a6I,l6::b0::a2g,jA::a5U,cY::a9b,cY::a5U,i3::a9k,i3::a9d,i3::a6i,i3::a9g,i3::a9b,i3::a59,q4::a9c,a9I,i5::a9e,a91]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5f:LevelN true b1e 8 b2Z:=levelStep_fast (nl:=1511) (nx:=b4l) (decHints b1k 19261 [0x6df4001b0e01b0e0,0x30e0d17df0e02d,0xb01e11e1b1e48e01,0x1e042e05e4075e01,0x1d1b05fe073e01e1,0xdf21e0d46df3b1e0,0x3004d6df41e08b7,0xb5c2e055e0767df0,0x3b0a2b2ba1e31e3,0x2b2bbcfa1e303b5e,0x32e01e35e0a11f,0x4001b0e01b02fe03,0xe48e010e010e0200,0x5e01b01e11b661b1,0x73e01e15e05e407,0x10e05b0e01b04fe,0x8e0100127df0040e,0x5e05b01e1a66a1e1,0x84e01e15e05e108,0x20f5c05c5c8e016e,0x5c05c00e55c05c0,0x20f59e20f00f5c,0x61fb0f91f80f520f,0x500552f83f62fe2f,0x5005e0fd9fb3f81f,0x20f2e0d2f5072f05,0xe08a7df4e0553e0,0xf6620f20f9920f5,0x2e020f2e020f02e2,0xc9f9c4f96671f20f,0xd4fa3f2e0f2f2e09,0x3e053e003f0693f6,0x3e0ccf2e013f042f,0xe03002006b0e01b,0x2e055e010e0567df,0x20a6b6ba1e31e25c,0x35e01e21e306b5e0,0xe01b03fe034e01e,0xe0e17df0e01005b,0xa5b5ba1e18e01003,0x7e07e1085e0201e1,0x1bbe015e083e01e1,0x400c46df1b1e01d,0xe055e010e010e030,0x1b01e11e31e45c2,0x1e35e01e41e3075e,0x1e01d1b03fe033e0,0x7df0e0400b46df1b,0xa7df0e010030e0f1,0xe1b1e45c2e052e0b,0x5e4075e01b01e11,0x20afe073e01e17e,0xe020e020e020020e,0xe055e055e020e020,0x4b9b9b4b1e9b1e27,0xf4b022e05e21e020,0x3026e0204ba1f77,0x5b13310102253df1,0x2e131f93df311ab1,0x1b1bab4b1817a0df,0x3f11441121b5f4ab,0x87f0e54b0200212,0x3f10b2e14b1eab10,0xba1f4b4ba5f4b112,0xbe0df0e03b8e04,0xe0585df255df1e05,0xa65df0e0055df31,0xbe0df5e0765df0e,0xfbe0df79977e053e,0xbe0dfbe0dfbbbe0d,0xbe0df04becbb4bbb,0x5f2e0979797971e0,0x45e04ba5f33f4b00,0xe4240440916df24,0x2e21e04401404040,0xe12111e20e01b,0x1e11e1b1e40200e2,0xe104405e400e51b0,0x5b1011005f00e501,0x10101e1316311ab1,0x14e0df12a101022b,0xb0eab1bab1bab618,0xe123f110b1e14144,0x50200223f133f4b0,0x22e04b77f4b4b05,0x1e41e053e013e040,0x4075e01b01e11e1b,0xe073e01e12e0405e,0xe010e05b0e01b02f,0xca7df0e010030040,0x11e31e15c2e052e0,0x3e11e3085e05b01e,0x505fe034e01e35e0,0x1df0e09b0e05c2e0,0x5a2df0e020e028,0xc2df0e07c2df0e02,0x29b8e0554e055e04,0x281df9b4c9b1c9b2,0x1c1e0509b281df9b,0x2a02df2c5f2e9f2,0xe0f9f1ca7f1c1e05,0xe2df2af04053e052,0x440af0e3f0e43df0,0x243b0df1b1b3b0df,0x111f2b92b1192242,0xe735ffcb80dff3f,0xb3b0df733dffcc7f,0x7f04f3aa3b0df3b3,0xe23343fb7f5aff,0x35f2e3b0df055020,0x2d5ff3f27c7ca22a,0x2df35f0e9e5f35f9,0x343233b31b3223a0,0x377336313064df0e,0xa32331e3b664df63,0xb05502002ab7f18f,0x7faa33232e3b33b3,0x9fc80df90e321e3d,0xf33b35b32a4dfa3e,0x336313a0e313e84d,0x3ba3ba994df63388,0x5020020e3a4af22a,0x2e3a3315f2e3b305,0x9f17f17f0e3e7f9c,0x3b30330a85df533f,0x330fb4df301e3030,0x5523c4df53003030,0x5052520e01e23b52,0x3ba1e33b223b5025,0xf2a1e300e53b0a3b,0xe30e7f2e305202d5,0x3b0e051e0550300,0xf0e0935df0e03b0e,0xb65df0e0300535d,0x33e03b5e0665df0e,0x3ba33b1e31e3b7e0,0x5f9a1e31e03b0a3b,0x13e032e01e31e0ae,0xba112020ad5df2a0,0xa12214a1e249b1b1,0x4d5df9a787aa2a1a,0x822dfa23229b23b2,0x9b02502002a23322,0xa0e2a0e2a28b9922,0xc1b1ba2290ea22,0xe4a0a0ca6dfaa04,0x11a2244a2696df2a,0xe7aa41fa1bcf0ea,0xc3ba3ba486dfaca,0xfa2e0ca0c0ca14fa,0x52a0e0a0e23aa335,0x2c2aa2aa00a0e5a0,0xdfa990ea2aa2aa2c,0x2203b01b0c5fbf0,0x109c6df031e020e,0x4e3bac6df0e072e,0xe0a0af9a1e3003b0,0xb2e030033e0aa335,0xdf03042023e03b06,0xe07b2e07d6df08d6,0x23b223b3b2ad6df0,0x1e31e02a33003b00,0x12df712df2224fa2,0x31b31e030037e028,0x3357df20e343233b,0x337b7332313857df,0x223b33b3b2a57df6,0x32a0e32330e3b23b,0xfa290e320e315f32,0x22c12dfb12df2208,0x3b05b0220520200,0x767dfa030107d6df,0x167df0e085e0a0e0,0xa3b003b3baa3b3ba,0xe03003003e321af2,0x6df08d6df03b03be,0x7df001a0a3e0309c,0x7df0e0241df0e086,0xb003ba3b3ba3ba66,0x3003003e320af2a3,0x2242249b1b1b9de0,0x90200e201012b2b1,0x77df9977b7992911,0xe2a28b9923b229bf,0x998b922923af3231,0xb32205202002235f,0xb0e3139d6df33b35,0xd83363387dfa3132,0xb3ba33b197df6330,0x2b7f2ad7f31e3ba3,0xdf0e30b0e3a3a0e3,0xdf05502002338a0,0x3b0e03b0e0a7f8a,0xac6df0e0ad6df0e,0x7df0e0667df0e030,0x3b50e06a7df0e016,0xe03b0a3b3ba1e31e,0x5e0ac7f9a1e303b5,0x5fe031e032e01e3,0x3e0867df0033e03b,0x1e31e3b6a7df5e05,0x303b5e03b0a3b3ba,0x301e35e0af3f9a1e,0xe020e0203fe031e0,0xe030e020e040e020,0x6b9b1e28e010e020,0xe0206b9b6b9b6b9b,0xdf1e022e05e208b5,0x2dfc22dff22dfe22,0x2fe08b0e022e0d2,0x1df0e09b8e0b22df,0xe04a2df0e020e038,0x2008b2df0e098f0,0x9e053e052e070f0e,0x1df9b381df4b224b,0xb1e05080b0b89b38,0xdf0b2132df824b24,0x6e080b0b81e02032,0x1923df8e1ab5e105,0xbab5e1202fe1a6f1,0xb92ab95bab25bab5,0x8929929e15b4b88a,0x2df924b826af984b,0x15b15b15c3dfa103,0xa81812b0e131a31e,0x3e1832df1a15ba5b,0xb100a0e58020021a,0xb0e1a811a0e181e5,0x10334df5110b8180,0x4df101101105b101,0x255250e0102e1030,0x2551e052521e15b5,0x5b1e1a5b5ba1e150,0x101105e100e55b01,0x110432df00e501e,0xf0e0621df0e03b9e,0xf0e0335df0e0a35d,0xdf5e050030e0355d,0x4b994b9e053e0621,0xa621df0ccb621dfa,0xa1e0621df08cbcb8,0x6af4b9532df8a4b9,0x432df6e08aa81e08,0x310101c5df210300,0x131a34114ab11b13,0xe12ab25b2917120e,0x20021e1732df121,0x214b992210022552,0x2e10e20e190ea1e1,0x11676dfee151e15b,0x2a5b5ba15bbe1c0f,0x12be11e85b821e5b,0x21e12c5e1632df5e,0x82882532df2e82a9,0x10105b05b0132df,0xe011e0a0e0127dfa,0x3e18005ba5b5ba3,0x111e05082e01e10,0x105b05b1e010e080,0x7df00103a0a3e010,0x8005ba5b5ba1e022,0xe01e1080011003e1,0x34114ab11b10e017,0xdf21010221010316,0x2ab12617120e1257,0x112120e14b9925b2,0x1e1994b91e1632df,0x52020021332df12,0x31e15b15b10e20e1,0x12b1287dfa0e1316,0xe5ba5b5ba15b618,0xb0e1a1a80e1a5e18,0xe00b805502002810,0xe0227df2e01005b2,0xb5ba1e13e050e012,0x7e1085e05b01e1a5,0xe011e083e01e17e0,0xe040e010e020e029,0xe010e010e030e020,0x1e16bab6bab1e18,0xe012e07e104b5e02,0x9e015e04b3e01e11,0x131631a0b10ba5ba,0xa68862b2b2aa132b,0xb0ba0e0c0ba0b0b,0x2ba2b2b1ea664ea,0xb0a0b0a32df0b2b0,0xf71df0e01b0e00b0,0x127df0e040e020e0,0x10e0767df0e030e0,0xc0ca0c99f71df8e0,0xe0f71df0a0b0baa0,0xb0baac32df9a0dc5,0xd32df2e01ea5e0a0,0x77e0b32df5e0dc00,0x290dffc570fb58b0,0xc7227290df8b9b8b,0xb8b83ffce23df8bf,0xb290df1e74b0b0b4,0x8f7290dfbb9b79b9,0x2df8aff32df709f2,0x6b2df542dff5f7db,0xdf7227220700b2e2,0xdf4b9b290df9b290,0xf24b290df0b0b290,0x272290df9b9b290d,0xe2242df1e228f727,0xb042df0b0b7af4b1,0xb22a02df742df24,0x2df0ba42df38f82f,0xdf5fb00b142df203,0xb5c932df0fb5453,0xd39ffb4cfb39fed5,0x1a3dffb1cfbedfbe,0xbfb0b0bfbfbd9fed,0xb9b4c39f0b9d9df,0xdff32df0b39f4c9b,0xf20b3d2df201f552,0xdf0a2df452df352d,0x48f0b64fbaf1c1a2,0x9f20b00b00b20b0d,0x1c4c4c1c4c39f4c3,0xb4c39f0b0b39f39f,0x1c0b39f39f4c39f0,0xf152df1cc42dfdcf,0x2df042df0b0b252d,0x1c0ba1f852df0b05,0xaafd42df48f0bbaf,0xb1c952df0bf42df,0xf1e59af0b0becf0e,0x5d2f2e5222e59c0d,0x52e29c0df525522e,0xdf9b229b70f0e52,0x9c0df9b9c0df9b9c,0xc0df9c0df9b9c0df,0x2df2fcf2162df9b9,0x8f362df2142df226,0x7065607062df9af5,0x227b9f8b68bb9f65,0x8b66b0f6f54df667,0x9b79b9bb9f1e74b6,0x70e266f34f7b9fbb,0x4bf5f78c2df4b68f,0x2722070eb22eb2df,0xbb9f660eb9f72b9f,0xb9bb9f24b3d9b4b9,0x7daf1e234f72b9f9,0x4b1e2eaf272b62df,0xdf22e9f626c42df6,0x6fcf24bd62dfc62,0xd6cb390df6560656,0xdf664b67d6390df7,0x61e867d66e0f6394,0xdfcb9b69bcb390df,0xdf4b2624b68f6390,0xf072df80d78f6392,0xf0572df272df2664,0xb52172df9c06ec2d,0x90df390df4b3dcb4,0x8cbcb8cb390df663,0xdf390dfcb390df9c,0xb8f62df664bcb390,0x89c4b372df4b84b4,0xafd42df78f6072df,0xdf86f9f69cf42dfa,0x62df9c8672df472,0x9b9225c202525202,0x98b8b91e28b8b98b,0xe27b28b98b98b61f,0xe266f2e29b0e29b1,0xe2ba2df0e29c2df0,0x5e9b1e29b0e20200,0x1c5e2daf4e29b1e2,0xf3e2f62df1cf72df,0xb9b922025201e20b,0x8b8b98b2e28b8b98,0x1e282898b88b52f9,0x2fb2df3e29b0e29b,0x1e209f22492df0e,0xe29b250e202fc2df,0x9b1e289b9b81e9b1,0xe2242df4e2eaf2e2,0x3e28052df382df83,0x190df21f0e2482df,0x58b07190df8b9b8b,0x75cf0f021f5056df,0x1f356df8b1c72275,0x74b21f8b4b8b80f2,0xdfbb9b9b190df1e,0xdf22190df79b719,0xdf4c9b190df1c719,0xdf24b3d9b4b9b190,0x4f72190df9b9b190,0xbc82df70e2860df3,0xdf4bf32df7ac2df4,0x2df0092dfeb22a82,0x92df225206f2070d,0xf4b2e27272234f72,0x1ce82df24b1cd82d,0xf24b192dff82df22,0xf8b9b8be6fac162d,0xac5d66df58b07e6,0xc2c722c27575cd3f,0x88be2faca76df8ba,0xf9b9be6f1e78ac8b,0xfd72dfe6fbbd1fe6,0xf7e6f22e6f79b7fa,0xb9be6f89be6f9be6,0xe6f9b9be6f28e6fc,0xdfc82df7cbf28f72,0x82df68f72c2df692,0xf0a92dfeb2e21bf1,0x2752982df2071d2d,0x92df0e2b62df716f,0x82c0e22c0e228f7f,0xf152df792df592df,0x22c5f892df28252d,0x2dfc92dfb92df2bf,0xf262df2132df8d9,0xc4b3cfbccbcb3cf9,0x6f6df5bc084b90fb,0xbc1c585c75f090f5,0xbc81c81f90f8f6df,0xf84b3dcb4b1e890f,0x1c9b83cfcb9bcb3c,0x3cf8cb3cf4ccb3cf,0xfcb3cf8c83cfcbcb,0x24bc82df8cb3cf3c,0x4b26f4b28e62df4b,0x87af4b4b592df81c,0xbaf1c8c4bea2df4b,0x2df2874f072df89d,0xc082d2df02b2dffa,0x2dfda2df52c72df8,0x72df8baf1c88f4b,0xb2df88c1c0b2df1c,0xb6362df8c83b2df1,0x68b661e28b8b68b9,0x68b65200e202691f,0x9b669b9b3e27b28b,0x29b1e22e9b2e29b2,0x6e216f5e2292df0e,0xe26dcf626f2860df,0xdf1e21c2df0c2df3,0x220252e2e52dfd52,0xe23c2df1e2b22df0,0xb91e28b8b98b9b90,0x4b0b0b98b62f98b8,0x9b2e27b25200e202,0x2e29b24b0b0b4b1e,0x2f92df4e29b1e29b,0x7b2df24b0b0b4b8e,0xe2cbf2e2872df2e2,0x51f6220203e2b1f0,0x66fb6fb651ffb6fb,0xfb60b66b3f6527df,0x1f0d0dfb56065606,0xf0b0b51f51f662e5,0x9b51f51f69b60e51,0x66d82df0b1e51f0b,0xdf0b0b792dff72df,0x6263a2df2a2df382,0xcc2df0b2582dff5f,0xf4b2dfda2df0b77f,0xf74f678f648f0b88,0x48f9d0b6a7f60b78,0x58f0b0bdc2df0b0b,0xe052e02600b0620b,0x205e9b1e200fe055,0x205e29b2e09b2e0,0xcc2dfea2df022e05,0xf022e0372df852df,0x22e0972df2e09b2d,0x55e0caf2e05c2df0,0x5c0e05de0554e0,0xf9b66941df9b229b,0x509b941df9b941d,0x82df9b2e0941df2e,0x2742df2892df262e,0xdf22e06a2df052e0,0x23e0506952df60b2,0x2df2e06c2df053e0,0xb02fe053e055e066,0xf9b70f9b70f9b229,0xf052e0509b0b0b70,0x2df2f82df9b2e070,0x8f0b2c92df2bf2c6,0xf07a2df052e05023,0xdf782df022e09a2d,0xe050472df0b0b1b2,0xa72df2e0ab2df052,0xf2e0205050e05050,0xdf50505070f50570,0x550550572f0627,0xf70f00be70f5005,0xd62df3c2df192df7,0xb1fd92dfb92df0bf,0x2df482dfa42df82f,0xdf682df00aa2df8a,0xecfdc2df3b2df882,0x72df00bb2df672df,0xdf60e1ab15b10e5b,0xb122b1ea7df113b7,0x1b2b2bab61610b10,0x2b11414114b6ab0b,0xb1660e12b118d2df,0xb7762b0b2b0b3bf2,0xe41b0e41b0e460b2,0x40400e4144d27df2,0x661b1e400e454042,0x41e71b73e1b1e11b,0x60b13bf1e15e416e,0x75e17d2df2e76b7f,0x181df2b5b2bf5f2e,0xb7df62b12bed6df1,0xb02b2bfa7df2b2b5,0xdf62b2b0d62b2ba2,0xb9b2b2b181dfd87,0xb622b2ebfb6181df,0x2b220e2b662b60e2,0xb62b556a32df0b2b,0x2336b0e31b0e3660,0xe3677df2e3eb7df,0xc01e355330323030,0xe212b2b11e312215,0x211211e33e6b26b1,0x2121be3212121211,0xe31b0e33e22b12b1,0x312e30c6df4331b0,0x1e3553303230300e,0xb11b1e11e31e45c0,0x39e41e31e71b73e1,0x334f32df2e75e1be,0xb13314140e3df2b1,0x3df2a3df1311ab15,0x810b10b0e13311eb,0xf12b4ab2b1b2b4b1,0xb212b114411743d,0xdf4b2b0e72b2b22b,0xbabab0b12b2b1433,0xb112b3e14e2df114,0x12b12b12b12e2df4,0xdf0f2df2b10b0b2b,0x122b3bf15e3df753,0x1ac0dfab1abac0df,0xdf8e2df140f4e2df,0xdf7c3bf13a3dfde2,0xb4b14b10b10b17e2,0xc0dfad2babac0df2,0x22b2ee2df6e2df1a,0x3df0b2b0e15e2df1,0x59f4b2b0b11f2b04,0xc1abab1ae2dffb2b,0xabac0df0babadab7,0xf59f0bac0dfac0df,0xdf1ab59f4b4bac0d,0x10b1be2df17c19e2,0xb7cce2df0b4b14b,0xe2df59f4b59f4b7c,0x42dffb0b59f4b0b3,0x21004914df214140,0x1404df0e1ab15b12,0x10a04df01e1204df,0xf124ab21b2015022,0xf2033df24411843d,0x2772211a6f12523d,0xabab22b1333df4b2,0xf4b22f2df2b4e14b,0x2df4b0e211211f2d,0x424d85df20b42414,0x6320b9b0b3b0b0e2,0x21b205502000e236,0xf24422943df2249b,0x122c33df2b21b80d,0xbd23df8b22771e21,0xf0e20b8b9b9b20b9,0xdf8b2d5f220b6f2d,0x8b2e27f2df20b5f2,0x2df76e4dfaf2df07,0x3b73bbba2f70fccd,0xdf3712fb8f7a2fbb,0x5df455df413df703,0x3df303df7d2df768,0x89f4bf4bd45df340,0x5a03df070c03df57,0x7a2fa2fbbbba2ffc,0x3df4b1e7fc003df,0xc203df4bfc113df9,0x83ffc833dfd03dff,0x2fa2f7bbbb7603df,0xa2f4bbba2fa2fbba,0xba2fa2f4ba2fecbb,0x7803df7bba2fa2fb,0x4b4bf4bb8f7bf2df,0xf7e03df7a8fcf2df,0xb03df103df4bef2d,0x3df4b3e2df2e2df,0xdf4b5f2dfe5fc8f5,0x2df6af4b313df013,0x41b41b4fc5df241f,0x424241434db5df34,0x1e10e421b21b2747,0x23df722773e21212,0xe42471b1b21b1243,0xbf2df777c1244212,0xfe4c16df14422127,0x3df2e14141b2e101,0x21e1b1e44e1211e1,0xe2ae41e71b721b1e,0xf0e13e2cf2df2e72,0x5df145b14114d16d,0x14142141142e146d,0x11b5b1ba5e10e46e,0x75b825b5b1b5b21e,0x782a813df21e1887,0xf8287286e1a8f878,0xb41b4c26df24242d,0xe5df4fe5df42c441,0x20450240400e414d,0xdf2133df2421b21b,0x441e1e33df121d13,0x21b1223df7227722,0x120e42410e471b1b,0x2115bf21ef2df70b,0x96df4450e41b2e42,0xe1b7e42c2e412e4a,0xe71b73e1b11b1e11,0x4e2df1e19e413e41,0x11b8f2e70bae8fa1,0xb2e128f2e74e136f,0xab01fe19f6df5e1a,0xbab5babab5babab1,0xb88ab4b5babab5ba,0xdf0e159f02fe15b4,0x7cf8f7c7e17bf143,0xf4b84b84b4b6f2df,0xaf4b84b84b4b103d,0xf117df0e41b41b47,0x11e4117df334d27d,0x7474217df4317df4,0x4416e471e1b13e1b,0x3f933df21217c1e1,0x713df7613df2e72e,0xf723df7e2df17c11,0xf403df7303df7743,0xb3b0b542df71623d,0x827df20b3342a9b0,0x230b817df0e32424,0xb29b1b205502000e,0x2a24248b9b9b20b9,0x22f33df2b2135f1e,0x513df8b22771e211,0xdf8b0e2823df0b7c,0xdf441b41b41e2503,0x17df4117df3e4a96,0x927df4a27df41431,0xe471e1b13e1b7474,0xe2df18e2df114416,0x703df7704f643dfd,0xf1fe2df1e1413df7,0x922dfa33df210f2d,0xb48af71f23df1e72,0xf24346394f441b41,0x427474242414a47d,0x471b1b21b11b221b,0xe2df14410e42420e,0xdf121e17803df779,0x4221227271e210f2,0x4927df42c441b41b,0xe420e402414217df,0x1b221b1b21b17451,0xdf20b13e410e471b,0x1a03df72ed2df633,0xd33df22e1e33df21,0x1e2df72277224411,0x7df61311ab15b122,0x133411617df3113b,0xb1677df2b141422b,0xb2bab2b161810b10,0x141e14babab0b1b2,0x12b11913df2b1414,0xb59f2b1b03df4b0e,0xb2b774b20b2b212,0xa27df0e41b41b40b,0x242001e414317df4,0x410e475e1b104702,0xbe3fa33df0b0b13e,0x1243df0b1c03df70,0x41e70b7441e1221e,0xdf4b27df0e41b41b,0xf24200400e414417,0x1b21b1420450877d,0x410e42471b1b221b,0x2ebbe2df1422421e,0x343df21e03df7eb2,0x272722441e1221e1,0x8fca0df3b3bca0df,0x4b7df6643df341fe,0xe2717df3723df6,0xa33df4fd2df420,0x7df977df533df004,0xf1b2eca0df0550a7,0xb80dfca0df1bca0d,0x8f2424813df22e8f,0x2f3f2823dfce2dff,0x33df9c8fb80df90e,0x33df12f2df98bf9b,0xf2df3f2df2b12b12,0x80dfb80dff3f35f4,0xdffcb80df742dfb,0x5b183ffcc9f0e7b8,0x17df1c27df0e1ab1,0x14145210e01e15,0x12b2b10150551004,0x4bab1b2b2babab0b,0x2b1414142e136f11,0xbb33df12b2b16bf,0x4b8f2df2b2ba23df,0xb12b12122e1013df,0x774b82f4b0e0b112,0xe11e1b9e451ae42b,0x41e71b721b1e2121,0xe71e2121e15e413e,0xab13e24e12114bf2,0xf23df1c0f36f1ab1,0x1243df0b21623df1,0xdf2b10e212d33df2,0xdf1221914b155e33,0xdf2ab6c0dfab6c0,0xf6c0df26c0df996c,0x9ab6c0df2b2b6c0d,0x1219a6f4b4b6c0df,0xdf15bf21343df212,0x22121d8f22122123,0xb23df7f2df298bf9,0xf2df11f2b2bc23df,0x1313df94ba6f4b99,0xf38f92a6f9a6f20e,0xe42b92b9a42dfa6,0x430e42431e420e42,0x4240400e410e4140,0xe1b0e424400e4240,0x1b521b1e211b1e11,0x422e412e422e41e5,0xdf2e51e21e10e424,0xb3233e24e1211d43,0xb222b003e24df2b2,0xe22b1221df2b5b2,0xb22b2b11ef3df12b,0x52b0222b0b04df02,0x2b5b2b704df02b0e,0xb312bd93df1221df,0x32b2bfb3df4a3df2,0x2b9d82b2b112b2b3,0x2b221dfca3dffb2b,0xdffb221df221df0b,0xf2b10bc53df2bb53,0xdffb0bd53df1953d,0xe0b2bfb0b12b1a53,0x1b3474df139affb0,0x34433a64df1333b3,0x3773323564df310e,0x1333b15b1364df63,0x113bf0e1163df113,0x13b4b1810b10b3df,0xdf1133132e3b13b3,0x33363df10e311263,0x5df13c42df4b334b,0xf94df1335b35b3e8,0xc3894df310e31133,0x5b1794df63388339,0x11b3df10e32e15b1,0xb5b135b5b381810b,0xe31e1311380e5b15,0x330b3b63df39bf11,0x963df1463df83388,0xd42df86181953df1,0x5fe3095df984df33,0x63df13b5b15b3b10,0xf139bf3783df0e11,0xb5b1616146f1763d,0xb3b3b5b3b3b1e313,0x3df11e363b883b65,0x67e36181563df186,0x73df1aaf681c1df8,0xb5b35b5b3295df18,0x19bf0e13d63df135,0x63df830e830b30b3,0x83e5bde10e35e18a,0x2df2e802fe11e85b,0x3b33b3995df0b3f4,0xe39b4dfeb332233,0x335530230300e36,0xdf13b5b5b0b0c4df,0x312b2b130b10be93,0x3dffb0b89d80b0b3,0x63df0e3b0b0b3b0a,0xb1e30b30b0e30be,0x64f64f3360b0b60b,0x5df1e33b0e33b0e3,0xfd25df1e3785dfb3,0x30300e30d2e3e25d,0x9d3dbeddbed3e3b5,0x2b3dfdbedaeddba3,0x3b1e31e3bdbd9fed,0xfa1e33e3ba1e3ba3,0xdf2e2df573df373d,0x5f673df473dfa3e2,0xe3463df3e3273dfa,0xf1aa53dfa773dfa1,0x121a45b1b1bae16d,0x787882a921a0e141,0x3115b15b13d5df8a,0xb13b3df140f1131a,0x1a81e5b15b181810,0x52df8a811a10b3e,0x30b3026df0b0b323,0x4121df1b1b0b220b,0xb118e5df40b0e20b,0xb0e50b020020b0,0x121df5b5b0b1f5df,0xf5a3df0b37a0df0b,0xf2b0b1330b0b0c3d,0x11693df10b2bcb3d,0x93dffb0b89d80b0b,0xf121df0b0b121dfb,0x3df0bc73dffb121d,0xfbfb0b10b10b0bd7,0x273dffb1563df0b1,0x6df1a5b1b1ba1e0b,0x114411796df1a4fd,0xa0e7882a386df21a,0xf15b3b15b1286df8,0x5b15b5b15b11a73d,0xb3df1e131a31180e,0x1483df0b119b3df4,0x2e1a683df8119d81,0x811a0e10b114e2df,0x181b53df1293df1a,0xca5b92fa152df88,0xf1176dfc93dfa92f,0xa896df2493dfa83d,0xe83dfa0e1883df12,0x8ac83dfbcfa096df,0x92f1d83df40f840f,0xf973df92f5b92f5b,0x92fab5b92f11b73d,0xf5b92f92fa0c5ba1,0xf8892fcb5b92f92,0xdfa159f4e2df15b4,0xf83df1a163df18a3,0x383df283df1393df,0x3df1583df8140f81,0xf1a263df1593dfb8,0xfc73df1093df983d,0xa193dfa4b181d73d,0xdf40f840f8ae63df,0xdf40f840f840f373,0x11e32133b31b3252,0x34b6df313e36b6df,0x13b6df4b337733eb,0x2e3b113b3b113b5b,0x113bf0e140f113e3,0x1e34b1810b15b3df,0x15e2df0e1883df11,0x34b14b10b1893df1,0xb0e3352df4b3310e,0x7df6b6df333b0e31,0x6df0e3ab6df2e3eb,0xdf71e38b6df0e3bb,0x9b6df9a0df1e39a0,0x2b2b3b11e313b3b1,0x33e3b0b1e3b0b13b,0x14d2df11883df11e,0x34b14b10b1793df1,0x12b12b12b17e313e,0xffb0b9a0df4b0b2b,0xb343ab1b1b0b452d,0xb0e413130e6df10,0x200210b11441121,0x5b16c6df00b0e50b,0x114babab0b0b11ab,0x8110b2e1319a3df3,0x3df11183df4b119d,0x10b14b0e10b0e198,0xb34b0e0b473df4b1,0x4136b6df14e33b36,0x7b3323932e6df0e3,0x5b2e3b1e6df9337b,0xa83df3e33e3b5b3b,0xf2b6e2df2b493dfa,0xbb5f1c3df0baee2d,0xdf1e345fdbdb45f0,0x2b553df2b40f1a83,0x97f6b3df0b1753df,0x5f3310e3ed88ed0b,0x356e35b2e3552df4,0xb1e11e31e188e313,0x11e31e85b83e5b15,0xaf2e85e19e3133be,0xdf43322333b31b3b,0x33239363110e37b6,0xb0e3b957df6337b7,0xf0e31333e3b5b3b5,0xa9e2df593dfab83d,0xdf341df0e310e313,0x653df2b7a3df16a3,0xf7b3df0b1753df2b,0x41dfed88ed0bc22d,0xe121a15ba5badcf3,0x8020021a287df1a3,0x15b5b1f57df0a0e5,0x1a113a33e181e5b1,0x8119d8112b0e1a81,0x30b880e10b1063df,0x6dfeb3322333b33b,0xb0e300b30b0e38b,0x3bb67dffb33552e3,0xe3b0b5b3b5b0b0b,0xb1fa3df10bc83df,0xe2b12b15e30b0e3,0xdffb0b89d80b0b33,0xe33b0e3fb0e0b353,0x9b7df1e6df1e33b0,0x2e39b6df3b6df1e3,0x300e359d33377df,0x3ba1e31e3bb67df3,0xe3b0b3e3ba3b2b2b,0x2b2bd83dfa1e30b1,0xbeddbdbedaae2df,0x3df3e30b87fea3df,0xba2ba2ba2ba7e3a6,0x32dffb8b3dfdb0b2,0x212b4ab2b1b2b0b9,0x212b34312b0e1411,0x2b2b22b0b20e1313,0x12b1277df92b77b7,0x4e14babab0b12b2b,0xf4b0e132b313112b,0x12b12b159f11573d,0x33b35b30b0b2b12b,0xdf133ab7df2e6df3,0xd8330b30b3133ab6,0xaa2b2ba377df6330,0x2b2ba0e3b0ba2b2b,0x1139bf11e3a12b1a,0xba2ba2b62ba2ba33,0xb30b0b2b82ba2ba2,0xdf33bb7df9333b33,0x1e30b0e3bb6df4b6,0x33dcfb3020b30b00,0x3b5b0b3b0b0b3b00,0xdf10be83df3b3b5b,0x2b5e30b0e30b16b3,0xfb0e0b332b12b12b,0x32dffb0b89d80b0b,0x4ea0df1b1bea0df9,0xdf4893df0e21c3df,0x24e0dfdb3df11db6,0x3006b3df3eb3200,0xdf0d67dfebda3df0,0xdf00ea3df0e57a0,0xdf5bea0df5b2eea,0xe2df093df7a0dfea,0xfdb3df10e0b10b1b,0x63df37b3df31863d,0xab3df673df7a0dff,0xba3dfaa3df1c53df,0x1f53dfe53df2b12b,0xd88ed852df7a0df1,0x3cb7df2333b33b3e,0x360e3eb6df5b6df3,0x7dfe67df3200300e,0xe3b33b00335530f6,0x63df33b3b5b3b5b2,0xb3df1ce2df193df3,0x3b63df0e3e73df17,0xfa91df0e30b30b0e,0x32b12b1d53dfbb3d,0xfed6952dfa91df63,0xd9fed93f89d8a91d,0xf22b1e11df2b5b2b,0xb11fb6df12b2db7d,0x323522b0e02b22b2,0xe52b0552b003002b,0xdf0b2be11df002b0,0xdf5b2b2be11dfe11,0xb3df2b293dffbe11,0xdf12ba93df2b10ba,0x3df2b1083df2bf73,0x2b32b30bbb3df196,0x3dffb173df2babf3,0xb11fb1e2b10b177,0xe32b82bfbecffb0e,0xba1e31e3b7e350dc,0xb1e3b0ba3b2b2b3,0xb993dfa1e361e3b6,0x3fdb3df0ba3bf2b2,0xe39bf336dbdb60b2,0xdb62b62b62ba2ba7,0x6b0e348f60bdb1df,0xc6df6b6df333b0e3,0xb7df0e3ab7df2e30,0x1e345f7b1e320e3b,0xa1e31e3b9b7df45f,0xb1e3b0ba3b2b2b3b,0x2b493dfa1e33e3b0,0xf2c3df0ba853df2b,0x45fdbdb45f0b802d,0xba2ba7e3d63df3e3,0xb45fdb0b2ba2ba2,0x33b0e31b0e301ffb,0xe30d301e340e320e,0x553303230300e310,0xe35b3312215c01e3,0xb0e5213b5b5b3b10,0x2e1311e31e53b523,0x322e312e32121212,0x525525151215154e,0xdf30e246b1b1b6b5,0xe20e1346394f46d3,0x2e6b226b6b267763,0xf1e213d3df10e6b2,0xdf112e27d3df6d3d,0xdf7b7b6653df6ad3,0x11e2ed3df127bdc3,0x7b7b62e27b27b2e2,0xf7d3df2e21e6b226,0xd3df2ad3df66653d,0x67b7b61e2847df2e,0xe26b26b666b6b2e2,0x261e6b626b1e26b2,0xe2bc3dfde24d3df2,0x7bec3df667b67b62,0xf2b5e27b0e27b6e2,0xd0fd0f1b2b1b6bd0,0x32eb7df26e3df241,0xfcd3df32b48d3df1,0x2b00b2e23141d27d,0x10fb52b57b02b220,0xf16bd0f6bd0f122,0xf26b1d0f2b6b2bd,0x6bd0f6c2d0f9b6bd,0xd3df121216bd0f7b,0xdf1219d3df8d3df5,0x2121211d3df210f2,0xb1e3df2bbd3df121,0x3df2cc3df1753df2,0x19f7b19f2b12dffd,0xdf2b21fc3df19f7b,0xb19f122332df14e3,0x9f7b219f2b7b17b2,0x6b6bd0fd52df8b21,0xf27e3df20f2dfd0f,0xdf753df9d3df5d3d,0xdf2bd3df6d2dfdd3,0x9f7b7b19f232f2e3,0xbd0f6bd0f6b226b1,0xf6c2d0f9b6bd0f26,0x2d3df6bd0f7b6bd0,0x227b27b2e2bc3df2,0x7b19f2c12df3e3df,0x7b20d3df19f7b19f,0x12441e52df8b219f,0xb21b2441212574df,0x2634411b64df124a,0x64df62277220e123,0xf03e120e1ab15b11,0xab1201502210c04d,0x20e14babab2ab1ab,0x219e3df4b253f1e1,0x5df19cfcf4b0e211,0x19c36631e11e5bc9,0xb1594df69c1e860e,0x10102e12b2e15b15,0x181e5b15b5b01502,0x89cce3df1953df1e,0x9c88119c18be3df8,0xfbe4df5500062df8,0x3b0e55c05055d95d,0xe5c35df0e5f6f0e5,0xe5555df535825df0,0xf08df6f00e50e030,0xe5fe3df08b0f6ff6,0x502f3df03f3df00,0xd8b8bdd0d2f5fd05,0xdf6ff6f8df6ff6f8,0xdf6ff6f8df6ff6f8,0xdf8bc1f5f6f00558,0xf2df8b0f3df8b9e3,0x3df5505f3df058b1,0xe3dfa53df4f3df1f,0xf0e01e506f3df05b,0x12331ab21b20432d,0x34114331212a66df,0x277220e1232456df,0x211ab5b1656df4b2,0xe14babab2ab1abab,0x2210d04df03e120,0x1e121bf3df011551,0x21121c1f4b2cf3df,0x25b21b2162df4b0e,0x242c1214414e6df1,0x2211c0f12a2b76df,0x9b15b1086df82277,0xb25b12118f3df15b,0x3df1504df0e185b5,0x2210e04df01e19f,0x25e12af3df011551,0xf82df3dfb53df12c,0x62df80e211210f3d,0x37df18c1e11e5b2,0xe80e18c38caf6df3,0xb15b5b1df6df88c2,0xe12b6e181e5b15b5,0x155102210f04df01,0xf0e1104df7f3df01,0xc181f3df888c004d,0xb362df88c0e80e18,0x5e6df1d11df2b5b2,0x2b2b5b7df62b312b,0x2b03322b2bd07df3,0x11767df2b2b22b20,0x67df62b2b0d82b2b,0xb2bd11df2bd11df9,0xbd11dfd11df0b5b2,0x4df0b804df2121f,0xfb0b904df0e12b11,0xb0b12b12b2b4f3df,0x5502b32df02b0222,0x19b2e258ffb0e0b0,0x200e10e01e241224,0xab9bab9b1221200e,0x2009b219babab9b1,0x21e1212100e59b02,0x53df804df101200e,0xe50de3df202021c,0x1502100115f3df0,0xe22cf5255220e050,0x367df550e0352532,0xcf9b229b05025500,0x9b2cf2cf9b2cf9b2,0x2cf2cf9b2cf2cf,0x3df00e52cf09b2cf,0x2df2df3df253f2cf,0x52022020ff3df22f,0xd53df904df004df0,0xdf00e5000e2ce3df,0x3df1001604df06f3,0x542f00505005508e,0xb42246b1b1b6bd2f,0x200c07dfeb137dfe,0x26b6b1e01012e020,0xe01226b06b006b0,0xebe53df514df02,0xdf2bbe0122e07beb,0xdf4d1b2b1b6b0b0,0x14df32b411e2410b,0x4df9d2df2b237df8,0xb00111e0220e0371,0xb0df12210052b57,0xb0b0df16b0b0df6b,0xb0df210b0df2b2,0xb6b0b0df020b0df0,0x11211212100b0df7,0xb614df1012020012,0x7b020021f53df2b2,0xe01414df07b871df,0x871df0e012b021,0xfd2dfbd3b3bbdcaf,0x3df0032539a6df22,0xc010c24df2e0508e,0xd00bd00ebd1e050d,0xdf3f2df324dfdc0b,0x24df66024df00624,0x3df3e0dc000b0e09,0x3e0dfee0c24df8e,0xb2b1bbdbd2bccf0e,0x2b2724df42bbdbd1,0x5a24df32b4524df2,0x22b0e03824df22b,0x553e0dffb0010b1e,0x2b7ebd5c063f052b,0xbbd00bd0bbdbd2b,0xf124df0bdfbfbbd0,0xdfe14dfa14dfb24d,0xf2df2b2b424df224,0xbfb00b000bf14df4,0x2bf24df2b824df0f,0xb000bc14dfb14df,0xd14df0fb3e0dffb0,0xe0fb2b002b1e00b,0x2df003e0df03e0df,0x2055055c03e0df66,0x500105055c055010,0xdf5b911df1221050,0xf5b5b911df15b911,0x12911df00521911d,0xf434df12002e1212,0x534df0120021063d,0x2e15b0e11b0e1520,0xe1847df0e1837df,0x1e100e1510121010,0x5b625b1e21e1a66a,0x86861e202fe160e8,0xe43e25e18734df66,0x4846df1b1e41d1b1,0xdf01e4144f47df2e,0x45544045244045a7,0x1b661b1b1e45c01e,0x41e71b73e1b1e11b,0x76a6a1163df1e1de,0x68f2e75e1f34df2e,0xe2004ec4df26424,0xdf60b622339b63b6,0xe201c4df062eb4,0x64df2249b21b2055,0x312264df1624422c,0x3b2e54df62277223,0x2eb32238b69b269b,0x761e2144df662323,0x3b3b5cf706576d60,0x44df60e35cfbb3b7,0x65df4bf34df776ff,0x57655df4b7d2df7c,0xf65944df070b44df,0x44df75cf5cf63b5c,0xe7544df76054df7,0xfc44df64b6a44df6,0x3b3b7844dfb0f6bb,0xb35cf665cf33b7bb,0xf3b5cf5cf3bec3b4,0x3f44df6333b5cf5c,0xb74b644df73244df,0x4df7d44df7344df4,0x44df4b6363636344,0x4936df349e3df4be,0x424141434331b41b,0xe3431b31b374742,0xdf73377332323131,0x1b231b1b34224d54,0x42414142340e371b,0x7332323131324242,0xdf24422244df7337,0x2237ae40e31e4a36,0x3232313134241b23,0x1b1e21e11e422322,0xe25e12ae41e71b72,0x3b4c36df3954df33,0xf414143233b1b41b,0xe31b33747424254d,0x1b3b213b1b1be318,0xce363b773b623b3b,0x17121354df1d91df,0xe1daf62d91df726,0x114114211ab14114,0xe11b0e1414214114,0xbaba5e10e430e131,0xb1bab21e11babab1,0xe11b4b77ab4b2aba,0x4b74b7a2a454df21,0xf4b24b725e1344df,0x41b41b4246df24ea,0x204502004141420e,0xdf1213263421b21b,0xf7227722441e1964,0x71b1b21b1b42c54d,0x4df720e4241420e4,0x353431b2e4221144,0x131b4e31b339e434,0x15e31e71b73e1b1e,0xe434f2e75e106fe3,0x430e40c6df1e41b2,0x3e42c6e410e494f4,0x1e13e1b1e4b2f41b,0x4341e71b73e1b11b,0x63df1e19e414432e,0xdf2e7ebaa54dfa12,0x2e74e1b54df11644,0xdf3eb331e3bb62df,0x2002a0b0ba32357,0x23b333b1b33b2055,0xe32a332334230e3b,0x3377332313464df0,0x1b4221e323154df6,0xe4141402420e41b4,0xb21b1b427451e420,0x4320e471b1b221b1,0x44df72623634411e,0x4df7227722441e19,0x31b41b4227721104,0x427474242414140e,0x61b21b221b1b661b,0xe22e140e32344347,0x121e1f44df762e71,0x10e27271e21bc3df,0xa7df0e16133ab15b,0x22b1414537df0e1e,0xf87df1837df61414,0x6ab6ab13b61610b1,0x1131134b6abab1b6,0x1313554df6141414,0x2df62331e6d7f60e,0x1b41b464b67762c3,0x242001e4141420e4,0xe476e1b41b04702,0x2366431e414254df,0x1e7443e1b44df763,0x420e41b41b41e7eb,0x50a37df242004141,0xb221b1b21b1b4204,0x2420e41420e471b1,0x43e1d44df7632342,0xb11df63b62727224,0x437df6a67df62233,0x40024245260e062,0x11df3b3b05505560,0xf61b660eb11df6b,0x4454dfa54df32235,0x63df6654df624246,0xf864df1e60e23233,0x50f633a14df16153,0xb15b1b0f660e71e6,0x145210e03e120e1a,0x7dfc37df10040014,0xb1b2eab1ab0150d3,0x1354df0e14bab1ba,0xf1414141e1b54df1,0xdf864df854df754d,0xe1e44df4b6363144,0xbc62df4b4b112120,0x4526e46776d62df4,0x11e21b20e42447ae,0x441e71b721b1e21e,0x5e2121e15e412e42,0xe320e420e43e25e1,0x10e410e433442401,0xe42404240400e4,0x21e131b1b30e4244,0x344331e51b521b1e,0x30e424422e412e43,0x64df535532323131,0xb0e41b0e43e25e1e,0xe410e43344242e31,0xe45404240400e410,0x131e1b30e41b4400,0x31e71b73e1b11b1e,0x13135e412e433443,0xdf73773eb3274df3,0x21e62df2e75e1174,0xb62260013e4df661,0x3366eb226251df63,0x55022602c4df062,0x6094df1251df65b6,0x6d94df694df61661,0x94df0e680e633116,0xf6251df9c6251df2,0x6e7f9c3630b36350,0xc69c874df774df1e,0x6cf606566d600e69,0x4df66cfcb3b63b3b,0xb734df6145df4bf3,0xe30d784df6415df4,0xf74df060184df560,0xf66cf6cf63b6cf65,0x84df68864b6b74d,0x4df6c74df86584df,0xe74dfe0f6a94df28,0xcf666cf33bec3b4b,0x3b6cf6cf8cb3b836,0x6684df633b6cf6cf,0xdf4b84b4b8974df3,0x4df633a74df4b384,0x6d74df3463df3378,0xdf8484df8774df63,0x3b11b1f36df31be3,0x917121910e314114,0xf31310e3133b35b3,0xdf63388339c3b94d,0x331332e3b33b1194,0x4df4b1e3a84df331,0xdf9c1e1f62df4b97,0x14ab11b1221e1046,0x102f5df01e10b141,0x9cab5b5bab015022,0xe1e94df19c136631,0xbf84df69c0e84b63,0x14b0e19c0e14b2ea,0xa74df4b4b1563df1,0x3e15b2e19c4b114b,0x35b5e39e13135313,0xe15e360e85b63e5b,0x72df60e86808fe35,0xdf3aeb22a3ba3ba0,0x3055020020e3a387,0x494df32e3b333b5b,0x63388336313a1e31,0xd2e39c0e3a3884df,0x5b15b19c9cd74df7,0xe19c2e109c10b2e1,0x63633e186e5b8151,0x8f74df8866146f11,0x674df69c1e862e13,0x11b1172df69c8611,0x61566df4112114ab,0x3d27df61e1221441,0xb6ab13b617121913,0x31314b6abab5b66a,0x1e615f613131e10e,0x1cc3df161e1684df,0xb164b2e6d22df69c,0x97df10e31e15b15,0xba66aa66a61610b1,0x9bf131135e1865b5,0x3784df0e681e6a6a,0x5b15b1682e6a6a0e,0x19c003e1097df2e1,0xf5e186e5b018029c,0x4df886363661763d,0x72df860e131e1818,0xb11b16886572df62,0xdf1666df4112114a,0x1e12210e01e14e0,0x150e27dfeb10010,0xe14bab5bab5b2eab,0x631863df119c19c0,0x5e14b384df4b4b63,0xf63b66886372df4b,0x3366466df226c11d,0x10061215260e062,0xdf6c11df05505560,0xdf650f65b660ec11,0xdf363b84df161a84,0xfc94df4e639c3b63,0xf6b14df16161ce3d,0xe682e650f633c14d,0x12b2e15b15b1e0f0,0x7dff27df1200102e,0x84e5b10e5b015003,0xf11d84dfc84df7e1,0x3874dfc94df1963d,0x9c0e18484df88636,0xf8472df8811819c1,0xe150dae16886672d,0x63e5ba5b2b2b5bad,0xe19bf00fe160e85b,0x682b62b862ba2ba5,0xb0e11b0e178f60e8,0xe3110d10342e1415,0xe15101210100e12,0xe15b1135b5b31e10,0x131e55b525b0e520,0x32353133133be131,0x2e122e11a4df5355,0xb0e11b0e15525525,0x3142e121132e141a,0xe15101210100e1,0x1e16bab66abab1e1,0xb6bab62abab6bab2,0x623af6208fe164b7,0xe14b6a4df664b64b,0x500872df624b7b25,0xb0e55c050556d6d5,0x45df0e57b0df0e53,0xf0e50e0315df0e53,0xe3c45df0e5f65d,0xdf7b0df03b7b0df,0xf00e58a4df08b07b,0xa4df00ba4df0ca4d,0xb3bdd50504c4df5d,0x7b0df667b0df33b8,0x53b7b0df3b7b0df3,0xb368b6357b0df005,0x58b5f2df8b9a4df8,0x74df636aa4df3500,0xea4df05030e0337,0x4ce6df323b21b255,0x23312756df132422,0xb3b3256df8b22772,0x3230e3b23b323b33,0x3020033b4df30b0e,0x321e324b4df03355,0xb21b261e25b4df1e,0x41e29e6dfeb24429,0x2141f242c0e24424,0xe21122c86df186df,0x3beb976df8b22771,0xb3b0b4dfeb9b9beb,0x20b8b9b9b29b9b2e,0x5c4df0eb0e23663,0xb4df0eb0e5eb00e2,0x6b4df0e20b22eb22,0x9a4df8b2a22e63df,0x8b2e28b4df27b4df,0x8cde6df13b5b5b3b,0x6df138cf67df38c1,0x8c0e88c8c3318cef,0x3b333b3b37f6dfbc,0xf2df6b4df3eb234e,0x2306c4df03360e36,0xb3fa4df03355302,0xfaa4dfbc3e38c0e3,0x65b668c8c68ccb4d,0x16616ee6df1081df,0x7df162bfa7df2b6,0xdf6622b202b0112e,0x7df0e60d0e633127,0x1df0b3b66081df32,0xe630b3262ebfb608,0x260b0b33660b3630,0xb605502d32df0602,0xf227c0df52552660,0x1525120e0252fe6d,0xf05025500027df55,0xb7c0df9b229b427d,0xb0b7c0df9b7c0df9,0xf007c0df7c0df9b0,0xe57c0df09b7c0d,0xb4df2144df25b4df,0xf27f2df0b28b4df7,0xb4df200bb4dfab4d,0xdf0b0bcb4df05201,0xa4df3003db4df874,0x500e2ea4df00e507,0x6b1b1b6b50e05005,0x1eb077df1004224,0xb026b6b1e030eb1e,0x20e00e26b06b006,0xeb2007b3e0eb0e,0x1b61b6b8cf65e0eb,0xe03eb1e2468cf4d,0x2df6177dfdc4df16,0x321e0221cc4df9d,0x8cf6b226b0056560,0xf6b8cf6b8cf668cf,0xf028cf008cf26b8c,0x2622eb08cf7b6b8c,0x7b2020022eb2eb2,0x1e026f63df6bc4df,0x2ac4df06771df602,0x7b0de3df20fc4df0,0x72df00771df0e07b,0x1001221cd5b5bcd9,0x4df2e0507a4df125,0xcd00ecd1e030fd,0x9f2dfad4dfdc0cd,0xcd4df0bd4df4d4df,0xb2b6d4df05d4df00,0xe0fd4df7a4df1e02,0x9c0e00e4df0e0dc4,0xcdcd61e0b72df4e0,0xdd4df46cdcd1b61b,0xdf160e048d4df262,0xe0263ed4df2651e4,0x3ecd0056560039c1,0x9ccd00cd9c3ecd66,0x67d4df0cddcdccd0,0x2e4df9d4df2d4df6,0x9c009c3d4df8f2df,0xe4df6ed4df0dcdc0,0x61e09c6173dfabf4,0xd4df06971df600,0xdcdc09c009c1d4df,0xa72df00971df0600,0x7b93e3b66f366f36,0xdf99a9dba37b397b,0xe33b0e3961f9eb5,0x3275df3e376f333b,0xb530300e3f35df0e,0x3b1e33b3b7b7b3b3,0xdf2e33e3ba3b3ba3,0x7b9abf2df7ba3244,0x8b2e3974df2e37b9,0x809b05df9088ba9a,0x9f2d9cb99f9ee4df,0x92f4df1e897b7b99,0x9f8952f95d5df998,0xf7b99fcb3b83bcb9,0x8755dfa3889f4f4d,0x12f0f4df83a734df,0xb7b99f4b59080958,0x9f0ccb99fa4b99f7,0xf9999f8b8cbcb8a9,0xdf4b3f4df7ba8b99,0xf4df7b0f4df8a344,0xf4df9a8fcf2df4b4,0xa8aa8fe4df7b97b1,0x5df5008b8988ba9,0xf0555c500346df5c,0xb0490df2d06c490d,0x4df0ef4df00e5907,0x3f5df5005df00df,0x490df0e53b1e505,0xe530e5855df5350e,0xdf1e5485df375df1,0xb7b6c0e5a25df925,0xf6c490df490df6c7,0x490df6c490df490d,0xdf00556c490df6c,0xb444df7b9f4df549,0x2df7bbf4dfaf4df7,0x5f0e055fe4df7bef,0x73dfff4dfcf4df00,0x5df055005a74df2,0x86f386f33e3b5501,0x21fdba373721fdb7,0xf21f856dfdb21fa,0x3b7333b33b0e3db8,0xba3b3ba33b1e371e,0x5df3e3860df333e3,0x300e3a05df0e347,0xa74b72e3015df353,0xa5e39f4df7e05df7,0xc05c5c0c1faf05df,0xf56df5c5c690df5,0xe75c00f56df5c0,0x5c0066df005c05c,0x7690df93b9690df7,0x7690df99690df73b,0x690df3cbb690dfdb,0xf690df4becbb4bbb,0xe0bb690df00690d,0x9d05df739576d937,0x5df9cd2df7575df,0x7215df97591e0579,0x4b900797979544df,0x4df00db4bdb115df,0x12facfe3df004b8a,0x15df0712f12fbbbb,0xae6df376df045df6,0xd05df75c934df0ac,0x15df81e7ac715df7,0xac915df8ac325dfc,0xfe2fac586dfd15df,0xf12f3bbb12f7a15d,0xe4dfce4df12fbbd1,0x712fbbbb12f73b7d,0x12f8a12f0cbb12fa,0xbb12f12f812fcbbb,0x7a2fb8f7bb12f12f,0x83af34df7f55dfa3,0xfe15df5799f0f4df,0x5df07085df0225d,0x5df7805df5605df7,0x4ba644df7625dfb1,0xf8b8f7725df425df,0x7f15df515df70f4d,0x815df8bf4dfaf4df,0xfa025dfa8373dfaa,0x8525df125df89a4d,0x6b0df00f3df532df,0x5006b0df6b0df0bb,0x5c500be6df5245df,0x35df00e5709055,0xdf53b0e50505004b,0xdf6b0df7997556b0,0xb6b0df6b0dfbb6b0,0xdf00554becbb4bb,0xe5165df5350e056b,0x4df0e5775df0e530,0x9515df797970e55f,0xe0235df01f4df97,0x4b473df135df4b55,0x5c05c5c050055005,0xf56df5c005c004cf,0x7b5c5cf56df5c5c,0xdf005c5c03f6df5c,0x7b7b4cf6c05c04f6,0x7b3b7b4cf6c6c4cf,0x3c6c4cfdb3b6c4cf,0xb6c4cf6c4cfdb4cf,0xdb0e08b4cf004cf8,0x54df744df885df7b,0xb003df7b715df7b0,0x6ddb57b3db7b0097,0xf7be35dfd35df37b,0x7b153df053df975d,0xfdb57b1e059ee4df,0xb008bb74dfdb445d,0xfdb4b3e3b8b008b8,0xdb83839d39d34b90,0xfff6dfdb90f890f,0x33b0e31e3bdb81f9,0x3b81e3b833b3e33b,0x174df3d55df0e33e,0x15df80e3745df1e3,0x5df4b8103df4b4b8,0x374f2e3cf4df4b54,0x4df53303185df01e,0xa4df6e3845df33ae,0x5c01f3df8645df8a,0x5c05c0790df5c05c,0xdf5c000e8a07df0e,0xc0b07df005c00a07,0x790df84beccb4b05,0xfa3b8790dfcb3bcb,0xf8a790df0ccb790d,0xdf8790dfcbcb790d,0xb790df00790df790,0x4be55df4bd05df8c,0x45dfaee4df8074df,0xdf4b4b915df8a4b9,0xa38df4df004b8203,0x45df0580e03a586d,0xdf8e4df00285df0a,0xb45dfa89e4df57e4,0x8ba4df00ac74df8a,0x3b03b3b02f3df1e0,0xf3170df3db08b03b,0x500a0db0353170d,0xe33b33b0e31e3b05,0x3b0055a3b3ba33b3,0x3e64df3065df0e35,0xa503df8ba0e38b1e,0x3b75df0e30e05005,0x4df2e35331a4df0e,0x2e05005330e030d7,0xe050000f4e0421df,0xfdb52e0503c99dd8,0xfdb421df3c3c421d,0x503c421df3c421d,0x9844df9db52e052e,0x52e09603df9a15df,0xe050e050e050e030,0xe74dfdbf45dfdb2,0xd63bd80df61e052e,0x96885df7b6d80df2,0x656067b7b6215df,0x6945df6265df66d6,0xb7b6c991f6b57df9,0xf66d80df33b3b7b3,0x63b6d80df6c3d80d,0x3bd80df3b3bd80df,0x3bd80df8b3bd80df,0x63015df33bd80df9,0x5dfb15df2e3f44df,0x3f4df7b803df7b62,0x44df860df67b97b9,0x3684df636745df3f,0x55df955df8b6368b,0x75df6c55dfb55dfa,0xfc3dfec3dfdc3dff,0x90659734df60d3df,0xbaa0df08b998b560,0x8b0aa0dfaa0df0c,0xdf5e65df5000e54b,0x365df0555c500c67,0x4b8b8b4b05050080,0xaaa0df0ccbaa0dfa,0xdf855aa0df53b0e5,0x558aa0dfcbcbaa0,0xe5a4b8ba5aa0df0,0x4b855d43df5675df,0x5a75df535500584b,0xe50e050058aa8553,0xc5c0550e0465df00,0x3f6df5c055f5c05,0xdf5c005c009d1e5c,0xdf00a07df5c5ca07,0xc55f3c55f05c0477,0xfdb55f3c3c55fdb3,0xc3c55f55f3c55f55,0xb3c55fdb3bdb55f3,0xdb3c55f0055f55f3,0x15dfdba44df265df,0x903df075df325dfc,0xfb25df2f4df113df,0x2dfdb975dfdbc25d,0x35df7f4df6f4dfcd,0xf175dfdbef4df000,0x584df084dfdb385d,0xdb6ddb3db5db3db,0xe0365df0e0ca4df0,0xb1e05d65df3f3df1,0xb989f2d96c89f95d,0xb9075df90e7b97b7,0xdf907b975df7b094,0xb962f9087df99e45,0xf6c89f89f4b7b7b4,0xb4bec6c4b6c89f89,0xb4b89f7b3b7b89f4,0xb4b8b89f9989f8b3,0x25df425df4b7b4b7,0xf7b4f4df7b4bf4b7,0xf4b7b97b94f4df99,0x7b34b4b573df875d,0xb6a4df4b37bf75df,0x94b4bfa2f4b8b998,0x6f657b0907b598b9,0x445df6c6fc6f63bc,0x75df60d0d6115df6,0x606b45dfa6385df1,0x97dfc75df66d6065,0xf3bc6ff45dfb3f62,0xba3c6f66c6f33bc6,0xac6f63b6c6faa0c3,0xc6fc6f3bc6fc6f3b,0x3df875dfa36633b,0xf6f75df6f25dfaab,0xf135df8f4dfa7d2d,0xdf33ff4df33fd75d,0xf74f6784df633845,0x75dfa0e36363784d,0x560a065a4f3dfae,0xdf0e000f0e000f0e,0xe0500066df0e04f6,0xe0b07df0e0477df0,0xfdb3c9900f2e05c3,0x3c00fdb00f3c3c00,0xf2e000f03c00f,0x5df9c44df9db3b2e,0x5df2e09d03df9d1,0xb205df2e0435df00,0x2e0284dfdbc75dfd,0xf2e06d2e030da4df,0xf5e0114df2e0565d,0x7a7df5e053e0fa0d,0xfa0df6c7b7b6c9e0,0xa0dffa0df6cfa0df,0xcfa0df6cfa0df6cf,0xfa0df2e0fa0df06,0xd44df7be05df3b2e,0x7be03df7bf15df7b,0x545df053e0235df0,0x384df673dfd75df,0xdf2e0ac4df2e032e,0x14df2e0865df05f3,0x5e053e05c0df5e04,0x5c0e056e08a7df,0x5c0df33b93b5c0df,0xf3b5c0df35c0df66,0xf2e05c0df03b5c0d,0x5df36633b2e05c0d,0x635df2e09c8f902,0x3e0306363305df2e,0x965df06f3df3e05,0xe80df5e0d14df2e,0x80df6e072fae053e,0xdfe80dfd50df99e,0x80dfe80dfd50dfe8,0xd50dfe80dfd50dfe,0xe80df0d50dfe80df,0x5df3b2e0e80df2e0,0xdf125df9e44df9f0,0x9313df013df9525,0xdf0735df0105df2e,0x5df0405df2e0835,0x773dfe75df645df5,0x30ea4df2e0484df,0xdf00d4df2e0155df,0x2e053e0465df01d4,0x5c0550502055055c,0xb229b05050050503,0xdf3bd71df33b3b33,0x32d71df00523bd71,0x3df2b85df3154df2,0xdf3c85df32002251,0x11e5b20022003884,0xe8331e11e3038c1e,0x335b5b35f6df88c2,0x33e1311383e5b15b,0x2e3795df8c1e310e,0x86e313495df83355,0x5bc72df88c2e81e1,0xa7df3795df31e13e,0x1595df2e81e11e3c,0x35b3e35b35b0e31e,0x10e31e85b815b1e1,0x51e312e37e13e313,0x8e3133395df81e35,0x21641df525521e18,0x5525521251325312,0x641df133b5b31221,0x641df51641df5b5b,0xdf32122e131231e5,0x1ae4df5355313695,0x53831e11e85b8515,0x875f1e81e13382e3,0x5b3e35b35b0e31e1,0x310e33e5b15b1e13,0xf01e312e37e13e31,0x5df495df33031a5d,0x85c01e15e313339,0x5c058010803c0df8,0x5c00a7df0010803,0x3b5b3c0df31ab5b1,0x5b5b3c0df133c0df,0x3c0df3c0df13c0df,0x1f95df35b3c0df00,0xa5df3e95df002e13,0xdf001fa4df003130,0xb41b1e41d41b47f3,0x1b73e1b11b1e11e1,0xdf0e42b5df3e41e7,0xdf5b5df1e41447a5,0xba5dfaa5df1e49b5,0x5df71e41c0df71e4,0x6e412e4fa5df44ca,0x973df1e11e48a5df,0x4df2e7ebada5dfa1,0xf2e74e1ea5df11ce,0xb2a5df41b1b4d72d,0xdf15b1b11b634df1,0xf4f85f1b4a5df3a5,0x1c0df775a5dfbb1b,0x146a5df43b5df41b,0x749a5df46b5df414,0x3df4b5df0b5df174,0x5df1b5df1b73dfa7,0x71c0df0b4df14f7b,0xde4df1c0df71c0df,0x81718f3df18b5df1,0xc0df71c0df71c0df,0x335b0e31b0e3faf1,0x39a7df01e312e31,0x5c01e35533035233,0x5b1e21e11e3121e1,0xce3be13e31e85b82,0x50e31b2e33e25e18,0x1e1421e400fe3433,0x34331e71b721b1e2,0xb21b4e25e19e47ce,0x14494f42a47df421,0xdf722773e212121e,0xa5df41b6b41b4476,0x34471b1b21b12446,0x244fb5df2441434a,0x24bb5df7447b7442,0x127a77a120e410e4,0x3fb7df136b35b322,0x2321e312e3677df1,0x1216e6df7b338833,0x4140e6b26b116b1b,0x7121213e31131331,0xb0e322127b2e37b1,0xe357b332336b0e36,0xe36e6df0e31f6df3,0x3e6b1e26b2230300,0xe26b1e2a6b6ba1e3,0x337b2e35e2322e32,0x31e25e33e2a7b7ba,0x2311315e3236b36b,0xf7b33811df7b3323,0xb6b1ba6ba26b1f6d,0x24242231330e6b21,0x27b77a3e2337b6e3,0x132b0e3633b35b32,0xd8330b3397df3113,0x1ba3b3b2f6df6330,0x242431331e3b1b3b,0x33c91df0e31311e3,0x2dfc91df977a2a92,0x7df0e3233b33b3f7,0xdf9320037e6df357,0x3b23b00335530ce6,0x3b3b1b3b1b3b3b23,0xe3a84df324243233,0x4df1912990e32320,0x9977b79960e233e1,0xb20e1229b25b261f,0x228e6df1220b7df2,0x20030023235220e0,0x9b002255200f6df9,0x1218b91b91b9b922,0x2cb5df941e2354df,0xb92d4df393290e24,0xf90e2110e2121998,0x3525e36b3397790b,0x1e26b2be3fb7df2e,0xe6b626b1e2a6b6ba,0x600fe27bce323361,0xb0e31b0e33e26a7b,0x77df3e340e323033,0x303230300e310e37,0xb3342245c01e3553,0x3b0e5213b1b10e31,0x1414341e31e53b52,0x22e312e324242424,0x25525151215154e3,0x4a4f47df4a1e1b55,0x2140f1a1e13e494f,0x76df7a2e72a686df,0x47a5df41b3b41b42,0x4a330e471e1b11b4,0x4cc5df9c5df4411e,0xdf7446c5df5c5df4,0x1e4a47c5df7449f0,0x771a0e13c5df0e41,0xe3182df718c5df7a,0x41e321e33b0e31b0,0xe310e30d3e30c6df,0x1e3553303230300,0x11e343b1b1b3b45c,0xb1b3b3b13b5b1b3b,0x31b3b773b3b1b3b3,0x4ac5df414143342e,0x8e312e374744c5df,0xf3df1bc5df19f0df,0x9f0df79f0df81719,0x6df0e211bf9f0df7,0x2121212121220121,0x21201220102212c,0x10e27d5df226b2e2,0xe20e121229d5df22,0x6b1e216b6b11e6b3,0x7b1e210b0b13e6b2,0x211d5df21fe4df2e,0x5b15b13e27b17b12,0x2e1a330e1837dfa1,0x1ba81812121766df,0x485b5b25ba211b5b,0x1e20e140e1411212,0x12212d5df8a78788,0x2e122a0e8221124e,0x66df2e141454141b,0x1e1b427e44e12117,0x3fe41e71b721b1e2,0xf2e71e21e425e420,0x110e48e13e20f4d,0x4ab0e1400e101101,0xab1e21e11bab1bab,0xd5df141b4b77ab92,0x411421e141141148,0xf4df974b791e23e1,0x15b15b14b4e25e11,0x61812120e13a1a5e,0xb5b21b5b1ba5ba21,0x25e1422141122185,0x1e240e1a0e8221e1,0x63115b15b1228778,0x97df1fd6dfa0e131,0x5b1ba5b161810b14,0x22b142e1a80e5b1b,0x1a80e1a0e10b1e14,0x82df887782a9281a,0xb7df623229b23b23,0x2241f2966df3226,0x920010021215220e,0x9b9229b02503e6df,0xe2454df28b91b91b,0x2e24219422813df0,0xdf19120e98b90e2a,0x997870e90e2a2f14,0x37df0e15b15b152f,0xe1c0f11866df17,0x101504e6df912001,0x285b1b5b1b5b5b22,0x2140e141d5df25e1,0xe1983d4dfa9a292,0x78482df80e211212,0x22122312216b2187,0x21eb7df0e2122313,0x6b6ba2121212194f,0x1e216b6b11e26b2a,0x1e21aa1e13e6b26b,0x17b3f4df7ba0e7ba,0x21217e211d3df2e2,0x5e15be13e27b17b1,0x5b1e2125e1a5b5ba,0xe20e123e11e85b82,0x1e12de14f4df2e81,0x1045b0e11b0e13e2,0x30e1937df131441e,0x15101210100e10e4,0xe11b5b1ba411400e,0x141e55b525b0e521,0x1414141414414414,0xe15f4df2e525522e,0xca5ba5525521e122,0xe132b131632b2b0,0xc68860ba597dfa4,0x2b661e0ca0c6ba0c,0xb8d2df2b122b212b,0x2a921ea0e1a1a0b0,0x2582dfeb1df9a7ba,0xdf231e26b0e21b0e,0x2677df21130e1837,0x25200e20200e2413,0xa6b6ba10e26b100e,0x3e6b26b1e216b6b1,0xdf12112554df1221,0xa121212212211913,0x4df7ba7b7ba1e21a,0xb4e27b17b121218f,0xdf342a37df421b21,0x1e1b56df12132556,0xb4156df722772244,0x71b1b21b1b2441b1,0x55402004141420e4,0x2410e4242e5df044,0xb0e2119f4df720e4,0xdf242877df421b21,0x1e1d86df121a2c76,0xb4076df722772244,0x22449a5df41b6b41,0x5df0e471b1b21b14,0x5df044144c5df40f,0x5df044554022404f,0x20e421441424240e,0x4df7c73df12420e4,0x2c0e2113e5df21af,0xdf2ceb5b0df6b21b,0x2c2c2b96df2c24a6,0x28a6df5a6df2c0b1,0xc7b22c720e42c12c,0x8a5df1b5b0df1b42,0x11b5b0df1b5b0df4,0x215b0df0b1b5b0df,0xdfbb25b0df9b1b2c,0x45e5df41b2c775b0,0x6e5dfeb42213c5df,0x2c7042c2046f5df0,0xdf11e5df0fd5df74,0x2c21d73df0b0b4e5,0xbf4df2c72c72c22c,0x2c22c12c7e5df0b1,0xab2c8b22c720b171,0xf18c33118cab5b5b,0xbf6df0e31212637d,0xb3e1307df18c138c,0x1bd6df4b8c0e84b4,0x4b1eab1abab1ab1b,0x8c0e14e5df0e1414,0xf5df01e10b14b0e1,0x95df011551022105,0x4df4b4b0e1ce5dfe,0x5b5b0b8c4b114bcf,0x60b34e0df0bc41df,0xb1266df30b67b7df,0x6df10b2b1b7df2b0,0xb2e97df2b0b2a2ea,0x80b6115c6dfa0b22,0xc41dfcd6df60b80d,0x1dfc41df0b1b0b1b,0x9e5df0b40b0bfbc4,0xfbfb0b10b120b242,0x4dffb0e10b1ce5df,0xb055020021e0bff,0x20e07e0df525520b,0x5125511552b37df5,0x50255000e1fa6df1,0xb7e0df1221dd6df0,0xdf10b0b1ab7e0dfa,0xb7e0df007e0df7e0,0x1212100e57e0df0a,0x15bf117e5df3e5df,0xe5dfae5df411d5df,0x1200ed5df2400b,0x4df00ee5df10b0b1,0xe2105df00e504d,0x253009b23b22e015,0x1e0aa6df2b77df23,0xb0229b1e05020402,0x29f5df628b06b009,0x8b0020e025e0200,0x24df00cf5df20e,0x21b0e2a3f0e07b6e,0x230e252320e06b0e,0x1e02210e2c77df21,0x25c0202255220042,0x26b00225e6b1e26b,0x22654df1e201e6b0,0x220021e02e2af5df,0x73dfdf5dfbf5df00,0xe7b002002b84dfe,0x20ef5df020305df0,0x5b220020e07b7b02,0x66df2e37df2009b2,0xe0502c0f12255211,0xb029b229b1e04012,0xdf2ff5df8b06b009,0x2506df306df22754,0xd5df022e02d8f2b2,0x6df28e0706df01e,0x20e0108b5d4df008,0x1b0e21e0682df4e0,0xf37df2320e06b0e2,0x24212255221130e2,0xb100225200411e02,0x216b6b12e6b11e26,0x6df101e6b026b002,0xdf2122854df12200,0x16bf2121606df406,0x7b12200221e0212,0x21f73df906df10,0x2001405df00e7b02,0x20020e017b0]) b1h b4j b4k rfl (by decide+kernel)
def b20:=[b0e,a6h,jC::a0R,j2::a9d,j2::b0::d6::zX,a8X,l4::a50,a6p,aJ::a5U,jF::a9k,bJ::a6J,a7l,b0::nO::a0S,b0::l2::a56,b0::l2::a5X,[b0,l2,c9,b6,d0,c8,eB,d2],b0::l2::a6b,b0::l2::a5W,b0::l2::a51,b0::l2::a5D,b0::l2::a0Y,b0::nR::a0S,b0X,b0H,b0::cR::a0S,b0::d6::w5::zI,b0::d6::a1F,b0::d6::a6X,b0::d6::a6L,b0::d6::a56,b0::d6::a5X,b0::d6::a7k,b0::d6::a6b,b0::d6::a5W,b0::d6::a51,b0::d6::a1s,b0::d6::c9::b6::vG,a9J,a97,b0::d6::a2g,b0::nV::a0S,b0::z6::a0S,a8Y,b0::i8::a0S,a57,b0::w1::a5X,b0::w1::a0S,b0::w5::a5X,b0::w5::a3P,b0::hF::a0S,b0::cA::a0S,b0::y2::a5W,b0::y2::a0S,b0::l5::a51,b0::l5::a0S,b0::l5::a0Z,a6K,b0f,b0::c9::oB::zI,a6T,b0::c9::a1f,b09,b0::c9::bD::zI,b0::c9::jU::zI,a92,a7h,b0::c9::g8::a0Y,b0::c9::g8::a0X,b0::c9::g8::a09,b0::c9::g8::b6::d0::xL,b0::c9::g8::a0V,b0::c9::g8::a0Z,b0::c9::g8::H5,b0b,b0::c9::g8::zQ,b0Y,b0::c9::hK::zI,a9K,b0::c9::oN::zI,b0::c9::s7::a0X,a9Z,b0::c9::eQ::zI,b0::c9::oO::zI,b0::c9::jW::a09,b0::c9::jW::zI,b0::c9::o7::a0Z,a9F,b1a,b0g,a6V,a6F,a9f,a9G,b0::c9::a5w,b0h,a9H,b0::c9::b6::o4::zU,b1b,b0::c9::b6::o4::sN,a6E,b0::c9::b6::oY::sN,a9w,b0::c9::a5J,a93,b0::c9::b6::h4::zQ,b0::c9::b6::a5N,b0::c9::a87,b0::c9::b6::s0::zQ,b0::c9::a5K,b0::c9::a5P,b0::c9::b6::pC::sN,b0::c9::b6::dY::A7,b0::c9::b6::dY::sN,b0::c9::b6::p3::zN,b0c,[b0,c9,b6,d0,pF,c8,d2],a9L,a6U,b0I,a9M,a6c,b0i,b0::c9::a2C,[b0,c9,b6,d0,eW,c8,d2],[b0,c9,b6,d0,pK,c8,d2],[b0,c9,b6,d0,pL,c8,d2],b0::c9::b6::d0::s8::sV,b0::c9::b6::d0::s8::sR,b0::c9::b6::d0::s8::sT,b0::c9::b6::d0::pM::sV,[b0,c9,b6,d0,s9,c8,d2],b0::c9::b6::d0::zE,b0::c9::b6::d0::g7::zG,b0::c9::b6::d0::a0F,b0::c9::b6::a5L,b0::c9::b6::d0::a0L,b0::c9::b6::d0::g7::vZ,b0::c9::a5O,b0::c9::a5Q,a9N,a94,a95,a6a,a5Z,[b0,c9,b6,d0,c8,kL,d2],b1d,[b0,c9,b6,d0,c8,eB,d2],a96,b0::c9::b6::d0::xL,b0::c9::a3K,[b0,c9,b6,d0,c8,0xffffffccffffffcc,d2],b0::a7d,a6e,b0::c9::b6::d0::xM,a6M,a9v,a6o,a6d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5g:LevelN true b1e 8 b20:=levelStep_fast (nl:=1511) (nx:=b4l) (decHints b1k 12819 [0x6df2d06df29b29b2,0x306df2316df2b210,0xdf2e0ed5df0506df,0xb37f1e02d6df0706,0x9b2b2b37f9b37f9,0xe06b2e037f2e037f,0x4df2b2ba06df0dc1,0xc06df01b4df2e0c8,0xf1e0dc006d4df2e0,0x882dfde023e0f06d,0x2e06df26b26b25e0,0x416df016df2206df,0x2002606df406df2,0x7f6b37f6b37f027b,0x7f0037f26b37f6b3,0xdf037f7b6b37f023,0x4df083df116dfb06,0x7ba71df7b02002d8,0x7b7b02002505df0,0xc0782df00a71df0e,0x55c0550402055055,0xdf42240505001050,0xb1b11be71df1be71,0x24242e71df00521a,0xdfa16df120041414,0x21b2200120021183,0xdf242c421e40421b,0x441e1c0f121a2d76,0x41b4c66df7227722,0x1b1244aa5df41b9b,0x26df0e471b21b1b2,0x6df21e4145c5df48,0x2226df744552e4b2,0x2283df12c25e4144,0x211705df72a526df,0xf72277221e1626df,0xf41b1b21b1b2982d,0x42c1e4ba7df4b26d,0x1626df11a2426df2,0xb0e4326df727720e,0xba5df41b45e0df41,0x11b1e11e1b41b3e4,0xe4926df3e41e71b7,0xe4551e41446c5df0,0xe4726df44126df71,0xe71383df1e15e412,0xdf525521e1605df2,0x12551525242245e0,0x5e0df42245525525,0xb5e0df11b5e0df1b,0x55e0df515e0df5b1,0xf12424141424241e,0x5df2e51483dfa26d,0x54741e71b7515180,0x71e17934df1e71e4,0xa0df41b0e47d3f1e,0x41b3e4ca5df41b4b,0xe43e1b11b1e11e1b,0x447c5df0e4536df3,0xdf4404836df01e41,0x4236df44126df226,0xdf1e1fd5df6e412e,0xf11eba036dfa1583,0xdf7075c00e1136d,0x5c0047df704070ba,0x5c01a7df0010707,0xdf1bba0df41b1b4,0xdf5b1bba0df11bba,0xba0dfba0df1ba0,0xdf4636df41bba0df,0xf00336df41414bb5,0xf736df11e5df0e5d,0xb4df00436df1683d,0xe11b0e1af3df0012,0x10d133441e1445b0,0x5101210100e12e31,0x1b5b345b0e1400e1,0x5b1b5b5b1e135b5b,0x6df1388775b81b5b,0x41414144144314e3,0x3d36df3133133141,0x1a05df838733b4df,0x1b2a82df8787886e,0x31e11e31e40321b2,0x1b3f46df72277223,0x4371b1b21b32431b,0x3552e320e31310e3,0x1e3440e34146df73,0x31e71b706f70e211,0xf1e71e13e31e4537,0x1e4331b31b0e37f0,0x3e1b1e131b1e341b,0x300e310e313e3433,0x35e42e343146df30,0xdf0df7075c01e15e,0x107035c05704070,0x41b1b405c02a7df0,0x3df0df3b1bdf0df3,0xdf0dfdf0df1ab1b1,0x4646df31bdf0df00,0xdf32e5df00414143,0x14b4df00313746,0x1b31d31b0e3bf3df,0xe341b1e433ab5df3,0xb73e1b11b1e131b1,0xf01e312e34331e71,0x553303523303aa7d,0x1be39e43e35c01e3,0x31b1b3c82df2e75e,0x1b221b31b1b34224,0x36df20e34371b1b2,0x337b733232313139,0x14142e3434646df7,0x2313134324242424,0xe1015df733773323,0x27271e212d3df121,0xba3b33b133b5b30e,0x310e3131e3b1b3b1,0xb3697df3f36dfa31,0x31746df6330d8330,0x56df1310e314140e,0x2a956df21e34b33c,0xb1b3d82df4b4b77a,0xe34375e1b31b431,0xc7302232001e3131,0x15e33e40e340033d,0xe7092df7eb77333e,0xb2441b1b4f0f7eb2,0x471b1b221b1b21b1,0x6df242004141420e,0x4144240044554024,0xe05df7eb3232421e,0x3b3b3272722443e1,0x1b3b1b1e3b33b3b3,0xf3d77df0e3633b3b,0x355302232003d36d,0xc56df24240e32003,0xfa56df90e32321e3,0x124df1956df1cf3d,0x1f6e82df891df633,0xf21f71f0e7891df2,0xb1b3eab11ab5b180,0xe03e120e14bab1ba,0xdf10030013135210,0x115510546df446,0xf1414143e1e56df1,0xdfa56df006dfff5d,0xb7d4df3956df35b4,0x4b112120e1f05df4,0x4b192df4bf82df4b,0x1b2421e434434b77,0x71b721b1e21e11e2,0x34343a36df22e41e,0xe40e374430e43434,0x33e25e15e2121e19,0xb223b6b33b4e36b3,0x3b1b3b213b1b11b3,0xdf2e363b773b623b,0xe36df2e3c36dfb36,0xdf2d56df1be349e3,0x27261e214d3df3d3,0xdf72617121e56df1,0x2420e4292df62cb1,0xb1e21e11e1b423e4,0x42431e41e51b521,0x4043410e410e434,0x2e424400e4240424,0xe51e21e11e425e41,0xe354e25e1315df2,0x1e36b226b333b31b,0x23b0e52a3b6ba33b,0xe3430320e31e53b5,0x300e310e3e77df3,0x335c01e355330323,0x252e2d13df2a0e32,0x4e325e3266df3325,0xe45525521e525525,0x3e1b41b3e41b41b0,0x1e41e71b73e1b1e1,0x4143430e4d27df43,0x45404240400e410e,0x4415e4566df4400e,0x83df1e175e4666df,0xe7eb4af466dfeb17,0x92df2e75e1415df2,0x223b1333b31b0e33,0x215b5b133b1e313b,0xb883b3b23b3b5b3b,0x41e3eb7df21e35b3,0x30300e310e30d3e3,0x2335c01e35533032,0xe13df11766df12e3,0xf3312e3212121211,0x66df11e383e3966d,0xb24c1df828181218,0x1e1b41b7e4492df8,0x71b721e1b211b1e1,0x15e4042d6df1e41e,0x400e4047c6df00e4,0x4e96df44336df02e,0xdf1e13e42c3e413e,0x5df2e722c2c21983,0xc720e724e12c1151,0x2e10b5df15b2e172,0x5ba1e5ba15b2e15b,0x847df4e11e85b83e,0xfe1607dfcf6df4e1,0x14e5df5e1996df08,0x6df196df0e140f3e,0xb4dfa576dfa7e149,0x92df3e8815df3e86,0xa1b5dfa9b3ba3ba5,0xb9b29ba29b1b22eb,0x4b47df2a3342a8b9,0xdf0a0e23aa0e3242,0xdf0a0e5a00e20917,0x22424d96df224436,0xe86dfa21a1e2a22a,0x5df8b22771e21122,0x1b41e2aa0e20eab8,0x442b5df41b4c0df4,0xa4a5e471e1b12e1b,0x4057dfc47df44143,0xdf744926df826df4,0x2e4a4536df7442e0,0x5e5df0e412e494fa,0x1a1e17a771a0e144,0xa2e72a786df2140f,0x2df71e76df934df7,0x3b5df41b6b41b469,0xb21b11b221b42244,0xc5df2434634471b1,0x42244c57df24414f,0x22e4636df7447b74,0x2424242421441424,0x7b15df77b83df144,0x271e215d3df121e1,0x15b30f15b1221227,0xb1ba5b15b114b5df,0xe131631180e5b1b5,0xdf797df11e16dfa0,0xd811a26df0b11a97,0xb142e1a736df6110,0xa110b114147a6df2,0x1f86df40fa1a80e1,0x2df887782a886df2,0xb5df41b27f41b479,0xdf0e477e1b11b445,0x1e4149c5df4c47,0x4dc740224b26df24,0xeb5e4144f96df004,0x3df12ceb3e46e5df,0x86dfaeba986dfaf8,0x6df911e15df7eba7,0xe7441e1c0f93e129,0xf7eb2e7a92df7eb2,0x6b5df41b6b41b4d3,0xb1b221b1b21b1244,0xac5df4d47df0e471,0x26df242240e04414,0x2e4144200445540c,0xeb22a093df12c242,0x1e1396df21f15df7,0x41f272722441e122,0xfda5df41fbd41f3b,0x41f1b4e41f3b7b5d,0xb80dfe8f41f41f1b,0xf0e0986df0e23663,0x6df4b66df452526d,0x26dfd26df0040078,0xf0e5080df0f26dfe,0xa54df0a6df00036d,0xf42c2c2e8f6a6df2,0x5df9f5df2424e66d,0x2a2a193df576dfaf,0xdf9025df080df90e,0x1df3df9596df9b86,0x24df1886df1f76df,0xdfaa424df324df2,0x80df892df080df08,0xacc4f0e7080dfac0,0xb5df15bcd15b1e2f,0xb0e5b15b5b15b118,0xe47df0e185b1b5b1,0x15210e01e1bc5df1,0x11a6df0011551022,0x47e5df0b1e136f2e,0x1406df306df14141,0xb86df1293dff86df,0xd4dfa886dfa7b4df,0x1812122e1125df89,0x78b92df82bf88118,0xf41b427f41b0e487,0xe11e1b41b3e49b5d,0xe41e71b73e1b11b1,0x44cc5df0e4057df3,0xdf744045b26df441,0xdf44836df01e4611,0x46e5df6e412e42a6,0x86dfa1393df1e11e,0xdf11225df2e7ebaa,0x27e495f2e74e1296,0x21b1e2121e11e1b4,0x4c16df16e41e71b7,0xe2121e126e4100fe,0x24e1211425df2e71,0x1ea5df5b29f5b13e,0xf5b29f129f2229f1,0xf229f95b29f25b29,0x9f95b29f95b29f29,0x1a6f36f15bc0f882,0xdf9218c5df1e76df,0x10e252626df21296,0x6df21136df81c0f8,0x6df22c12b54df13a,0x66df12c3e5df2139,0x606df506df22122f,0x4df29596df922121,0xcf99876df776df8b,0x5df98c0f89ad4dfb,0xf92c0f8c0f20e152,0x9889d92dfc0fc92d,0xf1bd0fda0df6b1b4,0x6b1b0c1ba6b4fa5d,0xf11bda0df22da0df,0xf21da0dfab1bda0d,0xbb2da0df9b1bda0d,0x4a341b94f77da0df,0xd5dfec5dfdc5df3a,0x42a6dff96df42210,0x6df7494f74726df2,0x3dfaa996df10e423,0x794fa2a0a6df2159,0x194f625df94f794f,0x6d3df7a6df2c96df,0x19d3df8d3df7d3df,0xdf12727b2c0e22c2,0x12632df13a6df1a6,0x416f8b294f724b17,0x5b1e11b5b1ba41e1,0x25b5b1b5b215b2e1,0x6df4e141488775b8,0xf5e14114114114d1,0x82a6a6df20e17a6d,0x86e10e4725df8787,0x2df828721e12c2e1,0xe1b423e42420e4f9,0x1b521b1e211b1e11,0xe430e42431e41e5,0x452440401e414041,0xe412e424400e4240,0xdf2e51e21e11e427,0xe154e24e1211825,0xe1a5b5ba3e15b11b,0x525b0e52115b15b0,0x1314100e1411e55b,0x1141e130e1157df,0xe100e15101521101,0x11693df1ea6df05f,0x51e1925df2e52552,0xe150e121e1fa6df,0x22115b5b15525525,0x25b351df5b351df1,0x5351df52351df0e5,0x2c5df1da6df2e11e,0x215151521fa6df51,0xe525522121212121,0xb0e4552552a25df2,0xb3441b41b2e41b41,0xb73e1b11b1e131b1,0xe43344242e31e71,0x404240400e410e41,0x3447b6df43300e45,0xb6df0e410e410e43,0xe470e48e5df0e4d,0x73eb35b6df313137,0xdf2e75e1d25df737,0x133b1b341b1b40a2,0xf19e0dfab1b9e0df,0x9e0df1b9e0df9e0d,0x779e0dfbb1b9e0df,0x4347b6df31b9a0df,0x4f16df4cb6df4141,0xb6df313ab6df3747,0xf39a0df739b4df3e,0x1fb6df1e25df9a0d,0x79a0df4b171ef3df,0x1a2df9a0df79a0df,0x1bab1baab11ab5b1,0x13113163114b0eab,0xd8110b1897df12a1,0xf2b1e16b16df6110,0xe1a110b114144c6d,0x2c6dfa993dfa1aa0,0x42a2df4b4b77aeba,0xe1b41b3e41b41b0e,0xe41e71b73e1b1e11,0x10e430e4f47df431,0x4404240400e41434,0x43c6df445c01e455,0xe11e49e5df5e412e,0xeba1c6dfa1993df1,0xdf2e75e1f25df2e7,0xb0b1bab1ab5b13a2,0x13163114babab0b1,0x414f97df2b14141e,0x10d8110b1dd5dfa1,0xb14141411a16df61,0xe10b114b0e10b120,0x20020b1135df4b0,0xe41b1e44b0e0b055,0x2001b21e11e1b422,0xe413e41e00e51b02,0x14e400e40916df22,0x21e100440022e4,0x1001235df00e502,0xb41b0e420e050011,0x1b21e11e1b3e41,0xf4341e00e71b021b,0x10e410e430e4557d,0x400445400241e044,0xe100440041e0416e,0x1335df00e7020021,0xa2df0070e0110100,0xe41b1e41b41b0e44,0xb001b21e131b1b30,0x424331e00e71b021,0x1e04410e410e4334,0x3344330044540024,0x300440041e0412e4,0x35df037702003131,0xdf0070e011010015,0x1df3b93b841df5a2,0x841df0841df984,0xb66df325300dc01b,0x902021e09fd2df9,0x25e09e66df661e05,0xdc0020e0bc6df00,0x624df001ff3df0e,0xb41b0e4f2f0e076e,0xb21e11e1b41b3e41,0x41e00e71b021b001,0x410e410e430e4543,0x4044554400241e04,0x415e4cc6df445c0,0x20021e100440041e,0x101001635df00e70,0xb176a2df00707001,0x1b00ab0ab1991195,0xe1c0f119191004b0,0x50102015012e0120,0xe1f66df1191911e0,0xe5df012e01123df0,0xdf2e0706df013e0a,0xbbd4df00dc6dfab4,0x8a2df4e010e0104,0x41b2e41b41b0e41e,0x1b21e11e1b441b,0xf4341e00e71b021b,0x10e410e430e4757d,0x24400ba7df04044,0xf0e45c0404455440,0x10e4cb5df0e40d6d,0xf2c440e0404410e4,0x21e100447400be5d,0x1735df00e70200,0x7a2df00707001101,0xb0dfab1b0df19917,0x1b0df012b2b1ab1,0xc1e01b2e01b0df2e,0x2c11f66df191910d,0x706df0ae5df2e01,0xb2b10e0dc00216df,0xec6df0bb4df2e012,0x11e0dc00cd4df2e0,0x5e0aa2dfde02c3e0,0xdf1b1b0df41b1b4,0xb0df2c1ab1b11b1b,0x1b0df01b1b0df001,0xf4fc6df401b0df77,0x3d6df0414140c5d,0x4af0df70be5df2c,0xa93df1d6df1816df,0x7af0df702c002c1,0xf001702c001835df,0xa2df00af0df0af0d,0xe26b26b2e2af0df9,0x221e6b36b6b31b2,0x22331e01e6b026b0,0x21e02e2696df233,0x1223340e23300220,0x3dfa43df1e2ba6df,0xe200221e04212b4,0x3e84df39d6df3005,0x935df037b7b00200,0x20e07b7b020020,0xb6b5b6b112124e12,0x886b026b00221e15,0x110011e0ae11e06b,0xe150e130e1213100,0x12100211e040e141,0x87b8020021e1001,0xe0110110101a35df,0xe55c06b226b20020,0x6b821df6b821df00,0x526b821df6b821df,0x56df05202821df00,0xdf2076df2c54df21,0x55c055020022223,0xdfbd6df050500505,0x2f84dfb93dfcd6,0xe26b1520dd6df022,0xb6b31b2e26b26b11,0x6b26b1e216b6b136,0x133a64df1222e33e,0xf2121896df796df2,0xb10e210e2121743d,0x33412233227b1227,0x5e3df0e3df1e2421,0x50e200e20200e211,0xb32323132e6df302,0x12121b35df7b37b7,0x210e26b13e27b17b,0x6b6b11e6b1b2e26b,0xe21e56b526b1e21,0xdf12112b64df1221,0x3221212212211843,0xf2024132f64df0e2,0x2110100e211914d,0x93df5e6df10250e2,0x121c35df2e51e21d,0x1e15b1e13e251512,0x1e135b5b3115b11b,0x11e85b821e5b215b,0x11fb7df131140e14,0xe12e3110d133be13,0x3300e15101210100,0xe83237e6df31331,0x18e6df118f35df83,0x21e1ba2df828824e,0x5b6b5b6b112121e1,0xb886b6b26b1e21e1,0x125e128e122e15b6,0xe13142e130e1213,0x1e100e1210121010,0x5df7b87b87b7b1e2,0xb2e26b4e25e17b14,0x26b1e25e6b1b2e26,0xe2c64df4e21e56b5,0x4df20239e2943df2,0x12f43df0e21232ec,0x250e202320200e2,0xfe93dfee6dfde6df,0x2345df2e51e2094d,0xb3e21e50e2fe6df2,0x21df5c6b5c06b226,0xf6b721df33b6b307,0xdf00721df26b721d,0xd54df2305c202721,0x22323df2476df3,0x5c05c035c055c02,0x2f6df305c03a7df0,0x3b20022003194df3,0x3b5b3b3b333b1b31,0x12e3410e32e3b15b,0xf0e311996df110e3,0xdf93313474df374d,0xf6337b7332233d57,0xf33807df1313f95d,0xe1745df4b1e3707d,0xf8c1bd3df1ad3df1,0xb884b8ce22df007d,0xb5b335b5b326f4b4,0x5ba5b5ba15b5b135,0xe35e13113311380e,0x997df33e85dfa310,0x33695df0b33c97df,0x111e30a5df6330d8,0x388330b3907df313,0x1507df133845df83,0xa107dfa6181104df,0x1ab1b1da2df2e88c,0xb5bab5b1eab1abab,0xf18c18c3e14144ba,0x3132210e01e17a0d,0x10a95dfeb1003001,0xf30e1407df001155,0xdf4b4bbc4df3007d,0x4df514df5e14b545,0xb884bea2df4b1161,0x87e5b15b335b5b34,0x1e310e37e13113,0xc83028c3795df8c3,0x335e18ae3130033d,0xe82b2df8fa2df2e8,0xb333b3b375f8c3f2,0xf233b3b5b3b5b3e3,0x576df3707df3274d,0x3bf5df1007df1f8f,0x95df35230e03360e,0xf300335530995df8,0xf0e38c38c2e3907d,0xf1004df207df991d,0x1df633824df1107d,0x991df90f60b2df99,0xb5b181f90fd4f0e8,0xfbe185e5b15b5b15,0x1e12b1b06dfa06d,0xc95dfb95df15210e,0xe1507df00115510,0x107df3cb4df207df,0xe18645df88ed4df3,0xb2df880e188c18c0,0xe31e11e83b2df81,0x5b1e135b3e35b35b,0x310e31e85b83e5b1,0x5df3312e3be13e31,0x1e3511df83303579,0x5e18ce31331a5df0,0xb5e313b5b157f2e8,0x5b3b3ba3b663ba33,0xe363b883b65b3b3b,0x1a116110e3807df3,0x36181ce5df1407df,0x1be3095dff85df2e,0xf83e6a6ab91df8e3,0x131e14b2df68b91d,0xb2b2b5ba15b1e131,0x31131e85b83e5ba5,0x3295df195df05fe1,0xe10e311311311311,0x82b82b882ba2ba86,0x1b0e33b223b88f3e,0x2a1e3ba33b3e33b3,0x20e31e53b523b0e5,0x523df2a0e321e343,0x3767df3e325252e2,0x30352330301e3130,0xd07df335c01e3553,0x1e5255254e3527e3,0x115b11b4e1552552,0xe5215b1e1a5b5ba,0x140e1411e55b525b,0x13101127df1303fe,0x510152110101131e,0x520e1e07df1100e1,0x1124e1c45df2e525,0x41b1b45525520e15,0xb133b3e33b31b0e3,0x3b1b3b3b13b3b1b3,0xe31b3b773b3b1b3b,0xdf41414343e34320,0x3e37474de5df4417,0x30300e310e3677df,0xf335c01e35533032,0xf7e3717df2e3617d,0x1517df1d45df441d,0x7441df4b171204df,0x6b2df441df7441df,0x3b3e33b31b0e31e1,0x3b23b3b6b3b21e13,0x4310e36b3b7b6b3b,0xe313e3be10e311e3,0x553303230300e310,0xe14bbe31335c01e3,0xb37b2df4b24b7b25,0xe3b0ba0b0ba33b5,0xe320b2a31457df3,0x833632a4dfa3132b,0xa3a0e3c85df6330d,0xb055020023e30b3,0x2e33b1e33b223b0b,0x3b3b003b3ba3b3ba,0x23df2a5e300e53b0,0x1e0520200bc6df28,0xf985df2e3987df33,0x23e30300e300a85d,0x924df00a0300e300,0xb5b103f0050e0550,0x5b13e33b31b0e313,0x3b05b3b003b0b15b,0xf13e34320e303b88,0xb0011923df11676d,0x10e30d0e31e01800,0x33553300231e033,0xe3031e0312e35c03,0xdf0e01800b001300,0xe342248b2df003c1,0x213b1b13e33b31b0,0xe303b773b023b002,0x41414343e34320,0x3a87df0e31e04202,0x553300231e03310e,0x31e02e35c03033,0x2001055df0300e3,0xb6b1b6b20020e017,0x6b06b006b026b6b1,0xdf10e020e01e2424,0xc4df0eb1e01ebb87,0x2007beb9e0507b0e,0xe36b226b5e0eb00a,0xb6ba33b3e33b31b0,0xb6b3b023b003b2a3,0xe321e34320e303b7,0xe07b2020022eb2a0,0x3310e3c87df0e31,0xc03033553300231e,0x2300e3031e02e35,0xfb1df0e0a7b020,0x1df5b101df9b2df,0x101df00e101df5b1,0x776df2121dc03b00,0xdc6dfee5df0b23df,0xdf0806df00ec6df0,0xb4df2e0125100c06,0xc03e4df0fd4df50d,0x4df1e02b2b1e050d,0xe0dc0fd4df3e0db,0xe0bb2df4e08c0e0a,0x3e33b31b0e31e3b1,0xb003b3ba3b3ba33b,0x34320e301e3b03b3,0x3dfb17df876dfa3e,0xb08c008cac23dfa2,0x3310e350e31e0dbd,0x30023300ca7df030,0x17df335c03033553,0xe300330e0301e3c,0xdb08c00a155df030,0xab2df000c1df0e0a,0x2e29b21b669b4224,0x29b00221ab1b11b,0x24424424408b779b,0x4202004141432442,0x21e021f93df611e0,0x5df0255df078b700,0x32113c3df0e21158,0x10050e200221e0,0x5b16200202001702,0x1b6321dfaa66a1ab,0xb15b5b11ba321df6,0x5b321df00321df0,0x1610321df88321df,0xb002e12a412641a,0x1e0a11a6111e0180,0x1355df06b71df606,0x261e03a113a0d61,0xb0227df010056560,0x71df0e0180304df0,0x21df9b229b98f00b,0xe55c09b521df9b5,0x29b521df9b521df0,0xf2256df2521df005,0xf2976df05202e54d,0x5c00e5020022d23d,0xf0a3df327df7f6df,0x50050502002294d,0xe0df520427df0205,0xdf8dae0df8d8b8ba,0xdf1e5ae0df58dae0,0xf1e58dae0df8dae0,0x54df8b356df5ae0d,0x3df8ba76df1e58bf,0xf8f6df55c2e58be2,0xe5394df1a3df527d,0x1b1b40e5627df00f,0x9f1b69f6669f69f4,0x11b1b69f61b669f6,0x69f1b69f69f1ab1b,0x4669f7769f61b69f,0xf442644db5df4464,0xdf141a96df43db5d,0x4fe5df4b27df46d5,0x7df69f6df10e4747,0xb3df3a3df2a3df3b,0xf7f4b7df6817df1e,0x711df7711df665af,0x85df711df455df67,0xfcd3df2639f6df16,0x115e3df0e3dfdd3d,0x260a22df062727df,0xf1c27df106575706,0x7711df766171404d,0x90df9b229bdb2df6,0xf9ba90df66a90dfa,0xdf61b6a90dfa90d,0xdf9ba90df1b9ba9,0xf52a90df0e529ba9,0x2622456df1e5a90d,0x6df2246224366df2,0xe25252e2033df2b7,0xa3df5b7df6af6df1,0x3e52255226fb3df4,0xdf063af6df5555df,0x5052216e24dfa24,0x25c00a4df4e50512,0x140e520e521e5255,0xe11b5b5b1b5ba41,0xb5b5b15b3e15b11b,0x1488775b81b5b5b1,0x1441441144113414,0x837df13114141414,0xdfa0e1537df1e131,0xdf87878eb4dfa437,0x1210100e10e4655,0xdf878785e100e151,0xf66de0dfa1221eb2,0xf61b6de0dfaade0d,0xdf215b5b11bade0d,0xdf62de0df9b5bde0,0x212216de0df88de0,0x12122e1224122312,0xb7df6211a62e1212,0x8c71df662822dfa6,0x13a0d611755df686,0x6565606220a06224,0xf82618121737df10,0xb226bfb2df62c71d,0xdf66990df990df6,0xb6990df990df6b99,0x990df1b6b990df61,0xdf0e526b990df6b,0x56df1e5990df5299,0x46023556df226225,0x3df2b96dfc76df22,0xe25251e27d5df213,0xa3df7b7df6bf6df1,0x3e522552260c3df5,0x7df61337df5855df,0x22167c3df6c3dfe9,0xd64df4e505420505,0x22e525b37df525c0,0x26b16b1b11255255,0xe10e6b216b6b15b2,0x11213134194f1420,0xe1436321e1c96df,0x955df7b7b16a3df6,0x7df21e10e3df217b,0xdf6117b7112211e5,0xe1ed3df12212e34,0x17b121212827b1e2,0x6b666b6b10e21226,0xe25b2e26b216b6b1,0x56df1161e6b626b1,0xe20e1c96df12211d,0x6a3df61212121211,0xdf667b67b61e21e1,0xe3df2ed3df27ba55,0x7b7b1221247df215,0x80e27b6e2c34df61,0xb0e1a5b5ba1e15e2,0xb2115b15b2e15b11,0xe142e11e85b821e5,0x31f47df13ee13140,0x7a3df1447df0e141,0x5df3e82a347df211,0x1101da7df04e18b5,0xe15c01e155110152,0xe180e120e1747df0,0x12210c2df8288280,0xb15bf11df5bf11df,0xdf9b5bf11df215b5,0xdf88f11dfcb2f11,0x212122e121215b2c,0xf217a3df147df121,0xdf2c0df208f547d,0xdf2c0df82c0df82c,0xdf647df12c0dfc55,0xc0df81b34df21947,0x22c0df82d34df812,0x5b30e12111c2df8b,0xb1e23e12120e136b,0x11335b6b886b6b26,0x1341332133de12e3,0xf7b37b87b3232313,0xe1847df0e17bd55d,0xe12101210102e141,0x6a41b1b43e25e100,0xdf61b64c0dfa1b6,0xc0df15b1b11b1b4c,0xdf4c0df1b4c0df4,0xc0df774c0df61b4c,0x3a442644a4464464,0xf5df4d47df41414,0xdf1cf6df10e47474,0x6a6a118a3dfa6607,0xdf672e0df72e0df6,0xf1147df12e0dff55,0x1138a3dfa0d6847d,0x2e0df706260a062a,0xdf15c0a34df65755,0xf766171504df1e47,0x6b2e22c2df672e0d,0x6b1b2e26b236b6b3,0x331e56b526b1e21e,0x25be2d96df22e322,0xf3457df342032233,0x5df535532323494d,0xe2128c3df0e21206,0xe20250e200e20200,0xef0df42243e21e51,0xdfef0df1b1b61b6,0x11b1bef0df61b6ef,0x52ef0df0e521ab1b,0x442442441e5ef0df,0xf141e96df4320422,0x10e4242424248d5d,0x5225522119a3df61,0xf97df6115165df3e,0x52211ac3df9c3df,0xc0834df4e5052205,0xe520e52515121515,0xdf5b66a41df3b3b0,0x41dfa41df1b66a41,0xf64aa0e313150f6a,0x7df1311262423c6d,0xb447df12e60e1380,0x47df6611e3df2b62,0xdf60b0e141422b2f,0x67762962332e6f22,0x3b229b9b63b2650f,0xe32328b61b669b92,0x42cc6df6420a6df0,0xe23236707df260e2,0x2547df347df21e60,0x50e23e3dffd3df2,0xe20040025522002,0x33b24df161290520,0x291f6677b70e60e2,0xb91b9b925b229b9b,0xdf1e21e56df18b91,0x6df941e23a6df1a6,0x9636329110e2420d,0xf2b22747df12998b,0xf925220e02214e3d,0x5200e2002002657d,0x2df90e2110e21210,0xa5b115b5b167763c,0x3635e180e5ba5b5b,0x3dfa0e1a80e1a0e1,0x4df6110d8112b15c,0x5502002110b1a143,0x1e1a5b5ba1e10b80,0x5b5b005b5b2e15b,0x6df100de100e55b,0xa4e1587df110110f,0x65df00e500e4df00,0x334df234df110e04,0x211534df0100e100,0x35b5b31e13e01100,0x5b15b3e15b11b0e1,0x300e85b05b5b005b,0x1004e140e141311,0x313311330d133011,0x5df0388009c00313,0x5100211e0111e066,0x80e011011e010011,0x5b1ba41144c2df00,0x15b3e15b11b0e11b,0x1408775b025b0022,0x1441441144114414,0x7df1310410210014,0x787020023e13168,0x211e0110e0765df,0x110011e010011510,0x6b116b1b120021e0,0xe14146b05b006b02,0xdf787df12c010e01,0xbeb00aaa3df114c3,0x10914df012015e07,0x1e15e013e015e050,0xe15b11b0e1a5b5ba,0x85b025b005b215b3,0x7e140e142e100e,0x1887df13101102c1,0x8020021ba3df3e13,0x10110e0865df00e,0x55110021100ba7df,0x110e01015c01011,0xdf5c2df0080e011,0xff0df3bff0df3bff,0xfdc05b00ff0df00e,0xf76df2c43df2b66d,0x353cf5df001233df,0x6e0dc008c0e0a662,0x4df0c24df50604df,0x604df5e050dc0e2,0x3f0e088e0c24df3e,0x11b0e1a5b5ba1e11,0x5b005b5b15b3e15b,0xe142e100e85b05b,0x1513101101006e14,0xc00a0e1267df1e13,0x11e0965df00e8008,0x21100ca7df0101,0xe01015c010115511,0x2df0081e01100110,0xe11bab1bab41146c,0xb0022112121e1ab1,0x44141404b77ab02a,0x104114411441441,0x11312132e1041011,0xa65df074b702002,0x1100110011e010e,0x2020e0112100211e,0xb0df3b2b0df4b200,0xb2b0dfa33b3b33b2,0xb2b0dfaa2b0df2b2,0xf0b1ba2b0df2b1b2,0xdf00b2b0df002b0d,0xdf302b0dffb3b2b0,0xaa2b2ba3064df857,0xb000b2a42b22b4,0x2b33a332b330fbfb,0xb0867df031a330d,0xf03241dffb0fb4df,0x2b02b1e0a0e0b65d,0xa52b0022b1e01a0a,0x7c2df00241df1e05,0x1df9b921df9b229b,0x921df9b921df9b92,0x1df005200e55c09b,0xf2164df2656df292,0x205202333df2086d,0x3df967dfdf6df200,0x25c00e50594dfca,0x505002002055020,0xb1e11bab1bab4114,0xbab0b11ab11b1e1a,0xb4b77ab4b1babab1,0x1441144114414141,0x14140e134110c6df,0x131e1ea7df0e1414,0xb18fa67df0b11312,0xe4c65df4b74b74b0,0xe15101210108e10,0x9b8c2df4b74b70b0,0x890df9b890df9b22,0x2b2b890df890df9b,0x90df890df9b890df,0x1b9b890df2b1b2b8,0x890df52890df0e52,0xf2264df2756df1e5,0x33df2b2c86df186d,0x6df1b6df40b6df2c,0xdfbd5df2242b222b,0xbef6df25251e2cd5,0x4df694df2bfa7df2,0xdf32b02b3ef6dfd9,0xf2e525523e4df1e4,0x223e522552e2f65d,0xe5202e505320505,0x8c0df3b8c0df0e52,0xf3b8c0df33b3b33b,0x8c0df0e5c03b8c0d,0xdf008c0df8c0df0,0x3364df957df33b8c,0xf433df277df286df,0x6c6df05c5c03d5d,0x4df3377df31f5df0,0x4df0035c0355c079,0xf00f57df05c5c00c,0x105c04a7df00704d,0xbce0df133b6b3122,0xbce0dfa1ce0df2b2,0xdf21bace0df2b1b2,0xf6c2ce0df9b6bce0,0x36bce0df7b6bce0d,0x2412241211211312,0x1332b33212121212,0x577df311330d2b33,0x811df3811df7b323,0xb7df2b10e3275df,0xb222b12b12732df1,0x2b5a52b0a220a02,0x9c2df8b2811df7b2,0xf16ba4f6ba4f1221,0x4f6b1a4f2b6b2ba4,0xb6ba4f2b1b2ba4fa,0x1e5a4f52a4f0e521,0xf5a6dfd86df12121,0xdf21e33df1218a6d,0x2241025a6df419d5,0x212121216df016df,0xb1b7df2b307df121,0x7dfe94df1cb3df2,0xa4df32be97df2b3f,0x5df2e525524a4df3,0xe51225155210e237,0x505410105220e510,0x1b3411455255202e,0xb0b11ab11b4e133b,0xb77ab4b1babab1ba,0x14414414434131b4,0x1331414141411441,0x7df311330d133133,0x75df4b34b730b3d7,0x10100e14b6e10e34,0xb74b70b00e151012,0x5b6b0e1211ac2df4,0xb1e2112124e15b6b,0x2be122e11e56b526,0x1e211312135e1211,0xe14102e1675df2e5,0xe200e1210121010a,0x4e11bab1bab41143,0xb52ab0e5211ab11b,0x1144114414141e5a,0x40e104112d6df144,0x7df133e141411411,0x5df2e525521131f9,0x10104e122e10e477,0xe520e5200e151012,0xb1b2b2bab12b2b10,0x140e143e14babab0,0x132b11312b0e122b,0xb12b0e1875df4b2e,0x2b133141422b1e12,0x920b2b22b12b12b1,0x923b229b0b0b2b77,0x6a6df28b91b91b9b,0xe2922632324241e2,0xb1292b80df998b90,0x100219120022b12,0xe90e29205200e20,0xb92122162f9977b7,0xe145e14b91b2b2ba,0xb17df29122122140,0x6f1194b2e4df2b2b,0x1200100e12120e1a,0x110120221004001e,0xc5ba2b779b1f90e2,0xf10e0c0ba0b0baa0,0x631ea20b2aa1e87d,0xbaa312b1aa66aa13,0x80d8a62b2b0aa2b2,0x187df0b2bbd2df6a,0x12210e0b55a222ba,0xfa15b5b15ba65b6a,0x1ba741df61b6741d,0x741df52741df0e52,0x12242e12112111e5,0x1a61121212121224,0xa75df3e52255222e,0x87df513a010d6115,0x2205052251515215,0x5525c0ad2df4e505,0xa33b3b33b229b552,0xb541dfa3ba2b3b2b,0xe521ba541df2b1b2,0x1e5541df52541df0,0xb2e86dfa3464df23,0xe242b224a2f33df2,0x2b33a332b3325253,0x523987df531a030d,0x5220e3b75df53553,0x5220505223e5225,0xbb41df55255202e5,0x46df2bb41df6b2b2,0xdf0b30f2b5b2b2b9,0x6df2b12b2bfb6b41,0xe12b162ba22b214c,0x24111e3df1e2b663,0xb2b0b2b62b620b2b,0xe0df60b2b62b62b0,0xe6e0df1b6e0df1b6,0xf6e0df5b6e0df5b0,0xe0b10b124244e0d,0x630e1db3df1407df,0xa0dfd75df4e0df63,0x804dfb97dfdb3df7,0x7dfeba20022b12b1,0x2dfeb2b00a002b48,0x2df4e0df1105509d,0x11dfa11df66886cc,0x5b660ea11df3b66a,0x21c6df6c56df50f6,0x907df3df5df16126,0x7df334e630b30e63,0x2b267df61904dfd9,0x60526f24df62b1,0x222b001002b5562,0xe60d2e650f633055,0x1df001df2bb3f0,0x1df001df0b5b2b2b,0xffb001df5b2b2b00,0xbb97df21212bf86d,0x6df12b1d6df2b10,0x2b1507df116df2b9,0x7df2b30bd97df0e1,0xffb4e4df2b632bc1,0xe2b10b12b2be75d,0x2b2002b0522b2bfb,0x550222b003002b55,0xb6dc2dffb0e0b110,0xbb6f2b2bb6f2b82,0xffb65b2b2bb6fb6f,0xd6df2b192b2b2c6d,0x616df2b516df12b5,0x4e4df2b62b60e2b6,0xf0b2bf24df1e2b66,0x2b020e2b002b187d,0x2b62b0e60b62ba06,0x12b2b16b666b1221,0xd21b2e2a46df26b2,0x12161e6b626b1e21,0x1211e20e17a6df12,0x1e21e12b2b121212,0xe3df2f75df667b66,0xb12b121215e3df20,0x250e200e20200e22,0xf1b051df42243e20,0x1df010b1b11b051d,0x1b2e0051df2e005,0x40141424240dc1e,0x10b0b11e022e042e,0xdc007c4df2e032e0,0x4df2e010a04df5e0,0xb93be41df03fe091,0xb0be41df33b3b33,0xe41df2e0e41df03b,0x4df930dc1e01b2e0,0xb0b096df386df356,0x22e042e09043df0,0x2e030894df30b31e,0x4df5e0dc0022e03,0x2fe0e24df2e010b,0xbf41df42245c2e05,0xf01ab1b11bf41df1,0xb2e0f41df2e0f41d,0x141424240dc1e01,0x7df11e022e042e04,0x1c4df2e010b3dff8,0xe0dc00ec4df2e030,0x14df2e010c04df5,0x195b19e02c1df8e0,0xb15b151df5b151df,0x1df2e0151df015b5,0x1910dc1e01b2e015,0xe0402f5df2e01e19,0x1b3df097df11e022,0xdf2e0302c4df2e01,0x12e012e0dc0e03e4,0xf5e0ec2dfce022e0,0x3b33b8e0df3b8e0d,0xb8e0df3b8e0df33b,0x58e0df008e0df53,0xa57df308e0df0e5c,0xf77df486df3664df,0xc050054d5df733df,0x994df3197df305c5,0x503c4df506a7df03,0xe05c5c050055c035,0xf59e00f5c0000f0,0xf0000f00f500f000,0xfb57df856df00f00,0x87df586dfeb5dfbb,0x7df055d5df833df0,0x8c6df3f5df507a,0xf297dfff6df7f5df,0x8a7df05a94df2b3d,0x170df05054c4df50,0x4df00067df50056d,0x33b6b31e25c5c021,0xe022e0206b9b6b9b,0x1e2322308b1e022,0x7df31e022e04022e,0xe032e030b94df339,0x2e01026e08b0e022,0x12215c2e0502fe02,0x2015b5b15b9b5b9b,0x2108b1e022e022e0,0x40023e012112121,0x7df11e0216df023e,0xe03022e013b3df49,0xe012e011e08b0022,0x2245e0fc2dfce022,0xdf01ab1b133b1b34,0x1b2e0e91df2e0e91,0x40141434230dc1e0,0x97df31e022e042e0,0xc0022e032e030136,0xdf2e010d04df5e0d,0x52e00d2dfce0314,0x27f1b27f42245c2e,0xb2e027f015b1b11b,0xdc1e01b2e027f01,0x7c6df04014142424,0x406f5df04f5df2e0,0xdf12e022e02d6df0,0x917df014b3df797,0xc4df2e0305c4df2e,0x4df2e011e0dc008,0x611df9e022e010e,0x5c2e052e01d2df2e,0x5b5b133b5b3195b1,0xdf05b2e0cf0df01,0x1930dc1e01b2e0cf,0x1143df11196df13,0x22e0405f5df2e01,0xf2e03013997df31e,0xdc0e022e0306c4d,0x2e010f04df2e012e,0xd2df2e0511df9e02,0x66b1e25c2e052e02,0xb2e06b2e0202e6b6,0xe022e05e206b1e01,0x2e067b3df6007df2,0x1026e07b1e0ec4df,0xf0034df2e0467df0,0xe6b122103fe0134d,0xf06b2e02012b2b11,0xb1e01d01b2e0e46d,0x22e0121121212106,0x12b2b11e0216df0,0x7b005e4df2e032e,0x9b6f04fe0914df5e,0xbb6fb6f66b6fb6f9,0xb6f2e0b6f0b6f2b2,0x956df0dc1e01b2e0,0x2e092b2b886df966,0x16df022e06d6df04,0xe062b2b107df1e07,0xdf5e0dc0e03e4df2,0x7f41b1b406fe0e24,0x7f15b1b11b27f1b2,0x727f01b27f0027f2,0xb5df4c57df4027f7,0x5df003d6df41414f,0x97df104706f5df4f,0xdf00a17df19b3dfa,0x85df07611df709c4,0xf0e0170e04df0010,0x1df122167f00611d,0xabab1abd41dfabd4,0xd41df2e0d41df01,0x1396df121210dc5e,0x17e0400501343df1,0xdf2e01ab3dfb97df,0x24e011e0dc3e0fc4,0xab5b1ce0ba7df5e0,0xdf15b5b133b5b31,0x5bcf0df00cf0dfcf,0xf30cf0df88cf0df0,0xbf11496df131d57d,0xf301808f5df00117,0x6c4df00313c97d,0x10185df03511df8,0x11df0e0180f04df0,0x6ed6f99d6fe4f005,0xdc5e0d6f2e0d6f0,0x86df9864df9a56df,0x98bfb33df9596dfb,0x207df7e0ef5df2e0,0xc94dfbb3dfd97df,0x4e012e0dc6e03005,0x72fae0ca7df5e05,0xa4f6ba4f6b226b3e,0xe526ba4f6ba4f6b,0xb56df1e5a4f52a4f,0xa6dfd86df2964df2,0x1e2416df2e33df28,0xdf2b7df017df2525,0xf2e525525a4dfdd2,0x525521e52552485d,0x1df33b6b36b226b5,0x21df26b021df6b02,0x1df6c2021df9b6b0,0x4df236b45f7b6b02,0xdf2896df796df3a6,0x7b27b2e27e3df6e3,0xdf3f94df3ab7df32,0xf45f345f7b323cb7,0x2832dfdb7df2785d,0x45f7b245f7b7b45f,0x3d2df8b2]) b1h b4j b4k rfl (by decide+kernel)
def b2A:=b2Z++b20
theorem b6z:LevelN true b1e 8 b2A:=LevelN_append b5f b5g
def b6P:=toC16 b2A
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6C:414=b2A.length:=by decide+kernel
def b2B:=[z4::a5U,j9::a5U,o2::a5U,a7U,a9q,a9l,b0j,a9n,a9m,a9y,a5V,a9j,a9x,a9p,a9k,a9d,b0::w5::a0S,a9g,a9P,a9h,b0::c9::b6::s0::sN,a9O,a9b,a9i,a9c,a9e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6A:LevelN true b1e 9 b2B:=levelStep_fast (nl:=414) (nx:=b6P) (decHints b1k 2790 [0xdf21d01d2fd0df0,0x33df242f0554fd,0xdf1ccf0b23df232f,0xf0743df111f0c43,0x245c050505c0a9f8,0x1bfd0df1bfd0df42,0xdf00fd0df21ab1b1,0xd0df55fd0df02fd0,0x80f054141424240a,0xe0fa3f10420552f2,0x1f05ad0df5020021,0xad0df0015020016,0xad0dfb0f00ad0df,0xdf3b1d01d3b3a0df,0x3f04bfb3f42f03a0,0x71f0553b03df62f9,0xf75fbcf0d43dfc3f,0xf05c044ff4f0643d,0xf5c85f0506d5170d,0x3a0df3b3a0df763d,0xf3b3a0df33b3b33b,0xdf003a0df53b3a0d,0x70df553a0df053a0,0x57f13f3f2f72f301,0xf30550500591fc4f,0xd4f5f4f05381f3e4,0x5003f03170df5005,0x170df0e0550500,0x1d01d5b0e0df0e2f,0x13df1ccf00e0df5b,0xf71f0a03df1d2f03,0xdf23f83f0133dfb5,0x5c054f97f0551a23,0xdf1ab5b15c05050,0x5b5b15b0e0df5b0e,0x50e0df000e0df51,0x5f100e0df550e0df,0x1167f1187f1a5f10,0x51f0f33f10150500,0x177f05111df50500,0xe01505a1f597f05,0x5fbf5c95f00111df,0xf55c55c55cfbf55c,0x55c55c5c9f5c333d,0x1ffbfd1ffbf6d6d5,0xfbfd1ffbfd1ffbfd,0xd1ffbf5d1ffbfd1f,0xa7ff3fe5f5fbffbf,0x5d5fe9f04f43f0af,0x12dfc7f5b0f812df,0x55e2f1af5b7ff9f7,0x4c5f595fb12df2af,0x40cf1b1d41d1b0cf,0x22df3af409fa22df,0xfc22dfd7f4433dfe,0x4f90df632df1623d,0x2df11f4363df6af5,0x1b45c754575c4503,0xcf11b0cf1b0cf41b,0xb0cf0cf10cfab1b0,0x770cfbb1b0cf0cf1,0x418f4f22df41bcbf,0xf5af1632df1a22df,0x922df4332df4822d,0xf132dfb22df17474,0x432dfd22df14af14,0xbf7cbf7cbff7fc4f,0x1732df532df108fc,0xf7cbf4b17124f67f,0xd3b96f3e9fcbf7cb,0x2df3af396f3b1d31,0x73df513df452df74,0x3df542df7af15f36,0xaf64f82f3503df40,0xff42df530d352dfa,0xd5c359afbcf3463d,0xcc42df9d536d59d9,0x3b96f3b96f153df5,0x6f3b96f96f33b3b3,0x6f3b96f96f3b96f9,0xd9d3b96f9d3b96f9,0x2df3a32df38f33b9,0x4af14fd42df28f24,0xe0f052df8af042df,0xaaf82f31e9d142df,0xfc32dfb32df352df,0xd3f5f3152df3d32d,0xa42dff32df9d39d9,0xe9d932dff0f252df,0xa0df5521d552f9f6,0x3df252613df2525,0x5f8f552533df5521,0xe526d1e5255254f5,0xa0df9b229be43df1,0xf5a0df9b5a0df9b5,0x5a0df5a0df9b5a0d,0xdf525a0df0e529b,0xf2ecf2d52df1e55a,0x162df0e224f2e52d,0xf062dffcf2525522,0x25262df5248f932d,0x2e5a1f1e5201f3e5,0xbb2f4c5f0e520e52,0x72df4b2f1b1d41d1,0x6fb72df572df66f1,0x1d7f4f43df1eaf47,0x4563df78f54633df,0x54575c45472df32f,0xeb2f41bb2f1b45c7,0xab1b11bb2fb2f1b0,0xbb2fb2f1bb2fb2f1,0xdf41bb2f77b2fbb1,0x2dfb72df572df172,0x2df4e62dfd62dfc6,0x872df4f62df14127,0x672df17474072df4,0x972df372df1a32df,0x60df7860df34ff2f,0x2df1b62df860df78,0x860df4b171ecf1a7,0x1a7f860df7860df7,0x11cf5b1d11d5b1cf,0xdf1daf1813df1eaf,0xbf10d06f682df0f2,0xf146f782df5164f1,0x851585c15482df83,0x5b1cf1cf1ab5b15c,0xcf15b5b15b1cf1cf,0xcb5b1cf1cf5b1cf1,0x582df15b74f881cf,0x2df1882df2e10bf1,0x682df1bf14b18118,0x2dfc32dfb32df06f,0xf81f982df382dfd3,0x74f874f874f74ffa,0xf1a82df174ff72df,0x4f874f874f818148,0xd0df5521d552b7f7,0xe2df252913df252e,0x52053df55244f55e,0x26d1e52552523df5,0xdf9b229b233df1e5,0xd0df9bed0df9bed0,0xdf0e529bed0df9be,0x2df1e5ed0df52ed0,0xf7f2092df234f2f8,0x92df192df25252e2,0xe5d4f1e52faff5f2,0x525392df52e82df3,0xf84f5c0e520e522e,0x92df5c84f84f5cd1,0xdf5c0e6dc92df5cf,0xa2df5c1a2df5c6a2,0x3a2dfc9f5c863df9,0xf84fd1f84fd1f84f,0x4fd1f84f84fd1f84,0x84f84fd1f84fd1f8,0x92dfd1f84f84fd1f,0x892dfb62df4a2dfb,0x2bf08f7a2dfd92df,0xa92df61faa2df16f,0xff32df8a2df0a2df,0x3fba2df2a2dff72d,0x7f26f5a2dfe82df0,0xd31d6b4a0df301f7,0x6feb2df24a0df6b1,0xdf88f366f6b2df37,0xb2df15f3253dfab2,0xf3963df253713df8,0x36d586f7b5c35293,0xf6b5bf5c9b2df7b5,0x6b36b4a0df224a0d,0xb4a0df6b4a0df33b,0x4a0df9b6b4a0df26,0xb86f7b6b4a0df6c2,0x2dfeb2df26b2df36,0xb2dfe62dfd62dfc6,0xf327b27b2e218f27,0xf32398f30bf3bb2d,0x892df86f386f7b86,0x86f2a5fdb2df286f,0x8b286f7b286f7b7b,0x1d11d5b6a0df10af,0xf90dfb1f16a0df5b,0xf1733df6c2df88f1,0x2df11f2df3c2dfda,0x2f1a63df25109f4c,0xdf15c851585c152d,0x6a0df16a0df226a0,0x215b5b15b6a0df5b,0xb26a0df9b5b6a0df,0x15b1a0df886a0dfc,0xdf12f62df1ac2df2,0x822df5af1b1f14c2,0x212c2df2125c2df1,0xf21042df7c2df121,0xdf81a0df291f8c2d,0x2df12bf1a0df81a0,0x21a0df828181219c,0xdf5521d552d5f8b,0x2833df552a9f52dd,0x353df0e52fe2df55,0xdf203df0e52573df,0x1e526d1e52552303,0xdd0df6b226b413df,0x6bdd0df6bdd0df6b,0xdd0df0e526bdd0df,0x2fc2df1e5dd0df52,0x1d2df0d2df2072df,0x52522c2df2922df2,0x2d2df52520e552f2,0x2182df142df3d2df,0x2df52a92df2e5255,0xbf35525522e5254d,0xbf41d3dbf1b1d1bd,0xb1bdbf34dbf1b1bd,0xbfdbf1ab1b13dbf3,0xdbfbb1bdbfdbf1bd,0xb2f172df41b66f77,0x15e2df386f6b2df3,0x31e2df13af3453df,0xf42f3b63df8e2df5,0x36d566f75c352e2d,0xdf4e2df5c3e2df75,0xdf4de2dfce2df6e2,0xdf414146b2df3172,0xdf37474fc2df49e2,0x82df3ae2df3137e2,0x1b92df66f366f73f,0x4b171d52df1be2df,0xf4e5f66f766f766f,0x25f1b1d25f1d1b25,0x5f41d44b2df3b2df,0x5f1b25f425f1b1b2,0xf125f5b1b25f11b2,0xb1b25f25f1b25f25,0x22df41b09f7725fb,0xf5f2df5e2df4cbfa,0x2df0c2dfeaf4e33d,0xf541a0df4c2df11c,0x73df9bfcf2df8f2d,0x5dd2dfcd2dfccf41,0x46d509f75c4ed2df,0xf40e2df5cfd2df75,0x2df272df4b8f6f2d,0x22df4003dfa8f17b,0x2df2f2df44c2df1a,0x4741d2df0d2df49f,0x42df7f2df3f2df17,0xfaf2df4f2df128f2,0xf709f709f092df13,0x2dfbf2df1d92df09,0xf8171e52df87f1ef,0x55443f09f709f709,0xdf422454311df51d,0xb1b11b311df1b311,0x1df52311df0e521a,0xf554ad0df541e531,0xf154fb2df554043d,0x4552cc2df154653d,0x24bd2df1e546d1e5,0x5c2df1412f2df424,0x2425452545903df2,0x5255218af803df15,0xe525151215116f2e,0xbebf31ab5b10e520,0xbebf31d3ebf5b1d5,0xf5b5bebf13ebf3b5,0xbfebf5bebfebf1eb,0x35b64f88ebfcb5be,0x72df1d33df15e2df,0xf2df1316bf388f3d,0x1d13df11b22df113,0x9d82f34b1812d2df,0xdfe13df5374f1bf1,0x1f3373dfd63df123,0xb2df5fa2dfea2df7,0xdf8536d564f85c30,0x3dfd8f2b2df5c1b2,0x31bf182f3323df22,0x4f864f3192df3e8f,0x6f164f0a2df64f36,0x64f864f8181fcf13,0x5533b229bc7f64f8,0x33b3b353211df51d,0x523b211df3b211df,0xe5211df52211df0e,0x3c72df2f33df2531,0xf24f2df3372df235,0xdf5325252e2d22d,0x2df553c53df55317,0xf1e536d1e53552c8,0x382df3823df3da2d,0x5355352535923df5,0x25521e525522a2df,0xdfd0f6b2d0f26b55,0xdf6b6b270df6b270,0x1d6b270df21d2270,0xf26b270df6b270df,0x6c2270df9b6b270d,0xdf6b76f7b6b270df,0x2dfde2dfce2df6e2,0x6f2eb2df2b72df57,0xf2b8f6f2dfeb2df8,0x27b1e2ac2df2f22d,0xb72dfb2f572df27b,0x582df38f143df6bf,0x76f76f272f243df2,0xf4a2df76f7b76f7b,0x33dfa33df933df76,0xfbaf263df2c33dfb,0xdaf2952df852dfdc,0x7b52d3f2e63df252,0x343df25c257b525c,0xb276f7b7b76f205f,0xdf1221f3f8b276f7,0xd5515bbd0df5bbd0,0xbbd0df151bd0df51,0xdf0e521bd0df5b5,0x21211e5bd0df52bd,0x51832df1553df151,0x3df55121212122e1,0xdf7bf151552df5b5,0x5a2df2e525521a42,0x6d1e515520e0df51,0x525158bf568f1e51,0xdf12215525525151,0xb6b16bcd0df6bcd0,0xd0df21d2cd0df11a,0xdf9b6bcd0df21d1c,0xf7b6bcd0df6c2cd0,0xdfa8f121216bf90d,0xdf1b1f1632df1003,0xf121212121b1f1a0,0x723df11d42df753d,0xd82df115f2263df2,0xbf90df257f853df2,0x2dff90df7bf90df7,0x53df1632dfcbf17a,0x63df2514b17b1219,0x51525c152802df1f,0x4f8b2f90df7b25c2,0xf1d0e30f1dce30f0,0x2df1e0d30f0d3e30,0xb2df672df143df7e,0x132df753df7f2dfb,0xf703df603df7c2df,0x7fc12df263dfd53d,0x803dfec2dfdc2dfd,0xe0d3d2dfa3fe53df,0xaf323df223dfd8f1,0xdf06f682df352dfa,0xdf823df06f74f682,0xf2e0d292dfe4ff53,0xbf352df9daaf8a2d,0xd062df33f063df7,0xabf163df5a53df1e,0x5c0d5e7fa02dfe3f,0xdf2e0d5c0d50d50d,0x9f6ba9f6b226b712,0x9f26ba9f6ba9f6ba,0x1d0a9f6b2a9f00a,0xa9f55a9f01d6ba9f,0x2df2872df29e2df0,0x5903df22332df29f,0x3df05205525280f0,0x82df052dfe53dfd1,0xd23dfc23df20028,0xdf492df93f0e63df,0xa2df05011df50592,0xf162df20273df02a,0xf63df0943df843d,0x55058f362dfd2f,0x11df0080fad0df,0x5c050505c0812df0,0xfbd44fbd44fbd44f,0xf5bd44fbd44fbd44,0xd044f44f544f0044,0xf5544f01dbd44f01,0x2df243dfae2df044,0xf853dfaf2df98f97,0x3df50058c2df432d,0x2f0e63df0d03dfc0,0xe8f05506d2df3bf3,0x5982df152dff53df,0x5002e5f4f05923df,0xf050ba2df050c0df,0xa43df262df50473d,0xcaf83f0abf0b43df,0xf170df00550662df,0xc0df00c0df0f4,0xc0df05c00c0df1af,0xfc9f5cd9f0506d50,0x4fcd54fcd54fcd54,0x4f5cd54fcd54fcd5,0x1d054f54f554f005,0x4f5554f01dcd54f0,0x72df343dfbe2df05,0xef2dfbf2dfdb2dfa,0xf732df532df953df,0x2df50273df059c2d,0xf013dfc8fe03df4d,0xdf11f0f63df0113d,0x2df9d2df8d2df7d2,0xdf063df36f0550ad,0x473df05a82df252,0xf23dfe23df392df5,0x2df692dfbcf0abf0,0xf526f050a0df5079,0xf005502e597f058b,0xdf00a0df097f0e0d,0x2df0a0df2af000a0,0x5c050505c0b1]) b1h b6z b6C rfl (by decide+kernel)
def b6Q:=toC16 b2B
theorem b6D:26=b2B.length:=rfl
def b5l:=[a5U]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5m:LevelN true b1e 10 b5l:=levelStep_fast (nl:=26) (nx:=b6Q) (decHints b1k 38 [0x3f1e6d1d6d00fe1d,0xd4f80fe0fd2ff2fa,0xf11f91f71f61fc9f,0xfd9f03fe2f1e6d52,0x6dccfbcf13fc4f42,0x3f32f62f81fb0f2e,0x83f6e6d9]) b1h b6A b6D rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c2U:LowN true b1f b1e 11:=lowSearch b1g b5m (by decide+kernel)
def T_raw:=16188437396929961984
def wit:Circuit:=⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool, wit.eval (List.ofFn x)=fOf T_raw x:=witOK_sound wit_legal (by decide+kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13:=⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t):13 ≤ t:=by
  by_contra! hlt; exact tooSmall_two_not (T:=T_raw) (Tp:=b1e) (V:=13) (p0:=33) (p1:=49) (p2:=51) (p3:=59) (by decide+kernel) (by decide+kernel) b1g (by change LowN true b1f b1e 11; exact c2U) h hlt
end PEqualNP.Outside.V_meta_127198__k13

theorem PEqualNP.Outside.V_meta_127198__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16188437396929961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16188437396929961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127198__k13.upper, PEqualNP.Outside.V_meta_127198__k13.lower⟩
