import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129274__k13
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
def b0:=0xf0f0f0f0f0f0f0f0
def b6:=0xffff0000ffff0000
def c8:=0xff00ff00ff00ff00
def c9:=0xaaaaaaaaaaaaaaaa
def d0:=0xcccccccccccccccc
def d2:=0xffffaaaaffffaaaa
def d3:=0xeeeeeeeeeeeeeeee
def d6:=0xf0f00000f0f0
def e2:=0x4444444444444444
def e3:=0xaaaa0000aaaa
def e4:=0xa0a0a0a0a0a0a0a0
def e7:=0x5050505050505050
def e9:=0xe0e0e0e0e0e0e0e0
def f1:=0xff00aa00ff00aa00
def f3:=0xff00aa00ff00aa
def g3:=0xe0e0e0e0e0e0e0e
def g7:=0xffff0a0affff0a0a
def g8:=0xff00fff0ff00fff0
def h0:=0xfff0fff0fff0fff0
def h2:=0xff000f00ff000f00
def h4:=0xf0f0a0a0f0f0a0a
def i0:=0xf0f0a0a0f0f0a0a0
def i1:=0xff000000ff0000
def i2:=0xeeee0000eeee
def i3:=0xfffff0f0fffff0f0
def i4:=0xffffff00ffffff00
def i5:=0xf0f00000f0f00000
def i6:=0xffff5050ffff5050
def i7:=0x5555000055550000
def i8:=0xeeee0e0eeeee0e0e
def i9:=0xf000f000f000f00
def j2:=0xffaaffaaffaaffaa
def j3:=0xc0c0c0c0c0c0c0c
def j8:=0xccccfcfcccccfcfc
def j9:=0xcccc0c0ccccc0c0c
def k1:=0xffff4444ffff4444
def k4:=0xffa0ffa0ffa0ffa0
def k6:=0x5500550055005500
def k7:=0xa0a0a0a0a0a0a0a
def l0:=0xfafafafafafafafa
def l1:=0xf0f05050f0f05050
def l2:=0xffff0e0effff0e0e
def l3:=0x5f005f005f005f00
def l4:=0xaa00aa00aa00aa
def l5:=0xecececececececec
def l6:=0xffffccccffffcccc
def l7:=0xeeee0000eeee0000
def l8:=0xffe0ffe0ffe0ffe0
def l9:=0xff000a00ff000a
def n8:=0xffffa0a0ffffa0a0
def n9:=0x4444f4f44444f4f4
def o2:=0xaaaa0a0aaaaa0a0a
def o4:=0xee00ee00ee00ee
def o6:=0xf000f000f000f000
def o7:=0x4c4c4c4c4c4c4c4c
def p3:=0xc0c0c0c0c0c0c0c0
def p4:=0xffff0f00ffff0f00
def p9:=0xaa00aa00aa00aa00
def q2:=0xcccceeeecccceeee
def q4:=0xaaaa0000aaaa0000
def q7:=0xcccc4444cccc4444
def r0:=0xeeeeaeaeeeeeaeae
def r2:=0xffccffccffccffcc
def r4:=0xafafaaaaafafaaaa
def s0:=0xe0e0e4e4e0e0e4e4
def s1:=0xeeeeaaaaeeeeaaaa
def s2:=0xaaaafafaaaaafafa
def s3:=0xaaffaaaaaaffaaaa
def s4:=0x505000005050
def s5:=0xff000000ff00
def s6:=0x1f001f001f001f00
def s7:=0xeeee4444eeee4444
def s8:=0xcc00cc00cc00cc
def s9:=0xcccc0000cccc
def t2:=0xf4f4f4f4f4f4f4f4
def t3:=0xf000f000f000f0
def t4:=0x3333000033330000
def t6:=0xaeaeaeaeaeaeaeae
def t8:=0xffaaaaaaffaaaaaa
def t9:=0xffff0c0cffff0c0c
def u4:=0xf0f00000f0f0000
def u5:=0xffff5500ffff5500
def u6:=0x5555444455554444
def u7:=0xe4e4e4e4e4e4e4e4
def u8:=0xfcfcfcfcfcfcfcfc
def v2:=0xf0faaaa0f0faaaa
def w0:=0xaaeeaaeeaaeeaaee
def w1:=0x5555aaaa5555aaaa
def w2:=0xffffaa00ffffaa00
def w3:=0xffffe0e0ffffe0e0
def w4:=0x444400004444
def w5:=0x2222222222222222
def w6:=0xa0a0f0f0a0a0f0f0
def w7:=0x5050f0f05050f0f0
def w8:=0x5f5f0a0a5f5f0a0a
def w9:=0x5555550055555500
def x8:=0xbbbbaaaabbbbaaaa
def x9:=0xfff0faf0fff0faf0
def y0:=0xfffff000fffff000
def y1:=0xe0e00000e0e0
def y2:=0xf0ff0f00f0ff0f0
def y5:=0xf5f0f5f0f5f0f5f0
def y6:=0xfffffafafffffafa
def y7:=0xcc00cc00cc00cc00
def y8:=0xff000000ff000000
def y9:=0xfafa0000fafa
def z0:=0xf0f0f000f0f0f00
def z2:=0x4444545444445454
def z4:=0x44ee44ee44ee44ee
def z5:=0xb0b0b0b0b0b0b0b0
def z6:=0xffe0aaa0ffe0aaa0
def aA:=0xfff00f00fff00f00
def aB:=0x3030303030303030
def aC:=0xf0f0f000f0f0f000
def aD:=0xeee0eee0eee0eee
def aE:=0x3300330033003300
def aF:=0xbbbb0000bbbb0000
def aG:=0xc4c4c4c4c4c4c4c4
def aH:=0xff50ff50ff50ff50
def aI:=0xa0a00000a0a0
def aJ:=0x1f1f0a0a1f1f0a0a
def aK:=0xf0a0f0a0f0a0f0a0
def aL:=0xffe0eae0ffe0eae0
def aM:=0x5550555055505550
def aN:=0x5a5a5a5a5a5a5a5a
def aO:=0xeaeaeaeaeaeaeaea
def aP:=0xeeeecccceeeecccc
def aQ:=0xf0f0fafaf0f0fafa
def aR:=0xff005500ff005500
def aS:=0xf4f40000f4f4
def aT:=0x5454545454545454
def aU:=0xff000a00ff000a00
def aV:=0xff44ff44ff44ff44
def aW:=0xffc0ffc0ffc0ffc0
def aX:=0xee44ee00ee44ee
def aY:=0xc0c0c4c4c0c0c4c4
def aZ:=0xf0f0f000f0f0f0
def bA:=0xafaf0000afaf0000
def bB:=0xf0f0c0c0f0f0c0c0
def bC:=0x5555505055555050
def bD:=0x8888888888888888
def bE:=0xa0a0aaaaa0a0aaaa
def bF:=0xcceecceecceeccee
def bG:=0xfff0f0f0fff0f0f0
def bH:=0xffffc0c0ffffc0c0
def bI:=0xf000f0f0f000f0f0
def bJ:=0xf050f050f050f050
def bK:=0xf5f50000f5f50000
def bL:=0xffa0aaa0ffa0aaa0
def bM:=0xfff0aaa0fff0aaa0
def bN:=0xffff00ccffff00cc
def bO:=0xfcfc0000fcfc
def bP:=0x5500555055005550
def bQ:=0x5f5f00005f5f0000
def bR:=0xbbaabbaabbaabbaa
def bS:=0xe0e0a0a0e0e0a0a0
def bT:=0xff00ff50ff00ff50
def bU:=0xffaaafaaffaaafaa
def bV:=0xffcceeccffcceecc
def bW:=0xe4e40000e4e4
def bX:=0xcc44cc00cc44cc
def bY:=0x5f5f5f005f5f5f00
def bZ:=0xaf00af00af00af00
def cA:=0xfaf0faf0faf0faf0
def cB:=0xff00aaa0ff00aaa0
def cC:=0xaeae0000aeae
def cD:=0xffaa0000ffaa
def cE:=0xfff00000fff0
def cF:=0x4e4e4e4e4e4e4e4e
def cG:=0xaaaaaa00aaaaaa00
def cH:=0xcccc0000cccc0000
def cI:=0xcccc8888cccc8888
def cJ:=0x5500f5f05500f5f0
def cK:=0xc0c0f0f0c0c0f0f0
def cL:=0xf000f050f000f050
def cM:=0xf1f1a0a0f1f1a0a0
def cN:=0xff00ffaaff00ffaa
def cO:=0xffff00aaffff00aa
def cP:=0xffff4c4cffff4c4c
def cQ:=0xffff5f00ffff5f00
def cR:=0xffffffaaffffffaa
def cS:=0xccc0ccc0ccc0ccc
def cT:=0xf0f0c0c0f0f0c0c
def cU:=0xa0aaa0aaa0aaa0aa
def cV:=0xbb00bb00bb00bb00
def cW:=0xc0c0ccccc0c0cccc
def cX:=0xcccc8c8ccccc8c8c
def cY:=0xccccdcdcccccdcdc
def cZ:=0xcfcfcccccfcfcccc
def dA:=0xe0ffa0aae0ffa0aa
def dB:=0xff00fa00ff00fa00
def dC:=0xffff3300ffff3300
def dD:=0xf0ffafa0f0ffafa
def dE:=0x3333222233332222
def dF:=0x3f003f003f003f00
def dG:=0xaa00aaaaaa00aaaa
def dH:=0xafaaafaaafaaafaa
def dI:=0xafaf0a0aafaf0a0a
def dJ:=0xe0eee0eee0eee0ee
def dK:=0xf0ffa0aaf0ffa0aa
def dL:=0xfaaafaaafaaafaaa
def dM:=0xff000e00ff000e00
def dN:=0xffeeeeeeffeeeeee
def dO:=0xffffeeeeffffeeee
def dP:=0xff000e00ff000e
def dQ:=0xff00cc00ff00cc
def dR:=0xcececececececece
def dS:=0xeeee0a0aeeee0a0a
def dT:=0xf0fff0faf0fff0fa
def dU:=0xfafaaaaafafaaaaa
def dV:=0xff00faf0ff00faf0
def dW:=0xff33ff00ff33ff00
def dX:=0xff55ff00ff55ff00
def dY:=0xe0e00000e0e
def dZ:=0x550000005500
def eA:=0xecec0000ecec
def eB:=0xaaaaaa00aaaaaa
def eC:=0xccaaee00ccaaee
def eD:=0xf050f000f050f0
def eE:=0xffa0aa00ffa0aa
def eF:=0xe0eaeae0e0eaeae
def eG:=0x5f5f4c4c5f5f4c4c
def eH:=0xa0eca0eca0eca0ec
def eI:=0xa0f0a0f0a0f0a0f0
def eJ:=0xa0ffa0aaa0ffa0aa
def eK:=0xaaa0aaa0aaa0aaa0
def eL:=0xee00ee00ee00ee00
def eM:=0xeeeefefeeeeefefe
def eN:=0xf3f0f3f0f3f0f3f0
def eO:=0xfcf0fcf0fcf0fcf0
def eP:=0xff00af00ff00af00
def eQ:=0xfff05550fff05550
def eR:=0xfff0ff00fff0ff00
def eS:=0xffff1f00ffff1f00
def eT:=0xffff5454ffff5454
def eU:=0xffff5a5affff5a5a
def eV:=0xffff8888ffff8888
def eW:=0x55000000550000
def eX:=0xf0c0f0c0f0c0f0c
def eY:=0x3f3f0c0c3f3f0c0c
def eZ:=0x44cc44cc44cc44cc
def fA:=0x50f050f050f050f0
def fB:=0x5f505f505f505f50
def fC:=0xaaaaa0a0aaaaa0a0
def fD:=0xcfcfcececfcfcece
def fE:=0xefefeeeeefefeeee
def fF:=0xf0faf0faf0faf0fa
def fG:=0xf5f5f0f0f5f5f0f0
def fH:=0xfcccfcccfcccfccc
def fI:=0xffaa0000ffaa0000
def fJ:=0xff00fa00ff00fa
def fK:=0xa0aaaaa0a0aaaaa
def fL:=0xc0caeae0c0caeae
def fM:=0xf0f5a5a0f0f5a5a
def fN:=0x5544554455445544
def fO:=0x5555f0f05555f0f0
def fP:=0xaeeeaeeeaeeeaeee
def fQ:=0xafafaf00afafaf00
def fR:=0xf0fff0f0f0fff0f0
def fS:=0xff00bb00ff00bb00
def fT:=0xffccccccffcccccc
def fU:=0xf5f00000f5f0
def fV:=0xcccccc00cccccc
def fW:=0xff00ee00ff00ee
def fX:=0xaaa0aaa0aaa0aaa
def fY:=0xfff0aaa0fff0aaa
def fZ:=0x1010f0f01010f0f0
def gA:=0x2222aaaa2222aaaa
def gB:=0x3300f3f03300f3f0
def gC:=0x5f000f005f000f00
def gD:=0x8c8c8c8c8c8c8c8c
def gE:=0xcc44cc44cc44cc44
def gF:=0xeeaaeeaaeeaaeeaa
def gG:=0xf030f030f030f030
def gH:=0xf0f0e0e0f0f0e0e0
def gI:=0xf0fcf0fcf0fcf0fc
def gJ:=0xf100f100f100f100
def gK:=0xfcfcf4f4fcfcf4f4
def gL:=0xff11aa00ff11aa00
def gM:=0xff55aa00ff55aa00
def gN:=0xffaa0f0affaa0f0a
def gO:=0xfff0f5f0fff0f5f0
def gP:=0xffff00f0ffff00f0
def gQ:=0xffff4e4effff4e4e
def gR:=0xffffcc00ffffcc00
def gS:=0xf0000000f0
def gT:=0xaaee0000aaee
def gU:=0xffcc0000ffcc
def gV:=0x44444400444444
def gW:=0x5f000a005f000a
def gX:=0xccf0fc00ccf0fc
def gY:=0xec00ec00ec00ec
def gZ:=0xff44ee00ff44ee
def hA:=0xfff0fa00fff0fa
def hB:=0xaff0a0a0aff0a0a
def hC:=0xe0e4e4e0e0e4e4e
def hD:=0xf0a0f0a0f0a0f0a
def hE:=0xf0f0e0e0f0f0e0e
def hF:=0x4040f0f04040f0f0
def hG:=0x4444cccc4444cccc
def hH:=0x4444eeee4444eeee
def hI:=0xbbbbbb00bbbbbb00
def hJ:=0xccff0000ccff0000
def hK:=0xd0d0d0d0d0d0d0d0
def hL:=0xdcdcdcdcdcdcdcdc
def hM:=0xeeeececeeeeecece
def hN:=0xf0f04040f0f04040
def hO:=0xf0f0f4f4f0f0f4f4
def hP:=0xf4f44444f4f44444
def hQ:=0xf5f5a0a0f5f5a0a0
def hR:=0xf5f5f500f5f5f500
def hS:=0xfcfc5454fcfc5454
def hT:=0xfefef4f4fefef4f4
def hU:=0xff00ff44ff00ff44
def hV:=0xffa0fff0ffa0fff0
def hW:=0xffff00eeffff00ee
def hX:=0xffff2222ffff2222
def hY:=0xffff4040ffff4040
def hZ:=0xffff5550ffff5550
def iA:=0xffffbb00ffffbb00
def iB:=0xffffffa0ffffffa0
def iC:=0x44ee000044ee
def iD:=0xb0b00000b0b0
def iE:=0xf0fc0000f0fc
def iF:=0x50005000500050
def iG:=0xffaaaa00ffaaaa
def iH:=0xc0c0e0e0c0c0e0e
def iI:=0xe0e04040e0e0404
def iJ:=0x2a2a2a2a2a2a2a2a
def iK:=0x3030f0f03030f0f0
def iL:=0x3333020233330202
def iM:=0x4040404040404040
def iN:=0x4444040444440404
def iO:=0x4c4c0c0c4c4c0c0c
def iP:=0x5050000050500000
def iQ:=0x5555050055550500
def iR:=0x5f000a005f000a00
def iS:=0xa2a2a2a2a2a2a2a2
def iT:=0xaaaaeeeeaaaaeeee
def iU:=0xacacacacacacacac
def iV:=0xafafafaaafafafaa
def iW:=0xc0c04444c0c04444
def iX:=0xc0f0c0f0c0f0c0f0
def iY:=0xccff88aaccff88aa
def iZ:=0xe000e000e000e000
def jA:=0xe0e00404e0e00404
def jB:=0xe0ffe0eae0ffe0ea
def jC:=0xeaeaeeeeeaeaeeee
def jD:=0xeecceecceecceecc
def jE:=0xf010f010f010f010
def jF:=0xf0f0f5f0f0f0f5f0
def jG:=0xf5f05500f5f05500
def jH:=0xfafaf0f0fafaf0f0
def jI:=0xff00fa50ff00fa50
def jJ:=0xff444444ff444444
def jK:=0xff550000ff550000
def jL:=0xffaaff00ffaaff00
def jM:=0xffeeaaaaffeeaaaa
def jN:=0xfff00000fff00000
def jO:=0xfff05f50fff05f50
def jP:=0xffff44eeffff44ee
def jQ:=0xffffceceffffcece
def jR:=0xffffe4e4ffffe4e4
def jS:=0xffffff0affffff0a
def jT:=0xeee00000eee
def jU:=0x303000003030
def jV:=0xc0c00000c0c0
def jW:=0xf0000000f000
def jX:=0xfaf00000faf0
def jY:=0xf0000000f00000
def jZ:=0xff005a00ff005a
def kA:=0xc4c0c4c0c4c0c4c
def kB:=0xccc0c0c0ccc0c0c
def kC:=0xe000e000e000e00
def kD:=0xe0e0a0a0e0e0a0a
def kE:=0xf0f0f0a0f0f0f0a
def kF:=0xff00ff00ff00ff0
def kG:=0xfff00000fff0000
def kH:=0x1111aaaa1111aaaa
def kI:=0x3f3f2a2a3f3f2a2a
def kJ:=0x44ff444444ff4444
def kK:=0x5050fafa5050fafa
def kL:=0x5555040455550404
def kM:=0x5c5c5c5c5c5c5c5c
def kN:=0x5f5f5a5a5f5f5a5a
def kO:=0x88aa88aa88aa88aa
def kP:=0xa0a0a0f0a0a0a0f0
def kQ:=0xa0e0a0e0a0e0a0e0
def kR:=0xa0f0a0a0a0f0a0a0
def kS:=0xaa22aa22aa22aa22
def kT:=0xaaeeeeeeaaeeeeee
def kU:=0xcccc0cfccccc0cfc
def kV:=0xe4e4f4f4e4e4f4f4
def kW:=0xeeee0404eeee0404
def kX:=0xeeee0e00eeee0e00
def kY:=0xeeeee0e0eeeee0e0
def kZ:=0xf0c0f0c0f0c0f0c0
def lA:=0xf0f000f0f0f000f0
def lB:=0xf0f0f0a0f0f0f0a0
def lC:=0xf0ff0000f0ff0000
def lD:=0xf3f3f0f0f3f3f0f0
def lE:=0xf444f444f444f444
def lF:=0xf444f4f4f444f4f4
def lG:=0xf5e0f5e0f5e0f5e0
def lH:=0xfafa0000fafa0000
def lI:=0xfcfc0c0cfcfc0c0c
def lJ:=0xfcfcf0f0fcfcf0f0
def lK:=0xff003f30ff003f30
def lL:=0xff005f50ff005f50
def lM:=0xff00ee00ff00ee00
def lN:=0xff00ffa0ff00ffa0
def lO:=0xff00fff4ff00fff4
def lP:=0xff0faa0aff0faa0a
def lQ:=0xff330000ff330000
def lR:=0xff33aa22ff33aa22
def lS:=0xffafaaaaffafaaaa
def lT:=0xffc0fff0ffc0fff0
def lU:=0xffcc0000ffcc0000
def lV:=0xffe0ffe4ffe0ffe4
def lW:=0xffecffecffecffec
def lX:=0xffff0eeeffff0eee
def lY:=0xffff0f0affff0f0a
def lZ:=0xffff3030ffff3030
def mA:=0xffffaaa0ffffaaa0
def mB:=0xfffff100fffff100
def mC:=0xe0ee0000e0ee
def mD:=0xf0fa0000f0fa
def mE:=0xf3f00000f3f0
def mF:=0xfcf00000fcf0
def mG:=0x50505000505050
def mH:=0xff004400ff0044
def mI:=0xff00ce00ff00ce
def mJ:=0x404040404040404
def mK:=0xa0f0a0a0a0f0a0a
def mL:=0xcae0cae0cae0cae
def mM:=0x1010101010101010
def mN:=0x1515040415150404
def mO:=0x1f000a001f000a00
def mP:=0x1f001b001f001b00
def mQ:=0x1f1f04041f1f0404
def mR:=0x30f030f030f030f0
def mS:=0x3300bbaa3300bbaa
def mT:=0x3f3f00003f3f0000
def mU:=0x4040444440404444
def mV:=0x4444c4c44444c4c4
def mW:=0x44ff000044ff0000
def mX:=0x4f4f44444f4f4444
def mY:=0x505050f0505050f0
def mZ:=0x50ff505050ff5050
def nA:=0x5544444455444444
def nB:=0x5550505055505050
def nC:=0x5555fafa5555fafa
def nD:=0x55aa55aa55aa55aa
def nE:=0x55ff000055ff0000
def nF:=0x5f005f505f005f50
def nG:=0x5f550f005f550f00
def nH:=0x7070707070707070
def nI:=0x8888aaaa8888aaaa
def nJ:=0xa0a0a0aaa0a0a0aa
def nK:=0xa0a0ececa0a0ecec
def nL:=0xa0ffa0a0a0ffa0a0
def nM:=0xaaaa0808aaaa0808
def nN:=0xaaaa0a00aaaa0a00
def nO:=0xaaaa8888aaaa8888
def nP:=0xaaaaffaaaaaaffaa
def nQ:=0xaafaaafaaafaaafa
def nR:=0xaaff0000aaff0000
def nS:=0xaaffaaeeaaffaaee
def nT:=0xafa0afa0afa0afa0
def nU:=0xafaf0404afaf0404
def nV:=0xafaf8c8cafaf8c8c
def nW:=0xafaffafaafaffafa
def nX:=0xbf00bf00bf00bf00
def nY:=0xc0c0eaeac0c0eaea
def nZ:=0xcccc4c4ccccc4c4c
def oA:=0xccccfefeccccfefe
def oB:=0xdddd0000dddd0000
def oC:=0xdddd8888dddd8888
def oD:=0xe0e0aeaee0e0aeae
def oE:=0xe0e0c4c4e0e0c4c4
def oF:=0xe0e0eeeee0e0eeee
def oG:=0xececfcfcececfcfc
def oH:=0xeeee0c0ceeee0c0c
def oI:=0xefee0f00efee0f00
def oJ:=0xefef4444efef4444
def oK:=0xf0a0a0a0f0a0a0a0
def oL:=0xf0f0a0f0f0f0a0f0
def oM:=0xf0f0aaaaf0f0aaaa
def oN:=0xf0f0b0b0f0f0b0b0
def oO:=0xf0f0f040f0f0f040
def oP:=0xf0f0fff0f0f0fff0
def oQ:=0xf0fef0fef0fef0fe
def oR:=0xf4e4f4e4f4e4f4e4
def oS:=0xf555f000f555f000
def oT:=0xf8f8f8f8f8f8f8f8
def oU:=0xfa50fa50fa50fa50
def oV:=0xfafafa00fafafa00
def oW:=0xfcfc0000fcfc0000
def oX:=0xff005f00ff005f00
def oY:=0xff00ffb0ff00ffb0
def oZ:=0xff00ffccff00ffcc
def pA:=0xff00ffe4ff00ffe4
def pB:=0xff0f0000ff0f0000
def pC:=0xff22ff22ff22ff22
def pD:=0xff4cff4cff4cff4c
def pE:=0xff505050ff505050
def pF:=0xff55f050ff55f050
def pG:=0xff5fff00ff5fff00
def pH:=0xffccff00ffccff00
def pI:=0xffee4444ffee4444
def pJ:=0xffff0e00ffff0e00
def pK:=0xffffa0aaffffa0aa
def pL:=0xffffaaeeffffaaee
def pM:=0xffffaeaeffffaeae
def pN:=0xffffaf00ffffaf00
def pO:=0xffffafaaffffafaa
def pP:=0xffffbbaaffffbbaa
def pQ:=0xffffe0eeffffe0ee
def pR:=0xfffff050fffff050
def pS:=0xfffff0a0fffff0a0
def pT:=0xffffff44ffffff44
def pU:=0x50f0000050f0
def pV:=0x555000005550
def pW:=0xa0aa0000a0aa
def pX:=0xa0f00000a0f0
def pY:=0xa2a20000a2a2
def pZ:=0xaeee0000aeee
def qA:=0xbbaa0000bbaa
def qB:=0xf0fe0000f0fe
def qC:=0xff500000ff50
def qD:=0xbb000000bb0000
def qE:=0xcc00ee00cc00ee
def qF:=0xcc00fc00cc00fc
def qG:=0xccc0cc00ccc0cc
def qH:=0xeeaaee00eeaaee
def qI:=0xeeeeee00eeeeee
def qJ:=0xeef0fe00eef0fe
def qK:=0xfa00fa00fa00fa
def qL:=0xfc00fc00fc00fc
def qM:=0xff00f000ff00f0
def qN:=0xffff0000ffff00
def qO:=0x5050a0a05050a0a
def qP:=0xa0a0aaa0a0a0aaa
def qQ:=0xa5f0a0a0a5f0a0a
def qR:=0xaaa0a0a0aaa0a0a
def qS:=0xccc0c8c0ccc0c8c
def qT:=0xeee0eae0eee0eae
def qU:=0xf5f0a0a0f5f0a0a
def qV:=0xfff0f000fff0f00
def qW:=0x1010505010105050
def qX:=0x1010545410105454
def qY:=0x1100f1001100f100
def qZ:=0x1111444411114444
def rA:=0x1111a0a01111a0a0
def rB:=0x1f005f001f005f00
def rC:=0x22aa22aa22aa22aa
def rD:=0x3300333033003330
def rE:=0x3300f3003300f300
def rF:=0x3333aaaa3333aaaa
def rG:=0x3c3c3c3c3c3c3c3c
def rH:=0x3f000f003f000f00
def rI:=0x444444cc444444cc
def rJ:=0x444444f4444444f4
def rK:=0x44cc444444cc4444
def rL:=0x44ff44ee44ff44ee
def rM:=0x4545444445454444
def rN:=0x4f4f4e4e4f4f4e4e
def rO:=0x5000500050005000
def rP:=0x5050500050505000
def rQ:=0x5050555050505550
def rR:=0x5054505450545054
def rS:=0x50dc50dc50dc50dc
def rT:=0x5150515051505150
def rU:=0x5444544454445444
def rV:=0x5450545054505450
def rW:=0x5454f4f45454f4f4
def rX:=0x5555440055554400
def rY:=0x5f135f005f135f00
def rZ:=0x5f4c5f4c5f4c5f4c
def sA:=0x5f5f50505f5f5050
def sB:=0x5f5f5f0a5f5f5f0a
def sC:=0x7350735073507350
def sD:=0x7777000077770000
def sE:=0x80cc80cc80cc80cc
def sF:=0xa0a00a0aa0a00a0a
def sG:=0xa0a0b0b0a0a0b0b0
def sH:=0xa0a0f4f4a0a0f4f4
def sI:=0xa0ece4eca0ece4ec
def sJ:=0xa8a8a8a8a8a8a8a8
def sK:=0xaa00faf0aa00faf0
def sL:=0xaa0aaa0aaa0aaa0a
def sM:=0xaa88aa88aa88aa88
def sN:=0xaaafaaaaaaafaaaa
def sO:=0xaaffaa00aaffaa00
def sP:=0xaf50af50af50af50
def sQ:=0xafaeafaeafaeafae
def sR:=0xafafa0a0afafa0a0
def sS:=0xafafaeaeafafaeae
def sT:=0xb0b0a0a0b0b0a0a0
def sU:=0xb3a0b3a0b3a0b3a0
def sV:=0xb3b3a0a0b3b3a0a0
def sW:=0xbabababababababa
def sX:=0xbb00bbb0bb00bbb0
def sY:=0xbfaabfaabfaabfaa
def sZ:=0xbfbfaeaebfbfaeae
def tA:=0xc0c00c0cc0c00c0c
def tB:=0xc0e0c4e4c0e0c4e4
def tC:=0xc0eac0eac0eac0ea
def tD:=0xcccc0404cccc0404
def tE:=0xcccc0ccccccc0ccc
def tF:=0xcccc5c5ccccc5c5c
def tG:=0xccccaaaaccccaaaa
def tH:=0xccccacacccccacac
def tI:=0xccccccfcccccccfc
def tJ:=0xccccececccccecec
def tK:=0xcfcfeeeecfcfeeee
def tL:=0xd0d05050d0d05050
def tM:=0xe0e04040e0e04040
def tN:=0xe0e04444e0e04444
def tO:=0xe0e0ffe0e0e0ffe0
def tP:=0xe4e40000e4e40000
def tQ:=0xececa0a0ececa0a0
def tR:=0xeeee00eeeeee00ee
def tS:=0xeeee4040eeee4040
def tT:=0xeeee4400eeee4400
def tU:=0xeeeeaa00eeeeaa00
def tV:=0xeeeececceeeececc
def tW:=0xeeeee000eeeee000
def tX:=0xeeffaaaaeeffaaaa
def tY:=0xefef0e0eefef0e0e
def tZ:=0xefefaaaaefefaaaa
def uA:=0xefefccccefefcccc
def uB:=0xf0505050f0505050
def uC:=0xf0f03030f0f03030
def uD:=0xf0f04444f0f04444
def uE:=0xf0f05000f0f05000
def uF:=0xf0f05500f0f05500
def uG:=0xf0f08080f0f08080
def uH:=0xf0f0a000f0f0a000
def uI:=0xf0f0f050f0f0f050
def uJ:=0xf3f30000f3f30000
def uK:=0xf4f40000f4f40000
def uL:=0xf4f4f444f4f4f444
def uM:=0xf5a0f5a0f5a0f5a0
def uN:=0xf5f5fafaf5f5fafa
def uO:=0xfa00fafafa00fafa
def uP:=0xfaaafafafaaafafa
def uQ:=0xfafafaaafafafaaa
def uR:=0xfcccfcfcfcccfcfc
def uS:=0xfeeef000feeef000
def uT:=0xff000b00ff000b00
def uU:=0xff001f00ff001f00
def uV:=0xff003f00ff003f00
def uW:=0xff00aaaaff00aaaa
def uX:=0xff00afa0ff00afa0
def uY:=0xff00f0f0ff00f0f0
def uZ:=0xff00ff30ff00ff30
def vA:=0xff00fffaff00fffa
def vB:=0xff0aff0aff0aff0a
def vC:=0xff0fff00ff0fff00
def vD:=0xff10ff10ff10ff10
def vE:=0xff30ff30ff30ff30
def vF:=0xff40ff40ff40ff40
def vG:=0xff44ee44ff44ee44
def vH:=0xff4f4444ff4f4444
def vI:=0xff50fa50ff50fa50
def vJ:=0xff50ff00ff50ff00
def vK:=0xffa0faf0ffa0faf0
def vL:=0xffaa5500ffaa5500
def vM:=0xffafff00ffafff00
def vN:=0xffbbaaaaffbbaaaa
def vO:=0xffbbff00ffbbff00
def vP:=0xffcc0a08ffcc0a08
def vQ:=0xffee0e0effee0e0e
def vR:=0xffee5500ffee5500
def vS:=0xfff0afa0fff0afa0
def vT:=0xffff000affff000a
def vU:=0xffff0404ffff0404
def vV:=0xffff0aaaffff0aaa
def vW:=0xffff0f0cffff0f0c
def vX:=0xffff5544ffff5544
def vY:=0xffffd0d0ffffd0d0
def vZ:=0xffffe000ffffe000
def wA:=0xffffeaeaffffeaea
def wB:=0xfffffaaafffffaaa
def wC:=0xffffff50ffffff50
def c0I:=0xdf0e200e21b01e24
def wD:=[c8,b6]
def wE:=[b6,d2]
def wF:=[c8,d2]
def wG:=[b0,b6]
def wH:=[g8,b6]
def wI:=[h0,b6]
def wJ:=[b6,i4]
def wK:=[b0,c8]
def wL:=[b6,i3]
def wM:=[f1,b6]
def wN:=[h2,b6]
def wO:=[j2,b6]
def wP:=[f1,d2]
def wQ:=[b6,i6]
def wR:=[b6,k1]
def wS:=[c8,g7]
def wT:=[b6,l6]
def wU:=[b0,d2]
def wV:=[k4,b6]
def wW:=[b6,n8]
def wX:=[l2,d2]
def wY:=[r2,b6]
def wZ:=[b0,g7]
def xA:=[g7,d2]
def xB:=[b6,g7]
def xC:=[h0,d2]
def xD:=[d0,b0]
def xE:=[l8,b6]
def xF:=[b6,p4]
def xG:=[t8,b6]
def xH:=[b6,t9]
def xI:=[b6,l2]
def xJ:=[b6,u5]
def xK:=[k1,d2]
def xL:=[aH,b6]
def xM:=[p4,d2]
def xN:=[d2,i3]
def xO:=[b6,w2]
def xP:=[b6,w3]
def xQ:=[aA,b6]
def xR:=[c8,i6]
def xS:=[c8,i3]
def xT:=[aW,b6]
def xU:=[h2,d2]
def xV:=[aV,b6]
def xW:=[bG,b6]
def xX:=[bM,b6]
def xY:=[cN,b6]
def xZ:=[c8,y0]
def yA:=[b6,y6]
def yB:=[j2,d2]
def yC:=[bT,b6]
def yD:=[g8,d2]
def yE:=[e9,b6]
def yF:=[c8,n8]
def yG:=[t9,d2]
def yH:=[c8,bN]
def yI:=[b6,y0]
def yJ:=[d2,i4]
def yK:=[d3,b0]
def yL:=[z6,b6]
def yM:=[bU,b6]
def yN:=[d2,y6]
def yO:=[c8,k1]
def yP:=[aU,g7]
def yQ:=[b6,eT]
def yR:=[aL,b6]
def yS:=[x9,d2]
def yT:=[l8,d2]
def yU:=[b0,f1]
def yV:=[cB,b6]
def yW:=[aA,d2]
def yX:=[x9,b6]
def yY:=[dW,b6]
def yZ:=[b6,cO]
def zA:=[eR,b6]
def zB:=[dX,b6]
def zC:=[bK,c8]
def zD:=[e9,d2]
def zE:=[b0,g8]
def zF:=[c8,p4]
def zG:=[cA,b6]
def zH:=[eQ,b6]
def zI:=[y8,b6]
def zJ:=[b6,bH]
def zK:=[i6,i4]
def zL:=[b6,cR]
def zM:=[c9,d0]
def zN:=[b0,i6]
def zO:=[c8,w2]
def zP:=[c8,dC]
def zQ:=[gO,b6]
def zR:=[d3,b6]
def zS:=[i6,d2]
def zT:=[b6,eV]
def zU:=b0::wD
def zV:=c8::wE
def zW:=b0::wF
def zX:=d0::wG
def zY:=b0::wH
def zZ:=c8::wJ
def A0:=d0::wD
def A1:=b0::wE
def A2:=c8::wL
def A3:=f1::wE
def A4:=b0::wM
def A5:=b0::wN
def A6:=l0::wD
def A7:=c8::wQ
def A8:=d3::wD
def A9:=d0::wK
def B0:=c8::wO
def B1:=b0::wP
def B2:=c8::wR
def B3:=c8::wT
def B4:=b0::wS
def B5:=c8::wI
def B6:=e9::wD
def B7:=b0::wV
def B8:=t2::wD
def B9:=c8::wW
def C0:=c8::wY
def C1:=c9::wD
def C2:=d3::wG
def C3:=c9::wG
def C4:=d0::wZ
def C5:=c8::xA
def C6:=c8::wX
def C7:=u8::wD
def C8:=c8::xB
def C9:=b0::wI
def D0:=c8::xF
def D1:=c8::xJ
def D2:=c8::wH
def D3:=d3::wF
def D4:=d0::wF
def D5:=y5::wD
def D6:=k4::wE
def D7:=c9::xD
def D8:=c8::xG
def D9:=c8::xH
def E0:=d3::wU
def E1:=b0::xR
def E2:=e9::wF
def E3:=c8::xC
def E4:=d0::wU
def E5:=c8::xO
def E6:=h0::wE
def E7:=c8::xL
def E8:=c8::xM
def E9:=c8::xK
def F0:=c8::xQ
def F1:=b0::xS
def F3:=h2::wD
def F4:=c8::xW
def F5:=c9::wK
def F6:=i0::wD
def F7:=b6::xN
def F8:=aQ::wD
def F9:=j2::wE
def G0:=l8::wE
def G1:=aR::wD
def G2:=c8::xV
def G4:=c8::xY
def G5:=l1::wD
def G6:=h2::wE
def G7:=g8::wE
def G8:=b0::yH
def G9:=c8::yI
def H0:=c8::xI
def H1:=y8::wD
def H2:=b0::wO
def H3:=h2::wI
def H4:=x9::wE
def H5:=c8::yA
def H6:=b0::xT
def H7:=b0::xB
def H8:=l7::wD
def H9:=bL::wE
def I0:=d3::wE
def I1:=b0::xZ
def I2:=b0::xE
def I3:=b0::yF
def I4:=c8::yB
def I5:=dU::wD
def I6:=s0::wF
def I7:=b0::yV
def I8:=c8::yW
def I9:=b0::yO
def J0:=c8::yQ
def J1:=c8::yG
def J2:=c8::xP
def J3:=c8::yY
def J4:=b0::yC
def J5:=i5::wK
def J6:=c8::yZ
def J7:=b0::zC
def J8:=e9::xE
def J9:=e9::wE
def K0:=r0::wD
def K1:=c8::zH
def K2:=l5::wG
def K3:=t8::wI
def K4:=b0::zI
def K5:=c8::zB
def K6:=b6::yJ
def K7:=c8::wV
def K8:=i8::wF
def K9:=i0::wM
def L0:=l8::xP
def L1:=f1::wF
def L2:=i8::wD
def L3:=b0::zP
def L4:=c8::zQ
def L5:=gK::wD
def L6:=f1::wD
def L7:=c8::zK
def L8:=b0::yP
def L9:=c8::zL
def M0:=eO::wD
def M1:=fR::wD
def M2:=dL::wD
def M3:=d3::wK
def M4:=d3::wP
def M5:=c9::yE
def M6:=s7::wD
def M7:=h2::yM
def M8:=hS::wD
def M9:=b0::zG
def N0:=d0::zE
def N1:=j8::wK
def N2:=b0::xU
def N5:=hT::wD
def N6:=o6::wD
def N7:=c8::xN
def N8:=[b0,c8,bH]
def N9:=b0::zF
def O0:=d0::wI
def O1:=b0::wJ
def O2:=i5::wU
def O3:=i0::wG
def O4:=h2::wH
def O5:=[c8,b6,hZ]
def O6:=aC::wD
def O7:=b6::yN
def O8:=fG::wD
def O9:=c8::zT
def P0:=aL::wE
def P1:=l8::wX
def P2:=i0::wF
def P3:=b0::xA
def P4:=[c9,d0,b6]
def P5:=[c8,gN,b6]
def P6:=b0::xX
def P7:=i5::wF
def P8:=[c8,jO,b6]
def P9:=[c8,b6,jP]
def Q0:=[c8,b6,jR]
def Q1:=bV::wE
def Q2:=e9::zR
def Q3:=gI::wD
def Q4:=[b0,c8,i4]
def Q5:=b0::zO
def Q6:=aO::wD
def Q7:=d0::yU
def Q8:=d0::wV
def Q9:=c8::yN
def R0:=b0::xG
def R1:=r2::wE
def R2:=d0::wN
def R3:=b0::xL
def R4:=hR::wD
def R5:=[b0,hV,b6]
def R6:=gM::wE
def R7:=c8::zA
def R8:=eN::wD
def R9:=[b0,eP,b6]
def S0:=c8::zJ
def S1:=[c8,b6,gR]
def S2:=fH::wD
def S3:=[c8,fT,b6]
def S4:=i5::wD
def S5:=bB::wD
def S6:=[c8,b6,gP]
def S7:=[e2,c9,b0]
def S8:=c9::yK
def S9:=i8::wU
def T0:=b0::yL
def T1:=z6::wE
def T2:=d3::wS
def T3:=l1::wF
def T4:=[b0,dB,d2]
def T5:=d3::wZ
def T6:=d0::zN
def T7:=l8::xI
def T8:=cM::wD
def T9:=hJ::wK
def U0:=[b0,c8,iA]
def U1:=[b0,lO,b6]
def U2:=d3::wM
def U3:=[b0,dV,b6]
def U4:=[c8,b6,lX]
def U5:=b0::yD
def U6:=[c8,b6,eU]
def U7:=aK::wD
def U8:=d0::yE
def U9:=[b0,c8,hW]
def V0:=d3::xE
def V1:=c8::yJ
def V2:=[b0,c8,u5]
def V3:=d0::wH
def V4:=[c8,lS,b6]
def V5:=c8::zS
def V6:=lF::wD
def V7:=[b0,dT,b6]
def V8:=[c8,jM,b6]
def V9:=[b0,lT,b6]
def W0:=j9::wD
def W1:=b0::zA
def W2:=c8::xX
def W3:=l5::wD
def W4:=dB::wE
def W5:=[b0,lN,b6]
def W6:=lG::wD
def W7:=[b6,w2,d2]
def W8:=cA::wD
def W9:=[c8,b6,hX]
def X0:=[c8,b6,dO]
def X1:=bK::wD
def X2:=[c8,jL,b6]
def X3:=[c8,b6,dC]
def X4:=j2::wI
def X5:=[c8,b6,bN]
def X6:=fF::wD
def X7:=jH::wD
def X8:=d0::zU
def X9:=b0::zV
def Y0:=d3::zU
def Y1:=c9::zU
def Y2:=c9::zX
def Y3:=d0::zW
def Y4:=b0::zZ
def Y5:=b0::A3
def Y6:=d3::zW
def Y7:=c9::A0
def Y8:=b0::A2
def Y9:=b0::B0
def Z0:=b0::A7
def Z1:=b0::B3
def Z2:=b0::A6
def Z3:=b0::B2
def Z4:=d0::zY
def Z5:=c9::A9
def Z6:=j8::zU
def Z7:=d0::A1
def Z8:=i0::zU
def Z9:=i5::zU
def a0a:=d0::B7
def a0b:=b0::C0
def a0c:=d0::B4
def a0d:=i5::zW
def a0e:=l1::zU
def a0f:=b0::B5
def a0g:=d0::A5
def a0h:=d3::A1
def a0i:=d0::A4
def a0j:=o6::zU
def a0k:=q2::zU
def a0m:=b0::B9
def a0n:=i8::zU
def a0o:=b0::C7
def a0p:=b0::D2
def a0q:=c9::A8
def a0r:=j9::zU
def a0t:=c9::B6
def a0u:=b0::C5
def a0v:=l5::zU
def a0w:=e9::A8
def a0x:=q7::zU
def a0y:=b0::B8
def a0z:=b0::D1
def a0A:=d3::zV
def a0B:=c9::C4
def a0C:=b0::C8
def a0D:=b0::D8
def a0E:=b0::D0
def a0F:=e9::zV
def a0G:=r0::zU
def a0H:=s1::zU
def a0I:=d0::B6
def a0J:=b0::D6
def a0K:=d0::B1
def a0L:=d0::zV
def a0M:=b0::D9
def a0N:=d3::A4
def a0O:=c9::zY
def a0P:=b0::F3
def a0Q:=s7::zU
def a0R:=b0::E9
def a0S:=d3::B1
def a0T:=i0::A4
def a0U:=b0::E7
def a0V:=b0::E5
def a0W:=u7::zU
def a0X:=b0::E8
def a0Y:=b0::G6
def a0Z:=b0::G7
def a00:=d0::C9
def a01:=c9::C2
def a02:=c9::E4
def a03:=e2::C3
def a04:=d0::E1
def a05:=j8::A5
def a06:=f1::zV
def a07:=b0::H1
def a08:=d3::B4
def a09:=b0::G2
def a1a:=s3::zX
def a1b:=b0::G4
def a1c:=b0::F8
def a1d:=cW::zU
def a1e:=cZ::zU
def a1f:=bJ::zU
def a1g:=c8::F7
def a1h:=d0::B5
def a1i:=b0::G9
def a1j:=c9::zW
def a1k:=c9::D4
def a1l:=c9::H8
def a1m:=d0::F6
def a1n:=b0::I5
def a1o:=b0::G1
def a1p:=e9::zU
def a1q:=bI::zU
def a1r:=b0::H9
def a1s:=i5::B1
def a1t:=b0::J0
def a1u:=d0::F1
def a1v:=b0::H5
def a1w:=e7::zU
def a1x:=aO::zU
def a1y:=l7::zU
def a1z:=aP::zU
def a1A:=j9::zY
def a1B:=aK::zU
def a1C:=b0::C6
def a1D:=d3::A5
def a1E:=b0::J1
def a1F:=b0::D5
def a1G:=b0::K1
def a1H:=d3::zY
def a1I:=b0::I4
def a1J:=aF::zU
def a1K:=b0::K3
def a1L:=aG::zU
def a1M:=b0::J6
def a1N:=d0::H2
def a1O:=d0::F4
def a1P:=aC::zU
def a1Q:=c8::F9
def a1R:=i8::zW
def a1S:=g3::C1
def a1T:=e4::zX
def a1U:=l1::A2
def a1V:=c9::K2
def a1W:=d0::H7
def a1X:=d0::G5
def a1Y:=b0::L9
def a1Z:=b0::K5
def a10:=d0::zZ
def a11:=d0::A6
def a12:=b0::J3
def a13:=b0::M1
def a14:=b0::M2
def a15:=d0::J5
def a16:=c9::J8
def a17:=f3::E0
def a18:=e9::I0
def a19:=b0::M7
def a2a:=l5::A1
def a2b:=b0::M8
def a2c:=i0::zV
def a2d:=b0::L6
def a2e:=d0::G8
def a2f:=r4::zU
def a2g:=b0::N7
def a2h:=z5::zU
def a2i:=b0::L1
def a2j:=e2::C1
def a2k:=b0::H0
def a2l:=d0::J4
def a2m:=c9::A5
def a2n:=x8::zU
def a2o:=b0::O4
def a2p:=b0::O5
def a2q:=b0::E6
def a2r:=p3::A0
def a2s:=b0::O9
def a2t:=b0::K7
def a2u:=c8::E6
def a2v:=c8::K6
def a2w:=e9::G0
def a2x:=s0::zW
def a2y:=c9::L2
def a2z:=b0::P5
def a2A:=r0::zY
def a2B:=w0::zU
def a2C:=d0::P7
def a2D:=d3::I1
def a2E:=d0::D5
def a2F:=p3::zU
def a2G:=d0::I3
def a2H:=c9::Q7
def a2I:=c9::O0
def a2J:=d0::E3
def a2K:=e4::C1
def a2L:=d0::A7
def a2M:=cY::zU
def a2N:=b0::L7
def a2O:=cV::zU
def a2P:=b0::R7
def a2Q:=d0::O6
def a2R:=b0::S0
def a2S:=b0::O8
def a2T:=b0::S1
def a2U:=d0::H6
def a2V:=b0::S2
def a2W:=b0::S3
def a2X:=hK::zU
def a2Y:=bF::zU
def a2Z:=d0::J7
def a20:=bB::zU
def a21:=l0::zV
def a22:=c8::O7
def a23:=b0::S6
def a24:=l0::zZ
def a25:=c9::M3
def a26:=d3::K9
def a27:=c9::T6
def a28:=d3::C6
def a29:=b0::G0
def a3a:=c9::K0
def a3b:=d0::J9
def a3c:=c9::A4
def a3d:=s3::C2
def a3e:=l7::zW
def a3f:=r0::zW
def a3g:=e9::J2
def a3h:=d0::F0
def a3i:=g3::A8
def a3j:=d0::U7
def a3k:=t6::A0
def a3l:=e4::A0
def a3m:=t6::zU
def a3n:=fP::zU
def a3o:=b0::N5
def a3p:=b0::Q3
def a3q:=b0::L5
def a3r:=b0::E3
def a3s:=b0::V1
def a3t:=d0::Q4
def a3u:=s6::M5
def a3v:=d0::I1
def a3w:=gG::zU
def a3x:=c9::H6
def a3y:=c9::I2
def a3z:=c9::Q8
def a3A:=c9::V3
def a3B:=b0::Q9
def a3C:=i7::F5
def a3D:=d0::N8
def a3E:=b0::V4
def a3F:=d0::M9
def a3G:=b0::V5
def a3H:=b0::V6
def a3I:=cX::zU
def a3J:=d0::O3
def a3K:=b0::V8
def a3L:=c8::R1
def a3M:=c9::B7
def a3N:=b0::F9
def a3O:=c9::W0
def a3P:=c9::N0
def a3Q:=c9::R2
def a3R:=c9::N1
def a3S:=d0::L8
def a3T:=b0::W2
def a3U:=b0::P9
def a3V:=b0::J2
def a3W:=b0::Q0
def a3X:=c8::R6
def a3Y:=c9::C9
def a3Z:=b0::W4
def a30:=j8::zY
def a31:=b0::F0
def a32:=hL::zU
def a33:=b0::M0
def a34:=gE::zU
def a35:=d0::S5
def a36:=dR::zU
def a37:=d0::K4
def a38:=u8::zV
def a39:=b0::W9
def a4a:=lA::zU
def a4b:=b0::X1
def a4c:=b0::X3
def a4d:=b0::X4
def a4e:=b0::X5
def a4f:=b0::X6
def a4g:=b0::X7
def a4h:=c9::L0
def a4i:=h4::D3
def a4j:=u7::zW
def a4k:=s0::zV
def a4l:=f3::D7
def a4m:=d0::P3
def a4n:=aT::zU
def a4o:=e9::A3
def a4p:=e7::C4
def a4q:=c9::j9::wG
def a4r:=c9::j8::wG
def a4s:=e9::C6
def a4t:=d3::G5
def a4u:=d3::A7
def a4v:=e4::D4
def a4w:=c9::H3
def a4x:=c9::X8
def a4y:=d0::X9
def a4z:=c9::Y0
def a4A:=d3::X9
def a4B:=e2::Y1
def a4C:=c9::Y3
def a4D:=d0::Y4
def a4E:=c9::Z4
def a4F:=d0::Y5
def a4G:=c9::Z6
def a4H:=d0::Y8
def a4I:=d0::Z0
def a4J:=c9::a0g
def a4K:=c9::X9
def a4L:=d0::Z2
def a4M:=c9::a0c
def a4N:=c9::a0a
def a4O:=e7::X8
def a4P:=c9::a0r
def a4Q:=d0::Y9
def a4R:=d0::Z8
def a4S:=c9::Z7
def a4T:=d0::Z1
def a4U:=c9::a0i
def a4V:=d0::Y0
def a4W:=c9::Z3
def a4X:=d0::a0m
def a4Y:=d0::Z9
def a4Z:=d3::Y5
def a40:=c9::a0v
def a41:=d0::a0d
def a42:=r4::X8
def a43:=d0::a0e
def a44:=c9::a0k
def a45:=c9::Y4
def a46:=c9::a0n
def a47:=t6::X8
def a48:=s3::X8
def a49:=x8::X8
def a5a:=c9::a0w
def a5b:=i7::Z5
def a5c:=d0::a0f
def a5d:=d3::Y8
def a5e:=c9::a0b
def a5f:=n9::Y1
def a5g:=c9::a0I
def a5h:=d0::a0j
def a5i:=e7::Y1
def a5j:=c9::a0x
def a5k:=c9::Z1
def a5l:=d3::Z2
def a5m:=s2::X8
def a5n:=d0::a0b
def a5o:=d0::a0C
def a5p:=d0::a0J
def a5q:=c9::a04
def a5r:=e9::a0A
def a5s:=s7::Y0
def a5t:=d0::a0H
def a5u:=p3::X8
def a5v:=w0::X8
def a5w:=e4::X8
def a5x:=g3::a0q
def a5y:=l3::Y2
def a5z:=f3::Y2
def a5A:=c9::a0y
def a5B:=i7::Y1
def a5C:=i0::X9
def a5D:=d0::a0p
def a5E:=d0::a0E
def a5F:=d0::a0z
def a5G:=d0::a0M
def a5H:=y7::X8
def a5I:=d0::Z3
def a5J:=d3::Z0
def a5K:=c9::a05
def a5L:=c9::a1m
def a5M:=l5::X9
def a5N:=c9::a00
def a5O:=c9::a1A
def a5P:=b0::a06
def a5Q:=d0::a0o
def a5R:=e4::Y7
def a5S:=d3::Z8
def a5T:=c9::a0W
def a5U:=l9::a0B
def a5V:=c9::a0K
def a5W:=c9::a1J
def a5X:=d0::a0F
def a5Y:=c9::a1z
def a5Z:=d3::a0e
def a50:=d0::a0u
def a51:=c9::a1d
def a52:=c9::a1e
def a53:=d3::a0j
def a54:=d0::a0U
def a55:=i9::Y2
def a56:=d0::a0D
def a57:=b0::a1Q
def a58:=o7::Y1
def a59:=c9::a09
def a6a:=e4::Z7
def a6b:=c9::a1L
def a6c:=l7::Y6
def a6d:=c9::a1X
def a6e:=c9::Y8
def a6f:=c9::a1N
def a6g:=c9::a1a
def a6h:=c9::a1h
def a6i:=c9::a1O
def a6j:=d3::Y4
def a6k:=d0::a1f
def a6l:=e7::Y7
def a6m:=l7::Y0
def a6n:=d3::a0d
def a6o:=t4::Y1
def a6p:=c9::a08
def a6q:=e4::Y3
def a6r:=e2::a1w
def a6s:=c9::a2h
def a6t:=c9::a0o
def a6u:=s3::Y0
def a6v:=e4::a0L
def a6w:=d0::a0X
def a6x:=c9::a0p
def a6y:=o2::X8
def a6z:=c9::Y9
def a6A:=c9::a11
def a6B:=d0::a0V
def a6C:=d3::a0f
def a6D:=d0::a1B
def a6E:=e9::Y0
def a6F:=e4::Y2
def a6G:=d0::a1P
def a6H:=p9::Y2
def a6I:=e4::Y1
def a6J:=d0::a1q
def a6K:=c9::Z9
def a6L:=o6::X9
def a6M:=b0::a2u
def a6N:=b0::a2v
def a6O:=cH::X8
def a6P:=d0::a07
def a6Q:=s0::X9
def a6R:=e9::X9
def a6S:=d3::a0z
def a6T:=c9::a0G
def a6U:=d3::Z3
def a6V:=l3::a1V
def a6W:=c9::a2G
def a6X:=aY::X9
def a6Y:=c9::a1W
def a6Z:=c9::a2L
def a60:=c9::a1y
def a61:=c9::a2l
def a62:=c9::a2O
def a63:=c9::a1u
def a64:=d0::a1c
def a65:=d0::a1v
def a66:=c9::a10
def a67:=c9::a2r
def a68:=bZ::X8
def a69:=aZ::Y7
def a7a:=d0::a1b
def a7b:=d0::a13
def a7c:=d0::a2T
def a7d:=c9::a2U
def a7e:=c9::a2V
def a7f:=c9::a2W
def a7g:=bR::X8
def a7h:=d0::a1p
def a7i:=d0::a1x
def a7j:=c9::a1p
def a7k:=bE::X8
def a7l:=c9::a2Z
def a7m:=b0::a21
def a7n:=b0::a22
def a7o:=bA::X8
def a7p:=d0::a1M
def a7q:=d0::a1n
def a7r:=c9::a15
def a7s:=b0::a1g
def a7t:=d3::a0T
def a7u:=aD::Y1
def a7v:=d6::Y6
def a7w:=z4::Y1
def a7x:=c9::a2e
def a7y:=f3::a0h
def a7z:=eY::Y1
def a7A:=fQ::X8
def a7B:=g3::Y7
def a7C:=cF::Y1
def a7D:=c9::a3v
def a7E:=f3::a02
def a7F:=d3::a0u
def a7G:=e2::a1j
def a7H:=z2::Y1
def a7I:=c9::a3D
def a7J:=e7::Y3
def a7K:=c9::Y6
def a7L:=w8::Z7
def a7M:=d0::a0T
def a7N:=d0::a1E
def a7O:=e7::Y2
def a7P:=c9::a3I
def a7Q:=c9::a3J
def a7R:=g3::a1l
def a7S:=w1::Z5
def a7T:=w1::X8
def a7U:=g3::a0A
def a7V:=d0::a3K
def a7W:=c9::a0Q
def a7X:=c9::a2M
def a7Y:=c9::a3S
def a7Z:=c9::Z0
def a70:=d3::a0m
def a71:=bJ::X9
def a72:=aK::X9
def a73:=l1::Y9
def a74:=b0::a3X
def a75:=c9::a07
def a76:=e7::Y0
def a77:=d0::a1s
def a78:=c9::a2E
def a79:=e4::Y0
def a8a:=s1::Y0
def a8b:=d0::a0Y
def a8c:=d0::a0Z
def a8d:=d3::a1c
def a8e:=j9::X8
def a8f:=d0::a1i
def a8g:=d0::a2R
def a8h:=d0::a0P
def a8i:=d0::Z6
def a8j:=d0::a0y
def a8k:=d0::a1F
def a8l:=d0::a33
def a8m:=d0::a2X
def a8n:=d0::a14
def a8o:=eL::Y0
def a8p:=c9::a2F
def a8q:=c9::a0L
def a8r:=c9::a34
def a8s:=c9::a35
def a8t:=d0::a2s
def a8u:=c9::a2Y
def a8v:=c9::a36
def a8w:=d0::a20
def a8x:=c9::a37
def a8y:=iT::X8
def a8z:=b0::a38
def a8A:=d0::a12
def a8B:=d0::a1Z
def a8C:=d0::a1Y
def a8D:=d0::a2t
def a8E:=c9::a3g
def a8F:=c9::a3h
def a8G:=c9::j9::B5
def a8H:=s2::a1h
def a8I:=o4::a1S
def a8J:=h4::Y6
def a8K:=aM::Y0
def a8L:=w0::Y0
def a8M:=iU::X8
def a8N:=t6::Y0
def a8O:=iV::X8
def a8P:=d3::a1G
def a8Q:=d3::a0E
def a8R:=d3::a1i
def a8S:=aB::Y1
def a8T:=c9::a3t
def a8U:=e2::e4::zU
def a8V:=d3::a2i
def a8W:=f3::a03
def a8X:=e2::a3c
def a8Y:=c9::a0N
def a8Z:=[c9,b0,c8,jJ,b6]
def a80:=i8::Y6
def a81:=i8::X9
def a82:=d3::a2c
def a83:=d3::a0Y
def a84:=d3::a0Z
def a85:=i1::Y2
def a86:=i9::a03
def a87:=c9::a3F
def a88:=w8::a1T
def a89:=w8::Y2
def a9a:=d0::a0R
def a9b:=d0::a3G
def a9c:=eG::Y1
def a9d:=c9::a1t
def a9e:=e4::Y5
def a9f:=e4::X9
def a9g:=c9::a3m
def a9h:=c9::Y5
def a9i:=[c9,d0,b0,dK,b6]
def a9j:=e2::c9::B4
def a9k:=aN::Y7
def a9l:=eJ::Y2
def a9m:=c9::a3H
def a9n:=h4::Y2
def a9o:=e4::a0i
def a9p:=c9::d0::B9
def a9q:=d3::a1C
def a9r:=d3::a1n
def a9s:=e4::a3z
def a9t:=w6::Y7
def a9u:=bF::X9
def a9v:=aP::X9
def a9w:=o2::Y7
def a9x:=c9::s2::A0
def a9y:=u6::Y1
def a9z:=c9::kV::zU
def a9A:=c9::oJ::zU
def a9B:=e2::a0O
def a9C:=u7::X9
def a9D:=c9::a0P
def a9E:=k6::Y1
def a9F:=c9::d0::R5
def a9G:=c9::a0U
def a9H:=k6::Y0
def a9I:=c9::oF::zU
def a9J:=c9::d3::F4
def a9K:=q2::a1o
def a9L:=d3::a0C
def a9M:=d3::a0V
def a9N:=c9::d0::M0
def a9O:=d3::a2p
def a9P:=c9::d0::E7
def a9Q:=r4::Y0
def a9R:=r4::fE::zU
def a9S:=d0::a3Z
def a9T:=d0::a1r
def a9U:=fD::X9
def a9V:=[c9,d0,b0,c8,lQ]
def a9W:=j9::X9
def a9X:=j8::X9
def a9Y:=d0::a2N
def a9Z:=d3::a0X
def a90:=d3::a29
def a91:=d0::a2q
def a92:=d3::a1o
def a93:=hN::Z3
def a94:=b0::t2::zV
def a95:=c9::d0::R9
def a96:=fV::Y1
def a97:=cS::Y1
def a98:=c9::d0::b0::wY
def a99:=dF::Y2
def b0a:=e2::Y0
def b0b:=d0::a32
def b0c:=d0::a2S
def b0d:=d0::a2g
def b0e:=dH::X8
def b0f:=y7::Y0
def b0g:=d0::gF::zU
def b0h:=d0::Y6
def b0i:=d0::a1I
def b0j:=d3::Y9
def b0k:=c9::a2n
def b0l:=c9::cK::zU
def b0m:=c9::a2Q
def b0n:=j8::a0P
def b0o:=c9::jD::zU
def b0p:=k6::Y2
def b0q:=c9::d0::O1
def b0r:=c9::a1q
def b0s:=c9::a3k
def b0t:=c9::d0::S4
def b0u:=b0::a3L
def b0v:=q4::Y1
def b0w:=d3::Z9
def b0x:=c9::d0::A2
def b0y:=cK::X8
def b0z:=w6::Y1
def b0A:=d0::a23
def b0B:=b0::a24
def b0C:=b0::c8::j2::wL
def b0D:=[b0,c8,b6,i3,i4]
def b0E:=[d0,b0,c8,oZ,b6]
def b0F:=d0::a09
def b0G:=d0::b0::c8::xT
def b0H:=[d0,b0,c8,pH,b6]
def b0I:=d0::a2P
def b0J:=d0::a4e
def b0K:=d0::a4c
def b0L:=d0::a4d
def b0M:=[d0,b0,c8,b6,lZ]
def b0N:=[b0,c8,b6,d2,l6]
def b0O:=[b0,c8,b6,d2,cR]
def b0P:=c9::a4y
def b0Q:=e4::a4x
def b0R:=e7::a4x
def b0S:=c9::a4D
def b0T:=c9::a4H
def b0U:=c9::a4I
def b0V:=c9::a4L
def b0W:=e4::a4y
def b0X:=c9::a4T
def b0Y:=c9::a4R
def b0Z:=c9::a4X
def b00:=c9::a4F
def b01:=c9::a4Y
def b02:=c9::a43
def b03:=c9::a4V
def b04:=c9::a4Q
def b05:=c9::a5h
def b06:=i7::a4x
def b07:=c9::a5c
def b08:=d6::a4x
def b09:=c9::a5u
def b1a:=c9::a41
def b1b:=c9::a5n
def b1c:=c9::a5E
def b1d:=c9::a5F
def b1e:=c9::a5G
def b1f:=c9::a48
def b1g:=c9::a5I
def b1h:=c9::a5d
def b1i:=k7::a4x
def b1j:=e2::a4K
def b1k:=c9::a5o
def b1l:=c9::a4A
def b1m:=q4::a4x
def b1n:=e7::a4y
def b1o:=c9::a47
def b1p:=e4::a4z
def b1q:=e7::a4z
def b1r:=k6::a4x
def b1s:=w6::a4x
def b1t:=c9::a5H
def b1u:=c9::a5D
def b1v:=j3::a4x
def b1w:=e2::a4W
def b1x:=c9::a49
def b1y:=o2::a4x
def b1z:=p9::a4x
def b1A:=c9::a54
def b1B:=c9::a5Q
def b1C:=c9::a42
def b1D:=t4::a4x
def b1E:=c9::a5m
def b1F:=e2::a4x
def b1G:=c9::a6m
def b1H:=d0::a4A
def b1I:=c9::a6B
def b1J:=e2::a45
def b1K:=u6::a4x
def b1L:=w9::a4x
def b1M:=c9::a5v
def b1N:=c9::a6j
def b1O:=e4::a40
def b1P:=c9::a6k
def b1Q:=c9::a6G
def b1R:=c9::a6O
def b1S:=bD::a4x
def b1T:=d6::a4C
def b1U:=i9::a4x
def b1V:=c9::a7c
def b1W:=c9::a6C
def b1X:=e4::a4N
def b1Y:=cG::a4x
def b1Z:=c9::a6D
def b10:=c9::a5l
def b11:=i1::a4x
def b12:=c9::a6E
def b13:=d0::a57
def b14:=w7::a4x
def b15:=c9::a6J
def b16:=t3::a4x
def b17:=c9::a6P
def b18:=d3::a5C
def b19:=c9::a8e
def b2a:=c9::a8f
def b2b:=c9::a8g
def b2c:=s5::a4x
def b2d:=h4::a4x
def b2e:=c9::a68
def b2f:=s8::a4x
def b2g:=c9::a8i
def b2h:=i1::a4B
def b2i:=f3::a4S
def b2j:=e2::a5W
def b2k:=e2::a5A
def b2l:=e2::a6e
def b2m:=fN::a4x
def b2n:=aM::a4x
def b2o:=bC::a4x
def b2q:=c9::a5t
def b2r:=c9::a7b
def b2t:=c9::a8j
def b2u:=c9::a8k
def b2v:=c9::a8l
def b2w:=c9::a65
def b2x:=k7::a4z
def b2y:=e2::a5B
def b2z:=c9::a8t
def b2A:=e2::a5i
def b2B:=c9::a7h
def b2C:=c9::a8w
def b2D:=c9::a8y
def b2E:=d0::a5C
def b2F:=d0::a7m
def b2G:=d0::a7n
def b2H:=c9::a7o
def b2I:=c9::a8A
def b2J:=c9::a8B
def b2K:=c9::a8C
def b2L:=c9::a7p
def b2M:=d0::a5P
def b2N:=c9::a8D
def b2O:=u4::a4x
def b2P:=aB::a4x
def b2Q:=l4::a4x
def b2R:=w5::a4x
def b2S:=c9::a7A
def b2T:=c9::a9Y
def b2U:=c9::a5J
def b2V:=c9::a8h
def b2W:=l4::a4y
def b2X:=f3::a4x
def b2Y:=d6::a6h
def b2Z:=s9::a4x
def b20:=s8::a4z
def b21:=o4::a4z
def b22:=j3::a4z
def b23:=g3::a4z
def b24:=t4::a4B
def b25:=e2::a59
def b26:=e2::a5e
def b27:=e2::a5k
def b28:=aT::a4x
def b29:=c9::b0c
def b3a:=c9::b0d
def b3b:=d6::a4J
def b3c:=d6::a4E
def b3d:=l3::a6F
def b3e:=e4::a5e
def b3f:=i9::a4z
def b3g:=k6::a4z
def b3h:=c9::a53
def b3i:=j3::a5R
def b3j:=e2::a6z
def b3k:=c9::a50
def b3l:=c9::a8o
def b3m:=c9::a8m
def b3n:=cI::a4y
def b3o:=e4::a5k
def b3p:=i9::a4S
def b3q:=e2::a6I
def b3r:=i7::a4y
def b3s:=dG::a4x
def b3t:=w5::a4y
def b3u:=c9::a7q
def b3v:=c9::b0w
def b3w:=c9::b0y
def b3x:=c9::b0A
def b3y:=bQ::a4x
def b3z:=c9::a7a
def b3A:=c9::b0E
def b3B:=c9::b0F
def b3C:=c9::b0G
def b3D:=c9::b0H
def b3E:=c9::b0I
def b3F:=c9::b0J
def b3G:=c9::b0K
def b3H:=c9::b0L
def b3I:=d0::a6M
def b3J:=d0::a6N
def b3K:=c9::b0M
def b3L:=c9::a64
def b3M:=d3::a6L
def b3N:=d3::a5P
def b3O:=aE::a4x
def b36:=10995706271387654296
def b5f:=[0,1,2]
def b7S:L N3:=[(0,2,3),(1,1,3),(2,0,4)]
theorem b6E:baseOK b36 b5f b7S=true:=by decide+kernel
def b7U:L SliceD:=[]
theorem b65:∀ s∈b7U,SliceProp true b5f b36 s:=fun _ h=>by cases h
def c0s:List (Nat×L N3):=[]
def b5N:Tabs:=(c0s.map (mkCut true b7U),[],[[]],[3,4,7],[0,1,2,5,6])
theorem b9W:TabsP true b5f b36 b5N:=mkTabsP (cutsGood b65 (by decide+kernel)) (by decide+kernel)
def b9U:=[8,16,128]
def b9V:=[1,2,4,32,64]
def b7R:=toC16 b5N.cuts
def b7T:=toC16 (b5N.kws.map mkKwM)
theorem b5g:DagCfg true b5f b36 b7S b5N 0 0 31 3 5 32 1057 32767 b9U b9V b7R b7T:=mkDagCfg b6E b9W (by decide+kernel)
def b6F:L LN:=[[0,1,2,3]]
def b5h:=[[0x3232323232323232,c9],[aT,d0]]
theorem b7W:LevelN true b36 1 b5h:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6F 0 []) b5g (LevelN_nil true b36 0) rfl rfl (by decide+kernel)
def b71:=toC16 b5h
theorem b7Z:2=b5h.length:=rfl
def b5i:=[aB::zM,e7::zM,[c9,d0,l0],[c9,d0,u8]]
theorem b7X:LevelN true b36 2 b5i:=levelStep_fast (nl:=2) (nx:=b71) (decHints b6F 2 [16]) b5g b7W b7Z rfl (by decide+kernel)
def b72:=toC16 b5i
theorem b70:4=b5i.length:=rfl
def b7V:=[D7]
theorem b7Y:LevelN true b36 3 b7V:=levelStep_fast (nl:=4) (nx:=b72) (decHints b6F 4 [786]) b5g b7X b70 rfl (by decide+kernel)
theorem c0t:LowN true b5f b36 4:=lowSearch b6E b7Y (by decide+kernel)
def b38:=7957419012188434030
def b5k:=[0,1,2]
def b8a:L N3:=[(0,0,1),(1,0,2),(2,3,7)]
theorem b5j:baseOK b38 b5k b8a=true:=by decide+kernel
def b8c:L SliceD:=[]
theorem b7F:∀ s∈b8c,SliceProp true b5k b38 s:=fun _ h=>by cases h
def c0u:List (Nat×L N3):=[]
def b5V:Tabs:=(c0u.map (mkCut true b8c),[],[[]],[1,2,3,5,6],[0,4,7])
theorem b93:TabsP true b5k b38 b5V:=mkTabsP (cutsGood b7F (by decide+kernel)) (by decide+kernel)
def b91:=[2,4,8,32,64]
def b92:=[1,16,128]
def b79:=toC16 b5V.cuts
def b8b:=toC16 (b5V.kws.map mkKwM)
theorem b5l:DagCfg true b5k b38 b8a b5V 0 0 7 5 3 8 4681 32767 b91 b92 b79 b8b:=mkDagCfg b5j b93 (by decide+kernel)
def b6O:L LN:=[[0,1,2,3]]
def b5m:=[[iS,d0],[c9,aG]]
theorem b8e:LevelN true b38 1 b5m:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6O 0 []) b5l (LevelN_nil true b38 0) rfl rfl (by decide+kernel)
def b8j:=toC16 b5m
theorem b8h:2=b5m.length:=rfl
def b5n:=[k7::zM,j3::zM,e4::zM,[c9,p3,d0]]
theorem b8f:LevelN true b38 2 b5n:=levelStep_fast (nl:=2) (nx:=b8j) (decHints b6O 2 [1]) b5l b8e b8h rfl (by decide+kernel)
def b8k:=toC16 b5n
theorem b8i:4=b5n.length:=rfl
def b8d:=[D7]
theorem b8g:LevelN true b38 3 b8d:=levelStep_fast (nl:=4) (nx:=b8k) (decHints b6O 4 [0x1302]) b5l b8f b8i rfl (by decide+kernel)
theorem b6N:LowN true b5k b38 4:=lowSearch b5j b8g (by decide+kernel)
def b39:=1880844493789993498
def b5o:=[0,1,2]
def b8m:L N3:=[(0,0,1),(1,4,6),(2,0,4)]
theorem b4F:baseOK b39 b5o b8m=true:=by decide+kernel
def b8o:L SliceD:=[]
theorem b7G:∀ s∈b8o,SliceProp true b5o b39 s:=fun _ h=>by cases h
def c0v:List (Nat×L N3):=[]
def b5X:Tabs:=(c0v.map (mkCut true b8o),[],[[]],[1,3,4],[0,2,5,6,7])
theorem b96:TabsP true b5o b39 b5X:=mkTabsP (cutsGood b7G (by decide+kernel)) (by decide+kernel)
def b94:=[2,8,16]
def b95:=[1,4,32,64,128]
def b8l:=toC16 b5X.cuts
def b8n:=toC16 (b5X.kws.map mkKwM)
theorem b5p:DagCfg true b5o b39 b8m b5X 0 0 31 3 5 32 1057 32767 b94 b95 b8l b8n:=mkDagCfg b4F b96 (by decide+kernel)
def b6P:L LN:=[[0,1,2,3]]
def b5q:=[[c9,z5],[aO,b0]]
theorem b8q:LevelN true b39 1 b5q:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6P 0 []) b5p (LevelN_nil true b39 0) rfl rfl (by decide+kernel)
def b8v:=toC16 b5q
theorem b8t:2=b5q.length:=rfl
def b5r:=[[aB,c9,b0],S7,[c9,p3,b0],S8]
theorem b8r:LevelN true b39 2 b5r:=levelStep_fast (nl:=2) (nx:=b8v) (decHints b6P 2 [16]) b5p b8q b8t rfl (by decide+kernel)
def b8w:=toC16 b5r
theorem b8u:4=b5r.length:=rfl
def b8p:=[D7]
theorem b8s:LevelN true b39 3 b8p:=levelStep_fast (nl:=4) (nx:=b8w) (decHints b6P 4 [531]) b5p b8r b8u rfl (by decide+kernel)
theorem b5W:LowN true b5o b39 4:=lowSearch b4F b8s (by decide+kernel)
def b4a:=3182967604875373612
def b5s:=[0,1,2]
def b8y:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
theorem b5Y:baseOK b4a b5s b8y=true:=by decide+kernel
def b8B:L SliceD:=[]
theorem b7H:∀ s∈b8B,SliceProp true b5s b4a s:=fun _ h=>by cases h
def c0w:List (Nat×L N3):=[]
def b5Z:Tabs:=(c0w.map (mkCut true b8B),[],[[]],[2,3,5],[0,1,4,6,7])
theorem b99:TabsP true b5s b4a b5Z:=mkTabsP (cutsGood b7H (by decide+kernel)) (by decide+kernel)
def b97:=[4,8,32]
def b98:=[1,2,16,64,128]
def b8x:=toC16 b5Z.cuts
def b8z:=toC16 (b5Z.kws.map mkKwM)
theorem b5t:DagCfg true b5s b4a b8y b5Z 0 0 31 3 5 32 1057 32767 b97 b98 b8x b8z:=mkDagCfg b5Y b99 (by decide+kernel)
def b6Q:L LN:=[[0,1,2,3]]
def b5u:=[[d0,e9],[hL,b0]]
theorem b8D:LevelN true b4a 1 b5u:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6Q 0 []) b5t (LevelN_nil true b4a 0) rfl rfl (by decide+kernel)
def b8I:=toC16 b5u
theorem b8G:2=b5u.length:=rfl
def b5v:=[w5::xD,e7::xD,e4::xD,d0::yK]
theorem b8E:LevelN true b4a 2 b5v:=levelStep_fast (nl:=2) (nx:=b8I) (decHints b6Q 2 [1]) b5t b8D b8G rfl (by decide+kernel)
def b8J:=toC16 b5v
theorem b8H:4=b5v.length:=rfl
def b8C:=[D7]
theorem b8F:LevelN true b4a 3 b8C:=levelStep_fast (nl:=4) (nx:=b8J) (decHints b6Q 4 [0x1203]) b5t b8E b8H rfl (by decide+kernel)
theorem b8A:LowN true b5s b4a 4:=lowSearch b5Y b8F (by decide+kernel)
def b4m:=12442509728149187756
def b5w:=[0,1,2]
def b8L:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
theorem b4G:baseOK b4m b5w b8L=true:=by decide+kernel
def b8N:L SliceD:=[]
theorem b7I:∀ s∈b8N,SliceProp true b5w b4m s:=fun _ h=>by cases h
def c0x:List (Nat×L N3):=[]
def b51:Tabs:=(c0x.map (mkCut true b8N),[],[[]],[2,3,5,7],[0,1,4,6])
theorem c0c:TabsP true b5w b4m b51:=mkTabsP (cutsGood b7I (by decide+kernel)) (by decide+kernel)
def c0a:=[4,8,32,128]
def c0b:=[1,2,16,64]
def b8K:=toC16 b51.cuts
def b8M:=toC16 (b51.kws.map mkKwM)
theorem b8O:DagCfg true b5w b4m b8L b51 0 0 15 4 4 16 4369 65535 c0a c0b b8K b8M:=mkDagCfg b4G c0c (by decide+kernel)
def c0y:L LN:=[]
def b8P:=[D7]
theorem b8Q:LevelN true b4m 2 b8P:=levelStep_fast (nl:=0) (nx:=[]) (decHints c0y 0 []) b8O (LevelN_nil true b4m 1) rfl rfl (by decide+kernel)
theorem b50:LowN true b5w b4m 3:=lowSearch b4G b8Q (by decide+kernel)
def b4b:=13744632839234567870
def b5x:=[0,1,2]
def b8S:L N3:=[(0,0,1),(1,0,2),(2,0,4)]
theorem b52:baseOK b4b b5x b8S=true:=by decide+kernel
def b8V:L SliceD:=[]
theorem b7J:∀ s∈b8V,SliceProp true b5x b4b s:=fun _ h=>by cases h
def c0z:List (Nat×L N3):=[]
def b53:Tabs:=(c0z.map (mkCut true b8V),[],[[]],[1,2,3,4,5,7],[0,6])
theorem c0f:TabsP true b5x b4b b53:=mkTabsP (cutsGood b7J (by decide+kernel)) (by decide+kernel)
def c0d:=[2,4,8,16,32,128]
def c0e:=[1,64]
def b8R:=toC16 b53.cuts
def b8T:=toC16 (b53.kws.map mkKwM)
theorem b5y:DagCfg true b5x b4b b8S b53 0 0 3 6 2 4 1365 4095 c0d c0e b8R b8T:=mkDagCfg b52 c0f (by decide+kernel)
def b6R:L LN:=[[0,1,2,3]]
def b5z:=[[e2,l0],[e7,d3]]
theorem b8X:LevelN true b4b 1 b5z:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6R 0 []) b5y (LevelN_nil true b4b 0) rfl rfl (by decide+kernel)
def b82:=toC16 b5z
theorem b80:2=b5z.length:=rfl
def b5A:=[S7,e7::zM,[c9,d0,l0],S8]
theorem b8Y:LevelN true b4b 2 b5A:=levelStep_fast (nl:=2) (nx:=b82) (decHints b6R 4 [0x1010]) b5y b8X b80 rfl (by decide+kernel)
def b83:=toC16 b5A
theorem b81:4=b5A.length:=rfl
def b8W:=[D7]
theorem b8Z:LevelN true b4b 3 b8W:=levelStep_fast (nl:=4) (nx:=b83) (decHints b6R 4 [0x1203]) b5y b8Y b81 rfl (by decide+kernel)
theorem b8U:LowN true b5x b4b 4:=lowSearch b52 b8Z (by decide+kernel)
def b4n:=3327647950551526958
def b5B:=[0,1,2]
def b85:L N3:=[(0,0,1),(1,0,2),(2,2,6)]
theorem b4c:baseOK b4n b5B b85=true:=by decide+kernel
def b87:L SliceD:=[]
theorem b7K:∀ s∈b87,SliceProp true b5B b4n s:=fun _ h=>by cases h
def c0A:List (Nat×L N3):=[]
def b54:Tabs:=(c0A.map (mkCut true b87),[],[[]],[1,2,3,5],[0,4,6,7])
theorem c0i:TabsP true b5B b4n b54:=mkTabsP (cutsGood b7K (by decide+kernel)) (by decide+kernel)
def c0g:=[2,4,8,32]
def c0h:=[1,16,64,128]
def b84:=toC16 b54.cuts
def b86:=toC16 (b54.kws.map mkKwM)
theorem b88:DagCfg true b5B b4n b85 b54 0 0 15 4 4 16 4369 65535 c0g c0h b84 b86:=mkDagCfg b4c c0i (by decide+kernel)
def c0B:L LN:=[]
def b89:=[D7]
theorem b9a:LevelN true b4n 2 b89:=levelStep_fast (nl:=0) (nx:=[]) (decHints c0B 0 []) b88 (LevelN_nil true b4n 1) rfl rfl (by decide+kernel)
theorem b4H:LowN true b5B b4n 3:=lowSearch b4c b9a (by decide+kernel)
def b32:=543254994464933770
def b4d:=[0,1,2,3]
def b9c:L N3:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem b4I:baseOK b32 b4d b9c=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9k:SliceProp true b4d b32 (14757395258967641292,4,[0,2,3],false):=mkSlice (w:=2) b4I b4F b5W (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9l:SliceProp true b4d b32 (1085102592571150095,4,[0,3,1],false):=mkSlice (w:=0) b4I b5j b6N (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9m:SliceProp true b4d b32 (12297829382473034410,3,[3,2,1],true):=mkSlice (w:=1) b4I b4G b50 (by decide+kernel)
def b6T:L SliceD:=[(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false),(12297829382473034410,3,[3,2,1],true)]
theorem b7L:∀ s∈b6T,SliceProp true b4d b32 s:=fun s h=>by unfold b6T at h;rcases mc.mp h with rfl|h;exact b9k;rcases mc.mp h with rfl|h;exact b9l;rcases mc.mp h with rfl|h;exact b9m;cases h
def c0C:List (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(1,[(0,0,2)])]
def b55:Tabs:=(c0C.map (mkCut true b6T),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
theorem c0l:TabsP true b4d b32 b55:=mkTabsP (cutsGood b7L (by decide+kernel)) (by decide+kernel)
def c0j:=[2,8,128,256,512,1024]
def c0k:=[1,4,16,32,64,2048,4096,8192,16384,32768]
def b9b:=toC16 b55.cuts
def b9d:=toC16 (b55.kws.map mkKwM)
theorem b5C:DagCfg true b4d b32 b9c b55 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 c0j c0k b9b b9d:=mkDagCfg b4I c0l (by decide+kernel)
def b6S:L LN:=[[0,1,2,4,3,5,6]]
def b5D:=[l4::bD::wK,[bD,c9,oT,c8]]
theorem b9f:LevelN true b32 3 b5D:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6S 0 []) b5C (LevelN_nil true b32 2) rfl rfl (by decide+kernel)
def b9n:=toC16 b5D
theorem b9i:2=b5D.length:=rfl
def b5E:=[l4::Z5,bD::F5,p9::Z5]
theorem b9g:LevelN true b32 4 b5E:=levelStep_fast (nl:=2) (nx:=b9n) (decHints b6S 9 [0x324245003]) b5C b9f b9i rfl (by decide+kernel)
def b9o:=toC16 b5E
theorem b9j:3=b5E.length:=rfl
def b9e:=[Z5]
theorem b9h:LevelN true b32 5 b9e:=levelStep_fast (nl:=3) (nx:=b9o) (decHints b6S 14 [0x15e023261e11e050,30]) b5C b9g b9j rfl (by decide+kernel)
theorem c0D:LowN true b4d b32 6:=lowSearch b4I b9h (by decide+kernel)
def b33:=12463902152801692920
def b4e:=[0,1,2,3]
def b9q:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem b4J:baseOK b33 b4e b9q=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9y:SliceProp true b4e b33 (6148914691236517205,4,[1,2,3],false):=mkSlice (w:=0) b4J b5Y b8A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9z:SliceProp true b4e b33 (14757395258967641292,4,[0,2,3],false):=mkSlice (w:=2) b4J b52 b8U (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9A:SliceProp true b4e b33 (18374966859414961920,3,[0,1,2],false):=mkSlice (w:=8) b4J b4G b50 (by decide+kernel)
def b6V:L SliceD:=[(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem b7M:∀ s∈b6V,SliceProp true b4e b33 s:=fun s h=>by unfold b6V at h;rcases mc.mp h with rfl|h;exact b9y;rcases mc.mp h with rfl|h;exact b9z;rcases mc.mp h with rfl|h;exact b9A;cases h
def c0E:List (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(0,[(2,0,1)])]
def b56:Tabs:=(c0E.map (mkCut true b6V),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
theorem c0o:TabsP true b4e b33 b56:=mkTabsP (cutsGood b7M (by decide+kernel)) (by decide+kernel)
def c0m:=[8,16,32,64,128,1024,2048,8192,32768]
def c0n:=[1,2,4,256,512,4096,16384]
def b9p:=toC16 b56.cuts
def b9r:=toC16 (b56.kws.map mkKwM)
theorem b5F:DagCfg true b4e b33 b9q b56 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) c0m c0n b9p b9r:=mkDagCfg b4J c0o (by decide+kernel)
def b6U:L LN:=[[0,1,2,3,4,5,6]]
def b5G:=[cS::F5,dH::A9]
theorem b9t:LevelN true b33 3 b5G:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6U 0 []) b5F (LevelN_nil true b33 2) rfl rfl (by decide+kernel)
def b9B:=toC16 b5G
theorem b9w:2=b5G.length:=rfl
def b5H:=[j3::F5,i9::Z5,c9::d0::o6::wK]
theorem b9u:LevelN true b33 4 b5H:=levelStep_fast (nl:=2) (nx:=b9B) (decHints b6U 8 [0x41053311]) b5F b9t b9w rfl (by decide+kernel)
def b9C:=toC16 b5H
theorem b9x:3=b5H.length:=rfl
def b9s:=[Z5]
theorem b9v:LevelN true b33 5 b9s:=levelStep_fast (nl:=3) (nx:=b9C) (decHints b6U 11 [0x52262e141e1be0]) b5F b9u b9x rfl (by decide+kernel)
theorem c0F:LowN true b4e b33 6:=lowSearch b4J b9v (by decide+kernel)
def b34:=1945021767747508990
def b4f:=[0,1,2,3]
def b9E:L N3:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem b4K:baseOK b34 b4f b9E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9M:SliceProp true b4f b34 (3689348814741910323,4,[0,2,3],false):=mkSlice (w:=0) b4K b5j b6N (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9N:SliceProp true b4f b34 (18374966859414961920,4,[0,1,2],false):=mkSlice (w:=8) b4K b4F b5W (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9O:SliceProp true b4f b34 (6148914691236517205,3,[2,1,3],false):=mkSlice (w:=0) b4K b4c b4H (by decide+kernel)
def b6X:L SliceD:=[(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[2,1,3],false)]
theorem b7N:∀ s∈b6X,SliceProp true b4f b34 s:=fun s h=>by unfold b6X at h;rcases mc.mp h with rfl|h;exact b9M;rcases mc.mp h with rfl|h;exact b9N;rcases mc.mp h with rfl|h;exact b9O;cases h
def c0G:List (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(1,[(1,0,1)])]
def b57:Tabs:=(c0G.map (mkCut true b6X),[],[[]],[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
theorem c0r:TabsP true b4f b34 b57:=mkTabsP (cutsGood b7N (by decide+kernel)) (by decide+kernel)
def c0p:=[2,4,8,16,32,64,128,512,2048,4096]
def c0q:=[1,256,1024,8192,16384,32768]
def b9D:=toC16 b57.cuts
def b9F:=toC16 (b57.kws.map mkKwM)
theorem b5I:DagCfg true b4f b34 b9E b57 4 4 63 10 6 64 18300341342965825 1152921504606846975 c0p c0q b9D b9F:=mkDagCfg b4K c0r (by decide+kernel)
def b6W:L LN:=[[0,1,2,5,3,4,6]]
def b5J:=[c9::eL::yK,[d3,b0,l0,c8]]
theorem b9H:LevelN true b34 3 b5J:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6W 0 []) b5I (LevelN_nil true b34 2) rfl rfl (by decide+kernel)
def b9P:=toC16 b5J
theorem b9K:2=b5J.length:=rfl
def b5K:=[e7::Z5,[c9,d0,b0,l0,c8],a25]
theorem b9I:LevelN true b34 4 b5K:=levelStep_fast (nl:=2) (nx:=b9P) (decHints b6W 9 [0x454223003]) b5I b9H b9K rfl (by decide+kernel)
def b9Q:=toC16 b5K
theorem b9L:3=b5K.length:=rfl
def b9G:=[Z5]
theorem b9J:LevelN true b34 5 b9G:=levelStep_fast (nl:=3) (nx:=b9Q) (decHints b6W 15 [0x5e01e152320e0600,481]) b5I b9I b9L rfl (by decide+kernel)
theorem c0H:LowN true b4f b34 6:=lowSearch b4K b9J (by decide+kernel)
def b31:=166072770328658510
def b37:=[0,1,2,3]
def b62:L N3:=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem b4o:baseOK b31 b37 b62=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7c:SliceProp true b37 b31 (1085102592571150095,3,[0,1,3],false):=mkSlice (w:=0) b4o b4c b4H (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7d:SliceProp true b37 b31 (71777214294589695,3,[1,0,2],false):=mkSlice (w:=0) b4o b4c b4H (by decide+kernel)
def b5O:L SliceD:=[(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem b6G:∀ s∈b5O,SliceProp true b37 b31 s:=fun s h=>by unfold b5O at h;rcases mc.mp h with rfl|h;exact b7c;rcases mc.mp h with rfl|h;exact b7d;cases h
def b9X:List (Nat×L N3):=[(0,[]),(1,[])]
def b5d:Tabs:=(b9X.map (mkCut true b5O),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
theorem b75:TabsP true b37 b31 b5d:=mkTabsP (cutsGood b6G (by decide+kernel)) (by decide+kernel)
def b73:=[2,4,8,64,512]
def b74:=[1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def b66:=toC16 b5d.cuts
def b67:=toC16 (b5d.kws.map mkKwM)
theorem b5M:DagCfg true b37 b31 b62 b5d 2 2 2047 5 11 2048 17600780175361 36028797018963967 b73 b74 b66 b67:=mkDagCfg b4o b75 (by decide+kernel)
def b63:L LN:=[[0,1,2,3]]
def b4w:=[s8::D7,[k7,c9,d0,c8]]
theorem b69:LevelN true b31 3 b4w:=levelStep_fast (nl:=0) (nx:=[]) (decHints b63 0 []) b5M (LevelN_nil true b31 2) rfl rfl (by decide+kernel)
def b7e:=toC16 b4w
theorem b7b:2=b4w.length:=rfl
def b68:=[Z5]
theorem b7a:LevelN true b31 4 b68:=levelStep_fast (nl:=2) (nx:=b7e) (decHints b63 4 [0x2130]) b5M b69 b7b rfl (by decide+kernel)
theorem b9Y:LowN true b37 b31 5:=lowSearch b4o b7a (by decide+kernel)
def b3P:=8906791511368878
def b3S:=[0,1,2,3,4]
def b64:L N3:=[(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
theorem b3W:baseOK b3P b3S b64=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7r:SliceProp true b3S b3P (3689348814741910323,6,[0,2,3,4],false):=mkSlice (w:=0) b3W b4I c0D (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7s:SliceProp true b3S b3P (14757395258967641292,6,[4,3,2,0],true):=mkSlice (w:=2) b3W b4J c0F (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7t:SliceProp true b3S b3P (71777214294589695,6,[0,1,4,2],false):=mkSlice (w:=0) b3W b4K c0H (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7u:SliceProp true b3S b3P (6148914691236517205,5,[1,4,2,3],false):=mkSlice (w:=0) b3W b4o b9Y (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7v:SliceProp true b3S b3P (3472328296227680304,4,[0,3,4],false):=mkSlice (w:=4) b3W b4F b5W (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7w:SliceProp true b3S b3P (14355442858917939,4,[0,4,2],false):=mkSlice (w:=0) b3W b5j b6N (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7x:SliceProp true b3S b3P (14699973487531969536,4,[4,2,0],true):=mkSlice (w:=10) b3W b52 b8U (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7y:SliceProp true b3S b3P (67555025218437360,4,[0,1,4],false):=mkSlice (w:=4) b3W b4F b5W (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7z:SliceProp true b3S b3P (225176545447116,4,[3,2,0],true):=mkSlice (w:=2) b3W b5Y b8A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7A:SliceProp true b3S b3P (280375465148160,4,[0,2,1],false):=mkSlice (w:=8) b3W b6E c0t (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6I:SliceProp true b3S b3P (2459565876494606882,3,[4,3,2],true):=mkSlice (w:=1) b3W b4G b50 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6J:SliceProp true b3S b3P (9838263505978427528,3,[4,3,2],true):=mkSlice (w:=3) b3W b4G b50 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6K:SliceProp true b3S b3P (361700864190383365,3,[1,4,3],false):=mkSlice (w:=0) b3W b4c b4H (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6L:SliceProp true b3S b3P (23925738098196565,3,[4,1,2],false):=mkSlice (w:=0) b3W b4c b4H (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6M:SliceProp true b3S b3P (16557098929935,3,[1,0,3],false):=mkSlice (w:=0) b3W b4c b4H (by decide+kernel)
def b5P:L SliceD:=[(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,6,[4,3,2,0],true),(71777214294589695,6,[0,1,4,2],false),(6148914691236517205,5,[1,4,2,3],false),(3472328296227680304,4,[0,3,4],false),(14355442858917939,4,[0,4,2],false),(14699973487531969536,4,[4,2,0],true),(67555025218437360,4,[0,1,4],false),(225176545447116,4,[3,2,0],true),(280375465148160,4,[0,2,1],false),(2459565876494606882,3,[4,3,2],true),(9838263505978427528,3,[4,3,2],true),(361700864190383365,3,[1,4,3],false),(23925738098196565,3,[4,1,2],false),(16557098929935,3,[1,0,3],false)]
set_option maxHeartbeats 0 in
theorem b6H:∀ s∈b5P,SliceProp true b3S b3P s:=fun s h=>by unfold b5P at h;rcases mc.mp h with rfl|h;exact b7r;rcases mc.mp h with rfl|h;exact b7s;rcases mc.mp h with rfl|h;exact b7t;rcases mc.mp h with rfl|h;exact b7u;rcases mc.mp h with rfl|h;exact b7v;rcases mc.mp h with rfl|h;exact b7w;rcases mc.mp h with rfl|h;exact b7x;rcases mc.mp h with rfl|h;exact b7y;rcases mc.mp h with rfl|h;exact b7z;rcases mc.mp h with rfl|h;exact b7A;rcases mc.mp h with rfl|h;exact b6I;rcases mc.mp h with rfl|h;exact b6J;rcases mc.mp h with rfl|h;exact b6K;rcases mc.mp h with rfl|h;exact b6L;rcases mc.mp h with rfl|h;exact b6M;cases h
def b9Z:List (Nat×L N3):=[(3,[]),(4,[]),(8,[]),(10,[]),(0,[]),(6,[]),(1,[]),(12,[]),(5,[]),(2,[]),(9,[]),(7,[]),(14,[]),(13,[]),(11,[]),(6,[(1,0,2)]),(9,[(3,0,2)]),(3,[(2,1,3)]),(7,[(1,0,1)]),(2,[(1,0,2)]),(6,[(3,0,2)]),(2,[(1,0,1)]),(6,[(3,0,1)]),(8,[(2,0,1)]),(3,[(2,0,2)]),(0,[(2,0,3)]),(9,[(1,0,2)]),(4,[(3,1,2)]),(0,[(0,0,1)]),(1,[(0,2,3)]),(2,[(1,0,2),(1,0,1)]),(8,[(0,0,2)]),(8,[(1,0,1)]),(1,[(3,2,3)]),(4,[(1,0,1)]),(5,[(0,0,2)]),(7,[(3,0,1)]),(1,[(2,1,2)]),(8,[(3,0,2)]),(1,[(2,3,2),(1,4,0)]),(6,[(1,0,1)]),(9,[(3,1,2)]),(7,[(3,1,2)]),(0,[(0,0,3)]),(6,[(1,0,2),(3,0,1)]),(2,[(3,0,2)]),(4,[(0,1,2)]),(1,[(0,3,2),(3,4,1)]),(2,[(1,0,1),(0,4,3)]),(5,[(0,1,2)]),(5,[(2,0,2)]),(0,[(0,0,1),(1,4,2)]),(9,[(1,1,2)]),(9,[(1,0,2),(3,1,3)]),(8,[(1,1,0),(0,3,2)]),(0,[(2,0,3),(0,0,1)]),(6,[(1,0,1),(3,0,2)]),(8,[(3,0,2),(1,3,1)]),(5,[(2,1,2)]),(7,[(0,1,2)]),(4,[(0,1,2),(1,0,3)]),(7,[(0,2,1),(1,0,3)]),(7,[(3,0,1),(2,2,3)])]
def b5e:Tabs:=(b9Z.map (mkCut true b5P),[],[[]],[1,2,3,5,7,10,13,15,16,17,18,19,20],[0,4,6,8,9,11,12,14,21,22,23,24,25,26,27,28,29,30,31])
theorem b78:TabsP true b3S b3P b5e:=mkTabsP (cutsGood b6H (by decide+kernel)) (by decide+kernel)
def b76:=[2,4,8,32,128,1024,8192,32768,65536,131072,262144,524288,1048576]
def b77:=[1,16,64,256,512,2048,4096,16384,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def b7f:=toC16 b5e.cuts
def b7g:=toC16 (b5e.kws.map mkKwM)
theorem b3Q:DagCfg true b3S b3P b64 b5e 63 63 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) b76 b77 b7f b7g:=mkDagCfg b3W b78 (by decide+kernel)
def b3R:L LN:=[[1,2,0,7,3,5,8,10,11,12,13,14,4,9,15,6],[16,18,17,26,20,19,23,22,21,24,25,28,27,29,30,31],[33,32,36,39,41,35,34,44,42,37,43,47,45,109,38,791],[48,1997,3046,64,40,49,79,102,72,75,125,46,71,65,181,63],[69,85,203,229,258,67,83,117,161,166,177,275,66,73,82,87],[92,99,116,118,121,128,135,142,150,182,184,281,291,428,493,524],[662,819,74,78,81,88,89,90,94,111,147,162,183,240,294,352],[427,492,535,676,714,759,799,811,76,86,95,97,98,101,104,119],[120,132,139,145,153,160,169,170,172,178,179,180,190,193,196,211],[239,286,288,295,302,429,475,476,532,591,800,68,70,77,80,91],[96,100,108,110,115,123,124,126,127,133,134,138,140,151,152,154],[158,163,165,174,175,176,185,187,188,189,191,192,301,303,373,432],[447,474,534,544,604,623,661,689,814,831,2876,53,93,113,122,136],[137,141,144,155,157,159,164,167,171,186,209,231,234,238,242,257],[259,261,274,282,289,293,307,335,345,351,355,356,376,386,409,410],[421,448,455,456,477,500,517,557,559,562,563,564,568,573,615,616],[625,705,717,719,745,775,834,836,838,849,1040]]
def b4x:=[[jA,dA],[aL,gQ]]
theorem b7i:LevelN true b3P 1 b4x:=levelStep_fast (nl:=0) (nx:=[]) (decHints b3R 0 []) b3Q (LevelN_nil true b3P 0) rfl rfl (by decide+kernel)
def b7B:=toC16 b4x
theorem b7n:2=b4x.length:=rfl
def b4y:=[[d6,s0,dA],[f3,s0,l1],[g3,z6,l2],hC::yR,[mP,jA,d2],[0x1f00fbf01f00fbf0,s0,d2],cF::yR,[c9,z6,l2],jA::xU,[bS,f1,l2],[e9,f1,gQ],[e9,cB,l2],[e9,z6,l2],[e9,z6,0xffff444effff444e],[s0,0xffe00f04ffe00f04,d2],[b0,z6,l2],[z6,l2],z6::wX,aL::wX,vQ::yS]
theorem b7j:LevelN true b3P 2 b4y:=levelStep_fast (nl:=2) (nx:=b7B) (decHints b3R 7 [0xcc8dcc8d40f8d40f]) b3Q b7i b7n rfl (by decide+kernel)
def b7C:=toC16 b4y
theorem b7o:20=b4y.length:=rfl
def b4z:=[[dY,e3,l8,w3],[w4,y1,f3,e9],[w4,y1,aJ,c8],w4::y1::yT,[w4,d6,f3,e9],[w4,e9,dA,b6],[w4,e9,jB,b6],s4::s0::wS,[e3,f3,s0,b0],[e3,g3,c8,gL],[y1,d0,z6,d2],[y1,d0,aL,d2],y1::I6,[y1,d3,z6,d2],[y1,d3,aL,d2],[bW,l9,c9,e9],bW::E2,[bW,b0,lV,d2],i2::mO::zD,i2::rB::zD,i2::l3::zD,[i2,c9,e9,dA],[i2,e9,dA,d2],[i2,e9,jB,d2],[i2,e9,z6,d2],[i2,e9,aL,d2],[i2,b0,z6,d2],[i2,b0,aL,d2],[d6,f3,g3,s1],[d6,f3,s0,d2],[d6,mP,s0,d2],[d6,aY,k4,d2],d6::tB::wF,[d6,d0,aL,d2],d6::jA::wF,d6::0xe0e0a4a4e0e0a4a4::wF,d6::oE::wF,d6::s0::xU,d6::s0::wP,d6::I6,d6::s0::yD,[d6,s0,lV,d2],d6::0xe0e0f4f4e0e0f4f4::wF,[d6,d3,cM,f1],[d6,d3,z6,d2],[d6,d3,aL,d2],d6::dN::yS,0xe444e000e444e::e9::yL,i1::z4::zN,[l9,g3,c9,dS],[l9,d3,b0,eU],dP::e9::wX,[f3,g3,s1,l2],[f3,h4,d3,l1],[f3,e9,i8,d2],f3::e9::wX,[f3,i8,s1,b0],f3::r0::wZ,eE::S9,hA::S9,[g3,l3,l7,d2],g3::c9::yL,g3::bS::wM,g3::e9::yL,[g3,i8,dM,d2],g3::i8::xU,[g3,s1,f1,l2],[g3,d3,cB,l2],g3::T0,g3::yL,g3::T1,g3::P0,g3::P1,hC::e9::wM,h4::i8::xU,fM::T2,dD::I6,dD::d3::xU,fZ::I6,rA::d3::yU,[s6,mQ,c9,b6],s6::e9::wX,s6::e9::xK,aJ::e9::yO,aJ::K8,aJ::C6,0x1f1faaaa1f1faaaa::s0::wK,[e2,e9,dA,b6],n9::bU::wI,cF::e9::wM,k6::i8::xC,cJ::r0::wI,e4::d3::yR,o2::oD::wD,[c9,d0,aL,g7],c9::oD::wN,[c9,d3,aL,g7],c9::P1,[c9,l8,l2,w3],[c9,l8,k1,w3],r4::tY::zE,jA::I6,bS::d3::yR,bS::C6,e9::i8::wP,e9::dM::wX,e9::f1::wX,[e9,c8,gQ,d2],e9::P1,e9::l8::xK,s0::dA::wG,s0::K8,s0::T3,s0::C6,i8::K9,[i8,b0,aU,d2],[i8,b0,dM,d2],i8::I7,i8::h2::xC,i8::I8,[s1,b0,f1,l2],[s1,cM,c8,l2],r0::I7,r0::I8,[d3,i0,f1,l2],[d3,i0,dV,b6],d3::i0::yR,[d3,b0,f1,gQ],[d3,b0,cB,l2],[d3,cM,f1,l2],i0::dN::yX,[b0,f1,vQ,d2],b0::P1,P1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4g:LevelN true b3P 3 b4z:=levelStep_fast (nl:=20) (nx:=b7C) (decHints b3R 79 [0xcccc8d0930df0ecc,0x10f010f40fa0f06f,0xf6cd3f31f8b26f8b,0xded3bdd16fcc8d72,0xfbd09f20f82f72fd,0xfbb3b92f36f09f09,0xc10f010f11f21f20,0x30df50f50f21fcc6,0xc11fa0f16fc30dfc,0xfed21fdd92f6cddc,0x21f11fddddcc8d40,0xc6cbb82f31fdd72f,0xccccbd36fc]) b3Q b7j b7o rfl (by decide+kernel)
def b4k:=toC16 b4z
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4i:134=b4z.length:=by decide+kernel
def b4L:=[[dY,e3,e9,c8,w3],dY::a16,dY::c9::xE,dY::a4h,jT::a0t,w4::y1::E2,w4::d6::f3::yK,w4::d6::E2,w4::f3::e9::wG,w4::f3::yE,w4::s6::J9,w4::aJ::B6,w4::a2w,iC::a0t,s4::aX::A4,s4::aX::zU,s4::h4::s0::wD,s4::h4::T2,[e3,o4,g3,gJ,b6],[e3,o4,g3,aR,b6],e3::o4::g3::wF,e3::qH::g3::wD,e3::f3::h4::yK,[e3,f3,d3,b0,i3],e3::g3::aD::wD,e3::g3::w0::wD,e3::g3::fP::wD,e3::g3::dJ::wD,e3::g3::K0,e3::g3::d3::xZ,[e3,g3,d3,c8,mB],e3::g3::xE,e3::mN::zU,[e3,d0,l8,w3],e3::s0::zU,e3::a2x,[e3,d3,b0,aR,hW],[e3,d3,b0,c8,gL],[e3,d3,b0,c8,pQ],[e3,d3,l8,w3],cC::c9::bS::wD,cC::a0t,[cC,c9,e9,c8,hY],pZ::kQ::C1,y1::f3::d0::zD,[y1,f3,e9,d3,d2],y1::a17,y1::a4i,y1::aJ::D4,y1::aJ::D3,y1::d0::e9::wP,y1::d0::yT,y1::e9::M4,y1::a0S,y1::d3::yT,mC::Y6,bW::l9::D7,bW::l9::S8,bW::a0t,bW::c9::e9::wS,bW::a2x,bW::a4j,bW::Y6,eA::l3::l5::wU,i2::o4::B1,i2::aX::B1,i2::aX::zW,i2::f3::e9::wU,i2::f3::zD,[i2,f3,s1,b0],i2::k7::E2,i2::aD::zW,i2::i9::E2,i2::h4::E2,[i2,s6,c9,e9,eS],i2::s6::c9::zD,[i2,s6,c9,e9,w3],i2::s6::e9::wU,i2::s6::E2,i2::s6::zD,[i2,aJ,c9,e9,c8],i2::aJ::F5,i2::aJ::E2,i2::aJ::zW,i2::z4::zW,i2::l3::M5,i2::l3::E0,i2::e4::E2,i2::p9::E2,i2::c9::nX::yE,i2::c9::e9::wS,i2::c9::e9::zF,[i2,c9,e9,c8,eS],[i2,c9,e9,c8,hY],[i2,c9,e9,c8,u5],i2::c9::e9::yF,i2::c9::e9::zO,[i2,c9,e9,c8,vZ],i2::c9::e9::xZ,i2::c9::e9::yT,[i2,c9,e9,l8,w3],i2::c9::b0::yT,[i2,c9,b0,l8,w3],[i2,c9,l8,w3],i2::iZ::E2,i2::bS::E2,i2::bS::zW,i2::e9::o6::wF,i2::e9::P2,i2::e9::B1,i2::e9::b0::yT,i2::e9::L1,i2::e9::wP,i2::e9::yT,i2::a2x,i2::dJ::zW,i2::a4j,i2::jE::zW,[i2,b0,c8,gL,d2],i2::b0::yT,[d6,bX,f3,c9,b0],d6::o4::g3::wF,d6::aX::B1,d6::aX::zW,d6::t3::M4,d6::eD::M4,d6::l9::E0,[d6,f3,g3,d3,d2],[d6,f3,h4,d3,d2],[d6,f3,c9,aY,b0],[d6,f3,c9,d0,x9],d6::f3::d0::zD,[d6,f3,e9,d3,d2],d6::f3::l5::wU,d6::f3::S9,d6::f3::s1::yK,d6::f3::r0::wU,d6::f3::hM::wU,[d6,f3,d3,i0,d2],d6::f3::d3::yU,d6::a17,d6::f3::eM::wU,d6::fJ::E0,d6::gZ::D7,d6::eE::E0,d6::hA::E0,[d6,j3,d0,k4,d2],d6::kD::D3,d6::g3::K8,d6::g3::s1::wF,d6::g3::r0::wF,d6::g3::d3::xU,d6::g3::M4,d6::g3::d3::yD,d6::hC::D3,[d6,h4,d0,k4,d2],d6::h4::bF::wF,d6::h4::I6,d6::h4::jC::wF,d6::h4::l5::wF,d6::h4::K8,d6::h4::r0::wF,d6::h4::aP::wF,d6::h4::hM::wF,d6::h4::d3::xU,d6::h4::M4,d6::a4i,d6::h4::d3::yD,d6::h4::eM::wF,d6::h4::fE::wF,d6::kE::D3,d6::dD::D3,d6::aJ::D4,d6::aJ::D3,d6::0x4040545440405454::r4::wK,d6::e2::bU::wI,d6::k6::r0::wI,d6::k6::d3::xC,d6::e4::aY::wF,[d6,c9,d0,iY,h0],d6::c9::oD::wD,d6::c9::s0::wD,d6::c9::I6,d6::c9::bV::yS,d6::c9::bV::xC,d6::kT::B1,d6::r4::tY::wK,d6::r4::fE::zE,d6::bR::d0::xC,d6::d0::e9::wP,d6::d0::I6,[d6,d0,b0,bL,d2],d6::d0::t8::yS,d6::d0::bU::xC,d6::d0::j2::yS,d6::bF::B1,d6::e9::M4,d6::s0::D3,d6::a2x,d6::a4k,d6::I6,d6::l5::B1,d6::i8::B1,d6::i8::E3,d6::r0::A4,d6::r0::B1,d6::r0::E3,d6::aP::B1,d6::hM::B1,d6::a26,d6::d3::i0::wP,[d6,d3,b0,aU,d2],d6::a0S,d6::d3::I7,[d6,d3,b0,cB,d2],[d6,d3,b0,fS,d2],d6::d3::T4,[d6,d3,b0,dV,d2],[d6,d3,b0,hU,d2],d6::d3::hO::wF,d6::d3::jF::wF,d6::d3::cM::wF,d6::d3::y5::wF,d6::d3::h2::xC,d6::d3::f1::yS,d6::d3::f1::xC,[d6,d3,c8,lP,d2],d6::d3::I8,[d6,d3,c8,bM,d2],d6::d3::c8::yS,d6::d3::yT,d6::eM::B1,[d6,b0,f1,dN,d2],mD::a17,iE::Y6,qB::Y6,[aS,i1,c9,b0,aV],aS::f3::S7,aS::a4l,aS::Y6,fU::Y6,jX::a0S,bO::kI::F5,[bO,c9,b0,aW,d2],s5::a1R,cE::a0S,0x44f4f40044f4f4::a0D,0x4c444c004c444c::a1r,gW::o7::A1,gW::a4m,l4::i1::e2::zN,bX::f3::e4::wG,bX::w1::A4,bX::a1r,eC::a1S,eC::a4n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b58:LevelN true b3P 4 b4L:=levelStep_fast (nl:=134) (nx:=b4k) (decHints b3R 324 [0xc6c9d6bcb6b140f1,0xf11f0edbd40fd0f6,0xda0f5b0cda0f8d20,0xd3b50f9b43b4a0f3,0x3b290df06f84f8d3,0x6f063b11fd4f20f0,0x8b1dd1bb16f007f1,0xc6c3b39b3110f71f,0x6c3dd10f97f99336,0xcc1e440f6c830df3,0x20fcced8dccc0f8d,0xe372f20fccedf2f,0xfc9fcc21f11f6ccc,0xd3f11f6ccc36c326,0xded82fbd0bd82fcc,0x49b0e3b9bdbd36fb,0xbd13bbd143b3be3f,0x92f1e3b6c450dfcb,0x3b92fbd14545160f,0xf3bb0fb0f543b14,0x6c5511cbcb51045b,0x13b31f3bbb9d9d6c,0x6c43b92fa2f3bc2f,0x3b1ed3b41f3bbb6c,0xbb2f3b3b6c6c3b11,0x8bc0fa0f751f46f3,0xf54f46f44f39fa0f,0xa1f1cd8b39f7b91,0xfd2fa60dfa1f046f,0x4f59fcdcd74ff3,0xf59f17f61f61f14f,0x60df760dfcd24f66,0xbcdf2f704f17fcd9,0xfcd94fad47f27f08,0x2d8cd57f1c90dfd2,0xd88756f67f67f18b,0xed8b87fed76fc9f2,0x760dfb9f04f960df,0xf51f24f19f34f66f,0xd30df61ce1f30fe4,0xf3be4fd7ff0f0e9f,0xb2d30fa60dfcda05,0xc0e38b8be1f8b5b8,0xbb60df5b8b8b0e36,0xe2f8552d2c0df8]) b3Q b4g b4i rfl (by decide+kernel)
def b4M:=[0xec44ec00ec44ec::Y5,o4::g3::gJ::wE,o4::g3::A3,o4::g3::C6,o4::a1C,0xee44cc00ee44cc::Y5,aX::g3::A3,aX::g3::zV,aX::a4o,aX::a0F,aX::a1s,aX::a0T,aX::Z8,qJ::a1S,eD::a26,i1::z4::e7::wG,i1::p9::d3::zN,[l9,g3,c9,d3,g7],l9::e7::dI::xD,[l9,e7,d0,b0,eU],l9::e7::T5,l9::c9::dI::xD,[l9,c9,0xc0f0c0c0c0f0c0c0,d0,g7],[l9,c9,d0,e9,g7],[l9,c9,d0,dS,b0],[l9,c9,d0,bB,g7],[l9,c9,d0,b0,vP],l9::a27,[l9,c9,d0,b0,eU],l9::c9::j8::wZ,[l9,c9,e9,d3,g7],l9::c9::dS::yK,[l9,c9,b0,uR,g7],l9::s3::T5,l9::d3::P3,[dP,g3,c9,l7,l2],[dP,g3,c9,i8,b6],dP::g3::d3::wX,dP::c9::e9::xI,dP::c9::i8::wG,dP::d3::b0::wX,jZ::a4p,jZ::aN::P4,jZ::aN::zX,jZ::a0B,f3::g3::J9,f3::g3::s1::wG,[f3,g3,s1,b6],f3::g3::d3::wX,f3::qT::A1,f3::aD::A1,f3::h4::w7::zM,[f3,h4,c9,d0,l1],f3::v2::S7,f3::v2::e7::xD,f3::v2::e4::xD,[f3,v2,c9,iW,b0],[f3,v2,c9,tK,b0],f3::v2::S8,f3::v2::yK,f3::v2::E0,f3::dD::D7,f3::fZ::E0,f3::e2::u7::wG,f3::n9::C3,f3::n9::c9::wU,f3::rN::C3,f3::a4p,f3::aN::zX,f3::kN::zX,f3::e4::aY::wG,[f3,e4,d0,i5,y6],f3::e4::d0::yX,f3::c9::dI::xD,[f3,c9,aY,i5,b0],f3::c9::aY::wZ,f3::c9::j9::wZ,[f3,c9,d0,uD,b0],f3::c9::j8::wZ,f3::c9::fD::wZ,f3::c9::s0::wG,f3::c9::i8::wG,f3::c9::S9,[f3,c9,b0,lE,b6],[f3,c9,b0,0xf444f454f444f454,b6],f3::r4::C4,f3::s0::A1,f3::u7::A1,f3::i8::E0,f3::i8::A1,f3::d3::l1::wU,f3::d3::P3,f3::d3::b0::wX,f3::d3::b0::xM,fW::a0B,gZ::a1T,eE::a4q,eE::a4r,eE::s2::zX,eE::a0h,[hA,c9,d0,i0,b6],hA::a0h,j3::l3::l5::wE,j3::rY::C1,fL::a0Q,kD::a28,g3::eF::M6,g3::eF::D3,g3::aD::zV,[g3,0x11110e0e11110e0e,c9,c8,l2],g3::s6::J9,g3::aJ::C1,g3::aJ::zV,g3::z4::zV,[g3,l3,c9,l7,b6],g3::l3::I0,g3::e4::l7::wF,g3::p9::l7::wF,g3::o2::K0,g3::c9::t6::xE,[g3,c9,l7,cM,c8],[g3,c9,l7,dM,l2],[g3,c9,l7,c8,vU],g3::c9::l7::wS,[g3,c9,l7,c8,pJ],g3::c9::l7::zF,[g3,c9,l7,c8,u5],g3::c9::l7::yF,g3::c9::l7::zO,g3::c9::l7::xZ,[g3,c9,l7,c8,mB],g3::c9::kW::wD,g3::c9::dS::wD,g3::c9::dS::wS,g3::c9::kX::wD,[g3,c9,i8,dM,b6],g3::c9::i8::wN,g3::c9::K8,g3::c9::i8::wH,g3::c9::tS::wD,g3::c9::tT::wD,g3::c9::tU::wD,g3::c9::r0::wN,g3::c9::r0::wH,g3::c9::tW::wD,g3::c9::oI::wD,g3::c9::uS::wD,[g3,c9,c8,0xff110e00ff110e00,b6],[g3,c9,c8,gL,b6],[g3,c9,c8,vR,b6],[g3,c9,c8,0xffeef100ffeef100,b6],g3::c9::T7,g3::c9::G0,g3::a4h,g3::t6::M6,g3::bS::zV,g3::a4o,g3::a4s,g3::a2w,g3::a4k,g3::dJ::zV,g3::u7::zV,g3::i8::C6,g3::s1::F6,g3::s1::A4,g3::s1::T8,g3::s1::wM,g3::s1::C6,g3::d3::T3,g3::a26,g3::d3::cM::wM,g3::d3::dM::wX,g3::d3::f1::wX,g3::d3::C5,[g3,d3,c8,pJ,d2],g3::d3::E8,g3::a29,g3::c8::gL::wE,g3::G0,hC::a0F,hC::a0N,eF::a0Q,eF::Y6,qT::X9,aD::a0F,aD::b0::0xfbbbaaaafbbbaaaa::wD,u4::o2::K0,u4::c9::r0::wN,h4::fM::A8,h4::dD::D3,h4::fZ::D3,h4::kH::M3,h4::a2y,h4::c9::K8,h4::i8::D3,h4::i8::zV,h4::a4t,h4::d3::T3,h4::a4u,h4::a28,z0::a2y,fM::c9::d0::wS,fM::Y0,v2::w8::A9,v2::tN::zW,v2::a0S,y2::e2::c9::wN,y2::n9::C1,y2::0x4545545445455454::F5,y2::0x4f4ff4f44f4ff4f4::C1,y2::c9::0xe0e00e0ee0e00e0e::wK,y2::c9::0xeaeaaeaeeaeaaeae::wD,y2::a3a,dD::a4v,dD::c9::d0::xU,dD::Y6,0xff00aa00ff00aa0::Y2,kF::a0h,fZ::a0S,0x1010f4f41010f4f4::Y1,qY::c9::i8::wI,rA::Y6,kH::d3::yU,[kH,d3,b0,f1,c8],mO::a3b,mO::a18,mP::s0::A1,s6::e2::J9,s6::c9::e9::xI,s6::c9::e9::wR,[s6,d0,e9,eS,d2],[s6,e9,d3,eS,d2],rB::a18,0x1f00bf001f00bf00::s7::C2,mQ::a0t,mQ::Y1,aJ::e2::B6,0x3f3f14143f3f1414::Y1,e2::w1::A4,e2::w1::I9,e2::a4h,e2::a2w,e2::b0::dK::wO,e2::b0::g8::yM,e2::a1r,e2::b0::k4::xK,z2::a4w,z2::0xeeee5e5eeeee5e5e::zU,z2::a19,z2::b0::h2::wO,z2::a2z,0x4444a4a44444a4a4::a0G,hH::e7::B8,n9::mW::F5,n9::i7::zW,n9::c9::T9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b59:LevelN true b3P 4 b4M:=levelStep_fast (nl:=134) (nx:=b4k) (decHints b3R 232 [0xfe2f0e3b0ecc3bbb,0xc29f1c29f070dfe2,0xdf51ca070df82f1,0x270dfcb1c270df28,0x3d81f3b270dff7f5,0x96f81f443d96f46f,0xb5b8b8b3d78b71f6,0x43d54f40e3d5b1e8,0x44fc0f10f451f10f,0x3a7f98b481f71f8b,0x490df1354133b79f,0xfa6fa6f230df33b4,0x500f305a6f230d,0x1fd6f070df004005,0x4f5bbb1f6b4dd10a,0xbe0f36bd0f5b6f3a,0xfb1ffdf6f4b4ffd3,0x6f113b4a7fc6f3d9,0xdffd40f1ffd13f4d,0xdff1fe0f3b44c180,0xd08ffdc7f096f180,0xfb4f00fd6f8a0dff,0x33c0df0e0180df08,0x5f6cb1fdd3b380df,0xb64fe6f0e3b6c6c3,0x9f15f49fc4f333b3,0xf007f57fc90df634,0x1f97f287f0169f74,0x7f118b5b707fa7f7,0xda0df92f44c1fcb1,0xf579fcb84fd1f19f,0xdf31fccccf80df84,0x4f303f290df05f80,0xcba53d]) b3Q b4g b4i rfl (by decide+kernel)
def b4N:=[[n9,c9,b0,uT,b6],n9::a3c,n9::c9::B1,n9::c9::L3,n9::c9::U0,n9::c9::U1,n9::a4w,n9::0xbbaaabaabbaaabaa::zU,n9::a19,n9::a0D,n9::b0::c8::yM,z4::a0F,z4::Z0,z4::a0R,o7::a1r,[o7,b0,k4,cP,d2],cF::k6::B6,cF::a0F,cF::a0N,e7::d0::I8,e7::q2::L4,e7::0xefefceceefefcece::B4,k6::c9::i8::wI,k6::a1R,k6::a2A,k6::d3::P6,bP::a0n,bP::i8::zY,bP::a2A,bP::a1D,cJ::c9::j9::wI,cJ::c9::d0::xQ,cJ::a0G,0x5544f4f45544f4f4::Y1,aM::a0n,u6::nY::zU,0x5555a5aa5555a5aa::X8,0x5555a6a65555a6a6::X8,w1::aY::zU,w1::0xc8c8c4c4c8c8c4c4::zU,[w1,d0,b0,dB,b6],iR::a2a,l3::a18,[l3,l5,b0,cQ,d2],l3::l7::E0,w8::eJ::zX,[w8,d0,b0,bL,b6],eG::a2B,kN::a2C,sF::c9::tA::wD,e4::e9::U2,e4::bV::H4,sI::Y5,sI::X9,eJ::a3d,eJ::a2a,eJ::a0h,0xa0ffa0eea0ffa0ee::Y2,o2::r0::B5,c9::nU::z5::wD,c9::0xc0c0e4e4c0c0e4e4::zU,c9::j9::I7,c9::j9::I8,c9::j9::P8,[c9,d0,e9,dA,b6],c9::d0::e9::yP,c9::d0::e9::yL,c9::d0::e9::yR,[c9,d0,i0,dV,b6],c9::d0::bB::yP,[c9,d0,b0,pA,g7],[c9,d0,b0,vK,b6],c9::d0::b0::yR,c9::j8::I7,c9::j8::U3,c9::tN::zW,c9::oE::zU,c9::e9::dA::zR,c9::e9::d3::yP,c9::e9::d3::yL,c9::e9::d3::yR,c9::e9::dM::xI,c9::e9::U4,c9::e9::P9,[c9,e9,c8,b6,gQ],c9::e9::Q0,c9::a4s,[c9,e9,c8,l2,w3],[c9,e9,c8,k1,w3],c9::e9::T7,c9::e9::l8::wR,[c9,s0,b0,lV,b6],c9::dA::C2,[c9,u7,b0,pA,b6],c9::0xeee00e00eee00e00::L2,[c9,i8,b0,dM,b6],c9::i8::A4,c9::i8::B1,[c9,i8,b0,c8,0xffff000effff000e],[c9,i8,b0,c8,mB],c9::i8::D5,c9::i8::H3,c9::i8::F0,c9::i8::E3,c9::i8::xE,c9::r0::F0,c9::d3::U3,[c9,d3,b0,pA,g7],c9::d3::T0,c9::d3::b0::yR,c9::0xefefc4c4efefc4c4::zU,c9::i0::bV::yX,c9::b0::fH::xX,[c9,b0,dV,0xffccfefcffccfefc,b6],[c9,b0,c8,0xff44f4f4ff44f4f4,b6],c9::b0::aW::yQ,c9::b0::bV::xX,c9::b0::T7,c9::T7,s2::d0::I7,s2::d0::I8,s2::d0::P8,0xaaee44ccaaee44cc::Y5,0xaaeeaaaeaaeeaaae::a0n,w0::a2b,w0::a1t,kT::a0T,s3::0xe4e0e4e4e4e0e4e4::zU,s3::a0W,s3::d3::M9,s3::a08,dI::r4::N0,dI::r4::N1,aY::a0J,tB::X9,0xc0eac4eec0eac4ee::X9,[j9,b0,c8,gN,d2],d0::e9::dA::wE,d0::e9::jB::wE,d0::e9::C5,d0::e9::E8,[d0,e9,c8,eS,d2],d0::e9::T1,d0::e9::P0,d0::i8::N2,d0::i0::t8::yX,d0::b0::dL::xX,[d0,b0,c8,jM,g7],d0::b0::0xffa0bba0ffa0bba0::wE,d0::b0::0xffa0faa0ffa0faa0::wE,d0::b0::vK::wE,d0::b0::k4::yG,d0::b0::k4::xK,[d0,b0,k4,cP,d2],[d0,b0,k4,cQ,d2],d0::b0::P0,bF::a0T,0xe0e00000e0e00000::a2x,tM::d3::N5,bS::e9::U2,bS::a0N,oE::X9,e9::a4k,e9::dA::I0,e9::jB::I0,e9::u7::zV,e9::K8,e9::s7::wF,e9::a26,e9::d3::T0,e9::d3::C5,e9::d3::E8,[e9,d3,c8,eS,d2],e9::d3::yL,e9::d3::T1,e9::d3::P0,e9::a1C,e9::a0R,e9::J1,a4s,e9::E9,s0::a3e,s0::a0d,s0::Y5,a6Q,s0::a0u,s0::b0::lV::wE,s0::a1g,dJ::a0Q,dA::a0h,jB::a0h,tP::a4j,u7::a3e,u7::Y5,u7::a0R,kV::X9,0xeaeac4c4eaeac4c4::X9,aO::a1t,jC::a0u,l5::a0X,[l5,b0,c8,cP,d2],[l5,b0,c8,cQ,d2],l5::a1r,eL::a1R,kW::X9,dS::Y6,oH::a1E,kX::Y6,i8::s1::zW,i8::a3f,i8::d3::P2,i8::d3::N2,i8::a0S,i8::d3::U5,i8::a2c,i8::b0::h2::wF,i8::a0Y,i8::N2,i8::Y5,i8::a0u,i8::a1C,i8::a0Z,s7::d3::U0,s7::a2D,s7::Y5,s7::a0R,s1::a1C,r0::a0Y,r0::a0u,r0::a0Z,tV::a0X,d3::oI::zW,d3::0xefef0a0aefef0a0a::zW,d3::o6::P6,d3::cL::A4,d3::i5::T4,d3::l1::A4,d3::l1::B1,d3::l1::B8,d3::l1::D5,d3::l1::L5,d3::l1::N5,d3::l1::L4,d3::uF::zW,a7t,[d3,i0,b0,fS,b6],[d3,i0,b0,dB,b6],d3::i0::f1::yX,d3::i0::f1::wL,d3::i0::c8::yX,d3::i0::C6,d3::b0::cM::wM,d3::b0::jG::wF,d3::b0::hQ::wM,d3::b0::aU::xA,d3::b0::dM::wX]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6a:LevelN true b3P 4 b4N:=levelStep_fast (nl:=134) (nx:=b4k) (decHints b3R 256 [0x37fc4f6e2f50e27f,0xb1c94f394f37f15f,0xfb0f47f047f1ccbc,0xb7f089f3b37f18a6,0x3b99f00fd1f9ce9f,0xf450dfd1f5b3bd7f,0xdf6b89fb6fa9f00,0x6ba4f1c4f1bbcb8a,0x4f5d0fd9f03f4d0f,0xe1f30f04f4f103fd,0xd6bcb336c3cb394f,0xb25f6b89fb6fe9fa,0xfcbcb56b3c0df3b3,0xbcbcb6c6c35f6ca4,0xfd2f0073b6b6bcbb,0x930df50f06f9cf3,0x3b25f72f21f3bcc7,0x3b49f590df69f56f,0xbded61ffd3b77ffd,0xfe3f930df06f60f,0x3c0fc9ff2f0e3bd5,0x380df49fe7f44343,0xf3bc6fcc8b0bdc6f,0x6f3b630df630df64,0x1fd3fe6f630df3b8,0xba2f77f26ff6f3b4,0xd9f1e4995b3c0df3,0xfe0f1179fcc35fcc,0x4f270df8a0df490d,0x290df484fd4f81fb,0xcdcd24f3bcd69f44,0x930dfcd34f36f16f,0xfc1fa1f0e344f341,0xa1f0e330f1f0f3c9,0xf91fe4f59f3330f,0xfe0f05ff4f1e4f3f,0x4fd30df03600f313,0xfe0f25f63bb7f1c5,0x4f8a0df7ba60dfc7,15]) b3Q b4g b4i rfl (by decide+kernel)
def b4O:=[d3::b0::h2::yD,d3::b0::h2::xA,[d3,b0,f1,jI,b6],d3::b0::f1::xX,d3::b0::f1::wQ,d3::b0::f1::wW,[d3,b0,f1,b6,mA],d3::b0::f1::xA,d3::b0::f1::wX,d3::I7,d3::b0::cB::wE,d3::b0::dB::wQ,d3::b0::dV::wE,d3::b0::I8,[d3,b0,c8,eQ,d2],d3::b0::U6,[d3,b0,c8,g7,i6],[d3,b0,c8,g7,eU],[d3,b0,c8,lY,d2],[d3,b0,c8,k1,i6],[d3,b0,c8,k1,n8],[d3,b0,c8,gQ,d2],[d3,b0,c8,i6,u5],[d3,b0,c8,i6,w2],[d3,b0,c8,u5,n8],d3::b0::g8::xA,[d3,b0,bL,b6],d3::a1r,d3::T0,d3::b0::T1,d3::b0::P0,d3::cM::C6,d3::y5::A7,eM::a0u,fE::a0u,[i0,b0,f1,dN,b6],b0::oR::zV,[b0,c8,pI,d2],b0::bL::Q1,b0::bL::0xffeceeecffeceeec::wE,[b0,bL,dN,b6],b0::dN::H4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6b:LevelN true b3P 4 b4O:=levelStep_fast (nl:=134) (nx:=b4k) (decHints b3R 57 [0xbc7f13fb4f3b67b3,0x4f29f22ad7faa3b3,0xf0e3baa3b3ba15fc,0xe8b3b5b3b64f380d,0x6fb60df3bb2fe6f0,0xfe0f3be7f76fc2ff,0xb44a5b25f3b08ff1,0x3b25f2d3ba3b3]) b3Q b4g b4i rfl (by decide+kernel)
def b4A:L LN:=((b4L++b4M)++(b4N++b4O))
theorem b3X:LevelN true b3P 4 b4A:=LevelN_append (LevelN_append b58 b59) (LevelN_append b6a b6b)
def b3Z:=toC16 b4A
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b3Y:810=b4A.length:=by decide+kernel
def b4P:=[0xcae00000cae::a4x,dY::a0t,dY::a8E,dY::a46,jT::a7u,jT::a4x,jT::a4z,w4::e3::a0Q,w4::d6::a4l,w4::a7v,w4::f3::a1T,[w4,f3,c9,d0,i5,b0],w4::f3::C2,w4::a5p,w4::a6R,w4::a0F,w4::a5S,iC::a4B,iC::a7w,iC::a4x,iC::a4z,0x44f4000044f4::a4B,s4::l4::a0i,s4::h4::c9::d0::wS,s4::h4::Y0,s4::h4::A8,s4::z0::Y7,s4::c9::d0::H3,s4::a8F,s4::d3::a2d,s4::a0N,dZ::a7v,dZ::a6n,dZ::a5S,pV::Y0,0x5f5000005f50::a4x,aI::cT::Y7,aI::a8G,aI::a7x,aI::a8H,aI::a5v,pW::iQ::X8,0xa0ec0000a0ec::a4x,pY::kL::X8,e3::s8::a1S,e3::s8::a4n,e3::eC::Y0,e3::a8I,e3::o4::g3::zU,e3::o4::g3::wD,e3::o4::k6::C2,[e3,o4,d3,b0,aR,b6],e3::o4::Y6,e3::qH::Y0,e3::f3::h4::D7,e3::f3::e7::zX,[e3,f3,c9,d0,b0,i3],e3::f3::Y6,e3::f3::C2,e3::a7y,e3::a17,e3::mJ::a3i,e3::j3::e4::C0,e3::j3::a3j,e3::j3::a0a,e3::j3::B6,e3::j3::a0Q,e3::fL::Y0,e3::mL::X8,e3::kC::a3i,e3::iI::a3i,e3::iI::a0Q,e3::iI::Y0,e3::g3::eF::A8,e3::g3::i9::A8,e3::g3::e7::A8,e3::g3::k6::A8,e3::g3::a3k,e3::g3::t6::A8,e3::g3::B6,e3::g3::a0Q,e3::g3::M6,e3::g3::d3::N6,e3::g3::a4t,e3::g3::Y6,e3::g3::d3::F8,e3::g3::d3::gJ::wD,e3::g3::d3::A6,e3::g3::d3::G1,e3::g3::D3,e3::eF::Y0,e3::aD::X8,e3::aD::Y0,e3::aD::zU,e3::i9::a0I,e3::i9::a0w,e3::eX::a3l,e3::h4::e7::A0,e3::h4::i7::A9,e3::h4::Y0,e3::a8J,e3::cT::a3l,e3::z0::e7::A0,e3::z0::Y0,e3::s6::a0I,e3::s6::U8,e3::s6::a0w,e3::s6::Q2,e3::s6::C2,e3::t4::a3m,e3::dF::C2,e3::a7z,e3::mU::a2f,e3::e2::e7::B8,e3::e2::a4n,e3::e2::aM::zU,e3::e2::i7::I9,e3::e2::i7::F1,e3::e2::u6::zU,e3::e2::bC::zU,e3::e2::w9::zU,e3::e2::a2f,e3::e2::B6,e3::rM::Y1,e3::mX::Y1,e3::e7::a0i,e3::e7::a2e,e3::e7::d0::L3,e3::e7::a2E,e3::e7::d0::L4,e3::rR::X8,e3::rS::X8,e3::rT::X8,e3::rV::X8,e3::aT::a0x,e3::k6::a0I,e3::k6::a0w,e3::k6::d3::C9,e3::aM::a0x,e3::aM::a0k,e3::a8K,e3::i7::q7::F1,e3::i7::d0::aQ::xS,e3::kL::X8,e3::iQ::X8,e3::rX::X8,e3::u6::a2F,e3::u6::a0x,e3::u6::a1u,e3::bC::a0x,e3::bC::a0k,e3::bC::Y0,e3::w9::a0x,e3::w9::a1u,e3::w9::a0k,e3::w9::Y0,e3::w1::a1u,e3::nC::X8,e3::kM::X8,e3::fB::X8,e3::eG::X8,e3::bY::X8,e3::sC::X8,e3::e4::a2e,e3::eH::X8,e3::c9::q2::G8,e3::c9::q2::U9,e3::c9::0xcfcf4444cfcf4444::zU,e3::c9::d3::G8,e3::c9::d3::U9,e3::w0::a0k,e3::a8L,e3::w0::a0o,e3::a8M,e3::0xaeae0404aeae0404::X8,e3::t6::a0k,e3::a8N,e3::t6::a0b,e3::a3n,e3::sQ::X8,e3::nV::X8,e3::r4::a0x,e3::sS::X8,e3::a7A,e3::a8O,e3::bR::a00,e3::q7::0xdcdc5454dcdc5454::zU,e3::q7::0xdddd4444dddd4444::zU,e3::q7::B6,e3::d0::e9::G1,e3::d0::E2,[e3,d0,e9,c8,w3],e3::d0::J8,e3::d0::dJ::zU,e3::d0::a2D,[e3,d0,b0,c8,j2,bH],e3::e9::M6,e3::e9::d3::G1,e3::e9::D3,[e3,e9,d3,c8,w3],e3::e9::V0,e3::dJ::Y0,e3::aO::Z1,e3::a0n,e3::s7::a3o,e3::s7::Z3,e3::s7::Y8,e3::a0G,e3::d3::a1U,e3::d3::a3p,e3::d3::b0::oQ::wD,e3::d3::a0y,e3::d3::a1F,e3::d3::a3q,e3::d3::a3o,e3::a1D,e3::d3::b0::aR::wI,e3::d3::b0::aR::wJ,e3::a0N,e3::a4Z,e3::a0S,e3::a8P,e3::d3::b0::L4,e3::d3::a3r,e3::a8Q,e3::a5J,e3::a6S,e3::a8R,e3::d3::a1v,e3::d3::G8,e3::d3::U9,e3::d3::a2g,e3::d3::a3s,e3::d3::N8,[e3,d3,b0,c8,w3],e3::a2D,[e3,d3,b0,c8,i3,i4],e3::a1H,e3::d3::H6,e3::d3::I2,e3::d3::aQ::A2,gT::a4O,gT::a5w,gT::a44,gT::a4z,0xacac0000acac::a4x,cC::i1::Z5,cC::a7B,cC::a5x,cC::a8S,cC::a6o,cC::a8T,cC::a44,cC::a6T,cC::a4z,cC::a5e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6c:LevelN true b3P 5 b4P:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 846 [0xf6b8d0e10100422,0xf40f152f0e16b6b2,0xa5b1a0f29d0e111,0xf395f50fec0df18f,0xf16f0611df02f38a,0x81df4c40be91df50,0xd10f49b0e43b43dc,0xf3d2df750f3d1e4d,0x15b0f2df4a3f7d2d,0x11e41e2df10f016f,0x6f121fed113f2df,0x3df41dd43b4472f4,0x55d3f0e026500243,0xf36f0802df0b63b0,0x440bf1df4330902d,0x36f4bd44bbf0e400,0xe482f3b6706cb503,0x3df4143df462f461,0x11df328f26f0e434,0x62f4c233df01f3b,0x72df6810e49b0e40,0x22362df508b2df0e,0xf1a2f0d31df462df,0x2f6b556b145be31d,0xb450df133b0f9b1a,0xe1341f1b0f31f9b9,0x61f1192f9b0e19b0,0xdf145bb0f66f431f,0x7460f44371df7450,0xb449b5b7b9bae3f4,0x7ba5b8be3f1e9ba7,0x60f3e4a47b3bf7b4,0x1df10e32e1433133,0xbbc2f2347a1df27a,0x1df9a1dfeb3abf33,0xa2f1bbc2f1133aa,0xf9b32e13e39d1df1,0x32ebabf0e13133d2,0xb3eb1eb11eb9a1df,0xdf2151f41f0e19b9,0xe1dfeb25f1df37e1,0x2119f92f41f13237,0xbaa1df31f450df13,0x4414b0f1130e1ebe,0xf312315f1dfebabf,0x9b73a41f33c2e341,0xf1302df1210b1710,0xf14f1402df21204,0x3990e39b92e39b16,0xb339bbb3bb0e39b3,0xabb0e3bb3bbbb33b,0xf04bb344bb34bb33,0x18b1ebb32df119f3,0x331455003e1e22df,0x52df0b0b2e10e311,0xe15bf3f262df5153,0x5730df1277122090,0xb20405b405b0e151,0xfc2022bb2dfa2f45,0xe10b2f344fc3631,0x331439b002e15010,0x4140e1334110e311,0x9131340e31443433,0xe3113356f830df3,0x3356f939b399339,0xe2df1339b110e312,0x6e2df10e30e12e36,0x10e30e4134331311,0xe133cd830df31334,0x9b33b39b39b340f0,0xc9b33cd6c39b3d2f,0xc2f124f31bf2df6,0x11309f0e12e3f3f1,0xf3446300fc31f5f0,0xf8bd8f21d23df246,0xbb321033df21f23d,0x4ca7b23abb3bb0e3,0x44aa4c4c44aac3fa,0xac23dfa4a7bb3faa,0x3dfd43df4a44a1e4,0xa4433cd43df29b13,0xf9b15b119b415b9b,0x242e3f421e19b461,0xdf11343313113413,0x3433e13df3113830,0x3b39b39b0e3a51f3,0x39b344639b0e39b3,0xd2f39b333b39b39b,0x12427238b9b38b9b,0x404434fac1df10b0,0x34f42760df4034]) b3Q b3X b3Y rfl (by decide+kernel)
def b4Q:=[pZ::c9::a3n,0xafae0000afae::a4x,iD::a6U,qA::a4O,s9::d6::a4l,s9::a3u,s9::a6V,s9::a16,y1::c9::d0::xE,y1::c9::V0,y1::d0::E2,y1::e9::D3,y1::Y6,mC::a4x,mC::a4z,bW::a4B,bW::a4x,bW::a4M,bW::a5T,bW::a4z,bW::a6p,eA::a58,eA::a5y,eA::a6V,eA::a6q,eA::e4::l5::zW,eA::a6W,eA::c9::l5::I3,i2::o4::k6::C3,i2::o4::a1j,i2::o4::zW,i2::a17,i2::k7::c9::p3::wD,i2::k7::a0t,i2::k7::Y6,i2::a7u,i2::i9::a0t,i2::i9::Y6,i2::a8J,i2::s6::c9::e9::wG,i2::s6::a0t,i2::a3u,i2::iM::a0t,i2::a6r,i2::a8U,i2::a7w,i2::a7C,i2::e7::a0t,i2::k6::a0t,i2::a5y,i2::l3::a01,i2::e4::c9::p3::wD,i2::e4::a0t,i2::a6q,i2::e4::Y6,i2::p9::a0t,i2::p9::Y6,i2::c9::a2B,i2::a6s,i2::a4M,i2::c9::d0::N9,i2::c9::d0::V2,i2::a6W,i2::c9::d0::Q5,i2::a7D,i2::c9::iZ::B6,i2::c9::e9::Q6,i2::c9::e9::N6,i2::c9::e9::zW,[i2,c9,e9,b0,c8,w3],i2::c9::e9::I2,i2::c9::e9::A6,i2::c9::E2,[i2,c9,e9,c8,w3],i2::a16,i2::c9::dJ::zU,i2::a5T,i2::c9::a1x,i2::a6p,i2::c9::d3::N9,i2::c9::d3::V2,i2::c9::d3::I3,i2::c9::d3::Q5,i2::c9::a2D,i2::c9::jE::zU,i2::c9::a3w,i2::a3x,i2::a3y,i2::e9::zW,i2::E2,i2::s1::zW,i2::d3::o6::zW,i2::d3::i0::zW,i2::a8V,i2::a0S,d6::s5::Y6,d6::gV::a0D,d6::l4::h4::D4,d6::l4::a0K,d6::s8::Y6,d6::bX::c9::B1,d6::bX::a1j,d6::fV::a1j,d6::a8I,d6::o4::Y6,d6::t3::c9::d0::wP,d6::t3::D3,d6::eD::c9::d0::wP,[d6,i1,c9,d0,b0,w2],d6::i1::c9::d0::zG,d6::a5U,d6::l9::a02,d6::f3::h4::D7,d6::f3::h4::P4,[d6,f3,h4,c9,d0,d2],d6::f3::w5::E4,d6::a8W,d6::f3::e2::c9::wU,d6::f3::e7::E4,d6::f3::e4::E4,d6::f3::o2::E4,d6::f3::a4q,d6::f3::c9::j9::wU,d6::f3::c9::cI::xD,[d6,f3,c9,d0,i0,b6],[d6,f3,c9,d0,i0,d2],d6::f3::a2H,d6::f3::a0B,d6::a7E,[d6,f3,c9,d0,b0,i3],[d6,f3,c9,d0,b0,y6],d6::f3::a4r,d6::f3::c9::j8::wU,d6::f3::a01,d6::f3::c9::E0,d6::f3::s2::E4,d6::f3::d0::E0,d6::f3::Y6,d6::a7y,d6::a17,d6::fW::a02,d6::fJ::a02,d6::eE::Y2,d6::eE::a02,d6::hA::a02,d6::j3::a4v,d6::j3::a3z,d6::j3::Y6,d6::g3::a1k,d6::g3::a3A,d6::g3::a2y,d6::g3::a3a,d6::g3::c9::d3::wN,d6::g3::c9::D3,d6::g3::c9::d3::wH,d6::g3::Y6,d6::g3::D3,d6::i9::d0::b0::yB,d6::i9::Y6,d6::u4::e2::c9::wN,d6::u4::n9::C1,d6::u4::a3a,d6::h4::w5::D4,d6::h4::e2::c9::wF,d6::h4::e7::D4,[d6,h4,i7,c9,d0,c8],d6::h4::i7::D4,d6::h4::a4v,d6::h4::q4::D4,d6::h4::o2::D4,d6::h4::c9::aY::wF,d6::h4::c9::j9::wF,d6::h4::c9::d0::xU,d6::h4::c9::d0::wP,d6::h4::a1k,d6::h4::a3A,d6::h4::c9::d0::yD,d6::h4::c9::j8::wD,d6::h4::c9::j8::wF,d6::h4::c9::fD::wF,d6::h4::a0q,d6::h4::c9::D3,d6::h4::s2::D4,d6::h4::r4::D4,d6::h4::d0::D3,d6::h4::d0::I4,d6::a8J,d6::h4::a0A,d6::a4i,d6::cT::a3A,d6::hE::a1k,d6::z0::c9::j8::wD,d6::z0::a0q,d6::kE::a1k,d6::v2::a1k,d6::y2::a2j,d6::dD::Y7,d6::dD::a1k,d6::w5::a0K,d6::aE::c9::d0::xC,d6::gB::a2I,d6::t4::a2H,d6::dE::a2H,d6::e2::mW::F5,d6::e2::k6::c9::wI,d6::e2::i7::zW,d6::e2::c9::T9,d6::a8X,d6::e2::c9::B1,d6::e2::c9::L3,d6::e2::c9::U0,d6::e2::a4w,d6::e2::c9::F0,d6::e2::c9::E3,d6::e2::a1D,d6::e2::Y6,d6::e2::a1H,d6::e2::a19,d6::e2::a0D,d6::e2::b0::c8::yM,d6::e2::a1I,d6::z2::c9::B5,d6::z2::Y9,d6::n9::c9::B5,d6::e7::a0K,d6::e7::a2J,d6::aT::Y3,d6::k6::c9::j9::wI,d6::k6::c9::d0::xQ,d6::k6::c9::d0::xC,d6::k6::c9::j8::wI,d6::k6::c9::d3::wI,d6::k6::a0G,d6::k6::Y6,d6::bP::Y0,d6::bP::a1H,d6::cJ::a2I,d6::nA::Y1,d6::aM::Y3,d6::a8K,d6::i7::a2H,[d6,i7,c9,d0,y5,c8],[d6,i7,c9,d0,eO,c8],d6::i7::a0K,d6::u6::Y3,d6::w9::Y3,d6::w1::Y3,d6::w8::Y3,d6::e4::a0K,d6::e4::a2J,d6::q4::a0K,d6::o2::a0K,d6::o2::a2J,d6::c9::r4::fE::wK,d6::c9::bR::O0,d6::c9::aY::zW]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6d:LevelN true b3P 5 b4Q:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 988 [0xcbb5069ba60df403,0xdf6c1e9ac1e599a,0xb0e39950e9559933,0x9933270df90e393c,0xb36c3cb37a2dfcb3,0x6ccb33c0f6c3cb3c,0x6f13193f0e31131,0x9fe2f0e3270dfcc3,0x35e2df1311b60df2,0xe3c0fcc3139cf0e,0x376f96f06f1070df,0x86f33cc1122330e1,0x2650281f3322d71f,0x92df44f8582df265,0x91ffd65091fb6fac,0x54f39ffdaaa2df02,0xc6f3b293b19c6f22,0x5f3b1e1544191229,0x48b3bd6f30f3b110,0x443b43b0e49b3d2d,0x64f1e4380df280df,0xd1e6f194f091f144,0x147ff6f31e6ff4ff,0xb1fe4f181f155b1f,0xb49ff0f186ffd1bb,0x69f189fbb17f56b6,0x1e56bbbac0ebb0e5,0xbbbc1fbb07fbb59f,0xdf37f534f1bb74fb,0x5f2f652215041c90,0xdf6224199f434f2,0x90df50141490df59,0xf3b243b1d1f157f4,0xf1a9fd3f1d1f590d,0x220400527ff2f527,0xfbbc9fa0f1122105,0x1c4fa0f1440101a4,0xb9f4e6f4d1f41d0f,0xdf8d6b8b177f579f,0xd1f3e1408b77fda0,0x3f1143b427f4e6f4,0x154544f80df407f0,0x4f9de0f9d67f443e,0x6c330df0e6c55117,0xf6c03f1e520f8d0e,0xf6c67f5bb6c6ca7,0x2251e4f00556c6ce,0x94f1202114001f4f,0x7f12299f1447f005,0x5f1d0f13a9f1225,0x5b6c8b8b551e42e0,0x9f1e520f6b6c6b6c,0x8b8b558b8be1f8bb,0xbe1f3bda0df5e155,0xbc4f290dfb4f17f3,0x4f49f44d9fb1f3b3,0x7f3bc9f9e1280dfd,0x448a0dfc1f69f3ba,0xdf3b4497f87f84f,0x44113b44b4f1e138,0x312c4ff6f164f43b,0x180df187fd9f1b4f,0xe44c71f44c3bd6f4,0xb44a1f0e497fd4f0,0x4531df38bbaf3b43,0xf890f8bd0df5b65b,0xf71013f1013f8f0d,0xf8b3f1f16b55c41d,0xc0e3cc0e311c7ff1,0x7f88bc7f9af38b3c,0xfe7f81cc51df886d,0x70ff7f4808f7c71d,0x7b081df4f71df57c,0xdf35f77b72bf70f,0xdfb81df51c00f8c,0x9c0df0e43a1df77c,0xdf8825f13f7ac0df,0x7b470f7bb81dfd81,0x6bcc0dfd81df45dc,0x91df7b70f091df45,0x2c0df50fcc0df7b1,0x4a1dfac0df0e8b37,0xf0d0df8b891df43b,0xdf5c0dfcc0df2de7,0x8b8b4bf7b8b8b791,0x15f3c0df01fac0df,0xf7f9c0df50f6c0df,0xdf57dc0df01d91df,0xbf91df0a1df7b1a1,0xf100d0df87fc0df7,0x81c51031f9fbb5f9,0xdf445f7bf9c1df11,0xfdc1dfec1df115b1,0xb6d0df57bfbb5d0d,0xdf6b9c1df508bfe,0xd0df145f1e13118d,0xb8b1363feb6d0df8,0xff1f1c11df2d0df8,0xb7715f7d0df14d0d,0xe02df00fd02df8b8,0xf1df19f1df312df0,0xfd5f80f80f3f0dfa,0xdfad0dfed0df1f0d,0xdf1f0df2e0df1e0,0xdf512df0e0df0dd,0xe0df1c80f4e0df3e,0xff1df48e0df0af06,0xdf002df80f4f0df,0xdf0df8e0df30af5f,0xf4202df36af178f7,0x86fcf1df1af1601d,0xdf102dffd0df0af,0xe0df2d0df3e0df6e,0x701df401dfcd0df8,0x85f7f4e0df338b8b,0x19e0df5702df5010,0xdf8d02df5b0e02df,0xfbf0df01f1af0512,0x6c32df47bbcb6c3a,0x2df5b6e32df2cf5b,0xf01fa142df61c404,0x542df0342df0242d,0x632355b8b5b02af6,0x42df2afebf6742df,0xebf4942df5b65b48,0xf5cb532df5ba2af6,0x542dfcb932df41c,0xadd52df03252df88,0xdf23f7ade52df55f,0x52df4f52df23f552,0x11df652df355f067,0xb98f5952df423f3d,0x52dfcb98fa52df5c,0xb654062df8e52dfd,0x837226b5162df405,0x1df7ccef0df801df,0xdfcb07ccf01dfe0,0x8f1f0df107bf]) b3Q b3X b3Y rfl (by decide+kernel)
def b4R:=[d6::c9::cW::zW,d6::c9::j9::A4,d6::c9::j9::B1,d6::c9::j9::L3,[d6,c9,j9,b0,c8,0xfffff300fffff300],d6::c9::j9::H3,d6::c9::j9::F0,d6::c9::j9::E3,d6::c9::d0::iY::wK,d6::c9::d0::tX::wK,d6::c9::d0::i5::wP,d6::c9::d0::K9,d6::c9::d0::i0::wP,[d6,c9,d0,b0,aU,d2],[d6,c9,d0,b0,h2,bN],[d6,c9,d0,b0,h2,0xffffc0ccffffc0cc],d6::a5V,[d6,c9,d0,b0,f1,l6],[d6,c9,d0,b0,f1,dO],d6::c9::d0::I7,[d6,c9,d0,b0,cB,d2],[d6,c9,d0,b0,fS,d2],[d6,c9,d0,b0,lM,d2],d6::c9::d0::T4,d6::c9::d0::U3,[d6,c9,d0,b0,dV,d2],[d6,c9,d0,b0,c8,lR],[d6,c9,d0,b0,c8,vN],[d6,c9,d0,b0,c8,pL],[d6,c9,d0,b0,c8,pP],[d6,c9,d0,b0,hU,d2],[d6,c9,d0,b0,g8,dC],d6::c9::d0::hO::wF,d6::c9::d0::jF::wF,d6::c9::d0::eN::wF,d6::c9::d0::eN::wH,d6::c9::d0::0xf5f00500f5f00500::wD,d6::c9::d0::y5::wF,d6::c9::d0::y5::wH,d6::c9::d0::0xfcf00c00fcf00c00::wD,d6::c9::d0::eO::wF,d6::c9::d0::h2::xQ,d6::c9::d0::h2::xC,d6::c9::d0::f1::yS,d6::c9::d0::f1::xC,[d6,c9,d0,c8,lP,d2],d6::c9::d0::I8,d6::c9::d0::P8,[d6,c9,d0,c8,bM,d2],[d6,c9,d0,c8,vS,b6],[d6,c9,d0,c8,bG,d2],d6::c9::d0::c8::yS,[d6,c9,d0,c8,h0,i6],[d6,c9,d0,c8,h0,n8],d6::c9::d0::bU::wI,d6::c9::j8::A4,d6::c9::j8::B1,d6::c9::j8::G8,d6::c9::j8::D5,d6::c9::j8::H3,d6::c9::j8::F0,d6::c9::j8::E3,d6::c9::cZ::zW,d6::c9::fD::zW,d6::c9::i8::B5,d6::c9::r0::B5,d6::a8Y,d6::c9::a0S,d6::c9::d3::G8,d6::c9::d3::U9,d6::c9::d3::D5,d6::c9::d3::H3,d6::c9::d3::F0,d6::c9::d3::E3,d6::c9::V0,[d6,c9,b0,f1,bV,d2],d6::a8Z,[d6,c9,b0,c8,fT,d2],[d6,c9,b0,c8,bV,d2],d6::s2::a0K,d6::s2::a2J,d6::w0::Y3,d6::t6::Y3,d6::dH::Y3,d6::dI::r4::A9,d6::r4::nW::A9,d6::r4::Y3,d6::r4::N0,d6::r4::N1,d6::r4::M3,d6::r4::fE::wK,d6::bR::Y3,d6::y7::Y6,d6::j9::a3f,d6::j9::Y6,d6::j9::a1I,d6::cI::Y6,d6::d0::oC::zW,d6::d0::E2,d6::d0::gF::zW,d6::d0::a1R,d6::d0::s1::zW,d6::d0::a3f,d6::d0::d3::P2,d6::d0::d3::N2,d6::d0::a0S,d6::d0::d3::U5,d6::d0::i0::I4,[d6,d0,b0,h2,bU,d2],d6::d0::b0::h2::yB,[d6,d0,b0,f1,t8,d2],d6::d0::b0::f1::yB,[d6,d0,b0,c8,gM,d2],[d6,d0,b0,c8,gN,d2],[d6,d0,b0,c8,t8,d2],[d6,d0,b0,c8,bU,d2],[d6,d0,b0,k4,d2],d6::j8::a1I,d6::bF::zW,d6::e9::D3,d6::l5::zW,d6::eL::Y6,d6::a80,d6::a81,d6::a1R,d6::s1::Y6,d6::r0::X9,d6::a3f,d6::aP::zW,d6::hM::zW,d6::a82,d6::d3::P2,d6::d3::b0::h2::wF,d6::a83,d6::d3::N2,d6::a8V,d6::a4Z,d6::a0S,d6::d3::b0::c8::yD,d6::d3::a1I,d6::d3::a3r,d6::a7F,a7v,d6::d3::a2g,d6::d3::a3B,d6::d3::a3s,[d6,d3,b0,c8,d2,cR],d6::a84,d6::d3::U5,d6::d3::E3,d6::eM::zW,mD::a7E,iE::a4C,iE::a4G,iE::a4z,qB::a4z,mE::a4C,mE::a4E,aS::i1::e2::F5,aS::a6o,aS::e2::a3C,[aS,e2,c9,b0,uT,b6],aS::a7G,aS::e2::c9::Q4,aS::e2::c9::U1,aS::a5f,aS::a5b,aS::u6::Z5,aS::a5W,aS::a4C,aS::c9::d0::U1,aS::a4G,aS::a4z,aS::a59,0xf5c40000f5c4::a4M,fU::a5b,fU::w9::Z5,fU::a4C,fU::a4E,fU::a4z,jX::a85,jX::a5V,y9::a5z,y9::a5x,y9::a0G,y9::a4A,y9::Y6,mF::a5b,mF::a4C,bO::s8::a1j,bO::a6q,bO::c9::a2B,bO::c9::p3::zW,bO::a5q,bO::a6W,bO::c9::a1x,bO::a3x,s5::a7H,s5::a5f,s5::a46,qC::a5q,cD::a6r,cD::e2::c9::I9,[cD,c9,d0,b0,c8,t9],cD::c9::d0::I9,cD::a7I,cD::Y6,gU::a4M,cE::a7G,cE::a7J,cE::a6q,cE::a5V,cE::a5q,cE::a6W,cE::a7K,cE::Y6,0xfaaaa000faaaa::a4C,0x33000200330002::a5U,0x40444400404444::a3E,0x4400f4004400f4::a5f,gV::l4::R0,gV::c9::a1K,gV::a1K,eW::a5U,eW::a86,eW::a87,eW::a4M,gW::a88,gW::a89,gW::a7L,gW::a6a,l4::i1::e2::e7::wG,l4::i1::a27,l4::e2::e7::K4,l4::e2::e7::B8,l4::e2::bC::zU,l4::e2::Y5,l4::e2::Z0,l4::e2::a0R,l4::e2::R0,l4::a6X,l4::cX::X9,l4::a7M,l4::d0::i0::H5,l4::a7N,l4::a9a,l4::a9b,l4::a4Z,l4::d3::R0,[l4,b0,t8,dN,b6],0xaa44ee00aa44ee::a4y,0xaa50fa00aa50fa::a4y,qD::a5A,s8::a6V,s8::a9c,s8::c9::nV::zU]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6e:LevelN true b3P 5 b4R:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 933 [0xdfb01df61c0b710,0xd9cadcb00c01dfb3,0xaf9cd01df0d72dfa,0x1df382df444c7183,0x1f8667af8111df01,0xdfa6b2dfec0df840,0xa411df68c72df882,0xdf018611df0511df,0x11df861c982df711,0xdf8af502f0100108,0xc61cd11df6510b11,0xf8001df65f867adc,0x5f6f0dfff0dff11d,0xdf79af7f0df775f2,0xf7221df7d72df7b2,0x7712fae72df8b2d,0xf725f4af421df071,0xcdc982df4001df2a,0xcccccb06dc0033fd,0x5a2df83fcb810810,0x2df6cb972dfa01df,0x2df44ad01df55f8a,0xa2dfa01f69a2dff9,0xd11df63a2df400a0,0xfcb5a2df65f83fcb,0xe323f8b6a2df221d,0x8b3cb0e37a2dfcb0,0xcb33aaf8b3cb3cb3,0x8f65b6f0df85f88b,0x3f7f0df187185b6c,0xdf010317cc7b2df3,0x310013012c2df3c2,0xf0df72e32c2df378,0x13301003c2df31ca,0xdf100330131de0df,0xdf006baf0df019f0,0x9c7c2df3303ccbf0,0x6f13193f0e31e131,0xf0dfbe0df0e37731,0x310118cf112c0dfc,0x73cf0df38cf33107,0xff0df85f87001df8,0x7718777c2df74af7,0xf9f32274e3001df8,0xcc7ef0dfad0df337,0xdf3371122331131,0x5e2df133e1790fbd,0xe3aaf8b3139cf0e3,0xdf5af16f1ce0df0,0xcc1122330e13113c,0xf35f801dfed0df33,0xf413df1133cca03d,0x13df1145f311213d,0xdf613df0e32e14dc,0x1df45f1a13df3813,0xdf901dffd0df33a0,0x30f03dfc03df25c0,0x16c0df4d0df2d0df,0xf0300223df423df1,0x2e3013df313b01d,0x1df5d0df30323df0,0xc01df0e0df0033d0,0x711223311317c0df,0x1317e01df1e0df33,0x2e0df33cc1122331,0x2513df8c0dff01df,0x11113df0e3011df1,0xf80f338b9d0df2e3,0x8f613df9c0df111d,0xe33b4dbb365f18be,0x8f0e3813df213df1,0x65f6d0df3043df3e,0x1fc0df7af3e0df33,0xfc7f75f3421dfe9f,0xcb43df913df4ac0d,0x33f71f011df4c4a3,0xdf4c4c313df901df,0xdf5afdcfa7af811,0xd7ff11dfb7f85f7d,0xfac0df4e0df111df,0xdf8b318b38be8f70,0xdfa13df063df3c43,0xf380f132043df853,0x122330e1311e7f7a,0x2270f01f80f338b1,0x3cdc0df711df80f3,0x3b70f9e0df3ecf33,0xe3411df3bbc13df,0x53df3e8f0e3413df,0x6e0df338b8d0df38,0x1dfcccce7f511df,0xb8b221df65f8bcca,0x2f8b75f338bcc6c8,0x1063df0e30e138b1,0xcc0df33f0af33cc1,0x313921df2821df7b,0x6312a21df31921df,0xf235f32df30b21df,0xdf6442df0c21df95,0xf95f208cf32df442,0xf695f6511dc56518,0x8f654628f280b21d,0xc1df1145031df782,0x10e03006300fc342,0xe4221143442b03df,0xb0b143b150b3b23,0x142235131df231df,0x9231df1e04410b,0x9b024baf309f3455,0x221e422334409b00,0x1e23431df773b03b,0x3b3b228b3b113b3b,0x41144daf13b431df,0xe30df447c17c5b1,0xa56b46a7c1e4dba4,0x7b0ea5b5b3e63b6a,0x7b7b767b7b7c62df,0xdf3b7b831dfd62df,0x931dfe41df47b731,0xdf3c6beb6b931df4,0x4a6c42df931dfb42,0x60b66c2df2e46a7c,0xa6b460b6161bd2df,0x21e464646a6b2e46,0x9e62df331]) b3Q b3X b3Y rfl (by decide+kernel)
def b4S:=[s8::a5K,s8::a46,s8::c9::a2b,s8::a9d,[s8,c9,b0,c8,i6,l6],[qE,c9,q2,b0,aR,b6],qF::a5K,bX::f3::C3,bX::a9e,bX::a9f,bX::q4::Y5,bX::c9::a1s,bX::c9::a0d,bX::c9::a0T,bX::c9::Z8,0xcca0ec00cca0ec::a4x,eC::a4O,eC::a5w,eC::a44,eC::a4z,eC::a6t,qG::a5K,gX::a4J,gX::a5K,gX::a4G,gX::a4z,0xe400e400e400e4::a5T,gY::j3::a2K,gY::a58,gY::a5y,gY::a6V,0xee000e00ee000e::a46,0xee00ae00ee00ae::a6T,o4::j3::a2K,o4::g3::e7::C1,[o4,g3,k6,c9,b6],o4::g3::a2K,o4::g3::c9::t6::wD,[o4,g3,c9,gJ,b6],o4::g3::c9::H0,o4::g3::c9::zV,o4::g3::X9,o4::g3::zV,o4::a6r,o4::a8U,o4::a7C,o4::k6::e4::C2,o4::a9g,o4::a4M,o4::a5T,o4::a46,o4::a6p,o4::c9::a2k,o4::a4Z,aX::a9h,aX::a4K,aX::a4F,aX::a4y,aX::a4Z,aX::a4A,aX::Y5,aX::X9,qI::a5i,qJ::a4z,jY::a5U,t3::i9::a0h,t3::a9i,t3::a2y,t3::a4Z,eD::a5z,eD::e4::d0::A3,eD::c9::d0::K9,eD::a4Z,eD::a4A,aZ::e2::c9::zV,aZ::e2::c9::wI,aZ::c9::j8::wN,aZ::c9::d3::wI,0xf5000000f50000::a5U,i1::a5U,i1::qV::a03,i1::e2::z4::C3,i1::e2::cU::wG,i1::e2::c9::sO::wG,i1::e2::c9::hI::wG,i1::e2::c9::0xbbffbb00bbffbb00::wG,i1::a9j,i1::e2::c9::E1,i1::e2::c9::b0::xF,i1::e2::c9::b0::xO,[i1,e2,c9,b0,b6,iA],i1::a5f,i1::z4::C3,i1::a7C,i1::e7::p9::C2,i1::a9k,i1::cU::a1a,i1::cU::Z7,i1::a9l,i1::p9::a27,i1::sK::Y2,i1::c9::0xaeeeaeaeaeeeaeae::zU,i1::c9::aG::O1,i1::c9::d0::bI::zG,i1::a9i,[i1,c9,d0,b0,0xfa00faf0fa00faf0,b6],[i1,c9,d0,b0,oU,b6],[i1,c9,d0,b0,oV,b6],[i1,c9,d0,b0,b6,pK],[i1,c9,d0,b0,g7,i4],i1::c9::d0::b0::xM,i1::a5T,i1::a6T,i1::c9::d3::M9,i1::a6p,i1::c9::d3::E1,i1::a9m,i1::c9::b0::t2::xV,l9::hB::Y2,l9::hB::a0B,l9::t4::a0B,l9::iL::a0B,l9::a9j,l9::a03,l9::e2::c9::H7,l9::e2::c9::wZ,l9::a7O,l9::e7::a0B,l9::e7::a1W,l9::a4p,l9::i7::a0B,l9::e4::a1W,l9::e4::C4,l9::c9::s3::C4,l9::c9::aG::wG,l9::c9::aG::H7,l9::c9::aG::wZ,l9::c9::d0::0xccffccceccffccce::wZ,l9::c9::d0::T5,l9::c9::d0::bI::wZ,l9::c9::d0::i5::wZ,[l9,c9,d0,b0,bK,g7],[l9,c9,d0,b0,j2,g7],[l9,c9,d0,b0,r2,g7],l9::a6Y,[l9,c9,d0,b0,vT,g7],a5U,l9::c9::a4m,[l9,c9,d0,b0,g7,l6],[l9,c9,d0,b0,g7,jQ],[l9,c9,d0,b0,g7,i4],[l9,c9,d0,b0,g7,jS],l9::c9::dR::H7,l9::c9::dR::wZ,l9::a6p,l9::c9::d3::H7,l9::c9::T5,dP::g3::c9::d0::xI,dP::g3::c9::d3::xI,dP::c9::d0::b0::xI,dP::c9::d3::b0::xI,f3::gZ::Y2,f3::0xff50fa00ff50fa::Y2,f3::k7::e7::zX,f3::k7::a0h,f3::mK::Y2,f3::fX::Z7,f3::0xaff0aaa0aff0aaa::Y2,f3::qS::c9::cL::wG,f3::qS::C3,f3::cS::C3,f3::g3::a0h,f3::g3::I0,f3::a86,f3::i9::a0h,f3::h4::a03,f3::h4::e7::zX,f3::h4::a1T,f3::h4::q4::D7,f3::h4::c9::aY::wG,[f3,h4,c9,d0,cL,b6],[f3,h4,c9,d0,i5,b0],f3::a9n,f3::h4::a0B,[f3,h4,c9,d0,dT,b6],f3::h4::c9::d0::wL,f3::h4::c9::fD::wG,f3::h4::a01,f3::h4::r4::zX,f3::h4::a0h,f3::v2::D7,f3::v2::a02,f3::fY::Y2,f3::e2::rL::C3,f3::a6r,f3::e2::e7::wG,f3::e2::a1T,f3::a8U,f3::e2::e4::wG,f3::e2::e4::A1,f3::e2::c9::z5::wG,f3::e2::c9::cV::wG,f3::e2::c9::o6::wG,f3::e2::c9::cL::wG,f3::e2::c9::O2,f3::e2::c9::O3,f3::e2::c9::V7,[f3,e2,c9,b0,t2,b6],f3::a8X,a8W,f3::e2::c9::b0::wR,f3::e2::c9::b0::wL,f3::eZ::C3,f3::o7::e4::A1,f3::a58,f3::o7::C3,f3::e7::p9::zX,f3::e7::d0::O2,f3::e7::a0i,f3::w7::a02,f3::fA::Y2,f3::0x50ff50fa50ff50fa::Y2,f3::w1::D7,f3::a88,f3::a89,f3::a7L,f3::e4::a1a,f3::e4::cI::zX,f3::e4::d0::O2,[f3,e4,d0,b0,l0,b6],f3::a9o,f3::a6a,f3::e4::d0::b0::yA,f3::e4::a2a,f3::e4::a0h,f3::cU::Z7,f3::kR::Y2,f3::eI::Y2,f3::a9l,f3::p9::a0h,f3::o2::Z7,f3::fC::Z7,f3::c9::z5::zX,f3::c9::aY::zU,f3::c9::aY::wG,f3::a6b,f3::c9::aG::wG,f3::a4q,f3::c9::q7::wG,[f3,c9,cI,d0,i5,b0],f3::a7P,f3::c9::cX::wG,[f3,c9,d0,cL,i0,b6],[f3,c9,d0,i5,b0,y6],f3::c9::d0::l1::wG,f3::c9::d0::l1::wU]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6f:LevelN true b3P 5 b4S:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 677 [0xb1cb2df1bb2df013,0x3f5b0e4a31df3e40,0xa31dfc31df372df1,0xb2dfa31df5b472df,0x2df5b15b4cb31df9,0xe31dfd31df2722db,0x13ab2df202003133,0x5005430511a2dfcb,0xb50e011446b446b4,0x55ec6b50e40e06b6,0x51cb1192f041df44,0x56b1241dfcb2d1df,0x3c56bb0f43d1df54,0x13b53ff1f341df3b,0x41df3b0f1df3b1e,0x13b141df0e1241df,0x4006b51020212b0f,0xdf1cb6b11cb33221,0xd6f1141df6611341,0xb675b6a415ba446,0x541df741df460b26,0xf841df043b66a1f4,0x6443b6180df4641d,0x6fa41dfb7f941df6,0xfe9f5b3c4aa1e5b2,0xa5b3c5b5b82fb41d,0x8812df8c41df311a,0xf3b3309f311cb311,0xfd7f43bd41df44c7,0x336635b61134d41d,0xe838b6b36360e3cb,0x31df67b0e67b7b60,0x41df7b6554450439,0xafae41dfcaf5b5be,0xfb2df6bb62a2634c,0x26cf57b0c2df6342,0x5a7878b21dfcaf46,0xc7b7b1caa61c7b1e,0xdfb51df1c7a51df1,0x7b887b1c351df451,0x87b7b151df251df8,0x558843f81c80e7b8,0x551df887b7b88688,0x4f751df8651df1c8,0xe86daf0a281ceaf4,0x1df161dfa887b7b0,0x82828851df00f885,0xa26cf81c887b7b0e,0xa7b43f3b7b161df6,0x61df351df7b1c7ba,0x1df051dfd51df7b1,0x1df6b51c1c854fe5,0xc65faf261df0bf56,0x1df561df761df651,0xf4381df3b40b4566,0xb4548b4bf691df2b,0x8bb91df1e450b677,0xb15f3dd61dfc61df,0xf61df4c61df43b43,0xb44e61df1e43d43d,0x81df8bc91df7b449,0x2bf4481df7b7b441,0xf44881df7b581df4,0xa81df5581df4271d,0x547b981df74981df,0xfe81df7b491df7b4,0x44e81df40b44a81d,0xdf40b60f47bf81df,0xf8b4bf591df47491,0x71df1bf3e760f4f7,0xf3da71df3d971df7,0x71df38f671df471d,0xb7b445447b2e457b,0x1df5b1e47be71df7,0x1df4291df5447b69,0x47b47b471df8b439,0x453b6c21df5b47b4,0xf47b2e47b9b47b1e,0xf4738f70e40b731d,0x2df44271df7b881d,0x57b77b7b657b7bc6,0x81df671df3d740b5,0xdfa31df73b381df6,0x681df481df0b7781,0x3b772df7b3b672df,0x40b0b5b87b0b67ba,0xf981df0e4581df2e,0x2e4747b4e47b4408,0x7b3bf4c71df681df,0x371df7]) b3Q b3X b3Y rfl (by decide+kernel)
def b4T:=[f3::a7Q,[f3,c9,d0,i0,dT,b6],f3::c9::d0::i0::wL,f3::c9::d0::oL::wG,f3::c9::d0::oN::wG,[f3,c9,d0,b0,hO,b6],[f3,c9,d0,b0,jF,b6],[f3,c9,d0,b0,aQ,b6],f3::a9i,[f3,c9,d0,b0,t2,b6],[f3,c9,d0,b0,y5,b6],[f3,c9,d0,b0,hQ,b6],[f3,c9,d0,b0,0xfa00fa50fa00fa50,b6],f3::a87,[f3,c9,d0,b0,jI,b6],f3::a4M,f3::a5q,f3::c9::d0::b0::yX,f3::a6Y,[f3,c9,d0,b0,b6,vV],f3::c9::d0::b0::xH,f3::c9::d0::b0::wR,f3::c9::d0::b0::wQ,f3::c9::d0::b0::wW,[f3,c9,d0,b0,b6,pK],f3::c9::d0::b0::zJ,f3::a0B,f3::c9::a4m,f3::c9::d0::b0::xM,f3::a27,f3::c9::d3::O2,f3::c9::d3::O3,f3::a8Y,f3::c9::d3::b0::wL,f3::d0::e9::A1,f3::a3b,f3::e9::a0h,f3::a18,f3::a2a,f3::l7::E0,f3::s1::C2,f3::d3::o6::A1,f3::d3::cL::A1,f3::d3::O2,f3::d3::i0::A1,f3::d3::b0::dT::wE,f3::a0N,f3::a4Z,a7y,f3::d3::b0::F7,0xff00ae00ff00ae::c9::d0::b0::xH,dQ::cU::Y2,dQ::a4M,dQ::a5q,mI::a4M,mI::a6Y,mI::a0B,0xff00ea00ff00ea::c9::d0::b0::zJ,fW::a9n,fW::e2::c9::b0::wR,fW::a6a,fW::a7Q,fJ::a6a,fJ::a7Q,fJ::c9::d0::b0::wQ,fJ::a0h,gZ::a4U,gZ::a4x,gZ::Y2,0xff55aa00ff55aa::Y2,eE::Y2,eE::a4S,iG::a4B,iG::a5j,hA::a4S,qN::a03,mJ::a7R,qO::a7S,qO::a7T,k7::j3::a1l,k7::a7R,k7::a7U,k7::eY::C1,k7::a6u,k7::a5X,k7::a7V,k7::a5r,k7::a6c,k7::a4Z,k7::a5J,qP::w9::X8,fK::a47,mK::a6u,qQ::a4x,qQ::a48,qR::a48,fX::a49,hB::a4B,hB::a4z,0xaff0ace0aff0ace::a4x,0xbbb0aaa0bbb0aaa::a4x,j3::a3u,j3::gC::w6::P4,j3::l3::bQ::P4,j3::l3::e4::d0::wE,[j3,l3,c9,l5,b6],j3::w8::a3l,j3::bY::Y7,j3::e4::a3A,j3::e4::c9::J3,j3::e4::c9::k4::wY,[j3,e4,c9,k4,lW,b6],j3::e4::x8::wD,j3::e4::a2C,j3::e4::d0::D6,j3::e4::l5::zV,j3::e4::a3L,[j3,w6,c9,d0,hV,b6],j3::c9::d0::k4::wW,j3::a16,j3::c9::l5::B9,j3::a46,j3::c9::i0::C0,j3::c9::V9,j3::a3y,j3::a5p,j3::a0F,iH::a6d,iH::c9::q2::G5,iH::c9::q2::F8,0xc0cacac0c0cacac::a4x,fL::a6o,fL::a44,fL::a4z,fL::a5e,kA::a3M,mL::a4y,kB::a0O,cS::a0O,cS::a3M,0xccc0cfc0ccc0cfc::Y1,0xccc0eee0ccc0eee::Y1,0xcccaeee0cccaeee::Y1,0xcec0cec0cec0cec::Y1,kC::a7R,kC::a7U,iI::a7W,iI::a5s,kD::a7U,kD::a4A,g3::eF::Y7,g3::eF::a0q,g3::aD::C1,g3::i9::a1l,g3::i9::a0A,g3::h4::a0A,g3::a3u,g3::z4::C1,g3::e7::a1l,g3::k6::a1l,g3::l3::c9::zR,g3::e4::a1l,g3::a6v,g3::e4::a0A,g3::p9::a1l,g3::p9::a0A,g3::c9::w0::wD,g3::c9::t6::B6,g3::c9::t6::H8,g3::c9::fP::wD,g3::a6d,g3::a5L,g3::c9::d0::T8,g3::a6Z,g3::a9p,g3::c9::d0::C6,g3::c9::e9::H0,g3::c9::a0F,g3::a8E,g3::a16,g3::c9::dJ::wD,g3::c9::u7::wD,g3::c9::Q6,g3::c9::l7::N6,[g3,c9,l7,b0,c8,l2],g3::c9::a3e,g3::c9::l7::gJ::wD,g3::c9::l7::A6,[g3,c9,l7,c8,l2],g3::c9::l7::wF,g3::c9::tR::wD,g3::a46,g3::a2y,g3::c9::i8::H0,g3::a7W,g3::c9::M6,g3::c9::s1::wD,g3::a3a,g3::c9::kY::wD,g3::c9::a4t,g3::c9::d3::F6,g3::c9::d3::T8,[g3,c9,d3,dM,b6],g3::c9::d3::dM::xI,g3::c9::d3::wN,g3::c9::U2,[g3,c9,d3,c8,b6,vU],g3::c9::d3::C8,[g3,c9,d3,c8,b6,pJ],g3::c9::d3::D0,g3::c9::a4u,g3::c9::d3::D1,g3::c9::d3::B9,g3::c9::d3::E5,g3::c9::d3::G9,[g3,c9,d3,c8,b6,mB],g3::c9::T2,g3::c9::a28,g3::a3y,g3::c9::xT,g3::c9::xE,g3::a6R,g3::a0F,g3::s1::X9,g3::s1::wD,g3::s1::zV,g3::d3::o6::zV,g3::a82,g3::a4Z,g3::a9q,g3::d3::gJ::zV,g3::d3::cM::zV,g3::d3::a06,g3::d3::A3,g3::a28,hC::a4A,eF::a4x,eF::a4z,0xeee00000eee0000::a7u,0xeee0ccc0eee0ccc::Y1,0xeee0e0e0eee0e0e::Y1,aD::a5B,aD::a0t,aD::a60,aD::c9::b0::0xf1110000f1110000::wD,aD::c9::b0::U4,aD::a4K,aD::a4y,aD::a4A,aD::X9,i9::e2::c9::s3::wG,i9::e2::a3N,i9::a7H,i9::e7::a2C,i9::bP::Y2,i9::c9::a3d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6g:LevelN true b3P 5 b4T:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 1293 [0x718f74477b18f0e4,0xf5781df44557b457,0xe7b8849b4665525,0x447bc91df4bf82bf,0xb4a454644971df7b,0xdf3d10f40b7e3f5,0xb43b3b9c2df40b2c,0xb60df3ddd2e40b40,0xdf2d8b3bdf2df49b,0xdf3d10f280dfc61,0xf43b3b43b3e2df3c,0xf3d0e476f3d4c61d,0xb3b49bdd1e4380d,0xb7b35f3d1e0b40b,0xd71df8b48b43b3b4,0x47b2e43b43b3e49b,0xb0e4e61dfd61df0e,0x71df46c0df8b64f8,0x1e8b071df4923df1,0xf8b3d8b0e3d8b4c,0x62fa71dfb71df8b7,0xdf8b8b49c0df7b8b,0x8b44923df3b66821,0xdf8b3b3b5b2e3ba,0xb4e43ba5b47b3bac,0xdf470fe3f47b70f8,0x110e1c8c88656872,0x3e40b7171d91df4,0xb44649bdc0df8b0,0x91df440b440b0104,0xec0df4c0b40b1e4e,0xb1422a1df67b7b44,0xf74a1df67b5b1425,0x1df12c1df1183a1d,0x12662df14121019b,0xf01ab1df13c1df01,0x440091e0163f0e1d,0x93f4116cf7bfb2df,0x4e2df412d2df4101,0xdf1c03df0e6f19cf,0x3df4cdcf003dfff2,0x1202e43dff43dfc3,0x525416cf57beb2df,0x5995533212512511,0x335bfeb98bb93395,0xeb00b99eb5bf6b6b,0x494ac6bac6a1df51,0xb5bf3beb3b199494,0x33933995533eb59e,0x1e399553301eb395,0xd2df395539339955,0x111f2df1411f9f76,0x24212411e4319944,0x4393e362390e34eb,0x15c1df391e055004,0x2ffd1df5501bb1df,0x3fed1df32fc0bb13,0xdf12a3f048a1df16,0xaa1df313eb0142d0,0xdf41f53f1e1001e5,0xf115501cb1df10d1,0xdf10bb1ee1dffd1d,0x330163fed1df4602,0x5f330e56b322df55,0xe1006b6b36bbb33a,0x1df0056beb48f441,0xb6b33441db1df14d,0xb1dfeb2b1df0deb6,0xeb1df1b1df5000d1,0x1df3b83b13b1df01,0xc1df6b03b1dfeb2b,0x4b1df230df158f1c,0x5230df4b1df48f5,0xdf2e01e1a2f4543e,0x2f400401400406b1,0x110100b10e01e1b,0x6b0e16d1dfc5f008,0x17d1df3404b8f445,0xf30152f56bea1df0,0x8d892df553318d1d,0xd1df35339bf551e3,0xffd1df6b53e06c38,0xe04056b116b115c2,0x1155eb0e1df1e032,0x11d1df01154343e0,0x513b1df345016bf,0xe1011c1df15d1df,0x8b1df22f14401010,0xbf3b1df45261df55,0x44b1df117b1df418,0x16b36b5450e40e1,0x11cbcb2e154e10,0x1e1df1e1550e18bf,0x3eb2fcfaf6c1df11,0x1401103ebeb9d1df,0xb4230df7e011550e,0xf0040e011541e143,0x3e0115446f44230d,0x137e1df12115511,0x6b6bbb6b7b1df101,0xdfbbbb6b6b0ebb7c,0x1df8b1dfae1df092,0xebb7c6b6b335bb6c,0xb46b6b4bbbb6b6b0,0x4c6b44c43b0e46b6,0x12c1df9b1df140c4,0x1df8cab1df1eb63f,0xdfbb1df32f56b13c,0xcb1dfee1df6b15c1,0xac1df4146b15c1df,0xeb1bc1dfdb1df140,0xdf58f1eb10eb1df1,0xfc1df6bf51f41cc1,0x1fc1df1c1df19f1,0xdf6b6beb63f0030e,0xbb8f051df6b8c4c1,0xb2df553306b08bfe,0xe53fe1df551e36b4,0x4345459e06b36b31,0xe536b6b1df31e543,0xf6b5b2df6d1df6b1,0x1df7d1df33e56c20,0xe2df21e56cd2f31f,0xdf1c5f1131fe1dff,0xf1df3b9bf44112f2,0x1df68f1311a5f3b1,0x3df431c61dfb5ffa,0x1df4d0df168f0412,0xd61df3e1df0402e,0xf45e143b4230dfbe,0x4e1df04016e1df68,0xf4230df0e14113b4,0x41e61df43b445e1d,0x1df68f933df053f1,0xc743df8e1dfeb12e,0xc3e1dfb5fa33df44,0xe2df48e1df7d0df4,0x41df53f0e10c5f1f,0x4e1df168fe53df00,0xf4641df19e1dfeb1,0xf4b5f3b230df141d,0x1df49e1df44cbe1d,0xb445e1df1e44c454,0xcc2f2df1c5f44c43,0xf1e53df8a1df11cc,0x1df0111e1df1241d,0x1df0bfae1df1006e,0x3df1eb63ff61dfbe,0xf9d0df02f1df0145,0x35f1dfeb02023f1d,0x11551e1003900136,0xa0f192df0515043c,0xf1361330e537f1df,0x6345653cb3538f1d,0xb6f6f53f7f1df125,0x71df3c333b3b53f3,0x5346a132df57b331,0x7b7b53252df]) b3Q b3X b3Y rfl (by decide+kernel)
def b4U:=[i9::c9::nS::zX,i9::c9::d0::l1::wY,i9::a46,i9::a3d,i9::a5X,i9::a5r,i9::a5M,i9::a6c,i9::a5s,i9::a6n,i9::a9r,i9::d3::a3N,0xf005f500f005f50::a4x,hD::a4A,eX::a9s,eX::a6v,eX::a6d,eX::a5L,0xf0cafae0f0cafae::a4x,0xf0e0a0a0f0e0a0a::a7V,u4::o2::a3O,u4::c9::s2::R2,u4::c9::j9::wN,h4::fM::Y7,h4::dD::a1k,h4::e7::a2C,h4::e7::d0::C5,h4::e7::A8,h4::w7::Y7,h4::w7::a1k,h4::w7::a0L,h4::a7S,h4::a7T,h4::kN::a0L,h4::a9t,h4::w6::a0L,h4::c9::d0::cL::wD,h4::a6d,h4::c9::d0::T3,h4::c9::d0::gH::wD,h4::a61,h4::a6Z,h4::a7X,h4::a44,h4::a5a,h4::a5Y,h4::a5X,h4::d0::bJ::zV,h4::a5p,h4::a9u,h4::a5r,h4::a6Q,h4::jC::X9,h4::a5M,h4::a6c,h4::a9v,h4::a6n,h4::a5S,h4::a4Z,h4::a4A,h4::a7F,h4::d3::a1g,h4::fE::X9,0xf0f0aaa0f0f0aaa::a4x,cT::a9s,cT::a6v,cT::a9w,cT::a5L,cT::a9p,hE::a6v,hE::a5L,hE::c9::d0::C6,z0::e7::a0q,z0::e7::a0L,z0::mY::Y7,z0::kP::Y7,z0::a9x,z0::a6d,z0::a6Z,z0::c9::d0::L7,z0::a4A,kE::a4A,0xf0f2a2a0f0f2a2a::a4x,fM::a5L,fM::a4x,fM::Y7,v2::a4B,v2::a7G,v2::a7J,v2::a6q,v2::c9::iW::J5,v2::c9::iW::zU,v2::c9::iW::zW,v2::a5j,v2::c9::d0::i5::yU,v2::a4U,v2::a5V,v2::a4C,v2::c9::tK::zW,v2::a7K,v2::r4::Y3,v2::Y6,0xf0faeae0f0faeae::a4x,0xf0fafaa0f0fafaa::a4x,y2::a2j,y2::sF::Y7,y2::a9w,y2::a9x,y2::c9::nW::A9,y2::c9::nW::A0,y2::c9::tA::wD,y2::a3O,y2::a4C,y2::a3P,y2::a3Q,y2::a3R,y2::c9::0xcfcffcfccfcffcfc::wK,y2::a25,dD::a4C,0xf3f0a2a0f3f0a2a::a4x,0xf500f500f500f50::Y2,qU::a4x,qU::a4y,0xfaf0aaa0faf0aaa::a4y,0xff00f000ff00f00::Y2,kF::a4S,kF::a01,fY::a4B,fY::a5N,fY::a4z,fY::a4A,qX::Y1,qX::a0H,0x1010b0b01010b0b0::a5s,fZ::Y6,0x1100bb001100bb00::a5s,qY::a46,qZ::Y1,qZ::a0H,kH::Y6,0x1414141414141414::Y1,mN::a7z,mN::Y1,0x1b1b00001b1b0000::a5T,s6::e2::M5,s6::c9::sY::U8,s6::c9::sY::Q2,[s6,c9,d0,e9,b6,eS],s6::c9::a3b,[s6,c9,e9,d3,b6,eS],s6::c9::a18,s6::c9::e9::d3::xP,s6::c9::e9::d3::wL,s6::c9::a0h,s6::c9::d3::b0::xP,s6::a5X,s6::a3b,s6::e9::a0h,s6::a5r,s6::a18,s6::a0h,aJ::a5g,aJ::a4x,aJ::a5a,aJ::a4z,aJ::a5X,aJ::a4y,aJ::a5r,aJ::a4A,w5::a7M,w5::a6w,0x2a2a08082a2a0808::a7z,aB::c9::a1E,iK::a9y,aE::a5f,aE::a5O,aE::c9::d0::P6,rD::a5O,mS::a4O,mS::a5N,rE::a5O,gB::a4B,gB::a4P,gB::a5O,gB::a4E,t4::a5f,t4::a7Y,t4::c9::a1E,[iL,c9,d0,b0,aU,b6],iL::a7Y,dE::a9o,dE::a4M,dE::c9::b0::hO::wD,0x3333666633336666::Y1,0x3bbb0aaa3bbb0aaa::a4x,rG::a4K,dF::a0h,eY::0x8080a2a28080a2a2::Y1,eY::a2K,eY::c9::sZ::zU,eY::a4K,kI::a6t,kI::a5k,0x4040eeee4040eeee::a5i,hF::c9::aF::B8,hF::a4W,hF::c9::B8,0x4400f4004400f400::a5f,iN::a46,iN::a6x,iN::a0O,e2::rJ::Y1,e2::hH::a1w,e2::hH::Y9,e2::n9::a3C,e2::n9::a2m,e2::n9::a1j,e2::n9::a0O,e2::z4::a1w,e2::z4::X9,e2::0x44f4444444f44444::Y1,e2::rL::Y1,e2::e7::a1b,e2::e7::a1M,e2::w7::c9::B8,e2::w7::X9,e2::mZ::Y1,e2::rW::Y1,e2::k6::a0O,e2::k6::c9::W1,e2::bP::a0O,e2::cJ::Y1,e2::i7::fO::F5,e2::i7::gC::C3,[e2,i7,c9,b0,hP,c8],e2::i7::a2m,e2::i7::c9::N9,e2::w1::zU,e2::w1::X9,e2::fO::Y1,e2::nG::Y1,e2::bQ::c9::I9,e2::w8::X9,e2::0x5f5f44445f5f4444::Y1,e2::a9c,e2::bY::Y1,e2::e4::s3::zU,e2::e4::aF::zW,e2::e4::a2n,e2::a9e,e2::e4::a1Y,e2::e4::a0R,e2::e4::b0::aV::wO,e2::nJ::Y4,e2::w6::X9,e2::sH::Y1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6h:LevelN true b3P 5 b4U:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 779 [0xe5572df7bcb872df,0x3b1ae2df71bc2df5,0x11623df1603dfb1f,0x1ecf46c43dfbf2df,0x412d2df764171bc5,0x30df1e900f9f1df1,0x40b400faf1df339a,0xdfd5fbf1df0802df,0x1e040e0403a8fcf1,0x241121271df24bbf,0x14041a8f42562df1,0x1df402df2302df20,0x411bbf3454341137,0x30c110b2b72df113,0x193f412b82df1100,0xad0df324c2df3b30,0xf1bd0df125c2df18,0x49f086f19cf1e2d,0xd0df5f2df8f2df41,0xdf1503dfa3f1bdc,0xf9ed0df12a3f14dd,0xdf1df4f2df11723d,0xdf120e2df1ef1df,0x432380f25f2df11e,0xf62f4cdcf6f2df43,0xf480f12a3f144e0d,0x6f80f318f2df163d,0xdfa3f480f2af2df3,0x85201048e0df1163,0xc990500811083b11,0x140109e0df1ecf13,0xe10010e40b902df0,0xdf71238f31471df2,0xf2e10110671dfa02,0x474c4c711010771d,0x117117742f74c40b,0x971df1a82df21bf,0x3e1221b02df11711,0xdfb71df8b8b42f33,0x2df100012df01a71,0xdf90101301010107,0x2df010212df01072,0xbb77993399781031,0x2df1003100d02df,0x8d5f78f00112df1f,0x37325373540c71df,0xf00812df873f3581,0x33c434173f43812d,0x400111e0113b41e0,0x38b11723df33e13b,0xd71df912dfdf1df3,0xdf12a2df311d13df,0x13322111e03e1b12,0xdf4e12dfef1df43e,0x3f5e410340044d12,0xdf331e53ac3025cf,0xcac3222df33ac422,0x72dfacac522dfcba,0xdfcbac53222dfbbf,0x2dfc82df5d59f622,0x574f36cac507f322,0xf533b92df66b8b6b,0x9522df93b3b1cc2d,0xfbb1e98c2dff12df,0x317fa5f333b1e321,0x3b3b69f3b1be2df3,0xf2e2df88fbb622df,0xebbc1f1ebb33bba5,0x3cbb3cbb3b3321f0,0x111e3661ebbcf2df,0x561043b22df05ac0,0x22df4355d0c11432,0x6101f80dfea1df3b,0xdf4179fea1df3425,0xe2f72f4193f3bf12,0x1e2df13be0df4713,0xdffa1df19cf3b88f,0xc1a3f372f84f4070,0xf290dffa1df123b3,0x11043c62f34ce0d,0x3be32df242df0306,0x110e43b86133509b,0x99440e3003e45642,0x4fb0560941e90044,0x405131df45456099,0x33003303440e05b,0x2df351b32df131c0,0xdf112155141165c4,0x25b21325bcbf1e22,0xc35b7b5fb2df0e21,0xf7b7bfbf003df545,0x3df7b6430cf4103d,0x65315b20]) b3Q b3X b3Y rfl (by decide+kernel)
def b4V:=[e2::nL::Y1,e2::q4::Y5,e2::q4::a0R,e2::c9::s3::C9,e2::c9::bA::I9,e2::c9::nU::zU,e2::c9::fQ::zU,e2::c9::sV::zU,e2::c9::cV::zY,e2::c9::cV::R3,e2::c9::cV::W1,e2::c9::sX::zU,e2::c9::sX::zY,e2::c9::0xbb00fbf0bb00fbf0::zU,e2::c9::0xbb10bb10bb10bb10::zU,e2::c9::0xbb11bb00bb11bb00::zU,e2::c9::0xbbb0bb00bbb0bb00::zU,e2::c9::aF::E1,e2::c9::aF::I3,e2::c9::0xbbbba0a0bbbba0a0::zU,e2::a5K,e2::a8E,e2::a16,e2::a9z,e2::a46,e2::a9A,e2::c9::bJ::B8,e2::c9::i5::A4,e2::c9::a1s,e2::c9::i5::U0,e2::c9::l1::B8,e2::c9::a1U,e2::c9::a0T,e2::c9::i0::A2,e2::c9::gH::B2,e2::c9::aC::A2,e2::c9::oO::wD,e2::c9::oO::B2,e2::c9::b0::lC::wF,e2::c9::b0::dK::wD,e2::c9::b0::0xf400f4f4f400f4f4::wD,e2::a9m,e2::c9::b0::0xf454f454f454f454::wD,e2::c9::b0::oR::wD,e2::c9::b0::uK::wF,e2::c9::b0::hP::wF,e2::c9::b0::0xf4f45454f4f45454::wD,e2::c9::b0::0xf4f4a0a0f4f4a0a0::wD,e2::c9::b0::0xf4f4e4e4f4f4e4e4::wD,e2::c9::b0::0xf4f4f400f4f4f400::wD,e2::c9::b0::uL::wD,e2::c9::b0::oS::wD,e2::c9::b0::jG::wD,e2::c9::b0::R4,e2::c9::b0::0xfb50fb50fb50fb50::wD,e2::c9::b0::0xfbf0bb00fbf0bb00::wD,e2::c9::b0::0xfbfb5050fbfb5050::wD,e2::c9::a2b,e2::c9::b0::aU::xB,e2::c9::L8,e2::c9::a2o,e2::c9::a0Y,e2::c9::b0::uY::wD,[e2,c9,b0,c8,pB,k1],[e2,c9,b0,c8,vH,b6],[e2,c9,b0,c8,pE,b6],[e2,c9,b0,c8,jK,k1],[e2,c9,b0,c8,0xff554444ff554444,b6],[e2,c9,b0,c8,0xff55bb00ff55bb00,b6],[e2,c9,b0,c8,pF,b6],[e2,c9,b0,c8,fI,k1],[e2,c9,b0,c8,pI,b6],[e2,c9,b0,c8,jN,d2],e2::c9::a1G,e2::c9::a3T,e2::c9::a3U,e2::a7Z,e2::a9d,e2::c9::a2p,[e2,c9,b0,c8,b6,vY],e2::c9::a3V,e2::c9::a3W,[e2,c9,b0,c8,b6,pR],[e2,c9,b0,c8,b6,pS],[e2,c9,b0,c8,cO,k1],[e2,c9,b0,c8,gP,k1],[e2,c9,b0,c8,g7,i4],[e2,c9,b0,c8,g7,jS],e2::c9::a0X,[e2,c9,b0,c8,k1,i6],[e2,c9,b0,c8,k1,n8],e2::c9::a2N,e2::c9::J4,[e2,c9,b0,oY,b6],e2::c9::b0::oY::wR,a9B,e2::c9::b0::g8::wR,e2::c9::a0Z,e2::c9::U1,[e2,c9,b0,0xff40fff0ff40fff0,b6],e2::c9::b0::k4::wR,e2::c9::R5,e2::c9::a1K,e2::c9::V9,e2::a3y,e2::c9::c8::bG::wE,e2::iV::Y4,e2::a5p,e2::a6R,e2::a0F,e2::u7::Y9,e2::a9C,e2::s7::X9,e2::a5Z,e2::a5S,e2::a5J,e2::a70,e2::a71,e2::a72,e2::a73,e2::i0::Y9,e2::a74,[e2,b0,c8,fI,d2],e2::b0::c8::j2::wQ,e2::b0::c8::j2::wW,e2::a3E,e2::a0J,e2::a1K,rJ::Y1,z2::a5f,z2::a6y,z2::o2::Z6,z2::o2::zU,z2::c9::0xbb00ab00bb00ab00::zU,z2::a4J,z2::a5K,z2::a5A,z2::a9D,z2::a2m,z2::a9d,z2::a6e,z2::a0O,z2::s2::zU,mV::a6x,mV::a0O,hH::a5A,n9::a9E,n9::a5b,n9::a3C,n9::a5B,n9::c9::0xbb000b00bb000b00::zU,n9::a62,n9::a5W,n9::a4J,n9::a4C,n9::a4E,n9::a4G,n9::a4z,n9::c9::eM::zU,n9::a75,n9::a9D,n9::a2m,n9::a6x,n9::a59,[n9,c9,b0,c8,0xff44fff4ff44fff4,b6],n9::a6z,n9::a5e,a5f,n9::a4W,n9::a4K,n9::a5k,n9::a45,n9::a1j,n9::a0O,0x44cc444c44cc444c::a0O,eZ::a7Z,eZ::a0O,0x44cc54fc44cc54fc::Y1,0x44ccf4fc44ccf4fc::Y1,z4::a4O,z4::a76,z4::a1w,z4::a0t,z4::a4W,z4::c9::a3U,z4::a4y,z4::a4A,z4::X9,kJ::a6s,iO::a9F,iO::c9::R5,[o7,bQ,c9,b0,c8,cP],o7::w8::X9,o7::a9c,o7::bY::Y1,o7::a9e,[o7,e4,b0,c8,cP,d2],o7::a6x,o7::a9G,o7::c9::a1Z,[o7,c9,b0,c8,pG,b6],o7::c9::a2P,[o7,c9,b0,c8,b6,iB],[o7,c9,b0,c8,cP,n8],o7::a0O,o7::c9::b0::pD::wV,o7::c9::b0::k4::wY,[o7,c9,b0,k4,lW,b6],[o7,c9,b0,k4,b6,cP],o7::c9::b0::k4::wT,o7::c9::b0::k4::wJ,[o7,c9,b0,k4,b6,iB],o7::a5p,o7::a5M,o7::b0::c8::D6,o7::a0J,0x4c4c5c5c4c4c5c5c::Y1,cF::a9H,cF::a0t,cF::a60,cF::a45,cF::a4A,mX::a4K,rN::a4K,e7::bY::Y7,e7::0x5f5f5f505f5f5f50::Y7,e7::c9::z5::B2,e7::c9::aF::B8,e7::c9::d0::R4,e7::a8F,e7::a9I,e7::a9J,e7::a9A,e7::a8Z,e7::c9::t2::G2,e7::dI::a0c,e7::q7::a0k,e7::q7::a1b,e7::a77,[e7,d0,b0,c8,g7,eU],e7::a50,e7::a6w,e7::a9K,e7::u7::Y0,e7::a5s,e7::a0N,e7::a9L,e7::a6U,e7::a6S,e7::a9M,e7::a08,e7::d3::D5,rQ::Y0,w7::a4U,w7::a5V,w7::c9::d0::B8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6i:LevelN true b3P 5 b4V:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 622 [0x5e22dff5fcbfb3f2,0x1e500a72df10017b,0x430492df792df50,0x30df992df3355dbf,0xdbf533032df55333,0xd23df4c010020143,0x132df2619b55162f,0x512514115b114534,0xa7ca00f00f0ea00f,0x7b63bb633ebf7b2e,0x221140155b00c8f,0xb5140e1405b10211,0x9b29b2119b1143b9,0x3df0253df23c7b20,0x3b9b559b550e4235,0x50cf9b5b5b332e5a,0xb3355aa53b35b552,0x5b5530e5b33555b5,0xdf42557d2df5b613,0x444e2df50315b0f2,0xdf032df3e13f2df1,0x54544b22df431222,0xf15c103df464a441,0xd23df2e1f5fe71d,0x3df30353df1253df,0x63df10e45b6a1236,0x1e1414431a5b1e14,0x55b0cf44317c5b14,0x63b5225bfbfaa335,0x1130e1aa5b5b3e65,0xb3345133553632df,0x532df131cf344bbb,0x13532df3732df3bb,0x1b32df20e54111e5,0x3642df2cf0032cf,0xdf342df05c32df03,0x8f031012150e3c32,0x3942df303842df0c,0xe3742df33542df3,0x3311341e3542df,0xf71df042df2cf102,0xf142df002cf0e302,0x55113e51e355081d,0xdf6b3b42df223611,0x3f292df030515e41,0xc353a42df455433d,0x2565662c42df2054,0xe356f2f48fa42df0,0x93300225b3c5b5b1,0xfd42df0b22731df3,0xc2bc5523e42df4ac,0x8d2df2e42dfbc32b,0xa9339e42df94acf1,0x51122731dfd42df,0x392df0010e010e5f,0x20e3052dfe5f32e0,0xf0052df0453df101,0x1df7c415b7c1152d,0x52df40c44a72df18,0xf0452df40c65b402,0x1df8251df371151d,0x352df9b02bf83086,0x3df46ba0e4fc10e0,0x3df3f43df6b1e434,0x3df11253df6b03e4,0xf220040653df9b55,0x1df6b0330033053d,0xe044f53df040035,0xa0449b]) b3Q b3X b3Y rfl (by decide+kernel)
def b4W:=[w7::a78,w7::a9N,w7::a4F,kK::a4y,fA::a4A,mZ::a4z,0x50ff50dc50ff50dc::a4x,rU::a3Y,0x5450fcf05450fcf0::a4x,aT::a6y,aT::a3x,aT::a2B,aT::a1x,aT::a0H,rW::a4x,k6::e4::a0w,k6::a5O,k6::c9::d0::P6,k6::a46,k6::a5s,k6::a6n,k6::a5Z,k6::a5S,k6::a5J,k6::a70,k6::d3::a2q,bP::a6y,bP::o2::Z4,bP::a5O,bP::a4J,bP::s2::Z4,cJ::a5b,cJ::a4P,cJ::a4C,cJ::a4E,cJ::a4G,cJ::a4z,nA::a3Y,fN::a4M,0x5544f5f45544f5f4::a4x,nB::a9J,aM::a79,aM::a6y,aM::a9O,0x5550f5f05550f5f0::a4x,i7::c9::z5::I9,[i7,c9,aF,b0,t2,c8],i7::a7Y,i7::a9z,i7::c9::i8::wK,i7::c9::d3::N9,i7::c9::b0::lE::wD,i7::a50,iQ::a6w,0x55550a0a55550a0a::a4y,u6::0x5f004f005f004f00::Y2,u6::a5y,u6::cU::X8,u6::a6s,u6::a4J,u6::a4M,u6::c9::a3w,u6::a3x,u6::a2B,u6::a1x,u6::a0H,w9::a79,w9::nJ::X8,w9::a4M,[w1,c9,d0,b0,fG,c8],[w1,c9,d0,b0,uN,c8],w1::a2H,w1::a4U,w1::a63,w1::a0x,w1::a64,w1::d0::b0::uN::wD,w1::a4L,w1::a0i,w1::a4F,w1::a65,fO::a4C,fO::a3P,fO::a3R,0x5555f4f45555f4f4::a4x,0x5555f5f05555f5f0::a4x,nC::a4x,nC::a4y,[nD,c9,d0,b0,b6,0xffff55aaffff55aa],aN::0xa5a50000a5a50000::Y7,aN::c9::bA::A0,aN::a9P,[aN,c9,d0,c8,0xff5aff5aff5aff5a,b6],aN::a6Z,aN::c9::d0::U6,aN::a66,aN::d0::b0::U6,aN::a4y,aN::a0a,aN::a0v,aN::Y0,kM::a4N,iR::a88,iR::a89,iR::a7L,iR::a6a,gC::c9::oG::zU,gC::c9::oG::wG,[l3,bQ,c9,d0,b0,cQ],l3::a7L,l3::eG::Y2,l3::bY::Y2,l3::sE::a1V,l3::e4::w0::zX,[l3,e4,d0,b0,cQ,d2],l3::nK::Y2,l3::eH::Y2,l3::eH::a1V,l3::c9::x8::zX,l3::c9::U8,[l3,c9,d0,bB,b6],[l3,c9,d0,b0,pG,b6],[l3,c9,d0,b0,lW,b6],[l3,c9,d0,b0,b6,iB],[l3,c9,d0,b0,cQ,n8],l3::a4r,l3::c9::e9::W3,[l3,c9,e9,l5,b6],l3::c9::Q2,[l3,c9,l5,b0,b6,cQ],l3::c9::l5::O1,l3::c9::l7::C2,l3::d0::a2a,l3::d0::a0h,l3::a5p,l3::a5M,l3::a2a,l3::a0h,nF::a4x,nF::a4E,nF::Y2,rY::a4x,rZ::a4N,0x5f505f005f505f00::a4x,fB::a4N,fB::a6f,fB::a40,fB::a4z,fB::a4y,0x5f550a005f550a00::a4y,nG::a4z,0x5f554c445f554c44::a4x,0x5f554f445f554f44::a4x,[bQ,c9,d0,b0,c8,cP],[bQ,c9,d0,b0,c8,cQ],w8::a9o,w8::a4U,w8::a41,w8::a4F,w8::a4y,w8::a50,w8::a5p,w8::a5M,w8::a4A,0x5f5f4c005f5f4c00::a4x,eG::a4N,eG::a4y,0x5f5f4e4e5f5f4e4e::a4y,sA::a4z,kN::a4y,bY::a67,bY::a4x,bY::a4N,bY::a6A,bY::a40,bY::a4z,bY::a4y,sB::a4x,sB::a4y,kO::a4I,[gD,c9,b0,c8,vD,b6],0x9c9c9c9c9c9c9c9c::Y1,e4::eJ::Z7,[e4,c9,d0,b0,k4,0xffff004cffff004c],e4::a9I,e4::c9::jC::zU,e4::a8H,e4::w0::a0a,e4::w0::a0v,e4::a8L,e4::w0::Z1,e4::a6u,e4::nS::X8,e4::a9Q,e4::a9R,e4::a6X,e4::d0::iY::zU,e4::d0::a0N,e4::a77,e4::d0::i5::Q9,e4::a4F,[e4,d0,b0,f1,b6,dO],e4::d0::b0::fS::wE,e4::d0::b0::lM::wE,e4::a9S,[e4,d0,b0,c8,lR,b6],[e4,d0,b0,c8,b6,pL],[e4,d0,b0,c8,b6,pP],e4::a7N,e4::a6w,e4::a9a,[e4,d0,b0,c8,cP,d2],[e4,d0,b0,c8,u5,d2],[e4,d0,b0,c8,cQ,d2],e4::d0::b0::hU::wE,e4::a9T,e4::d0::eN::zV,e4::d0::f1::H4,e4::d0::c8::H4,e4::a9U,e4::a5r,e4::l5::Y5,e4::a6c,e4::a8a,e4::a0N,e4::a4Z,e4::a6U,e4::a6S,e4::b0::f1::Q1,e4::b0::c8::Q1,bE::a4F,0xa0a0e4e4a0a0e4e4::a4y,nK::a4N,w6::a4U,w6::a78,w6::a9N,w6::a4F,sH::a4x,0xa0a0f5a0a0a0f5a0::a4y,0xa0a0f5f0a0a0f5f0::a4x,cU::a49,kQ::c9::fP::wD,eH::a4N,eH::a40,eH::a4z,eH::a5k,eH::a4y,kR::a6u,eI::a4A,nL::a4z,eJ::a6g,a9l,eJ::a4S,0xa0ffa0eca0ffa0ec::a4x,0xa8a0fcf0a8a0fcf0::a4x,p9::a3d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6j:LevelN true b3P 5 b4W:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 572 [0xb2df2e0153552317,0x114cb2df34540042,0x254111e0544403df,0x2df7752df31c5e5f,0xdf652df433a2df85,0xd8f8bb33df5b1552,0xdf9b553dff53df5a,0x1c55852df23f5753,0x3053598f36b52df3,0x60e545d52dff52df,0x4056b5028c25b5b5,0xc309f1131203df33,0x2bb300120d20d323,0x44005b41e04408c,0x4c4a44251e011440,0x31df4c772e122cbf,0xdf3137337273cf7b,0x1df800b00b223430,0x9381df8a61df8396,0x33e43df0030393,0x2df7a85a8d62df23,0xdf430df14cf7ac6,0xc62df7bb3390e343,0xa62df9d2df659822,0x39335520d6b6b292,0x335533236b33990e,0x62dfac355996b339,0x62df490df0d6b339,0x5bf1b1dfb62df26a,0x803df9d2df699699,0xf9672df4cf9a62df,0xdf0e3c2233c6f95b,0x2df2b1df962df772,0x340e23366590dfb6,0x2822ac2526a1df23,0x62df832236b202bc,0x7a7a02df71a856ad,0x2d62df2722831df2,0x470e23b3c223b4cf,0x752e2481df8a8f72,0xbc5c62df672df700,0x50bc568b06b8b06,0xb8b053c5e62df505,0xdf4c2dfa3f6b8b06,0x74c843b4581df1f0,0x3b70b681dfd5fa8f,0xb13d2df0be91df84,0xd2df11744d2df0b3,0x347d2df17603df46,0x3df70b348d2dfacf,0xf903df70b9d2df80,0x272df1d62dfad42d,0xdf83b1781df781df,0xcfd1f3962df3b052,0x2df3b2a4cf903df5,0x2dfa063b03b1dfb6,0xccfaa953dfaa4415,0x3ca53df1ea6b5cfa,0x3df9b11353df69ba,0x3b272df0b563df75,0x682df40b247270b1,0x65175d2df0b60606,0xdf43400330021652,0x202330df225a60,0x72df7b213323c542,0x45512772df67b7b5,0x1e47b0c2df47b]) b3Q b3X b3Y rfl (by decide+kernel)
def b4X:=[p9::a5X,p9::a5r,p9::a6c,p9::a5J,dG::a47,kS::a4I,0xaa55aa00aa55aa00::Y2,eK::a1a,eK::a4F,eK::d3::K4,q4::a6X,q4::a9S,[nM,d0,b0,c8,b6,pM],nM::a7N,[nN,d0,b0,c8,b6,pO],nN::a6w,o2::a51,o2::a8G,o2::a9V,o2::a7x,o2::a52,o2::a48,o2::a47,o2::a42,o2::a49,o2::j9::a0G,o2::a9W,o2::a5t,o2::d0::a0G,o2::a8b,o2::a4F,o2::a8c,o2::a9X,o2::a0G,0xaaaa5a5aaaaa5a5a::X8,fC::a4F,cG::a47,cG::a8O,cG::a4F,c9::iT::a0a,c9::s2::d0::H3,c9::s2::a3h,c9::s2::a1O,c9::0xaaee0a0eaaee0a0e::X8,c9::0xaaee0aceaaee0ace::X8,c9::0xaaf0aaa0aaf0aaa0::a1a,[c9,s3,d0,b0,fF,b6],c9::s3::d0::V7,c9::s3::a3F,c9::s3::a0c,c9::iU::a0a,c9::0xacecacecacecacec::zU,c9::0xae00aeaeae00aeae::X8,c9::0xae0caeaeae0caeae::X8,c9::0xaeaeae00aeaeae00::X8,c9::0xaeaeae0caeaeae0c::X8,c9::t6::a2Q,c9::t6::Z4,c9::t6::a0a,c9::t6::B6,c9::t6::a1y,c9::t6::a12,c9::0xaeee0000aeee0000::a3n,c9::0xaeee0cccaeee0ccc::zU,c9::bZ::a2l,[c9,bZ,d0,b0,vM,b6],c9::bZ::a2M,c9::bZ::uA::zU,c9::0xaf00afa0af00afa0::Z4,c9::0xaf23af00af23af00::X8,c9::sP::d0::R3,c9::sP::zX,c9::dH::Z4,c9::bA::a1L,c9::bA::a0c,[c9,bA,d0,b0,c8,pN],c9::nU::X8,c9::0xafaf0500afaf0500::X8,c9::dI::X8,c9::dI::a0c,c9::dI::Y3,c9::0xafaf5050afaf5050::A9,c9::0xafaf8c00afaf8c00::X8,c9::sR::Y0,b2S,c9::fQ::Y0,c9::z5::hN::B2,c9::z5::a0R,c9::0xb0bba0aab0bba0aa::X8,c9::0xb3bba0aab3bba0aa::X8,c9::aF::a0W,c9::aF::b0::t2::wF,c9::aF::a0R,c9::x8::a0g,c9::x8::a0c,c9::x8::a0y,c9::x8::a0M,c9::x8::Z3,c9::hI::a0y,c9::hI::Z3,c9::nX::Q2,c9::0xbf10bf10bf10bf10::X8,c9::0xbfa0bfa0bfa0bfa0::zX,c9::sZ::zU,c9::iW::a0d,c9::p3::d0::R4,c9::p3::a1t,c9::aY::a0d,c9::aY::Z8,c9::aY::a0u,c9::nY::Z1,c9::cK::a0i,c9::cK::Z3,c9::cK::B8,c9::0xc0ff80aac0ff80aa::zX,c9::0xc0ffc0eac0ffc0ea::zX,c9::aG::a1Z,c9::aG::Z0,c9::aG::zY,c9::0xc4c4f4f4c4c4f4f4::zU,c9::y7::a0n,c9::gE::Z0,[c9,tD,b0,c8,vA,b6],c9::j9::kU::zU,c9::j9::tH::zU,c9::j9::d0::W5,c9::j9::a05,c9::j9::j8::zW,c9::j9::a30,c9::j9::a0n,c9::j9::a2A,c9::j9::a1H,c9::j9::i5::wN,c9::j9::F6,c9::j9::O6,c9::j9::a2o,c9::j9::a0Y,c9::j9::a2z,c9::j9::a0u,[c9,j9,b0,uZ,b6],c9::j9::J4,c9::j9::W5,a5O,c9::j9::b0::g8::xH,c9::j9::a0Z,c9::j9::b0::g8::wT,c9::j9::B7,c9::j9::F0,c9::tE::zY,c9::kU::X8,c9::kU::Z6,c9::kU::zU,c9::0xcccc3c3ccccc3c3c::zU,c9::q7::l1::L5,c9::q7::a1U,c9::q7::a2b,c9::q7::a1G,c9::q7::Z0,c9::q7::a1t,c9::q7::zY,c9::nZ::a0p,c9::nZ::zY,c9::0xcccc5454cccc5454::zU,c9::tF::Z6,c9::tF::zU,c9::cX::F6,c9::cX::b0::c8::yC,c9::cX::a0p,c9::cX::a0U,c9::cX::J4,c9::cX::zY,c9::tH::zU,c9::0xccccaeaeccccaeae::zU,[c9,d0,j8,b0,oX,b6],c9::d0::iY::C9,c9::d0::0xd5c0f5f0d5c0f5f0::zU,c9::d0::e9::tO::wD,c9::d0::e9::A4,c9::d0::e9::W6,c9::d0::e9::wN,[c9,d0,e9,uU,b6],c9::d0::e9::wM,c9::d0::e9::C8,c9::d0::e9::D0,[c9,d0,e9,c8,b6,eS],c9::d0::e9::D1,c9::d0::e9::E5,c9::d0::e9::wS,c9::d0::a2w,c9::d0::l7::B4,c9::d0::dS::zU,c9::d0::dS::B4,c9::d0::kX::zU,c9::d0::i8::A5,c9::d0::a1R,c9::d0::i8::zY,c9::d0::a2A,c9::d0::d3::L8,c9::d0::o6::P6,c9::d0::cL::V7,c9::d0::cL::A4,c9::a77,[c9,d0,i5,b0,fS,d2],c9::d0::i5::T4,c9::d0::uD::zW,c9::d0::l1::A4,c9::d0::l1::B1,c9::d0::l1::G8,c9::d0::l1::L3,c9::d0::l1::Q3,c9::d0::l1::B8,c9::d0::l1::D5,c9::d0::l1::L5,c9::d0::l1::wN,c9::d0::l1::P8,c9::d0::l1::L4,c9::d0::l1::D0,c9::d0::uF::zW,c9::a7M,[c9,d0,i0,b0,fS,b6],[c9,d0,i0,b0,lM,b6],[c9,d0,i0,b0,dB,b6],[c9,d0,i0,b0,hU,b6],c9::d0::i0::dT::wD,c9::d0::i0::R8,c9::d0::i0::f1::yX,c9::d0::i0::f1::wL,c9::d0::i0::c8::yX,c9::d0::i0::D9,c9::d0::oM::A4,c9::d0::bB::A4,c9::d0::bB::wN,c9::d0::bB::C8,c9::d0::bB::D0,c9::d0::bB::wS,c9::d0::0xf0f0e0c0f0f0e0c0::E5,c9::d0::gH::A4,c9::d0::gH::L6,c9::d0::gH::wM,c9::d0::0xf0f0e4e4f0f0e4e4::zU,c9::d0::aC::D9,c9::d0::aC::L7,c9::d0::oO::B2,c9::d0::lB::A4,c9::d0::b0::0xf0f0f5a0f0f0f5a0::wD,c9::d0::b0::0xf0f3a0a2f0f3a0a2::wD,c9::d0::b0::0xf0fc5054f0fc5054::wD,c9::d0::b0::0xf0fc50dcf0fc50dc::wD,c9::d0::b0::0xf0fca0a8f0fca0a8::wD,c9::d0::b0::0xf0fca0ecf0fca0ec::wD,c9::d0::b0::dK::wO,c9::d0::b0::dK::wY,c9::d0::b0::0xf3f05150f3f05150::wD,c9::d0::b0::0xf3f07350f3f07350::wD,c9::d0::b0::0xf3f0a2a0f3f0a2a0::wD,c9::d0::b0::0xf3f0b3a0f3f0b3a0::wD]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6k:LevelN true b3P 5 b4X:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 557 [0xb1df527fa42df541,0xcaf653dfb42df54,0xaa5a570b7b0e5442,0xea0e5a8baa953df,0xcf0b562df303df55,0x23df362df1462df3,0x100972df0cb0015,0xe013130010010010,0x32df31a3b0b7bbb1,0x5b1df330e036300a,0xb1e39f1df33972df,0x2df6cb2bc570b000,0xf7b0e5202001707b,0x3900287b6cf50c2d,0x8bc551c5ad01e203,0x34f4013443040052,0x3900143014104033,0x708c00da2df01c44,0xdf451df08c020101,0x6411e01494434881,0xb611633130225c22,0x5211041141428c3b,0x3037f40055340062,0xdf403df5b17e4393,0xf981df1c22df12b2,0x262dfa81df8503d,0x3303440e05b61c0b,0x31c033cb511551e4,0x344933ad1e31c31c,0x600f0e3223df360e,0x3df39c7c2dff91df,0x33b81dfb30df0332,0x2df1c3423df1e344,0x9c08a2df39331cc7,0x993ad009cd72dfad,0x19b1f23df1e41033,0xe411341e10e539b5,0xf4a5ac53af1e0331,0x90e39335ac46782d,0xb5990e393353cb59,0xb40b4c43b0e453c,0x393f0ac282df40b4,0x70bc2df5ac0108c1,0x134143cbaccc2df3,0x8c03393f2e030401,0xf3b651df082df330,0x82df3330df53032d,0x2751df2022052051,0xf5531c55318338cf,0x2df823df8082df00,0x23df4573ffa2df1d,0x1a23df4c4c440b69,0xdfac23dfc3fc81df,0x3a1e3f23dfd8fd23,0xf62f233df3133df2,0xdf633df533df433d,0x3df733dfea2df0d2,0x33ad3cb3374c483,0x13b10b851df482df,0xf39b314040b3b1e4,0xa132d]) b3Q b3X b3Y rfl (by decide+kernel)
def b4Y:=[c9::d0::a3H,c9::d0::b0::hP::wF,c9::d0::b0::uL::wD,c9::d0::b0::0xf500f5f0f500f5f0::wH,c9::d0::b0::0xf531f500f531f500::wD,c9::d0::b0::0xf555c444f555c444::wD,c9::d0::b0::0xf555f444f555f444::wD,c9::d0::b0::0xf5a0f5f0f5a0f5f0::wD,c9::d0::b0::W6,c9::d0::b0::jG::wF,c9::d0::b0::0xf5f0d5c0f5f0d5c0::wD,c9::d0::b0::0xf5f0f5a0f5f0f5a0::wD,c9::d0::b0::bK::wP,c9::d0::b0::hQ::wM,c9::d0::b0::0xf5f5f5a0f5f5f5a0::wD,[c9,d0,b0,cA,fI,b6],c9::d0::b0::0xfcf05450fcf05450::wD,c9::d0::b0::0xfcf0a8a0fcf0a8a0::wD,c9::d0::b0::lI::wF,c9::d0::b0::lI::wH,c9::d0::b0::0xfcfc5c5cfcfc5c5c::wD,[c9,d0,b0,aU,b6,jQ],c9::d0::b0::aU::xA,[c9,d0,b0,aU,g7,l6],[c9,d0,b0,aU,g7,jQ],[c9,d0,b0,h2,lK,b6],[c9,d0,b0,h2,lL,b6],c9::d0::b0::h2::yD,c9::d0::b0::h2::xA,[c9,d0,b0,0xff000ff0ff000ff0,b6],c9::d0::b0::lK::wD,c9::d0::b0::lK::wH,[c9,d0,b0,lK,b6],c9::d0::b0::lL::wD,c9::d0::b0::lL::wH,[c9,d0,b0,lL,b6],[c9,d0,b0,f1,jI,b6],[c9,d0,b0,f1,jN,d2],c9::d0::b0::f1::xX,c9::d0::b0::f1::wQ,c9::d0::b0::f1::wW,[c9,d0,b0,f1,b6,mA],c9::d0::b0::f1::xA,c9::d0::I7,c9::d0::b0::cB::wE,c9::d0::b0::eP::yC,c9::d0::b0::uX::wH,[c9,d0,b0,uX,b6],c9::d0::b0::dB::wQ,c9::d0::b0::jI::wD,[c9,d0,b0,jI,b6],c9::d0::U3,c9::d0::b0::dV::wE,[c9,d0,b0,c8,bT,i6],[c9,d0,b0,c8,g8,i6],[c9,d0,b0,c8,dW,g7],[c9,d0,b0,c8,dW,i6],[c9,d0,b0,c8,0xff33ff02ff33ff02,g7],[c9,d0,b0,c8,0xff50af00ff50af00,b6],[c9,d0,b0,c8,vJ,i6],[c9,d0,b0,c8,aH,hY],[c9,d0,b0,c8,0xff550c04ff550c04,b6],[c9,d0,b0,c8,dX,g7],[c9,d0,b0,c8,dX,i6],[c9,d0,b0,c8,lU,g7],[c9,d0,b0,c8,vP,g7],[c9,d0,b0,c8,0xffce0a0affce0a0a,b6],c9::d0::b0::I8,[c9,d0,b0,c8,eQ,d2],c9::d0::b0::P8,[c9,d0,b0,c8,vS,b6],[c9,d0,b0,c8,eR,i6],[c9,d0,b0,c8,b6,0xffff0caeffff0cae],c9::d0::b0::U4,c9::d0::a3U,[c9,d0,b0,c8,b6,0xffff5054ffff5054],[c9,d0,b0,c8,b6,0xffff50dcffff50dc],[c9,d0,b0,c8,b6,0xffff5150ffff5150],[c9,d0,b0,c8,b6,0xffff5450ffff5450],c9::d0::b0::U6,[c9,d0,b0,c8,b6,0xffff5c5cffff5c5c],[c9,d0,b0,c8,b6,0xffff5f50ffff5f50],[c9,d0,b0,c8,b6,0xffff7350ffff7350],[c9,d0,b0,c8,b6,0xffffa0ecffffa0ec],[c9,d0,b0,c8,b6,0xffffafa0ffffafa0],[c9,d0,b0,c8,b6,0xffffb3a0ffffb3a0],[c9,d0,b0,c8,b6,0xffffc0eaffffc0ea],[c9,d0,b0,c8,b6,pQ],c9::d0::a3W,[c9,d0,b0,c8,b6,0xfffff5a0fffff5a0],[c9,d0,b0,c8,b6,0xfffffa50fffffa50],[c9,d0,b0,c8,cO,t9],[c9,d0,b0,c8,cO,k1],[c9,d0,b0,c8,cO,i6],[c9,d0,b0,c8,bN,i6],[c9,d0,b0,c8,gP,k1],[c9,d0,b0,c8,g7,i6],[c9,d0,b0,c8,g7,eU],[c9,d0,b0,c8,g7,dO],[c9,d0,b0,c8,g7,cR],[c9,d0,b0,c8,t9,i6],[c9,d0,b0,c8,t9,n8],c9::d0::a1C,[c9,d0,b0,c8,p4,hX],[c9,d0,b0,c8,p4,i6],[c9,d0,b0,c8,p4,n8],[c9,d0,b0,c8,lY,d2],[c9,d0,b0,c8,vW,d2],[c9,d0,b0,c8,lZ,u5],[c9,d0,b0,c8,dC,i6],[c9,d0,b0,c8,k1,i6],[c9,d0,b0,c8,k1,n8],[c9,d0,b0,c8,cP,n8],[c9,d0,b0,c8,i6,u5],[c9,d0,b0,c8,i6,w2],[c9,d0,b0,c8,i6,pN],[c9,d0,b0,c8,i6,gR],b2T,[c9,d0,b0,c8,u5,n8],[c9,d0,b0,c8,vX,i3],[c9,d0,b0,c8,cQ,n8],[c9,d0,b0,bT,i6],c9::d0::b0::oY::wR,c9::d0::b0::g8::yM,c9::d0::b0::g8::xB,c9::d0::b0::g8::xH,c9::d0::b0::g8::wR,c9::d0::b0::g8::zT,[c9,d0,b0,g8,g7],c9::d0::b0::g8::xA,[c9,d0,b0,g8,i6],[c9,d0,b0,0xffa00f00ffa00f00,b6],[c9,d0,b0,bL,b6],c9::a9T,[c9,d0,b0,0xffa0afa0ffa0afa0,b6],c9::d0::b0::k4::xH,c9::d0::b0::k4::wR,[c9,d0,b0,k4,b6,cP],[c9,d0,b0,k4,b6,cQ],c9::d0::eN::B9,c9::d0::y5::A7,c9::d0::L0,c9::tI::A5,c9::0xccccceeeccccceee::a1i,c9::cY::a0P,c9::cY::A5,c9::cY::a2d,c9::cY::A4,c9::cY::b0::eP::wD,c9::cY::R9,c9::cY::E1,c9::0xccccdcfcccccdcfc::a0V,c9::tJ::A5,c9::0xcccceceeccccecee::a0E,c9::0xccccecfcccccecfc::a0z,c9::q2::a1U,c9::q2::a1F,c9::q2::a3q,c9::q2::A5,c9::q2::b0::aR::wI,c9::q2::b0::aR::wJ,c9::q2::A4,c9::q2::a1G,c9::q2::b0::L4,c9::q2::a0E,c9::q2::Z0,c9::q2::a0z,c9::q2::a1i,c9::q2::aQ::A2,c9::0xccccf4f4ccccf4f4::zU,c9::j8::a2o,c9::j8::a19,c9::j8::b0::h2::wO,a5K,c9::j8::b0::h2::xF,c9::j8::a0Y,c9::j8::b0::h2::wJ,[c9,j8,b0,uV,b6],[c9,j8,b0,oX,b6],c9::j8::A4,c9::j8::R9,c9::j8::a2z,c9::j8::a31,c9::j8::a0C,c9::j8::a0E,c9::j8::a0z,c9::j8::a0V,c9::j8::B4,c9::j8::a0u,c9::j8::E1,c9::j8::a0Z,c9::j8::H3,c9::0xccee0c0eccee0c0e::zU,c9::0xccee0caeccee0cae::zU,c9::bF::Z0,c9::dR::Z0,c9::fD::Z8,c9::fD::a0u,c9::bS::K0,c9::e9::tO::A8,c9::e9::u7::wD,c9::e9::L2,c9::e9::M6,c9::e9::a0N,c9::e9::d3::oP::wD,c9::e9::d3::W6,c9::e9::d3::D5,c9::e9::d3::wN,[c9,e9,d3,uU,b6],c9::e9::U2,c9::e9::d3::C8,c9::e9::d3::D0,[c9,e9,d3,c8,b6,eS],[c9,e9,d3,c8,b6,hY],c9::e9::a4u,c9::e9::d3::D1,c9::e9::d3::B9,c9::e9::d3::E5,[c9,e9,d3,c8,b6,vZ],c9::e9::d3::G9,c9::e9::T2,[c9,e9,d3,c8,hY],c9::e9::d3::G0,c9::e9::d3::L0,c9::e9::d3::l8::wL,c9::e9::a2k,c9::e9::Z3,c9::e9::D9,c9::e9::H0,c9::e9::B2,c9::s0::Y0,c9::s0::zU,c9::a6Q,c9::0xe0e0eee0e0e0eee0::Y0,c9::0xe4e0e4e0e4e0e4e0::Y0,c9::tP::a0W,c9::u7::a1y,c9::u7::a09,[c9,u7,b0,c8,0xffe4ffe4ffe4ffe4,b6],c9::u7::Z3,c9::u7::a3W,c9::u7::Y4,a9z,c9::0xecec0c0cecec0c0c::zU,c9::tQ::Y0,c9::0xececacacececacac::zU,c9::l5::A5,c9::l5::A4,c9::l5::a0E,[c9,l5,b0,c8,b6,cP],c9::l5::a0z,[c9,l5,b0,c8,b6,cQ],c9::0xee000e00ee000e00::a0n,c9::eL::a0n,c9::jD::Z0,c9::l7::a0G]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6l:LevelN true b3P 5 b4Y:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 775 [0x3df5bc1452252112,0x319b27c33df74cb3,0x2df7bd33df1c8ad2,0x633631c8482df648,0x337b8043df33e8f,0xb64143df3342331,0x3b2df7bcf54c40b4,0xdcf543dfccf343df,0xaa77aa843df3ba7b,0x1a43df335943df,0x2df1c9a2df40b0e4,0x78382dfb43df1c0b,0x2d2df5822d2df045,0xfc43df2611daf882,0x4042d43df7252d,0x22569e43df9b1216,0xb02429b202121144,0xf2a51df20f43df09,0x1df8b51df209053d,0x81227bd91df803b6,0x253df11212ecf1e2,0xdf4553df22353df0,0x2412753df4022653,0xe39b3563ebf39b44,0xe374e38a853df882,0x8aa953df3ba37bb0,0x5afbfa53dfaa1e78,0x2df9b36d2df391e3,0x29d2df28d2df227d,0x6f9393dbf6cf53df,0xb1371e3ac99d2e95,0xb3b1e413b13cb33c,0x2150b33a330b2e40,0xb1ea0ba447b23a33,0xfcb311235352df59,0xdcbb3cb331cf732d,0xb3b0b4433440a1df,0xdc33cb932df44dc0,0xfc51dfdc00330b35,0xf3b44d81dfdc063d,0x33532dfcb5882d,0x63df20b39c630011,0x34430e04e81df81,0x55d6b43760df4330,0xdf330034e2df0104,0x15e2df130491f492,0x31337a2dfcb3101e,0xf1439b00e13300e1,0x4a0110e303116e2d,0x46436b6ca2df45cf,0x33bbbb364055d6b4,0xbbbb3bbbb53cb56b,0x5cfbbbb53cb56b33,0xf82df46b4c43b1e4,0x8c139cf04c45d45d,0xbae2df55d91f194f,0x389fcbbe2df347fc,0x41434f1c90df4134,0x30157f1399f1434f,0xf1a4f34d3f1a9f1,0x39cf1e03a0fd0f3a,0xdfd82df39f8c3300,0x4330034430e04d51,0x7d1df3032df960df,0x5e82df330df503f3,0xd6b8d567f38d1df3,0x1e0114b2dffe2df8,0x400a22df15b0f2df,0x1e10e944111f2df1,0x4112f2df1b8f006b,0xfcb5b2dfcb892df4,0x2df6b5e152f1322d,0x9b9b00c00561df09,0xf992df3e13f2df14,0xf492df1792df422d,0xc65140e0ac1922d,0x2df00c04fa3f41e0,0x14f4414f0df06ba9,0x2f81df6b405f0df,0xef2df2005140051,0x3df0030322ff2df2,0x1103492df0321210,0xe1300433203df44,0x3a6b3393303393e0,0x3dfaa40ba0baa44,0x803df20b029acf36,0x4303cb5a03df1cb2,1]) b3Q b3X b3Y rfl (by decide+kernel)
def b4p:=[c9::l7::a08,c9::l7::d3::N9,c9::l7::d3::V2,c9::l7::d3::I3,c9::l7::d3::Q5,c9::l7::a2D,c9::l7::a0y,c9::kW::Y0,c9::kW::zU,c9::dS::Y0,c9::dS::a08,c9::oH::zU,c9::oH::a0M,c9::kX::Y0,c9::i8::a0G,c9::i8::a1D,c9::a80,c9::i8::a1H,c9::i8::a0P,c9::i8::A5,c9::i8::a0p,c9::i8::Y9,[c9,i8,b0,c8,0xffeeff0effeeff0e,b6],c9::i8::a0f,a46,c9::i8::a2k,c9::a81,c9::i8::Y8,c9::i8::Y4,c9::a1R,c9::i8::zY,c9::i8::B5,c9::tS::Y0,c9::tT::Y0,c9::s7::a0y,c9::s7::a3o,c9::s7::Z3,c9::s7::Y8,c9::0xeeeea0a0eeeea0a0::Y0,c9::tU::Y0,c9::r0::A5,c9::r0::a0p,c9::r0::Y4,c9::a2A,c9::aP::a1F,c9::aP::A5,c9::aP::A4,c9::tV::a0E,c9::hM::A5,c9::tW::Y0,c9::d3::oI::zU,c9::d3::a1s,c9::d3::a1U,c9::a7t,c9::d3::i0::A2,c9::d3::aC::A2,c9::d3::b0::dK::wD,c9::d3::b0::T8,c9::d3::b0::oS::wD,c9::d3::b0::W6,c9::d3::b0::jG::wD,c9::d3::b0::R4,c9::d3::b0::uS::wD,c9::d3::b0::0xfefe5050fefe5050::wD,c9::d3::b0::aU::xB,c9::d3::L8,c9::d3::b0::dM::xI,c9::d3::a2o,c9::a83,[c9,d3,b0,c8,gL,b6],[c9,d3,b0,c8,0xff11f010ff11f010,b6],[c9,d3,b0,c8,pE,b6],[c9,d3,b0,c8,pF,b6],[c9,d3,b0,c8,vR,b6],c9::d3::a31,c9::a8P,c9::d3::a3T,c9::d3::b0::U4,[c9,d3,b0,c8,b6,lY],c9::d3::a3U,[c9,d3,b0,c8,b6,gQ],b2U,c9::a9O,[c9,d3,b0,c8,b6,pQ],c9::d3::a3W,[c9,d3,b0,c8,b6,0xfffff010fffff010],[c9,d3,b0,c8,b6,pR],[c9,d3,b0,c8,b6,pS],[c9,d3,b0,c8,g7,i4],[c9,d3,b0,c8,g7,jS],c9::a9q,c9::a9Z,c9::d3::a2N,c9::a84,c9::d3::b0::g8::wL,c9::d3::b0::k4::wL,c9::d3::a1K,c9::a90,c9::d3::b0::L0,c9::d3::b0::l8::wL,c9::d3::L0,c9::d3::l8::wL,c9::eM::a0P,c9::eM::A5,a9A,[c9,i5,b0,f1,bV,d2],[c9,i0,b0,f1,bV,b6],[c9,i0,b0,c8,bV,b6],c9::b0::lE::zV,a9m,c9::b0::oR::wD,[c9,b0,t2,c8,vO,b6],c9::b0::t2::aV::wO,c9::b0::fH::E6,[c9,b0,u8,c8,lR,b6],c9::b0::u8::aW::wE,c9::b0::f1::vG::wE,c9::b0::c8::jJ::wE,c9::b0::c8::vG::wE,c9::b0::c8::aV::xK,[c9,b0,c8,vH,b6],c9::b0::c8::r2::yG,[c9,b0,c8,pI,b6],c9::b0::jJ::wI,c9::b0::t8::dN::wI,c9::b0::bV::H4,c9::b0::bV::E6,s2::d0::a19,s2::a8b,s2::a50,s2::a04,s2::a8c,s2::a0G,w0::a43,w0::a4R,w0::a4I,w0::a4X,kT::Y5,t6::a2n,t6::a41,fP::X9,nT::a4y,dH::a41,dI::a42,dI::a4y,r4::a50,fQ::a4y,z5::a4A,sU::a4y,bR::a43,bR::a4R,bR::a4I,bR::a4X,bR::a91,tC::a4y,q7::a5Z,q7::a73,cI::a5p,d0::e9::Y5,d0::e9::a06,d0::a4o,d0::a2w,d0::a6Q,d0::dJ::X9,d0::a9C,d0::gF::a0d,d0::dS::a0H,d0::d3::l1::zW,d0::a7t,d0::a7F,d0::a9Z,d0::bJ::Y5,d0::oK::Y5,d0::aK::Y5,d0::0xf0a0f5a0f0a0f5a0::X9,[d0,i5,b0,f1,t8,d2],d0::l1::a1I,d0::i0::b0::f1::xG,d0::b0::dK::F9,d0::b0::uM::zV,d0::b0::oU::zV,d0::b0::dL::E6,d0::b0::l0::D6,d0::b0::f1::vI::wE,d0::b0::f1::R6,d0::b0::f1::H9,d0::b0::f1::0xffaaaa00ffaaaa00::wE,d0::b0::c8::vI::wE,d0::b0::c8::aH::zS,d0::b0::c8::0xff55fa50ff55fa50::wE,d0::b0::c8::j2::xA,d0::b0::bL::xG,a9T,d0::b0::k4::O7,d0::b0::t8::H4,d0::b0::j2::H4,bF::a5C,bF::Y5,iZ::a5r,tM::a5s,bS::a5r,bS::a8a,bS::a4A,e9::d3::o6::zV,e9::a82,e9::a4Z,e9::a90,e9::d3::a06,e9::d3::A3,e9::d3::G0,s0::a4A,a6Q,dJ::a4A,u7::a4A,a9C,l5::a5P,l5::Y5,l5::a0J,0xee004400ee004400::a5s,l7::d3::o6::zW,l7::d3::i0::zW,l7::a8V,l7::a0S,a80,a81,s7::a53,s7::a5Z,s7::a8d,s7::a5l,s7::d3::a3o,s7::a92,s7::Y6,s7::X9,s1::a5S,s1::a0N,r0::X9,aP::Y5,d3::o6::a2q,d3::cL::X9,d3::jE::X9,d3::gG::X9,d3::a71,d3::a72,d3::i5::a2i,d3::a1s,d3::i5::a3B,d3::a93,d3::l1::a1o,d3::l1::X9,d3::l1::zW,d3::i0::a2d,a7t,d3::i0::Y5,b18,d3::i0::a1v,d3::i0::a1g]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5Q:LevelN true b3P 5 b4p:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 1166 [0x4cb1df05ab1df120,0x8f12eb1df12db1df,0xdf342a12df06bf35,0x43b03df403fc02c1,0xdf203c1df2c03df0,0x400e51df4c1dfc03,0x1dfe03dfd03df0e1,0x13df130013df035c,0x13df8bf327bf36b2,0x1cb613df9c1df354,0xe3813df4d1e383f,0x952df3bb3383f7bf,0xdf313cb5cb1cb3cb,0xf113cb2e13003162,0x61dfe92df0e1b13d,0xf92dfff1df311346,0x13df702df31091df,0xf8bf0e1652df1e30,0xa2df002df336a2d,0xdf3a52df0e3191df,0x1e3cb9c1df0e3c13,0x2dfcbcb552dfcb6c,0xdfb12dfcb0e09f6a,0x4211cb6c33cbd92,0x5f02bc1df42ac1df,0xe363cc1df0e021f,0x336dc1df33223df6,0x34343752df3af1df,0x23dfb52df0e31c30,0x7bb33733ec1df334,0xe3523dfaa1e7443,0x3dffc1df3abb33bb,0x14144a2a0d1df62,0xf2b33df255d16b44,0xa3cad33df4211d1d,0xad33dfaa6ba00fa5,0x33df7b2ea6bd82df,0xf356be92df092dfe,0xf66f17b6363e8f98,0xdf4202066b463d1d,0xd43df023c43df4d1,0x3192df412852df3b,0x12292df153ecf160,0x45602392df1453df,0x2492df0e124f0242,0xe26b3b8f27b2321,0x1df35ba5a635a344,0x35ba2df35b5b9f7d,0xb8b536b577f8d1df,0x9d9d6cdbf36b56b6,0xce0f1e6ccd6c36c3,0xd6c9d6c20f11f0e6,0xc6b6c3e8b6c5b339,0x3cb1338b8b20f6b6,0x401103cbbb33bbbb,0x63b2df263df4c0e1,0x11291df6165ea2df,0x33433363df114433,0x1df440fa2df3b440,0x145b611544564023,0x16617c5b1e161456,0x65a5b11463df141e,0x272dfaa65b5b6656,0x8ea2df6f0df863df,0x2df7f0df3b53b2df,0xdf1a1df33bb3653b,0x6b2df353b4432063,0xe400b04400431e0,0xb2df8f0df4c1e43c,0x1e4014e4a48b4d,0x163df10012434433,0xdf56a2603491df8,0x2df40baf23df12bf,0x40b3b41cf0df4cad,0x2dfec2df0e40b40b,0x1e944c43b29f4cf1,0x270df93933b9ed3b,0xf71442333b7cf3b9,0x43000e142102df0d,0xb780bc2df0093f04,0xf3a74c24d2df0b70,0x3b2ab0d2df67263d,0xf6770b80e31d2df3,0x770b70bc31df563d,0x866aa763dfa3baa8,0x3b631df663df1e78,0xa0e7a788ef0df73b,0xdf863df374d2df8,0xdf4af0e780d2dfff,0x63c4bd2df32164d2,0xa0e70bbd2df90f76,0xf9babfc9fbb7f1df,0xf1dfdd2df1fc822d,0xdf368f31722df3b2,0xc3b063b0ed2df8a0,0x1fd2df3b4f68f213,0x2f1df131c4f7f1df,0xcd53df7e2df31d9f,0xfb5f4fd2df71f4c3,0x1df47e2df5af4cd4,0x33da0df9bf33bbfe,0x3b87f841df18e2df,0x6f4c88fee2df4b5f,0xe4741df44ed2df9,0xbf44c43b1e497f4c,0x36c33bbb1f1df3b9,0x3ba7f6c0e3bc0f6c,0x2dfde2df0e3bed0e,0xfd13c3b1333b3bce,0x4f2dfed1df1e2df0,0x41e2df4401df0f0f,0xfcd2df122df9f2df,0xf6afaf2df5f2dfa6,0x6f2df44701df601d,0xf1bb114f04f591df,0xfd110e4ffd1df81,0xfff2df0e1df4e2df,0x6fef2df44e2df0f4,0x122691df003df33b,0xbf31df0b40b3b5b,0x9aa0b3b801df4c0b,0x3b903dfa9333b93b,0x4c3be12df3315b22,0xd12df44c912df4c4,0xdfc03df2e1343b44,0x3df115e2df31c12,0x13dfcccc1f03df1a,0x791df313df102df1,0x1109f09f1b13df11,0xbaf1202df513df13,0x13df31891df913df,0xf3131abf033df11e,0xf30e133225b1dd2d,0x1f5f44141a116e2d,0xf011225bb3fa131e,0xa4644fd2df442e1d,0x4645e1df3e1df0e4,0x460400433001e44c,0x1df7441df0b43446,0x3df812df3ba0e7e0,0xc923df346f1df182,0xc8b5b13216b305f3,0xf4c01f4c941df2e4,0x8ba23df78f8b8b42,0xf3141a133df9b1e0,0xdf35f1df3c3f302d,0xf402df3a311227e1,0x3b3bb41df3bfc23d,0xf3f1dffd2df833df,0xdf263df8e1df7e2d,0xdfaccf3bbcf44a41,0x1df733dfd41df633,0x2f3214111dfa4c01,0x33df533df3902df6,55]) b3Q b3X b3Y rfl (by decide+kernel)
def b4q:=[d3::oL::X9,d3::oN::X9,d3::aC::X9,d3::lB::X9,d3::b0::hO::zV,d3::b0::jF::zV,d3::b0::aQ::zV,d3::b0::fF::zV,d3::b0::gI::zV,d3::b0::oQ::zV,d3::b0::dK::zV,d3::b0::dT::zV,d3::b0::cM::zV,d3::a94,d3::b0::y5::zV,d3::b0::hQ::zV,d3::b0::cA::zV,d3::b0::l0::A7,d3::b0::l0::B9,a83,d3::b0::f1::H4,d3::b0::f1::E6,d3::b0::f1::W7,a4Z,d3::b0::f1::F7,d3::b0::f1::K6,d3::b0::eP::wE,d3::b0::fS::wE,d3::a3Z,d3::b0::c8::lP::wE,d3::b0::c8::gL::wE,d3::a74,a8P,d3::a3T,d3::b0::c8::bM::wE,d3::b0::c8::H4,d3::b0::c8::b6::xA,d3::b0::c8::b6::xM,d3::b0::c8::b6::zS,[d3,b0,c8,b6,i6,y6],[d3,b0,c8,b6,u5,d2],a9O,[d3,b0,c8,b6,n8,d2],d3::b0::c8::W7,[d3,b0,c8,b6,mA],[d3,b0,c8,b6,d2,y0],a7F,d3::a1E,a9q,a9Z,d3::a0R,d3::a3G,[d3,b0,c8,u5,d2],d3::b0::hU::wE,d3::b0::bT::wE,a84,d3::a0J,d3::a1K,d3::b0::aW::wE,a90,b0::f1::dN::wE,b0::t8::dN::wI]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5R:LevelN true b3P 5 b4q:=levelStep_fast (nl:=810) (nx:=b3Z) (decHints b3R 483 [0xa3f3313163031331,0x4b11df195f148af0,0x21df1313141428f1,0x148b3c214a21df19,0x2a33df21c11df13,0x428f14d11df195f1,0x3320e3133c33df22,0xbb3c33bb8b661ebb,0xdf863df332a1df3c,0xf031df4c633dff11,0xf431df4c75f3b4bc,0xc1e43c0e4aa3b4bc,0x3df4a43b462f01f4,0x4333e4a4ccf01f73,0x1df4c00443c1e434,0xe4a43b0e4433df61,0x11dfa23df00443c1,0xaf5b14a0e4533df7,0xb430f5b0f1df3b49,0x8baa1e9b23b466f3,0x823df001e3b49b8b,0x23b8b3bbcf8b8b3b,0x21df213bbcf412f2,0x23b3c3b314833df4,0xbbf2343dfbbfbbbb,0xcf441e9b223a43df,0xb33001e3b23b422c,0x9cf3223b543df3b8,0x331100fdc03df63f,0x4bfdcf161dfd33df,0xf19c0e11f2df9122,0x21e40e104011d03d,0xf0e12f2dffe2df12,0x3df011b13df1341d,0x933df1e1cccc1012,0xf761dfe33df602df,0xae2df22b91df743d,0xb0081fe03dfee1df,0xc91df3cbb3c118b8,0xe13f2df0f2df122,0x33104012f5f25b,0xe4221e4202044646,0x1e42244333e4221,0x34e49b0e4602f8b0,0x3b333e3b430e43b3,0x3b3b843df943df0e,0xa53df0ea333e3b33,0xb60e3b223ba953df,0x53df3ba8b6b663b3,0x30e4633001e43ba9,0xb1f1dffe1df0e3b4,0x3b5b0e3be1f8b0e3,0xf0e3baaf8b38b33b,0xf333b3bb53dfc53d,0x3df85f4c443c863d,0xb3b4a2e43b43c426,0x63df3ba668b6b663,0x3b3b9b3b3ba7]) b3Q b3X b3Y rfl (by decide+kernel)
def b4B:L LN:=(((b4P++(b4Q++b4R))++(b4S++(b4T++b4U)))++((b4V++(b4W++b4X))++(b4Y++(b4p++b4q))))
theorem b3T:LevelN true b3P 5 b4B:=LevelN_append (LevelN_append (LevelN_append b6c (LevelN_append b6d b6e)) (LevelN_append b6f (LevelN_append b6g b6h))) (LevelN_append (LevelN_append b6i (LevelN_append b6j b6k)) (LevelN_append b6l (LevelN_append b5Q b5R)))
def b3V:=toC16 b4B
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b3U:2878=b4B.length:=by decide+kernel
def b4Z:=[gS::a4B,gS::b19,gS::a4P,gS::a4J,0xaaa00000aaa::b2a,dY::a5x,dY::a4z,0x2a2a00002a2a::b2b,jU::a4P,jU::b2V,jU::a4J,w4::b1T,w4::b2W,w4::b2X,w4::a5z,w4::dE::Y1,w4::b0W,w4::b1a,w4::b0Y,w4::a4A,0x4c4c00004c4c::b0Z,s4::b2Y,s4::b2c,s4::b2W,s4::b2X,s4::a5z,s4::b1U,s4::b2d,s4::h4::Y7,s4::a4B,s4::a6y,s4::b2e,s4::c9::bA::A9,s4::a4P,s4::a7P,s4::a5L,s4::b2V,s4::a4J,s4::c9::d0::a2d,s4::a4U,[s4,c9,d0,b0,eP,c8,b6],s4::a95,[s4,c9,d0,b0,c8,bT,b6],s4::b1u,s4::b1A,s4::b07,s4::a4x,s4::b0S,s4::a5q,s4::a61,s4::a4E,s4::a7X,s4::a4G,s4::a4z,s4::a5m,s4::a4A,pU::a4x,pU::b1I,0x545400005454::a4x,dZ::b1T,dZ::a5z,dZ::b0W,dZ::b1a,dZ::b0Y,dZ::a4A,pV::a4x,0x5f0000005f00::b0Z,0x707000007070::a4x,0x8c8c00008c8c::b0U,aI::b2Z,aI::b2Y,aI::b2f,aI::b1v,aI::b19,aI::a4P,aI::b2g,aI::b1B,aI::a4J,aI::b1u,aI::b1b,aI::b07,aI::b0X,aI::b0S,aI::a4E,aI::a4G,aI::a5m,pW::b1c,pX::a4x,pX::b1d,pY::b1e,e3::s9::a4O,e3::s9::a5w,e3::s9::a8T,e3::d6::Y0,e3::s5::a4O,[e3,s5,c9,d0,b0,c8,l6],e3::s5::Y0,e3::l4::j3::X8,e3::s8::a4O,e3::s8::a5w,e3::s8::a44,e3::b20,e3::s8::a6t,e3::s8::Y0,e3::qE::a44,e3::eC::a4x,e3::a96,e3::b21,e3::o4::Y0,e3::t3::Y0,e3::a69,e3::i1::a55,e3::b2h,e3::i1::a5j,e3::i1::a4C,e3::i1::a63,e3::f3::a4C,e3::a5z,e3::b2i,e3::a7E,e3::iG::a4x,e3::j3::a6o,e3::j3::a4O,e3::j3::a5w,e3::j3::a3l,e3::j3::a44,e3::b22,e3::j3::a5e,e3::j3::a4Q,e3::j3::Y0,e3::iH::a4x,e3::iH::a44,e3::fL::a4x,e3::a97,e3::g3::a4x,e3::a7B,e3::b23,e3::a5x,e3::g3::Y0,e3::a3i,e3::i9::a4O,e3::i9::a98,e3::i9::a4V,e3::i9::a1N,e3::i9::Y0,e3::eX::a4x,e3::u4::a4B,e3::u4::a5j,e3::u4::a4C,e3::b2d,e3::h4::a4C,e3::cT::a4x,e3::z0::a4x,e3::v2::a4x,e3::kG::Z5,e3::aE::a4O,e3::aE::a5N,e3::b24,e3::t4::a5j,e3::t4::a63,e3::rF::a4x,e3::a99,e3::mT::Z5,e3::e2::a4O,e3::a6r,e3::e2::i7::zU,e3::b2j,e3::b2k,e3::e2::a6t,e3::b25,e3::b26,e3::e2::c9::a0f,e3::b1w,e3::b27,e3::b2l,e3::b1J,e3::e2::a4Q,e3::b0a,e3::e2::Y9,e3::e7::k6::X8,e3::e7::gD::X8,e3::e7::a68,e3::e7::a5H,e3::e7::q7::X8,e3::e7::a0x,e3::e7::d0::a0k,e3::e7::b0b,e3::e7::a4V,e3::e7::a5Q,e3::e7::d0::a1o,e3::e7::a7a,e3::e7::a54,e3::e7::a4Q,e3::e7::a5n,e3::e7::a5c,e3::a4O,e3::b1n,e3::e7::a4T,e3::e7::a4D,e3::a7J,e3::e7::a0k,e3::a76,e3::w7::X8,e3::kK::X8,e3::b28,e3::aT::X8,e3::k6::a5N,e3::k6::a4V,e3::a9H,e3::b2m,e3::b2n,e3::aM::X8,[e3,i7,c9,d0,b0,fG,c8],e3::i7::a63,e3::i7::a0x,e3::i7::a64,[e3,i7,d0,b0,l0,c8],e3::i7::a4L,e3::i7::Y3,e3::i7::a1u,e3::b1K,e3::u6::X8,e3::b2o,e3::bC::X8,e3::b1L,e3::w9::X8,e3::a7T,e3::bQ::A9,e3::e4::a2r,e3::e4::a5Q,e3::e4::a5n,e3::e4::a5c,e3::e4::a4T,e3::e4::a4D,e3::w6::X8,e3::b1M,e3::b1f,e3::b1o,e3::b1C,e3::b1x,e3::c9::p3::Z1,e3::a51,e3::a4P,e3::c9::q7::a3q,e3::c9::q7::a0o,[e3,c9,q7,b0,c8,0xffccff44ffccff44,b6],e3::c9::q7::a0b,e3::c9::q7::a0f,e3::c9::q7::Z3,e3::c9::q7::Z1,e3::c9::q7::Y8,e3::c9::q7::Y4,e3::c9::tG::X8,e3::c9::d0::T9,e3::a5g,e3::b2q]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6m:LevelN true b3P 6 b4Z:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 3263 [0x55fb6df216df50,0x5b5e96df55352442,0x31cad01104d8df55,0x336d8dfab8df3344,0x393dc8df9c35c8df,0xe36633dc9dfbb5e,0xc9df373373c59df8,0xeb040e0924ab786e,0x10106b050505df10,0x16b0e10011e06b8d,0x106050e01020421,0xb0116b1008d00e10,0xf013141924401016,0x1ac8df9c11017d8d,0xd59dfaddc0300661,0xe9dfbb2e3cb16373,0xdf859df3629df33c,0x38e2df3cb3393f59,0x52dfd52df3f52df1,0xfab7933df10fdd04,0xab454284df61433d,0x4df0e3df440b3b10,0x344df4444df2e438,0xf44ed440b4454df4,0x10f72f0b40b1e421,0xe4ff5df11006df14,0xf628df0014411411,0xf1118df908df518d,0x9df7b09df121f4d3,0x9df44e29df72f190,0xf414410bda19dfd1,0xdf3b4404bdf434bd,0xdf14a5bdf3c4447b,0xb0e182f26f0e117b,0x40bddd1e10401e15,0x9df41ed43b446460,0xf072df870cb901fa,0x61645446fc2f372d,0xb7033df3ba33df65,0x4df5860f0b533dfa,0x3df4f44dfab45493,0x4a34df0e452e481e,0xc54df554df4f34df,0x395df6505b45df44,0x40b48765df0965df,0x95df655df43941f3,0x865df0e400440444,0x44a2f443e3f40b94,0x54430e400414b440,0x4b86df46644b96df,0xe394e3168df0e30e,0xe46f78df6188df71,0x743440e14098df90,0x3e8df2e494430e47,0xbc8df9c444c8df34,0xe8df3413e4946644,0x6448e8df5e8df444,0xe42344e8df5e4946,0x3069df6fc9df4490,0xd9dfbb2e3c2f3637,0x9df959df0e366330,0xd9df933c2f339326,0xf451f6474079df61,0x60e42d9df3e40b60,0x79df369df4919df4,0xf0e419f44669df41,0x9df4563d9df40b60,0x3460e44d9df3e4c6,0xe8df544945c69df4,0xf5479df6c69df445,0xf5579dfa85536e8d,0xf6505979df857e8d,0x340040e14044589d,0x6561449466445544,0xf44b2f364544b9df,0x430e45d9df441cad,0x4290e48b9df479df,0xdf4348e8df0e454e,0x1e3448b9df946c69,0xdf0e39e8df1c30e5,0x31c9df93e69dfd69,0x9df4455443401e43,0x445d9df944d9df3d,0xe51e3ae8df0b0e3,0x4cf9df933f9dfdc3,0x544341b440e1401e,0x30e409adf4db6445,0x90e430e421e43443,0xbdf440e11e41cadf,0x457bdf3b44f8f4a2,0xdf56bdf495bdf3c4,0x2f441f44335e427b,0x2442434419f451fa,0x30e534330030e130,0x86766d9df338366,0x43004041e1011883,0x43b442e146644554,0x62df730f2df11411,0x484df74d2f8e5f30,0x74244df4544df4e4,0x18df708dfd28df44,0xf809df819df770b3,0x456f919df339dff3,0x4f3bdf444bdf4411,0xbdf76bdf465bdf3c,0xe456fd2ff3f5e437,0x300401100e4a43b0,0x404f447466445544,0x24429657b9df70e,0x6630e533031e0103,0x1021290910b0300,0x72dfe62df870cb65,0x102e43df2a66fcd4,0x4df924f2760df650,0xb8df01100b65011c,0x3ae8dfbb8df0e36c,0x3936633cc8df9c1e,0xdf54011093366f1e,0xb1e365359df01ce8,0x19df3366337d9dfb,0x53a1e393e69dfa34,0x1069df8553fd8df,0x1489df6505621265,0x2656161f30212650,0xe8df1c30e51e3625,0x93269df169df0e30,0x1e33e8df2e8df6e3,0x5e3931f9dfdc30e5,0xe3cd1e394e3168df,0xb67719df008d9df0,0x13024427b334f24a,0x32230e532330030e,0x83086769d9df3e38,0x100e13a60df24401,0x1332320e14191712,0x1df132e17cf10e3,0xfa33c21df9b3311a,0x7113138b0e13611d,0x10ea1aa2a2717653,0xe1a3e1a113a8b32e,0xdf2f43df12380df0,0x2053df19e7f32c0,0xf17192e0df23e0df,0x9e0df052ecf2730d,0x2253df2114e0df2,0xdf410af29b1af25b,0xf143df00353dfb60,0x5b9b22d276f1be0d,0xe139b011df31a141,0xecf23e1421df19b0,0xf29e0dfccf55b52,0x2d14227fbecf0118,0x55690091100a1e10,0x14177990e1a1e146,0xaf2db55b52db2171,0x9f9b5b18e0df29b1,0x5b9b271f286f96f2,0xf31a196f270df9b1,0xaaf19b0e139b111d,0x24e1a070dfe2f4e1,0xe39b1133b39b3323,0xba0e39b3138b19b0,0x1363736134e12e38,0x6ab11313731e11e3,0x784dfbb7b798657b,0x61884df15b112561,0x119a711215b1125b,0x75775a7454f12577,0xb734df47b0e57b47,0x744d34df7b644df7,0x81f0e7b91f9b7b1e,0xfa40b7744f447447,0x34df7b40b4774739,0xb44a6f0e4a47547e,0xb884df0e1c0f3e47,0xf402c4df71271277,0xeb1dd0df91d4f87,0xebeb31d6f1ce0df0,0x3eb730df44ebeb00,0x30dffd2eeb0e1eb3,0x2af0fb23c4df2997,0xf2fc024c4df2eb12,0x105c4df34eb2fb55,0xdf2c6f1a71fd23f6,0x13141180dffb2280,0x1a1f32e1a9b9ba0e,0xdf00102fb2119c0e,0x3c4df2eb122fbeb4,0xaffb4df0c4df0fb2,0xfb4fb3c4df0eb122,0x4dffb30eb280df22,0x65533000e30033dc,0x33a1e31f0df3fb44,0xeb0102b25df2944,0xf03eb122fb9e4df0,0xeb1e10110eb5d4d,0xe131eb17f1485580,0x60df0e1419b9beb1,0x105df02c25df211b,0x2fb55f2605df00eb,0xf03f2f07febd1feb,0x5df1eb110eb6d4d,0x6f69feb146b556b2,0x4f9b9beb1eb13ebb,0x21186f0e137f1417,0xfeb1f80dfb1f294f,0x31f2f290dfeb490d,0xc1f32e1a9b9ba0e1,0xf9b9b84f11e2f1e1,0x1e6feb49feb1e159,0x7f127f9b9beb179f,0xdf9b9b64f1c1f113,0xf08e1070df5e1590,0xb65045df0053ed0d,0xbb001df1fb11a07b,0x7330e7a72ea799fa,0xa745dfaa2a27733a,0x39ba801df11a3c2e,0xb59f57f1af11df13,0x2155df2bbaa3a3ab,0x9f123aff45df0010,0x2f1ffbc7f1595dfa,0xdf24f0df1c95df11,0xb2400a5df11fb6e0,0xa65df021271140,0x4f03f2fb121465df,0x565df20a5dfd0fa,0x2c0fd0f467f40b24,0xdf061f01025a5df,0x26a5df2b9f1125f,0x27f0df85c85df005,0xdfc95df11077fe0f,0x31e13112fb1210a5,0xf0e370e33e14161e,0x7915f31e0df21f5d,0x9b78f0df0552f5df,0x1011901124140e14,0x5303363a31221241,0xb33a4430030035ec,0xe149442e3da0dfb,0x70e35e1413300310,0x2316df213110b313,0xf1f0f422d16df203,0xdf12121135b223a7,0xb311f4f130f12c26,0x2144115b105f2215,0x202d56df00d6df11,0x1f0f2a7f7afd66df,0x58bf0f21876df202,0x62121215b9b62126,0x9b886df202658b11,0xf2f4f1141e4f25b,0xdf0130f211021213,0x205f1b86df202e56,0x3f25b16242651e1f,0x6df20212120e1751,0xfb7af3221262520b,0xe1b7f32e1a9b9ba3,0xb6df2416df2115b0,0x3a5ba1a5b42a2626,0xb313f7f370b11223,0x321e1b27df39b37e,0x422c27df20b27df2,0x7df1135b2219f0df,0x13fb1fb11302e1b2,0x8f737137dfce0df,0x3a3a743377c27df3,0x1142202232a31171,0xe140b247df113722,0xdf31181fd7fa4f31,0x4277f36f0df313f0,0x2e414722114230e2,0x137df223b27df232,0xf2321139b22110b2,0x5f113426b220337d,0xf31375f1a39b3225,0x371137220e14e207,0x11247df230e23211,0xe14f0f1201e13722,0x1f0f1455005c0df3,0x1176f1131177220e,0xfb11a428c0df7657,0x2257df2a26c0df71,0x31af11a4225457df,0xdf1a9af1223a01f,0x1a8c0df29fa74f7c,0x74e4f70f05712141,0x9c0df0e5ac0df7,0x87df113722114455,0xf142887df2449294,0xf1212987df124205,0xc0df2215b311af0d,0x4dc0df313a87df1c,0x7df222e4230e2421,0x1e1290e2124131c8,0xbd0df44d0f422173,0x1949dc0dfcc0df11,0x12241e177311730e,0xf142d0df3e1430f,0xb11f9f2277330e13,0x200b597df145f115,0xf9cd0df4e1f6d0df,0x21144004d0df5d0d,0x3fad0df245722772,0x557d0df9d0df7741,0x78d0df2211331144,0xf2987df122112212,0x330e12727292a87d,0xe21221bd0df1e277,0x43e300737302fe1b,0xe3eb3e311330e134,0xeb19bdd0df10991,0x79b00a9f3fd12171,0xfd0df217107ed0df,0x30e0df21711b9f39,0x337731132e11e313,0x571131371122132,0xe141e14244fb1af,0x24ebfb55f00bfc27,0x12fb114f1f101e1,0xf010da8df220e141,0x1187f17f9f9901d,0x46776900900fb1e1,0x171e1417799fb2e1,0x30033be8dffb300e,0x1dffb344639c3300,0xd9df144139c1e3e0,0xfad8df2028d8df0c,0xdf20215c0df2411d,0x1265b55c0df21ad8,0xb521162121219b62,0xf25b9bbd8df20265,0x212d0df211419c0d,0xd8df012d0df21021,0x2cc0df1cd8df2029,0xf21624265b14d0df,0xe122121fb1017d0d,0x1141a0e166991aa3,0xc031e1011a0e799,0xf133e14ac5533033,0x1416c0df39b2e3b7,0xe10e31130e1df0df,0x2214fb1100]) b3Q b3T b3U rfl (by decide+kernel)
def b40:=[e3::c9::d0::a1U,e3::c9::d0::a3p,e3::b2r,e3::c9::d0::b0::R8,[e3,c9,d0,b0,lD,c8,b6],e3::b2t,e3::b2u,e3::b29,e3::b2v,e3::c9::d0::a2b,[e3,c9,d0,b0,lJ,c8,b6],e3::c9::d0::a3q,e3::a4J,[e3,c9,d0,b0,aR,h0,b6],[e3,c9,d0,b0,aR,b6,i4],e3::a4U,e3::b00,e3::a5V,e3::a9V,[e3,c9,d0,b0,c8,0xffcc5544ffcc5544,b6],e3::c9::d0::a1G,e3::c9::d0::b0::F4,e3::c9::d0::b0::L4,e3::c9::d0::a3r,e3::b1e,e3::b1c,e3::b1g,e3::b0U,e3::b1d,e3::b2b,e3::b1V,e3::b2a,e3::b0T,e3::b2w,e3::a7x,e3::c9::d0::L3,e3::b3a,e3::c9::d0::a3s,e3::a7I,[e3,c9,d0,b0,c8,l6,i3],e3::a7D,[e3,c9,d0,b0,c8,i3,i4],e3::a4E,e3::a7d,e3::c9::d0::aQ::A2,e3::a6i,e3::c9::q2::a0f,e3::c9::q2::Y8,e3::c9::q2::Y4,e3::a4G,e3::a52,e3::a5a,e3::b1W,e3::b1h,e3::b1N,e3::a7e,e3::a7f,e3::a5m,e3::a5v,e3::a47,e3::b0e,e3::a42,e3::a7g,e3::p3::a4Q,e3::p3::Y0,e3::b0f,e3::q7::a4Q,e3::q7::Y0,e3::q7::Y9,e3::a8m,e3::a7h,e3::a0I,e3::a7i,e3::b0g,e3::d0::a0Q,e3::a5t,e3::d0::a53,e3::d0::a5Z,e3::d0::a8d,e3::d0::a5l,e3::d0::a92,e3::b0h,e3::a6k,e3::a6D,e3::d0::a73,e3::d0::b0::aQ::B0,e3::a8n,e3::d0::b0::l0::B0,[e3,d0,b0,c8,vL,b6],e3::a56,e3::b0i,e3::a0a,e3::q2::Y9,e3::a2Y,e3::a6E,e3::a0w,e3::a0v,e3::a8o,e3::a5s,e3::a0Q,e3::a1z,e3::a53,e3::a5Z,e3::a8d,e3::a5l,e3::a92,e3::d3::a1b,e3::b0j,e3::a6C,e3::Y0,e3::a4A,e3::a5d,e3::a6j,e3::Y6,gT::b1M,gT::a4x,0xaafa0000aafa::a4x,cC::b1o,cC::a4x,0xaf000000af00::b0U,0xafaa0000afaa::a4x,iD::a4B,iD::b1w,iD::a4x,iD::b1g,0xbaba0000baba::a4x,qA::a4x,jV::b1u,jV::a4E,jV::a4G,0xc0f00000c0f0::a4x,s9::b3b,s9::b1T,s9::d6::a8T,s9::b3c,s9::a5z,s9::e7::a5e,s9::b3d,s9::b1X,s9::b1O,s9::b1p,s9::b3e,s9::b0W,s9::sL::a4x,s9::b1y,s9::b1Y,s9::b0k,s9::b0l,s9::b1P,s9::b1Z,s9::b02,s9::b0Y,s9::b1Q,s9::b0U,s9::b0Z,s9::a4E,s9::a4N,s9::a7j,s9::a0t,0xd0d00000d0d0::a4x,y1::a5g,y1::a4x,y1::a5a,y1::a4z,0xeaea0000eaea::a4x,eA::b0Q,eA::b1O,0xeeaa0000eeaa::a4x,i2::s8::Y1,i2::o4::Y1,i2::b1i,i2::b2x,i2::b1U,i2::b3f,i2::a4B,i2::b0R,i2::b1q,i2::b1r,i2::b3g,i2::b0Q,i2::b1p,i2::b1z,i2::p9::a4z,i2::a8p,i2::b05,i2::b0V,i2::a4C,i2::a7j,i2::a0t,i2::b3h,i2::b10,i2::a7K,i2::Y6,jW::b2g,jW::a4E,jW::a4G,0xf0300000f030::a4x,0xf0500000f050::a4x,0xf0a00000f0a0::a4x,d6::s5::a4B,d6::s5::a4P,d6::s5::a4C,[d6,s5,c9,d0,b0,c8,l6],d6::s5::a4G,d6::s5::a4z,d6::l4::Y3,d6::eB::X8,d6::s8::a4J,d6::s8::a4C,d6::s8::a4G,d6::b20,d6::qF::a4G,d6::qG::a4J,d6::a96,d6::gX::a4x,d6::b21,d6::t3::e2::Y7,d6::t3::a2j,d6::t3::c9::j9::A0,d6::t3::a3O,d6::t3::a3Q,d6::t3::a1k,d6::t3::c9::j8::wD,d6::t3::a0q,d6::aZ::a3Q,d6::a69,d6::b2h,d6::i1::a6H,d6::i1::a4C,d6::f3::a4C,d6::a5z,d6::b2i,d6::a7E,d6::j3::a5b,d6::b3i,d6::j3::a4C,d6::j3::a4E,d6::j3::a4G,d6::b22,d6::a97,d6::a7B,d6::b23,d6::a5x,d6::i9::a5b,d6::i9::a4C,d6::i9::a4E,d6::i9::a6f,d6::i9::a4G,d6::b3f,d6::u4::a2j,d6::u4::a9w,d6::u4::a9x,d6::u4::a3O,d6::u4::a4C,d6::u4::a3P,d6::u4::a3Q]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6n:LevelN true b3P 6 b40:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 4333 [0x1df2209d8dfad9df,0xf202019df00529f0,0x125f2011df539d,0xf2020a0192192029,0x90013c0df2a1b39d,0x19df005c92919202,0xbd9df2127af12021,0x7f01f7202219df00,0x529219202900172f,0x135f29bf49df2020,0x900121210b0ad8df,0xdf00cd9df9219202,0x3212411df1202319,0xe36633dd9dfbb1e,0xab363a3419df0e38,0x71e3a1e3611dfbb3,0x711df2256ed9df37,0x811df2256fd9df27,0xaa0e9df0ba4777b2,0x4467a6c09df88a64,0x477ad7f0ea02f4ca,0xaf40b7aa0b0baa74,0xad09dfa4a4a774a8,0x4a44a44b11df4464,0x900fb10114a0e4a4,0x1417799fb2e14559,0x9df220e160e1fb0e,0x1df389df0bd8df1e,0x91920290090172c1,0x2619df002e9df929,0xdf27208fd11df720,0x24240142765f0389,0x3e9df3ec0df210,0x1df0242ab67719df,0x12114013fc0df2f1,0x75f04cd8df4e9df2,0x729af4465e9df929,0x24201920e1024201,0x9866e9df0d0df210,0x19273221df6242,0x12f900b921192029,0xf0fb4e0df0117a94,0xaf0074055e09df24,0xf2e0dffb1421df10,0x9dfaa2e17440e7e7,0x7715faa4e14166f0,0xf42133f42070e141,0x3301124285f41244,0x1821df1300340330,0xf10b09443390f0e3,0xf4af36634367e345,0xf379443371e3a21d,0x38d0dfb21df84b9d,0x2e3ed8df1c30e52e,0x1e3c21df9b373755,0x30e5301e371e37,0x18f9b34465533003,0x9df77337443371e3,0x22dc0df28f22907e,0x9677600a1e1011,0x71e1a19977a2e1a9,0x1e9df252ed9df501,0x7e9df0ac0df29b9b,0x114e9df20b2ad9df,0x252fd9df565d0df2,0x3e19d0df215e9df,0xdc55330031e8df13,0x13113139b0e32e13,0x9006e0df1e100e,0x799e9f2e10b75579,0x90adf12e31e10b17,0xb3b7f12e3145d553,0x3116af1417c0df39,0xf2026b55b0e10e31,0xf29b28c0df9ba8ad,0x37adf046adf65f70,0x12f2133f09adf202,0xdb242db55b6d0df2,0x311ad0df29b285f,0x331365536132e130,0x89113311313a31e1,0x991a61a2e1655698,0x43e3a711a1a1e177,0x332442371130e134,0x60df00fb9e0df077,0xe21af44554cadf7,0xfbbe0df1440e133a,0xfb2af0fcde0df1e7,0xeb30e255f44661e0,0xfb23f331177217f2,0x4661e0aa0aad4ffb,0xdf1e101e11e2114,0xf2e141e79009004f,0x4e1732e141772297,0x33a1e14664dadfaa,0xa7a8f0dfa0e14122,0x3141332323790fa7,0xdfa3318f9b330e1,0x2a23e1821df131da,0x76e13a9b31a141aa,0xdadf20212121e19b,0x411df32212629b2a,0xdf32e1a9b9ba3fb,0xadf29b2115b0e1bf,0x233a5ba142a262bd,0xe137222e12e2112,0xa1f31e12321215e3,0x9b30e131337732e1,0xb2e3bf0df6e199f3,0x2e1df0df1cf0df39,0xf3ff0df9b38e1a1f,0xe1ef0df118a0dfc9,0x23232441e3003304,0x3713113fb901df33,0x24466aa00aa01441,0x1122112233aa2a2a,0x180df134e21211e2,0x101177332e15b1a1,0x677690091100fb1e,0x331e1fb12fb21214,0xf11fb13017114177,0xadf2adadf14af347,0x1fb1303131fb136e,0xb1a61331fb130133,0xf212e2771cf0df1f,0x1414141422126ead,0x470e1df0df311414,0x71137221174e2441,0xc6f31313174e3733,0x33731133130e20e3,0x3a33a7feadfbdadf,0x1e3131314467e3a2,0x27227220e3144122,0x961a4e12233a7117,0xe1a1e14116776988,0x2114117722a33a70,0x3a7114242feadf0e,0x6f9b37de210e4224,0x22e737373735e73d,0x33a9b110b2a2a29b,0xe17373ae1de21122,0x30e1312e31332325,0xf131d9fa3395f9b3,0xb30e1c1f34e1921d,0x15af11e31e157f39,0xf116af1401df39b3,0xfb4f3701df9b31c1,0x1de2ee1601df11c4,0x1aa2a25e1a39b3ce,0x1a7e13a9b31a10ea,0xb212bdf222bdf20e,0xf362bdf1252bdf29,0xe1a9b9ba3b1f511d,0x179ff80df115af32,0xbdf7e21222e15b1a,0xb5ba3f6fb01df372,0x35b3116fc01df1a5,0xe21a5b113d01df1a,0x2bdf35e17373ae1d,0x89f13133c1e32320,0x1a0e384f31c90df3,0x31133a21df221df3,0x1e2323212bdf233a,0x83bdf73bdf263bdf,0xb322290df3194f13,0xf01dfa31375f1a39,0xdf23230e222bdf23,0x21b1f13490df354b,0x12f1a39b3328fa32,0xf342323232bdf213,0xf1a39b3221fb13d1,0x63bdf252bdf21312,0x7f401df3c0e2a2a2,0xdf3270dfa171f1a2,0xaf122a711dfa3d11,0xa0e29b2a811df1a9,0x9b1a9ba9b9b3b2a2,0xb1a9b22a39b3a9b1,0x9b9b42a2629b21a9,0xa39b3a9b19b1a9ba,0x1df9b9b5b1a9b122,0x9bc11df29b29b271,0xb12e9b3b65ff5bdf,0x8b338b8b0ea3a319,0xe17e212218b9b19b,0x72bdf125e1a39b3c,0x23b273bdf254bdf2,0xf312f31333f8e13c,0xb02f8afa1a85f103,0x1d01df91f39f9ba9,0x12f2133ff01df28f,0xe13118b8b5e175f2,0xb319ba9ba1b21df0,0x9b2185f811df9b15,0x9b31b21df5e19af2,0xbdf22a1e1a11e0f3,0xf313e283bdf2e262,0x196f1a137ff2f16a,0x67f443a365f31414,0x7a6f54f44b11dfa,0x200244baf4fb051,0x230030fb0e2231df,0xf131dffbbaf44211,0xe13024424477031d,0xe344255232230030,0xfb00b10fb3344371,0xb44631dffbd31df4,0xfb0e2b31df020020,0xd31df44655620020,0xe31df831dffb44fb,0x1df931df0b0bfbfb,0x96952b9df531dfa3,0x6226200201102002,0xdf03aa0b0b44aa44,0x96df5330321426e6,0x6df000e30e06635c,0x3141df006d96df7e,0x3032200103221120,0x1003303006630e53,0x30141df0069b9df0,0x2202200101221120,0x141e01010065530,0x300322a0e1221120,0x4241dfaa2e146226,0xe3d59df85539ca11,0xe59df0e3dc8df1c2,0xf1030303393f59df,0x9dfdc00551e07d8d,0x31e10244241100f,0x331130030e530110,0xdf102e156bb38368,0x1c536c5853011341,0x4543d43d4e454546,0x1341df750e452e45,0xdf5262b7df214650,0xc52bc728df296541,0x29541df50201296b,0x1961650196500201,0x120120120124712,0x1e140e101a520120,0x4491154491e14114,0x10e011e011001005,0x150e095757010944,0x4011010103810100,0x4104410121010105,0x910100b910831010,0x5731c6c310201210,0xe570e591c4e53883,0x3883572bc668df20,0x10e570e5977bc4e5,0x9001000c4e01100,0x509119575900e140,0x11010c011001010,0x4ac00491e101010c,0xfac5641df593e145,0x41e1024425e1441d,0x4114664455441100,0x33110c031e103043,0x331133f8dfac30e5,0xfcb31130e1941df1,0x102002113133741d,0x6630e533110030e2,0x13443113cb133113,0x5d30e53380adf131,0xa41df131313f0adf,0x3133841dfcb31311,0x1175adf1320421e1,0xf131313db630e533,0x2002113cb1e1b41d,0x655312210030e230,0x1df122002441e344,0x51df1daf551df545,0x51df5451df201297,0x29851df1a51df6,0x122130030a0e2502,0xe0150e13e544a544,0x1491df551bf0e151,0x61e151e15141150e,0x91df551bf2e156b1,0x1dfb51df51150e13,0x20e150e1d51df1c5,0xf1a71dffb122caf1,0x81df022251df12ea,0x43f161df1d81dfb,0x1dffb16550c41df1,0xa0d41df105bb1b7,0xbf1e81dfa81df165,0x12010e2105bbfaf0,0xb2e15161003210e0,0x1df11fb155971dff,0x15114155a61dfb6,0x4a61df1fb220fb1,0x61df1fb021d31df1,0xffb121710e61df4a,0xbf1421baf101c71d,0x1dff61df41f81df1,0x71df5fb10e2002b5,0x71dfb61df1d71df0,0x61df022012271df4,0x1df1091df171df5d,0x231f12371df38fb6,0xf1251e71dffb1652,0x91dfc61df65622b0,0x1005671df771df11,0xfbc81df11001fb0e,0xf5fb0e14eaf271df,0x5150e1fb1fb5591d,0x21f71dffb1106f13,0x2131121121fb1003,0xb44471df41e12211,0x545440e144114113,0x8d0100e100e100e1,0xf371dffbc81df0e1,0x81dfe61df43f681d,0x5581df1e1791df13,0x81df1661df5691df,0x51e1faf552bf0e14,0x1df5e18d2e10c4e1,0xf961df43f181df37,0x1df11f61df55671d,0x81df1e1891df178,0x61df761df5981df5,0x30e152e1881df118,0x261df14bf150f130,0x41003021291df2bf,0xe12211c81df681df,0x38f1422112131120,0x43b4771df4161df4,0xe1781df381df0e1,0xe1545440e14c51df,0x1df3e126e1b41df1,0x1d51df6e1891df79,0xbf3b3b4bf1e13bf1,0x1df561df44b91df0,0xe51df3b44d91dfc9,0xe53e3bb4d8df0110,0x9df70e33d8df1c30,0xd8df5d8df4e373c5,0xb3393ce9dfdc0e36,0x3031e0103024423c,0x4423003006630e13,0x34551e30030e1302,0x3024427337337366,0x36630e21e30030e1,0x6503df0503371e37,0x73069c103033065b,0x53060e91df337378,0x5533430dfdc5605,0xe91df38b65603df1,0x1e315b2df13225e3,0xf0a1df337fa2df37,0x16132e1233271a1d,0x7133113663377331,0xe8f63553df311313,0xf3092df09d42df56,0xf02a1df952dfb52d,0x872dfe8f5003753d,0x5043df103853df01,0xdf502a1df1382df6,0x1dc543df59c03753,0x1c6453df63553df3,0x4491e010109e42df,0xe01006685757601a,0xdf0170e017015bf0,0xf50031553df70753,0x3db5173df153e73d,0x1df7a1df1482dfcb,0xe062e313633cb16a,0x336cb10e3cb13311,0x1e0660e3cb0e3136,0x373664e363e31331,0x303e312e370e3837,0xdfcc3c62df0e371e,0x178a1df7337339a1,0xb393cb0e3cb31313,0xe3131311e31331c,0xb36b360e3283dfcb,0xdf8b3cb31331cb3c,0x633b83dfbb7e39a1,0x11e370e373837736,0x3377336132e11e31,0x1330e13133031366,0xf85b01656a93df7c,0x8ab53f22f6563a3d,0xf7313e44df8771e1,0x778785db1df1e78b,0xe52c1df47b447b55,0xbf77634df48b1df0,0x8f3b1df4c1df2e76,0xdf776bf7341df775,0x47b40bf24df47984,0xf0e79c1df8154df4,0xa1dffc1df48fbb1d,0xf7b7b1df6c1df7be,0x1df7b779b1df3c1d,0x54dfa54dfeb1df1c,0xc1dfe5fdb1df1e79,0xdf2b1dfac1df7bf5,0xf775b1df6b1df4b1,0xc1dfcb1df10fab1d,0xeb1011b1dffa1df1,0xf1d1df18ba4df02c,0xd1df3192df010d1d,0x510161c56c0d1df2,0x2d1df658b4df11dc,0x330334431e010103,0x33030066359c4df5,0x10eb44eb010e0330,0xe80e54d1df81e010,0x13d1df0110071e00,0xf6b51ef4df0e1001,0xf2e1eb44eb110368,0xd1df6bff4df15d1d,0xb05df6b7d1df0e59,0xd1df0011cbcb1300,0x7116a1df0e1b5f18,0xc5f9bf73292df00e,0xc5f7a56577671c57,0xdf58bcbdc50430df,0x202df9bfcb65145,0x1df5b0fd1df7a5df,0xa5df101005b3e0ed,0x5dfaa5df01355df9,0x55df9ea5df090145,0x3e0555df9c0e9013,0xfa5df00e1df1009c,0x1f32dfd72df3b8f0,0x3774e30b5df73783,0x5df790e30e73352f,0x55dfbb1e9455df1b,0x1dfbb33782e78775,237]) b3Q b3T b3U rfl (by decide+kernel)
def b41:=[d6::u4::a3R,d6::u4::a25,d6::h4::a4C,d6::h4::Y7,d6::h4::a8q,d6::h4::a1k,d6::cT::Y7,d6::z0::Y7,d6::y2::Z5,d6::y2::Y7,d6::kG::Z5,d6::w5::Y3,d6::gA::X8,d6::mR::Y7,d6::aE::a4B,d6::aE::a4P,d6::aE::a4C,d6::aE::a4E,d6::aE::a2I,d6::rD::a4E,d6::rE::a4P,d6::gB::a4x,d6::b24,d6::t4::a4C,d6::dE::a4C,d6::a99,d6::mT::Z5,d6::iN::Y1,d6::e2::a5f,d6::e2::a9E,d6::e2::a5b,d6::e2::a3C,d6::b2y,d6::e2::a62,d6::b2j,d6::e2::a4J,d6::e2::a4C,d6::e2::a4E,d6::e2::a4G,d6::e2::a4z,d6::e2::c9::S4,d6::e2::a75,d6::e2::a9D,d6::e2::a2m,d6::e2::a6x,d6::b25,d6::b3j,d6::b26,d6::a4B,d6::b1w,d6::b1j,d6::b27,d6::b1J,d6::a7G,d6::a9B,d6::e2::c9::B5,d6::b0a,d6::z2::a4x,d6::z2::a4G,d6::a7H,d6::mV::Y1,d6::hG::Y1,d6::n9::a4x,d6::a5f,d6::eZ::Y1,d6::a58,d6::e7::a6h,d6::a7J,d6::fA::Y7,d6::b28,d6::k6::a5b,d6::k6::a4P,d6::k6::a4C,d6::k6::a4E,d6::k6::a2I,d6::k6::a4G,d6::b3g,d6::bP::a4x,d6::bP::a4E,d6::cJ::a4x,d6::b2m,d6::b2n,d6::i7::c9::y7::A9,d6::i7::c9::j9::A9,d6::i7::c9::j9::wK,[d6,i7,c9,d0,b0,h2],[d6,i7,c9,d0,b0,h2,c8],d6::a5b,d6::i7::a4C,d6::i7::a3P,d6::i7::a3R,d6::i7::a25,d6::i7::Y3,d6::b1K,d6::bC::Z5,d6::b1L,d6::fO::Z5,d6::nE::Z5,d6::a5y,d6::bQ::Z5,d6::sD::Z5,d6::e4::a6h,d6::a6q,d6::a7k,d6::eI::Y7,d6::q4::Y3,d6::o2::a6h,d6::o2::a4y,d6::o2::Y3,d6::c9::a8H,d6::b1M,d6::b1f,d6::b1o,d6::c9::b0e,d6::c9::bA::A9,d6::c9::r4::A9,d6::b1C,d6::c9::a7g,d6::b1x,d6::a51,d6::c9::iX::A0,d6::a6b,d6::c9::y7::Y3,d6::c9::y7::Z4,d6::c9::y7::Z6,d6::c9::b0f,d6::c9::0xcc00ccc0cc00ccc0::Z4,d6::c9::0xcc00fc00cc00fc00::Z6,d6::c9::0xcc00fcf0cc00fcf0::X8,d6::a8r,d6::c9::cH::Y3,d6::c9::j9::a0g,d6::c9::j9::Y3,d6::c9::j9::Z4,d6::c9::j9::Z6,d6::c9::j9::a0G,d6::c9::j9::Y0,d6::c9::j9::S4,d6::c9::j9::a0P,d6::c9::j9::A5,d6::c9::j9::a0p,d6::c9::j9::Y9,[d6,c9,j9,b0,c8,0xffccff0cffccff0c,b6],d6::c9::j9::a0b,d6::a4P,d6::c9::j9::a0M,d6::c9::a9W,d6::c9::j9::Z1,d6::c9::j9::Y4,d6::c9::j9::zW,d6::a5O,d6::a8G,d6::c9::tE::zU,d6::a5j,d6::c9::nZ::zU,d6::c9::cI::Y3,d6::a7P,d6::c9::0xcccccc0ccccccc0c::zU,d6::c9::d0::a05,d6::c9::d0::j8::zW,d6::c9::d0::a30,d6::c9::d0::T9,d6::c9::d0::oB::wK,d6::a5g,d6::c9::b0g,d6::c9::d0::a0n,d6::b2q,d6::c9::d0::a0G,d6::c9::d0::a1D,d6::c9::b0h,d6::c9::d0::a1H,d6::c9::d0::i5::wN,d6::c9::a2C,d6::c9::d0::i5::xS,d6::a6d,d6::a5L,d6::c9::d0::a2c,d6::c9::d0::P2,d6::a8s,d6::b0m,d6::a7l,[d6,c9,d0,b0,lI,c8,b6],[d6,c9,d0,b0,u8,c8,d2],[d6,c9,d0,b0,u8,g8,b6],[d6,c9,d0,b0,y8,c8,d2],[d6,c9,d0,b0,h2,c8,d2],d6::c9::d0::a2o,d6::c9::d0::a19,[d6,c9,d0,b0,h2,j2,b6],[d6,c9,d0,b0,h2,0xffcccfccffcccfcc,b6],[d6,c9,d0,b0,h2,r2,b6],b3b,[d6,c9,d0,b0,h2,b6,p4],d6::c9::a8b,[d6,c9,d0,b0,h2,b6,l6],[d6,c9,d0,b0,h2,b6,i4],d6::c9::d0::N2,[d6,c9,d0,b0,uV,b6],[d6,c9,d0,b0,oX,b6],d6::c9::d0::a2i,d6::a4U,d6::b00,d6::a5V,d6::a95,[d6,c9,d0,b0,0xff00cf00ff00cf00,b6],[d6,c9,d0,b0,c8,g8,d2],d6::a9V,[d6,c9,d0,b0,c8,jK],d6::c9::d0::a2z,d6::c9::a56,[d6,c9,d0,b0,c8,bU,b6],d6::c9::b0i,[d6,c9,d0,b0,c8,0xffcc0f0cffcc0f0c,b6],[d6,c9,d0,b0,c8,r2,d2],d6::c9::d0::a31,d6::c9::d0::a3r,b08,d6::b1k,d6::b1e,d6::b1c,d6::b1g,d6::b1d,d6::b2z,d6::b1I,d6::b0P,d6::b1V,[d6,c9,d0,b0,c8,cO],d6::a7x,d6::a4M,d6::b3k,[d6,c9,d0,b0,c8,hX],d6::c9::d0::L3,d6::a5q,[d6,c9,d0,b0,c8,eV],d6::a6W,d6::c9::d0::Q5,b1T,[d6,c9,d0,b0,c8,d2,l6],[d6,c9,d0,b0,c8,d2,dO],d6::b3a,d6::c9::d0::a3B,d6::c9::d0::a3s,[d6,c9,d0,b0,c8,d2,cR],d6::a7I,d6::a7D,[d6,c9,d0,b0,uZ,b6],d6::a61,d6::c9::d0::W5,[d6,c9,d0,b0,0xff00ffc0ff00ffc0,b6],b3c,d6::c9::a8c,[d6,c9,d0,b0,g8,b6,l6],d6::c9::d0::U5,[d6,c9,d0,b0,g8,i3],d6::a4N,d6::a7d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6o:LevelN true b3P 6 b41:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 4233 [0x330100332b5df03,0x5df03313e0792df3,0x892df303301314b,0x72df3b8f05b5df5e,0x6e1df9f1dfe32dfe,0x2dffa1df8033e1df,0xdf0e00f1df044030,0xf1df11e073e08ee1,0x3140444e1df32f03,0x85e1df7e1dfaf1df,0x1df755df402df48f,0xe1df1f1df8e1df5f,0x1df00be1dffe1dfa,0xe1df2f1df6e1df6f,0x1df7f1dfabf33779,0xf1df2e1df1e1dfbf,0x5e1df4e1df0a1df8,0x5df61f011b1df63f,0xe8cf1df80010118,0xf0710010110071e0,0xe0ef1df0b2fb85d,0xff1df10010080e57,0x2b5df0301e300770,0x8330b5df733011e0,0x5df90e0311e09338,0xdf091e109a5df9aa,0x1001b5df792e7ea5,0x313202df0e100779,0x310013660e311313,0x7cf112233113111e,0xdf33cc0a2df11731,0x24422b1dfbbf1e1,0x66337733011e0101,0x3014e0130130100,0x3030e0130e060e30,0x50de5df134f5df13,0xf10d02df012df306,0xf306ee5df1135f5d,0x2df3a92df009242d,0x2df1742df98f316,0x6ee5df5537f5df56,0x2df07e52df3262df,0x782cf0e0bb0cb870,0x602df0cb0e787080,0xb0f5df5537f5df57,0xf5df3771c3262dfb,0x2df3063f5dfdc135,0x7f5df5f5df110934,0x5df0702df1031008,0xf802df0e1046508f,0x7835902df0e1ef5d,0x1e0ec03034436633,0x332e00e30331e03,0x10e0110e3010e01,0x30334436e6df030e,0x6633116df016df3,0xdf0031e03300e30e,0x441d6df0616df816,0xf306326df43626df,0x16df3132d6dfb02d,0x22726df0e33d6df5,0xf35b00342f113311,0x26df5be26df44d6d,0x46df306d6df142fa,0x112df306746df63c,0x65b007d6df0a02df,0x3356df3638d6df30,0xf1239d6df512df56,0x1c5531c3ad6df378,0xdf5003bd6df073f6,0x3244203cd6df0356,0x303178f65756df11,0x15b131100332003,0xf65bd76df6ed6df0,0xf5b303912df0b82d,0x2df3b76df356fd6d,0x6df0e3212df303a1,0xdf4e366330e6df61,0x512df7c3e96dfb76,0xe3212df0e3812df3,0x16df1e6dfed1df1,0x6df1035b6b76df53,0x44e6df065536502e,0xf5bb12dfa4436542,0xf030061136505e6d,0x5330124421e06e6d,0x3310e06635e96df,0xf96df07e6df0e013,0xf2448e6df0312e06,0xf312402c76df0a6d,0xf3b1dfe02df03342,0xe6df031e06509e6d,0x716df3030503656a,0x21e3233233be6df,0x12df337cf378f220,0x1df0033d5f42f33b,0xdf334b1dff02df2e,0x16df1c33ce6df816,0x73f1c36b76df4e31,0xe12df5b1e35b0e3,0x312df66212df5b6,0xd5fb02df5b00cb1e,0x2e12e015b5b035b,0xe066512df0e573f6,0x2040e01cb0010110,0xc6df541141c6df40,0xdf0b03bd6df31105,0x6df3416c6df542c6,0xdf43304036e6df0c,0x533113c6df334dc6,0xc6df8c6df35cc6df,0xe3d12df11bc6df39,0xdf03013313c12df0,0xdf330324421e06e6,0x1006633fc6dfec6,0x421e01011e033033,0x100663377330124,0xf03bd6df2e013013,0x30e01008d6dfad6d,0xdf33ce6df1e6df5e,0xf0e310e00e6dffd6,0x30fd1df0033e12d,0x330324421e01f6df,0x3301006635fe6df5,0x24421e01011e0330,0x33b07df407df3303,0x870e033033010066,0x3388f372df3427df,0x110f27df0023e312,0x3388f0b8f0013733,0xb1dff12df3e1df00,0x83662e32210e215,0x42d47df41e313313,0x22df108501847df4,0xf473032df3e57df1,0xf306f47df543f57d,0x23067df222df722d,0x22df822df3462df7,0x6f47df583167df34,0x2df8b22df73562df,0xe787322df222df52,0x2df622df77338cb0,0xb3267df37422dfb0,0x522df3972dfdc540,0x157df44243367df4,0x2df822df3582df65,0xf545957df4428462,0xdf37922df330c57d,0x5a57dfd57df83167,0x3562dfc57dfb57df,0x57df267df47a22df,0xb22df31088167dff,0x4710654143667df4,0x505967df442b67df,0x3132dfcbfe22df08,0x330039331e133931,0x7372e3974e39339c,0x3133113122133717,0xf11e2097df373100,0xdf737dbf4e1df342,0xf13372e3774e3197,0x31330e10e3297d,0x131122133430df31,0x7cf313311077df,0x29711911938b0e13,0x977311730e1377df,0x397df07ebf5e1df,0x3fbf110a77df5414,0x1e031e0330300e31,0xf11d54543497df43,0x131297df10e3110c,0x7331e033197df731,0x13660e3113122133,0x6633780e37310101,0x633cb7df0d332332,0x31221385e3880e36,0x37310011313311,0x10010e3010e01022,0x870cb809f7df7300,0x3e321321cf7472df,0x1e317b2df1322002,0xf3632df0e33b2df7,0x6e1df00331cf0d1d,0x1023326b1df732df,0x87337733011e010,0x10e0130e01330010,0x360e364330e41413,0x13112e3133133038,0x30e1fb2df1122331,0x7e1df337532df117,0x70cba058df7932df,0xdff58df4b32df708,0x132c58dfe58df958,0x310c2df13227e30e,0x1df33b32df933731,0xdfcd7b1dfa32df8e,0xcbf82df868df768,0x8df4434760df7087,0xf031092df06505a6,0x18442458df41b52d,0x58df47370311ab54,0xf06878df00b14125,0xf00b7442a401192d,0xe1344292df06788d,0x3101010337731132,0x30e0330104e30011,0x2df83735e0892df0,0x442658df4490e0c3,0xb8f19018701d88df,0x41a4434a13100113,0x2cf198f0a92df165,0x8df5410402758df4,0x10f48df4493011c9,0x6681e76011e010,0x172e01f32df0901,0x661e35e133170e,0x2442113133001331,0x833031e06b8df030,0x33010066335b8df,0xb92df32a2df1e033,0x3cb61c5855333cf,0xf105503cbdc50055,0x533cbb92df657b8d,0xc5605533cb61c585,0x4423101850503cbd,0x30e533031e050302,0x10e033033010066,0xb3db8df3bb71383f,0xf35a2df0eb8df1cb,0xf163fb8df353d92d,0x858df40db8dffb8d,0x61c8df0c8df4130b,0xc8df113103c92df0,0x3303d92df62c8df0,0x3c8df9c0e30e011,0x9c9cdc0019c10e30,0xe3442df3036c8df3,0x8df33ce9dfdb8df3,0x393dc8df6c8df33c,0xdf33591e3442df1e,0x44369c51039c66c8,0x69c59ce92df8c8df,0x430611369c106313,0xdc8df9c330110134,0xe01303303006633,0x58df401006ec8df1,0x4037c8dffc8df19,0xf042df03393db2df,0x31e060d8df18b1d,0x8df2e303030369c1,0xdf309c8df002e3eb,0xe92df1e3eb2dfc92,0xe1df0033642df933,0xdf2e39b1df142dfa,0x39366c8df0e35fb8,0x58df66f91e39c1e,0x2df66442df9c60cb,0x82df002d8df054,0x9c642df222df9c,0xe010103443019903,0x66333d8df833031,0x24420e033033030,0x5b33011e08e9df03,0x30e01006633ed8df,0x101024420e01303,0xe8dffd8df33031e,0x1e03303301006633,0x43ab1dff92df183f,0x8df33031e0101034,0x3030066339e8df6e,0x101034430e03303,0x3006630e533031e,0x6db8df330e033033,0xb8df531e10eb8df5,0x60e1891e1a9bb1cf,0x1842dfd02df16687,0x1331e12281e70101,0x4337000e1331330e,0x5334e10c030e1034,0x1331002f8dfac30e,0x337731130e11a2df,0x2df065a443051131,0x9df110c8df11312a,0x1103a2df009df20,0x8df44201a58df449,0xf43031183f0167df,0x9df1412030b0b58d,0xbb303105a2df0630,0x12df5009df3bb363,0x2109df32837a2df5,0xdf5533d1df378f13,0xf73f6209df5532c8,0xfbb2e34d1df39a2d,0xcf1e373736333c8d,0xe130331331337334,0x102df11711371131,0x101330e017942df,0xe20332332011730,0x71e393419dfa0e31,0x8df4334344303313,0x371e390e3142304c,0x1936cf442440331,0xe312e3bb1dfa42df,0xdf1e32c2df6a2df2,0x42df32f337933aa2,0x120030e133cb1dfb,0x33100629dfad0e31,0xc8dfad2e30031371,0x11e3733553152505,0x1e0101023320330e,0x3001873377330e01,0x59df00131e010013,0x2df310159df10082,0x8f1876259df1c512,0x7735cf5bfc82df3c,0x2b2df3c2df8a59df,0xf3962df373ca2df3,0xf3737876c8df9e9d,0xab9df6ae9dfaebad,0xdfba2df812dfa373,0xdfa37356be9df572,0xbbcb637356bb7ca2,0xe9dfbb3e30637356,0x71e383570e36633c,0xf837876de9df71e3,0xdfee9dfc58dffbad,0x3934c2df838377c8,0x638356bbdc1df883,0x383637356fe9df83,0x8b59df0e3a59df6e,0xdf1e35c2df7a2df3,0xdf1e3962df933ba2,0x443ec1dfc42dfbe1,0x33031e00f9df0303,0x330330300663358,0x9dfce8df3323320e,0x36633581e366331f,0xf6c2df881e381e38,0x2df1a1dfea2df3c8,0x2df3272df4a1dfd8,0xa44adb1df8a1dfb6,0xf0b2f9df0b672df4,0xf8752df67764042d,0xf182df886688279d,0xdf88dbfe5f78e02d,0x88788788802df052,0xab379df40bd58df4,0xbf932df7c2df844a,0xdfa78a42df942dfe,0xdf772dfaa32dfe82,0x2df809df942df142,0x8969df88ac42df85,0xf8c2df8a2df282df,0x12df732dff02dfbb,0xbfdbf1a1dfda2dff,0x152df3a1dfa82dfe,0xfaa1dfa62df902df,0x8fdb1df63f88b42d,0x333f9df0b3434435,0x1e3836633581e364,0x116132e11e381e38,0x381331136630e533,0x79c2df8a59df1131,0x10158df91737373,0x2df010090e57010e,0x13122007001001a5,0x370e13311330e531,0xf4a78c8df4f9df00,0x426741a449370b2d,0x7011c8f7912df1a4,0x4426ab9df40ba438,0x572df2b2dfa12df7,0x173b12df93f2a323,0x9df70e1037016716,0x89df30013008705f,0xf3788f1cfbc2df02,0x11e01010244203cb,0x1301006630e5330,0xbb9df06f9df0e013,0x6cb9df0178013008,0x1006707f9df010e0,0x3012e06db9df0130,0x3030486768f9df0,0xf03120026eb9df01,0xf037323026769f9d,0xe12402ab74124853,0x22031e0650178031,0x710e3220023552e3,0x258df24f0e70033,0x42df5570100872df,0x7b52df0382df2e0d,0x9df03023320e0770,0x3fb9df833031e0af,0xe0330130e0300883,0xbf9df20cadfa5f80,0x2b59df0c9df9c8df,0xf0332f113cc2df30,0x2eb1df8ea1dfc42d,0x3122002331130e12,0xdf0e1aa10013cb13,0x168e52df611242,0xe71198f012df101,0xb3341cadf431001,0x9df579df2e3cf9df,0x2df003329004331c,0x3010030229003337,0x330130e03220023,0xe3220023e323320e,0xe32290033472df10,0x3371337332200264,0x31133233253f8800,0x70e317cf13220023,0x8fe5f32f00337113,0xf0052df3fbf31405,0xf3fbf15a9df31a9d,0xdf552df152dfdf1d,0xf80393ec2df20bc1,0x832f0398cf20036b,0x8cc1df652df1c1df,0x9df330cf30d2dfab,0xcf1d2df9a9df32a,0x100303358f002df3,0xe0330330321e0330,0x3371e32600366e30,0xac8df132e11e3700,0x1331136730e53311,0x30e5343443113137,0x36730e51e3bc8df4,0x533233271e371e37,0x1e3cc8dfcb8df30e,0x71e371e3736730e5,0x533031e050303443,0xe03303303006630e,0x3dc8df1c30e53e30,0xdf71e371e373670e,0x8dfdf9dfe58df2ca,0xd2dfbb9df383abfc,0x7252dfee1df33732,0x3cb9df55360d8df5,0xe3a59df6e3cf1df,0x9a2df3fb9df0c9df,0x1e3773371e33d2df,0x3ea1df352dffe1df,0x33273371e357384e,0xe31d8dfbc30e5332,0x2e3732c9df730e51,0x371d1df0e33b2df7,0x31e05030344371e,0x330303006630e533,0xe0330071e0]) b3Q b3T b3U rfl (by decide+kernel)
def b42:=[d6::c9::d0::F8,d6::c9::d0::R8,d6::a78,d6::c9::d0::W8,d6::a9N,d6::c9::d0::H3,d6::a8F,d6::a6i,d6::c9::a2J,d6::c9::tI::zU,d6::a7X,d6::c9::tJ::zU,d6::a44,d6::c9::0xccccfcccccccfccc::zU,d6::c9::b0n,d6::a5K,d6::c9::j8::a0p,d6::c9::j8::Y9,d6::c9::j8::a0f,d6::a4G,d6::c9::a9X,d6::c9::j8::Y4,d6::c9::j8::zW,d6::c9::j8::F1,d6::c9::a30,d6::c9::j8::B5,d6::a8u,d6::a8v,d6::a52,d6::a5a,d6::a40,d6::b3l,d6::b0o,d6::c9::i8::Y0,d6::a46,d6::a6T,d6::a5Y,d6::c9::hM::zU,d6::c9::d3::a0P,d6::c9::a1D,d6::c9::d3::a0p,d6::c9::b0j,d6::b1W,d6::a4z,d6::b1l,d6::b1h,d6::b1N,d6::a7K,d6::c9::d3::F1,d6::c9::a1H,d6::c9::d3::B5,d6::c9::eM::zU,d6::a7e,d6::a7f,d6::s2::a4y,d6::s2::Y3,d6::r4::A9,d6::a42,d6::a5t,d6::b0h,d6::a56,d6::b0i,d6::a4A,a7v,mD::a4x,iE::a4x,0xf2f20000f2f2::a4x,mE::a4x,aS::a4B,aS::a4x,fU::a4x,0xf8f80000f8f8::a4x,0xfaaa0000faaa::a4x,jX::a4x,y9::b11,y9::b1D,y9::a4B,y9::a4O,y9::a5b,y9::b06,y9::a5w,y9::c9::tD::zU,y9::c9::d0::oA::zU,y9::b03,[y9,c9,d0,b0,c8,vA,b6],y9::b04,y9::b1b,y9::a4x,y9::b0P,y9::b0X,y9::b0S,y9::a4C,y9::c9::oA::zU,y9::a4z,mF::a4x,bO::s8::Y1,bO::a4B,bO::b0R,bO::b0Q,bO::a8p,bO::a4C,s5::i1::a03,s5::a5x,s5::b2A,s5::b1j,s5::b1q,s5::b1n,s5::b1K,s5::b0W,s5::b1E,s5::c9::sW::X8,s5::b3m,s5::b2B,s5::a5g,s5::b02,s5::b0Y,s5::b2C,s5::b0U,s5::b0Z,s5::a44,s5::a4G,s5::b12,s5::a5a,s5::a40,s5::b1l,s5::a4A,qC::b0R,cD::b1v,cD::b1F,cD::a4B,cD::b0R,cD::b09,cD::b0V,cD::a4C,cD::a4z,gU::b1i,gU::b0R,gU::b0Q,gU::b0V,cE::a4B,cE::b0R,cE::b0Q,cE::a4C,cE::a4z,0x22aaaa0022aaaa::X8,0x30f0f00030f0f0::a4x,gV::c9::a0D,gV::a0D,0x4c004c004c004c::b1X,iF::a55,iF::a4B,iF::c9::bZ::zX,mG::a69,mG::a4x,mG::a56,0x50f0f00050f0f0::a4x,eW::b1i,eW::a55,eW::a4B,eW::a6H,0xa0a0a000a0a0a0::a69,0xa0aaaa00a0aaaa::X8,0xa0f0f000a0f0f0::a4x,l4::i1::a03,l4::i1::a7O,[l4,i1,c9,d0,b0,l0,b6],l4::j3::a4y,l4::h4::a4y,l4::e2::a4O,l4::a6r,l4::b2k,l4::e2::c9::K4,l4::b1w,l4::b2l,l4::e2::a4y,l4::e2::X9,l4::e7::a8x,l4::b1n,l4::b2o,l4::b2D,l4::a6g,l4::b1o,l4::a4P,l4::b00,l4::b1e,l4::b1g,l4::b0U,l4::b2b,l4::c9::d0::R0,l4::c9::d3::K4,l4::b1h,l4::p3::a4y,l4::b3n,l4::b2E,l4::b2F,l4::a4F,l4::b2G,l4::d0::R0,l4::a4A,eB::e2::zU,eB::a4O,eB::0xcc444444cc444444::zU,eB::d0::uB::zU,eB::a4y,eB::0xcceeeeeecceeeeee::zU,eB::Y0,0xaaf0fa00aaf0fa::a4x,0xae00ae00ae00ae::b1o,0xb000b000b000b0::a4B,qD::a4B,0xc0f0f000c0f0f0::a4x,s8::a1S,s8::e7::a5k,s8::aT::Y1,s8::a9y,s8::b3d,s8::b1X,s8::b1O,s8::b1p,s8::b3o,s8::b0W,s8::b1y,s8::b02,s8::b0Y,s8::b0U,s8::b0Z,s8::c9::a8z,s8::a4A,bX::a9h,bX::a4K,eC::a4x,fV::a5i,fV::a6I,fV::a4K,gX::a4x,gY::b0Q,gY::b1O,o4::b1i,o4::b2x,o4::j3::Y1,o4::g3::Y1,a8I,o4::a4B,o4::b0R,o4::b1q,o4::b0p,o4::k6::a01,o4::b0Q,o4::b1p,o4::b0V,o4::b10,o4::b1l,o4::b1h,o4::a4A,qI::Y1,jY::a55]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6p:LevelN true b3P 6 b42:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 4862 [0xe0300880e3030322,0xdf60100101aa0131,0x1162df0100668262,0x972df0440e013001,0x8562df60362df0e0,0xf462df0582df0066,0xe30303220130032d,0xe01301e30300660,0x662df0e0cb022f8,0xdf3cf0cb00668cb6,0x68dfa0130e080132,0x9dfcba72df6ac2f7,0x4cf7766442dfcbef,0x2df212df682df787,0xe7338cb7962df857,0xfb72df046f868df1,0x4cf1e72d8df0542d,0xdf7312df782df1e0,0x14cfbb77d62df322,0x10a9968df9017731,0xe016681e761e010,0xe011730e015cf01,0xfc72dfb32dff82df,0x7d62df962df7642d,0xcc4d2dfcc882df00,0xdf2e7422df1e7d5f,0x37a8f7b62df33602,0x30e533110102e11e,0x3137133113dc9df7,0x33110102e1344311,0x130d9dffc9df30e5,0x1233211313cb1331,0xdfa30e533110102e,0x11313cb1301137d9,0xe533110102e12332,0xcb130113dd9dfa30,0x110102e11e311313,0x381331136630e533,0x1cb39e9df3561131,0xe36db8df3e3a72df,0x72df1e39359e9df0,0xdc9e9df539c91e3a,0x553be9df541cb3cb,0xb4b2dfd12df4f9df,0x1e3035f9dfdc50c,0xe9dfdc30e533110e,0xb10013cb133100c,0xee9dfdf9df4f58df,0xf1df31e16f9df303,0x9df562c1df672df0,0xef1df37f9df503fe,0xf300e311eb8df2e3,0x5d2df13af9dfbf9d,0x72df1134b2df0e31,0xf772df1f1df0033c,0x3101330100333c1d,0xffb8df2e30030303,0xe9df9e9df0e3dc8d,0xcb0091e3cb1e393c,0xdfef9dfcba72dfcb,0xcbc12dfcb00cbb72,0xb430dfc72df522df,0x2e12332119933cbc,0x630e53311ff9df13,0x1e15b2df130113db,0xe010102332113137,0x301008830e533011,0x8df90b90e0130e01,0xe577011e0101035,0x2e01d72df0100878,0x138e13443710e017,0xadf5d30e53380adf,0x3116b2df131313e0,0x1e13133982dfcb31,0x1123adf132e12332,0x10053adfa30e533,0x13cb1e17b2df13,0x2df65c3adf165531,0x16132e123323cb8b,0x81301136630e5331,0xf05adf0e130e1313,0xd1df3119b2dfe4ad,0xdf35adf333e11e35,0x325adf15adf33d5a,0x2dfab2df303a5adf,0x3f72df5d1df133bb,0xf3343cadf4331331,0xfd4adf341413068d,0x6adf86adf1e375ad,0x2df33e076adf633a,0xe3eb2dfdb2df372,0xdf0033082df6d1df,0x4adf132e123320e1,0x3c6adf730e53311a,0x1371e1fb2df13011,0x5adf132e12332113,0x3f6adfa30e533117,0x3cb1e10c2df13011,0x3515adf5aadf1131,0xdf1cb3c2df328adf,0xf336aadfbb4e3682,0x8adf0e325adfe4ad,0xc2df3512df36b352,0xdf7d1df0e35c2df4,0x5335adf5bb1e3682,0xc2df922df3628adf,0x3a545adf41cb3cb9,0xb565adf5cb93fa44,0xc2dfe22df398adf6,0x5adf132e1244203b,0x31e0db630e533117,0x4210013cb1e17cf1,0xadfc9adf95adf124,0x3f1df31131240238,0xa5adf14c1df182df,0x13ec2df6bd9adf1,0xfdb503db5b5adf11,0xe3223ff1df30d2d,0x11c5adff4adf0e32,0x3f2e378f32230233,0xf8d1df311822df39,0x282dfabf0033882d,0xe02013301335c1df,0xf30e53e300300330,0x8adf0e3d5adf05ad,0xdf373f3d9adf3db2,0xe33d2df2d2df3a22,0xbcb8b1e3cb9d1df0,0xcb6e5adfcbf72dfc,0xcb782dfdb6682df,0x2dfcbcb622dfcb1e,0xecb8b8b4d2df8b88,0xf13344311cb8b331,0xaadf30e5331175ad,0xd2df1313136aadf5,0xe11e311313cb1e15,0x31006630e5336134,0x1a90b91001038013,0x86192e16680e5761,0x1e71c82dfc22df11,0xdf2cadf40b211818,0xcadf8e300e143fba,0x133713315d2df130,0x82df5f1df33f82df,0x2df3492df36c1dfe,0x73011e0792df0039,0x4e0992df0088352f,0xecadf4499e08778,0x8782e7011e0101,0x1072e013b8f10901,0x91e0101017710e01,0x6691e76015eadf44,0x183f090011e0100,0x1d92df113170e017,0xdf9a2df0e13a2df1,0x1df13118eadf27a2,0xf12a1df1b92df12d,0x11a2df311dd1f92d,0x6a2dfcccc183f70e,0x2e17bf8a2df7f1df,0xa4496681e7611619,0x8181e711f91df118,0xf4b2df1c8f177811,0xdf77ca2df0e7e92d,0xf1e711dfadf270b2,0x338f1dfaa2df33c5,0xb2df3e1c8f7ea2df,0x2d2df3c11f1bdf1a,0x3c4c2df3b67bdf3b,0xdf4421ec2df25bdf,0xdf0e18b8b04e136b,0xdf1af1df6cf11ec2,0xdf7c2df1e91df0d2,0xd2df1b41df3319c1,0x1bdfbb2df9b2df15,0x33d2df9c2df30e1e,0x38cf235c2df3c2df,0x6b2df3d6bdfcc2df,0xdf18b2df1b5f68f1,0xdf31dd1cb2df17a1,0xbf9a1df34d2dfbc2,0x9f1df38cf2c2df39,0xf8c2df6c2dfbf1df,0x2ac1df8bfd2f1d2d,0x3030e23e01030244,0x330330300663553,0x108d2df02442770e,0xd2df0066811734e0,0x2442007077d2df09,0x65530222e01010,0x66e0102442001401,0xdf0100680e5cd2df,0xdf04e2df1e011bd2,0xdf61e024120e06e6,0x60e2df51a6df53e2,0xce2df00be2df0e06,0x2df1e2df7e2df1e0,0x12dd2df2e2df00fd,0xcf64e010ae2df021,0xf0be2df006680e59,0xf1e08005e2df8e2d,0x65e024428800ed2d,0x2df006680e51f2df,0x1e0ee2df0f2df02f,0x222e01030244288,0x2442003303006553,0x622332230030e130,0x10302442441e344,0x300630e5330222e,0x566183f2df80033,0x22024421e0103001,0x300440030e065530,0x2430033030020032,0x597df44004411432,0x303002200e34412,0xe0103344300301e3,0xa3f0300639b8df31,0x11020010e0441e0,0x39b8df50340fc113,0x6113014a44345265,0x530222e010302442,0x412400440e030065,0x2df803438f2df402,0x3050365612e015f,0xf442200213432342,0x4000e43443449f2d,0x55310010e013310e,0x2434223003e300dc,0x74adf64adf30e133,0xdf4331e065531221,0x6f2df3439f2df8f2,0xe514e01050244200,0xf2dfbf2df0500181,0x4100101552e05a,0x11e0ef2df000e15,0x1015001cf2df10e,0x15161e024120e01,0x50010b11e050010e,0x3df1031431df141,0x3df8501324120b10,0x3e010141df2df110,0x50e01ff2df0203df,0x121500112e0303df,0xb1e122002131121,0x2df113b0b0bdf2df,0xe10bcf2df11ff,0xe6a84df1650b550b,0x6b6b02e1565b5b0,0xf4df16b2e1eb446b,0x1e17c16b16b1511d,0x2424465b41150e15,0x42468b45b6a12442,0x7127166414670147,0x4674613003613043,0x443656b130033673,0x113acfe8df301103,0x1ac5116b0e1ac115,0x6703672a33674115,0x256956544b9df030,0xa8b31e12aa256265,0xb0b311516115113,0xdf11511300310113,0xadf3368b31151403,0xdf334436b6535db0,0xe1ac153e135d60a,0x2aa21150e15d516b,0x2e161151130031e1,0xe156a24422442115,0x4213b118b3c8b3c1,0x113b1e91df4e18b4,0x7acf41674a18b3c,0x11057a03df010a7,0xa100e57b03df0110,0x5441226300324420,0x44803dfa5b903df5,0xa704803df24a7455,0x42300357c03dfa50,0xd03df44225423327,0xa422a453e4744a44,0x4412213003511524,0x554ad03df8b40e5a,0x1e03df6126125544,0x1003656126121614,0xdf55b61e024421e0,0x3df0050e015b5e96,0x1a745b555b005bf0,0x4f72013df7313df3,0x3df7413df8505321,0xf220027713277211,0x3df3b613df3b513d,0x51e7013df113dff0,0x4228b755213df005,0x110015115204f48b,0x8b513df1e018b1e5,0x8b001e58b8b613df,0x163639e100fe20e5,0x3110030e1024425e,0x30e1311001663003,0x40e1442e13376311,0x4b13df644644a4a4,0x40a6c13df1a40e1,0x464641a414644646,0xf0e614661e166466,0xdf7c1a44a0e6d13d,0x61b13df644661f91,0xaf7df138df1a4116,0x330df6bc596f7df2,0x57530e5357b5df85,0x15430e401403730e,0xdf80e43530e4145b,0x35530e49430e4688,0x391663377336112e,0x4434011044395e31,0xe3432e4149166445,0x4664477448441140,0x31e4844884414914,0x6355331101102442,0x37730e11e3110016,0x3df57b41c94df113,0xb7530e5ab51d5112,0x1014077b3f0e57b7,0x5111e41e15130014,0x570e4548df7b4b3f,0xe13e3447bf5f454,0x3139166337733663,0x9e100fe2391e382e,0x31e1024425e17373,0x20026630e5331100,0xfcf5511371e10e31,0xc65b93df093df545,0xb55655440e55b551,0x23df845b5b623df7,0xf7b9a3df4623df77,0xab5df6762f127c4d,0x3df3be65df075df2,0xb2f6df80a1df32f2,0x24f6df916df25850,0x3df552e16df42203,0x3df3c23df6322392,0x2956df06b623df82,0x6a52923df966df20,0xe655a5b6aa7c66db,0x5b46d8f64823dfa1,0xf396df6f6df5566a,0x286df2a86df2186d,0x26b56625d23df9b,0xdf56a23df2486df2,0x6df2655433df18f6,0x2424b6df2af6dfa1,0x555bd23df8b6df21,0x25b66c3f65b5b1e3,0x533df40b4823df82,0x16a23df4400b887,0xf45548df45454426,0xb6642b471e45d68d,0xadf63033528600,0x3139c14430030033,0x1d40b9c639c6440e,0xdf0157a4c3f633df,0xc79df2789df21a99,0x21b99df01566362f,0x22433df9b12989df,0x9df8b8df10adf566,0x33dfc23df82829c9,0x99df20156723df25,0x4646784746563925,0x84ad8f0e4733df0e,0x65565450e47470e4,0x33dfa45658ba556b,0x7c550ea0e5a8b4a7,0x29dadf5a78adf202,0x9230bdf61216ab71,0xb133df233df3239,0xbdf0b781e33fadf,0xdf0e744aeadf0e74,0xdf73b63b6abab7fa,0x2e7860f8133df1a1,0xab8233dfcfadf0ba,0xe60e780e740e7437,0x833df440b4841e70,0x7844a74744b13df4,0xf264bdf23b24742e,0x5bdf2128b24203bd,0x3df63b8b3362e3be,0x639e211e23b6db63,0x7c1636316611e636,0x242200e232166113,0x2213916373226113,0x316611e636639e21,0x30e21661137c1636,0x6373221613292232,0x11e2490e21121391,0x76ab617838333e12,0x10e217e211e20e76,0x7e21225e1636b3be,0x25e1636b3be10e21,0x312210030e130244,0x7371e32002663543,0x4554600b6600e733,0x5b10e052142050b4,0x142610e05b005015,0x6b33df1e15130012,0xe010102442516511,0x11e06630e533010,0xe4df6e0130012e03,0x45459e012e012e05,0xb9015511b60df41,0x40e0e33df11343df,0x1e01012e0a47df40,0xe476f454004bcf54,0xe1c77df0e4e77df3,0x3b7df25b40054003,0x86c33df520b7df26,0x522af7df25138df2,0x20238df2330df6bc,0xf20c33df502bf7df,0x6502cf7df20338d,0xdf165df7df0438df,0xfd08df2538df0d33,0xf20b68df2471c08d,0xcadf001158df258d,0x3019df30639df024,0xf035cadf019e09df,0xdf6cadf40130839d,0xb89df09d99df448,0xf027cadf01343df9,0x1badf00b0190299d,0xbdf4145640cf2df4,0xe11e43e1f2bdf474,0xf0e41442a1df1001,0x43df1e40b0e48cad,0xdf1e4943df4ab447,0x844c43df3a1dfa43,0x401e41144adcf4ab,0xe45b45b44843df40,0xd43df4a1dfb43df1,0x4adcf45b44646040,0x30a0e2ecf02002,0xfb253df074021123,0x53df77f43df053df,0x4040e041e01e7fb3,0x900940e041491645,0x857596042e0a1e01,0x40e19940e0199166,0xf1e1411744910101,0x417454464604095b,0x34e010753df02442,0x3df1e066553df117,0x202002700773e085,0x3dfc53df5b53df12,0x2bf7df20238df2a5,0xa53dfd53df5b53df,0xb1f63df656122562,0xdfdb5073df25db26,0x350055db656b1273,0xc5655116e63df1e1,0x19c9c446b063df69,0xe133e50055db6b51,0xdf56b55116e63df1,0xdf6b6b363df6b373,0xe5e2f863df6b5163,0xdf550e16a1df6b11,0xe15055e4df2e57d4,0xdf6b463df6b11552,0x63df1563df2e5363,0x3df1263df2e516b6,0x1070df86f963df76,0x52050e25011550e,0xe155b0e13005250e,0xb63df65b565566b0,0x115b5b5445a63df,0x56b0a63df6120058,0xf4a63dfe63df1244,0x10e458452245163d,0x2425454545440e14,0xf440e1410e456b45,0xdf6b0e429f44d63d,0x1202002b51df4263,0xdb2063dfb63df656,0xdb5c63df2cf7df20,0x2363dfd63dfb63df,0x42616b3005613005,0x6f445b48adf04524,0x5db61c51df763df9,0x6b16b58adf00508b,0xf3b84bdf3b13b5db,0xd5bdf443b3e1e2bd,0x13b963df863df0e1,0x1df15b0e1d51df4e,0x196f13b473df117a,0x6d73dfa6bace103e,0xe153e165563e1655,0x57531e53bb5df850,782]) b3Q b3T b3U rfl (by decide+kernel)
def b43:=[jY::a4B,t3::b3p,t3::i9::a01,t3::a4B,t3::b1w,t3::b1j,t3::e2::c9::A2,t3::a58,t3::b2D,t3::a4P,t3::a5j,t3::b00,t3::b1g,t3::b2z,t3::b1l,t3::c9::d3::A2,t3::a4A,eD::b00,eD::b0P,aZ::a4B,aZ::a2j,aZ::a6l,aZ::a5R,aZ::b0P,aZ::a8q,aZ::a2I,aZ::a4z,aZ::a0q,0xf400f400f400f4::a4B,qK::a4B,qL::a4B,i1::k7::a4B,i1::k7::a6l,i1::k7::a67,i1::k7::b0q,i1::b2x,i1::qR::a4x,i1::hB::a4x,i1::b3i,i1::kB::Y1,i1::a86,i1::i9::dG::Y2,i1::i9::a6g,i1::b3p,i1::i9::a01,i1::z0::Y2,i1::qV::Y2,i1::iJ::a4x,i1::e2::kJ::Y1,i1::b2A,i1::b3q,i1::e2::p9::C3,i1::e2::dG::Y1,i1::e2::c9::s3::zU,i1::e2::a6s,i1::e2::c9::cV::wG,i1::e2::b0r,i1::e2::c9::a13,i1::b2k,i1::e2::c9::Z2,b2h,i1::b1w,i1::b1j,i1::b2l,i1::e2::c9::b0::xV,i1::e2::a3Y,i1::e2::c9::O1,i1::rK::dG::Y1,i1::rK::Y1,i1::a58,i1::e7::a6H,i1::b1q,i1::e4::a6A,i1::b1p,i1::cU::Y2,i1::iS::a4x,i1::p9::a6g,[i1,p9,c9,d0,bI,b0,b6],i1::p9::a4S,i1::p9::a01,i1::eK::Y2,i1::b1y,i1::cG::Y2,i1::b1E,i1::c9::sO::zX,i1::b1o,i1::a6b,i1::a4P,i1::a5j,i1::c9::a7i,[i1,c9,d0,b0,fF,b6],[i1,c9,d0,b0,uO,c8,b6],[i1,c9,d0,b0,uP,c8,b6],i1::a87,[i1,c9,d0,b0,l0,b6,i4],i1::b00,i1::b1k,i1::a4M,i1::a5q,i1::c9::d0::b0::xF,i1::c9::d0::b0::xO,i1::b10,l9::k7::Y2,l9::k7::a6Y,l9::k7::a0B,l9::b1k,l9::a4M,l9::Y2,l9::a6Y,a5U,0xff000c00ff000c::b1e,mH::a4B,mH::b1w,mH::b1g,0xff008800ff0088::b2z,f3::b1i,f3::k7::Y2,f3::k7::a4S,f3::j3::Y2,f3::a55,f3::b3p,f3::b2d,f3::a9n,f3::h4::a4S,f3::w5::Z7,f3::e2::Y2,f3::a4B,f3::b1j,a8W,f3::e2::c9::A1,f3::b0R,f3::a7O,f3::b1n,f3::e7::Z7,f3::b0p,f3::bD::Y2,f3::b0Q,f3::a6F,f3::e4::a4S,f3::b0W,f3::a6a,f3::a6H,f3::p9::a4S,f3::q4::a02,f3::a6g,f3::c9::p3::zX,f3::c9::cI::X8,f3::c9::cI::zX,f3::c9::d0::o6::wG,f3::c9::d0::o6::A1,f3::c9::d0::cL::wG,f3::c9::d0::cL::A1,f3::c9::d0::O2,f3::b0Y,f3::a7Q,f3::c9::d0::i0::A1,f3::c9::d0::V7,[f3,c9,d0,b0,dT,b6,d2],f3::b0V,[f3,c9,d0,b0,l0,b6],f3::a4U,f3::b00,f3::b2w,a5z,b2i,f3::c9::d0::b0::F7,f3::c9::d0::b0::wL,f3::c9::d0::b0::yA,f3::b1l,f3::a01,f3::c9::a0h,f3::d0::a0h,f3::a4A,a7y,dQ::b1i,dQ::a55,dQ::a4B,dQ::b0R,dQ::b0Q,dQ::a6H,dQ::b0V,fW::a4S,qM::a4B,fJ::Y2,fJ::a4S,iG::a4x,iG::b0P,qN::Y2,mJ::a5x,0x444044404440444::c9::a14,k7::j3::t4::C1,k7::j3::a0q,k7::a5x,k7::b1J,k7::e7::c9::bA::A0,k7::e7::a9P,k7::e7::a6Z,k7::e7::a66,k7::b1n,k7::a76,k7::b2m,k7::b3r,k7::b1K,k7::b1L,k7::b1f,k7::b0s,k7::b2H,k7::b1x,k7::c9::p3::a10,k7::c9::p3::A8,k7::c9::p3::B3,k7::c9::cK::A0,k7::a5g,k7::c9::d0::Q6,k7::c9::d0::a1y,k7::c9::d0::kZ::wD,k7::a8s,k7::b00,k7::b2I,k7::b2J,[k7,c9,d0,b0,c8,lU,b6],k7::b0U,k7::b2K,k7::a4E,k7::a4G,k7::a5a,k7::b1G,k7::b1N,k7::b1H,k7::b13,k7::a4A,qP::b0S,fK::b1v,fK::a4O,fK::i7::A9,fK::b0T,fK::Y0,0xa0afafa0a0afafa::a4x,mK::b1f,fX::b1D,fX::a4O,fX::b0X,fX::a4y,hB::a4x,0xb0b0a0a0b0b0a0a::b1x,j3::aB::a4K,j3::t4::a2K,j3::t4::a4K,j3::b14,j3::l3::e4::P4,j3::bQ::a5R,j3::e4::b0t,j3::b1X,j3::e4::c9::d0::K7,j3::e4::a9p,j3::e4::a66]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6q:LevelN true b3P 6 b43:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 4208 [0x5131214201b16df0,0x857cb5df11351e1,0xb5df05083df183df,0x83df1e06b501e53d,0x5b10e0524421e030,0x96df5b031e055015,0x209b7c57c5e76df4,0xb11005633b7c4454,0x4422e0306006b005,0x31e030593930e032,0xe034430350108115,0x30e030313910e031,0x10e031e0244231e0,0x74731e030e05135b,0x1058a1df383df844,0x85009b85851e99df,0x6b336b4452442385,0xb006b6b11006b8b5,0xb113b33666b9d8b8,0xb13b8b13b3b3c3b3,0xb3b02e3bc5bdf443,0xdf8b38b33b083df3,0x4747333b383df9a1,0xa1df583df783df84,0x5442483df8683dfa,0x3df68339883df740,0x33112442036048,0x64e36630e1001663,0x363137c1633a83df,0x7c1663a83df62e36,0x1636316611e61e13,0x32213166113983df,0x77336112e3233212,0x3131339331391633,0x630e13e300344314,0x3933139163377336,0x331799184033ab42,0x838331ab79976838,0x4e131177983df1e1,0x83e310e7676ab617,0xc83dfcb373731e63,0x673737373a83df63,0x3e124422e7676767,0xe3131101db635033,0x633c83df6b333e11,0x83df6b33e11e31e1,0xe163a3162e1db63c,0x5b13e024421e000f,0xe022024425e05015,0x5b00440050155b10,0x155b13e024421e05,0x3df210a4df21e010,0xce93df1593df56c9,0x1ca3df5a3df12105,0x2294df211a4df258,0x8211b3df57bea3df,0x821856612e94df21,0x410160190eb41856,0x64a3df1151300131,0xe6f83df15116556,0xf7b4e633b3f935df,0xab556793df55193d,0x93df5598657b7b65,0xf0a3dfa751a3df6f,0x5db5bb7a3df6da3d,0x6532e5245dfe35df,0xbbb56dbbb1e57b7b,0x1c562b557b876e5b,0x7b7b655865775598,0x42142f83df562b55,0xdf16551601156612,0xf1693df652441126,0x36df21f36df2623d,0x293df7b65ea3df25,0x893df61c4e566446,0x56512115560e1246,0x44006530010bf6df,0xc561e566006493df,0x3b3df1106993df61,0xb33df06553015656,0x1654b3df766df001,0x20160563001dd2df,0x56651e1513001214,0x2655b16610151165,0x5bd76df01565b1a1,0x500550e044055065,0x5665b5664b3df556,0xe5246df51c60e565,0xc0e565e96df1e531,0x15b0e55b5b5657b1,0x557b393df511250e,0x1605560e124511c,0x6653e15130012142,0x3244206601511655,0x96697b6110e69300,0xdf72a3df9a3df466,0xdb52441447df1d93,0xe93dfd93df12b3df,0x2ef7df21838df27b,0xb1a3df7bdb5c93df,0xbf93df7b7ba38df7,0xa3df557b7b1e60e7,0x88193df67b7b67bb,0x6612421427b0a3df,0x6a3df68a3df0e545,0x38df457b54c77a65,0xfb93df57b556554e,0xdf7b567b4c7b0b3d,0xb0e57b2e57b4cd93,0xb7b0e570e5648df7,0x18277887b1e57762,0x72e5856612458df2,0x4777b562b887b0e5,0x58657b5566131423,0x462b88293df0e565,0xb0378df141348df,0x2442531df1561166,0xe65a3df30030660,0x65a3df668667b611,0x1613001016031416,0x1611699c66fa3df1,0xe161300101602142,0xb34161165b665b63,0xd68df56116314100,0x75562b87b1c573e5,0x661310234566101e,0x86a3df8f5ff68df5,0x7b1c0b3df668a3df,0x23f2df822f866558,0x8a574ca475aa3df8,0xdf078df256ca3df8,0xdf300308c8c02123,0x593df1b3df0e8ca3,0xe83df6686887b0e8,0xf994b9df93390b44,0xdf2a3df693df2b3d,0xdfbb2e6969699723,0x8667b7b7da3df793,0x7b7893df4c4e6557,0x300124668853f755,0x87b1e855b3df55db,0x87885c3df1c80e58,0x7b77881d3dffc3df,0x2c3df881c87b887b,0xc3df886c3df7d3df,0x1e8d83df6b3df87c,0x8d3df1c883c3df7b,0xc3df0e87c3df1c88,0x2881c87b887b7b7c,0x8e83df85d3df8682,0xc02123df078df285,0xe86d3df300308c8,0x3df0e89b3df9d3df,0x5e81cec3df887bdc,0xb3df05fe5886d3df,0x5e51e7db3df887ba,0x1e80d3dfe83df1e7,0x2c3dfbb3dfad3df6,0xdf7b2d3df7bfb3df,0x3d3df1c77b77b1c3,0x3df51c51c7b3df1c,0xf7b0e87878a5f8bc,0x3df1c7be13df4c3d,0x88f73df1c813df8c,0xf9c3df7b0e8ac3df,0xf7bcb3df1c7bbd3d,0xc3dfeb3df883c3d,0x1c1c3df7b2d3df7b,0x3df1c4d3df1c1c88,0x10108a5f8bc3df8b,0x52442016065669c6,0x60e5150e05155300,0xb9b6601060e56556,0x665669b610106565,0x57b434df525ab265,0x56e3df57e44dfab5,0x4df47b0e57b40e7b,0x54df154df7b74453,0x3df440e7b777b7b9,0x4df40b624df8442e,0x5543e3dfa44df7a5,0x474354df454e4544,0x6531e5abab55454e,0x51e75545547b447b,0x4dfa24df467ce3df,0xe3df744df44ab7b5,0xdf57365df005ab0d,0xf5e44dfab55ab234,0xf3df7f3dfab5ff3d,0xf3df474bf3df7b3,0x2f3df0e59f3df47b,0xdf6f3df744334df4,0x74f3df7b954df154,0x40f3dfee3dfaf3df,0x44c0f1f3dffe3df4,0xffa1df8f3df4f3df,0x54df40b624df4848,0x1df4cf3dff34df7a,0xdf0e43b47c0f441b,0xb1df3d2e4740bf64,0xdf3e4554455447b2,0x4454df4134df4844,0x4544304df4450e47,0x14205c16df054545,0x4545512214430052,0xb104df404df804df,0xce3df55904df4547,0xdf5b43b61255b55b,0x44545004df0e4f04,0xb5a04df5d04df57b,0xdf4e04df45545b55,0xdf7b5b4114df4704,0xb45b204df47b4504,0x5b3b1df214df5b47,0x64df4464f04df45b,0x1e45b44604df3e4f,0x4c04df4b1dfb04df,0x50e458147bee3df4,0xdf104df7f44dfab4,0x14df445c14df4714,0x4df554df447b4e47,0xe4204df1e47744c5,0xf7477181f42e3df0,0xdf1e4914df74914d,0x4df4471e470e4624,0xf4fe3df445b1df81,0x44df4e4582245481,0x550e47474c24df49,0x40b40b40b4fcf2e4,0xdf5925ab247b1e47,0x7b404dfab557b514,0x7b5a38df7bd24df5,0x57b40e7b124df7b5,0x4df744614df47b0e,0xdf304df0e7b77b65,0x24df47b424df4504,0x740b87b38df447b6,0x4df924dff14df7b,0x24df773b727b7b46,0xdf7523df75f7df75,0xf0b824df708df524,0x77b44414df0b564d,0xf44024dfe14df77b,0xb1df324df21f224d,0x47b7b0f3df724df6,0x47b1e54556545454,0xdf7bc44df7b314df,0x4df7b7b1e51e7b14,0x7e24df740b767771,0xdf47a14df7474747,0x51f3df3e47b44d14,0x451e45e68df450e4,0xb24df2e474124df4,0xdf454474744e3df4,0x4df459e4545452b8,0x101104544547485,0x1e40b450b40b4547,0xb40b3e4224df4e47,0x34df40b40b540b40,0x4df500ab5ab1df8,0xdfab40e5447b47b9,0x4864df61e70e59e3,0xf3df44ab40b5e3df,0xe5609df5609df5f,0x40e5447b47ba04df,0x3e70e58e3df7e3df,0x5e3df4964df709df,0x4df7ff3df44ab40b,0xf809df2e73f3dfb3,0x4df3da64df3dd54d,0x14df324df77b77b0,0x758f772f834df778,0xfc34dfdf3dfef3df,0xb3e19df30ab54f3d,0xdfab5744df5ab55a,0x4dfe54dfb34df044,0x1e45451e47b47bc0,0xdf144df77b654df7,0x4dfb64df919dfbb1,0xb1df5f3df7b74462,0x609df3e5e68df44c,0x7bd04df575609df5,0xdf84e70e545447b4,0xf044df74a24dfc64,0x4744df6d2df77f3d,0xf445454ab3005ab4,0xb5e4424df0e4b44d,0x47466745f2df4747,0x44709df787470b46,0xd64df3bf54df6776,0x14df524dff04df3b,0xab547a7747577459,0xf054dfab5dcfab45,0x5775db1df7ab483d,0xdfa40b774e64df47,0x45545445544ab079,0x7b47bfcf445445e5,0x2e75454545447474,0x4df44f64df446474,0x34df58f75e474462,0x74df8475f3df44f,0x8f3df144df4034df,0x747b4654df58f44f,0x7214df064df75757,0xf77545447b47b44f,0xdf4d44df6bf1e76b,0x4df6e4724df44179,0x2df45f3df1c1dfc3,0x3b4e24df6211245f,0x5454544f54df54f4,0xb47b5fcf46e5440e,0x491f7bf64df47b47,0xdf8b455455455455,0xdf443b8b4c1df064,0x4df44db4f54dfe24,0x39f48b443e3df492,0x5c1dfd54df8e4a6f,0x447baf3df44e54df,0xb40b1e43b4740b0b,0xdf44ed2e40b40b40,0x71e470e4264df164,0x3b113b49b7bf3d44,0x44d2bdf3ba4bdf3b,0x3b40e3b3c3b128b1,0xdf3b3b864df1e3b4,0x3b8b3b8b8bf8bde3,0x43b4d64dfe64df3b,0x4df3b3b443b54f9b,0xb3b8b3b964df3bc6,0x65bdfd64dfe64df8,0xae3df4464df364df,0x3d4664df8b4be3df,0xed44764df44e51df,0x1df074dfa64df8b4,0x44b64df8bac1df9c,0xf2a6f91f39fcf3df,0x1374df5661252a4d,0xdf66533e5f35df65,0x2056065675511274,0x50e1000e13005244,0x445547df46565566,0x5c38df21474df652,0x5446565612ff7df2,0x5656761c60e10e56,0x1647445454756300,0xf5e14114b74df41e,0x974df44c74dfbc1d,0x55b13e024421e041,0x4455b50057c00501,0x7474e05001e55e05,0x4464744545479e04,0x4744d74df44084df,0x74dfcc1df740401e,0x11020e122147040e,0x2212557427b30030,0x11e77b99784df2e1,0xab1711241211ab71,0x84df6e11e71e12e7,0xdf4040e0de19889a,0x10d05df06b0505f4,0xb4b6f4000c4040e0,0x43144db0e4b84df6,0x34033040334430e,0x5c0e092e01004343,0x5cdc44000b0194df,0x40e00c4040e011e0,0x84df6b4eb40040e0,0x4f4df5c0eb0e04e,0x715dfe05df006b05,0x94df0030e0401100,0xdf5cf84df6b6beb0,0x6df2525b596dfb17,0xfa97df00b997df47,0xf327df2e97dfc97d,0x8309f27df40b0a7d,0x7df23a7df322e3df,0x7df537df26b20223,0x33894df22002293,0x421567df412c0330,0x377df41ed7df45c0,0x421b77df412c221,0x7387df450f7df45c,0x4df1078df57b4199,0xe044e00c40407b29,0x20b00800404eb840,0x8df888df112d88df,0x98df4199205c0198,0x8a8df0144025c1d,0x41e04000c40e04,0xe04400b3e090eaf4,0x3030e0194df5c0,0x300344111e05001,0xc0e010e03005c330,0xf5f8df00ac050400,0x4df4e0301100af8d,0xe0403305c0030339,0x40342e040e0140,0xdf12df8df2fc100b,0x10030e84df201cf8,0x304403111e0530e0,0x30e010031e05c00,0x300929df729df0ad,0x9df40b708df00440,0x94dfc49dfb49df96,0x9df349df252617b7,0x521d53b8df1dc167,0x89df2611d79df1d2,0xf2494df1f79df121,0xf4b8df20adf8230d,0x4df92e89df29f99d,0x9df72a9df4520989,0x8df1c30e51e37bd4,0xdf33249df550e35b,0x84e37733fb9dfbb9,0x6b8df5c00110030,0x9df6f9df00dc050e,0x33030300331100af,0x15d55370adf5c344,0x31133b1adf11adf3,0x5c33003594df2e04,0xb2adf1284adf243f,0x4df694df201f3adf,0x252179adf03adff8,0xdf3eadf4212c7adf,0x240b0394df0418ea,0xbdf287dfadf2fadf,0x23c23b24251bdf41,0x21122d6bdf36bdf2,0xf094df594dfe4bdf,0xdf1e300161df694d,0x1ab561223e3df794,0xb25df2994df28242,0x1eb12a94df0e0102,0x3722112242202232,0x37302fe1be212211,0x1229211920209017,0x1a38b3be11e218e2,0x222e0103024425e,0x330e03221e026553,0x1078df57b4139100,0xdf24e3df404b94df,0x2322f94df0112106,0x2120139630e29202,0x2470e211283449df,0xe3df66ab61e39212,0x8100101102110e25,0x80e2812555b3df52,0x7b0e80a4df1a4df1,0x5c1d98df413911e8,0xe5df0b206df44004,0xdf90c560301100bb,0xdf40e90b0b90b506,0xe91e09ca4df94fa4,0xbaf5df0b706df1,0xebeb810156099fb1,0x4dfaceb1e8eb8338,0xfebeb6a4df0eeb8a,0x4df1900499eb7a4d,0xb4dfeb4841eb6a,0x4df85386bc5178df,0xf7b4df02c330dfda,0x4dfeb19004eb5b4d,0x2c0aa]) b3Q b3T b3U rfl (by decide+kernel)
def b44:=[j3::a9s,j3::b1O,j3::e4::c9::W3,j3::b1p,j3::e4::a0q,j3::e4::c9::C0,j3::b0W,j3::a6v,j3::b1s,j3::a9t,j3::b3s,j3::b1y,j3::b1Y,j3::b0k,j3::b0l,j3::c9::a3j,j3::b1a,j3::b02,j3::b0Y,j3::a5L,j3::b0m,j3::b2L,j3::b0U,j3::b0Z,j3::a4E,j3::a4N,j3::a7j,j3::a0t,j3::a60,j3::c9::a12,j3::c9::b0u,j3::a4A,0xc0c0ccc0c0c0ccc::b1Q,0xc0c4c4c0c0c4c4c::b0Y,0xc0c8c8c0c0c8c8c::b02,fL::a4x,kA::b1Z,kA::c9::a1B,kA::a6z,0xc8c0c8c0c8c0c8c::b1P,mL::a4x,kB::b15,kB::b0r,cS::a5i,cS::a5B,cS::a6I,cS::b0v,cS::a6K,cS::a4K,0xcff0c0c0cff0c0c::a4x,kC::a5x,g3::i9::a0q,g3::a2j,g3::a6l,g3::b1q,g3::e7::a0q,g3::k6::a0q,g3::a5R,g3::b1p,g3::e4::a0q,g3::p9::a0q,g3::b0s,g3::c9::a8N,g3::c9::t6::A8,g3::c9::p3::wD,g3::c9::cH::wD,g3::b0P,g3::c9::d0::H0,g3::a8q,g3::a7j,g3::a0t,g3::a60,a7R,g3::c9::d3::N6,g3::c9::d3::a2k,g3::b1l,g3::c9::d3::gJ::wD,g3::c9::d3::A6,g3::c9::d3::H0,g3::c9::a0A,g3::c9::d3::A2,g3::a4A,a7U,aD::a4x,aD::a4z,a7u,i9::b3t,i9::b2y,i9::b1j,i9::e2::c9::H2,i9::e7::b0t,i9::e7::a6f,i9::b1q,i9::b1n,i9::b14,i9::i7::a4z,i9::b1K,i9::b0W,i9::b1s,i9::b1E,i9::a6g,i9::b1x,i9::a5g,i9::c9::d0::bI::wG,i9::c9::d0::aK::wG,i9::b1a,i9::b02,i9::a6d,i9::b0Y,i9::a8s,i9::b3u,i9::c9::d0::a39,i9::b0U,i9::b0Z,i9::c9::d0::b0::xY,i9::a4E,[i9,c9,d0,b0,pC,b6],i9::a4N,[i9,c9,d0,b0,fI,b6],[i9,c9,d0,b0,jL,b6],i9::c9::d0::a3N,i9::c9::d0::b0::R1,i9::a44,i9::a4G,i9::b12,i9::a5a,i9::a40,i9::b1G,i9::a5Y,i9::b3v,i9::b1l,i9::c9::d3::H2,i9::b1H,i9::d0::a3N,i9::a4A,0xf003f000f003f00::b2C,0xf005f000f005f00::b0Y,0xf00af000f00af00::b02,0xf00afaa0f00afaa::a4x,hD::a6l,hD::b0P,hD::a4z,eX::a5R,eX::b0P,u4::b1j,u4::b1q,u4::b1p,u4::b1y,u4::b1E,u4::b00,h4::b3t,h4::dE::a4x,h4::b1j,h4::a6l,h4::b1n,h4::e7::a0L,h4::b06,h4::b3r,h4::b0W,h4::b1m,h4::q4::a4C,h4::q4::a4y,h4::c9::a6X,h4::b1a,h4::b0Y,h4::b00,h4::b0P,h4::c9::d0::b0::X0,h4::b2K,h4::b3k,h4::c9::d0::a1g,h4::c9::a9U,h4::a4z,h4::b1l,h4::r4::a4y,h4::b1H,h4::b13,h4::a4A,cT::a5R,cT::b0P,hE::b0P,hE::a8q,z0::b1J,z0::a6l,z0::e7::a66,z0::b1L,z0::b1Y,z0::b0P,z0::a4z,kE::b0P,v2::a7r,v2::b1a,v2::a4x,v2::b0P,v2::a4C,y2::a7r,y2::Z5,y2::a4x,y2::Y7,y2::b0x,kF::Y2,kG::a4B,fY::a4x,fY::b0P,0xfff0ccc0fff0ccc::a4x,mM::gD::Y1,mM::b2e,qW::a4x,qW::a5t,fZ::a4x,fZ::a4z,s6::b2B,s6::c9::d0::e9::wG,s6::a5g,s6::c9::U8,s6::b12,s6::c9::e9::C2,s6::a5a,s6::c9::Q2,s6::a01,0x2020aaaa2020aaaa::X8,0x2020f0f02020f0f0::a4x,w5::a4J,w5::a4U,w5::b1c,w5::b0U,w5::b1d,w5::b2a,w5::d0::a6L,w5::b2E,w5::b2M,w5::a4F,gA::a4O,gA::d0::tL::zU,gA::a4y,gA::Y0,0x2222f2f22222f2f2::a4x,rC::a4y,iJ::a4O,iJ::b0S,iJ::a4y,0x2f002f002f002f00::b3m,0x2f222f222f222f22::a4x,0x3000f0f03000f0f0::a4x,aB::a5y,aB::a9g,aB::a4J,aB::a4U,aB::b1d,aB::b1I,aB::c9::a0M,aB::a4W,iK::b0P,iK::a4z,iK::a5k,0x3030fcfc3030fcfc::Y1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6r:LevelN true b3P 6 b44:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 4984 [0x5eb88330eeb330df,0xf0eeb5b4df88eb0e,0x330dfea4dfeb1b4d,0x31e0b306b5400b99,0xf6beb0e5eb6b1e03,0xf041eb7b4df18a4d,0xb99a53df2ceb2b4d,0x2e01e40b43065000,0xb849063df400ebeb,0xda4df002c80080b0,0xfd3b4df44ac2c8,0xcb4df19f08df0b99,0x40b400d1df0b4df4,0x1b4df40e12b4df1e,0xf49a4dfebeb7a4df,0x114eb1e49443b4d,0x100114710e411465,0x1415a4df4b4df41e,0x8df20478df21140e,0x58df2012eb101234,0x20678df2eb0e0125,0xadf440eb012368df,0xdf11446a8df1e49c,0xe4fa4df94114f98,0x110030050e434115,0xb4df530103440900,0xe4552e40150e035a,0x544514151c6f4000,0xdf1159df3acadf85,0x4100b10359df00b4,0xe4329df0b2e43,0x78df9449b4df3114,0xbad58f29df2e5387,0xa99df590e5113ebe,0xa9df41070789df07,0x9df10990f89df093,0x78df3410900b094a,0x578cb9df74e53388,0xf2592e538ba4df1c,0x6c9df74e5328978d,0xd6fcb4df8ebbc578,0x31d1df80e592e53,0x13940030e0900210,0x5031135bb4df530,0x140c0a78df400301,0x22adf0c06b0500e,0x4df414543004310c,0xb56b4df531a1f3db,0xf16b5113914a4df6,0xe1a4adf1fcfcb78d,0x84df9010100e1fc1,0x78df150e1531e14e,0xca4df69c6565116c,0xf0b001e10e5344dc,0x4df13b4df00b8bad,0xc43b40e14165609b,0x11e41e1e6bdf1413,0x401e19c0e1db4df9,0x51411e42d1df1100,0x23014304413505,0x2002030e23c4df02,0xfb4c4df0fb406556,0xbfb5c4df3344ebeb,0x35445504412c4dff,0x44390e4040441553,0x393930356c4df530,0x5a2e454404044355,0x25014a494504036,0x5402002030e25020,0x8eb65140f789df10,0xe53380df7c4df55,0x43430e1335110156,0x10358c4df53011,0x40e041e01135531,0x40340e0494946454,0xe43464543003e40,0x31e0278df300339,0x6635ac4df533042e,0x3fc0303940e09393,0x533003e3030e78df,0x43432e034390e465,0xf44031e0655300e3,0x4ab449404044bcad,0x5446460400e31e49,0x10062442439e3df4,0x110010550100100e,0x40e051651151166,0x5df0503f4df50eb,0x4df6b51e0505010f,0xfc4df55ec5564f0d,0xe05051e010e056b5,0xf4df5001100eb040,0x6b50010015df0503,0xdf55ec5559f9d4df,0x500104fe056b58d4,0x511eb41454eb15e0,0x4540045e0224017c,0xb0080414ce4df18,0x42c430e0eb0e022c,0xb4544143e0432020,0xf446b0014115df16,0xb04dd4df163df407,0x404456b46b6b4406,0x5df1545e4df440e1,0x50e474f452e41421,0x40404ed4df263df,0x80e5eb81e010eb6e,0xe0eb01ebde4df10e,0x42c008eb1e4df880,0x404430e06b54002,0xbeb0e5eb6b2e0334,0x1eb315df1fd4df6,0xf2ceb2e4df6b6b0e,0xb06b02c0e4df363d,0x4cd4df56b0e530e6,0x5545eb16b415df14,0x53e4df55eb4e4df4,0xe042e04040e056b,0x5481e0104017f448,0xb0081631df414,0x406e4df40eb1e032,0xa78df46e4df4eb40,0x46b0e069f446b2e0,0x463df41731df4145,0xe05f4dfee047e4df,0x5df50e0134145430,0xf04fe0185116e0a1,0xdf1e0f15df0305d,0xe12e05001e145423,0xf1904015a9df2242,0x4df3d1df11041e4d,0x1011e080058040ae,0x14eb4eb1ee4df01,0xf5851e80e13e012e,0xf411e4df4005cd3d,0x1e1be4df0401ee4d,0x401141e14113b44,0x341545448480e101,0x30e002adf002100,0x15df53013c15df30,0xdf00301050311359,0xe130c0a78df6e4,0x32adffe4df06b05,0x5530e05f4df3318d,0x1f3d15df0f4df16b,0x5b15df52f4df531c,0x31f4df11bd4df6b5,0xdffcb78df16b50e1,0xf4df1e175adf1ef4,0xdf0e4df010100e17,0x4dfdd4dff84dfaf4,0x56f4df0e1536e18f,0xf84df151e18d4df5,0x10e4dfb84df7e4df,0x55fc4df0e1ff4df1,0xf2e1bf4df119f4df,0xdf00e1f15df1305d,0xf4df11ed4df553e4,0x2e530e155e154e1c,0x84f125df4eb46b00,0xf5517d4df6b51515,0x16b515df10056f4d,0x4df425df10002adf,0x1001ef4df7f4dffe,0x199adf244256b010,0xdf42e4df87adf040,0xf4df0f4dff2f4094,0x40705df8d1df1108,0xb0050500e56b56b0,0x5590df525df4eb46,0xf1e517d4df6b5151,0x5df10059f4df563d,0xe02040200216b61,0xf4df04d1f4040022,0x6b4af4df6b401005,0xfe4df06f2df01050,0xe1010cbcb32adf1,0xb11925df1815df00,0x4df11663df14eb4e,0x1ff4df005df0e1bf,0x905dfa05df6b6b3e,0x94df005dd3df56b5,0xdf10f4df2e4df440,0xdf14805df0401815,0xe137f141143b44e4,0xe1cf4df11763df1,0xdf46b0e101305df4,0xe06b104154544c05,0x1400eb110013e011,0x10100505df00e16b,0xc0e1c15df015006b,0xdf1425df13c3b3b3,0xbdf444d4df1e1f6b,0x1e1d15dfc15df1b4,0xe15df01e1863df,0x19d4df3b3b125df1,0x4225df1b5f168f1e,0xae3df325dfad4df4,0xd4df1d15df1f2f1,0x925df11525df3b3b,0x1625df443d4df0e1,0xf025df8e1963df1e,0xf725df3e1011f15d,0xf11be3df3b44825d,0x325225006200237,0x89df101105005055,0x7f635df6553106f8,0x420e56562e56534,0xf15110510500e532,0xf735df56150fc8ad,0x4df6b55135df3589,0x261df5235df2e57d,0x6b0e53061bdb30e5,0xfd25df655637d4df,0x52e3335dfa0f435d,0xdf3835df535df365,0x6b361e53035dfc90,0xc19e5df2456566b3,0x26df2410f26df073,0x6df796df24b3f61b,0x35df3c666df04056,0x552266266ce3df6a,0xa35df66bca665533,0x5dfa427dfb3fa33a,0x7df38bc530d7dfc3,0x7df3d7df6b53022d,0xf05377c35df07903,0x563c1177df105d7d,0x41877df4407d7df0,0x18dfccadfec5560,0x23465050e7545df9,0xb7babab7b6505304,0x5a38df938dfabab7,0xdf5245df5e35df1e,0xdf46633557799935,0x56055798df040f28,0x6f8df05052e03040,0x599f345dfac50510,0xe33e59ac1e5050e0,0x25573630e53ec351,0x58353ec35393e355,0xdf289df3dcadf735,0x53489df7c35df845,0x19df33519dfa2233,0x995353a045df4ea7,0xf5050e03053589df,0xe5300ad5050829d,0x537945df30423459,0xa9df56104016a9df,0xdf569a90099df097,0x225690399df098a9,0xe535565a5775355,0x7533e538788df356,0xe5355d35df51c51e,0x5655355112256770,0x3e528a2575355776,0x1e57765a8a51e753,0xaa7a3a55aa570e53,0xe57ec750e7a67676,0x5a51153552255330,0x939df62575355776,0xf056aaa35dfa45df,0x52aa256057bba39d,0x1a3e9df1530e511,0x300b05a0e5355a50,0x107f9df050e05010,0x950e055dc5b35df5,0x5110e534433061e5,0x5d50015d21adf153,0x5ec1e50057f445df,0x501020a25bbfaf0e,0xa5001073adf050e0,0x5950e05505a545df,0xa0104adf1017adf0,0xaa258d4df65645df,0x5001771530e51152,0x8adf570e531e577a,0x4253845dfa945df9,0x77adf0401a9adf24,0x31e52256a3ca45df,0x531e5aa45df56565,0xeadf2eadf141145a,0x7707345df0bbbb19,0xbb71fadfab7ab7ab,0x7766ab61e7c5f779,0x3c3b3b31bdf113ca,0xc07bdf46bdf3c13c,0xdf94bdf443c113c3,0x45dfbbbb9d4df445,0xb083df3b3c000bf6,0xf3cbbbb9bf845df3,0x5335353015aade3d,0x2011020020e3a2,0x22401ea0a4032262,0x19a9df2404451e0,0x10204258c45df904,0x10d8adf05220e050,0xb05005ac45df40e0,0xd45df00102c2e040,0x9fe45df02c1180e5,0x39df0401aa9df24a,0x560055df1e45df14,0xf5b7c133244d17df,0x8df0527df4247e7d,0x7f7df2c2008df29,0x58df20d88df26b8b,0x101f48df358df26,0xf40101340b304234,0x29df809df40b528d,0x4a75df12412474c4,0x5df40e104041e1df,0x32244e17df0e40ef,0x7c402e1df4a75df3,0xdf5e0200240ee3df,0x4f400a55df044865,0x3f27df40b8e7dfa,0x3df8093e1df855df,0x955df40b4065dffe,0x4f1e4000e49855df,0x65df01240e12204a,0x11ed7df4e1dfd0f1,0x1df0265df1377df4,0x208dfa18df1d0f5e,0x1dff65df4475df32,0xd88df20f3df8906e,0xdf00c65df2fc1120,0x5df41212f88dfb55,0xadf1f3df4e55dfc5,0x675df12948df12fc,0x47e1dff55dfd55df,0xaa8dfca8df1208df,0x9e1df4375dfba8df,0xaa8df1312f3df840,0x3032f855df775df2,0xa8df30adf94f3df8,0xf430490875df342b,0x9df969df40b708d,0x463f4975df919df8,0x5df31241215f3df4,0x115f3df84032f4a7,0x5df44e29df1a9df4,0xa9df454974df8066,0xdadf5f3df339df2,0x5df31ca8df40adf2,0xf8e3f032f955dfb7,0x3df84c75df296f3d,0xdf4a18df14032f8f,0xbd75df30adf140a,0x29f3df80b02f1df,0x52adf00110020011,0xe2006050e062adf,0x75dfa55df041e010,0xf1df1e0b65df03fa,0x4431272adf121123,0x2af3df6b40abf67f,0xf4d75df910dadf41,0x4114bf3df8406f1d,0xf04418eadf1eadf1,0xab40b47f1df0d65d,0x1df7dfadfdeadf47,0xe1d75df4d4df88f,0x421bdf11bdf275df,0xfb75df13c3b3b3c4,0x1775df2d6bdf36bd,0xdf175dff8f875df1,0xf00561df575dfad4,0xdf9f1dfc75df775d,0x1f4875dfbf1dfaf1,0xfcf3df975dfa2f44,0x102c4e040b067f03,0x385df0e8f75df800,0x8b9f085df02c61f,0x85df130401412490,0xdf124580285df100,0x44485df1304015a9,0x40585dfdf1df1101,0x685df41485df4580,0x3b441e1585df0401,0xe1010401141e1411,0x9a6df41545448480,0x27df01c503c36df,0xfb2fd85df551e022,0x39877f885df0785d,0x42ae7df0955e85df,0x8df2a85df0287df4,0x5df0052468df2039,0xf85df30401ab2498,0x204258b2f0885df,0xe010db05010e0501,0x5e0ff85df785df0,0x9df2456bff1df050,0x2df4095df304019a,0x95df110e01584000,0x13131e10010a5df9,0xdf1e1730e137330e,0xd95df102df1e17a8,0x95df1e10210e0127,0xa5df06556200200a,0x799595df1e101220,0x2117134e10a5df17,0x5df102df1e101241,0x1a5df213a5df27e9,0xf12a5df1122b95df,0xf895df695df14a5d,0xf95df332e177795d,0x133df3dfef3df77,0x11e01331010e010e,0xf0039ba5df371710,0x5df0087784e03b5d,0x24429e083734e04b,0x556012e011e01010,0xfa5df19009015e06,0x10e01007075e013,0xa5df9ca5df917710,0x1e7da5df00e108,0x11e77a5df00e1011,0x7703e101010101e,0x71e0900901011e,0x78875e03883017,0x73cb5df34e0db5df,0x5030012142016ae0,0x613165b31161e101,0x40ab500501102112,0xc5df1221055ff3df,0xbfb5df3399eb5df0,0xdfab1c5df341233a,0x5015100624423ff3,0xe566510010110500,0x4004f7df0465560,0x90e049443f7df0c,0x40e044ac4a8df34,0xe0414916454042e,0x4043e01040090034,0xe04090e041491647,0x110030e102002340,0x131e133110016553,0xf131011240211371,0x13110165531175ad,0x3cb1132e15c5df13,0x5535536b51001511,0xc353398e3ac2e5ac,0x54a4df3ac353536e,0x3440939393935599,0xac7f8df153550110,0x9fad5dfac553ac51,0xc592e53ac2e56b5c,0xc55ac3ac0d5df35a,0xc539ac2d5df90e5a,0xd5df2e3fc5dfac5e,0xc5398a0df3bd5df3,0xfbbec5954a4dface,0x531551593935441d,0x3e3ec2e5ec5536b5,0x556b33cd5df1e3ec,0xdf3ec35bb39d5df3,0xd5df3661dfec5bd4,0x535110e53443bb37,0xd5535ac15d31adf1,0x7e5356bb4fdd5df5,0xd5df355d5bb761df,0xfbbec55ec0e535d1,0x5dfec1e3bb5d4d5d,0x3ed5df5d5df3ecfc,0xf3ecbd4dfecbbc4f,0xdfbbec5bbbb36d5d,0xe5db55636a35861,0x2e30e6db6db6db36,0xbbd9f3fd5df8d5df,0x35bb5bb5ec6b5ec3,0x102fe000fe26b36b,0x3110031e1024421e,0x1e13120026630e53,0x6362e3db60e31137,0xe4363bb60e373bb3,0xe4a474646484adb1,0x6a9dfdb46a4644a2,0x9adf39e5df42427,0x424244db24020244,0xf41243c34242db24,0x43c8e5df321442f8,0xb65bdf443b41742,0xbf4c0e40b0e47744,0x22024a43b48e5dfb,0x4916474221e02420,0x221e024220200e21,0x440e211214916474,0x33110100e1211e2,0xe201e27474464604,0x3037e100110e217,0x41e1024421e10101,0x4120024543122100,0x42122440e211211,0x202200e244646330,0x1242426149220024,0xe30042122410e21,0x21e02002445220e4,0x400401a414225200,0x110031e10244200a,0x373311001030e530,0xe36323326363113,0xe040e069361e3939,0x30b632e0331e041,0x60e362e3831df0b0,0xa3669361e3739363,0x70b4c71e64468a44,0xdf60b0e64840e60b,0x6010101601017ba9,0xdf1e011e0110e010,0xe0611e00b0b1be5,0x10b1e010e0110e01,0x403344200611e00e,0x12402760310110,0xe10e010105032e01,0x50e0900130110e00,0x170ce5df11e0101,0x6556ee02c5df7e01,0x1e15e01e1]) b3Q b3T b3U rfl (by decide+kernel)
def b45:=[mR::b0P,aE::b0W,aE::b02,aE::b0Y,aE::b0U,aE::b0Z,aE::c9::a91,mS::a4x,gB::a4x,t4::b3q,t4::a5y,t4::cU::a4x,t4::b1y,t4::a9g,t4::a4J,t4::a4U,t4::b1k,t4::a4M,t4::a5q,t4::a5A,t4::c9::a0M,t4::a4W,iL::b1k,iL::a4M,0x3333030033330300::b1c,0x3333110033331100::b1d,0x3333220033332200::b1I,dE::b0W,dE::b0Y,dE::c9::d0::a2d,dE::a4U,rF::a4x,0x3333cccc3333cccc::Y1,0x3b3b0a0a3b3b0a0a::a4x,rG::Y1,rH::b3w,rH::c9::cK::zX,dF::a7O,dF::i7::Y2,dF::a6F,dF::q4::Y2,dF::c9::d0::i5::wG,dF::a4S,dF::a01,0x3f2a3f2a3f2a3f2a::a4x,0x3f330f003f330f00::a4x,a7z,kI::a4x,0x3f3f3f003f3f3f00::a4x,iM::b1A,iM::c9::a32,iM::a5a,mU::c9::a2f,mU::a2f,0x4040505040405050::a4x,0x4040cccc4040cccc::a5i,hF::b2j,hF::a4B,hF::a4x,0x4050405040504050::a4x,0x40f040f040f040f0::a4B,iN::c9::s2::zU,e2::hH::Y1,e2::a5f,e2::a7w,e2::0x44f444f444f444f4::Y1,e2::mW::Y1,e2::kJ::Y1,e2::iP::Y1,e2::e7::c9::bZ::zU,e2::e7::c9::bA::zU,e2::e7::c9::z5::wD,e2::e7::a62,e2::e7::a5W,e2::e7::a75,e2::e7::a59,e2::e7::a9G,b2A,e2::e7::a4W,e2::e7::a7Z,e2::e7::a45,e2::e7::c9::B8,e2::a76,e2::e7::Y9,e2::e7::X9,e2::b14,e2::w7::Y1,e2::fA::Y1,e2::aT::Y1,e2::k6::a6K,e2::k6::a3Y,e2::aM::Y1,e2::i7::b0z,e2::i7::a6s,e2::i7::a62,e2::i7::c9::aF::wK,e2::i7::c9::a0j,e2::i7::c9::J5,e2::i7::a5A,e2::i7::c9::a2S,b2y,e2::i7::a4W,e2::i7::a6e,e2::i7::c9::I9,e2::i7::X9,e2::a9y,e2::u6::a4W,e2::bC::Y1,e2::w9::Y1,e2::w9::a45,e2::nE::Y1,e2::l3::C3,e2::bQ::Y1,e2::e4::a5W,e2::e4::a59,e2::b3e,e2::e4::a4W,e2::b3o,e2::e4::a45,e2::e4::a4Q,e2::b0W,e2::a79,e2::e4::Y9,e2::a9f,e2::bE::zU,e2::b1s,e2::b0z,e2::cU::zU,e2::eI::Y1,e2::q4::a5A,e2::q4::a4W,e2::q4::a6e,e2::q4::X9,e2::cG::a45,e2::c9::s2::zU,e2::c9::nP::zU,e2::c9::nQ::zU,e2::c9::nR::zU,e2::c9::s3::zU,e2::c9::dH::zU,e2::c9::bA::zU,e2::c9::a2f,e2::c9::0xb0b00000b0b00000::zU,e2::c9::z5::Y9,e2::c9::z5::X9,e2::c9::z5::Y4,e2::c9::cV::Z9,e2::c9::cV::X9,e2::c9::cV::H2,e2::c9::bR::zU,e2::c9::aF::a2n,e2::c9::aF::X9,e2::c9::aF::zW,e2::b0k,e2::c9::hI::zU,e2::c9::hI::Y4,e2::b0l,e2::c9::iX::zU,e2::b15,e2::b1P,e2::b1Z,e2::b1a,e2::b02,e2::b0Y,e2::b1Q,e2::b2L,e2::b3x,e2::b0U,e2::b0Z,e2::a4E,e2::a4N,e2::c9::hJ::zU,e2::c9::a2X,e2::c9::oB::zU,e2::a7j,e2::a0t,e2::a5T,e2::a60,e2::a7W,e2::c9::a6L,e2::b0r,e2::c9::a1f,e2::c9::a1B,[e2,c9,i5,b0,hP,c8,b6],e2::a6K,e2::c9::i5::Z3,e2::c9::i5::X9,e2::c9::a0d,e2::c9::i5::A2,e2::c9::a4a,e2::c9::hN::zU,e2::c9::a93,e2::c9::a0e,e2::c9::Z8,e2::c9::a5C,e2::c9::a20,e2::c9::a1P,e2::c9::aC::Y4,e2::c9::b0::lC::wD,e2::c9::b0::uK::wD,e2::c9::b0::hP::wD,e2::c9::b0::t2::B0,e2::c9::a94,e2::c9::b0::t2::zZ,e2::c9::J7,e2::c9::a4b,e2::c9::a14,e2::c9::b0::lH::wD,e2::c9::a1n,e2::c9::b0B,e2::c9::b0::oW::wD,e2::c9::b0::y8::zV,e2::c9::b0::y8::wI,e2::c9::b0::y8::wJ,e2::a2m,e2::c9::a5P,a8X,e2::a9h,e2::c9::a1b,e2::a6x,[e2,c9,b0,c8,vB,b6],[e2,c9,b0,c8,pB,b6],[e2,c9,b0,c8,vC,b6],[e2,c9,b0,c8,pC,b6],e2::c9::a12,[e2,c9,b0,c8,aV,b6,d2],e2::a9G,[e2,c9,b0,c8,jK,b6],e2::c9::a1Z,e2::c9::a2t,[e2,c9,b0,c8,fI,b6],e2::c9::a0D,e2::c9::b0::X2,b3j,[e2,c9,b0,c8,j2,b6,k1],e2::c9::b0C,[e2,c9,b0,c8,vO,b6],[e2,c9,b0,c8,jN,b6],e2::c9::a2P,e2::c9::a6M,e2::c9::a1M,e2::c9::a23,e2::c9::a0C,e2::c9::a0E,e2::c9::a39,e2::c9::a4c,[e2,c9,b0,c8,b6,k1,d2],[e2,c9,b0,c8,b6,k1,dO],[e2,c9,b0,c8,b6,k1,i4],[e2,c9,b0,c8,b6,k1,pT],e2::a7Z,e2::c9::a0z,e2::c9::a0m,e2::c9::a0V,b1j,e2::c9::a7s]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6s:LevelN true b3P 6 b45:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 5147 [0x3dadf5633b040542,0x8dfe08df9718df2,0x1c39df124dadf713,0x35dadfa659f09df3,0x653f19df31e39df1,0x9ca9df2f7df6dadf,0xdf27dadf91199df1,0xdadf91499df19ac9,0xdf602df3bde8df58,0x322a0e1221120fe5,0xf5dfaa5e10220300,0xe102442a2f5dfa11,0x5df01001005f5df0,0xf5df11001080e57f,0xf21646df20e80e14,0x22e650b5c302736d,0xd66388369295b7df,0x21898df266966960,0xdf210206012f28df,0x49cadf40b0012758,0xf330b46a8df40b0b,0x600b00b1e00bc78d,0xe0b100b00bd4f0b6,0x6737c98df3931df0,0xe676696bb3e63783,0x6ea8df78767a4471,0xe60b0b70e60b441e,0x8c00802df764740,0x8c28cd98df25601,0x8c0088c679df82e,0x7b3df9f5df008c3e,0xb449779df330b944,0x5ce98df9090990b0,0xf05c000b8df05c00,0x100b0e05cdc6b8d,0xc911f98dfed2df2e,0xb0b1af5df2e019,0x8df110a8df00611e,0xe00e10b21e015bfa,0xf0108c00220e0611,0x8c28cd98df25bf5d,0x8c0088c879df82e0,0xb3dfcf5df008c3e0,0x6106160466011e08,0x41df5df43b144126,0x1474601414414400,0x647464840b4e413b,0x443b44df5df0e4a4,0x902df4c40b40b40b,0x32240e1220e1221,0x4941e10220454640,0x118c5df3e140e174,0x165569009004e100,0x1121e1010105061e,0x65561e0220e05c22,0xe05c3e05c000e200,0xdf16553ee0bc5df3,0x510516515e013206,0x355635ec58e35e53,0x468473995335638,0x340e04049494043e,0x4300404400e461d4,0x65a8df3853392e43,0x41e0ec030e030363,0xa3003941e0393930,0x30035ec5300e36,0x3033685439433443,0xb4032e031e033434,0x441b8df4ab44646a,0x401e4944944306df,0x463443430400e340,0xe0db6db63005db4,0xa0df3306df434003,0x4bb4bb4ec00ec34d,0x1001011024420303,0x5a2e41a410242004,0x51516565e024426,0x5df5650e053e051e,0xc5df6a8df606dfae,0x4b001406dfdc5dfc,0x506df9001b16556,0x6df165569194df0,0x65109010506187f7,0x1001004114021121,0x4944022045544664,0x334906df4806df0e,0x1006100101102442,0x5566565650660015,0x40407b79df4a8df8,0x112e0550e04f7df,0x44a78df4431e491e,0xadf413a8df5d4455,0x1e0441144c1adf41,0x961df4330e03443,0x4145b47c7e011011,0xfb4145b461e0197f,0x45b47c02fe011e01,0x415b5b17e0197f41,0x44554434040e1404,0x49431e4004494066,0x4916474042e041e0,0x5b007d6df940e041,0xe01b06dfc06df006,0x124420e06e6df030,0x5e066352a6df5330,0xc06df00d06df001,0x1024420e01303303,0x6630e533010e010,0x13001001303014e,0x44540340110440e,0x421e00e32e414910,0x30030137c15e0324,0x1443cadf4431e030,0x343434003344344,0xa3fb0d6df3212240,0x32202121e1afb8b,0x316df20110151610,0xd6df03011e2416df,0x6d6df02e6df2e0c,0x24127d6df07e6df,0xdf716df1e065561e,0x56366b3252200516,0x202525b66f6df665,0xfa86df1051030032,0x6df60e2916df2136,0x5005050093df62a1,0xdf7c15e024125b00,0x42160e1060e01450,0x5ba0e10150300121,0x6df62e161a02df16,0x50300324121155bf,0xe10400e61c100105,0x204451e161513141,0x2041b86df0727df4,0xe0127df0040e0404,0x6b34340202202020,0x246846df64576df1,0x14776df1227df014,0x10827df4241056df,0x23df2465b14086df,0x615465927df05308,0xe022e0204644244,0x214b86df164540e2,0xdf637df102424220,0xdf4346df896df127,0x4144244446df1c86,0x46df4545ba96df20,0x27df004041e03245,0x20c0400227df009,0x1400a7f4923df402,0x637df6b2e0220e0,0x142b6df16454225e,0xa61df4a63df40e04,0xdf0400460e4225e4,0xf4224004bcbc4ab6,0x4145b223e414803d,0xf0e4004330400114,0x7df022204df4104d,0x101103e37df30d4,0x23f16df2130226df,0x6df0e2100165533e,0x62650601135b2202,0x622137c160043e23,0x5001101037c632,0x86df164542002001,0x76df1f0f4540014c,0x5660e566426df143,0x2df7c66225b61e35,0x5220021e0542e0b0,0xf4540014d86df124,0x11d36df04f67dfe4,0x977df132826df5b,0x86df1313001c67df,0x7df140e101044613,0x12610020202414d6,0x276df14277df3112,0x202311926df1131,0xf5c0312121210012,0x2df1e36df001d67d,0x14211040321301fd,0x2210e26151300121,0xf321f4f4fc1e1031,0xbc67df40e1010305,0x212fc46400441145,0xd36df1e141433f4f,0xe1224442f12e215b,0x30041e145977df42,0x40e130f420026454,0x21e042e030f1420,0x24b86df2645420,0x1040e0e1f4a23df4,0x54246221523002e4,0x21621106054213f4,0x1311e2615130011e,0x6221e636632622e6,0x7c35e21e636630e2,0x6df2110236df07c3,0x615130012e212103,0xc998df310e210e2,0x156df65b12256df2,0xdf30636df2736df1,0xb36df6252650cc2a,0x2c62126585c0322c,0xdf0c128dfe2adf03,0xf2036df996df63a6,0xca36df236df2096d,0x36df2126595c0322,0xf2526503adf032c3,0x4465842936df436d,0x199118df43eadf2c,0x20304df2c44aa6df,0x2020128dfa2e00e,0x123b6df266225522,0xdf2cb63df2c1e00c,0xb36df442da6dfb61,0x6dfa2660e242a2ca,0xa936df2200abc2bb,0x6df4451bdf2ea6df,0x42736df2c636dfa3,0x6df212e2db6df5b2,0x936df836df003313,0x2504df604df404df,0x5b15e09e29e0200e,0x165011044305c01a,0x3013adf3656df044,0xf533112442441130,0xdf44200266354a6d,0x29e02021135b3d36,0x60193df2e65e0be,0x3003244244244363,0x7c61e3644137c122,0xf202f16df016adf3,0x46df44136adf226d,0x6dfe26df46adf211,0xe1146df72bdf2fa,0x26df21225b026df2,0xb046dfa131c26dfd,0x1410447b2545225,0x543122334430e404,0x64a2e40104420024,0x42a4212264003a44,0x2422354430e40104,0x6106011331341200,0x3001145b61242416,0xe16117c65b112152,0xe4536df110e40100,0xfcf5442440031151,0x935df246df12212,0x20024a4a46469e04,0x856df00e1a414226,0x1346df10107aadf1,0x120020e140120102,0x10011015b30e1615,0x1f1f4145b47c9e01,0x10e0122145462002,0x5101131242010010,0xdf0103654421e061,0xe341202c698df2da,0xf10503704df60100,0x46df1c56df16676d,0x4df65b1464243c69,0x4a4262404050e480,0x52e14a00466bca1e,0x2204003a4464a114,0xe10a8df16bc1a410,0xe12014b98df10421,0xdfb98df4115b6fb0,0x36df121240104a98,0x46004fb33115b446,0xa8df4e98df2e1446,0x311544736df1140,0x8df1e50220454640,0x3124262a8df5561a,0xdf0e606600150300,0x106393df055393,0xb8df2e06b8df3,0x33010342420fa8df,0x152e066356a6df5,0x15e010342423e010,0xf39df031e03137c,0x1053830805101013,0x441010544305c010,0x9df101011049df12,0x5c010100b6df311,0xf04410101b6df443,0xad3101058330149d,0x570989df07b99df,0x570807e99df4101,0x6df10109da9df101,0x9ea9df10100b0b2b,0x103b6df90799df0,0x9df71e5388353551,0x2e51c532e5371cdb,0xe538830e2551c55b,0x2255227bc7c9df71,0x55b2e5bc532aa6df,0x11242161060115bc,0xf165b1101503001a,0x545e23e02061d02d,0x10402114e86df164,0x122615130013e214,0xc2e02002320103,0xe030020e02012adf,0xf533013ba6df5542,0x13f86df166357a6d,0xdf0c00e103010503,0xf0c00c05030c070a,0x30e00c4310c042ad,0xb7f3ca6df4140e54,0xfc5dfac5556df531,0xe201ac5113456df1,0x2adf000c0e00c000,0x2998df0e2adf0a0c,0xf2da6df2200e2002,0x5561e04b00c2ea6d,0xe1e41df096df16,0x1fcfc54adf210212,0x3001e1401201020e,0xdf32212115116151,0xadf1a5b5ba3fc16a,0xa6df0e201221fc36,0xc10016556300322f,0xb5df443244baadf3,0x3866df011904df6e,0x1142423030caadf,0x531001035e96df53,0xdf30966df0251135,0xe24b6df3e23956,0x5b35513196df1045,0x30daadf3a66df055,0x35b6df0e42424430,0x3296df1030e23044,0x21e010e010135531,0x11e061510113124,0x3595df0e12100101,0x3c66df0e15ba56df,0xdf0e31135b331212,0xb04dfb56df00695,0x6017a5df010015b1,0x600133424230603,0x423e03035b63055b,0x34e0655300e30342,0x98df1053bdf030e0,0x66df020b6df32e05,0xb6df3e23d56df10d,0x4b86df065532e26,0xf031b6df3e56dfa3,0xdf4412424430f66d,0xdf022065534437b6,0x443023412f8f3066,0x23e010c04dff56df,0x31e065530103424,0x2ad330176df05530,0x5036001505533424,0x25e0105503266df5,0x61513e01566df124,0x6df12423e0106100,0x15b0061513e01b6,0xf42121005b10e011,0x65563e0926dfc66d,0x6542406bfaadf1e0,0xf0a98dfc4bdf040a,0xe2dfb66df424e98d,0xe04df6040e66df1,0x76df2e2df5b1a8df,0x5e09e29e02020500,0x5e05e25e020a15b1,0x410441a5b1226151,0x42334430e4340401,0x1e01013410220332,0x6151002020141242,0x134114340100e100,0x3030220454324231,0x10b12423e010050,0x4badf1150061513e,0x983df8a6df15b244,0xbadf66555b6784df,0x6eb6df65a6df3e6a,0x5b66a83df6363aa6,0x161e15b5b555b65b,0xb0e17c5b11aa1166,0x3663db0e61a84df5,0x76df3663662e35e6,0x7c3663663a26df3c,0x2445badf3c1e67c3,0xdb64f04df445c3f4,0x6646646646646464,0xe64a4a40e6464a4a,0x67ce02df7ca56df1,0xe43badf65bdf441e,0x46df4c3f44836df4,0xdff02dfb56df1e40,0xfcf4f04df7c44f56,0xd16df2a010a5254a,0xa41a5220503a53e2,0xf050746df551c551,0x4242326df553a46d,0x5b55b5501031c553,0x3e2023e02010015,0xf76df00e1a51223e,0x1e76df10107badf1,0x7c5b1212cb6df142,0x5060113110613101,0xb4e042421e0100e1,0x4044211650e1005,0x1a41220403653e24,0x4265b6050656dc0e,0xf3b06501e1050342,0xe541656214056bad,0x44d46df050846df1,0x440202535b5b0202,0x286df02115b5155b,0x212e21221186df10,0x1221516513103012,0xb424244e46df0501,0x2526521e105035b5,0x5325b5e2a050a55a,0x1a515a5a220403a5,0xbadf1686df0a5b0e,0x142aa1586df10109,0xa5b119b6df141126,0x10443e1526210301,0x44644a4a0e40400e,0x5a6df1a40e14d8f6,0x1221424264604036,0xa525b3e2a050a521,0x44241650e1220503,0x65244240e2424010,0x15b9b1a41220403,0xa1a903df586df244,0xeaadf11400a5b424,0x3424265b6050656,0x65500515151105,0xe01786df12425e01,0x100151651010e012,0x5f46df050946df51,0xb0503534242426df,0x425b3b06501e15b5,0xff03df786df56d5f,0x5b396df25040986d,0x2e16df25b0a86df0,0xb15b555b0300e33e,0x6df5522fcf5b5645,0xe342425b07c05b49,0xe020550601550300,0xa596dfa5e05e2025,0xf5656976df6593df,0xe0db022ab3dfbb3d,0x4242b26df796df3,0x50e6793df0e63e06,0x40142100793df13,0x2214410401313e21,0x1242a11060165511,0x1050610301012df1,0xdf0a8df0b98df41e,0x1201114df6424146,0x60166df0e10a8df1,0x62a8df012fba74df,0xdf2a8df9b6050656,0xdf2b6df665660466,0xdf0056df896df09a,0x4c23dfab6df10c86,0xa96df02023302024,0x44db6445656693df,0x7c7c424244661060,0xb6df441252660303,0x6df0156df996df23,0x4e2bb6df256df009,0x66262256560400e3,0xe60300e34e266050,0x93df1450e6893df0,0x2442401044121228,0x446460400e31211e,0x66df42122fcf45,0x42023214df7c]) b3Q b3T b3U rfl (by decide+kernel)
def b46:=[e2::c9::a6N,[e2,c9,b0,c8,b6,iA],e2::c9::a1i,e2::c9::b0D,b1J,[e2,c9,b0,c8,b6,pT],e2::c9::a1Y,a9j,e2::c9::a0R,a9B,e2::c9::b0::aV::wO,e2::a3M,e2::c9::a4d,e2::c9::F4,e2::dH::zU,e2::a2f,e2::a4A,e2::a0D,e2::a57,rI::cG::a45,rI::a45,a7H,hG::a5i,hG::w7::Y1,hG::a4K,hH::Y1,n9::a4x,a5f,eZ::a5i,eZ::a5B,eZ::a6K,eZ::a4K,z4::a4x,z4::a4z,a7w,kJ::a4x,rM::Y1,iO::a5B,iO::b1s,iO::b0z,0x4c4c44444c4c4444::bE::zU,o7::a5i,o7::a5B,o7::l3::C3,o7::b3y,o7::bQ::Y1,[o7,e4,c9,b0,c8,pD,b6],o7::b3e,[o7,e4,c9,b0,c8,b6,cP],o7::b3o,o7::e4::a45,o7::b0W,o7::a9f,o7::b2N,o7::b0Z,o7::a4N,o7::a40,o7::a6K,o7::c9::a2t,o7::a6z,o7::c9::a0m,o7::a4K,o7::a45,o7::a3M,cF::a4z,a7C,mX::Y1,rO::c9::d0::R3,0x5000505050005050::a4x,0x5000f0f05000f0f0::a4x,0x5010501050105010::a4x,iP::b2e,iP::a5q,0x5050404050504040::a4x,rP::a4x,rP::b0S,e7::kK::X8,e7::0x5050ff505050ff50::a4x,e7::a9H,e7::a9k,e7::aN::X8,e7::a5y,e7::fB::a4x,e7::nI::X8,e7::kO::X8,e7::0x8ccc8ccc8ccc8ccc::Y1,e7::e4::a9P,e7::e4::a6h,e7::e4::a66,e7::e4::a11,e7::a6v,e7::a7k,e7::a9t,e7::eI::Y7,e7::p9::a4V,e7::p9::a4y,e7::p9::Y0,e7::dG::X8,e7::kS::X8,e7::q4::Y3,e7::a6y,e7::c9::bZ::Y0,e7::c9::nT::X8,e7::c9::bA::a3t,e7::c9::bA::Y0,e7::b2S,e7::c9::0xafff0000afff0000::A9,e7::c9::z5::A0,e7::c9::nX::zX,e7::c9::0xbfbf0000bfbf0000::A9,e7::a51,e7::a6b,e7::a8r,e7::a4P,e7::a5j,e7::a7P,e7::a5g,e7::c9::a3j,e7::a5L,e7::b0m,e7::c9::d0::aC::zZ,e7::a7l,e7::a4J,e7::a4U,e7::a95,[e7,c9,d0,b0,c8,bT,b6],e7::b3z,e7::b3A,e7::b1u,[e7,c9,d0,b0,c8,vD,b6],e7::b2I,[e7,c9,d0,b0,c8,vF,b6],e7::b3B,[e7,c9,d0,b0,c8,vJ,b6],e7::b1A,e7::b2J,e7::b2N,e7::c9::d0::b0::X2,[e7,c9,d0,b0,c8,vM,b6],e7::b3C,e7::b3D,e7::b3E,b0R,e7::b2L,e7::b3F,e7::b1k,e7::b1e,e7::b1c,e7::b3G,e7::b1g,e7::b1d,e7::b1I,[e7,c9,d0,b0,c8,b6,pN],e7::b1V,e7::b0S,[e7,c9,d0,b0,c8,b6,wC],e7::a4M,[e7,c9,d0,b0,c8,hY],[e7,c9,d0,b0,c8,0xffff5000ffff5000],e7::b2T,e7::a61,e7::a4E,[e7,c9,d0,b0,vF,b6],e7::a4N,e7::b3H,e7::a7d,e7::c9::d0::B8,e7::a78,e7::c9::d0::O8,e7::a6i,e7::a7X,e7::a44,e7::a4G,e7::a8u,e7::a8v,e7::a52,e7::c9::0xdcccdcccdcccdccc::zU,e7::a5a,e7::a40,e7::b3l,e7::b0o,e7::b1G,e7::a5Y,e7::c9::d3::a07,e7::c9::d3::a0U,e7::b1W,b1q,e7::b2U,e7::b1h,e7::b1N,e7::c9::uA::zU,e7::a7e,e7::a7f,e7::a5m,e7::a5v,e7::a48,e7::bZ::a4y,e7::bA::Y3,e7::a42,e7::a7g,e7::a49,e7::a7i,e7::a5t,e7::a41,e7::d0::a2c,e7::a8n,e7::a7q,e7::b2M,e7::a4F,[e7,d0,b0,c8,aH,b6,d2],e7::a56,e7::b3I,e7::a5o,b1n,e7::b3J,e7::a0c,e7::a9b,e7::a5l,e7::a4A,mY::a4x,mY::b0S,0x5050545450505454::a4x,rQ::a4x,0x5050707050507070::a4x,0x5050d0d05050d0d0::a4x,0x5050f0505050f050::a4x,w7::b1r,w7::a5b,w7::0x8c8c0c0c8c8c0c0c::a4x,w7::c9::0xaf000f00af000f00::X8,w7::b1t,b14,w7::b0P,w7::a4C,w7::a5Y,w7::a4z,w7::a4y,kK::a4x,rR::a4x,0x5055505050555050::a4x,0x5070507050705070::a4x,0x50d050d050d050d0::a4x,rS::a4x,0x50f0505050f05050::a4x,fA::b03,fA::b0P,fA::b0X,fA::a4z,mZ::a4x,rT::a4x,0x5151505051515050::a4x,rU::Y1,rV::a4x,0x5454505054545050::a4x,aT::b0Q,aT::a8p]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6t:LevelN true b3P 6 b46:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 4746 [0x1e6db6424256421,0xdfc56df1242aa605,0x993df0e60303112,0x6db0e6993df10506,0xe36642423360606,0x266df33105066050,0x2426050110506560,0x60e560e151505034,0x5050366df5342125,0xdf401044561e5650,0xafcf4504030e4936,0xe05e202e29e02024,0x3dfa696dfa76dfa5,0xf417bdf44cb3df9b,0xb98df446badf698d,0xd23df44a36df4040,0x4600330e42146df2,0x1c1c30e520220446,0x96df5bb46df551c3,0x3526df552e35b1cf,0x1c31c5535b30a6df,0xfaadf4455b55b5b3,0x4b36df45b4040544,0x220e0655b1e4252,0x55a3bcbc325245b2,0xf7e25bbc3a6df5ba,0xb3bc3a5530e2db6d,0x560ebc5bc1e5a5a5,0x5b560e535b5b5252,0xde010055b522525b,0xe01a8a6df11e01e6,0x4a46460afe016611,0x4fe010e01e65e04a,0x7e01f1f4145b47c0,0xf4c4bdf42215b5b1,0xbdf1413c43b42dad,0xf1e10100e100e117,0xe15b0e1ca6dfba6d,0xb6df78f0e1010401,0x6422545446460401,0x4b4641e166466464,0xe6eb6df0e614661,0x4661912df7c1a44a,0x1441a411661d8f64,0x45b6dfa35df5b2e4,0x62247b6dfb12df5b,0x14644149b6df11e4,0x426050517b254122,0xe1561e565050342,0x4c6df454347c6df4,0xe543434314ac6df1,0xf1b35df553134140,0xe01403df5113bc6d,0x2149164740e20221,0x3e21122101024220,0x372210e210016373,0x44210101122120e1,0x46460403311211e2,0x8b3be29e15e27474,0xd6df22021125e1a3,0xe065561e0200310b,0x6df9d6df03cd6df2,0xde5df05e6df2e02d,0xf3008f5df09e6df0,0x334b0c6df1dd6d,0xa13df3e6dfe06df3,0xd6df4e2df005d6df,0xd6df34e6df330037,0x6df3be6df8e6df31,0x300303033d6df4d,0x503dfae6dfed6df0,0x40e200e22e0a93df,0x22025b4ee6df4645,0x3004242240402424,0x2e01332240e26454,0x31e0655300e34242,0x1e24424040221240,0x45446460400e3424,0x1103003de2314df,0x6df2e2131f989df1,0x2e565328f6df222f,0x30e202522565656,0xb0fe8adf11b11030,0x6df22523f6df2521,0xdf6b555f6df3529f,0xb5c61df55b2e5cd4,0xb655636b6b33e25d,0xdf2e25b92f7f6df5,0x530e2af6df5e24f6,0xdf565db65b36b365,0x320e12262112b93,0x11662e1001055030,0x47cde01005165115,0x15b515e01e9f4145,0xc130014110e41040,0x1100e131141e1619,0x41330e1446cf6df,0x33df6df9c3311044,0x21139c3944100166,0x1a5b15e09e29e020,0x7df40e20e0221e0,0x402422029494645,0x7df4300420e4224,0xe21e6332240e2646,0x636631e21e636633,0xdf102c093935e21e,0x7df02092c0218d7,0x2e2929ef6df22900,0x90e269707df63004,0xc26c07df0c5330e2,0x2c26d07df8103622,0x6f07df983adf0362,0xdf22c2ef6dfa07df,0x17df9103307df007,0xdf103007df22c260,0x107df2907df26117,0xdf417df9218df441,0xdf4412417df44317,0x17df517df2429307,0xf0033ff6df292e26,0x855822414df207d,0x2c0abcd07dfa801,0x902c090109fa9dfa,0xc9df7a55835533e2,0xbc32317df1e27bc8,0x7df9abce07dfa3bc,0x50012e03e29bc01,0xf2202e21083adf0a,0x2c61e00c00c2417d,0x19451df2c96b53df,0x7df300e342422e0,0xc07dfa22031e0638,0x517df5e2a02c0abc,0x7df9220403a3bc32,0x40229a907df99a11,0x4036bc244240e240,0x9a07df224a49220,0xdf60400e33e2902c,0x4044221242296907,0x400e34241e244240,0x14df4514df446460,0x3034242606051226,0xcbc33e2669690e60,0x7df9abce07dfa3b,0x30e2617df7e29bcf,0x9a217df99393a3bc,0x50012e00e202022,0xe2020210f8adf06,0xdf02c2c17df817df,0xfac63df2ca2e0917,0x3e22cd61df2ca17d,0xab17dfa5e0be2be0,0x7c02fe010e0c93df,0x1c7fd17df17c5b5b,0xe451e415b5b15e0,0x70e4688df588df43,0x40040e1404433447,0x4114494164455443,0x110031e102442334,0x331e10031630e533,0x2e040e0113133731,0x34041491611404,0xa79df34e4979df09,0x443430e4098df944,0x40e0416454340110,0x1143401104432e41,0xdf1630e414466416,0x54460020391e2398,0x4657df4454224404,0x7df2240a37df0440,0x44020226b6b2e473,0x4c97df484a97df40,0x3221e03e202997df,0x3833922009393838,0x38939322630d3236,0x22330083292230e2,0x2420221155221123,0x2232f7df63221123,0x946484043e020b20,0x180085340e040494,0xe2480e20f17df2,0xe44e2401e4243022,0x918373221e020220,0x123003242200e213,0x23421441471e4212,0x4e42423230e43343,0x6330e4332342496,0xdf40b73fadf2f6df,0x248df55226323714,0x42204f6df3f6df23,0xd93df6b6b32837df,0x2420221155221123,0x224448df45220020,0x4230e2110e242420,0x20022022390e232e,0x9df2233004024452,0x44244109adf3444b,0x14149144025a06df,0xe434664477443441,0x2004020202000e32,0x4840e09003404020,0xe04049494041e06,0x41e0104014910034,0xe090e04043464740,0xe040414916474046,0xf46484221e020940,0xe202888df44b8d,0x4221e020e0242422,0x200e2748b8df4645,0x491649c4043e0242,0x221e020340e04041,0x20214cd8df1645b4,0xf4043e024242200e,0xe04049494647e8d,0x20200c041140e034,0x42441491ac454321,0x2521e43349433402,0x3433432421e45424,0x421e494242321e43,0x35525252ad1e3432,0x39df53932321e39,0x731391221e020055,0xe30330292200e283,0x373936380e363bb0,0x648484e48338393e,0x4437df4474669df4,0x8435e48d7f48482e,0xf4543432e4949464,0xa57479df6154f78d,0x6114652d16dfa454,0xf17579dfa1548553,0xf454616050443f7d,0x6454051779df488d,0xe42615465056154,0x84546441a79df645,0x4a040485531e79df,0x54088df503a454a5,0x5464540503398df4,0xa454536454650161,0x4221e020331689df,0xf242200e21491645,0x42e16df74817c99d,0xf74b89df41d99df4,0x988df3f99df324e7,0x37dfd88df4e89df1,0x8034292f27df2205,0xdf113a9df10db3df,0xdf177a9df0414f89,0x9df300037df74099,0x2415f14199df11ca,0xb88df1141da9df10,0x7470b9df224637df,0x9df24737dfc88df4,0x837df74999df171b,0x1a88df2b9df40342,0x13b9df403398df45,0x5414b9df198df454,0x2398df03398df4,0xa9df38383221e02,0x22937df022e88df3,0x7df28280e200e200,0xe0eb3df8033092f2,0x4949464b79df4043,0x4648434e4340e040,0x5e434413432e4949,0xb9df944f78df4543,0xc551e3432e477448,0xdf933388df550e31,0x40e0393e377331c9,0x474946454041e050,0x553230900340e040,0x30e27393a55322bc,0x23bca5339a32922,0x946454041e05040e,0x2e0900340e040474,0x8008422040c0404,0x4bc9df64041e00b0,0xf7f42200a37df04,0x65e022041147041e,0x20627df199109677,0x454344110e499020,0x1445d9df941188df,0x220b113233432e41,0xb0e2134e9df1a553,0x1130020b0b0e2320,0xf9df931dc550e30b,0x323390303441133c,0x10adf16553220b11,0xb0b0e2320b0e213,0xadf18553221e0202,0xb80e20200e21320,0x419918558095e02,0x44344110e4990e09,0x3432e41491664455,0x411443212120e40e,0x1adf15d454a78df4,0x3433443443242145,0x220b10020e61df43,0x292200e21391a553,0x2611323402645043,0xe213d3adf165532,0xf114e7adf020b223,0x1323dd4df424b78d,0xe21391a553220b1,0x4651468adf129223,0x43627dfd73df46b2,0x20426b0a5342464,0x409adf1645422410,0xbdf442440e202021,0xf20298df20414405,0x342498df4541b9ad,0xe90b1190b9785df,0xb99041991288df55,0xe5336110e3000e90,0x3944030313916630,0x10e680e596898800,0x8899440e89199161,0xe41cadf943424204,0xdf45040045e02402,0x31df40e040446ca,0x4110100100b0b0e0,0xe40404144144549,0x3249119494847992,0x4918474043e02e43,0x100100240e04041,0x1e46dadf60e48411,0x18848241df4040,0xe414414594411401,0x21e0404949240400,0x2004090e04490420,0x16474048e0104034,0x1240e04090e04149,0xe30100137331230e,0xf003c35df3795df0,0x24814dfd27df855d,0x20434430e49331e4,0x4334201e4960e424,0x1441472120134113,0xb7474afadf244204,0xf708df0e4914df40,0xe40b81e471e46fad,0xf4844f12dfd27df0,0x7bfadf44d7f4914d,0x166447744844114,0x48844149101044,0xf988f0ccadf721e4,0x87e00e939322013d,0x147221122fb3df2e,0xe40043301001144,0x885df91dadf4122,0x3e27df383830e21e,0x3df2e802fe0a27df,0x44944bfadf90e40c,0x5bdf2e20022e423,0x2411430032204044,0xdf56bdf413c43b42,0x2e4110e40114427b,0xf46ba55df4004330,0x42201103e244437d,0x418291e21381655,0x13e0985df3398df5,0x102e16454200200,0x23e010010011841e,0x7df0414716454200,0x1101e274741e0b3,0xe291e21001655322,0x1e21e16454221e02,0x7164532201102e21,0x67df47337271e213,0xe21173f37df6503b,0x335101371e211211,0x1e23047df0550327,0xe210016553220110,0xf403132411372212,0xf31122026df1d88d,0xe23227c37dfb55d,0xf3371233e2f88df3,0xe2a14dfd37dfc55d,0x2e21e17553221e11,0x11011e2113711221,0x10e2121101655322,0x1177221e138b1122,0x9130e177fcadf913,0x232e27147dfd55df,0x100165531e201102,0x23e022247df232e2,0x414a89df16454200,0x5420023e025f40e0,0x1e2940e04149164,0x5e21391600422011,0x1e214916454221e0,0x11420021e0200224,0xc0df40414b89df16,0x65542201101e2002,0x3011039a31e21491,0x47df740342836800,0x11310b14df683323,0x16504226b1031e28,0xb32347df2262136b,0x20110200236b636,0xf447df1491655420,0x454241e023e0126d,0x40e040414c89df16,0x4241e024e083c0df,0x1940e04041491645,0x431461645434640e,0xdf53134140e54343,0x1651137c1665647,0xd89df1545420023e,0x535f4541e050414,0x41491645420024e,0x2c850100220940e,0x9a8df00bc5df042e,0x34541e0b47df044,0x10e0947df50e]) b3Q b3T b3U rfl (by decide+kernel)
def b47:=[aT::c9::cH::zU,aT::c9::d0::a1t,aT::a4y,k6::e4::a4V,k6::b0W,k6::a79,k6::b1s,k6::b3w,k6::b2B,k6::a5g,k6::b1a,k6::b02,k6::b0Y,k6::b2C,k6::b3K,k6::b0U,k6::b0Z,k6::a4E,[k6,c9,d0,b0,vE,b6],k6::c9::d0::R3,k6::c9::d0::b0::zB,k6::a4N,k6::c9::d0::W1,k6::c9::a91,k6::a44,k6::a4G,k6::b12,k6::a5a,k6::a40,k6::b1G,k6::a5Y,k6::b3v,k6::c9::d3::C9,k6::a4A,bP::a4x,bP::a4E,cJ::a4x,0x5510551055105510::a4x,0x5511550055115500::a4x,nA::Y1,fN::b0Q,fN::b0T,fN::a5N,nB::a4x,nB::a6i,0x5550550055505500::a4x,aM::b0Q,aM::eK::a4x,b2n,aM::c9::d0::a2p,aM::a4z,aM::a4y,a8K,i7::a7S,i7::fO::Z5,i7::gC::Y2,i7::a5y,i7::w8::a4x,i7::a6b,i7::a4P,i7::a5j,i7::c9::d0::l1::wK,i7::b3L,i7::b2t,i7::b2u,i7::c9::d0::b0::W8,i7::b2v,i7::a4J,i7::a4U,i7::b1k,i7::a4M,[i7,c9,d0,b0,c8,t9],i7::c9::d0::N9,i7::c9::d0::I9,i7::a5q,i7::c9::d0::V2,i7::b3h,i7::a4F,kL::a4x,kL::b1e,iQ::a4x,iQ::b1c,0x5555404055554040::a4x,rX::a4x,u6::b0Q,u6::sG::a4x,u6::b1z,u6::0xaa00bb00aa00bb00::a4x,u6::a8p,u6::c9::cH::zU,u6::b05,[u6,c9,d0,b0,0xf5f5f4f4f5f5f4f4,c8,b6],u6::b1g,u6::b0T,u6::a4y,0x5555500055555000::a4x,bC::a7r,[bC,c9,d0,b0,c8,0xff55ff50ff55ff50,b6],b2o,bC::b0S,bC::a4z,bC::b1h,bC::a4y,w9::b0Q,w9::kP::a4x,w9::b1Y,w9::b1Q,[w9,c9,d0,b0,0xf5f5f5f0f5f5f5f0,c8,b6],b1L,w9::b1d,w9::b0T,w9::a4z,w9::a4y,0x5555555055555550::a4x,a7S,w1::a4x,w1::b0P,w1::a4C,a7T,w1::a4y,fO::a4x,nD::a6f,nD::Y2,0x55ff44cc55ff44cc::a4x,aN::a5w,aN::a4x,aN::a6A,a9k,aN::X8,kM::b0Q,kM::a4x,0x5d5d0c0c5d5d0c0c::a4x,gC::b1s,gC::w6::Y2,l3::b3y,l3::bQ::Y2,l3::sE::a6F,[l3,e4,c9,p3,d0,b6],[l3,e4,c9,d0,0xdfccdfccdfccdfcc,b0,b6],l3::e4::a98,[l3,e4,c9,d0,b0,b6,cQ],[l3,e4,c9,d0,b0,b6,l6],l3::e4::b0q,l3::b0W,l3::a6a,l3::c9::d0::a0v,l3::c9::d0::K2,l3::c9::d0::C2,l3::c9::d0::i5::wG,l3::b0Z,l3::a4N,l3::c9::d0::b0::wW,l3::a4S,l3::c9::d0::b0::wT,l3::a40,a6V,l3::a01,rZ::b0Q,fB::b0Q,fB::a4x,nG::a4x,bQ::b0V,w8::a5w,w8::b0W,w8::a4x,w8::b0P,w8::a4y,eG::b0Q,eG::a4x,sA::a4x,bY::b0Q,bY::a4x,bY::b0S,0x6666666666666666::Y1,0x7050705070507050::a4x,0x7070505070705050::a4x,nH::b0S,nH::a4z,sC::a4x,0x7373505073735050::a4x,0x7722772277227722::a4x,0x7733550077335500::a4x,0x7777770077777700::a4x,0x8080f0f08080f0f0::a4x,bD::b3x,bD::b0U,bD::a4E,bD::a4A,nI::b0T,0x8888f8f88888f8f8::a4x,kO::a4y,0x88ff888888ff8888::a4x,gD::b2H,gD::b1A,gD::b0U,0xa000f0f0a000f0f0::a4x,0xa0a0a000a0a0a000::b0S,e4::nK::a4x,e4::eH::a4x,e4::b2D,e4::b1M,e4::b1f,e4::c9::a8M,e4::c9::iU::A0,e4::b1o,e4::b0s,e4::b1C,e4::b1x,e4::c9::p3::d0::K7,e4::c9::p3::a10,e4::c9::p3::Q8,e4::c9::p3::W3,e4::c9::p3::A8,e4::c9::p3::B3,e4::a51,e4::c9::cK::A0,e4::c9::iX::A0,e4::c9::cH::Y0,e4::a4P,e4::a5g,e4::c9::d0::Q6,e4::b2q,e4::c9::d0::kZ::wD,e4::a8s,[e4,c9,d0,b0,u8,k4,b6],e4::a4J,e4::a4U,e4::b00,e4::b3A,e4::b1u,e4::b2I,e4::b3B,[e4,c9,d0,b0,c8,pD,b6],e4::b1A,e4::b2J,[e4,c9,d0,b0,c8,pG,b6],e4::b3C,e4::b3D,e4::b3E,e4::b3F,e4::b1e,e4::b1c,e4::b3G,e4::b1g,[e4,c9,d0,b0,c8,b6,cP],e4::b1d,[e4,c9,d0,b0,c8,b6,cQ],e4::b1V,e4::b0S,[e4,c9,d0,b0,c8,b6,iB],e4::b2K,e4::a4E,[e4,c9,d0,b0,k4,r2,b6],[e4,c9,d0,b0,k4,lW,b6],[e4,c9,d0,b0,k4,h0,b6],[e4,c9,d0,b0,k4,b6,l6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6u:LevelN true b3P 6 b47:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 4524 [0x411002c5df041e0,0x50011541e0c47df,0x10411411c86df10,0xe14147240e141,0x22df1e1411411401,0x8454004154544001,0xa70b99318df2fadf,0x228df2200cf7df02,0xdf2255242817df2a,0x63dfa6be47df2757,0x28df34649df4a6bd,0x34ee8df47654539,0x404749df056553,0xf0011044ac565423,0x148f8df154341f8d,0xc545456c0df452e4,0x74357df1849df7a,0x1a65457df3219df3,0xf465557df34a49df,0xa9dfad653034949d,0xb9df9bc9df10011b,0x5b9df657df707490,0xe5757df94899df19,0x326df51e75338833,0x651150e311556522,0x745432e465656522,0x1548df50e4652244,0x38831e5258522441,0x225228225521e722,0xf51150e311556527,0x7df561e76522426d,0x255057df422df285,0xf1223abd9df35115,0x522520b0e21a5e9d,0xdf15330035110e5a,0xf0dc1e534410b8f9,0x4234d0adf434a7ad,0xe45d56b654e47df,0xdf154411434c0adf,0xf453e4e47df1461a,0x1df0e45d546b7c0d,0xf1223003511025f6,0x520b2250e21a93ad,0x14adf1488adf0a54,0x3511525ed4df4241,0xe21771223ab6adf,0x414b7adf1a527225,0xb50e31e565357df2,0xdf522526b6b568b6,0xf6b561e58c0df857,0xf4d4bdf44114622d,0xbdf76bdf4122738d,0xdf5e4111e4114437,0xf822df357df3c857,0x1104422450e4557d,0x1471244554230040,0x3e5d35df552e4544,0x26df1e51e7533883,0x102442d35df1e535,0x30e5167df2100101,0x3626df367df10012,0xe01e8e57df067df3,0x745404147121127,0x1123004011044050,0x145457450e414612,0x4a1461645464640e,0x67df561a4145464a,0x6511c22df7c16654,0xdf042c65410425c1,0x56557411900416b9,0xe56561e57655330e,0x4241e023e0775660,0x940e04041491645,0x67df19910967763e,0x4011044990e0907,0x7450e41461211230,0x20e0867df8505020,0x45220023e00e5050,0x474541e050414712,0x2411e0704a67df14,0x1419adf12452200,0x48b4545400867df0,0x14414724110e470f,0x54400cbf74401001,0x7df0041b440e0474,0x6bdfa67df4545486,0x5454500558b04f48,0x22df08b050545454,0x87df2e121221e50e,0x4223322127171314,0x21730e1097df1312,0x7671d677726df11e,0xd770e378367bb6ab,0x6337373826dfbb71,0x23883690d629691d,0x7df2332290e291d2,0x440240e271d12ed,0x42e2643b8df43004,0xc130010140413322,0x1311414114411619,0xe2615b1300101402,0x392931142210e210,0xa31e231e230e239,0xdf0015c041230013,0x928df05e2df12c28,0xdf1032dfe28df001,0x313f5f6300130ee2,0xdfd38df001a28df0,0x7bb6ab7af2df1132,0xdfbb33671d637836,0xe471d330e7373a26,0x474641d4828df484,0x22dbf740b70e470e,0x2377df71d12377df,0xd79df8300308c8c0,0x377df292e28123df,0x411c3dfe67df1122,0x42241fc1610e0101,0x7661e0ab70e14411,0x17722b26df177dfa,0xc1610e01014171d1,0x2e4331441142241f,0x24290e4344e79df3,0x2244a464481e4229,0x5df13197adf13c33,0x47fadfb28df0e403,0x4747ebf740b64474,0x645410010141001e,0xb0b4ec0df0e42002,0x60df44201100b440,0x1410010110440b4a,0x7fc0df0e4200231,0x10441d34f4477df2,0x40e0426454300401,0x40110443392e42,0xd0df0e4200251143,0x777df5410425c450,0xc677df541443042c,0x5414465541442542,0x4004dc5df1e411,0x411f9f2e4f77df44,0x5df143e144d77df5,0xf2e1087df141e08c,0x4549df400e15ce5d,0x11445c3045c04153,0x141141201106e2df,0xe141445f1300400,0x114220e121414794,0xe4144fbf1e14114,0x6642611430040110,0x30033003392e4244,0x23e06440300330,0x940e04249264542,0x412e09a4544b9df0,0x2409adf264542002,0x33446d0df446b1e0,0x124414724113002,0x9df490e400499220,0x5440187df1d545d4,0x438208440e511d54,0x44fe2df7304994df,0x2462211230040110,0x487442447450e4,0x30044110448d0df3,0x187df4424db22112,0x94111e4ad0df4544,0x40cf7224412440e1,0x245220023e047454,0xe274541e05042472,0xc84df587df341141,0x14141414be2a77a3,0x1100e212122a373,0x122117e265563003,0x27292c87df2c26df,0x887df3e10e210e27,0xd26df11e21177113,0x33210e27787df112,0x5df44314141242e2,0x4df4744687df4ae5,0xd84dfb87df91e1d1,0xe11e79e122111e79,0x2df2e11e21177997,0xf7f55df9f87df953,0xe22e7d87dfe87d,0x2165562002011020,0x1097dfe26df12030,0x882422171311772e,0xe2474784432e42e2,0xa797df7388345541,0x738354545454be27,0x4300321512262112,0x560e56652002511,0x222a7df022392e2,0x288221a7df822020,0x1e00e20202230929,0x213e89df165535e2,0x200e200223a7df02,0x920a7df2828200e,0x3e2022030303031e,0xe2030303031e0240,0xf383b97df3030b01,0xb0be2897df3d97d,0xf8e97df80b00b080,0xdf38383223e0e93d,0x2201e802fe093f97,0x200284a7df02c00,0xf164542002204022,0xdd0df40e0414f89d,0xe10042442900800,0x1412002645410010,0x69a7df1751141141,0xdfbb4e3753737373,0x1e37380e36633aa7,0xae7df1735a4df339,0x98b7df6219d7df16,0x9ba7df96ea7df626,0xe23883690d62e292,0x2bc336a4df90e294,0x7df20b7df263b7df,0xe36b7df4e3ac86fa,0x9983393e390e3ac0,0x60d5838620d260d5,0x7df9c9df838620d2,0xdf2ba7dfbb7df60c,0xd51b7dfea7df2ab7,0xf5839da7df20d260,0xa7df2ab7df261c7d,0x7df6c7df9418df7e,0xf91b7df725c7df5c,0xf3c7df25f7df8a7d,0x7df290e290e27c7d,0x102288337a4df9ca,0xc33df0da6b011001,0xa0da6c53df0d6aca,0xe23b7df60d6fa7df,0xac6b3ac0e23c7df5,0x541df0d938a4df6b,0xd936ac66b7df30d9,0x2661e25e69551df0,0xd6366b30e24c7df6,0x80d86b7df30d0d60,0xe36839071df0d938,0xe383360d3e32320,0x6965197b9df33838,0x3bc5581e296ab7df,0xe2789c9df722355,0xd68ac25c7df3e28,0xdf9aab7df96363a6,0x65e296ab7df69bb7,0xb2ab228380e3960d,0x38dfab6ab6ab6aba,0xc7df4c7df2a38dfb,0xd60d69290e290e28,0x260d3e6228380e30,0x9690e696777df20d,0x6680d8387b7df0d3,0x23003238df1101e2,0xc7df3e21aa3adf12,0x53df0da6bdb7df26,0x29a1c7df9a36b3ad,0x3a6b34b7dfa0da1e,0x7c7df9e29a0c7df9,0x4df6b6beb7df30e2,0x93939651df0d938a,0xb6366b3db6db61e2,0x28c7df3e2622db6d,0xd4df6b6bfb7df30e,0xd171df0d2c7df3f,0x6d62c204216b36b3,0x7df01d7df0220ac6,0x820021e0200208fc,0x114f099df1243522,0xdf80d7df0e02d7df,0x442981e0ed0df3d7,0x171661d100101102,0x7f26df5d7df20023,0xdf3123001423e71d,0x223df5a7df002ed7,0xa4df90e290e295e2,0xf22523df8a7df339,0xf0e7df4ff6df1e7d,0xe14dfad7df22ca7d,0x101101e2ed7df22,0x5323df5666a7df10,0x40e2ed7df299e265,0x2e7df0e27ab21334,0x4dfbd7df224136df,0x23df77a7df1e12f1,0xdf441e2fd7df1774,0xfdd7df99632dfcd7,0x7df2c04210e2024d,0x1129da7df4e7df00,0x3004219122007df2,0xf336df2c20026556,0x3df2c99fd0df5e7d,0x21e0221e0299d3,0xe07e7df249265562,0x7dfde7df2500990,0xea7dfbe7dff17df1,0xa7df300401102442,0xee7df2662219122e,0xff17dfce7df436df,0xdf9e7df0e0dffe7d,0x40033e2921699aa4,0x5039e210b414546,0x201101e216510301,0x2e291e2139104502,0xe204906553220110,0x2201031e20305031,0x320b220203010503,0x4502002011020020,0x8a0b0b10b199df10,0x1102002881e0df0b,0xb0b0490655620020,0x2400301101e20b90,0x65242240e21a411e,0x2112300301102442,0x42645460e5650460,0x6221123003011024,0x11e0101024426526,0x120026630e5330,0xbb86df72825b013,0x3e96df5355920b29,0xe573eb9df31e51e,0x20b20b20b20b2123,0x1224431002e12121,0x1030244292192020,0x3200265530222e0,0x31e12122490e2112,0x2110e20b660b60e,0xe122125523003011,0xb010b100b0655661,0xb0b00b801085900,0x1e10244290990109,0x26630e53311003,0xae7df6160e137312,0x922b7df728df010,0x3b7df138df0238df,0x6668df0100c0e20,0x4240cf7df6505042,0xfef7dfab541c94df,0xdf00b007b7b4536d,0xeb0b2e0320208178,0xeb0e0b04ebeb0c0,0xf00b00990c0b030b,0xb2e042020e06978d,0x480c0440e0ebeb40,0x1000b440b0440eb4,0xc202c400008df870,0x736df2c5b7df5415,0x9e7df31ac5440244,0x39ac3355330e50e3,0xe13009933eb3394e,0x33eb339043e30030,0xe4330e040e130099,0x271df2e43443001,0x9442e90b2e90e190,0x1092e0506df2c0e,0x19916680e796041e,0x90e09941e08f7df,0x130e53311340e130,0x9330330393343341,0x961e311340e13009,0xdf230e0393343343,0xe02e18df6500233a,0xc33041e043adf031,0x3139166331d8df9,0xe131e0330e03941e,0xfac30e533000c030,0x3900343313916b7d,0x30e0430033993030,0xb404034000c04403,0x240e18df67001040,0x355340e133113004,0x9930303943343311,0xe340e1331130e03,0x943340e397b7dfad,0xe3eb64a7dfbc5003,0x81e3663353adfbb1,0x3e3739366335c9df,0x3adf0ba488388339,0x73c9df8a64464aa6,0x8dfa7a769df7668,0xdf884884aaf18df4,0xc9df40b1e844a708,0xf028dfbd7dfaaab4,0x21265017baa4836d,0xdf2528553407df56,0xfcc7df25265619c7,0x320c62526505ca4d,0xf50320c621265050,0x7df128020285507d,0x707df11d2521d560,0x5ae7df2528b7df5,0x2650130862526553,0x25285807df10c625,0xdf224f16501ec7df,0x2d08df2e0df72299,0xb214a9df66c9df01,0x73adf009f08df120,0x2399df278a9df670,0xdf2a165613018df7,0xdf012e08dfa12499,0x799df21ea9df67c9,0x20c2118df128df12,0xdf68c9df083adf03,0x8df2c2128d7dffa9,0xdf67693adf032921,0x28df72899df275b9,0x9df6a3adf2318df2,0x2529d7df7b9df69c,0x265012418dfae7df,0xdf25265613e7df25,0xfab7df5907df5ae7,0xdf0f7dfab545ae7d,0xdf1c30e51e37b936,0xfac7df30e51e3b07,0xdf3393e37393bc7d,0xf6d2526d07df5ba4,0x7df52d45df3da4d,0xdf3ea4df6d9b7dfe,0xdf58fc7df6bc5d45,0xdf394e7df2526017,0xf75]) b3Q b3T b3U rfl (by decide+kernel)
def b48:=[[e4,c9,d0,b0,k4,b6,i4],[e4,c9,d0,b0,k4,b6,iB],e4::b3H,e4::a7d,e4::c9::d0::R8,e4::c9::d0::lD::wD,e4::c9::d0::a24,e4::a6i,e4::a4G,e4::a52,e4::c9::e9::W3,e4::a5a,e4::c9::l5::a0f,e4::c9::l5::Y4,e4::b1G,e4::b1W,e4::b1h,e4::b1N,e4::a7e,e4::a7f,e4::a5m,e4::a5v,e4::a48,e4::a42,e4::a7g,e4::a49,e4::p3::a0L,e4::y7::a4y,e4::b3n,e4::a7i,e4::d0::a5M,e4::a5t,e4::b1H,e4::a41,e4::a8n,e4::a7q,e4::b2F,e4::d0::b0::l0::wV,e4::d0::a8z,e4::b2M,e4::a4F,e4::d0::b0::c8::D6,e4::a56,e4::b13,e4::d0::b0u,e4::b3I,e4::a5o,b0W,e4::d0::b0N,[e4,d0,b0,c8,b6,d2,dO],e4::b2G,e4::b3J,e4::d0::b0O,e4::a0c,e4::a5p,e4::d0::l0::B0,e4::l5::Z2,e4::a5M,e4::a5l,e4::a4A,nJ::b0S,kP::a4x,kP::b0S,bE::b1C,bE::a51,bE::a52,bE::a42,bE::a1d,a7k,bE::a4y,bE::a1e,bE::0xececeeeeececeeee::zU,bE::Y0,sG::a4x,0xa0a0e0e0a0a0e0e0::a4x,0xa0a0f0a0a0a0f0a0::a4x,w6::a67,w6::b1t,b1s,w6::b0P,w6::a9F,w6::a6A,w6::c9::oG::zU,w6::a4z,w6::a4y,cU::b0X,cU::a4y,0xa0b0a0b0a0b0a0b0::a4x,kQ::b1M,kQ::a4x,eH::a4x,kR::b1f,kR::a4x,eI::b03,eI::b0P,eI::b0X,eI::a4z,nL::a4x,iS::b0S,iS::a4y,sJ::a4y,p9::a6g,p9::b1x,p9::a5g,p9::b3K,p9::b0U,p9::a4E,[p9,c9,d0,b0,fI,b6],p9::a4G,p9::a5a,p9::b1G,p9::b1H,p9::a4A,0xaa00aaa0aa00aaa0::a4E,dG::b1f,dG::b2r,dG::b0T,dG::Y0,sK::a4x,kS::a4y,sM::b0T,0xaaa0a0a0aaa0a0a0::a6i,eK::a8x,eK::a4y,eK::Y0,0xaaa0aaaaaaa0aaaa::X8,q4::b1o,q4::a4P,q4::b2t,q4::b2u,q4::b2v,q4::a4J,q4::a4U,q4::b00,q4::a5V,q4::b2w,q4::b3a,q4::a7I,q4::a7D,q4::b2F,q4::a4F,q4::b2G,nM::b1e,nN::b1c,o2::b1R,o2::b19,o2::a4P,o2::b2g,o2::b1B,o2::a4J,o2::b1u,o2::b1b,o2::b07,o2::b0X,o2::b0T,o2::b0S,o2::a4E,o2::a4G,o2::a4y,nO::b0T,nO::a4y,fC::b1b,fC::b0X,fC::b0S,fC::b1h,fC::a4y,cG::a8x,cG::b0T,cG::a4y,c9::0xaaaaaafaaaaaaafa::X8,c9::0xaaaaf0f0aaaaf0f0::X8,c9::s2::a0r,c9::s2::a6P,c9::s2::a8h,c9::s2::a0g,c9::s2::a5D,c9::s2::a5c,b1E,c9::s2::a4H,c9::s2::a4D,c9::s2::Z4,c9::s2::Z6,c9::s2::Y0,c9::s2::eM::zU,c9::nP::Y0,c9::sN::X8,c9::a8L,c9::w0::a0o,c9::w0::Z1,c9::kT::zU,c9::0xaafaaaaaaafaaaaa::X8,c9::nQ::Y0,c9::nR::Y3,c9::0xaaff88ccaaff88cc::X8,c9::s3::a6J,c9::s3::a7b,b1f,c9::s3::a4H,c9::s3::a00,c9::a6u,c9::nS::X8,c9::a8M,c9::0xaeae0000aeae0000::a47,c9::0xaeae0c0caeae0c0c::X8,c9::t6::a4Y,c9::t6::a4D,c9::a8N,c9::t6::a0b,c9::a3n,c9::bZ::a7o,c9::bZ::b0b,c9::bZ::a4I,c9::nT::X8,c9::0xafaa0f00afaa0f00::X8,c9::dH::a4Y,c9::dH::Y0,c9::sQ::X8,c9::bA::a4L,c9::bA::Y3,c9::nV::X8,c9::sR::X8,c9::r4::a1d,c9::r4::a15,b1C,c9::r4::a1e,c9::a9Q,c9::a9R,c9::sS::X8,b2S,c9::fQ::a4D,c9::a8O,c9::iV::a4D,c9::0xafffaaaaafffaaaa::X8,c9::0xb0a0b0a0b0a0b0a0::X8,c9::sT::a49,c9::sT::X8,c9::z5::a4Q,c9::z5::a4y,c9::z5::a4D,c9::z5::Y0,c9::z5::Z3,c9::z5::Z1,c9::sU::X8,c9::sV::X8,c9::0xbb00aa00bb00aa00::a49,c9::0xbb33aa00bb33aa00::X8,c9::bR::a00,c9::aF::Y3,c9::aF::a0y,c9::aF::Z3,c9::x8::a5h,c9::x8::a4H,c9::hI::X8,c9::0xbbffaaaabbffaaaa::X8,c9::0xbfbfaaaabfbfaaaa::X8,c9::0xc000f0f0c000f0f0::X8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6v:LevelN true b3P 6 b48:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 4977 [0x2be7df2526117df5,0xbe7dfab7df217df5,0xe028bc0d7df8bc5,0x6630e533041e0503,0xc1e03941e037393,0x60a0010a00300309,0xf41e0aaac9df668a,0x1090e0800a718d,0x941e02c1180e5909,0xe0ce7df2e97df009,0x96680e7961e01090,0x31e09941e0a19910,0x51e3717df2c30e13,0xe31391cb7dfdc30e,0x1090e02c3393000,0x19910e80e598091e,0xc0c2e3000e91e02c,0xb7dfdb7df30e5330,0x933eb3393e31391e,0x533917df2c344339,0x71adf1fb7df5d30e,0xfe47df30c3433413,0x71df2c33eb33b18d,0x7df5601d7df6b503,0x56adf2de7df2521c,0xadf2c7df5a17df02,0xdfd18df2e18df124,0x26b02d7df6b500e4,0x7df6be9adf0867df,0xf252db5b17df207e,0x11e300187df2ee7d,0x3916630e5336630e,0x9880083390e30031,0x690e190e680e5968,0x98899aa90e819916,0x220e3933441e38,0xe0bf7df0e039f7df,0xb7df0e5af7df040,0xcf7df760df7cadf,0xa2e0131dfd08df0e,0xe19d94df90df7df,0xdf7b001190e59449,0x1090e0994422124,0x19910e80e798041e,0x892e02241e0108df,0xadf668a644a0e1a8,0x4ae08df40040ea7d,0x594490e195c91e84,0x4004736df2c1190e,0xe10e9fa4df949422,0x494e493399411940,0xdadf1217123b432e,0x33042e030224df4c,0x30392023092e0339,0x923c7df3b417df22,0x90751df9492b4df,0x916690e796043e01,0xe20e092e0e18df19,0xf90424c7df3b4210,0x408df0471df91e4d,0xe3770e3121230e13,0xf0e30b4df3cd7df0,0x8df03608df0895d,0x9662e34433324df5,0x3393383244233443,0x41133770e34430e1,0x5fadf0a7df0b1e24,0x30e2424df800e303,0x8380e29821a7df32,0x1bdfdf2df943b413,0xf843df428df77276,0xbc18df524df9918d,0xf44207df0b71bdf0,0xf7ffadf8fadf618d,0x7dfad7df7a7a8a7d,0xdf743df328df44dd,0x3df818dfdf5df808,0xdf88732df508df58,0x17df3baa624df524,0xe194a925c7df225,0x1886680e79644649,0x2a8044088aa44199,0xf21718a92ab740b2,0x7df73be45df93b4d,0xe2113df901cf3d,0xe22c3df2e89e05e2,0xf212e277240e2110,0xf708df003344ed7d,0x995e7df27122624d,0xf946e7df3b1085df,0xdfa08df808df485d,0xf00bdf0b471dfb74,0x724df80608df8e7d,0xdf2713d74dfb08df,0x624df1f7df70bfe7,0x2e804fe07e205e2a,0x2281bdf3b223c3df,0x7df292617df317df,0x90e7df270e29225c,0x618dfa988331b4df,0x24e40e242e2523df,0x29222a7df020200e,0x2292417df230300e,0xdf6c7df2281bdf3b,0x1e7df210e29227c7,0x33851df92b4df9,0x200e2824dfc18df,0x3215bdf223a7df02,0x17df230033022030,0x3c2277bdf3b2242c,0x10e296bdf228c7df,0x2e4dfb18df2e7df2,0x330e18df38fd18df,0xdfaf18df028dfa00,0x7df2426556122924,0x27b287df2c36dfae,0x532440030e130244,0x43944332380e230e,0xdf3ae7df50265614,0x11e010100100a85,0x10101e167765e01,0x1010e0101e11e75e,0xe010101e175575e0,0x5e01010e01e11e75,0x21e010101e11e7,0x10010e012211e72,0x10102fe01e11e74e,0x21e102fe000fe21e,0x101211e2740e211,0xe78528df70303311,0x1e11e74e0100222,0xe217e20221e102fe,0x10103037e100110,0x110e217e20221e1,0x21e1010103037e10,0x533442230e132211,0x439443320026630e,0x3010e00e21020024,0x1400121126630e53,0xe13024420130e01,0x3726630e23344003,0x5e10037443744332,0x4477414114144334,0xa28df650105501e1,0x33110031e1024423,0xe1443120026630e5,0x232ab7414211371,0x5df31314d36df124,0xf30e53e37828df16,0x73670e3df6dfcf6d,0x3374b4df3371e373,0x31134e4334343227,0xa7df30e53311012e,0xf1e10e32e1aa7df9,0x32e12442113430d,0x2102db630e533110,0x1193e138b1e14413,0x11ed7df2132191e7,0x8df265df9130e177,0x6d7df212601317b2,0x2274df603877df20,0x7df212e24240e211,0x60a3dfab0033004d,0x22110e2a24df66ab,0x1223003244223113,0x33693430e433139,0x200244034065050e,0x230e53204000e230,0xc1e039400313912,0x238df02002300309,0x3b7df110d23e00e2,0xdf1960df299df122,0xe03e0df538df0338,0x190438dfa0e00c1,0xb24df0e4638dfab5,0x2355324401102112,0x1039331e43312212,0x1242834462011001,0xf64434738df84433,0x428368113610c24d,0x1223503244011324,0xb33738df4463136b,0x110211236b60e36,0xf122122955924003,0x1e97b7bf36df838d,0x440e211242424261,0x46460033004211e2,0x211e2740e2110e24,0x52250b550b0033e1,0xe47bf68df40b5454,0x5464747b44e38df1,0xc030e1505525415,0x35139f8df1443033,0x5ac5353f38df4554,0x3adf5612020154c3,0x9df291b9dfee6dfd,0x562a3df248df9299,0x37352e3fe6df535e,0xe49dfaa0e5644357,0x4455771e4aa7a7aa,0x30f6df530e11e5,0xe535139f9df1533,0x45f6df52e30e54c3,0x55450e31381adf14,0x71df535533048df4,0xdf5b1266adf254c6,0x3e4df148df26134a,0xf38df68f6df42125,0xf2af6df9f6df2567,0xbdf242347df2f4bd,0xe4df048df8b212a6,0x1e366771df148df4,0x225e24df553c4c3c,0x7352e3de6df534e5,0x40e15730e531e573,0x9219202900155114,0xe212292192029001,0x425e11e5be10e217,0x3312210030e13024,0x3df81e32002430e5,0x42122140e21123a,0x201225450e40e30,0xe7961e01090e092,0xe91e0a199109668,0x73c9df7a66aa5500,0xe7a88a5848df5a1e,0x2e277240e2112556,0x748df77003355721,0xb6bdf9e201e25755,0x3030508e500550e2,0xfe21e5848df50,0xfc00bfbfb1e102fe,0xa4adffc1031124eb,0x311619c130010011,0x2e37df005c0e143,0xdf00b6adf2d47df2,0xdf005b67df202f37,0xbb1e3747df202047,0x363a2e36633c6adf,0xf0b74a7373370e37,0xc37df7876477d6ad,0xaa477477aa4467a6,0xf4c787df40b7a70b,0x37dfa4a4a74a046d,0x4a0e4a44687df4ad,0xdf7a597df00b470e,0x10312742097df887,0x364e344314131001,0xdf247df0b3744339,0xe7b2bdf0b7131c87,0xf74479fadf147df0,0x943df4cd87dfe87d,0x87df0ba0e7932df7,0x137a48df697dff,0xdf32b48dfc48df41,0x48dfe48df4700e6a,0x102df8df27b32d,0xf0011002122a58df,0xdf0c8df30332b58d,0x639c33001003175a,0x8df858df3130e031,0x58df33958df2e306,0x2120110355df330,0x47df202011c6df20,0xadfbb1e3847df20d,0x883363a2e36633f6,0x33c58df33a1e3733,0x82428553ec6df53a,0x50621201957df28,0x7df20b67df202657,0x1185df3420200196,0x1d25286192120200,0xe3fc6df1c30e51e3,0xfbb9df33167df552,0x3a57df2e3733fb9d,0xdf30e1303e3e58df,0xc55310016e6dfbd6,0x130af9df6f9df31d,0xe33c6df2c6df0e3,0x710e21121e3f58df,0xdfd58df1e39211e2,0xe211292020122f24,0x20b0b31e12122790,0x1034212016212012,0xe211220401d2526,0x33577df211e274,0xaa5522034df268df,0x201555e7aa667788,0x122190e21125a920,0x25755568df773372,0x40e1403454431e42,0x4223422542422300,0x2210031e10113142,0x1e41137200265531,0x411403443443cadf,0x4100143431003004,0x68df40b561342613,0x73434265aadf3439,0xebadf4e3768df363,0x6aadfbb0e3fbadf3,0xdf73836372e36633,0x6df543455df33768,0x39f7df4243855301,0x34432e4203657054,0x454312210040e140,0x6122010014332002,0x7df4e3b85df34503,0x1c30e50e32cadfd5,0x373838552e3116df,0x30b33dc6df0b440e,0xb55310010040e143,0xe14434431e413010,0x2302454312210040,0x10443443dc6df3e4,0x463e413414543134,0x42122140030114a4,0x5455e01010e04425,0x220021e010101e14,0x4cf7df2e01221254,0x21124003001af454,0x55e4df04041baf41,0x5a47df043e01bf44,0x1e1041e0be0df0b5,0xf7df00ef2df00500,0xe77df544577550bd,0x2e0550054451e199,0x7e1005e14a46400a,0x44347e1010106b06,0x1254242230110115,0x143454431e435122,0x4413412502422301,0x4130e10e49412235,0x42424464684ab711,0x2112300301105665,0x2e94df4165441001,0x94915ab541583480,0xe4943e1ab5542090,0x4424400301101151,0x709491ab51221255,0x99246df3e5742091,0x33557755648df57b,0x775ab62b0e5c68df,0x94df4ef7df141155,0x4e14544e38df5442,0x1221255442440030,0xff7df1e4e35df54e,0x41244003011051e4,0x202f35df51741211,0xce0df0b0e00b00b0,0x620e020b000e20b0,0x81e01431df0b1655,0x1100bfb4fcfb0900,0x4ebebfc102020b14,0x562002030e2100e1,0xf40119c113100165,0x5df421acadf0a94d,0xe14368df63001b2,0xb0454578dfa31df,0xf44604043e0778df,0x1454621040240055,0xe4a78df341d31df4,0xb004b78dfe63df0,0xb23f0b66440e6080,0xb644660b6610800,0xe00b6003300e31df,0xbcadf43434340030,0xf00038df341f0df3,0x4d78df4db4648e4d,0xb6030303034f31df,0x8df16398df18db6d,0x96088df6288df1a8,0x92b9df440b011001,0xa0e0a02029699651,0xa620021e0accadf8,0x1e01a399df1430e2,0x1100e70ea020298,0x1e7100132262002,0x464e01a42dcadfa4,0x41422620020014a4,0x60e040e040e0441a,0x4621e0241e03af44,0x200b01041df4145,0x21e1494112123120,0x2027470e4311412,0x90e10b03f0df2e0b,0xb991001655620020,0xf0020e0299e33df0,0x1e01090990e0298d,0x12e0122165562002,0x10101e147475e010,0x1012e01e147465e0,0x10173731e01e11e0,0x7475e01011e01001,0x620021e010101e14,0x5e01012e01221454,0x5575e010101e11e7,0xb400008df4e01e17,0x620021e05e148b46,0x8df2e031e1221454,0xe01e148b46b40010,0xdf4e14546b4002c0,0x480e040e040e0c32,0x240e010405f0df4,0x8001fb41454621e,0x46df498df02020b0,0x201106f0df1dadf5,0x4619916614116200,0x7f0df4482e040e09,0xf1a41454620021e0,0x98dfa14468df9a6d,0x1411744943e14243,0x1455446440030110,0x3121231ab712420e,0x442230e13239443,0x1933441391030e23,0x12120e432c41042c,0x5534422311324433,0x365299343402206,0x10331242dadf1201,0x205036134df602c0,0xdadf6342e01020e0,0x1050300220100232,0x10971df2c0e03030,0xc67df698df127df0,0xe015b0e0977df2c,0xe0661e0598df3e01,0x150e0977df2c9010,0xfaa12123e091e090,0x400322a11a2a3dad,0x81a499df1080e2a0,0x46df2c12120e82c8,0x6556400322911926,0x4641545511e90220,0x2261152556512124,0x6565022041153003,0xf8dadf5588bc4e56,0x6775533bc0e58f0d,0x132e14941222cf85,0xdf44646004010414,0x8df10227df05ce98,0xf0b06df00d67dfa9,0xe6df07d6df00d06d,0xdf6e0b33dfeaadf6,0xb98df10a8df667e2,0x21e015bc06df1e1,0x430f94df4500611e,0x209004914143a4df,0x2261152651212414,0xe565066001103003,0x11544943e1556560,0x455445440030110,0x1411744943e1022,0x54466440030040e1,0x230e141024200145,0xe5011e0101001424,0x152e06532]) b3Q b3T b3U rfl (by decide+kernel)
def b4r:=[c9::p3::a3j,c9::p3::a1m,c9::p3::a2Q,c9::p3::a7p,c9::p3::Z4,c9::p3::a0a,c9::p3::a8z,c9::p3::b0N,c9::a6X,c9::cW::X9,c9::nY::X8,c9::cK::a4y,c9::cK::d0::V9,c9::tC::X8,c9::iX::a4y,c9::0xc0ffc0c0c0ffc0c0::X8,c9::0xc4c44444c4c44444::Z9,c9::aG::Z9,c9::aG::J7,c9::aG::a4b,c9::aG::Y9,c9::aG::a0C,c9::aG::X9,c9::aG::Y4,c9::aG::B4,c9::0xc8c8fafac8c8fafa::X8,c9::y7::a41,c9::y7::a43,c9::y7::a4R,c9::y7::a4I,c9::y7::a4X,c9::gE::a1f,c9::gE::X9,c9::j9::a5D,c9::j9::Z4,c9::j9::Z6,c9::j9::Z9,c9::j9::A5,c9::j9::a0p,c9::j9::Y9,c9::a9W,c9::j9::Y4,a5O,c9::q7::a43,c9::q7::a7a,c9::q7::a0k,c9::q7::Z9,c9::q7::a0e,c9::q7::a1b,c9::q7::Y9,c9::q7::X9,c9::q7::Y4,c9::cI::a41,c9::cI::a4R,c9::cI::b0::X0,c9::cX::X9,c9::tG::X8,c9::d0::q2::a0e,c9::d0::q2::a1c,c9::d0::a9K,c9::d0::0xccccf0f0ccccf0f0::zU,c9::d0::b0n,c9::d0::a05,c9::d0::iY::zU,c9::d0::0xd050d050d050d050::zU,c9::d0::tL::zU,c9::d0::0xd5d5c0c0d5d5c0c0::zU,c9::d0::0xd8d8d8d8d8d8d8d8::zU,c9::d0::0xdcdc5050dcdc5050::zU,c9::d0::hL::Z0,c9::d0::oC::zU,c9::d0::0xddddd0d0ddddd0d0::zU,c9::d0::iZ::B6,c9::d0::0xe0a0e0a0e0a0e0a0::zU,c9::d0::bS::a0H,c9::d0::bS::zU,c9::d0::e9::Q6,c9::d0::e9::N6,c9::d0::a6R,c9::d0::e9::I2,c9::d0::e9::A6,c9::a5X,c9::d0::a3g,c9::d0::e9::A2,c9::d0::J8,c9::d0::dJ::zU,c9::d0::a0W,c9::d0::0xeaeac0c0eaeac0c0::zU,c9::d0::aO::Y4,c9::d0::0xeaeafafaeaeafafa::zU,c9::d0::tQ::zU,c9::d0::l5::a0m,c9::d0::gF::Z9,c9::d0::l7::Z2,c9::d0::a3e,c9::d0::a0n,c9::d0::a0Q,c9::d0::kY::zU,c9::d0::d3::a4a,c9::d0::a5Z,c9::d0::a5S,c9::d0::a1D,c9::d0::a0N,c9::d0::a9L,c9::d0::a8Q,c9::d0::a5J,c9::d0::a6S,c9::d0::a70,c9::d0::a9M,c9::d0::a8R,c9::d0::a08,c9::d0::tX::zU,c9::d0::tZ::zU,c9::d0::o6::G5,c9::d0::o6::S5,c9::d0::o6::a39,c9::d0::o6::zY,c9::d0::o6::R3,c9::d0::o6::B7,c9::d0::o6::W1,c9::d0::o6::a2q,c9::d0::0xf000f030f000f030::zU,c9::d0::cL::zU,c9::d0::cL::X9,c9::d0::0xf000f0a0f000f0a0::zU,b15,c9::d0::bI::X9,c9::d0::bI::zY,c9::d0::bI::C9,c9::d0::0xf000faaaf000faaa::zU,c9::d0::jE::zU,c9::d0::0xf020f020f020f020::zU,c9::d0::0xf030f000f030f000::zU,c9::d0::gG::X9,c9::d0::uB::zU,c9::d0::0xf050f000f050f000::zU,b1P,c9::d0::a71,c9::d0::0xf050f0f0f050f0f0::zU,c9::d0::oK::zU,c9::d0::0xf0a0f000f0a0f000::zU,b1Z,c9::d0::a72,c9::d0::aK::B7,c9::d0::aK::C9,c9::d0::aK::A6,c9::d0::0xf0a0f0f0f0a0f0f0::zU,c9::d0::0xf0aaf0aaf0aaf0aa::H2,c9::d0::kZ::X9,c9::d0::i5::A5,c9::d0::i5::a2i,c9::d0::i5::A4,c9::d0::i5::Y5,c9::a77,c9::d0::i5::a0C,c9::d0::i5::B4,c9::d0::i5::E1,[c9,d0,i5,b0,c8,eV],c9::d0::i5::I3,c9::d0::i5::Q5,b1a,c9::d0::i5::a2g,c9::d0::i5::a3B,c9::d0::i5::N8,c9::d0::i5::I1,c9::d0::uC::Y9,c9::d0::hN::zU,c9::d0::a93,c9::d0::uE::zU,c9::d0::uE::a0z,[c9,d0,l1,b0,0xfcfcdcdcfcfcdcdc,c8,b6],c9::d0::l1::a0o,c9::d0::l1::a1o,c9::d0::l1::a1b,c9::d0::a73,c9::d0::l1::a0b,[c9,d0,l1,b0,c8,0xfff0ff50fff0ff50,b6],c9::d0::l1::a0f,b02,c9::d0::l1::X9,c9::d0::l1::Z1,c9::d0::l1::Y4,c9::d0::l1::zW,c9::d0::a1U,c9::d0::uG::zU,c9::d0::uG::a2s,c9::d0::uH::zU,c9::d0::uH::a0V,[c9,d0,i0,b0,0xfcfcececfcfcecec,c8,b6],c9::d0::i0::a0o,c9::d0::i0::a2d,c9::a7M,c9::d0::i0::Y5,c9::d0::i0::Y9,c9::d0::i0::a0b,[c9,d0,i0,b0,c8,0xfff0ffa0fff0ffa0,b6],c9::d0::i0::a0f,b0Y,c9::b2E,c9::d0::i0::Z1,c9::d0::i0::b0::X0,c9::d0::i0::a1v,c9::d0::i0::Y4,c9::d0::i0::a1Y,c9::d0::i0::A6,c9::d0::i0::a1g,c9::d0::i0::A2,c9::d0::i0::H5,c9::d0::oL::X9,c9::d0::oM::zU,c9::d0::oM::X9,c9::d0::oN::X9,c9::d0::0xf0f0c000f0f0c000::zU,c9::d0::bB::X9,c9::d0::bB::A2,c9::d0::gH::X9,c9::d0::gH::zV,b1Q,c9::d0::aC::X9,c9::d0::aC::A6,c9::d0::aC::a24,c9::d0::aC::A2,c9::d0::uI::zU,c9::d0::uI::wD,c9::d0::lB::zU,c9::d0::lB::X9,c9::d0::b0::hO::zV,c9::d0::b0::jF::zV,c9::d0::b0::aQ::G4,c9::d0::b0::aQ::zV,c9::d0::b0::fF::zV,c9::d0::b0::fF::wO,c9::d0::b0::gI::zV,c9::d0::b0::lC::wF,c9::d0::b0::dK::wD,c9::d0::b0::dK::zV,c9::d0::b0::0xf0ffc0ccf0ffc0cc::wD,c9::d0::b0::fR::zV,c9::d0::b0::dT::zV,c9::d0::b0::0xf222f222f222f222::wD,c9::d0::b0::0xf333f000f333f000::wD,c9::d0::b0::0xf3a2f3a2f3a2f3a2::wD,c9::d0::b0::eN::zV,c9::d0::b0::uJ::wF,c9::d0::b0::0xf3f3a2a2f3f3a2a2::wD,c9::d0::b0::lD::zV,c9::d0::b0::0xf3f3f300f3f3f300::wD,c9::d0::b0::hP::wD,c9::d0::a94,c9::d0::b0::oS::wD,c9::d0::b0::uM::wD,c9::d0::b0::jG::wD,c9::d0::b0::y5::zV,a7l,c9::d0::b0::bK::C8,c9::d0::b0::bK::wS]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5S:LevelN true b3P 6 b4r:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 5077 [0x54141514434001e4,0x4003e43545145144,0x4914314944141314,0x30e51515151e3533,0x99df0ab595135139,0x5e51e351e3401705,0x329553557393ec53,0xec535e53390e3532,0xb39559553557393,0x6df02badf206df4,0x7490b5640ff2df8,0x15609706df906df,0x23df44208df44141,0xdf40403e4948df4f,0x40ba8dfe32dfaa8,0x334df4234df44646,0xe1411744941e14fb,0x60409f32df110100,0x3e30202417474464,0x65531221030e230,0x9124fbda8df33034,0xdf0310104033ab71,0x532e50e351e35ea8,0x55737365355ab4df,0xe35020273557553,0x1030e25039dadf44,0x599df10035440122,0x4434914256653513,0x1056614242560338,0x10060e50100101,0x1312420e00e1651,0x1011e0615b1011e,0x6383031e0334242,0xe802fe000fe2031e,0x1e8226886de07e21,0x4044244240e240e2,0xe24a4a2204036840,0x686861e8de05e200,0x140e25c3df6c3df8,0x340404241e2440e2,0x4434df446460400e,0x6042425122534df,0xdf65a3df0e603036,0x2fe05e208e2665a3,0x30342427c3df2e80,0x65530221e01031e0,0x50134eadf00b3e0,0x505093b9df50505,0x220e5050275e2505,0x2142735573730450,0xe340404241e2440e,0x5822545446460400,0xe5df1c9c1c101085,0xf31c3309df31010e,0x5583550e31c32c8d,0x1c358cb9df57f5df,0xf90f5df1c9c1c31c,0x4113030b091c0d8d,0xdc052e0101eb8df,0xcb2e019c161e0101,0xe013031341030e01,0x10e0300619c1013,0x6362e366376adf63,0x35e63663937c8df3,0xdf9393c8df366366,0x16df86adf1e6555,0xc1c4343f47df39c3,0x5f5df0103f5df1c9,0xc9c93301031c31c3,0x9c2e460e4100199,0x9c414304036bc404,0x49c44944a2bdf441,0xf40e34040440e141,0x9c44646040404c8d,0x43696adf43634df4,0x305c8df9c3606043,0x8df3660e161609c0,0x3116df1c3a6adf1c,0xfc8df3b57df39c2e,0xdf1c9c1c31c1c393,0x31c391cec8df96f5,0xadf299c1c993931c,0x10103319df1010ad,0x12210101010a59b2,0x29bb27df1e2013e2,0x5a3fbcd9df32211e,0x1015b1610031e1a5,0x11e01312420e0101,0xdadf2011e0615b10,0x8df00e2bdadf5e2a,0x35b32238d8df10ad,0x9d8dfa304cd8df06,0xb3e2c27df0e29b23,0xb220303a5ba010a5,0x40e240e2421a41a5,0x2040365b40102442,0x1e2440e21121a412,0x60400e3401044121,0x1122734df45b4464,0x1603036060424256,0x9834df0e1660e16,0xb4142e140130b101,0x1001006df1411450,0x44944a2bdf441e10,0xe340401e494033df,0x4646040404e8df40,0x243a34df4934df4,0x1177990b1e101201,0x6556300300b0e210,0x1fb1311fb10220,0x31fb132eb4df31fb,0x617101fb1a210030,0x12e011004242017,0x10100172e065562e,0x7761010bbe8fbbdc,0xbb3356df3bb3cb16,0xdc3dcbb0e35c6df3,0x39bbbb9bb453dfbb,0xb68866553df76366,0x8df12120b0e1bbc,0x430030e1010a10b3,0xde8df12210550b40,0x1e0245e2742df1ab,0xe201e21491545422,0x16454221e0242202,0x101411424241149,0x2312002645410011,0xb164541e21e0245e,0x940e020200204140,0x41491645420023e0,0x11e2121010441091,0x54300410102211e2,0x11020201311e264,0x2112645420021e,0xc30151039034335,0x51391ec535595351,0x520394002020530e,0x530e255040020e02,0x43e080bdf5013916,0xe02034067040301,0xe020023203942e02,0x16630e53304090c1,0x1e0340c044030122,0x40b10c4014104334,0x433513414540e300,0x9510c30510353943,0x3910030e51551515,0x394df4942ba6df11,0xdf04031ab7014234,0x550f8df0403311e5,0xe5bb4df32e5396e3,0x3653559556b4df32,0x4220493931e5739,0xe30300b00c3e0334,0x6df142e103010500,0x4f38df4394df49ca,0x41e1df0df141143b,0xbf8df10c400e1011,0xc0e5df043313d5df,0xf141545444f8df4a,0x43ef0df1311456d,0xd910c900e1011914,0x590e131199cc9df9,0x10140031101315ac,0x900e190e7900c3e0,0x1e3556df2e501500,0xf30eadfbf8df31e5,0x6e56b4df1e59ff0d,0xc9df935ec55641df,0xe0501e59741df3c,0x1df2eadf650202,0x1050552e02002520,0x699df165611551e0,0xadf7e256501c41df,0xc0e00c008e23e,0xe0100c5c05c0a05c,0x11caf799df165561,0x2302120113302023,0x100165531220e131,0xe432e4034543116,0x11440b4314014103,0x3adf100145431242,0x2920991e020e0203,0x65562e090c1e0200,0x910107b4df121221,0x4eadfa401010daf9,0xe13001fc1201a411,0x1142e14749121241,0xdf1135450e413114,0xe1109df0202756,0xf13123021200c8df,0x43df17b8df18b4d,0x10016556100104e1,0xe212e2112211cbcb,0xe15b1a1fc139e211,0x2011001655630032,0x100200212011020,0x1901e165561e0101,0xb6df831813101060,0xdf0310106eadf220,0x11b6df9e4df30b25,0xae4df31010441010,0x66b0e3bbbb2e6363,0xf8df3bbbb6bb2e63,0x7bbbb71e6388bb82,0x644408df4462e466,0x464640b40b0e44c4,0x4f8df0f8df40b40b,0xf044c47464648844,0x10108c08c0128ead,0x1df8ccf8df05f8df,0x561caf1df8df8ca7,0xf8df1010e09eadf0,0xdf1ff8dfb71df706,0xb0b242b6df61c41,0xfb0944ce4df91010,0x88f8df1010442460,0x3b6df171fcc71df7,0x1df9de4df9101012,0x8df10101261010d7,0x4131f17e71df789f,0xf71df78910104af6,0xf0202001e2106f19,0xc0a08c2e00e28ead,0x82e0af8df08c8c08,0xf8cef8df8f63df8c,0x9c3df409df8c051d,0x10141174491141e1,0xe14554464400310,0x10842df1ab71242,0x11001e147477e01,0x122145462e012e,0x3a350e252e323233,0x513510e353550e39,0x414130e5390050e1,0x59c4df32e52e3514,0x374435007373530e,0x737b5df530e530e5,0xdf32e53732323500,0x35007373530e5ac4,0xbb5df5355131512e,0xdf4fadfc2bdf0011,0xdffb5df3cb5df0ba,0x3015104242350509,0x51001030e1505510,0x30151042423530e,0xe513710340e50551,0x344124d2bdf7330,0x5709df365df33ab4,0x5510301510424235,0x130e51371030e250,0xe10300e1042423,0xe130e51001031e5,0x5588318403374124,0x30e58c4df32e52e3,0x52e357330e573735,0x2b3bb5df532e530e,0x1310334242337353,0x1341022052251030,0x305103702023533,0x5137101105575351,0x30151037424230e,0x51371030e2501e41,0x103051042423530e,0x3600110557530e5,0x40305442f2bdf55,0x10292232e231e256,0x4235149164532210,0x6101105510103742,0x221010275e25513,0x3bdf73551371045,0x833840322424b6df,0x550221010215e258,0x2131233115510010,0x1030131039433413,0x331221630e2331e4,0x3015103733424235,0x1361030e2501e510,0x10370e42423530e5,0x30e2501e4103015,0x6df13bdf30e51371,0xdf4433124134425b,0x5370e323235588b5,0x373532e56c4df32e,0x530e5372e3530e57,0x24453737b5df530e,0x2315433430e43442,0xe10300e10110e424,0x130e51001031e502,0x5532235375322351,0xdf44340119241573,0x336bb8e3560316b5,0xf337337736380e38,0xc7b43df1773123bd,0x9df774a47a56df4,0x868774c88740b478,0x77474c780e787767,0x27adf7942dfe95df,0x7ab56df4c33bdf4c,0xeadfd27df508df7a,0x4ca43df8aadf0e7e,0xfd95dfe5f942df4c,0x378130e07788f95d,0x33e011030032320,0x3bc3df8031e08383,0x3689df0e30b00443,0x10011220e010093,0x330090e31122332e,0x78008360e3113722,0x30e13733121231e1,0x917809df000a5df1,0x3bdf03780fa5df93,0xdf805b5df9608df4,0xe31017a09dfc34,0x165008366e32e010,0x1e03303424203010,0xf030e034e0655303,0x42420e33e01053bd,0x66306110e3101033,0x133880763383034,0x573263bdf1c4df10,0xa503a5a3619df670,0x65feadf26b6dfa3a,0xf61136501a3aa403,0xa23653f45df3045d,0x5532210107e2aa53,0x4273bdf39a304906,0x465df33140041922,0x100b10d34dfc09df,0x85df384534b9df01,0x32e283bdf6eadf2c,0xf122922feadf31e2,0x9df565df3a30a5d,0xe56df37adfe34dfd,0x1200e3a0e9007722,0x2206553031e012,0x3312120e3030203,0x802206110e383101,0x1043031383830233,0xadf133df993bdf44,0xf67760573d43dfaa,0xf7eadf47adf3229d,0x48f56df8e5dfa3bd,0xb4133df0fadf0e48,0xc43df9aadf440b40,0x769df767569df644,0x29df683df029df7a,0x708dfb3bdfa42df1,0x44b42df8a809df44,0x4365447b6dff34df,0x36113659b4df0181,0x3b45df53653055df,0x531e410104412123,0x21412f8f39022065,0x10f34df919df4430,0x30414285df302109,0xfc74dfb19df585df,0x9df3395df040d3bd,0x34df88253e74dfc1,0xf34434430e42244f,0x144df129df04e3bd,0x1e4066df57adf443,0x233df0e433990077,0x44495df4295df1e4,0x44331442f3bdf43,0x21231e1244df6443,0x2310101137331121,0xe120e10220655342,0x1204bdf7429df020,0x344df64030103314,0x5115051e0424205,0x195df0401942132e,0x70e03015529df033,0x3149421010901007,0xdf665df443310043,0x4113b44941e15b29,0x29df665df44335e1,0x354154544d29df4c,0x1101e51010334242,0x4214bdf375503600,0x358383e75df44319,0x55038553380e3223,0x118998266df67adf,0x510107e233557700,0x31e503700550221e,0x57373de500fe2737,0x1e410100e424232e,0x4bdf375503700550,0x9df4430443314422,0x5df0412434bdf523,0x38e2df140f52dfff,0x2444bdf444df6010,0x30f2df140062df4,0x35303a22544df604,0x1410342254bdf050,0x4264bdf644df8040,0x54e2580403310337,0x4bdf575573550e27,0x40739df7d2df1427,0x21299566df1e1560,0xab6a100310011771,0x212666df77adf766,0x39df1010ab939df1,0xab183dfab0403aba,0xab0220655744df43,0xfadf1294bdf7a3df,0x4205744dfab02141,0x14211e051159e042,0x2a4bdf5804093109,0x40ab3140e19df774,0x141034424244580,0x3410220352425104,0x1060510654242651,0x360011055050565,0x40410a445424244,0xa410220650405451,0xdf162df42718df11,0xd39dfbd2df10f19,0x7412124941e15604,0x1e46464100310011,0x4546040310101212,0x409310942910220,0xe5101042426558,0x101550660011005,0x202001049df12120,0x65563e010011020,0xdf15c0212c4bdf1e,0xadf844df601098e2,0x73734242276df97,0x2011033770505101,0x104422fadf8e236,0x899df14e28804051,0x4242376dfb7adf1a,0x30310107849df77,0x4bdf046021120e78,0xf2df140462df424d,0xfe2944df604090,0x3e278221e102fe0,0xe8221e800fe05e2,0x7cc3df787]) b3Q b3T b3U rfl (by decide+kernel)
def b4s:=[c9::d0::b0::bK::wF,c9::d0::b0::hQ::wD,c9::d0::b0::hQ::zV,c9::d0::b0::0xf5f5c4c4f5f5c4c4::wD,c9::d0::b0::fG::zV,c9::d0::b0::R4,c9::d0::b0::hR::zZ,c9::d0::b0::0xf8f88888f8f88888::wD,c9::d0::b0::uO::wD,c9::d0::b0::oU::wD,c9::d0::b0::0xfaaaf000faaaf000::wD,c9::d0::b0::dL::wI,c9::d0::b0::uP::wD,c9::d0::b0::0xfaeafaeafaeafaea::wD,c9::d0::b0::0xfaf0aa00faf0aa00::wD,c9::d0::b0::cA::zV,c9::d0::b0::cA::wO,c9::d0::b0::lH::wF,c9::d0::b0::0xfafa0a0afafa0a0a::wD,c9::d0::b0::0xfafa5050fafa5050::wD,b3u,c9::d0::b0::dU::A2,c9::d0::b0::0xfafac8c8fafac8c8::wD,c9::d0::b0::0xfafaeaeafafaeaea::wD,c9::d0::b0::jH::zV,c9::d0::b0::oV::wD,c9::d0::b0::oV::zZ,c9::d0::b0::uQ::wD,c9::d0::b0::uQ::zZ,c9::d0::b0::l0::G4,c9::d0::b0::l0::J3,[c9,d0,b0,l0,c8,jK,b6],c9::d0::b0::l0::K5,[c9,d0,b0,l0,c8,fI,b6],c9::d0::b0::l0::X2,[c9,d0,b0,l0,c8,lU,b6],c9::d0::b0::l0::J6,c9::d0::b0::l0::A7,c9::d0::b0::l0::B9,c9::d0::b0::l0::wH,c9::d0::b0::l0::wV,c9::d0::b0::0xfaffaaaafaffaaaa::wD,c9::d0::b0::0xfbfbaaaafbfbaaaa::wD,c9::d0::b0::eO::zV,c9::d0::b0::oW::wF,c9::d0::b0::lI::wD,c9::d0::a2b,c9::d0::b0::0xfcfca8a8fcfca8a8::wD,c9::d0::b0::lJ::zV,c9::d0::b0::u8::A7,c9::d0::b0::u8::B9,c9::d0::b0::0xfefeaaaafefeaaaa::wD,c9::d0::b0::aU::xB,a7Y,c9::d0::a2o,c9::a8b,c9::d0::b0::h2::wT,c9::d0::b0::f1::X0,c9::d0::b0::f1::H4,c9::d0::b0::f1::E6,c9::d0::b0::f1::W7,b00,c9::d0::b0::f1::F7,c9::d0::b0::f1::K6,c9::d0::b0::f1::wT,[c9,d0,b0,f1,b6,dO],c9::d0::b0::f1::zL,c9::d0::b0::uW::wD,c9::d0::b0::uW::zV,c9::d0::b0::eP::wE,c9::d0::b0::fS::wE,c9::d0::b0::lM::wE,c9::d0::b0::uY::wD,c9::a9S,[c9,d0,b0,c8,lP,b6,d2],[c9,d0,b0,c8,lR,b6],[c9,d0,b0,c8,pE,b6],[c9,d0,b0,c8,aH,b6,i6],[c9,d0,b0,c8,gM,b6],c9::d0::a74,[c9,d0,b0,c8,pF,b6],[c9,d0,b0,c8,0xffa0a0a0ffa0a0a0,b6],[c9,d0,b0,c8,k4,b6,n8],[c9,d0,b0,c8,fI,d2],c9::d0::a2z,[c9,d0,b0,c8,vL,b6],[c9,d0,b0,c8,0xffaaf0a0ffaaf0a0,b6],[c9,d0,b0,c8,j2,b6,g7],[c9,d0,b0,c8,j2,b6,t9],[c9,d0,b0,c8,j2,b6,k1],[c9,d0,b0,c8,j2,b6,i6],[c9,d0,b0,c8,j2,b6,n8],[c9,d0,b0,c8,j2,b6,bH],[c9,d0,b0,c8,j2,g7],c9::d0::a3E,[c9,d0,b0,c8,vN,b6],[c9,d0,b0,c8,r2,b6,g7],[c9,d0,b0,c8,r2,b6,i6],[c9,d0,b0,c8,r2,b6,n8],[c9,d0,b0,c8,r2,g7],c9::a7V,[c9,d0,b0,c8,jN,d2],c9::d0::a31,c9::d0::a1G,c9::d0::a3T,[c9,d0,b0,c8,bM,b6,d2],[c9,d0,b0,c8,bG,b6,d2],c9::d0::b0::c8::H4,[c9,d0,b0,c8,h0,b6,i6],[c9,d0,b0,c8,h0,b6,n8],[c9,d0,b0,c8,0xfff50000fff50000],[c9,d0,b0,c8,0xfffaaaaafffaaaaa,b6],b1k,[c9,d0,b0,c8,b6,g7,d2],[c9,d0,b0,c8,b6,g7,l6],[c9,d0,b0,c8,b6,g7,jQ],[c9,d0,b0,c8,b6,g7,i4],[c9,d0,b0,c8,b6,g7,jS],[c9,d0,b0,c8,b6,vV],[c9,d0,b0,c8,b6,t9,d2],[c9,d0,b0,c8,b6,t9,pM],[c9,d0,b0,c8,b6,t9,i4],[c9,d0,b0,c8,b6,t9,0xffffff0cffffff0c],c9::d0::a2k,[c9,d0,b0,c8,b6,p4,d2],[c9,d0,b0,c8,b6,p4,pO],[c9,d0,b0,c8,b6,p4,l6],[c9,d0,b0,c8,b6,p4,0xffffcfccffffcfcc],[c9,d0,b0,c8,b6,lY],[c9,d0,b0,c8,b6,vW],[c9,d0,b0,c8,b6,0xffff22aaffff22aa],[c9,d0,b0,c8,b6,0xffff2a2affff2a2a],[c9,d0,b0,c8,b6,k1,d2],[c9,d0,b0,c8,b6,k1,i4],[c9,d0,b0,c8,b6,k1,pT],b0U,[c9,d0,b0,c8,b6,i6,d2],[c9,d0,b0,c8,b6,i6,l6],[c9,d0,b0,c8,b6,i6,0xffffdcdcffffdcdc],[c9,d0,b0,c8,b6,i6,y6],[c9,d0,b0,c8,b6,i6,i4],[c9,d0,b0,c8,b6,i6,wC],c9::d0::a1t,[c9,d0,b0,c8,b6,u5,d2],[c9,d0,b0,c8,b6,u5,l6],[c9,d0,b0,c8,b6,u5,0xffffddccffffddcc],[c9,d0,b0,c8,b6,vX],c9::d0::a2p,[c9,d0,b0,c8,b6,eV,i4],[c9,d0,b0,c8,b6,0xffff88aaffff88aa],[c9,d0,b0,c8,b6,0xffff8a8affff8a8a],b0Z,[c9,d0,b0,c8,b6,n8,d2],[c9,d0,b0,c8,b6,n8,l6],[c9,d0,b0,c8,b6,n8,0xffffececffffecec],[c9,d0,b0,c8,b6,n8,i4],[c9,d0,b0,c8,b6,n8,iB],[c9,d0,b0,c8,b6,pK],[c9,d0,b0,c8,b6,0xffffa2a2ffffa2a2],[c9,d0,b0,c8,b6,0xffffa8a8ffffa8a8],c9::d0::b0::c8::W7,[c9,d0,b0,c8,b6,w2,l6],[c9,d0,b0,c8,b6,w2,0xffffeeccffffeecc],[c9,d0,b0,c8,b6,0xffffaa0affffaa0a],[c9,d0,b0,c8,b6,0xffffaa22ffffaa22],[c9,d0,b0,c8,b6,0xffffaa88ffffaa88],[c9,d0,b0,c8,b6,mA],b0P,[c9,d0,b0,c8,b6,d2,bH],[c9,d0,b0,c8,b6,d2,gR],[c9,d0,b0,c8,b6,d2,y0],c9::d0::a7s,[c9,d0,b0,c8,b6,pL],[c9,d0,b0,c8,b6,pM],[c9,d0,b0,c8,b6,pO],[c9,d0,b0,c8,b6,pP],[c9,d0,b0,c8,b6,bH,wA],[c9,d0,b0,c8,b6,bH,i4],[c9,d0,b0,c8,b6,bH,0xffffffc0ffffffc0],[c9,d0,b0,c8,b6,l6,y0],[c9,d0,b0,c8,b6,vY],c9::d0::a3V,[c9,d0,b0,c8,b6,wA],[c9,d0,b0,c8,b6,y0,wB],[c9,d0,b0,c8,b6,y0,0xfffffcccfffffccc],[c9,d0,b0,c8,b6,pR],[c9,d0,b0,c8,b6,pS],[c9,d0,b0,c8,b6,0xfffff0c0fffff0c0],[c9,d0,b0,c8,b6,wB],[c9,d0,b0,c8,vT],a4M,b3k,[c9,d0,b0,c8,g7,l6],[c9,d0,b0,c8,g7,jQ],[c9,d0,b0,c8,g7,i4],[c9,d0,b0,c8,g7,jS],c9::a7N,c9::a6w,c9::a9a,c9::a9b,[c9,d0,b0,c8,i6,l6],b2T,[c9,d0,b0,c8,u5,d2],c9::d0::b0::hU::wE,a61,c9::d0::b0::bT::wE,c9::d0::W5,a4E,c9::a8c,c9::d0::b0::g8::wL,[c9,d0,b0,0xffa0ff00ffa0ff00,b6],a4N,c9::d0::b0::k4::wW,c9::a5p,c9::d0::b0::k4::wL,a9F,c9::d0::a1K,c9::d0::b0::aW::wE,c9::d0::V9,c9::d0::I2,c9::d0::0xf0f0f0faf0f0f0fa::wD,c9::d0::c8::bG::wE,c9::cY::X9,c9::q2::a0j,c9::q2::a0e,c9::q2::a1c,c9::q2::Z2,c9::a9K,c9::q2::X9,c9::q2::Y8,c9::j8::a0j,c9::j8::Z2,c9::b0n,a5K,c9::a9X,c9::j8::Y8,c9::a30,c9::oA::Z2,c9::bF::a1f,c9::bF::a4f,c9::bF::Z2,c9::a9u,c9::bF::Y8,c9::dR::J7,c9::dR::a0C,c9::dR::X9,c9::dR::B4,c9::cZ::X9,c9::a9U,c9::iZ::a0w,c9::e9::aO::A8,c9::e9::d3::N6,c9::e9::a4A,c9::e9::d3::a3V,c9::e9::a5d,c9::e9::d3::I2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5T:LevelN true b3P 6 b4s:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 5250 [0x122710e290e2112,0x49df722030331101,0x31010447e22e78b,0xe4bdf4e265563304,0x2a44dfc49df0e212,0xc02020200121205c,0x65561e05c1e05c5,0x23209142120e022,0xf8476dfc7adf7824,0x1088a8df4242327d,0x6862282112050510,0x12120e018261882,0x1e3022065532022e,0x2121103013104242,0xadf7e21001055033,0xf104501e2101023f,0x42339a3df813999d,0x2525103013103742,0x84e3136102203373,0x3630e5353534fadf,0x40141031e4344738,0x1001054033212110,0x4014104332e430e4,0x54033421214140b1,0x337312123313410,0x2204113372323101,0x31033422f4bdf770,0x2264e2c44df60403,0xe1f5fe49df833883,0x30e13412124341,0xe03312120e030e41,0xe2006553002022,0x65531e210107e20,0x1134114341e1049,0x1022045432423101,0x4242030342030943,0xe41e065532022e0,0x3421214110101e43,0x331034210340454,0x2510104242337804,0xaa3df80360011025,0x10100e4344aa3df0,0x4343034005402425,0x2205036105035302,0xb4050331030130,0x240503530303015a,0xdf40300e30301861,0x15bdf0202330405b,0xe35856e30300e342,0x823232e273838550,0x388322585325fadf,0x114941e173838553,0x4434040310101174,0x4114941e10220455,0x454604031010117,0xbf2df13cf423b022,0x90b1e156040059df,0xb10032e17712129,0x59df42420157550b,0x5563e0100115e011,0x202876df1e11e06,0x2ad8df21310b9b9b,0x20211143df0e121,0x2120b0e101106556,0x604031010113b0b1,0x931094210220655,0xf09003df91097604,0x409103df9100431d,0x101174114941e10,0xadf0220454604031,0x559dfa1e8976dff7,0xf881daabae67dfa,0xf69f5df00f659df0,0x3dfce8bf5df6459d,0x8adf409dfa885fc,0x9dfa9e8a76df00fa,0xdf00f7e8e67dfa55,0xdf9e8cf5df00f759,0xdf3b76df28adf1d3,0x9dfc57df37383ab9,0x753bb67651c587a5,0x3778767367635773,0xbb38adf677657753,0xab99c76dfbb25bdf,0xb7bb6bb60e7373ab,0xb6ab6abab8380e3a,0x33584df684dfab6a,0xe696a77df3bb36bb,0x38629dfbb3667672,0xf40b413b13e68bb8,0xdf7446284df8c29d,0x8df10bdf818df35b,0x9dfa62dfcbadf474,0x2df469df054df802,0x745bdf744569df4f,0xb62dfdbadf4748df,0x569df213df469df5,0xa74568df55bdf744,0x4708df4465bdf447,0x9df2e40b1e47474,0xa547844919dfe5f8,0x29df4268df75bdf4,0xdf484769dfe5f781,0xb474654568df85b,0x660b64a4a0b0b0e6,0x9df052df4c767464,0x8df1e41e680b852,0xb440b0b2e43b448,0xf4b29df152df4c44,0xf4184df84844d29d,0xe40b4471e44c384d,0x84df4ab844239df2,0x1120e1299a1e1474,0x310a00e10111e7a,0xe1221427266aa703,0xbdf447a124411722,0xe35e494ab4494495,0xe4354ab446468440,0xb44908df44a5bdf0,0xdf404040b1e44c4a,0x40a19df452df909,0xf41e14a54ab44646,0x141e14113b44a08d,0x6844b19df552df2e,0x2d76df1415454464,0x10110900e1078424,0x80e5701181e70110,0x44b5bdf440e10010,0x4a48df4ab44b08df,0xdfa09df404040b1e,0x44646040c19df652,0xf4121c5bdf4a54ab,0x4c08df445784c62d,0xe41badf44121274,0xdf70403471040410,0xdf02204141646952,0x28020e89086df68a,0x920802101099028,0x7bfadf1491884656,0x270e21658acf9589,0x30310102271e271e,0x1e277414161d6330,0xd421248b6dfe5bdf,0x2486df78adf2271,0x7302027710107702,0x90e8aa2372405073,0x91080e91821812a8,0x2609408038810901,0x8587212218928629,0x9b6df140e1658a95,0x431a74e121271e49,0x7a424233aa415454,0xa60101a1e710100e,0x1e270e2100132326,0x303a710102271e27,0x424278aa14611e20,0x580e71090191077,0x2dfadf1371202004,0xa123dfa2a9dfa564,0xa4aa03df140141a4,0x1ab03df1201249b4,0xf4a094424ab6df41,0x190f1848a942bb6d,0xe280e24a49c03df,0x88a08c02dfadf828,0x9dfadc3df8220303,0x6df142e1123dfa2a,0xe103e147474848cb,0x6463104038710400,0x1744942e12214544,0x30e104011041141e,0x4544646a52df1040,0xdf560108c0242001,0x16168ce03df8cf79,0x61601161690b010b,0x567df28c20e08c1,0xec3df86e08c8082e,0xe18cde2df8c089df,0x46464494df496142,0x3670e1400e1044e1,0x2e12214544646040,0x34e12127799786df,0xf4d15755469df001,0x24287427df0098ad,0x71e078e07289df4,0x1e0773131686070e,0xdf9bf5bdf9ba8adf,0x7389df020277886,0x525277020277101,0xb06bdf3bb8adf047,0x12057df0e7986df3,0x9df1010fe5df712,0x56569df677040375,0x2716bdf02200e754,0x910217569df4a8f1,0x9317609095cf429,0xbdf918df26bdf04,0x640229df272df422,0x372df040731054df,0xdf0a09313df95690,0x4f09413df9560472,0x45e102fe000fe201,0x6040310101e17449,0xe200e20220454464,0x3df5656861e8de05,0x377df236bdf225fc,0x8c022154df87ab12,0x2020560729df10,0x5459df0729df108c,0x856ca3df00674df8,0xe268fc3df586252,0xab0300e310103e29,0x25254df5646ab6ab,0xf104af5df4420e12,0xf2042354df60329d,0x329df100b44b48d,0x29df1062fb174df6,0x29df10660506560f,0x4215a9df0166560f,0x18013e011e010042,0xf565686812e011e0,0x427746bdf005ed3d,0x8df204276abda3df,0x829df102a76ab4d4,0x660829df13e07660,0x279a9df0d8adf007,0x5686773e074e0424,0x421aa9df01005753,0x2e011e016015e042,0x105e20075351e61,0xe254514410400e31,0x101331010443e242,0x120e122545446460,0x1201454df61020b4,0x1069b60506561106,0x9adf665660139df,0x1090b020244b86df,0x5694b9df02023310,0xdf9424956bdf4456,0x240554df669df865,0x6bdf041990110109,0x4dff69df865df046,0x456569d85df923f7,0xe16acf599d85df96,0x202149b9bc86df1,0x8df211bcf119a8df,0x15656020211212dd,0x24476424776bdf4,0xe61e10416011041,0xf11212620e121214,0x1525261030316b9d,0xf9b86bdf9b19adf4,0x101002024477d86d,0x6252564452520202,0x3110103e20b0e212,0xe250b5640b60303,0x560b69e03e200e20,0xe310107e250b56,0xf1296bdf22565604,0xf9100e2654df769d,0x385df9190212385d,0xe26a596252560daf,0x3dfab0400e310105,0xe25754df564ab6ba,0x254460400e310107,0x3110104e20b2210e,0x2a6bdf2256560403,0x6021276610227641,0x80e2067668a29df1,0x770300e310104e27,0x4e2442e257545686,0x1416460400e31010,0x110104e262210e24,0xb0e275450e603033,0x10104e2722b6bdf3,0x56869df6770400e3,0x1e2440e2110e2754,0x6460403311010121,0x4df6094212254544,0x242564210242385,0x21424237642c6bdf,0x8df0e4202378094,0x52df710101e4744d,0xe47141416460403b,0x41010400b440b0b3,0xb545446460404043,0x4646040310102e4f,0x4e08df41e14a5454,0x398f1101040e141,0x149415450404004,0x6050560923874df6,0xf110108910665601,0x23110100202e86d,0x31f86df141565602,0xe131199d10104242,0xe494431565610101,0x4640101413310102,0x1623764943545446,0x2196df59adf0687,0x272737377101002,0xdf69adf335050702,0x3771010424233296,0x2316133505004053,0x1e1311661010424,0x2e4944315050101,0x4504040040533101,0x57502fe000fe2435,0xe802fe05e208e21e,0x6bdf8eadf21d3df2,0xe2dfadff27df0e2d,0x8c0377df2377df1,0x3df559df0303318c,0xf82a9df8969df82d,0x22954dfa54dfe44d,0xb77df28c20e08c,0x9df8c08c08c1e08c,0x83d3df659df1e092,0xc0020202374df88c,0xc00b77df28c20e08,0x29df8c08c08c1e08,0xc84d3df759df2e09,0x74df8c574df88c88,0x288596df79adf007,0xc08c0387df22a9df,0xdf85d3df68603038,0xf89adf6828262ca3,0x7df22a9df288696d,0xf0e803038c08c038,0x81d3df6d3df86d3d,0x4f08df41e6bdf148,0xf41142c48df262f4,0xaf5df448badfbe5d,0x446464004314040,0xdf9eadfa9adf2022,0x8df796df9e5df07b,0x2e48df277037df01,0xb0031770077477df,0xb54df6ab6da3dfa,0x8df4117bdf142022,0x4114212433df4411,0x3340400b440b0b,0x7bdf442022044646,0xe4292533df449442,0x4df4f44df2e43222,0xb99440b0b24229c5,0xb330e9090343df0,0xfb9adf04009474df,0x39df30b0b44a96d,0x64661e9696e85df3,0x44318df4437bdf44,0x60e4684332e42727,0x8df4447bdf442422,0xf740401e47474451,0x4646040d19dfd52d,0xb96df4450e475454,0x5454434345454343,0xe573732e54545454,0x7474494457bdf441,0x647765df440e35e4,0x3de500fe24354544,0xe51e3e96df6e5737,0xf1e57373de573731,0x6df3b67bdf3bc9ad,0xc51c0e737377990a,0xb69df0e78380e351,0x9adf3357575a69df,0x37758599380e31cd,0xe21de2335753e737,0xe27de25e11e59e10,0x290e21e57373de50,0xb4df90e2792e290e,0x59a97370e35bc595,0xdf2277bdf3b1e258,0x925fadf2db6dfaa6,0x5bc5bc7272e27272,0xdf4c9df0e78380e3,0xce9adf22575753c9,0x758598992827798b,0xf2e5335751e73737,0x7737731e51e34a6d,0xf9adf61e57373de5,0xf65a6df3b87bdf3b,0xdf57e7a661e8eb6d,0x7766335c13df5bba,0xbdf4455773c9df7a,0xadf1e47474494497,0xe3404054404742b,0x2e54354544646040,0x573731e51e36a6df,0x732e576e5ab4df1e,0x1e51e37a6df6e573,0xe5bb4df1e5773773,0xe21e57737734e576,0x1e11e57502fe000f,0xe1a1199778a6df,0x5cf10e7676ab6101,0x13b44941e1a10909,0xdf965df44335e141,0x41545442d9df41d9,0xc4df351515323205,0xe5136e9df153551c,0xdf313c4df137e230,0x34e9df1a55322fb4,0x3e232e23ad9dfa31,0xa3221fb130c4df33,0x2130b1a55337e9df,0xa5532210b133232e,0xa22137df0e2130b1,0xccfa1ecf1a22a2e2,0x22aed9dfa32e9df3,0x12afd9df1a5e9df1,0x5e1211e20b0b0e21,0x9df0baa65df30b33,0x20b2002250b5a50e,0xa0e13118b8b1e10b,0xf3515152e35315a5,0x550139100551bc4d,0x3001003030e03440,0xc6df5aadf0301050,0xdc3be9df30b30b38,0x43dfbbdc1753df10,0xbdc301dc1cb01bb5,0xdf133dccb3ef9dfc,0xb39dcfe9df9107f9,0xc6df6c6df36aadfb,0x9df3dc3ae9df2e39,0xdfbbdc3dcbb393ee,0xdfdc39bbbb9bb653,0x99393dcb83df3ef9,0xb9941e19dcde9df,0x30330e103e13113b,0xb50b52f9df0bdc0,0x900331bc6df1315,0x50091e0109010010,0x1e51e3cc6df2e501,0x59393de593df9df3,0x1003030e03441e,0x152756e203010503,0x35513711e5225515,0x55221510e5277e27,0x232e25713711e573,0xb1655322161320b3,0xb20b21221122130,0xb333e1212e27272,0x2257565db0b66b3,0x11773e10b20b2110,0xfe23156560e13,0xe05e200e21e104fe,0x257d3df5854e800f,0x211e20b0b0e2110e,0xb803033110100e1,0xe05e20ae250b5858,0x941e18d3df2e804f,0xf110100e10b11779,0x757580b70909d72d,0xb0ba18df41e10b15,0xf110102e10b113b0,0xb800b030adfe72d,0x5343430b150b5858,0x3135df5355350bdf,0x31e531391adf1ec5,0x3340c3e434081df5,0x430c44335f4df434,0x4353181df4134145,0x551515533a0bdf43,0x1135df3551530e51,0x4213a1adf1532bf5,0x4df4b18dfba6df42,0x318d5df0aadf3459,0x1df0f4df3e5df043,0xdfb65df443310138,0x19d5df1aadf35a0a,0x3101481df1f4df13,0x131e016b2aadf1e1,0x33d0bdf551e352e3,0xadf3db5355915df5,0x552f4df30e58b31a,0xc3f1adf31e5581df,6]) b3Q b3T b3U rfl (by decide+kernel)
def b4t:=[c9::e9::d3::A6,c9::a5r,c9::e9::d3::J2,c9::e9::d3::A2,c9::e9::V0,a9I,c9::dJ::Y0,c9::u7::Y0,a5T,c9::aO::Y0,c9::aO::a0o,c9::aO::Z1,c9::jC::zU,c9::l5::a0j,c9::l5::Z2,c9::l5::a0m,c9::a5M,c9::l5::Y8,c9::l5::B7,c9::eL::a4A,c9::0xee44ee44ee44ee44::zU,c9::jD::X9,c9::l7::a53,c9::l7::a5l,c9::a6c,c9::tR::Y0,c9::i8::Y0,a46,c9::a5s,a7W,c9::a8a,c9::s1::a0o,c9::s1::Z1,a6T,c9::aP::a0j,c9::aP::a4g,c9::aP::Z2,c9::a9v,c9::aP::Y8,c9::kY::Y0,c9::kY::a5d,c9::0xeeeeececeeeeecec::Y8,c9::b3M,c9::d3::o6::C9,c9::d3::a1q,c9::d3::jE::zU,c9::d3::a3w,c9::d3::a1f,c9::d3::a1B,c9::a6n,c9::d3::i5::F1,c9::d3::a4a,c9::a5Z,c9::a5S,c9::b18,c9::d3::a1P,c9::a8d,c9::d3::b0::oP::wD,c9::d3::a4f,c9::d3::a3p,c9::d3::b0::oQ::wD,c9::d3::a13,c9::d3::a0y,c9::d3::a1F,c9::d3::J7,c9::d3::a2S,c9::d3::b0::oT::wD,c9::d3::a14,c9::d3::b0::W8,c9::a9r,c9::d3::a4g,b10,c9::d3::b0B,c9::d3::b0::lJ::wD,c9::d3::b0::0xfefef0f0fefef0f0::wD,c9::d3::b0::y8::wI,c9::a1D,c9::b3N,a8Y,c9::a4Z,c9::d3::a0D,c9::d3::b0C,c9::d3::b0::F4,c9::d3::a6M,c9::d3::a1M,c9::d3::a4e,[c9,d3,b0,c8,b6,hW],c9::d3::a23,c9::a9L,c9::d3::a0M,c9::d3::a2k,c9::a8Q,c9::a6U,b2U,c9::a6S,c9::d3::a2s,c9::a70,c9::a9M,b1l,c9::d3::a7s,c9::d3::a6N,c9::d3::a2R,c9::d3::a3V,c9::a8R,b1h,c9::d3::b0D,c9::d3::a1v,a6p,c9::a1H,c9::d3::B7,c9::d3::H6,c9::d3::I2,a9J,c9::d3::c8::h0::wL,c9::bI::b0::uR::wD,c9::gG::Z1,c9::aK::b0::0xfcecfcecfcecfcec::wD,c9::b0::lE::wD,c9::b0::t2::G2,c9::b0::dL::0xfeeefeeefeeefeee::wD,c9::b0::fH::zV,c9::b0::fH::wI,c9::b0::u8::xT,c9::b0::f1::Q1,a8Z,c9::b0::c8::aV::wR,[c9,b0,c8,t8,dN,b6],c9::b0::c8::fT::wE,c9::b0::c8::Q1,c9::b0::c8::r2::xH,c9::b0::c8::r2::wR,c9::b0::aW::wT,c9::b0::fT::wI,s2::a4y,sN::X8,w0::a4y,a6u,t6::a4y,dH::a4y,r4::a1d,r4::a15,a42,r4::a4y,r4::a1e,a9Q,a9R,bR::a4y,p3::a4A,y7::a4A,cI::a4A,d0::hK::X9,d0::oC::X9,d0::bS::a0H,d0::a6R,a5X,d0::aO::X9,d0::gF::X9,d0::s1::X9,d0::b3M,d0::b18,d0::b3N,d0::a4Z,d0::tZ::zU,d0::a71,d0::oK::a0D,d0::a72,d0::i0::a57,d0::b0::dL::zV,d0::b0::f1::t8::wE,d0::b0::f1::F9,d0::a74,d0::b0::c8::t8::wE,d0::a3E,a7V,a5p,d0::a1K,a9u,e9::a4A,a5r,a5M,eL::a4A,a6c,a5s,a8a,s1::a4A,s1::a0o,s1::Z1,a9v,b3M,a6n,b18,a9r,d3::a7m,b3N,a4Z,d3::a0D,d3::a57,d3::a6M,a6U,a4A,d3::a7s,d3::a7n,d3::a6N,d3::b0O,[b0,c8,t8,dN,b6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b5U:LevelN true b3P 6 b4t:=levelStep_fast (nl:=2878) (nx:=b3V) (decHints b3R 5693 [0x33430030e40e0232,0x43681df410c04014,0x94df4b18df134145,0xb4048dfca6df1445,0xf4df0e16af141143,0x43315d5dfd1adf10,0xe1781df1e12e5df4,0x54401adf45d10c42,0xdf130e1456df4154,0xadf11f4df4343601,0x6d5df9d3aadf9de1,0xf2e1881df4e1311,0x11003155d55d18d2,0xadf8bf1adf004343,0xd0105e17d5df8b4a,0x6df52e3155d55d18,0x1bdfd1adf34e555,0xf52f4df56c701df3,0xdfe1adf35ec5b15d,0xdf5e56c841df33aa,0xf7df1e01e12e5981,0x6b8b8b6b527df007,0x106b06b7e1005e1,0xdb51e02421e100e1,0x11500801df31bdf,0xadf1db5db1155105,0xf4df05051d41df29,0xe25db55a81df2e53,0xbdf237df0e202001,0x5561040115c0e241,0x35c1251df39adf16,0xa34f4df05c070adf,0xf5cb2adfa073df5c,0x51bdf00fe25cb81d,0xfa30c0070adf30e2,0xfa2adfa953dfd2ad,0x3ec5df151dff2ad,0x3dfa03adfa030303,0x1140030e4342e0ea,0x404134145431242,0x43e0c81df45f4df,0x5df041e030bb47df,0x203df0e01155bc,0x40b901df0b90b90b,0x510b110bf77df0b4,0xe0dc5df0b440b115,0xe148b464008f7df4,0x1010106b067e1005,0x351515393232051e,0x1391001e51ec4df,0x20b0200e200e2055,0x301050322100303,0xf90e2192e2922922,0xe31019a51df97b4d,0x122111e25a590300,0x212e20b20b2920b2,0xdf0ba030331104e1,0x211002250b5a563a,0x1e01090100101920,0xe281bdfde2015009,0x2421e5939300fe50,0x502fe2565046a0e4,0x1121e5658b37c3de,0x33e1211e20b0b0e2,0x2250b56560b68383,0x131d7adf1a1bdf36,0x144adf6f4df235df,0x2fc1af4df3001420,0xdf4d18df14121211,0x2e143b4148df4694,0xcf4df8f4df0e1413,0xe160242545441411,0xf4df6b8e13003160,0x56df02421151e15d,0x311e1bdf1f4adf17,0x10116556110100e1,0xdfef4df1180adf31,0x1173df1c3adf1ff4,0x1bd4adf311cbcb2e,0x345adf2e30f06df3,0xc5adf95adf1157df,0x77df1a01df3f1bdf,0xf3ff4dfef4df0e10,0xdfe53df55adfb3ad,0xdf3111f85adf17c5,0xdf283df3e5adf65a,0xdf0e13a5adf11145,0x12013e21603dfb5a,0x29b2337df232bdf2,0x12262bdf122257df,0x3110116556300322,0x5df105df1190adf,0xce210e22e15b1a12,0xdf26adf31e272bdf,0x36adf1a5b5ba31d4,0x1346adf1a35b31fc,0x400e18df2e01a5b1,0x464003001e143b46,0x1305df0101122145,0x3b0b6c47df048e01,0x552c5df041e01e16,0x677690090010e011,0xe15599087df146e1,0x41e034e08c5df141,0xdf3a2bdf43643463,0x5df0050adf34e01,0x4e3adf4f53df4644,0xf6030303034c31df,0x323205fa3df696ad,0xe51e25df35151537,0x215e230e51371531,0x1e175531137223e1,0x2210b1320b3232e2,0x1221122130b1a553,0xe1212e27272920b2,0xdf0b7c65df30b335,0xb211002257575d6a,0x570e1311773e1920,0xe100110e02423157,0xf0102e1655610100,0x100e19d9d11505d,0x1019202110010e,0x420150091e010901,0xc5df443535df1342,0x53c2bdf003300560,0x8b3db5df0305530e,0x25df34e142421300,0xe51101032e52e1f,0x53e2bdf420253113,0x91df530e51db3550,0x51349adf10110e53,0xe053f2bdf4202005,0x500491df50e0512,0xdf54e25250030101,0x45522551505203b,0x2538b3551359adf1,0x515313bdf550e424,0x30e255445510301,0x121330e51369adf1,0x357df38b2e312121,0x7adf002a5df134e1,0x101301100d54df2,0x38b424263004b5df,0x511501336b316b13,0x3220b6df236b6305,0xbdf2457df1e232e2,0xc25df032283bdf73,0xdf1655322605df31,0xdf3337adfa30409a,0xf3433413213121b6,0x5df310133f8f557d,0x7adf022165534470,0xf443021344121235,0x3424253e54df47ad,0x112e51515314bdf3,0x2367adf5503db10,0x3254bdf03e200e2,0x105033003221003,0xb37df04202020e03,0x82adf0b0adf8b8b,0x50105018b0060010,0x264bdf5e2028b6b0,0x505035022100505,0xbdf42020056b0301,0xe0100505011df74,0x20e09d2df0101055,0x111df84bdf6b5420,0x10550e055100505,0x2020056b0ad2df01,0x50150e0100100e14,0x12002042e0101050,0x20e05c7afc4bdf10,0xc54adf6b6b012020,0xe0be2df010506005,0xf5042002a37df042,0xadf0d0adf01fd4bd,0x2582df0060010092,0xe202202f2df01250,0x30108e100114e213,0xe1420240e01e1030,0x600106b0e0100100,0xb3e2022100220050,0x105032210030320,0x10e434430e434403,0x220e32425104014,0x2203e201e2021341,0x3221003032f4bdf,0xb3df6b0301050330,0x5e14343114343140,0x202214543242310,0x13022100101213e2,0x200e202010105030,0x1050322100404240,0x142020e050303030,0x6016b0e0100100e,0xe142020e010105,0x10506016b0e01001,0x7bdf6bf9adf56010,0x8b55848df5a6b6b8,0x6b36b30e56b2e58b,0x1e56b8b6b56c83df,0x8adf363a2e30e68b,0xf3bb611df325bdf3,0xb63b05df6b6be0ad,0xdb3db6b31ebb6dbd,0x212db6db66b36b36,0x73df1a4633df43c1,0x8dfa664f54df4456,0xbadb46437df4a4f1,0xdf402fa65bdf4a4d,0xc05df6b401adfa0a,0xb644c44c40edb464,0x66b182df6b4c66b6,0x4df4028df44db6db,0x44c44633df43c479,0x573df3e4b11df8af,0xadf282df27adf3e4,0x44a54f54df6b4447,0x733dfa44644a4a61,0x3af9adf1040be14,0x8b12214242db4604,0x2627df00a00400a,0x6b0610011000e142,0xb0101500601010e0,0x2df65f4242857df3,0xb8adf513df156b88,0x18b2e28b25252040,0xb0300e31512e50e2,0x220e5148b10e58,0x14242421df10af11,0x2e150303382df6e,0x2aaf18e0df0e15b0,0x10303482df6e1424,0x42428b8b55b57e15,0x1550300e31510e5,0xdf22537df2020e51,0x36bdf3e2d6bdf36b,0xdfe05df11adf0e21,0x4adf8cd81df8cf3a,0x10103031251df18,0xadf61b3dfa79adfa,0x225ad3df565dbf7,0x91424211e6bdf140,0xadf2e19c0e122adf,0x101001e1a4adfb4,0xf199adf1e0565661,0x2adf1424211f6bd,0x2e1373df0e132adf,0xbcb1e175adf85adf,0x66b0e10100e1001c,0x5fd3df565db18adf,0xbdf46bdfa9adf1e0,0x4242177dff11df07,0xf04adf015df21adf,0x1d41df1c4adfe81d,0xbb6db6010100dbdb,0x8df1e0bb131dbdb6,0x169b9b6637df0012,0x120e120e117bdf14,0xe142adf12adf1e12,0x121236adf21e15b0,0xf005656610303001,0xdf05bdf2b6dfb86d,0xdf4657df248df894,0xdf02475f27bdf56b,0xdf51adf4275f266b,0xd31df0f5adf44115,0xb3dfb9adf0202331,0xdf228df664456562,0xbdf76bdf49b9b737,0x429af29b4249af37,0xf14adf215df61adf,0x6b1baf106adff81d,0x24412126603036b,0x336e10e2112e212,0xdf3b6df0e2565603,0x96bdf2757df2215b,0x1adf0e2196bdf2e2,0x91df24adf315df7,0x560400e310156adf,0x223b837df260e256,0xe21a6bdf2e2a6bdf,0x34adf415df81adf0,0x31b0f166adf191df,0xdbdb64c6db60300e,0x242424210e24c141,0x40331104e1212e24,0x233f2254544db460,0x64df6b057adf424,0x25db424285f42023,0x42821df131100424,0x5656010136e142,0x2921df130e1f86df,0x13119d9d103e1424,0xf36631565610101e,0x2a21df221df3c6bd,0xadf515dfa1adf424,0x50f107adf291df44,0x10e6050533dbdb1,0x10142021100331,0xf0150061e0106b01,0xdb5db067adfb21d,0x1004040412f42e05,0x220350500db061e0,0x6bdf3e2937df2e20,0x15df00b1adf30e2d,0x94adfa273df8ca37,0x30303038c351df8c,0x3dfa89adf08adfa0,0xe35e96df5bd3df9d,0x367bdfc9adf33e51,0xadf300fe58bc21df,0x256e25221e58b3d9,0xf300fe50e277bdf2,0x30e01e58b3e9ad,0xf397bdf435454554,0x4a15df050e055418,0x54591df55454545,0x357a6df2e5030305,0xa7bdf0aadf33e51e,0xdf915df3e58b95f3,0xf34e5691df6e5b15,0xb982df34aadf2aad,0xdf00a6aa60e01e58,0x6b0063e1009e1767,0x8b006b8b0e0102e1,0xb6b06b09d09d6b0e,0x30cb0011e011e068,0xec532e501311311e,0x77df5901130e51e1,0x3e0552e050110e0c,0x32e50535539353e3,0x3300332e51391ec5,0xbaadf363634b6316,0x30030303277df3,0x27df05e600660303,0x62e066b6faadf509,0xe2df0e0660e060e0,0x3b33df64b3df600c,0x33443445344362e4,0x1e19913414543044,0xbadf0e13113b0b4,0x560b61e1030331ab,0x7df2e51e03150b56,0xce0930badf31e064,0xf31e5947dfae01e5,0x303df01fe0932bad,0x4ab0b0b328df1e50,0xba4ca40bb7bdf0b,0xdf8aadfabcbadf0e,0xab4480b89aadfa82,0xfa7c0ea0b60b650b,0x14b0e61e11e6827d,0xe6abadf661a4badf,0x6611e61b82df7c14,0xb6badf6165b16611,0x5b1e63e05b600555,0xa0011e616165b0e6,0x114833dfa44644a4,0xa44aabbadf1e1614,0x1014114544db4611,0xe1a1141e177991e,0xb68989c82df1ab7,0xb428dfa2e1575656,0xf0e1a1141e13b0b0,0xaadfd82df1abdbad,0xb56560b61180b8a,0xb0b18badf61a2e15,0x119c1e613e016000,0xe10b610011660e16,0x62e10e613e016000,0x51e71e5900900116,0x507070505d77df2e,0xe51e80e07e500500,0x62e51e71e5467df2,0x741140e149e53e75,0x32e40e3142241424,0xe01e145454e01004,0x41149421141e102f,0x477440b10010141,0x45cadf092df70404,0x4638df02e147450e,0x4554e38df54b94df,0x45df2e501fe121e1,0x470e424421145e12,0xb440b0b410010141,0x4192dfacadf40400,0x42114fb446460400,0xadf0010010141424,0x4a0e4600292dfdc,0x4fe01e147474e010,0x1e01e10e01001e10,0x13e01e101ae01e7,0xe104fe01e147474e,0x10100e1411744245,0x747448470409b8f1,0xe01e11e74e010041,0x8df1e05e104f,0xe121e148b46b4,0x2df101106b06b7e1,0x108df0e01e1089,0xb7e1005e148b46b4,0x10992df101106b06,0x1144e1411244944e,0xadfa92df1ab8dadf,0xb440e14410e4645d,0x1306df3c4497bdf3,0x11e431001e11e41e,0x11e43e13b43b4144,0x144b92df1001170e,0x10b40b40b40b4144,0x144f92df1004e121,0xe431441147221e14,0xf10e2147941e1221,0xf1e0190022440a2d,0x6040e090c2e080bd,0x940e019916690e79,0xb4df91e1290e1903,0x1190e791126f1e1d,0x45df93b95e5df913,0xf44911a2df131e13,0x31164dfddadfd65d,0x9182fce1db4df1e1,0x5dfad5df90eadf3b,0xdf4491941df1e1bd,0xfdadfedadf1e14e5,0xdf0df11264df3b44,0x404040b40b24141,0x1001014147414114,0x40b24141432e40e3,0xf100101414244900,0x14a0e462a2df4ead,0x10400e101141240e,0x40983f1e14117449,0x141441747446460,0xbd44141409635df1,0x7eadf6a2df219919,0xedadf60b40b41414,0xb0e43b674873df1,0x40b40b40b40b40b4,0x4fdadfddadf4462e,0xc4461e474773df0e,0xc43b47eadf8a2df4,0x47474e01ce010044,0x91147223e17e01e1,0x5df97377377ab5df,0x941914227aeadfe6,0x6680e79644aa4416,0x39a88440e8199188,0x313920e71e419191,0xadf3390e79b5df91,0xa2df2719ab7337ce,0xb4fadf471414194a,0x1411414142440e3a,0xb7bdf0e40b430e46,0x4beadfab10bdf3e4,0x40fadfda2dfeeadf,0xb4a1e4747474784,0x4ceadfab20bdf0e4,0x1e474474abea2df7,0xffa2df7991147446,0xe77fadf774117fad,0x9ab72e140e12e211,0x64642448449c8f14,0xf9e141e141174744,0x1844882e72e1913d,0xe169e1774487181e,0xdf4490e67664e166,0x95e17644661e1255,0xcdadf5e79cb4df3b,0x73b2df5e73bd3f3b,0xf4e7f65df900bdf9,0xb686860e21e7ffad,0x763bd13df6c7bdf3,0xf4e70e61e8767676,0x1e11e7de19e7efad,0xf0b0b30bdf15b2df,0x1e740bdf71e1075d,0xbdf3c0e1c15df0e2,0xcd5df3ba7bdf3bd0,0x41df131e1fd5df3c,0xe17e5df4490bdf1b,0xdf2e1d15dfc15df0,0x3ba0bdf26f011791,0xb2df131e1445df3b,0xdf175df44b0bdf16,0xd15df131364dfc0b,0xf3b01bdf3b50bdf1,0x41df1e1ed5dfdd5d,0xe16e5df4470bdf1a,0xf2e182f4e1891df8,0x4df3b44f0bdfe0bd,0x93b902fe16af1146,0xb917b2df1e1545df,0xf61bdf1e1475df90,0x2564df3b0b0b71bd,0x3e13b3c3b3c13b0e,0xdf3e13b1e13b443c,0xdf5e1a13b3c118b2,0xdfbe1ac5df3e15c5,0x1bdf645df3b3ba1b,0xbdfc1bdf575df44b,0xdf0e2664df3b44d1,0x5df2d4df42bdf60b,0x6c5df9b9b91bdf4c,0x9b9b02bdfee101e1,0x80bdf0e05e1745df,0xe121e143b46400,0x3b068e1f15df010e,0x490bdf141e101010,0x40e143b43c44d4df,0x1025dfe15df3e122,0x2df110400e13bf1e,0x2bdf4604082bdfcb,0x6e041764df43b449,0xe01e163b0b63c5df,0x677690091e10101f,0x10107069c5df6e1,0x7de10e05e1001001,0xf90b91fb2df1e11e,0x1e7b2bdf71e1675d,0x3c735df13c13c0e2,0x125dfa0bdf1835df,0x3c3b3b064bfa1bdf,0xf443c13cc6bdf13c,0x33c3b3bc2bdf1c5d,0xf04fe133864df3c3,0xdf38b34a5df3e17c,0xf775df343bdf3845,0x8bf3f8b33bdf23bd,0xa25df190bdfa64df,0xb1bdf225dfb0bdf1,0x3c44bd82bdfb91df,0x2396bdf1133c3b3b,0xbdf3a75df875df12,0xd3bdf2c2df6cf3e3,0x3bdf93bdf875df44,0x33b64df56fa3bdfb,0xf38b334436e107e1,0x121e143431e1945d,0xe32200441410e42e,0xf4411443b43c0e40,0xe411419f2df8f2d,0xc725dfe0bdf22441,0x73df3ca73df13c13,0xc1bdf4473df43c1c,0xdf26bdf3c66c91df,0x83df45bdf3c3c883,0xbdf6c2df23bdf3c3,0xb12a6bdf14451f93,0x3b4c3c85bdf3c3b3,0xaad64dfe64df3b44,0x325df4f0bdfc0bdf,0xdfb7bdf43c4825df,0xd1bdf4c4b73df973,0x492bdf44d91df4c4,0xc783df35bdf3c464,0x2df75bdf33bdf4c3,0xdfb3bdf4c8c2df7c,0xf3c975df19f44a3b,0x4dfe64df4c3c55bd,0x1df02f8aff64dfd6,0xbdf3b62e160ee1b1,0xb61e1a44adb63b87,0xe4125e1733dfa44d,0xdfa45df3b1e41412,0x293f8bc45df4413b,0x1d03df8b4411e462,0x3b12e3b2210e4114,0xe3bc2bdf003b3b1,0xf8bbc2df8b8b3b3c,0x5bdf3b8b3b3b4d2d,0x3df8b3b3b113b3b4,0x406bdf16bdf3b161,0x1165f9b3b04f43b,0x100109b0612de10,0x1e10141df053bdf0,0x2fe10e09b69b616,0x7cf1e13c3b3b3c10,0x3c1e1a75df44f8f1,0xe2f64df3b4465bdf,0xf118b8b1e1001e10,0x1c75dfe3bdf1ec2d,0xc3b3c074df75bdf1,0x7cfec2df133f13b3,0x1414002e42496bdf,0xe4d3bdf8cf43bdf,0xb5bdf43c0e4a75df,0xdf412f084df43b44,0xdf8e1449f2df48f2,0x85df3b3b14bdf0d2,0xe13b85bdf13b11f,0x5e424a6bdf3b185f,0x424bdf1d2df8b141,0xdf43b0e43b095df4,0x44d03df48b49bf64,0x44adb63bc7bdf3b6,0x1833dfa44db67e1a,0x8e168e]) b3Q b3T b3U rfl (by decide+kernel)
def b4C:L LN:=(((b4Z++(b40++b41))++(b42++(b43++b44)))++((b45++(b46++b47))++((b48++b4r)++(b4s++b4t))))
theorem b4h:LevelN true b3P 6 b4C:=LevelN_append (LevelN_append (LevelN_append b6m (LevelN_append b6n b6o)) (LevelN_append b6p (LevelN_append b6q b6r))) (LevelN_append (LevelN_append b6s (LevelN_append b6t b6u)) (LevelN_append (LevelN_append b6v b5S) (LevelN_append b5T b5U)))
def b4l:=toC16 b4C
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4j:3277=b4C.length:=by decide+kernel
def b49:=[0xaa000000aa::a4x,gS::b08,gS::a4x,0xa0a00000a0a::a4x,jU::b08,w4::b0P,s4::b08,s4::b0R,s4::a4x,s4::b0P,dZ::b0P,aI::b08,aI::a4x,e3::b2Z,e3::b08,e3::b2c,e3::l4::X8,e3::b2f,e3::b16,e3::b11,e3::b1v,e3::b1U,e3::b2O,e3::w5::X8,e3::b2P,e3::b3O,e3::b1D,e3::b1F,e3::a4B,e3::b0R,e3::a4O,e3::b1r,e3::a5b,e3::b06,e3::i7::X8,e3::a5w,e3::q4::X8,e3::b09,e3::b1t,e3::b1R,e3::c9::q7::X8,e3::a5j,e3::c9::d0::a0k,e3::b03,e3::b05,e3::b01,e3::b02,e3::b3L,e3::b0V,e3::b1B,e3::b17,e3::c9::d0::a1o,e3::b3z,e3::b04,e3::b1b,e3::b07,e3::a4x,e3::b0P,e3::b0X,e3::b0T,e3::b0S,e3::a4C,e3::a44,e3::a4z,e3::a4V,e3::a4Q,e3::Y0,jV::b08,s9::b08,s9::b2Q,s9::b16,s9::a8S,s9::a6o,s9::b0R,s9::b0Q,s9::b04,s9::b0P,s9::b0S,s9::a4z,s9::a5e,i2::a4x,i2::a4z,jW::b08,d6::b2c,d6::b2Q,d6::b2f,d6::b16,d6::t3::Y7,d6::b11,d6::b1i,d6::b1v,d6::b1U,d6::u4::Z5,d6::b2O,d6::u4::Y7,d6::b2R,d6::b2P,d6::b3O,d6::b1D,d6::b1F,d6::a4B,d6::b0R,d6::b1r,d6::a5b,d6::b06,d6::b1S,d6::b0Q,d6::b1z,d6::b1m,d6::b1y,d6::b1E,d6::b09,d6::b1t,d6::b1R,d6::b19,d6::a4P,d6::b2g,d6::b03,d6::b05,d6::b01,d6::b0t,d6::b0V,d6::b1B,d6::b17,d6::b2V,b3b,d6::b1u,d6::b04,d6::b1b,d6::b07,b08,d6::b0P,d6::b0X,d6::b0T,d6::b0S,b1T,d6::a63,b3c,b2Y,d6::a4G,d6::a4z,y9::b0V,y9::a4x,bO::a4x,s5::a85,s5::b2R,s5::b2P,s5::a4B,s5::b0R,s5::b0Q,s5::b03,s5::b0P,s5::b0X,s5::a4z,cD::a4x,gU::a4x,cE::a4x,0xa000a000a000a::a4x,0xf0000000f0000::a4x,iF::b0R,iF::a4x,eW::a4x,0xa000a000a000a0::a4x,0xaa000000aa0000::a4x,l4::a85,l4::b1v,l4::b1F,l4::a4B,l4::b0R,l4::b0p,l4::b09,l4::a8r,l4::b1P,l4::c9::d0::a4f,l4::b0V,l4::a8x,b2Q,l4::b0P,l4::b0T,l4::a6f,l4::a8u,l4::a4z,b2W,eB::a4x,eB::X8,s8::b0R,s8::b0Q,s8::b0P,b20,s8::a6t,s8::a5k,a96,o4::a4x,b21,jY::a4x,t3::a55,t3::b1F,t3::a4B,t3::b0R,t3::b1S,t3::b0Q,t3::b09,b16,t3::b0P,t3::a5N,t3::b0x,t3::a4z,aZ::a4x,a69,qK::a4x,qL::a4x,i1::b1i,i1::b1v,i1::a55,i1::b1F,b2h,i1::b0R,i1::b1S,i1::b0Q,i1::a6H,i1::b3s,i1::b1f,i1::b09,i1::b15,i1::b2r,i1::b0V,b11,i1::b0P,i1::b0T,i1::a5N,i1::b0q,i1::a4z,b2X,f3::b0P,a5z,b2i,dQ::a4x,qM::a4x,0x505000005050000::a4x,0xa0a00000a0a0000::a4x,k7::j3::Y7,k7::b1D,k7::a4B,k7::b0R,k7::a6l,k7::a4O,k7::b06,k7::a5w,k7::a67,k7::a6b,k7::b03,k7::b01,k7::a7l,k7::c9::d0::a4b,k7::b04,k7::b1b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6w:LevelN true b3P 7 b49:=levelStep_fast (nl:=3277) (nx:=b4l) (decHints b3R 14285 [0x1e21b01e24b14e2,0xbdfd1bdf1e2b1cdf,0xde500fe2722522e1,0x1e36331e5757373,0x3cd2df031843df13,0x873833df732f2df3,0x51e320f8d30e53e3,0x71e371e37311f735,0x550520e58e9df525,0x1bdf551b055154b1,0xf2e5755e0cdf0e58,0x3de573731e51e340,0x1e24b04e21e5737,0xf2260e250e20221b,0x5e208e2dfbdffabd,0x131310e01e802fe0,0x7111f2df31253df1,0xe0b03df811433df,0x331110f030e101e3,0xb13310021fdd30e5,0x12bdf0e41e10013c,0x44a0cdf74421bdf4,0xcdf3cbdf458bdfab,0x44bd4131f140e150,0xb440b0b40e1414ed,0x72f36f82f4110400,0xf4d3f4464604092f,0x3df130332334fb26,0xe2df33bd2df03194,0x3df833533df733e,0x33c0f433723df93a,0x56f43396f0b3419f,0x61f3329fa60df1e3,0x1e3450df1e39366f,0xdf440008df441449,0x7df342b7df0449e7,0x44fd7dfcb7df445b,0xdf434e494bb7df8,0x3f94e2f944d2f4b6,0xf9dfc0f43432e4f,0x4f4144b1270df404,0xf6440bdf14f31b00,0x4b0cdf5070df960d,0xe2f92b634f760df5,0x351f4471f446cbdf,0x340b443434343434,0x376f3940b40b40b4,0x4960f86f99393b2f,0x41d1cdf1444ccdf4,0xf74450bdf467adf4,0xdf448bdfab44c0cd,0x81f4404460cdf7cb,0xe35e494e3f44944,0x424f46f4c2f414f4,0x70e43a2f441f44cd,0xf0bdf422bdf44114,0xdfecbdf4c7bdfab4,0xb6f44d6f4454490c,0xc6f39ffd5e474744,0x334aa6f474646844,0xf031a43df130332d,0xdf733de2df339d2d,0x3df93503df833633,0xf332233490df3392,0x1e359f49f33f2f07,0x9317fa33290df69f,0x4b14e291e3e6f1e3,0x1e21fadf221b01e2,0xdf222b61e2d0cdf5,0x3b1f74f302fe26db,0x964f79f9af6fc1fa,0x84f99393a3f80df3,0x100fb2120e12029a,0xdf0064f00fb1e101,0x1fb0e121465565d1,0xb4e171a1fb131122,0x1fb11417794f47ff,0xdf33232189f1e171,0xf130112d33202693,0xf0338d2df031b43d,0xf38373de2df330e8,0x322331bf332c3fb3,0x131dffb31071df13,0x1dfa33961df73311,0xe31c90df13eaf3b4,0x2621331371331370,0xdf1a61166a2520e7,0x61b3df88a66a16b3,0x27a0e727a66a5757,0xf1a77113a73711a2,0x7f17a17799faa1a9,0x3fe22b1e2177175,0x6e2c91df10e27226,0xf9b314e2722191df,0x4e737373735e73a4,0x72524df78a0df202,0xfb15167f0110072,0x46556d14df00f6f0,0x277971dfa21df724,0x770e137041df3a72,0xb9f151df177161df,0x177d0f03ffb1e0f1,0x520e7117fb77f144,0xe530335532328332,0x65533003944df030,0x3fb113270e322373,0x1e3d4f9b3137170e,0xf113f3770e371e37,0x794df1a7f4e18f4d,0xf655752b67b9889,0xe120e1b21df2211f,0x97f3e17131141df2,0xf71e1f0f11e77b99,0xdf202170e1e4f87,0xfb2fb2265dffb3c,0xf00fb14b1d7f0110,0x2446556055df00b1,0xfbfba71dfc21dffb,0x751df1a77a113322,0xfebfb108f1e7f1fb,0xa4ff7fb7febc7fe9,0xffbfb15f31131441,0xa2a29c5dfaa202f1,0xa59b5df5a07700,0xaa5df9a5dfa0e0aa,0x2aba66a51b5df5a6,0xfb11a22aab71dfaa,0xdfa1a851df13377,0xf7a70f0eafc0dfdc,0xacc0df7aa7a7ec0d,0xdf18d0df87fa7373,0x2d0df1e1011ff5,0x18f12145f1e79009,0x71df0e12211c71df,0x171eaf1031df0e11,0x145f17799f9f3e17,0x208e21b1e217134e,0x81df2e222f12217e,0x1a39b3ae17e27224,0x102e12020032125e,0x113655330030031e,0x1a17130e120e1322,0x1132e13139b0e35e,0x2e1212646df1a212,0x146df00a1b0a1e10,0x11d71dfa121a6556,0xe1a131241df0e122,0xe1c31df0e1261df0,0x72e1a177ad0dfaa1,0x56df1fd0dfabd0df,0x91b0dd0df1e1011e,0x95f22110b6556900,0x7131341df0e120e1,0xb17799cd0df3e171,0x1ed0df1e1f1f0e10,0x1e24b13e211271,0x214262521e6df202,0xa77a3fb441df3221,0xe223f1221fbdaf1,0xaf311e255f2e0df,0xdffbafb9e0dfa3fb,0x76df22cd0dffbce0,0x6df0e203e2857dfd,0x2260e2917df0e2ff,0xdf322f223f2d37df,0xbafb8e0dfa3fb6e0,0xdf2e280ffbbe0dff,0xdf6e21f0df223e0,0xf3de0df3a31af34e,0x28df3297fa2afaf9,0xdf022ae7df0b1e2c,0x282db7df232021b7,0xf1a37322fb113234,0x1dfaf0df2213a51d,0xe23e0df2e0df2280,0x223af2ff0df0e230,0xa01df392601df5af,0x701df8f0df2b87df,0x20327f0df6f0df2,0x5afcf0df2df0df23,0x9f0df3418df601df,0xf0df30e23f0df131,0x31939134f0df737e,0xdf5f0df3b7fbf0df,0x1df9ad0dfd0f001,0x39370f34af3994f4,0x51e2772999f6af99,0x48df2826422758df,0x3fb11a727426252a,0xab51df1223a541df,0xf0e2f01dfe01df21,0x22ad01df72e2723a,0x8dfbe21b8df478df,0x101f2e1202f2e2c7,0x4e2711df5e271713,0xdf12a37314141414,0xb78df122111e22b8,0x2112727292d78df2,0xe2717131641df2e1,0x11df24e0df122111,0xe102f11e27272928,0x9af1177113411df2,0x511df121125b8df1,0x2f1727292611df2,0xe20e1711921df9e1,0x24e18af111e79e10,0xdf7e20ae2389df1e,0xf3e2f91df10e2e69,0x1df18e24bf70e290,0x7fe9f421df12f322,0x7f85f9a03faafa3c,0x1df99393a333f394,0xe21de21b0e29a82,0x22901df6e23a1df1,0x27e17373ae12e27,0x30e0323294adf332,0x46553300300314b1,0xf133232781df3324,0x1df3312f0e31f71d,0xf73311fb314413e7,0xdf310e0dfa33a61d,0x1e0df133561dfc51,0x5a20211fb28f1331,0xa00a151a0e0a2525,0xaa2446556a5adf00,0x81df1aa2a2881df,0x771441775f0dfaa1,0xd51df0e13a741df3,0xdf1b31df0e17711a,0x6900900fb1e1077a,0x81df1e31df214655,0x1417799fb2e1212a,0xe1717131941df2e,0x11e2110e2171e1fb,0x2a6adf201e2c6adf,0x3e211224262b6adf,0x81df6f0df2e22bf1,0x3fba41df32211e21,0xbbaf31fbdaf1a77a,0x1dffbafb531dfa3f,0x6adf2e2dd0dffb83,0x2e6adf0e200e24bc,0xadf2260e2f6adf0e,0xdf6e222f2bf0e217,0x1df6e2381df227f0,0x31dfa3fb231df351,0xdffb731dffbafb4,0x931df3a3631df3dd,0xa7faa31dfa2d0df3,0xadf2012c6adf16e2,0xa7adf25287adf297,0xdf2e2113e2112212,0xd7f132211e29b8f0,0xa125f132e167f1a1,0x1b01e2113e22e171,0x22aadf202f9adf12,0xf21223f14e212625,0xdf29b2af0df2e81d,0x32212091df122e01,0xdf33e1b9f1a1e7f1,0x16c0df5c0df11d31,0xe1cdf530332e171a,0x320cadf332326035,0xbadf33080336332,0x1dfb81df3ab36553,0x3232591df332334a,0xb671df31371e370e,0x51df31a0e3135f3f,0x739d0df133761dfe,0x3d6adf031e101133,0x137373300301bdf1,0xe12321231e1fdadf,0x1717134e13137330,0xcdf87adf1e20e131,0x32e6adfa6adf22f1,0xdf2ceadf1e230e20,0xf25fadf2fadf2bea,0xe290f35e25bfc81d,0x1fb1391e2391df31,0xa313a51df1a37322,0xdf97adf1e23f31df,0xadf3233e2002202c,0x42bdf28232bdf21f,0x233e26a1dfd81df2,0xdf1e2491df90f33e,0x61dfa3221fb13611,0xb1e21343f1a3733b,0x323202002212cdf0,0x24282c5bdf225bdf,0x3232e27a1dfe81df,0x811df1e2691df90f,0xa373221fb13711df,0xbaf1e100e1343f1,0x1212aeadf0074f0,0x6d6bdf1841df2020,0x421df0af2e10b655,0x1b01df21212bf0df,0x30e10b19b9bc01df,0xe171a1fb1177f2e1,0xa28bdf1a988961a9,0xa299a2e1a6757566,0xa11e7a1212891df1,0x1e1b4f11771df2e1,0xdf13c61df1451df,0x1e20e171171a71da,0x82662222cdfa7adf,0x1e270e2572beadf2,0xe28a1dff81df2ab,0x3e272e27722cf0df,0xdfa3551df31fb1a7,0xdf1ab51df122ac41,0xb6adf22551e2ad41,0xeadf232bdf2f6adf,0x1df9b27267273e2c,0x72e272df0df0e29a,0x2a373a7171a74e27,0xf422551e21771772,0x6252deadf28207ad,0x1df9b224249bdf72,0x1df21f0df55f22aa,0x227272e2ff0df269,0xa373a7171a723bf7,0x31df1e100e177122,0x56eeadf00c1f1b05,0x251df2120e121265,0xfaaf9e0df2e10b61,0x1df2120e1277001d,0x3e17115f0e10b101,0x170d0df113cc0df7,0x1df0e5d61df0772e,0xfadf00f80df0063,0x2722b6c41df0e576,0xabdf7351df202007,0x3f9b371df7651df6,0xf1e74af33f1af9b5,0xf7111df27272d01d,0xbd0df0e7651df77a,0x7330e7a7373171fb,0xb01e24b14e217717,0xe21fadf0e200e21,0x22f10e27d2260e25,0xb1316e272290f6e2,0xeaf1a3732e171a1f,0x2cdf122122177113,0x242bdf217adf4223,0x2a5f12ab2722fadf,0x11202f12e275af0e,0xfaf31fb1fb0b40b4,0xfa4d0df343f345f3,0x7e41dfcafaf0fa0b,0xdf1e101105f30f7a,0x3fadf0079f1b0831,0x2120e120210b6556,0x5fce0df1e11b1daf,0x212110b177401df8,0x28fc11df1b11df21,0xf1131661df3e1711,0x1e1711a57f16d0d,0x31df142cdf1e61df,0x31df0e0b61df9009,0xdffaf87786fadf9f,0xdf2020043f292aeb,0xf1471df6cbdf9a51,0xf17799de0df1ea1d,0x3f2928af1411dffa,0x661df65f9d11df24,0x313771fb1fbed0df,0x37a7ae4f861df0e1,0x31df151f61df6113,0xfadf8884f27adf6a,0xbf2b6d41df0e5764,0xb51df25255726270,0xaf1fa1df138f2b2b,0x70bf1776af821df2,0x775f7f11df272721,0x737861df171fb89f,0xe2770e17177d0df3,0xe21b7d3e25fadfb,0x601df6e248f091df,0x340b402f2e23bf22,0xa3651df31e4a40b4,0x44051dfa5d0df443,0x1bc6adf2e2e1ff4f,0xf1cdf0e202cdf0e2,0xdf2222cdf0e250e2,0x1df6e222f10e232c,0xf1316e2b91df2270,0xdf32e1c9f1a12c0d,0xdf113e61df1a3d61,0xcdfb5cdf2e21af61,0xcdf0e277cdf0e2c5,0xcdf22db0e250e237,0x27a1df0e223f221a,0x2aa1df0e2801df0e,0x48fa5f1e2f01df0e,0xf7c0df1271df3122,0xdf32e1c4f1a18c0d,0x8f113471df1a3371,0xb02bf122110221a3,0xf2d81df21981df11,0xdf1f81df29b2c81d,0xe1f71df10e21091,0xf0e1081df0e108f,0xe1681df581df9e1e,0xdf9b9bb81df4e176,0xf2b91df9b25e1dc0,0x2491df2381df181d,0x91df7672762391df,0x7f9be71df73bf777,0xdf6e717713e79bf,0xe70e25e7291df7ec,0x2a1df1a1df10e712,0x25bf26a1df25fcdf,0x8fa5f8a1df29a1df,0xe91dfd91df60ddf4,0xa1df1ac0df9c0df1,0x53f4a1df2e1d9f10,0xdfea1df1fc0dfd4f,0x101a9ffa1df11c90,0x7001008cf0030301,0xf90403df800733df,0x1e06bf033443233d,0x663358feb1df3301,0xe0114e0130330300,0x10e012e01010111,0xfc1df4464f10101,0xf55c1df6011e0101,0xdf0100662c1df568,0xe017011e010013c1,0x5015122014c1df0,0x68356262f3df0e21,0xe15060e52b562e53,0x71443d1df0050050,0x560e567754456515,0xf0151e0151e0560e,0x45505054e030744d,0xe0501051e0ec1df4,0x551e050e0515710,0xe0100e36df0e071e,0x5e010015e011e01c,0x6df4e15e01e16556,0x1b010011b0110f5,0x2e11d1df3e1010,0x90e00e17112d1df1,0x105061e16556900,0x2141e0141e01e101,0xb080eb7df4e0204,0xdf164540401043e0,0x94f40e0404148d1,0x9df022091e07bf0,0x20609df0e21e014,0xf0e02c080329df4e,0xc1df6041e010ac1d,0xd1df1668bf5b5f59,0xdf41e0bc1df164f9,0xc1df000c0047fdc1,0xdf480e4244291e0c,0x4014104054544ea,0x55472e450e454141,0xf6550e4104014104,0xe121741450404d1d,0xe141414140e12140,0xdf44e10400e12200,0x41140e1411744dc1,0x3c1df1e1010401e1,0xf45446460406d1df,0x16160e1616416c1d,0x500e10502e150e15,0x540d1df89f161e10,0x1e1010501e151164,0x5110507d1df4c1df,0x11b1b001120051e1,0xb0101b0101b00e12,0xc1df0e02e11b0111,0xbfc5f5e14546400b,0x105064e174e1009,0x10011b01101e101,0xcc1df5e1011b001b,0x1e162e165567bf00,0x101011061005006,0xe1012100e128e11e,0x10e1df1011214b0,0x32f7e150e160e101,0xf9e1df8f1df2f1df,0x110f1df55abfee1d,0x5e16f1df1e19f1df,0xf557f1df6e17e1df,0x122f22e153e1be1d,0x2e1df1e1211b1b1e,0x150e1db0e150f0e1,0xdf1df3f1df132f3e,0x55f1dffe1dfae1df,0xdf1ef1df111f1df5,0xbf1dfaf1df3e1ff1,0xcf1df5e18e1df6e1,0x35330e153e163f55,0x2df031c43df1301e,0x2f93ef2df837337d,0x33202df002df3e36,0x36633102df70e366,0x30e766371e371e38,0x6a60fca3dfa06055,0x2df17b3df1a02df,0x3786685757611667,0x1737070730110387,0x2df602dfb02df771,0x117810e7902df780,0xf33d04df33223177,0xe5332330e23402d,0xb630e51e35f3df63,0x31953df13033732,0xdf7317330030c2df,0x372e3e03df133123,0xe00e71e373342f7,0x2df03924df0512df,0xc14df44f6f0e030,0xe576011e050012df,0xda2df0e066e02df0,0x223df70014e030,0x2df0112dfd03df1,0x530e01700772e07f,0x301e31516332b335,0xe51e3844df030e5,0x3301101e3002b63,0x33886e3813387310,0x88f3370870370770,0x2dfcb2e313632b2b,0x763a12df912df3d1,0x72e37876b12df737,0xfcb3177377131e73,0x373812df73f3e12d,0x9818be73c12df737,0x192e1094df9294df,0x2b690e57611694df,0xe1011031ea2df118,0x122df0e171310100,0xe70e1322df7222df,0xc25df03171e18191,0x31e0f15df0302332,0xe08833e15df8330,0xb2df0e0a53df0e03,0xdf813df008070e08,0x30e033f2df100323,0x1f1010e0330e0330,0xb0c22df0a45df44b,0x5df5b22df6011e04,0x30fa2df0e0668575,0xbf10913df08072e0,0x2dfa22df0922df0c,0x70e018090081e082,0x2df0ab2f2a5dfa70,0xcf6071e0ab5df063,0xdf0e066852b5df50,0x13df03073e0300b2,0xf8532df0732df10a,0x980e0772e0ebffb,0x1e3306df0742df,0x32cf73011e0f32df,0x773df2b2df0e088,0x83734e0042df01fe,0x3d5df9406df099e0,0x7011e010102d5df9,0x3df3b2df1e08782e,0x3df0e06a2df30087,0x7070e06b2df0e0b5,0x13c32df190090110,0x7710e011007075e0,0xdf9506df1842df11,0xdf00e10932df9a32,0x111e0e32df2e7b32,0x2e10710100100110,0x101e11e71cf00e10,0x26df13223e101010,0x2440e21ed1df13b,0x630e533111b031e1,0x1a63df111e0d16df,0x1523df0e18171300,0x2df1303101e2df0e,0xe010110013cb11a4,0x11e010101e31013,0x100536df630e533,0xe010e0101012e01,0x10e0130011e01301,0xf13746df1452df0e,0xe10a0b0ba0e11c1d,0x52df6111b0e42df1,0x14b2df1006680e50,0x2df310043df01e13,0xf0e1623df0e1007b,0x101e5fd42df10e2d,0x100107152df7070,0x91e10b46df90b90e,0x46df690e576111b0,0xe1315b2df100d,0x2df552df10071713,0x1100177101091165,0x3957df0d72df0e07,0xe024420e0ab1df0,0x10e04b034b0562df,0xdf58e6df5462df60,0x8074e010e066262,0xdf0662df010b13df,0xd52df362df03772,0xdf0d42df0e62df2e,0xe0173f0552df0272,0xe76dfe72dfb52df2,0x52df08b1df3a57df,0x51f35c6df3231b0a,0x2df637f6df3cf323,0x47dfa17df572dfb6,0x6a62df962df40f38,0x2df662df0e0517df,0xc62df2e0a63df77,0x62df0072df0062df,0x398f3d62df330031,0xdff52df3472df5cf,0x812df3672df03e52,0xdf4cf1cf1e03cf30,0xd43122df602df372,0x32141223628df332,0x303a7df234008df4,0x30b7df033be7df0b,0xf8330e7dffb7df1e,0x8370e30112e09b7d,0xe3c8f133723df931,0x2df33282df930300,0x8e82df6439003318,0x442648d1f83368df,0xdf5858df5a82df42,0xdf5882df67764682,0x3011077886685058,0x37a2df380143df08,0x8fb82df18c13df13,0x8582df782df73739,0x2df9788787982df7,0xf1320e323578dff9,0x1392df292df1992d,0x2dfb8f3892df730e,0x1c3fb92df792df49,0x2df137171301092e,0x2e3e52dfd52df1a9,0xf1822df13582df37,0x9ebf73773171192d,0xf192e124427b8df1,0x288df792e711a78d,0x7130010110b3f119,0x792df1f52df0e171,0x90e1772e13b92df1,0xcf8df032201770e1,0x302440e20280df03,0x9f8df533011e04b0,0x2e0a8f0010e06635,0x823dfd13df00807,0x130330e033a2df10,0xd33d89df332230e0,0x2233359df330e212,0x19df033749df2c30,0x33a39df429df1e39,0xd53df132e0029df8,0x33df71e3082df031,0x23df9311a2df833d,0x33000e32a2df1339,0x3f922df0e35a2df9,0x5b9df33223900338,0xf5332330e2344f33,0xa9df51e36635ba9d,0x53df130338366359,0xbcf033f72df031f,0xe13df3183382df33,0xe30a2df133a23df,0x3222df871e371e37,0xf132e123329e9df1,0x9df733773311eb9d,0x11363df11031132c,0x1171713001c72df0,0x37118a2df133152f,0xe32230f9df331131,0xcd9df2d9df3319f0,0xf1e31d9df0d9df33,0xd9dfa33bd9df5d9d,0x63df130339d9df34,0x3733001b72df0314,0x130323df813df318,0xba2dfaa2df2e352f,0x3932df1e39a2df33,0x420e3c0f43490df3,0xae9df4334f9df0b3,0xf333f9dfee9df1e3,0x31f9df3de9dfce9d,0x3033673df573df4e,0x3a52df031273df1,0x52f1330031837310,0x443a32df1e3ca2df,0x31e01014b030e03,0x534adf533011e04b,0x3303030330e0663,0x852df800e33df73e,0x952df100233df900,0xa44a0e0130091e0,0xf1e050350fb2df0e,0xb2df6011e050bb2d,0x33e2df0e06680e5a,0x92df9b2df0cb2df0,0x42df0e0343df2e01,0x170e07010f5f010c,0xadf09fc9df4490e0,0x57576011e01010b7,0x73df05e2df0e0669,0x16cf010b42df039,0x170e010e0107074e,0x10d9df4449f170e0,0x26adf05c2df0e010,0xadf4c2df60110f03,0x662c2df8d16adf06,0x7c2df0036e2df0e0,0x74e0292df3c2df03,0x2df2e010913df080,0x902d2df0e42df0ec,0xf359f30e01912df0,0xdf1d9df356f3ae9d,0x34b26adf253df5c2,0xc2df6336adf8c2df,0x96adf56adf5d2dfb,0xadf693f9c2df20f3,0x3263df6c2df1e046,0xcc2df33003a52df0,0xd2df1d2df3682df3,0xf07cf2e0392df934,0xdf03900d2df0352d,0x8c2df30a12df36d2,0xdf3d2df9b32df1e0,0x2d9df0b0b07f9702,0xdf05c2df0e16bf03,0x2df002df110e026a,0xfc7adfdd2df0e5fd,0x13562df11300d7ad,0x130e1ed2df872df1,0x12df1bb2df1c22df,0x1100171810032e10,0x1b0324421001cbcb,0x1df131b07c2df3e1,0xe9adf14e2df3e10e,0xf67e2df0e59cf611,0xf0662df103004aad,0x73df18e2df00772d,0x1cb2df1cbf131e1a,0x102e2df33e1112df,0x1cbcb2e17181dbf0,0x3552cdf5301e3100,0x1553cbadf3363360,0x66353badf51e313,0xdf30373df3105e30,0x362f931007331e22,0x370030370942df13,0x73336adf031e101e,0x31310e04dadf7337,0x7173e101012e313,0x110ce2df1073730e,0xb14d18c2df2e11e3,0xe2df1ae2df737731,0x1173731e13cf3e1c,0x24427e17ee1be2df,0xf03031e062cdf030,0x883366bdf83315bd,0x34e033030e030300,0xe030e0103030e03,0x10103d9df0b0b74f,0xc6bdf04f2df011e0,0x1008680e56f2df6,0xe015f2df482df003,0x7080e0180e010013,0x2e1a9be9df901010,0x757678bdf1911619,0x13df14cf1186685,0x781d02df13b73df1,0x5f10473df1101a3f,0x7088f13dcf101e1d,0xa0e171170e18181e,0xfd43df6a61fce9df,0x9c2dfdd72cdfc7ad,0xf79f2df66351e766,0x563df8811f7357bd,0xdf383113df3962df,0x10b8f8f2df83bf2,0x7018e02dfdf2df81,0xf73ccf783088f837,0x13df13378878b12d,0x317f398203df810a,0x34d9df366f3de9df,0xd7adfe43dfdd2df6,0x3f2c2df21f382cdf,0xadfae2df346adf69,0x7bdf833df9f2df4d,0xf7e2df30e8e0cdf5,0x3a62df262df3663d,0xf003df383af2df2e,0x83883492df93303d,0x3df98312dfcf2df,0x2df3ccf8392c1df1,0x32df1e8ae2df38f1,0xe9df69f98ff2df8e,0xeb1df5d9dfa60dfe,0xadfbc2df0e5f43df,0x102df737756adf06,0x7857bdf79f2df553,0x373b62df763df786,0x3dfc82df373882df,0x52df77ab2df7c0,0x7030cf7730e73101,0x11e733778701717,0xf0e5053df4244217,0xe5767766adf4cc2d,0x47bbf732b6bf2df0,0x839bdf7f03df5435,0x87373d62df863df7,0x1077c73df7213df7,0x870303532df1e710,0xf0b0bc1f17713377,0x1b0ec2df1e106d9d,0x1366df2df0e57611,0xdf10061313df3e16,0x413dff82df113e62,0x300e702e1070811,0xf80df1e100100101,0xcf07d9df76ffe9df,0xb680e576071e050e,0xdf005abdf0513df2,0x87182df0083f0963,0xe07613df092df003,0x77032e070e077078,0x32d30f9df3230701,0xf0114b1253df1002,0x833df7630e11b08c,0xb6ef2df853e0cdf5,0x3a8f01a63df11e02,0x13c3fb3f18373300,0x70310101012e052f,0xdf2177111e011073,0x2aa2df44ccdf4573,0x2cdf1353df4dd9df,0xb1176adf41d2df19,0x3df7f0cdf7933dfa,0xebdfd8f67bdfab00,0x813df2d43040223a,0x1b63dffabdf0bbdf,0xf1377995cf1d73df,0xb92df1792df38a2d,0xf3c1dfc23df6cf11,0xe2df13771010652d,0xfe2df31c32dfd8fb,0x2df342df030ee2df,0xf802df033dfa3f24,0x787acf803df8322d,0xb79f33522df622df,0xd2df1e108d9df0b0,0xf0e5a33df6111b02,0xe15e077bdf6103d,0xdf272df11b1913df,0x7119c92df1131c23,0xdf131001770e1010,0x2df1542df10101f2,0xf91f9df900711890,0x11e0a2cdf0909d9d,0xdf0e8701cdf79810,0xe0900393d8f30c63,0x2e812e0ce2df1076,0xdf86f2f9df84f700,0xd2df151453df6ad9,0xdf0e5761186adf63,0x53050663782b6203,0xfd63df2b2ba13df5,0x2df3737033df372d,0x817710104c1df7e9,0x2df70302f2df7317,0x3df323770e171764,0xed2df32ba2df3367,0x4d2df3c2df3553df,0x3df3fdadfbe2df3,0x3df8f2df3b33dfc,0xf423df30f23df233,0xf3dfbdfefbdf323d,0xdfa73dfe63df8e2d,0xdf362dfa42df3e73,0x82df0e35a2df3472,0x42f3c73df213df32,0x2df52f792df782df,0xdf3a22df5f2df3b9,0xe5ff02df413df9b2,0x2df72fd23dfad2df,0xdf3743df613df375,0x23df0f2df3fbfc12,0xdf442df0142df30f,0x39f133df903df603,0xf001e3722df422df,0xf830ce2df1e0653d,0xf001b04d0883c33d,0xdf2e083834e0f63d,0x290df35e08de0d92,0xbd9df329f33f9df3,0xf5753dffd2df58f3,0x5d2df4c2df53b2cd,0x2df77396adf16adf,0xf92b57bdfef2df9f,0x3df9cf301cdfc33d,0x2e3572df462df307,0x3df933df3d82df37,0xf6f2df3892df73b3,0x52df77db2df3b22d,0x77375c1dfa33df72,0xcf7c33df9730cf73,0x50dfca2dfe6f2e72,0xcb853dfcb09a2df4,0xb6ccf1e7676d2df0,0x3dfcb1e07543df72,0x2df2e7672df0cb17,0xe7743df0e700798,0x7072e0152df70770,0xf9df3f2f3107018e,0x5c2dfcd9df396f34,0xdf30e11b26adf8cf,0xdf5753dff43df202,0xfe43dfd43df53b2c,0xf653df982cdf72cd,0x72df1273df13a2cd,0xf3053df2e3a72df9,0x3553df353df1a82d,0xdf1c22df13992df1,0xecf32e1212df1eb2,0x632dfd12df3853df,0x11f32df1653df911,0xdf3231a02df453df,0x12e1df32371f35f9,0xf063df114b1273df,0xe1a5cdf95cdf163d,0xf5073df763dfdb30,0x663df563df53bacd,0x63dfc63dfb8cdfdb,0xdfa8f662df7acdff,0x82df3863df2e3772,0x73dfe63dfb63df1b,0x2df1c90df3e73dfd,0xdf032df1c53df3a9,0x2e178f1e53df1132,0x12df3173df963df3,0x3dfc63df11732dfe,0xfd63df11042df1f6,0x2cdf03024421b02d,0x3008383103023e0c,0xe044c83df030e030,0xf9df3233e0303035,0x3df193df00232d30,0x1b0093df0134b1b9,0x393df631320e04d3,0x3df293df1e068535,0xf83df3b83df03c9,0x383493df3c83df30,0xe83df3a93df793df,0x80593df2e0d83df,0x30303a83df0893df,0x83df8993df800300,0xe1002191f0e1219,0xe11e04d1010114b,0xdf00e11e01150e16,0x80a3df001a3dff93,0xdf00e13a3df11855,0xe93df011010e02a3,0x105080e100e101,0xf4df12b1e1511001,0x2b61e172b62b2b6a,0x3df03fe1512b2b67,0x1671622ee198894a,0x300301102440e216,0x3df181db11611511,0xe151e163e15151ea,0x360b30e10060062,0xa3df115113003011,0x162e1515160e1a1d,0x602e6061150e160e,0x600e620e66c6df62,0x6347df2e6cf6df60,0x66a3dfa7cabe6db6,0x5b1e65ba7a3dfa1e,0xa3df3e65b602df7c,0x476867c87df76464,0xe83003080b024427,0x568a6116889d7df0,0xa3df160f4b3df165,0xf9a3df0e8a6a3df8,0x76867a722690e899,0x83003082c028a0e2,0xb3df1a688739df0e,0x1668575a68a66a1a,0x3dfa0e8aa1a5b3df,0xb06244291e8acaba,0x163e16161b063e11,0x11615111aadf0067,0xe151516162e16616,0x188110b3dffa3df3,0x27474721153e1515,0x677117ab7ab41147,0xbb3df0e764654522,0xa3df7a3df1cb3df1,0x160e1a10e79a3dfb,0xf82b3df802df716,0xe75656ab6177186,0x61b061e107676a,0x11b163e100615117,0x116aa3df11a57f16,0x113b3df902df4e15,0x6117151161511518,0x1db62adb67f9dfa2,0xdf6bdb685cdfdb1e,0xe127cdf6bdb687c,0x68a3dfa6ba0e60e5,0xfacb3dfbb3df1655,0x6b19b3df8b3df1a9,0x65562e151515a3df,0x151550e1b02df6b1,0x715150727672b727,0xe560e70707bbf70,0xdf55c3df5a0e5172,0xfa3c3dfa0c3dffb3,0x74c3df0e75571c3d,0x2e5eb3df52c3df0e,0x57553e7557557557,0x102e1012160e1215,0x7e100e160e101016,0x6c3df9c3df8c3df6,0x5600fe165567c3df,0x1f0e7270e153e165,0xe04d70015150027a,0x755e0cdf57567171,0x3df05ec3df51e017,0x57bc3df00cc3dfac,0x52e00e7dc3df0e75,0x7007050755055050,0x4b04e27557557700,0x71e25220221b01e2,0xe2dabdf11e2cfbdf,0x201e57502fe002f,0xf21e05ccdf8f9df0,0xe01b2e04b2e0cb9d,0xe11e54e010010052,0x446441e10102fe01,0x7df44b7df3404408,0x84554434e494945c,0xe3432e474946d3df,0xdf55041414048540,0x44155475140e5cca,0x454543435d3df445,0x5454545454473743,0x1e573734d3df3e54,0xe102e10130adf11,0xf5e15111dadf1010,0x3df54bd3df49dd3d,0xdf2e500fe14554ed,0x1e24b14e25e1cd3,0x1cdf5227cadf221b,0xe27de210e270e22,0x4b14e21e57373de5,0xadf0e200e21b01e2,0x10e21de21225229c,0x2e4df1e55e11e59e,0x3e5994df5e52b3e5,0xe52bbe53f3df4e57,0xf7b4e3df7b2e3df2,0x2021e75e53e73e3d,0x65005252765df65,0xf144800500514b15,0x53264f3df215455d,0x58eb65767f3df64e,0x62e53a4f5e3df544,0x4b13e2f57df62565,0x242ed6df202001e2,0x536830e25124e6df,0xe25522768f3df61e,0x2de3df50e27e3df0,0xdf225656562e5653,0xf0e203e2167dff76,0xdf0e2827df224f6d,0xf3252227df0e2f27,0xbe3df66556369e3d,0x263e28e3df2e25b6,0xdf365530e2ee3df2,0xf565ae3df65b3ce3,0xe7df0b1e28322e3d,0x2423202fa7df022c,0x32265532392ec7df,0xdf0e2739f3df3655,0xdf82e2328e3df7e3,0x223e3dffe3df20f3,0x255e288e29b8df2b,0x72b42b2b4342b2e4,0x5738354545454be2,0x5252c4adf352023,0x44300500514b150e,0xe3532321524adf1,0x535e533ef3df5445,0x65535573af3df32b,0xf0e200e24b52e256,0x270e270e2522e5ad,0x7373de50e27225de,0x22d2cdf51e21e575,0x1e230e2032e5adf5,0x221e52758e272725,0x1e257735573731e5,0x3233e20022e2cdf5,0x727262bdf527cadf,0x57355221e52758e2,0xcdf0b1e25773731e,0x4bdf3232020022f2,0x2e5bdf236bdf2428,0x32104df80e23233e,0xdf87383655322565,0x58757557550e64e3,0xf567757752b72b77,0xdf88aae3df65cf3d,0x4df2bbf3df2b6fe3,0x56563e72b62b2b40,0xe2b6565652b62b56,0xe24b14e20e51e761,0x7cadf0e200e21b01,0x25de210e270e2522,0x52b57373de50e272,0xdf42203cdf11e21e,0x28cadf252bdf2f5a,0xd8bdfe8bdf212724,0xde3df22504df3b22,0xf3df2104df2ee3df,0x6567272e27277220,0xb6f3df6778380e35,0xcdf1708722575652,0x1771778007007113,0xf8bdf87202007272,0xe7877ce3dfdf3df,0x737756561f3df282,0x233575652b862e73,0xde21b52e262bdf8e,0x452e454540e27225,0x2545475737354455,0xe2e2cdf0e21b52e,0x10e270e2522d2cdf,0x373de50e27225de2,0x235cdf52e21e5757,0x2e6cdf0e297cdf0e,0x2210e239cdf0e252,0x50e2504df2257e25,0xdf58b3df3df300fe,0x2fecdf17721e5cf3,0xe72ecdf72772771,0x3df9ecdf77172712,0xdf5e73b5e3df3bef,0x742f5e73bed3bff3,0x3dfe3f304df004df,0x6772b204df64e76e,0xe21b01e24b17e277,0xe250e25cadf0e200,0xf11e210e27d0e260,0xe2604df61e2c04d,0xe22b0e2704df0e28,0x1310e2a04df0e260,0x381632b32e161616,0xf62b04df12162b11,0x22b2904df282804d,0x616161612a04df26,0xd02df8162b2b62e1,0x138df41e0162b11,0x108df402587df41e,0xdf00b4e01a7df200,0x41e05040e090fc7,0x40414f14df16454,0x314df82e0d0f40e,0xe0999df509df0220,0x459df709df00e21,0x90e29df02c4e0220,0x6041e050814df0e0,0x166614df0e5714df,0xe0914df1f6f024df,0xc1e003fb14df41,0xccdf4420a14df80e,0x2bdf0e46b9df2446,0x401470e14cadf47,0x8bdf44040bebdf44,0x4b14df41224df14a,0x144124df0e141474,0x2df7104054104771,0x544646040e14dff0,0x41b09f9df4204754,0xb0a7cdf01b051b42,0xdf1b100e1d6cdf01,0x914df0e0111b049c,0x9f224df414545400,0x14df050e0551e0fb,0xe1df151151515512,0x510112df01050517,0x2e01be0af9df0015,0x4df11e5414df6e01,0x3df5e059e0177f12,0xbf9df1b015510e9,0x12bcdf0e01b01b1b,0xdf51b1b1101b100e,0x7711e5314df00a14,0x10505514df515151,0x1551551001005070,0x11b0cf9df11e0551,0x724df10101012e0,0x4df162b2b6624df0,0xd5f0102b061b4f82,0x525051b525162b10,0x500e5055214b1510,0x1155752e11cadf50,0xf634df134df51515,0xe5234dfc24df834d,0xf551511e71434df2,0x511511511551e24d,0x11550e17711e5171,0x3e5251b59f9df525,0x2e1c6cdf0e5b7cdf,0x134df5115559cdf5,0xd24df934df734df5,0xdf1534df2e5334df,0x51d9fc4fc34dfa34,0x1034dff24df0e515,0x18e1df151151e155,0x50e178fb34df11e5,0x120e1df9df120e15,0x1511cbadf1102e10,0xde11e51e3f34df5e,0xdf0807e1e34df2e5,0x4e034d3df5835706,0xfee08757e34df506,0x73044df34e0144d,0x24420e0505805ce,0xe050e04b054b050e,0x54e050155e6df10,0xe05505070b44df05,0x73f1e0550505053,0xf04df5086df7c0,0x235d3df57c6df325,0xdf5bf34df50e0663,0xe5c17df5b40f5037,0x5b0344df06052e00,0xb3444df365533003,0xf3544df0361e0635,0x2b3354556560812d,0x8082348432643225,0x550e08383003303,0xe373932b630e51e3,0x5220388003390300,0x51e02440e2050580,0xf0050157f8df10e0,0xc44df05052e0244d,0x3322531e050e0570,0x22338330e235352b,0x30e0838300330380,0xe51e3644df030e5,0x930800e373932b63,0xe03445388003833,0xe04b051e01054b05,0x305033015810e051,0xe070902b500554e0,0x20e5852531e05051,0x150e065500151500,0x244df00e5010e575,0x52e073731e53003,0x7370351e00e50505,0x4114274747271e50,0x5847575177177ab7,0x3bd44df898bdf754,0x7799444df3bf44df,0x44df7750500e7373,0x60303c12df737370,0x5533575652ba44df,0xe51b050054e00e58,0x1fe073738e050072,0x171e07701e72e070,0xde44df9d087710e7,0x7080085e7544df09,0x60062e71e0707070,0x20e5ef9df52580e7,0x511e5db1e51510e5,0x5244df510e569cdf,0x44dfd44df31e51e3,0x44df01fe58bd4f3f,0xe12df3e44df6b351,0x38d3df383231e56b,0x82b630e1061e1032,0x4d308112b62b6530,0x254df61954df1311,0x454df38383554df3,0x16313654df1632b3,0x82b632e161611661,0x1162b62b3854df2b,0x3df162b0e188f388,0x2b6611687d3df8fd,0x188f812b62b854df,0xb6354df61a54df16,0x1da0df754df162b2,0xe58525162b3e1616,0x20e0550015150020,0xe5010e575150e065,0x382e53003c54df00,0x550505052e0737,0x58522e5750303005,0x51e055001e10020e,0x1510115575110e06,0x7711e58008d54df0,0x51010110112e01,0xdf22115510701005,0xe28181235df8464,0x5c5c02bd3dfb05df,0x8691e8164df30030,0x2b60e8594df680e1,0xa4dff94df8165585,0x8e54df264df11880,0x8064df7b88f54df8,0xdf6100188164df1e,0x945df141001e1075,0x151800104b0e1001,0xe16a84df6494df61,0x568564df62e11e50,0xf2b1511651151e16,0xa5df964df52bd64d,0xec55864dfcd3df53,0x5df958e34df55ec5,0x84df2b62b2b1e66a,0x2a4df2b60e565569,0xdf65b64df562b2b6,0x87fa64df79889764,0x17987565656567,0x2142001e1267df61,0x10014b114b11001,0x686161e151dd6df0,0x62e161e12b562e59,0x511652e151516165,0xcf1286dff64df011,0x19c6df474df2106f,0x34df12374dfdd3df,0xdf774df010874dff,0x61347df184df53f6,0x574df6974df60e16,0xf1674df65f74df56,0xa74df174df16c74d,0x274df6074dfe54df,0x7fd74df162e3df55,0x764df65084df5619,0xf5611122dfe74df1,0x991414a3df66184d,0x2387df49191738df,0xa7df294208df49,0xe89d7df93003090b,0x2b690e5969961161,0x84df11991a4df991,0xdf8f54df89074df6,0x198981e93e3df584,0x40e21e1ef8df6122,0x61e1513001011021,0x4e11e59686b74df1,0xdf99221151165566,0x809df90e291910a9,0x3092c02299559df,0xe1961e8739df930,0x690e59699484df69,0x174df884df19912b,0xf0e97b7b988784df,0x94df2b989899564d,0xf54a9dfb84df52b3,0xc84df582e57bed3d,0xb62b652b560e50e6,0xdf2b62b2b6c94df2,0x5e84df562b2b63a4,0x7584df887b274df6,0x5656565677bd84df,0xdf1b9df17222df87,0xdf5e11b9df22130a,0x1284df6e151312b9,0xe52b57b9889384df,0x1e57b99374df5e12,0xdf4e1511864df511,0xadf2e121b9df11b9,0x4df5e15110adf120,0x93e11e5b84df9947,0xe12e52b5b84df988,0x131411511964df51,0x10e01e1e4adf6100,0x61151300100114b1,0xdf9616e64df894df,0x2b562e50e1656064,0xdf11511650e163e1,0xe180e1082e13110a,0xb94df9774df0e151,0x92e15c84df9364df,0x12b592e50e1664df,0xadf1151e191e51e,0x1e101102b9df12,0x4df0e151cbadf818,0x181e53e158988987,0x442153e12b582e51,0x8131300300b0b02,0xf74bdf3a94df0010,0x74df4a4df0e8d94d,0xe3df8890e8784dfa,0x655852b62e816164,0x88d94df81983df81,0xe10120e130adf121,0x11cbadf10100e102,0x2b59889b74df5e15,0x156e12b2e5de11e5,0xc2bdf2e120e14121,0x38bdf0e171dbadf1,0xf99d74df1e128bdf,0x74e1f0f111e7d84d,0x18989322df1a64df,0x575652be94df6171,0x3b9df140adf1f0f1,0xe171800100e10110,0x178e74df178bdf80,0x1181e71e19889e4f,0x152b865756172e18,0xfbadfde550adf558,0xf2e52b55e0cdf5e5,0xe5f84df59889084d,0x3e53e752bae51e71,0x184df2e11b5ee157,0x51e19164dfd94df9,0xdf2e5de11e5194df,0xf60adf1121511c64,0x8e14b9df21e17ccd,0x511b6cdf0e1c7cdf,0xdf884df1b74df1e1,0xdf5684df264df4a4,0xdf2e506fe11e5e84,0x30adf525156e1b64,0xe5051515052515,0x257511e59badf505,0xf7c4dfdb4df2e515,0xf51c4df2b4dfdd4d,0x51e75c4df2e5cc4d,0x76b4df2e53d4dfee,0x1747275570e5751e,0xadf7d2bdf7411421,0xe4df6ab7127144ab,0xfeb4df3bbe4df3b7,0x74dc4df3c4dfac4d,0xb4740e7f4f7742e,0x74d4df5d3f51d4df,0xd4df422df77b4df7,0xe78b4df41f1e4df8,0x47545fd4df0e4df2,0xdf5fc4df5f4f7a6f,0xd4df5bd4df2e5cc4,0x8e4df56c4df75755,0x8c4dffb4dfcb4df5,0x72c4df3b4dfed4df,0xf50d4df705f3e4df,0xdf756c1df5755b4d,0xdf7440e7522df5e4,0xf7cd4df7470b4dc4,0xd4df0e4df1e76d4d,0xf9e4df442bc7bdff,0x4bb4df4ce4dfae4d,0x4bc4df9c4df0c4df,0xc4df74c4df44b4df,0xb477474e1f30f7e,0x542d4df4740b40b4,0xe4df7d4df75426f4,0xd4df7722df622df4,0xa2f46e4df49d4dfa,0x5f30f9b4dfab4df,0x520e570adf525e1f,0xadf50500e5051e10,0x151511051b52e18b,0x3f4df1f4dffe4df5,0x2f4df50f4dfde4df,0x15115151517711e5,0x511771ee4df2e53e,0x150020e58525170e,0x150e0651e0550015,0x5f4df00e5010e575,0x52e01e71e5858008,0x707005005505050,0xccdfe1adf00571e5,0x53e01b2e04b2e0c,0x47474e010010060e,0xdf0e21e104fe01e1,0x21b01e24b01e2389,0xf8f12260e250e202,0x1e01e102fe000fe2,0x5df03fe00c3e04b,0x48480e0ef4dfee0c,0xf4df5e08004eb4eb,0x2066df5c02021e8d,0x1b0e010e09011020,0x6dff46df006050e0,0xc25ce05df2110005,0x5df8215df05c3e05,0xe00b0e05c0085c91,0xdf022005c0df4df2,0x2b17df0e202e2087,0x647df137df1e260e,0x202b07dfc07df1e2,0xdfa5e05e203e2be0,0xcb8df32e54dfa005,0xa7df022de7df01e2,0xdf0d7df22828202e,0x1e0208b7df922bd7,0x5df3c15df3838322,0xe20022605df022d0,0x92505df28282001,0x87df22030303031e,0x4002002fe2eb8dfe,0x5df484205df4004,0x800b0be2105df43,0x54df8405df80b00b,0x2fb8dff87df00f,0x318df00202022e02,0x83830e24e02618df,0x8df21e802fe09393,0xf422111e23e8df87,0x8df221d27242978d,0x805df1122588df48,0x15df8300305c5c02,0x5df294e28bd3dfa,0x5e21b0e233440e28,0xe2479dfd69df4e20,0xc001e804fe07e209,0xe0415dfde04b4e00,0x34343430e0015df2,0xf80e0115df01fe04,0x4b02e2064df8f05d,0xdf1e260e280e2022,0x25adf1e275adf45a,0x4fe05e209e215adf,0x21b01e2103e21e80,0xf2262520259adf5c,0x1e21122daadf6aad,0xe2325df00e20200,0xef4df0e0015df00,0xdf05c5c05c0a05c0,0xf8c24df5c82e0315,0x305c9e1df5c515d,0xbdf3005adf0e010e,0xf9dadf008070e015,0x3232031100adad,0x1e08383033e03303,0xf01e223cdf04e203,0xdfe3bdf2202215ad,0x209e280e270e2dfb,0x2101e21e804fe05e,0xfd3bdf20225adf02,0xd3bdf1e28272fabd,0xfe05e205e2e3bdf,0x22551e21e8221e80,0x60e250e24235adf4,0xdf69bdf2293bdfa2,0x280e282e27722c9b,0x88a05c0442425df8,0x3dfad15dfa220303,0xe01b0e010e02c0bd,0x6602021102026050,0x11002abdff9bdf00,0x5df25c200b0e05c,0x1e05c8080e081e07,0xcb15df4e0615df5c,0x5c6c3df5]) b3Q b4h b4j rfl (by decide+kernel)
def b5a:=[b1i,k7::b1k,k7::b0P,k7::b0X,k7::b0S,k7::a4M,k7::a6A,k7::a8v,b2x,fK::b01,fK::a4x,fX::a4x,j3::a8S,j3::a6o,j3::b0R,j3::b06,j3::b0Q,b3i,j3::b1m,j3::b01,j3::b04,j3::b0P,j3::b0S,b22,j3::a5e,a97,g3::a4x,a7B,b23,a5x,i9::b2R,i9::b1D,i9::a4B,i9::b0R,i9::b06,i9::b0Q,i9::b1m,i9::b03,i9::b01,i9::b0P,i9::b0X,i9::a6f,i9::a98,b3f,hD::b04,hD::a4x,eX::a4x,u4::a4B,u4::b0R,u4::b0Q,u4::bE::a4x,u4::a7k,u4::b1C,u4::a51,u4::a7r,b2O,u4::b0P,u4::b0x,u4::a52,u4::a4z,u4::a42,b2d,h4::b0P,cT::a4x,z0::a4x,z0::b0S,kG::a4x,mM::b0R,w5::a4B,w5::b0R,w5::b1r,w5::b05,w5::b0V,w5::b0P,w5::b0T,b3t,gA::a4x,gA::X8,rC::a4x,iJ::a4x,aB::a4B,aB::b0R,aB::b1r,aB::b0Q,aB::b1z,aB::b05,aB::b0P,iK::a4x,mR::a4x,aE::a4B,aE::b0R,aE::b0Q,aE::b0P,aE::a5N,b24,t4::b0R,t4::b1r,t4::b0Q,t4::b1z,t4::b05,t4::b0V,t4::b0P,t4::b0T,dE::b0P,0x33ff000033ff0000::a4x,a99,mT::a4x,iM::b0R,e2::b0R,b2A,e2::a9E,e2::b06,b2y,e2::b0Q,b3q,e2::p9::Y1,e2::b1m,e2::b0v,e2::a6s,e2::a62,b2j,e2::b01,e2::b04,e2::b0P,e2::b0S,e2::a4z,e2::c9::a0j,e2::a6K,b2k,e2::c9::Z2,e2::a6t,e2::a75,b25,b3j,b26,e2::c9::a0f,a4B,b1w,b1j,b27,b2l,b1J,b0a,hG::b0v,hG::Y1,eZ::Y1,o7::b0Q,o7::a6I,a58,rO::b0R,iP::b0R,iP::a4x,e7::b1r,e7::b06,e7::b1S,e7::gD::a4x,e7::b0Q,e7::a5R,e7::b1z,e7::b1m,e7::b2e,e7::b2H,e7::b09,e7::b1t,e7::b1R,e7::c9::b0b,e7::b03,e7::b05,e7::b01,e7::b0V,e7::b1B,e7::b17,e7::b1A,e7::b04,e7::b1b,e7::b07,b0R,e7::b0U,e7::b0P,e7::b0X,e7::b0T,e7::b0S,b1q,e7::a4L,b1n,w7::b1m,b14,fA::a4x,b28,k6::b06,k6::b0Q,k6::b1m,k6::b03,k6::b01,k6::b0P,k6::b0X,k6::a5N,b3g,b2m,aM::b07,b2n,i7::b1S,i7::b0Q,i7::b1s,i7::b1z,i7::q4::Z5,i7::b09,i7::b1t,i7::b05,i7::a7r,i7::b29,i7::b0V,b06,i7::b0P,i7::b0T,i7::a4z,b3r,b1K,b2o,bC::b0T,b1L,w9::b0S,nE::a4x,l3::b0Q,b3d,a5y,bQ::b0Q,b3y,nH::a4x,sD::a4x,bD::b01,bD::b04,bD::b0P,bD::b0S,bD::a4z,nI::a4x,kO::a4x,0x8a8a8a8a8a8a8a8a::a4x,0xa0a00000a0a00000::a4x,e4::b09,e4::a67,e4::b1t,e4::b1R,e4::c9::d0::a0v,e4::b03,e4::b05,e4::b01,e4::b0V,e4::b1B,e4::b17,e4::b2N,e4::b04,e4::b1b,e4::b07,b0Q,e4::b0Z]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6x:LevelN true b3P 7 b5a:=levelStep_fast (nl:=3277) (nx:=b4l) (decHints b3R 14331 [0x20221b01e24b04e2,0xffabdf1e260e250e,0x209e2f8f11e2dfbd,0x69df221e804fe05e,0x5adf02233cdf022d,0xfd3bdf4e28282024,0x202e21d3bdf2e3bd,0xf6a4df7e800fe05e,0xf122e69df1e25a4d,0x724255adf42243cd,0x2efbdf0bbdf22ab2,0xbdf14bdf2f3bdf12,0x2e2525df325df204,0x5df1e2425df505df,0x5c05c044805df280,0x5df8815df80300e3,0x4df4b4df2b4df8d1,0x1b0e010e02c0223b,0xbdf1bbdf006050e0,0x2021102021100ff,0x200b0e05c24bdf5c,0x115df00905df25c,0xdf5c05c05c1e05c0,0xde4df85c82e0715,0xdf6815186739df80,0x3bbdf8165568865a,0x2558282718810cdf,0x5df44bdf54bdf825,0x28405df88005df22,0xf05dfa05df2d15df,0xdf0e803035c05c08,0xdf0e288164df8164,0x1e253cdf01e2479,0x80e280e202275adf,0xe209e2f8fe3bdf22,0xe27a4df2e804fe05,0xfe05e2000fe21b08,0xe20221b02e21e804,0xdf33cdf1e280e250,0x9e223cdf11e253c,0xdf2e21e804fe05e2,0x268cdf2274cdf64c,0x79cdf1e2db0e250e,0x22f7cdf11e2aacdf,0x25df3e2605df3e20,0xf4df00025df30e25,0x125dfad24df5ca3f,0x30303035cae1df5c,0x11264dfa225dfa0,0x5bdf13f4adf031e1,0xdadf130737330033,0x37330e1321235e1f,0xe1311717135e131,0xe21b01e24b14e2,0x60e250e21fadf0e2,0x10e2f8f11e27d1e2,0x722825df6e2b25df,0x725df13925df17e2,0x25df1a3732e171a1,0x1e24b14e2177113a,0x27cadf0e200e21b0,0x25bbdf0e260e250e,0x262e2f25df8e210e,0x2e636830e2135df2,0x632b3e25df6035df,0x6df0e02b62b68383,0x36df9e0436df0016,0x4b004b5e04b4e09,0xe013435df165535e,0xd66df4b1b1b16515,0x1101b1b0c46df1b0,0xb0356df1b01b01b0,0x14b4b1c45df4b111,0x5df51d45df4b004b,0x535df90e054b1c5,0x35df165569df4df0,0x651090105061f1f6,0x82e020421c8df401,0xb043e0901d7df080,0x555df164540c0404,0x81e0b7f40e040414,0x102c8df14010900,0x1d4740e1424420e1,0x100142e1688df141,0x745df10e01104b0e,0x10e40e16151845df,0x822df0e141e14141,0x9df280adf909df0,0xf29df08082e020b,0x41e04b0045df0e09,0x685855df5b35df60,0x245df1b1f655df16,0xc00e9f545df43e0,0xa35df080890080e0,0xa09df0c0c0922df0,0xc0c040c0c09df40,0xf0c1e00c00c08080,0xdf80c01eb4b1145d,0x835df8ebf35dfc35,0x40935dfebd35dfeb,0xeb4eb480c04345df,0xf0c04c7feb645df4,0xc00c0c080c0445d,0x64df8e35df8535df,0x1010a0adf1fc2205,0xa0e132fcdb9df0e2,0x114b110fb2e1a77,0xe16151735df0010,0x9c1e130e14ebebfc,0xdf10e030b0adf011,0x10110108070e0c6b,0x5df0a35df1725df4,0x10011e04b13e01f4,0x42010e0800615101,0x544040545450e424,0x79bdf403bdf44040,0x50e4f7f2e452e474,0x8655410404b41045,0xf414504040e45df4,0x2448ccdf4421eb3d,0x41ab47411442a9df,0xbdf14430cdf6bbdf,0x4040cebdf4404023,0x441e55df1433bdf4,0x3df0e4645df545df,0x435df1140e14145e,0x1040635df44d55df,0xfa22dff45df4b410,0x604040255df4155d,0xf64fb5b4df454464,0xe511561a9df6c0ad,0xe5050168bbdf11,0xe35df6553bdf5605,0x60e5116454b45df8,0x55df584b51010505,0x20560e1515050503,0x4b1b4241b0d0adf4,0xdb1b1b051b1b0110,0xe0111b089cdf1b10,0x4df00345df245df0,0x7fe55df4145464ef,0xdf955df4b4b108fe,0xf54b154b14b00a55,0x4b0e1b55df11e24d,0xb016510cbf010506,0x1101b1b0e0adf1,0x4b1b1b61b001b1b,0x45df811b00ccdf1b,0xb14b14b655688004,0x5006115fd55df164,0x1e080104b1064b00,0xdf1b04b0e1611651,0x1b01b2e01b1b0f0a,0x5df00c65df1b01b0,0x5dfd65df62b2b6a6,0xf02b06b65df35ff6,0xb62b60e22df0e65d,0x4b2e020e01b0202,0xbbdf0e060e056e02,0x75df1e04b0010e0a,0xdf18558475df2e08,0x75df0e015c0df185,0xe0804b5e04b6e0f,0x85100dbf0e010e05,0xb00875df0c75df01,0x5df08050f75df004,0x8375df014b101028,0x16c0df385df1855,0x85df01214df04b1,0xd75df2018514b101,0x4b2975df1b0d0adf,0x55db01104b485df,0x9cdf985df10db6b5,0xf975df0e01150f09,0xff4df0c85df0a75d,0x6b556b675df575df,0x7c0df095dfa85df1,0xf485df4b4b19c0df,0xf54b154b0e10585d,0x4b0e1685df11f24d,0x75df00e50885df6b,0xdf032dff85df0112,0xfff4df16b5110132,0x4ba75dfbf4dfe75d,0xdf55175df4b585df,0xf4b106fd85df1b85,0x5df55b75df4b375d,0xdf195dfe85df177,0x4df54b151ac0df8c,0x514b0e1785df1103,0x136df4022015a3df,0xdf054e02040e21e0,0xe51e0db050010f16,0xea5df560e53b5df0,0xe0a595df65005075,0x1e0c66df51e05652,0x54e0a46df00b011,0x52e05a54a5df5107,0xe06505005ec0e565,0xdf0026e05652e052,0xb6df21e0d47dfac6,0xe0237df0e062e0e,0x6600fe0db00507df,0xfa795dfa0e6895df,0xdf2e61e063e0695d,0x42ed8df197df0764,0xe0902d7df034e020,0x764d3df5356630a3,0xa0b95df7b2ffa5df,0xfc95df8a95df0e0,0x10980995df82e07,0x42117070fd8df71d,0xdf71d17977411424,0x70550ab71177788,0xd3df5756671a5df0,0xd7695dfe95df776c,0x7ebf1e79bb77a771,0x34e020a231adfa07,0x5df0a0e090039df0,0x54b5df5a60a1e0db,0xa1e0a7a0b5df7668,0x209884e0a0a5df8a,0xa0e2707041adf7a2,0x717713377fc11a2a,0x70075fb5df570a,0x6756b5df576d95df,0x7373a1e7aa7aa776,0x1001001b0020420e,0xadf51e0111e01b00,0x107aadf050e049,0xdc0df3c5df652e05,0x50db500ec53e050,0xec0e52e05a5df055,0x50e05be1df5760e5,0xdf72e03051adf056,0xc5df107030e05ab,0x7995df07ada5df70,0x5663075e078a5df8,0x70072e06e34df53,0xf2ab49ccdf4ab277,0xb1abab774114599d,0x1abab40cdfbbbdfa,0xebdf4ab0ab082bdf,0x92bdfa2bdfab040d,0xf5c5df3c5df1c5df,0xdf0a5df795df595d,0xb74c5df77b5dfc95,0x50ab8b5df0e7a7aa,0x8a5df7044df7ab50,0xfab0b2f0ba5dffbf,0x7b4df5656ab6a64d,0x499df00b0aa6b4df,0xdf050e01b0e010e0,0xdf51e0111e010dbb,0xf95df55a6505b2b,0x50e05052e0ec50e,0xe560e562e0ca5df5,0x22b62b2600ee4df1,0x2dadf2b2b0e56556,0xf652c5df562b62b6,0x70e6a95df88a895d,0xec0dfa4c5df7b5df,0x656ec55ec0e56567,0x784d3df557a5dfa5,0x5755b5df77532df8,0xe0ec3e06ee0cd3df,0xdf8b5df7665ec564,0x6ae0ec0065e07cc0,0xb061adfa20ec5656,0x4cdfdb1015db02ad,0xcdfdb10dbdb65505,0xdf00a0e01dbdb0a9,0xfadb652c5df56b95,0xffc0dfa5c5df1c5d,0xcb5dfbb5dfe95d,0xdfdb55ec0e5275df,0xdf550db6563f5eb5,0x732df00c5df5144,0x42442b64df565db6,0x58522552b580e455,0xe5844a51e7ccadf,0x40882e5050447758,0x2b02057570e5450,0xdf0e060205be020e,0xe0cc5df0010e0fbb,0xbc5df78558ac5df5,0x57572e0500fe07a,0x1bbe020e071adf02,0x10e00cbdf0e060e0,0x61e0dc5df1e04b00,0x10d0dfec5df1655,0x16511e0100500fe,0x201b2e0187df2e,0xdf21e0e47dfcc6df,0x60e0d17df3e0bb6,0x7c00fe01007f6df0,0x1f9ffc5df17c5b5b,0xdf9015b5b11cf7e0,0xdf200508df4028e8,0xdf0e0ee7df0e0a97,0x93e0308080e0da7,0x900d5df19918778,0xb1adf9091e08990e,0x2200659dfd09df02,0x519df0e0849df0e0,0xe01090e0308080e0,0xf19910e80e798091,0xf092e00e91e01d5d,0x9df0220e1adfe79d,0x89df3e0189dfe7,0x107070e0f79df0e,0x101e11e75e01010e,0x10e01e11e75e010,0xdf2e0cccdf189df0,0x73e0289df2e0589,0x11e74e010010070e,0x9df4e02e104fe01e,0xe02e79df0189dfe7,0xe0c1adf0e0f1adf0,0x10e0d1adf107070,0xe010101e11e75e01,0xdf1e010e01e11e75,0xf79df1e0accdfc1a,0xe073e04b0e0289df,0xe11e74e010010060,0x1adf0e02e104fe01,0x16e01b19e0bccdfd,0xae073731e01e10e0,0xe1adf0022e01e101,0xe0389df21e0cccdf,0x60e053e01b2e04b2,0x1e11e74e0100100,0x1dccdf4122e104fe,0x163cdf0e1489df21,0x171aebdf184adf0e,0xdf11bdf1fdadf117,0x17799fc5df1e101b,0x2df0e10100e145f1,0xe784d5df709091c3,0xe012e07be045f12,0xe01e11e70e01001b,0xf1adf2e012e01e1d,0x9df089df1e0eccdf,0x70e053e01b0e058,0xe01e11e74e010010,0xf02adf11202e104f,0x10789df20e10fccd,0xf1044cdf1e104b1e,0xe1db11051107acd,0xb0d5df001d5df0e0,0xb7e1005e16b8b8b6,0x1042df1101106b06,0xe0389df189df002e,0xe0accdf2e0eccdf2,0xbccdf10070e073,0x104fe01e11e74e01,0xcccdfe1adf00202e,0xe01b2e04b2e021e0,0xdffabdf1e060e053,0xbe5df0010020dfb,0xed5df1e808d5df6e,0xbd5df4d0df5e5df,0xdf21e80242df06fe,0x2dd5df1dccdf4de5,0x3cdf1ae5df4e69df,0xb4474adf41e5df17,0xbbdf8e5df1ab77a,0xdadf12e5df2efbdf,0x40bdf50bdf3e5dff,0xf0f5dfee5dfce5df,0x44dd5df7d5df5d5d,0xffe5dfad5df9d5df,0xdf0e5dffd5df6e3d,0x5dfbd5dfcd5df5d0,0x6d5df06e5df044cd,0xf142df9e5df2e5df,0x403e5df442df342d,0xf84e5df846f4c2f0,0xfab4df8b4df87e5d,0x205d0df4d0df9b4d,0x4b2e020e022adf0,0x10e01b0e060e058e,0x81e01f5df1e04b00,0x16d0df2f5df1855,0xdf5e0804b5e04b7e,0x52adf02018510542,0xb0e060e05be020e0,0xf5e0bf5df0010e02,0xdfaf5df785586f5d,0x2df2e0500fe077d0,0xdf8c64df57587064,0x12e5115b79df862a,0xdf581bdf58162b15,0x559f5df7f5df85f5,0x8770e5050558f5df,0x7c64df1e571e5050,0x10120e172adf1215,0x1cbadf10100e102e,0x9806df5e160e1510,0xd0df1e162b2b6988,0x1e12b62b72b6ae19,0xe43e0162e1942df,0x94840c7df43b7df3,0x4c06df041140e094,0xe41491d06df4543,0x8df1b22494334040,0xe2be6df0e203e2ce,0x7df0e260e2e17df0,0x2e0212ce6df0e233,0x5039e2101b01b01b,0x40e2002165103010,0x242424242029f7df,0xdf16454220110204,0x440e20200e214026,0x42db40e23f8df422,0x110244242424242,0xe214126df1223004,0x5500652422424240,0x4252e2bdf34252db,0x752badf2e5300563,0x103326df42420350,0x26df1005511b3015,0x68cdf00e20550132,0x2424228adf020202,0x240200e200e2424,0x10e203010503221e,0x212424242421acdf,0x4212112258adf421,0x10101212e2424242,0x544e16df46040331,0x1e07acdf01002254,0x2020e02021e18171,0x20211001068adf01,0x150061e0109d2e04,0xdf1211260ddf0e10,0x1e121121127125dc,0x6df10110ae16dcdf,0xdf1e1595df3b3b32,0x5d5df44426df1a42,0xb44626df526df1e1,0x1e24b17e2bb4df3,0xe208adf0e200e21b,0x210e27d0e260e250,0xe201e2a26df11e,0x60e270e2726df0e2,0x12e010e2926df0e2,0x7103010303101010,0x2021b02a26df1216,0x2926df26272826df,0x1070610101012e01,0xb14e216710b42df0,c0I,0xdf0e250e250e2f7a,0x256e204e210e21cb,0xb01b2e00e2c26df2,0x5030305051b01b01,0xe21b01e24b14e21e,0x260e250e24b0e200,0x204e210e22cbdf0e,0x2f26df3e2d26df2e,0x1b01b01b01b2e00e,0xf6e26df603030303,0x204b0e021e0e64d,0xe04b0e04b0e04b1e,0xa36df9e011e04b0,0x515e0130b165534e,0xe020e0221e014016,0xe030303032e02040,0x3916553031e01031,0x41091e0390e03031,0x5524420401510601,0xf560e5158df0e544,0x300301105575d48d,0xe536516736df153,0x131e022065656454,0xc1e022030e00e20,0x1e01031e03030303,0x91336df630e53303,0x21091e03931e0313,0xe52530e201510302,0x5055757a9df2e530,0x6df15330030030e1,0x6530e530e5351383,0x151e0151e050556,0x505050e050e052e,0xe05055e015001e3,0x20e1412105001391,0x10404e1ab17140e1,0xb0b990b1e100b00e,0x1011435df3e13113,0xb6030331100b00e,0x203150b565636df,0xe01b7e020e06df0e,0x4d0e010e050e061,0xf163734e0c36df1e,0xe0d36dfbe013b36d,0xe02016711e010074,0x10e050e019e02050,0xf31e54e051e050e0,0x2df5e05ce093f36d,0x4b211b4b1b1e50c4,0xe04b124b4b14d6df,0xf14b10e0cd6df4b1,0xe1ae6df14b1437d,0x101b01b1b051b2e0,0x61a0b165560b00a,0x16510d42df010050,0x481811f8df0b8141,0x284608df482a76df,0xf80030030b8397df,0xb68a0110e0983d7d,0x10b346df16680e50,0xad0df0b080a0b0b,0x113adfa822100808,0x288759dfa80e2818,0xf380349df0832c82,0xe098139df800719d,0xe5a68a1b0a0e1a0,0x8aa1a446df1668,0x808080ca046dfa,0xdf8df2111dcdf412,0x41d4adf113bdf0e1,0xdf0b1e1eebdf45e1,0x70b046df0b1e1e7a,0x46df101073e1a117,0xb0246dfe5f1ab5,0xdf55a150b56560b6,0x2e5055e0500e553a,0xdf546df78e05007,0x2e0152df03fe07bd,0x18d6df4b211b4b1b,0x6df4b1e04b124b4b,0x654b1f17df54b1bd,0x1b0256df000e10e0,0x456df1b01b01b00,0x65560b00846df11b,0xf0105061cd0df0b1,0xdf9914116510552d,0x492576df491912f8,0xb9297df294708df,0x92e0891c7df83003,0x9916556991b090e1,0xb090b0b1199156df,0xdf6514190901e900,0xe524426451514f8,0x1055441e5648df58,0x5665167156900601,0xdf9922165645461e,0xe09df90e2919123a,0xf0932c92299859df,0x9df8619df390449d,0x91b090e192e08952,0x991946df690e5969,0xc2e9000b846df2c1,0x652219090535df90,0xa9df0e2515143adf,0x5562e53580e5255,0x715690061b060e15,0x5660e56560e56516,0xf65151553593adf5,0xe53005635151f2bd,0x106e25df0b665001,0x5560506511b6015,0xb2442055016710,0x85adf00b3e01012e,0xb00b0080bd5bdf8,0xb001b0013e090e0,0x10a83df0105061e0,0x143bdf0e120e1412,0xdf0b0e17171a4adf,0xb1177990b1e177a,0xe101e1635df1e1,0x60909652df111b0b,0x10b157565e46df0b,0x12e01bf8df1a3adf,0xf101b7adf0100717,0x12e010e09009ed0d,0x50061e0107001b00,0x4140e120e1412101,0xf41e104112114141,0x141e14113b44a56d,0x56df752df182f44e,0xdf4c56df6d5df44b,0xadf1214154544d56,0x11001e10020e1c3,0x50e150e1e3adf11e,0x1e590091b00e11e0,0x51001001012e01e1,0x62b6151e10101050,0x2b62b00601b1b02b,0x1b01ba66df1b02b6,0x66df466df00666df,0x566df0e0df966df7,0xdf0866df1b01b2e0,0x20e1d3adf1210852,0x11e0111b0102e100,0xe11e060e150e14b,0xdf1e1677690091b0,0x101001b010011e0,0xf101107061100110,0x8df401401e10952d,0xc7df00aa7df1e080,0xba7df8001e7df2,0xca7df900cd7df9,0xf40c041e0176df04,0xe0404949464076d,0x141e04b42e090034,0xf0e05e7df0e02240,0x7df0803c7df0aa7d,0x4b044b042e0904d,0x146e6df16454220e,0xf4020202196df042,0xb2e02e0df47e3d,0x796df4000b00b00b,0x9f7df196df44b400,0xf0686df00096df00,0xd86df0786df0a86d,0xdf640e20e0886df0,0xdf5d3df4127dfb86,0xfe86df386df46486,0x6df586df51f4937d,0x296df420220022bc,0xf2396df4248e3df2,0x6df0303030343e0d,0x74df6a3dff86df98,0x64db644b40464040,0xdf64646466466464,0x2fb6df6040664827,0x6df664a37df6640e,0x242622642242428c,0x896df0e6996df664,0xb140101e67c98f7c,0x4e78df4222e10104,0xe1888df1411d4749,0x14b114b1100142,0x10e26151cb6df001,0x141414141212120e,0x48a6df401d52df3e,0xdf41a6df40e14b10,0x6df1d96df45b4c96,0xf4e96df146a6df4a,0xf386df1d37df7a6d,0xb6dfb96df0102a6d,0xdd3df1327df5b61d,0x42242424241e265b,0x96df4e0df227a6df,0xa6df1695df5b5bf,0x1e52dff52df5a6df,0xe2059adf2015b5b1,0x29df000c0e00c000,0xb03e290239df0806,0x9e6df52202001e24,0xf022127e6df26622,0x26b6df2200e28b6d,0xc0e00c0027b6df,0xf04b6df0a02b6df0,0x74cdf2fe6df2846d,0xc000c028b6df2,0xdf03b6df0a01b6df,0xdf1e2c86df2e20b6,0xa6df61e2a47df427,0xa6df0e2b37df0e2e,0xf2e29b6df3e2022f,0xa030303030e2ab6d,0xdf262174dfa5b6df,0x3e25e6366326235c,0xf0e2622696df0e20,0x63e2da6df0e2c37d,0x2e67c37c363635e2,0xe21f9adf2fc274df,0xe1a77a3fcfb9df30,0xf202001e24b13e21,0xe21122126252496d,0x2e15b1a1fc132210,0x3212c5cdf21f6df2,0xf1a5b5ba3fc0c6df,0xdf0e203e21fc1c6d,0x260e2727df0e2596,0xe23c6df7e23a6df2,0xb1132c6df1a35b31,0xadfde0e2adf001a5,0x2e04b020e021e0f2,0xdf363ec6df3686df,0xe061e0c96df3fc6,0xe0dc6df0e0f04df,0xf60d6df67e08b1df,0x61b1bdb1b1b574d,0x61b01b01b0061b3e,0xf00a4b6264d6df62,0xfa0e63d6df66786d,0x61e066d96dfa2d6d,0x47df0e60e0b76df,0xdf006006186df0e6,0x4df2e60062df01d6,0x83adf1b1b0e167,0x1b01b001b073adf,0xdf211b0083adf1b0,0xf4b1280f8d6df5d6,0x5b5b6886df000b6d,0x180f7d6df6d6df16,0xdf1e0dc6df1e96df,0x27df5b61876df776,0x105b060e066fcf1b,0x1665b6100162df00,0x111e063bdf13e010,0x1101010108072e0,0x4b11e010e6df1242,0x10101012e04b11e0,0x42244011e0615101,0x2b5445544b2adf48,0xdf44b44040141040,0x6b6df4254427489b,0x54545455f1e42524,0x4b410404b4104054,0x22040fd6df655454,0xbdf4221e1fb3df41,0xf41ab474c2adf473,0x3adf14450cdf3cbd,0x424b440400e10106,0xf447b6df12f47df1,0xb40b40e1212de3d,0x10400b40b40b40b4,0xf0e6df4b410404b4,0x46460402e6df362d,0x86561122cb4df454,0x64cbdf11e5d2adf6,0x3adf560500e50501,0xe56564242155156b,0x10504b5105056562,0xe15150503e6df4b5,0x1b0d7cdf01b0560,0x1b1b051b1b0e2adf,0x111b0b9cdf1b10db,0x196df402008b6df2,0xf47df41264525462,0xfde6df4b4b1123f2,0x1375df04b0e0ee6d,0x4b1134df54b1654b,0x4b132f14b10f6df1,0x16510662df010506,0x4bcdf0e600db66,0x360606062e0631b6,0x330036323d07df32,0x3f96df32f6df3636,0x47df6630e0244df6,0x63600806df6631,0xf6df000e11e60303,0xe0dc6df100707df6,0x8f6df01d6df05b2,0x86df123f07df3211,0xf1896df35b330033,0xa6df13af6df9f6d,0xd27df5b61a8f3cf3,0x3030e065bf34df1,0x5b1003cf3bf6df0e,0xcdf9e0d7cdf0015b,0x6df2e073adf5e05b,0xf6796df020e02009,0xf0c6df69e3df807d,0xe01a6df6e0df907d,0x7df0e0b54df0e069,0x7df600383df0e060,0x68cdf00974df6a0,0x86df0e02202204fe,0x6e00e2424242420c,0x7df0e0c54df0e06,0x7df7c00b83df0e0e,0x58e0100a74df7c01,0x6df020e022e015e0,0x9e010af0b1655679,0x17df0e0d54df0e06,0xe165100f93df0e01,0x6bbcdf0e6011e61,0x7ca610e614e611b6,0xf6627df621986dfa,0x2e61604df626057d,0x611a217df16ae3df,0xf6254df6c47df606,0xe6317df6601354d,0x74df610e614cf7c1,0x1b1b6166417df66b,0x1b0e01b05bcdf005,0xcdf1b061b1b61b00,0xdf001b6df1b1b0cb,0x520e65947df56a86,0xdf027df5b66254b,0xf500660050065b8e,0xe0c62df05b00f04d,0xdf566f74df565661,0x7df4554fcf566447,0x4947df54ec6df480,0xdf4044b4043d6df6,0x6df25b4927df44d6,0x422622296df4249b,0xf0df2157df426646,0x895df65b47df5641,0xa5d3df4045f6dfa,0xe25bd62dfa27df5b,0x47df4527dfa56560,0xe1dd3df40c3dfa5,0x61b01b1b001b0800,0xb01ccdf1b04b1b1b,0xb65560b002b6df11,0xdf0b164b214b124,0xb10064b00500619e,0x6511e0e62df01004,0xe05004b1614b1611,0x96df65b47df5608f,0xf5ba96df020e0209,0xf8e06005b1afe27d,0x7df60244df00672d,0xc27df0084df56531,0x4b1b1b00ac3df0e0,0x21b01b01b01b2e0,0xf262827df2c86df2,0x44df063a6df2d37d,0x7df60a8f07f6df02,0x9cdf1b1bb74df634,0x2adf0e01b050ddfb,0x1b1b0cbcdf1b0f,0xf1b1b83adf1b001b,0xd86df003b6df83ad,0xc6df6be3df927df6,0xbe0df747df537df1,0x21c6df6a6df4a6df,0x6df2be0df4b637df,0xf0344df068a6df9a,0x6df00072df008f6d,0xdf9b1df00df6dfef,0xdf66737df66008b1,0x6447df837df66c74,0xf40e0ea4dffa4df6,0xf460ddf1acdff47d,0x27df4fc6df4907d,0x47df537df42d6df4,0xb4047d6df6d6df47,0x4ab6df28d6df4044,0xf2157df42396df42,0xf4223c6df224ee3d,0xf7a6df3a6df47a6d,0xdf444dfe27df2f6d,0x7dfaf6df9f6df795,0xffc5df472df5cfe3,0xf51f404007df107d,0xff37df217df07d5d,0xf6617dfd74df7a3d,0x4547df4717df817d,0xc4dfdb4dfeb4df6,0xe01b00e10e2fb4df,0x1b1b051b003adf0,0xb6df4b1b1b1101b1,0xe0df0b165560b004,0xa6df4b214b124b1c,0xf4b0272df0105068,0x51651004b100207d,0x2e0fe4df54b14b16,0x27df7c08fe07acdf,0x7df2c6df7cce3dfa,0xe0205a6dfde0dfe3,0x544df1e0aa6df020,0x7df7c4e0bf6df0e0,0xdf2e060e74df7c24,0x7df60e50a8f05f4,0x37df665560d6df6a,0xdf05447df5065b67,0x7df5b6df9d6dfad6,0x6556f86df005df01,0xc6df5b2aff37df5b,0xfca6df25547df524,0xf247df5b6556ba6d,0x307df407df5b372d,0xdf6605f5df40f505,0x74df5184df566417,0x4b1b1b0e6184dfb,0x50ddf1b01b01b2e,0x151514b004b4b11b,0x510772df0105062e,0x3e29e13e24b21216,0xe270e2657df0e20,0x173731e217e21226,0x1012e021b04b125e,0x6272557df2021010,0xdf01070612757df2,0x1b04b1b216710c72,0x21b01b01b01b2e02,0x7df2622b2b57df20,0x7df02b06c57df2e5,0x2b62b60f72df0d5,0xc0e00c003e212,0x290339df080729df,0xdf2201e2777df03e,0x7df26622677df477,0xdf2202e2b67df257,0xf000c0e00c002277,0xf290077df0a0e67d,0xc000c03e24b2777d,0xf67df0a0d67df000,0x7df1e2867df2e290,0xa67df61e2e77df97,0xc67df0e2b77df0e2,0x30e2377df7e2022,0xb29a177df9030303,0x1b01b2e021b04b1,0xdf2867df2021b01b,0x67df2c77df262a77,0xf0877df0644df069,0x84df6d77df60082d,0xdf440c08df445444,0x7df34497df044fe7,0xf944dd7df94484c9,0x4287df8434e49a7d,0x40e3432e49494664,0x340440d08df442d4,0x494844c7df4b97df,0x4687df474344110e,0x3432e41144787df9,0xf1102e10135bdf11,0xf5e160e150e1d89d,0xfe143434343386d,0x8df446445e173730,0x544223e4040544f6,0x4e48df46644258df,0x6e7df0440440447,0x45d7df422c97df34,0x42824244d87df449,0x8df44114883af482,0x24110e40102d441a,0x44988df9411d4742,0x440440418df4411,0xdf4b97df3407e7df,0x24292424422846c7,0x21e02028adf24339,0xe2148f8df164542,0x2820b20202c86df0,0x24242200e202920b,0xc04c06df043e0104,0x4109df464009df40,0xb1e02002042ff8df,0xf40e0404900b0800,0xc00209000b003f0d,0x2939383829df3032,0xdf0221f7df0b2202,0x22e7df7c7df22867,0xf00e29292097df82,0xf3340b4290e2897d,0x1b26d29393a3697d,0x40c0e40c42897df2,0xdfe29494a4597df,0xb4a40b40e2997df,0x4bdf239a797df994,0xdf36553226553238,0x23f7df0b1e2738a9,0xdf2423202b57df02,0xf97dfd97df2926d7,0x2e97df2280e230e2,0x32325bdf23584df8,0x221391a37322fc11,0xf0225f7df0b2290f,0x828c7df23202557d,0x22a7df90e230e242,0x11adf6585c7df882,0xdf8486648a6d06df,0xd2f21adf687df6d3,0xdf4a7df024201adf,0xdf308df440e8a486,0xf8443002080b04f0,0xdf9983380b987d7d,0x8df1196cbdf9981a,0x911401adf770e9ff,0xf92508df942f3f94,0xf99586df7a7df090,0x9049408df949105d,0x2676df099df7df0b,0x90b44899c7df8300,0x44b042e096a7df33,0xc041e04b04020210,0x8df042149164540,0x40e04040d26df028,0x4e7dfac7df3e03,0xe091e09090466df8,0x6454044e05045043,0x404024214c5adf1,0x7df084e05f0df40e,0x38adf044e080908d,0x1e01041e0e06df04,0x8df0421491645404,0xe04040726df0290,0xe09080bc7df4e094,0x114176df041e090,0xdf111adf4542c41e,0x404044202441448a,0x49440b30e49f0df,0x400940b4840b420,0x43e01b041141141b,0xadf16454221b4411,0x196df04202148a,0xaf0df44d97df0202,0xb40b40b4340b422,0x5df0403b7df340b4,0x1df494234df48447,0xdf336340550e04ee,0xadf51e32325547ca,0xf34233739366354b,0x3034f25df32c08d,0x5df30ef7df30b039,0x303809393000e3a6,0xfadf331140110e08,0x318370e32122d341,0xf342331133bdadf9,0x3034825df32d08d,0x1e300b033a08df93,0x995df30083cc7df,0xbdf484840e22e039,0x818df04081adf446,0x343002897df021e0,0x303030e21e043434,0xf00b00b01034e030,0xb07bdf1655680ad,0xf0b42020e00b00b1,0x8080090083e0bf0d,0x961168800a3df090,0x3df84b8bdf891148,0x991668575961188d,0x20e89986df6f7df1,0x84704df82118df84,0xff7df80b099fe3df,0x8e7df8038624df80,0xe89892e80454df83,0x7df009df55076df1,0x54287df84829df59,0xb60dfc8bdf760e85,0x597dfb86df7f7df7,0x8df4202448205df8,0xb00b00b0bef0df01,0xd7df0e9440200e30,0x5544223e49db3dfa,0x445440406442b644,0x6df1e47499bdf42b,0xf0df1e4282824229,0x3a95df3e7df4040f,0x2ac5df40404b7df4,0xe10b0e041c3df492,0xe50b62c0b1b00b0,0xb114110b664660b,0xe0b10b0abdf166,0x88001df0b424200b,0x303007bf0b0e8080,0xf3e097c3df0b90e0,0xdf655352b630697d,0xfbabdf731adf05a7,0xe0697df08f7df776,0x218df420283e7df0,0x3182df2e084e04af,0x4143e0bc3df09980,0x5455c7df640e2001,0x2192d46cbdf91468,0x22c86df029f7df4,0x2418df4242420220,0x900b0800b2e0490f,0x989d7df803030303,0x9df948adf946bdf9,0x21adf9c8bdf0e910,0x10e9e2f94787df94,0x5df99e86dfaf7df,0x2090249718df9493,0xe3900b090b490f9,0x8ad7df89ed7df020,0x41ab474224112e49,0xadf14460cdf7cbdf,0xdf442d4404011491,0xdf0e4918df0e4e1a,0x5df24997df92396,0xf9240f3df4e97df5,0xe4601df5af22a7d,0x405b7df40e34040,0xf44ab7df488d5df4,0x900222c4df41c4d,0x165562c0b011911b,0xb0b70cdf8cbdf0b,0x14110b887df0b411,0xb00e0ba1adf0b0b1,0xb994242401df0b00,0x3030e9090314df0,0x78095e00f4df80b8,0x7dfb1adf09199187,0x20e02990e090bf,0x380081e09082e04,0x739df797df611688,0xfbcbdfed7df16556,0xf4716a7df86f80cd,0x55ad7df987dfa87d,0xadf42adf8a7df554,0x97dff86dfcf7df32,0x6af518df8405df87,0x7b7df30b00b04242,0x5df7f5df0306b7df,0x818df4880e98986f,0xadf414141b468cdf,0x5457f7dfdb40e2d0,0xdfaf7df14db4a7df,0xdf417a7df71f4c9c,0x818df422196dfc86,0x424f97df2605df22,0x1df2918df42d87df,0xf575df40f7df3480,0x334df42f7df4675d,0xdf34fe1df44f7df4,0x3bf7df3b95df38f7,0xfcf7df6f7df0d5df,0x97df2e0684df8a3d,0x949484841b06d008,0x441e80c83df11fe0,0x4e69df997df94141,0x914308df747018df,0x4141408df94718df,0xcdfdccdf508df440,0xb40b40b4940b4cc,0x95df9218df91e494,0x99282df99a08df9c,0xdf09d5df404b08df,0xf99a3df518df9ad5,0x3c4df44f08dfe08d,0x601df90f5af4c4df,0x17373221e11e2023,0x28df122901df221e,0x1e230e2657df1229,0x2212e2228df12727,0x103226d303221137,0x357630e20328df1e,0x114d309116428df5,0x6df496df2a28df12,0x128df27232232259,0xb28df828df728df2,0xdf13228df1901df2,0x732e171528df1735,0x70e13911d95df737,0x31803226d3032217,0x3665302b630e2061,0xf338df21844f3881,0x22322696df62638d,0x8392438df2622b23,0x2b6396538df2e636,0x2b68382df3883663,0xe11b0796df1e02b6,0x38df1e06d42014b0,0x48df11685455642d,0x4b101191f4dcbdf0,0xd38df796df0114b1,0x48df4140e54841e0,0x8df01c01dfb01df1,0x14df04b104b0e0e3,0x5084b101f38df014,0x11418510482df010,0xe4114644ba8df44,0x7412294f78df4411,0xdf484e41144a88df,0x26644358df544548,0xf71d772427242442,0x2c02893bdf28582d,0x98439df822300308,0x2426422b58df51e2,0x48df26622458df52,0xe2448df248df272f,0x442348df2280e280,0xfc11a2749bdf2a88,0xe21771223a0c9df3,0xdf2826422d58df51,0xe270e2426252128,0x141141b00e4a7227,0x441141140041b041,0xadf122c99df0041b,0x48df44644242149a,0x5422e01df4524242,0x748df45454545454,0x54465448844848df,0x6540f1df474434df,0xa3bdf78114011077,0x17710e3003117674,0x734242896dfe58df,0x768754547948df73,0x7880e76675558df5,0x4b3bdf441147440e,0xdfecbdf4122d99df,0x44114ff9df14490c,0x8df4430adf446445,0x7272424348df4406,0x948dfab658df4e42,0x646844b48df782df,0x15055225c4df4544,0x56e99df0061b060e,0x1411565416fcbdf1,0x420e566500adf561,0x8df61e54640e5642,0xe560e5441e5855c4,0x82b2b82b62b2b661,0xf58df5672b62b2b6,0x7825522e8996df65,0xe56567d01df658df,0x82df0e870e656562,0x14141b4554575779,0xe7cdf6bdb49f9df4,0xb140e2f99df6bdb4,0x26641dbdb4d9cdfd,0x422d87df424448df,0x1df2068df425225,0xf6b4a58df958df4f,0x4534df54db54775d,0xdf5641f1df4c58df,0xdf6be58dfdb65f58,0xb0640e156566bb82,0x60406642414b0e11,0x1126041b564699df,0xb14b1411641dbdf6,0x705df4768df64114,0x41011df4140e5464,0xb114b141641644b1,0xf1665968df561614,0xe016511f82df868d,0x720e68df2e52b587,0x68df81e51e05051e,0x572e054e0773e0e,0xd40014143e070757,0x5455642d68df1e06,0xf42dbdf078df1428,0x78df5178df4017a1,0xe0d68dfa96df0543,0xf278df4740e54841,0x505052e047af111d,0x570092df07050850,0x101102158adf2157,0x3a6df12e26151300,0x1212120b272920b2,0x904bdf29312210e2,0x83003092c0e69df2,0xf422113e289929df,0xdf1d22772242967d,0x290e210e290e2778,0x9df109133442290e,0x171e194e1399dfe8,0x67df192e12442117,0x221678df792e7114,0x144b96df1152f131,0xdf27130e1770e131,0x6643783655627d8b,0x22113e26ed3df545,0x4292088df2c57df4,0x332270e270e21272,0xbe29e12121b21277,0x3735e100fe2228df,0x1e118adf41001417,0xe01100114b110e0,0x242116151b89df31,0x7440e1414110e414,0xe143e1566df1d447,0xe01e15410014131,0x16151c89df001011,0xdf41414114142421,0x192df1145e194188,0x3bdf971310550ab7,0x3655630036371718,0x34242f96dfb88df3,0x71b65df941914737,0xf113390e71771797,0xe12101f8f5e1fdad,0xe1210a6df8e10100,0x17372e31925df120,0xbdf173731e152fbe,0xdf919001e1011034,0x42a6df0e17171d89,0x1776e101f1142424,0x252f191e11e7190e,0x9df340e044044044,0x9df4400100414109,0x92442284f5bdf40f,0x11df811df2420e42,0x144741d332214147,0xe1d83dfe83df441,0xf10100e102e1017d,0x11e260e150e1d89d,0x424242423a6df121,0xf1e11e7ae1221122,0xe89df134bdf7e152,0xa6df142e10e27171,0x11247474805df497,0x449792df2e102f12,0x4744388df47bd5df,0x10110aebdf10e27,0x19e9df90e1717190,0x8af1411df115a6df,0x70e1911771e14242,0xdf1acdf1152f911e,0xdf0e108cdf8e160d,0x10e2db0e150e1299,0x224242424213a6df,0x8b8bb88dfee12211,0xde1a92df1e1e95df,0x11b7d5e1711399df,0x491b92df1e11e7de,0x4c88df71e1cd5df4,0xa6df40e102f11774,0x7df42414b0e11b08,0xf498df040a98df88,0x6698df545564889d,0xb1421041bb98df11,0x98df8a6df4114b14,0x454598df4905df43,0x11dfb11dfd98df41,0xb144b141798df41c,0xe1898df11514df44,0x1f95df55998df4b0,0x3df511c92dfc98df,0x6d40014142e01aa,0x685450a8df64291e,0xf40292d46cbdf914,0x41e09aa6df043a8d,0xf5a8df4941f3df48,0x800b2e0465fd11d,0x90f98df90808900b,0xe0982a8df80d92df,0xa8df209199187787,0x1e09088e00e90e04,0x4554d92df098008,0xa8df987df4041414,0x64c79df7a8df040a,0x2bca8df1421d1455,0x6df44ea8df442764,0x1d4a05df46a8dfba,0x11dffa8df4740e54,0x45454545454475ff,0x2dfda8df71d551d5,0x87df5111e57577e9,0x62b15155d79df88a,0x55ca6df5258a8df1,0xf54542e548a8df77,0x1e5758f5df559a8d,0x2e10122117d12257,0xe1209df10100e10,0xa6df12111e260e15,0x122122622b29282d,0xa2df1e162b2b6ae,0x82c01e2528162e1,0xe298539df8223003,0x266229d8df0d8df1,0x8df1e25d8df81e28,0xf3e280e25c8df24d,0xdfac8df88ac2ec8d,0x98dc8df883838614,0x81e221cdf25d8df2,0x838837c8df89c8df,0xf1d8df4e298bc8df,0xf22a67df61e2ad8d,0xf0e26d8df0e2097d,0xfc8df3e285e26c8d,0x835df888c8df30e2,0x2838398bfcc8df93,0x62b62b62b2e6262b,0xf62bd8df2d8df22b,0x8df2097df282ea6d,0x336df686778df27d,0xd8df946df68d8df6,0x26dbdf2981a2df83,0x3092c01e2e69df29,0x113e289a29df8300,0x2292c67dfb67df22,0xe26c8df5c8df2277,0xdf90e290e293e290,0x212117d112233935,0x100e102e101389df,0x260e150e1d89df10,0xe8df2fa6df12111e,0xdf12211227272920,0xa2df1e11e7ae1221,0x5e0226d0e0222e12,0xe010e050e0600e2,0x20f8df0200280df,0x20b2620b20220220,0x2296fe8df604fe09,0x11001e10022117d1,0xe150e16f8df11e0,0x7292021b02111e26,0x1012e012212262,0xa2df101107061001,0x27f6df00101e103,0xe011020264bdf102,0xe100cdadf1008072,0x1011e01312420e00,0x27df40e2011e0615,0xf8df4252520b2828,0x40e240e242720b23,0x2204036510102442,0xb2d37df421221a41,0x12120b20b2720b20,0x1e2440e2af8df121,0x6460400e31010121,0xf5611226c4df4544,0x11e5fe8df686347d,0x2520e5252163dbdf,0x424261155f8df56,0x2560e15150503101,0x8cdf0e2ce8df4b2e,0xe250e20f8df0e21,0x2210e2e9cdf0e2db,0x4b4b0e2af8df7e20,0x105032e151514b00,0x1e24b14e21651030,0x2ee8df0e200e21b0,0x10e27d0e260e250e,0x22297df6e24b10e2,0xe151514b14b15e25,0x75113bf8df1a5532,0xe21b01e24b14e21,0xe250e2de8df0e20,0xe210e24dbdf0e21b,0x2262e2397df6e210,0x1514b14b0e2df8df,0x1651138165532e15,0xe21b01e24b04e2,0xf0e260e250e200e2,0x6e200e210e25dbd,0x14e21a5104fe05e2,0x2628df221b01e24b,0x222b61e211cdf51e,0x173739e11e21ee21,0xe02024b03202005e,0xadf533041e04b031,0x9df0321391663544,0x3e03943e030202c5,0x6df800249dfb29df,0x30900c1e0909066,0x4ba19df32e030303,0x1219df0c00c0134b,0x119dff09df30c013,0xdf4093938c8dfac3,0x9df400c00c40cb19,0x59df4343430c0431,0xc0c00c0c0412f39,0xc00c090900c0c0,0x19df990c0419df0c,0x20250a202009ac0,0x80e5a6041e050a1e,0xa02a21ad5adf166,0xdf084e0aa59df41e,0x92021e080e090639,0x1091e020299adf0,0x199166957596041e,0x202e59df0c19df2,0xdf4e09941e0819df,0x900c1e09080c29,0x20b2002777df06e2,0x21d8df0d8df22552,0x9df2206e212a9adf,0xc2c219df30c0e2d5,0xf2ca3145df045df0,0x2c9ac1df2c9a814d,0x2c830c00c0a19df3,0x294e1df2c98a24df,0x2420021b01e2113e,0xaadf22d8df622552,0x2028b6df01e212a,0xe2f59df248df0e2,0xf245df42c319df34,0xdfa914df2ca3345d,0xf32c2cbc1df2c819,0xc83875df02c0a19d,0x92f1df2c98634df2,0x326035c4cdf530e0,0xe3633252ccadf332,0x3739366355badf51,0x33232169df3323,0xdf30159df32c0393,0x8093930033833c65,0x2877df030e131e03,0x311323240bdf3321,0xf9313d8df833771e,0x9df332331133ddad,0x69df933003323226,0xe3a35df3302c0330,0xe20390e083d29df0,0xf02020022d4cdf01,0x882276bdf822cb8d,0xf0220e8df256bdf2,0x97df01e20022979d,0x92369df28282028,0x30303030303225e,0xb1e0102c1e0303,0x19df61c8df00c8df,0x74f17bdf18680e5f,0xd38df2020b1e02c1,0x83e0421df569df,0x1a3df0908080c009,0x212896690e196880,0x59611828209bdf89,0x290e8aa199166857,0xe9a88282969df8a,0x24df80259df82c08,0x54df83649df80387,0x2551e2889892e805,0xc7df2977df477df2,0xdf26825d8df84e27,0x69df7e280e27219b,0x9dfac35dff09df28,0xdf3a02c0a714dfb3,0x39df9220303a3d39,0x551e29a839df99af,0x22552242a77df422,0xe272a9bdf28822b6,0x9df829b6df6b6df0,0x442a69df8282e267,0x20303a149dfa02c0,0xe12c0e09a939df92,0xdf60b0b1b0e67df0,0x26266ac8df0e5b39,0xf166cd8df212112c,0xb2b6df2c1c1f1abd,0xdf768df22c20b000,0x45df80c80caafb69,0xcc1df2c0e80804,0x5df2c030d19df2c3,0xe098c3df2c900dc,0x697df1e050b49df,0x8df2b680e5d39df6,0xdfcabdf7ed8df0dd,0x97df2e0e49df7f80,0xfd68df2028149df6,0x3f2e086e033fc69d,0x4e20cc3df0998038,0x1e26d221b01e24b1,0xf0e22b61e221cdf5,0xf7e205e210e26dbd,0xc000c00e2e69d,0x3030303902c0802c,0x9adf1e298739df80,0x7df577df22e4cdfa,0x31cdf19bdf2292b7,0x93e26d8df4d8df22,0xf92e290e290e2192,0x2c0d35df91e2e69d,0x98839df80300e390,34]) b3Q b4h b4j rfl (by decide+kernel)
def b5b:=[e4::b0P,e4::b0X,e4::b0T,e4::b0S,b1X,e4::a6A,b1O,b1p,e4::a4L,b0W,bE::a4x,a7k,b1s,cU::a4x,eI::a4x,iS::a4x,sJ::a4x,p9::b03,p9::b01,p9::b0P,p9::b0X,p9::a6f,p9::a4z,b3s,sL::a4x,kS::a4x,sM::a4x,eK::b07,eK::a4x,q4::b09,q4::b1t,q4::b05,q4::c9::d0::a4g,q4::b0V,b1m,q4::b0P,q4::b0T,q4::a4C,q4::a5Y,q4::a4z,q4::a4y,0xaaaa00aaaaaa00aa::a4x,b1y,0xaaaa2222aaaa2222::a4x,nO::a4x,fC::a4x,fC::b0T,b1Y,cG::b0S,b2D,b1E,c9::nP::X8,b1M,c9::nQ::X8,c9::nR::X8,b1f,b1o,c9::b0e,b2H,b1C,c9::z5::X8,c9::sW::X8,c9::a7g,c9::aF::X8,b1x,c9::p3::a4Y,c9::p3::a4Q,c9::p3::a4y,c9::p3::a4D,c9::p3::Y0,c9::p3::a0o,c9::p3::Z1,a51,b3w,c9::iX::X8,a6b,c9::y7::a4Y,c9::y7::a4y,c9::b0f,a8r,c9::cH::a4y,c9::cH::Y0,c9::cH::a0o,c9::cH::Z1,a4P,a5j,c9::b3n,c9::d0::hJ::zU,c9::d0::0xcfcf0000cfcf0000::zU,b3m,c9::d0::oB::zU,b2B,a5g,c9::a7i,c9::b0g,c9::d0::a1y,b2q,c9::d0::a53,c9::d0::a5l,c9::b1H,c9::d0::a5d,c9::d0::o6::Z9,c9::d0::a6L,c9::d0::o6::Z1,c9::d0::o6::C9,b15,c9::d0::a3w,b1P,c9::d0::aK::Y9,b1Z,c9::d0::kZ::zU,c9::d0::i5::a1n,c9::d0::i5::Z2,b01,c9::d0::i5::X9,c9::d0::i5::Y8,b1a,c9::d0::i5::F1,c9::d0::i5::A2,c9::d0::a4a,c9::d0::uC::zU,b02,b0Y,c9::b2E,b2C,b1Q,c9::d0::aC::Y4,b3L,c9::d0::b0::0xf0f0fcfcf0f0fcfc::wD,c9::d0::b0::oP::wD,c9::d0::a4f,c9::d0::a3p,c9::d0::b0::lC::wD,b2r,c9::d0::b0::0xf2f2f2f2f2f2f2f2::wD,c9::d0::b0::R8,c9::d0::b0::uJ::wD,c9::d0::b0::lD::wD,b2t,b2u,a7l,c9::d0::a4b,b29,c9::d0::b0::oT::wD,c9::a8n,c9::d0::b0::W8,c9::d0::b0::lH::A6,c9::d0::b0::lH::wD,b3u,c9::d0::a4g,c9::d0::b0::l0::B0,c9::d0::b0::l0::C0,b0V,c9::b2F,c9::d0::b0::l0::B3,c9::d0::b0B,b2v,c9::d0::b0::oW::wD,c9::d0::b0::lJ::wD,c9::d0::a8z,c9::d0::b0::y8::zV,c9::d0::b0::y8::wI,c9::d0::b0::y8::wJ,a4J,c9::b2M,a4U,b00,b3z,b3A,b1u,[c9,d0,b0,c8,vB,b6],[c9,d0,b0,c8,0xff0cff0cff0cff0c,b6],[c9,d0,b0,c8,pB,b6],[c9,d0,b0,c8,vC,b6],[c9,d0,b0,c8,pC,b6],[c9,d0,b0,c8,vE,b6],[c9,d0,b0,c8,lQ,b6],b2I,b3B,b1A,[c9,d0,b0,c8,jK,b6],b2J,[c9,d0,b0,c8,0xff88ff88ff88ff88,b6],b2N,[c9,d0,b0,c8,fI,b6],c9::a56,c9::d0::b0::X2,b04,c9::b13,c9::d0::b0C,b3C,[c9,d0,b0,c8,lU,b6],b3D,c9::d0::b0u,[c9,d0,b0,c8,r2,b6,i3],[c9,d0,b0,c8,jN,b6],c9::d0::b0::F4,b3E,b07,c9::b3I,[c9,d0,b0,c8,0xfffafffafffafffa,b6],b2L,b3F,b3x,b1k,b1e,b1c,c9::d0::a39,b3K,b3G,b1g,b0U,b1d,b2z,b0Z,b1I,b0P,c9::d0::b0N,[c9,d0,b0,c8,b6,d2,dO],c9::d0::a7s,c9::b2G,c9::b3J,c9::d0::b0O,b2b,b1V,[c9,d0,b0,c8,b6,l6,i3],b2a,b0T,c9::d0::b0D,b2w,b0S,b2K,[c9,d0,b0,c8,b6,0xfffffff0fffffff0],a4M,a4E,a4N,b3H,a7d,c9::d0::b0::r2::wI,a6i,c9::d0::c8::h0::wL,a44,a4G,a8u,a8v,a52,b12,a5a,a40,b3l,b0o,b1G,a5Y,b3h,b3v,b10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6y:LevelN true b3P 7 b5b:=levelStep_fast (nl:=3277) (nx:=b4l) (decHints b3R 15489 [0x77df422f4cdf11e2,0xfab2241cdf72242c,0x10e27dbdf0e27d8d,0x9df223e8df4e8df2,0xdf7b6df22a79dff5,0x97df922369df2ab6,0x3e2348df2a69df29,0x300e32c02c044929,0x39df129df229df80,0xc4df9c4df7c4df89,0x77df0e12c0e0228,0xe5e39df60b0b1b0,0xdbdf18d8df6cc8df,0x212112c22c2179f8,0xdf2c7e8df2c6e8df,0x5ff69df0b000b4b6,0x9df90c398df22c28,0x9090a14df2c90c41,0xf2c030e19df2c30e,0x2e01f4df82c81f5d,0xf798091e005cdf09,0xdf0919910e8751cd,0x20e91e0f49df8e8,0x81e09084e092020e,0x151c49df68803800,0x797dfd77df6177df,0xdf0e5f39df69d7df,0x184fadbdf12b6dc8,0x5255839df2309df2,0xae8dfbe8df9e8df2,0x8549df5b6df059df,0x821df279df797df8,0x19df6a8df2939df2,0x3032c02c0e35df0,0x5cdf54e2880e9898,0x22e77df677df1e21,0xe22b5d8df222e7df,0x9df5e270e231cdf0,0xdf30e2579df7e246,0x5dfb35dff19df119,0x9a3d3dfc39dfa3f3,0x39df399c1dfe39df,0x29a049df99393a3d,0xfe2eb8dfdb8df8e,0x4e2679df22897df0,0xb0800b000c000c0,0x49df8030303030b0,0xb777df2e2784df85,0x5cdf51e21f7df221,0xe2ad8df9d8df1e21,0x9df5e210e2e4cdf0,0xdf30e2879df7e277,0x3145df045df2c949,0xe1df2c9ab24df2ca,0xf99393a3b49df395,0xdff77df2e29ac49d,0xdf51e29f7df22087,0xe2bd8dfdb1e2cac,0x8b6df2210e2f9cdf,0x2448df6e2979df22,0xca49df30e2a79df2,0xf2ca3a75df975df2,0xf1df2cd49dfa734d,0x49df3a3e49df32c3,0xdfa059dfa1d5df3f,0xdf0e02779df02884,0xfb8df0bb8df00897,0xe09292882469df82,0xf83dfae081e00e2d,0x1879dfd59df21e80,0x77df277df122fcdf,0x9df2418df997df93,0xf72decdf7579df86,0x9229122fc8dfec8d,0x5e8df1e8df2e8df1,0x545df569df959df9,0xb69dfa59df9645df,0xf69df9046dfb14df,0x79dfb59df9dc1df,0xdf9c69df9a56dfbd,0x5a2df99069df90a5,0x90dd5df90179df99,0x669df9ba3df279df,0x4dfb6f379df769df,0x1e24b17e2bc4dfac,0x50e26d0e200e21b0,0x1e210e27d0e260e2,0x2bb6df01e2789df1,0x270e2a97df0e200e,0x10e2489df0e280e,0x301030310101012e,0xdf02689df1217710,0x28272a97df202767,0x101012e012489df,0x77106a2df0107081,0x3232d30f9df3231,0x567df114b1199df1,0xdf7630e11b0667df,0x3c8df5361cdf5f89,0x14d309212b64c8df,0xdfcb6df1299df131,0x97df33099df33db6,0xfe89df1548df373b,0x89df31921df3399d,0x9df1845df745df1b,0xa5df737732e171c8,0xb14e21770e139111,0x6d0e200e21b01e24,0xbdf0e22b61e251e2,0x2eb6df04e210e2cd,0xe2599df2267e202,0x6df0499df06062e0,0x62b2b603030303a4,0x323538323984df2b,0x82b236630613180,0xd1f388132b62b653,0xf63f99dfc99df318,0xb3c97df33833fb6d,0x6686393d99df3632,0x82b6396e99df2e63,0x687a2df388362b63,0xb01e24b14e22b62b,0xe250e26d0e200e21,0xe210e2ddbdf0e260,0x2a9df2265e202204,0xb01b01b01b2e00e2,0x61a9df6030303031,0xb01e24b14e2a84df,0xe250e26d0e200e21,0xe210e2edbdf0e260,0x9df2e252e203e210,0x1004b004b00e23a,0x8510301050310101,0xdf521b01e2113e21,0xdf242338df202f57,0x7df252651e212baa,0x530e2ea9df2252d9,0x56a9df3556562e56,0x33565abf572e5885,0x3212d57df030e130,0x3003113232d4bdf3,0x331133edadf73173,0x50e35652e3733232,0x1227227733737365,0xdf2e57df42245cdf,0xdbdf242438df2e4b,0xa9dfea9df277212f,0x272e272e97df0e2f,0x4dfab8380e356567,0xdfdc4df5656ab6d8,0x1b060e1505522cc4,0xebdf156538df006,0x8df5621211525216,0x598df25260e565ab,0xe5685531e561e56,0xdf8e2562f4df1e56,0x9b8df8b8df2e2f4b,0x452e454541e26de2,0x4aa9df7738384435,0xf067df2e2ed3df47,0xf0e238cdf0e2167d,0xacdf0e2db22638d,0x2f97df2e262210e2,0xdf30e2fa9df3e252,0xdf2e5b75df6b5ca9,0xb3655355f1df5da9,0x2e84df565db66b36,0x200e21b01e24b14e,0x260e250e2238df0e,0xb9df10e210e27d0e,0x15e25220a7df6e24,0x532e15151945df13,0xe21751133b9df1a5,0xe200e21b01e24b14,0xdf0e260e250e22b0,0xe252288e210e22eb,0x35ec1df572e58534,0xb14e257577383855,c0I,0xdf0e260e250e2038,0xdf2e204e210e23eb,0xe26b9df2e25221a7,0x31b01b01b01b2e00,0xb14e256560303050,c0I,0xf0e260e21b0e2f28,0x57e210e210e24ebd,0x32e151514b14b4e2,0x1651137b9df1655,0xf2b582e55e05050e,0x5051e7f68df0e68d,0x8df2020e081e51e0,0x570572e054e077e6,0x1b01e24b14e20707,0xcdf51e26d0e200e2,0xe25ebdf0e261e221,0x203e2bb9df50e210,0xe00e2ab9df3e253e,0x303050350505052,0x31f84df5759b9df7,0xe0121269adf31202,0x151300100114b110,0x30e140e313232116,0x1766dfa3377330e1,0x2a1e133e18c9df13,0x15110e0121255120,0x16151528df001001,0xdf3170e14a1a2a21,0xf53033175e13a1c9,0xbdf33232603516cd,0x6553300363323294,0x1310e37332323373,0x73170e31d65df3fc,0x1e2337311339c9df,0x3233e2002226cdf1,0x216e2127272628df,0xe173731137221e12,0x2002236cdf0b1e21,0x16bdf2c28df32320,0xac9df23232e24282,0xdf1a373221fc1322,0xb01e24b14e2136c9,0xe2628df0e200e21,0x11e21de212260e25,0xcdf11e25e173739e,0x75bdf2757df12246,0x8df2127272728df2,0xdf12211222b8df3b,0x2727292ac9df23c6,0x3137c9df7e12111e,0x71771ed5df36c9df,0x1222e73c9df4c9df,0x1001156cdf110eaf,0x7b8df90e17171900,0xf20e17c9df2c6df1,0xe1311773e1926c9d,0x828dfbe2311e7170,0x8e21b8df4b8df3e2,0x414141413e22a7df,0xd5df443a37314141,0x2ec4df7445c9dfaf,0xf0e21b1223a1df0e,0x50e2928df0e226cd,0xe11e21de212270e2,0x2222f0e25e173739,0xe258cdf0e2857df1,0x2db0e250e2a28df0,0x3be11e217e212212,0xafcdf0e125e1a38b,0x12b28df121120e12,0x15b8df6b8df4e127,0xf918a2df1e11e7de,0xdf71e10e5df9cc9d,0x1e24b17e21e7bc9,0xe2028df0e200e21b,0xe210e270e260e250,0x72e636830e27226c,0x2b2b67373632b376,0x1b01e24b14e272b6,0x50e2628df0e200e2,0xfbdffabdf1e260e2,0x4e23a7df8e211e2d,0xdf3d9df31e2dd9df,0xac14df6d9dfa3a45,0xffc1df8d9dffc9df,0x9df3a37d9df3b46d,0xfaad9dfa2d5df39d,0x1b01e24b14e2094d,0x50e2f18df0e200e2,0x4e210e210e260e2,0x101012e00e217e2,0x14e21e1010103031,0xf0e200e21b01e24b,0xb0e260e250e2e18d,0xd9dfbe210e210e21,0x2e151514b14b0e2f,0x1a5113ed9df1a553,0xe21b01e24b14e2,0xe260e250e26d0e2,0x6e205e210e26dbdf,0xe9df2e00e24e9df,0x30303901e9df080,0xf090e0982e9df803,0x9199187785e086cd,0x990e03e9df1a8df0,0x1e09082e092020e0,0x1e24b14e2038008,0xe2a18df0e200e21b,0x210e22b0e260e250,0x530e27e9df2e259e,0x50d1df572e5b45df,0x9df7736e9df3a553,0x1511e5194df5755e,0x309df357df5257df,0x162b15155b18df88,0xc6df5ba8df58a8df,0x8a8df2520e577554,0x1e5759f5df5531e5,0x1b00e12e057194df,0x3df46400609df1b0,0x214b0e1003e142f,0x160e11e0989df101,0xe01b03e120e150e,0x611011011b01101,0x2d41e101010744df,0xc6df445f9df44c0f,0x3008df434359df35,0x441bf34ccdf43434,0x6df4144b16f9df40,0x42304d89df31b0c7,0xdf30423645354631,0xb40b4340b414693,0x5df3fe9df30b40b4,0xdf3d5df31f9df32a,0x4dfca3df2f9dfbe9,0xdf447f9df4466429,0x47642b466484a6c6,0x9df70414140440e7,0x422b5466740704a8,0x640b484147754271,0x61e762b2b6747464,0x49f9df42e02b62b,0x459df709df1b01b,0xf4740e546108df40,0x4971dfa21df6ccd,0x1b0244b19f9df40,0xdf41e0899df799df,0xdf41764551426587,0x142b1df1b1dfbeb,0x1b1b001b0af9df0,0xb1b0bf9df1b0db1b,0x6560da2df0705061,0x6df44ef9df445545,0x4340e5438434837c,0x3042b30414140443,0x3841364550423642,0x454545454143b1df,0x7577383885853545,0xdf4e12130adf1215,0x11670e2b698898c6,0xe102e101e1ff9df,0xe15121487df1010,0x8112b62b72b6ee16,0xf160adf141e164e1,0x9df9c6df4117ccd,0x8df4b05df4559df8,0xf3df5544a9dfab20,0x10411b21df411453,0x4b99dfa99df041e,0xdfab387df40d25df,0x4df5fc4df55424a9,0x12b21df7d411642e,0xdf5ab2e141414141,0xadf13a5dfab550a,0xf42e017511ea2df4,0xb09df1b01b04d0ad,0x640c05df0e0c09df,0xf4db9df644f3df46,0x4a71dfc21df8ccd,0x1b0244b1d0adf40,0xdf0e02c09dfb09df,0x4df54666d44b0c75,0xebdf4190adf645e0,0x1b0145b1df4b1dfc,0xe0adf1b0436df0e0,0x6df1b01b1b01b1b0,0xa2df0b0adf0806c4,0xe0494df6c0adf60f,0xf0ac6df0461adf42,0x642b46641e0ad47d,0x4b71dfa9ccdf4a,0x666d41e02a001414,0xadebdf41a6422b54,0xb06062e0147b1df,0xdf051adf02b060b0,0xadf1212b62b600b2,0x2e101121cccdf1e1,0xd05df81adf9bc6df,0x103e191adf111e79,0x101211b01e14b0e,0xe160e150e1628df1,0xe170e1c8f1e11e7e,0xfccdf102adf12e00,0xdfe47df0cc6df011,0x8df41e0659dfd09,0xccdf411840e74885,0xdf10011c71df18fd,0xb0376df0114b112a,0x4686d41e02d09df1,0x11218f7d41164575,0xf1070810101012e0,0x2b2df3b2df0d1ad,0xdf001020e0201771,0x2adf3aa7df5e0e2a,0x5e02093c2adf363b,0xe010e050e061e01b,0xe003adfde0ab1df0,0x4b0e01096d2adf68,0x20134145437e04b0,0xe060e022e01b5e0,0xbe0cb1df0e010e05,0x41e1da3df518e04b,0xfa4d6df4114b14b1,0x5466608df484759d,0x1d71dfa1dcdf4164,0xb04d6df40e14b124,0x76df4080482adfa1,0xbdf4110425541b6a,0x14141411db1dfaee,0x553adf562e12b44b,0x1165114b2df812b6,0x91b00e1011214b12,0xe163adf116776900,0x1e0111b0102e1200,0xe060e150e1976df1,0x1100101001b012,0x61e1001001070611,0x6df4114b14b141e1,0x5df4859dfe09df8d,0xe545a9df708df4e0,0x14b1241195f41140,0x92adf1b08d6df40e,0xdf40335df04a2adf,0x1640e54633adf576,0xf44b1401295f7d41,0xdf14b0e14141c45d,0x4a5df5593adf11d1,0x175115b2dfa3adf1,0xe013031341010330,0x771e0111e04b13,0x2eadf100866df8,0x5101015e04b10011,0x3e4242010e030061,0x54450e4e71df2e45,0x40405440402b5445,0x5474b9bdf4b66df4,0x3adf436545101044,0x12c3df414504040f,0x4f26df42adcdf442,0x959df94412dcdf14,0x440e1414ef3df0e4,0xdfab4481cdf74411,0x44040147ebdf1966,0x1e66df440405fbdf,0x410464adf1454adf,0x4adf40e310404b,0xd4df45446460404,0x656e26df79adf643,0x564543f05df019df,0x60fbdf12b562e511,0x66df560500e50501,0xadf531010651651f,0x560e15150505014,0x30e01b02484cdf42,0x5434015df00319df,0x41f71df32dcdf414,0xcdf50e1b01104b1b,0x10a66dfdb0e1b0da,0x4b4b111b04acdf1b,0x15151f75df04b0e0,0x1050316f1df14b0e,0xe094cdf001651030,0x54adf16553e38df9,0xdf50e0166df3e013,0xa3df01fe016e09bc,0x1ba4cdf1b0165102,0x115df00419df91b0,0xb128f64adf165569,0x110798df4b14b14,0xe1b02ccdf51b1b,0x66df4b1b1b1101b1,0x1004b09010506d,0x4cdf11e051151651,0xa7df00519df1b01b,0x31df84adf16776d,0x1070610101012e01,0xdf323167106b2df0,0x14b10576df32389a,0xdf00619df3bd6df0,0xadf1648df5533215,0xf0114b14b10013a4,0xb4adf5630e10d45d,0x6df266df5591cdf5,0x100114d31e02b636,0x10101010d45df04b,0x100e50312d1df04b,0x3238323175110301,0xcd6df014b10a76df,0xf165533800719df3,0xe1001e10013d4ad,0x88111b1b2b6552e0,0x10100100111c1df3,0x160050063101010,0xb1b2165107b2df38,0xdf2ea7df2021b024,0x78df255adf26235a,0x61b01b01b01b2e09,0x608b2df005adf080,0x9adf0594df665adf,0x195adf1a410103b,0x1012e0111e0513e,0x1e06151010012e01,0x26df42bdcdf44201,0xa59df413dcdf144c,0x6bdf0e40e1414744,0x48ebdf0e1f36df4a,0x4715440405440401,0xf9b2df95adf10101,0xa54544646040b5ad,0xa0e01b02454204,0x1dfa3dcdf4145454,0x1b0501b051b4108,0x55111b051b100e15,0x5052e10e5151500,0xb1b215510cb2df01,0x252fa7df2021b024,0xb01b2e072f5adf26,0x2df0705061b01b01,0x2cdcdf142565600c,0x11744942e1926df1,0x1b36df1f6bdf3e14,0xe141e56df40e1717,0x4096cf110400e101,0xdf12041745446460,0x26df1216fcdf1d5c,0x46400819df0e010a,0x1088cdf0106e145,0xe1db1105110c36df,0x68e1085df010e02,0xe5cdf001e1010105,0x56f38dfae08fcdf0,0x500e36df6e01e165,0x101e10101fe012e0,0x910119fcdf1f5cdf,0x898df6e16556900,0x5e10510d36df0e01,0x101010506f56df,0x6cdf1b1e05e1001,0xb7df00919df1b01b,0x9df65f3df66adf60,0x78df131df76adfeb,0x61b01b01b01b2e0a,0x8cf036adf0844df0,0x1b2694df686adf60,0x7df2021b01b21b4b,0x17adf26207adf21b,0xb01b01b2e0b78df2,0x6adf0944df061b01,0xf627adf608d2df0d,0xe12cdcdf442794d,0x44b59df414dcdf14,0xb0e40e1414ff3df,0xb1e120b10b4740b4,0x104057adf4140b40,0x47adfad2df37adf,0x4df41d4df4464604,0x121ae6df2e14fb2d,0x55698891121eaadf,0xe1011c31df1e16,0x1236df101001fe1,0xb657560e11b0e151,0x162e10e2df1e12,0xecdf0faadf021e01,0x75573e0b16df0201,0xe0100fe04b2e01e1,0x21e17e010060e05c,0x220022be6df024b1,0xf4242424220226d4,0x11001481df25dcd,0x101010100100110,0x6036df5455640e21,0x11ed1df43fbdf911,0x1ea3df5103010503,0x17d122ce6df12112,0x242424242111b122,0xfe100e100e122112,0x150e1c16df101001,0x2df1e175570e260e,0xde6df014b102e11e,0xa19df300201b323,0xb7df3315df0f8adf,0xfd8adf1748df5533,0xb11001581df38dcd,0x4b021955df004b4,0xa55df955df4b04b1,0xe1c5f04b10101010,0x5a1cdf5e8adf5631,0x112b6316df216df5,0xf3110e1df34fbdf9,0x115a5df00e50c8ad,0x51102e2df329adf0,0xdf4b14b14b1fa3df,0x5dfb8adfa19dfee6,0x848df556a9df0c31,0xd31df9dcdf09adf1,0x5df4b4b14b1681df,0x19bf14b0e15151a5,0x16df539adf578adf,0xd1df19adf1516df4,0xcdf40010b3df511f,0x9df30e01b01b0484,0xf4415df00c59dfb1,0x3adcdf434343808d,0xb84cdf14004781df,0xb094cdf00241b004,0xa4cdf1b01b01b001,0x4b4bb8adf31b1b0,0x535463142415df0e,0x3e1df35fbdf41364,0x79adf60303030314,0xb01b045400894df6,0x4a545455400a0e01,0x14004881dfabdcdf,0x51b2e0241b004b5,0x88adf51b01b01b1b,0x4151425540e541e0,0xadf0505146e1df55,0xf2e11e503e2df0b9,0x11211b11b1210f6d,0x5579515dfc9adf90,0xb0e103e1d9adf117,0xe1b55df1e1211014,0xe150e1016df1010d,0xe153e175570e160,0x116fcdf1d5cdf100,0xdfc19df0e01b01b0,0x7466908df41e0e59,0x31dfcdcdf411640e,0x5cdf110011a81dfe,0xe5cdf00211b004bd,0xf5cdf10101001b0,0x1e0a8adf98adf11b,0x1164575466e06df4,0x10706112e31df7d4,0x6503167105e2df0,0x81dfddcdf4242006,0x511b601511b3055b,0x5163556562e56531,0xadf35151295df651,0x7f1df572e58050c8,0x55016caadf1000e5,0xdf40402022e02020,0xb001001b3e022e81,0xb00b00b00b01001,0xe01b042e0f8adf04,0x9adf4834df481013,0x105062248f1df4c,0x112af8df120293df,0xf4f59df14f47df14,0x1243b4ea9df4325d,0x1414220e1091df12,0xb400e11b402e1414,0x1109adfd8adf1e11,0x171ab1385df185df,0x19f1df0e1d9adf0e,0x2df1e10400e11b41,0xaadf460403aadf8e,0x112e010022545445,0x10101012e0104202,0x11001b001001b00,0xf03e17182e029adf,0x109d01013e00aad,0x1310be30150061e,0x1138350501e65df3,0x3311563381bdf33,0x1e311333eadf7310,0x370e066356badf5,0xdfddcdf96cdf0370,0xb422f6df326dfbfc,0x94135dfab26ecdfa,0xcdfab140e7373779,0x750501f65dfab47b,0xb31ab9ebdf1abab7,0xfab643bfbdf4ab6a,0x777badf906dfa06d,0xf5656ab60300e3ab,0xb665333d4df4d4d,0x10998df5536035df,0xe50600e5611b6015,0x15653162fbdf1002,0x30550b06df561151,0xe01e5850501badf5,0xa4bdf330e0a6cdf1,0x737badf35e02b33,0xb005ee08bcdf2b0e,0x72b32b2b3706df02,0xdd6df1b6cdf138e0,0x323b4bdf3233f6df,0xbadf18552e3387df,0xdf4b1bcdf110313d,0x813111b965df0865,0x5ebadf5635e15151,0x1106a5df855e0cdf,0xe5fbadf53114d308,0x750e138116a5df80,0x20e021e0d6cdf001,0xdf365531e0587df0,0xcdfde01b5e0734ca,0xe010e010e064e02b,0x6562e053e0302df0,0xdfed6df2e6cdf525,0x23226d32203224f6,0xecdf8cadf2825232,0x65df15037191df22,0xd1df572e58531506,0xf913081e5630e253,0x1e5317402df38fbd,0x242a55750e738738,0x40e5477580e530e4,0xe5441e5445565dfa,0xa1e51e70582b5a21,0xf535757558545545,0x35f6dffd6df5f6cd,0x30dadf3363232b32,0xdcadf385534b7df3,0x15037291df34ecdf,0x5df0365df4b3bcdf,0xdf85f3adf3151b46,0x1e54d1df572e5e45,0x2521cdf5ecadf563,0x39fbdf91307a5df8,0x80e5fcadf5317bbf,0xb10575773837a5df,0x6323c4bdf3236014,0x533615df00d19df3,0x4b1100133dadf165,0x10604b100116004b,0x5631e1604b101010,0xafbdf6112e01b1b6,0x3011000e50031163,0xe130e132e165110,0x110104e131371133,0x1303031171712313,0x11fdadf13173730e,0x33030e0342420300,0x8383c25df03035e0,0xe010303030e031e0,0x217f6df00e11e030,0x733003112135bdf1,0x11000e1fdadf1173,0xe10101012e01100,0x3030e060e150e14d,0x9f6df5e1000e10e0,0x30e177990e124112,0x17171b3f11010ae1,0xeadfff5df006df0e,0x7103031be2df1310,0x2e76dadf7dadf717,0x1a25df45bdf10131,0x9003130eadf19009,0x6df0100717101de0,0x2e0ce2df10070740,0x7cdf130170071771,0xdf0e6df11cfcdf10,0x69df311233121af6,0xdf73773a08df0e30,0xdf1f45df134e1948,0x136f137adf17195a,0x5df7171c3fbe2df3,0xf373106dfdf5dfef,0xe5df301eadf38a5d,0x7fd78dadf5dadf02,0x10e017cdf007d4df,0x8df2e083731e0133,0x71710ce2dfee0f9,0xe19e0306df0206df,0x1e11e71e1bf6df00,0x1010101010109009,0xdf110e00e17111e0,0x170071e1506df606,0x7cdf1aadf3ce2df1,0x73238323cf6df632,0x617037373632b2e3,0x6637672e63683130,0x7537713665302b13,0xb67737736632b630,0x20e021e01002b62,0x1e1634eadf31e01,0xe010e010e0108fe,0xf2aadf21e1017e01,0x2ff6df1e6df237cd,0xf23223226d322032,0x2fadf2a48df2dead,0xdf03c78df925fadf,0xadf3130165df19ea,0xadfa5adf3055dfae,0xadf9146dfd14dfee,0xadf630e295d1df3f,0xdf91368c5df535fe,0xdf0badf3092d36cb,0x93aa5df9a5df30fa,0xadf99de2df36fadf,0xdf3aadf391b3df4f,0x23007df2e6df347c,0xbdf33132335bdf3,0xf300bdf35b7df33b,0xdf039350bdf3b48d,0xadf3130065df1bfa,0x55df155dfcfadf04,0x14df10bdfb5adf32,0xd1df60bdf9246dfe,0x520bdf632d14f396,0x6dbdf91367c5df53,0xba5df330bdf30923,0xf99ee2df3d0bdf93,0xf57cdf92b3df90bd,0xdf426dfdfcdfedcd,0x919124e69df92107,0x4df5ecdfb08df944,0xdf4414140e939300,0xb56df92f70bdf47a,0xffdadf13ab77ab44,0x5df3e5df12237dbd,0xffe2df3c0bdf305e,0x3e0bdf480bdf0f2d,0xdfdfadf3e5df14f4,0xc6fa0bdfefadfffa,0x39d4dfad4df8d4df,0xf323207df014b103,0x9df3887df32365bd,0x8df5533715df00e1,0x11001341bdf1c4,0x1010101010010011,0x91166c5df1e5631e,0xdf0501badf31e01b,0x1f2df351bdf01ca5,0x67cdf5313b3df510,0xdf323307df3e6df5,0xbdf33987df323a5b,0xdf385536b7df33a1,0x50f55df15037391b,0xe5355df8514adf31,0xe5631e57d1df572,0x1e5307632b913081,0x772f2df3c1bdf838,0xdf309df407df5575,0xbdfa87df625dfb5b,0x59a8df5537b7dfb1,0x58162b1517e5151,0x2571e57583e57755,0x22002200277cdf0,0x6d02200389df0220,0x78df242bdf282820,0x8f5e0800e202fe0d,0xf0e010e050e0600e,0x25e01001e800693d,0xe16886c18df020e0,0xe015e016e01b8e01,0xe010e050e060018,0x5e087cdf001e1001,0x2b2b6d18df020e02,0x75e0606fe01e76,0x60070e010e050e06,0x297cdf0272b62b2b,0xd022002202202200,0x2bdf288262bdf526,0x51e00e202fe0725,0xe010e050e062e070,0x4df5758700f73df0,0xe025e0a7cdf0099,0x2bdf76556d28df02,0x3e050dfe07041df7,0x83df0e010e050e06,0x7df00e105656000,0x12186bdf12190095,0xe182bdf1162b2b61,0x10101100113e00,0xb06004d1000e1001,0x60e150e100100102,0xc7cdf00161e10e0,0x558e28df020e025e,0xfe01141dfc2bdf18,0xe050e062e0100509,0xb021751004d0e010,0x2200220220220024,0x4fe0124242426d0,0x10e050e066e00e2,0xb00185100183df0e,0xe022e0349df1e04,0x3bdf16556838df02,0x68e04bde01241df1,0x50e01b00043df5e0,0x5100283df0e010e0,0x12190091b00e1016,0xf116776112196bdf,0x1100113e00e123bd,0xd1000e1001001010,0xe10010010706004,0xb00161e10e060e15,0xe022e0449df1e04,0x3bdf18558938df02,0x10050bfe01341df4,0xd0e010e050e062e0,0xe0d7cdf001751004,0x64b020e0205e7df5,0x1df73bdffb9df688,0x20e01b8e0e78df44,0x69e0256df5e082e0,0x483df0e010e050e0,0x5e0e7cdf00868600,0x68df020e0206e7df,0x3bdf0c9df62b2b6f,0x8fe0f78df541dfb,0x50e0600143df5e06,0xb600583df0e01020,0x7df02f7cdf122b62,0xf3bdf28b7df202b0,0x10101012e0827212,0x7171070803f2df01,0x229202c07df02112,0xdf122727211227d1,0x1100113e01122f3b,0x1001e10011001010,0x2df100110707004d,0x10e260e150e1003f,0xe008cdf00117170e,0x8df020e0207e7df5,0x41df34bdf187781a,0x63e010e070bfe016,0x4d1e0f8f11e050e0,0x218cdf02177120,0x26d0220022022022,0xe204fe00b20b2628,0xe010e050e066e00,0xcdf44868600683df,0x4169df3d07df4428,0x643463664c08df43,0x844591df36ecdf43,0xf044b6bcdf140434,0x40b46464141bcf4d,0xb3235404ccadf30b,0x6383832b63a4bdf2,0xf3bfbdf413042354,0xdf022b62b614783d,0x2202202200238c,0xb62f4bdf2b26d022,0xfe0088df2e4bdf22,0x600bcf5e0600e202,0x883df0e010e050e0,0x3c94df2b62b2b600,0x8e0440342420e030,0x8383693df031e02,0xf00e11e031e03030,0x35bdf1213003e07d,0x105bdf1173731121,0x10101100113e00e,0x303204d1000e101,0xe060e150e1001001,0xfcdf148cdf141e10,0x4269df3f07df411e,0x4737430e1d08df43,0x411041414113411,0x440bdf32e141411,0xdf1da5df373232d4,0x411645354631345b,0x8cdf02177101237d,0x2200220220220025,0x1275bdf282726d0,0xe010071e00e202fe,0x4d0e010e050e062,0x42679df824417710,0x1e4691df1e42820e,0xdadf4388224040,0xb0e455442b640404,0x93df470405440402,0x43c3df406bdf2244,0x424200b0e00b00b,0xb8081e01b0012e,0xe0111e066005066e,0x26bdf0e0593df010,0x68cdf020b9c3df0b,0x4206d0e022022002,0xe00e202fe0424242,0x3df0e010e050e066,0x44ffcdf441e80069,0x4418df0e42369df2,0x11e42ac9df2104df,0xbdf40e322404014,0xbdf14474ab04040b,0x41a93df793df4405,0x102d4404035bdf4,0xed4df4dd4df44848,0x24200b0e00b00b22,0xb1e00b11e01b1e04,0x3df0105063e00b00,0x111e055bdf0b0089,0xdf003f4df80b80e0,0xe8549df017df78c,0xb01616424289d7df,0x1bdfb1bdf3880b00,0x93df81655608030a,0x5085bdf95bdf319,0xf8d94df0e8080553,0xe025e050088d94d,0xf1c9df1e5b38df02,0xe0188df741dfa6bd,0x343df5e059e05e,0x93df0e010e050e05,0x117df00e101e500d,0x112127bdf1219009,0xe00e1b6bdf117557,0x1011010101100113,0x10507004d1001e,0x110e060e150e1001,0x25e088cdf000e15,0xdf16776c38df020e,0x70bfe01941dff6b,0xe010e050e062e010,0x9df0b2e1671004d0,0xf14213a9df120b56,0xf1e10b113b0b148d,0xb011124df2e154ad,0xf5f2df1140e10100,0xf0e171ab00b0cfad,0xb113a3df0e1b6bd,0x1091f41010e6bdf,0x1e10b150b56580b6,0x2aecdf14299217df,0x1a111e7ab1a04df1,0xe1824df11ebcdf3e,0x54dfc1cdf19abdf3,0x9a3f1ab71754df16,0x4df9f4df0e171898,0x1775656ab60e178f,0x8317df65a8cdf56a,0xecdf2b71cdf2b61e,0x559b9df72b62b2be,0xccdf2b55656563e7,0x1e2b656563e52b63,0x2b3e71e6854df2b8,0xf2e150e7570e572b,0xe9df77e19889417d,0x8757570afe177555,0xadf6611af4df72e1,0x7df6d16dfb8cdf4a,0xb69b7df88029df51,0xdf67bdf2c9df62b2,0x536df686288dfb41,0xb6d46df677bdf2e6,0x8ef2df84dadf61e2,0xfdcdfc8cdf2b62b6,0xf617df526df00ddf,0xcdfab42e08df669d,0xf8ecdf74ab1772ae,0xe7a7a4204df76f3d,0x4dfab4fbcdfab140,0x687bdf60b40b4142,0x54dfaabdfabc56df,0xba44dfa7bdfabab1,0xdfadf603df5dadfa,0x712fdbdf144824f8,0xe94dfabe7bdfab57,0xe4df764618bdf47,0xcdf5aadf6aafd4df,0x9df717df6e16dfd8,0xf61e2b6ab7df8812,0xdfe41dfc7bdf3c9d,0x62b66636df686388,0x6e46df6f7bdf662b,0x68acf86dadf62b2b,0xecdfe8cdf442b62b,0x7df4626df410ddf0,0x5df4769df229df81,0x7ecdf4abf08df481,0x4c9df4204df6f3df,0x1dfcafbc9df5c9df,0xdf388df4c88df405,0xbcdf0b40b40b4c88,0x40b40b40b324df4a,0xbd56df46408bdf46,0xadfab054df97bdfa,0x3dfd7bdf8dadf7d,0xffadf4d5df903df8,0x84e5dfcd484efadf,0xdfe94dfabb7bdfab,0x4df3e4dffd4df0e4,0x2051dfe41dfcaf2e,0x2c5bdf2917df5255,0x25522522522db7df,0x5051506e57272652,0x5bbadf51b5df6e51,0x571e50e21e700e50,0xf1b00e101570e515,0x1e565eb7df00329d,0x13e01e16120e121,0x510101100110010,0x101001100610050,0x9dfa17df2e5be11e,0x59a9df5fb7df8842,0xdf520e525058df2e,0x1505150ae51e7168,0x2b5df2e53badf2e5,0x51e7051505cbadf5,0x5750510e570e571e,0x28202b17df025521,0x2726522552252252,0x150015005052e07,0x550065005005505,0x70e512e50e207070,0x580081b01b51b015,0xb3e01e76520e522e,0x11b0011b001b001,0x500650050051b01b,0xe512e51e0707005,0x5571e8c17df3e156,0x1becdf1d9bdf1217,0x4b0e10ce10e3df12,0xe18757573e11b101,0x182e1012b12b1100,0x5103e1511016152e,0x522e58008d17df01,0x1012e017718520e,0x500510101100110,0xe00e701005500650,0x121160e51e155111,0x24224242e17df425,0x1727426422542242,0x411041141141414,0xcadf53b5df2e53e1,0x510e217710554042,0x4e05001175540e15,0xf020e020158df2e5,0xe0504fe01771468d,0xe0101155110104f,0x5690091b00e10e07,0xf3e121e9bdf12165,0x101001b01001151d,0x1100111b1000e100,0x4df1001105061100,0xe10d03df10110011,0x150e00e151e16150,0xbdf529dff17df515,0x22e51c7df915dfd5,0x151771568df520e5,0x51151151c55df55,0xdf2e517151e10511,0x53e177100e5053ca,0x1b51b00160e51e15,0x53c7df00629df1b0,0x1e74b525152562e,0x1b001b1b0e01b050,0xb0511b2010e1b005,0x650050051b1b051,0x2e5651e070700550,0xf127df2e51560e51,0xdf2e55c7df88829d,0x7f68df5250525258,0xf2e515051508e53e,0x25057cadf2e54bad,0xe512e571e51e705,0xdf2227df12112157,0x217d122725292e5b,0x8e1221122112b12,0x100e175573e100e1,0x1e03df1e1011e3df,0x50e20e151e16151e,0xdf929df327df5151,0x2e56c7dfa15dff5b,0xa8df520e525358df,0x51515151511e71b,0x56cadf2e53e10511,0x1e1553e177100e50,0x21b0251b22160e5,0x52255225225220b2,0x1b001b3e072726,0x51b01b011b0011b,0x707005500650050,0x5521560e512e50e2,0x27c7df282427df52,0x25522458df522552,0x5150ae5772772652,0xdf2e55badf2e5150,0x700e505ccadf54b5,0x510e570e5750e21e,0xbdf9527df3e1570e,0x217755aa9df79a06,0x29bdf2e1212b12b1,0xe11b1014b0e10be1,0x100e15b5df757575,0x1216154e101ad3df,0xdf1f8cdf1643e151,0x57df6627df41120d,0x18df40e84969dfa0,0xbbf3df2b2b462b61,0xecdf42e164404df2,0x414141411891dfaa,0xdf044bdbcdf11041,0x71cdf2b63e11b1d3,0xdf404acadfa2b62b,0xb661013df81088d3,0x1bf3df22b64542b2,0x512112a7d40e162b,0xdf216bdf2727df52,0x52255225225228c7,0x5151515151727726,0x6b5df2e53e105110,0x177100e505bcadf5,0x1160e51e155110e2,0x224242827df42542,0x5447274256454225,0x5414041404545454,0x5404ccadf52b3e54,0x755412e50e21e705,0x7df0e430ddf0e414,0x724425df4a69df15,0x1e43bf72720e4772,0xcadf7b5df71e4141,0xdf213df7bc5df44d,0x45442b462284400b,0x4c3df74429bdf145,0x221146445442b441,0x780e78a27df09cdf,0xe75454101042420e,0x56562e7877070881,0x700459bdf871771,0xf1b01b51b0875740,0x2e565ac7df00b29d,0x5001e76520e5256,0x1b1b001b1b0e01b,0x1b051b011b0011b0,0x5004b5005500651b,0x560e5651e0707001,0xbdf963e1560e510e,0xf12165569b15df26,0x3df121cecdf13abd,0x14b0e103e167e1fc,0xf100e16657568e10,0x101611b4e1010d3d,0x29df1b015103e151,0x20e522e5bc7df00c,0x10e01b0500177165,0xb051011001100100,0x55006500500511,0xe51e155111e0701,0x2770bb69df0b3e16,0xdf1e10b1141120e1,0xb0b00e103e171d55,0xf113dadf8b5df711,0x10bdf413df1ec5d,0xe15756560b61400b,0x10b1e1641e160b2,0xe9df868df117b9df,0x11e011012e00b000,0x63e013e071e01b00,0x11013e0602e1500,0x579009c27df00e10,0xf1e121eabdf12175,0x1001012e00e14abd,0x1050711011011001,0x10010014d12b1001,0xe151e16150e1000e,0x49df1e019cdf2e00,0x62b2b68e7df2e06,0xabdf1a68df020e02,0xe0607fe01451df9,0x60e0dcf0e013e02b,0x4d0e010162b152e0,0x29dfd27df5151500,0x558df2e5cc7df88d,0x1771c68df520e525,0x511051151151515,0x1bdf2e56badf53e1,0x553e11e7100e5058,0x54e050e0160e51e1,0xf68df020e0202b2e,0x50078e0506fe01e7,0xf0070e0101e52b50,0x7df3b40ddf3b29cd,0xf1e7218dfc69dfe2,0xf7424ab9df72658d,0xdf1e7651df77278d,0x7badf50501414546,0xdf7613df0e7ab0e7,0x1e7076f030bdf743,0xf17575652ba7bdf6,0xdf71dc3df0e74abd,0xa1f470407abdf8ab,0x54e0500651df7070,0xe047470f68df0454,0x70e0101e5050ef,0x7df4e6df239cdf52,0x52ec7df236bdf2f2,0x7227d72272272272,0x72e5455df524adf1,0xe755715071507575,0x402df701e7123df2,0x7557177557557707,0xdf100e22e4df7556,0xdf00e29df1b0149c,0x161df0e716556fc7,0x2e07727bebdf7271,0x1001100100100101,0x70223df707105061,0x1655100302df7007,0x7f8df0e055661e15,0x37df5e6df569cdf5,0x7278723e75571e80,0x7150757572e58587,0x72b7782e7557150,0x6705175575570767,0x279cdf6aadf22e5,0x7df20d69df2137df,0x28269bdf2318df0d,0x8df22efbdf0bbdf2,0x7d0bbdf22588df48,0xf9bdf2e01488df22,0xffbdf1bbdf0080,0xbbdf00056dff46df,0xdf08081556df0012,0xf813df00adadf9da,0xdf0019dadf00323d,0xdf3bbdf88004d813,0x80a4dff94df8810c,0x6854bbdf2b37bdf6,0xaa4dfba4df58a4df,0xdf1b0189cdf100e2,0x79bdf61d7df00f29,0xcdf6bbdf167f3df,0xc9df688df1751df3,0x237fcebdf7bbdf2d,0xe01b0d88dfe88df,0x11b00ccdf10936df,0xb00356df10011b00,0x6356df1100111b1,0x1100913df00108,0x8bbdf61004d913df,0x4df6659bbdf66166,0xa9cdf7aadf1e05da,0x39df237df0f16df,0xdf762b2b62d7df00,0xdf7851df40cdfbbb,0xdfcbbdf2ec9df788,0xdf098df2590dfdeb,0xdbbdf006062e0f88,0x6df001ebbdf00700,0x3df00700e2b06175,0x4da13df001700a1,0x2a4df2b662b2b660,0xa4df12b6650e2b66,0x42337df121120e02,0xd122122122424242,0xadf1100e10ee1227,0x23df1e1ea5df552b,0x4e101ed1df101e15,0xdf4e01000e211615,0x201e1d48df557a9,0x101e116fe01020e,0xdf437df2e101012e,0xe165563d7df88139,0x1eebdf1211261df1,0x1100e105e12b7e12,0x1e1623df1e16556,0x51e161e1011c1df1,0xddf1b9cdf102e101,0xdf00239df1b01150,0x168f3df89bdf64d7,0xdf1daf50cdf3cbdf,0xb98df2daf1121888,0xf10a36df0e01b04b,0x10011b0011b01ccd,0x120111b1b00456df,0x10b44df06456df1,0xadf6eadf00b13df0,0xab1dfbb1df005e,0xcbdf661664cbdf61,0x8df0e050b4df6655,0x26dfc9cdf8aadf8f,0x6bdf9937df6e6df0,0x9bdf8a9df9c15df4,0xcbdf9e48df9f3df9,0x88df9a51df60cdf7,0x92a51df0acbdf299,0x555df07bdf91a8df,0xf14df0abdfc5adf9,0x70cdf8cbdf9346df,0xbdf09156df98d1df,0xabdf9190380df19c,0xf99bdadf9fa5df9b,0x929091fadf99723d,0xb3df80cdfbcbdf90,0xf5ccbdf691a4df94,0xdf6e2f2d95966b1d,0xdf6126dfd9cdf9aa,0x65d7df88439dfa37,0x90cdfecbdf761e2b,0xf5727a88df7b51df,0x6ba8dfca8df2b51d,0x6fcbdf3e6736df68,0x56df0610dbdf0676,0xc13df88762b2b618,0x7f087eadf8eadf87,0x662b662b6608d1f2,0xcdf120e612b2652b,0xb20b2021b0121e9,0x27d0b221220b2262,0x1001001012e0112,0x10c44df061100110,0x823dfd13df0cdadf,0xf0b007fadf8fadf0,0x66163dbdf100280d,0xdf1e251b4df6650b,0xdf7e6df2f9cdfaaa,0x9bdf29256bdf2b37,0x227dbdf22f48df2a,0xf919227d7dbdf229,0xfd5adf9655df17bd,0xf9446df024df1abd,0xdbdf0999d1df8dbd,0xf9cabdf9190b0f19,0x23df99ddadf90b5d,0x9092d90940bdf999,0xbdf6995b3dfadbdf,0xdf1e2596180df5bd,0x2c37df620acdfbaa,0x62b22b2b26d7df28,0xdbdf22722fdbdf22,0x6836df68617227df,0x1ebdf06760ebdf2e,0x762b2b61956df061,0xa23dfe13df8edadf,0x54f089fadfafadf7,0xf2b662b2b660844f,0x12b6650e2b663a4d,0xf11acdf11e23a4df,0x9df2d37df41260dd,0x472742418df424e6,0x141414142e122122,0xab77ab110411042e,0x3fb3faebdffdadf1,0xd40440bdf50bdf1c,0xdf6ab177105e5df2,0x3e4df5764542bc7b,0x9df0b1e10e22e4df,0xf120e10b11770bf6,0xadfd98df1421fd9d,0x1011b0b01e171164,0xb060bdfc23df3e,0xf0b62f5df1141bdf,0x1711ab50b565f7bd,0x42120e11b10b110b,0x13b44079df41e100,0x4114d98df140e141,0x23df4e157adf40e1,0xbdf6e5df4470bdfd,0x13f5df1171bdf161,0x8bdf487bdf4f5df,0x71168bdf1ab54544,0x49f1df11414f4df1,0xdf170ddf12acdf01,0xfaf17c9df7799e37,0xdf94244e9df920e1,0xadf77141410105a8,0xbdfc0bdf91d8f10e,0xdf81109e5df090d0,0xe4df4e4df7878d7b,0xb3ffafeaf7ab7ab5,0xdbdf97dbdfc3fd8f,0xddf442d942020046,0x304df44179df4480,0x405a8df3e4cc9df4,0xf23df1eadf141440,0xf0404e0bdf480bdf,0x41e4df4484845e5d,0x74488bdf4ab6e4df,0x4793df443f7f4df4,0xf13acdf2d44a93df,0xf279dff37df190dd,0x720e10bf10e7518d,0x16fa8df74247e9df,0xbdf033df7141416,0x5df7791bdf886f89,0x652be7bdf61717af,0xfdbdf770bf711575,0xf446642525542b2b,0x74744379df44a0dd,0xf71412e4fa8df3e4,0x7e5df44a0bdf133d,0xdf47cf5df4402bdf,0x473e4df47545418b,0xacdf106444c3df47,0xfb9bdf690091b014,0x7ebdf8c9df16af3d,0xbdf291561dfc51df,0x98df9216f5fbdffe,0x1001001001012e01,0x2eadf1090611001,0x11004b90233df9,0x51fbdf66160fbdf1,0x9df1b01511e05966,0xbdf11e58d7df0063,0xf520e5251d51df8e,0x10011b0512e0298d,0x1050511001100100,0x550031bdf50f5f0,0x10e01e11e511e510,0xdf11ed9df661df10,0x1000b001e9dfc98,0x7011e01b001011e,0x1184e051bdf10e01,0x3e01b01010050067,0xdf6acdfcaadf6101,0x2b69889147df6226,0xdf9ebdf9c9df762b,0x6fbdf297761dfe51,0x6e98df92a0fbfbdf,0xf06762fbdf2e6968,0x761e2b6190617fbd,0x1bdf9762f983eadf,0x62b662b660757088,0xdf000e612b0652b6,0xaebdf187784e07ac,0x1a8df020e0201eaf,0x7714e010e0706fe0,0x8acdf04d052e0601,0x2e9df861df7247df,0xdf776e9df2a8df88,0x810e710101616da8,0x707070c1bdf780e1,0x8711575652b86171,0x605570502b2b877,0xdf48486e09acdf0e,0xe01a8df0443f46c9,0x52e02b0601e810f,0x15150693df06f4df,0x7df88739df347df5,0x520e52517711e59d,0x52e15151515ba8df,0xf517711e51105110,0x15515100e50581bd,0xf547df445445652e,0x745454d15df4939d,0x5454545ba8df4474,0xe514041404545454,0x55404f1bdf51e71,0xe05005752e4df4e5,0xdf020e0201e71e54,0x501e5750dfe00b8,0x2aacdfdaadf2070,0x7df20479df2647df,0x282c9bdf2618dfbd,0xdf2e0588df2efbdf,0x56df000cdf0802ab,0x323df0adadf08086,0x4df820cdf47bdf80,0xcdf59f8dfca4df9a,0x9df847df8e6df5ba,0xe7dfe15df66bdfa3,0xdf7268df550b9df0,0xf534adf7961dff0c,0xadf568f572e5755d,0xf01cdf72b5df55eb,0xcacdf5257577833d,0x6bdf2a47df9e6df2,0x2458df2522e7df27,0xf74bf2decdf41cdf,0xf572e5855df544ad,0x74b5df55ecadf5b5,0xe57577d33df51cdf,0x7df88149dfb47df3,0xe75520e52552b53e,0x2b4e5fcadf01fe53,0x525521cdf0e53e75,0x1bdacdf1b05e570e,0x64e7df00249df1b0,0x7a61df81cdf7655,0x1b01b001b09bcdf0,0x5061b1b02ccdf1b0,0x50056560e33df070,0xe71e0968df2e54e0,0x9e052e057e055e01,0x1e5752e01b01b007,0xc47df01facdf12e0,0x8df008b9df62b2b6,0x101c61dfc1cdf1b6,0x2b12b0061012e010,0xbcdf0e0dcf0116,0x5fe01e71e082e70e,0xb5e015e0603e7070,0x21b4b24b12073e02,0xdf252ae7df212cdf,0x4b14b1232cdf2758,0xdf55e1cdf2e15151,0x11b43df42cdf19b5,0xf4b14b14b16b3df5,0xdf62cdf749df457d,0xf55ba9dfbe7dff15,0x1071df92cdf1858d,0x2cdf2e151514b14b,0xdfa2cdf1ab5df555,0x4b1217b3df511253,0xe7df2f2cdf21b4b2,0xecdf03cdf2db252c,0x1514b14b1c91df2f,0x13cdf1db55db2e15,0x24b1217511953df,0xf28252de7df2021b,0x1004b004b01243cd,0x53df010508101010,0x67df014b1018510a,0x558ee7df00849df3,0x2e01171df63cdf18,0x3df0105081010101,0x384cdf32317510b5,0xdf34bde6df4b1b32,0x3025df3f3cdf3a49,0xdf1958df5530f7df,0xb1d91df30fcdfb3c,0xf5db30e14b485df4,0x16df55eacdf5e3cd,0xf11a16dfdb716df6,0x12e1df35acdfc3cd,0x585df485df0e4b1e,0xaf1df14b0e151511,0xfbb5df1e5a3cdf31,0x24cdfd3cdf11cb5d,0x18b3df50e1c53df3,0xf025df93cdfa49df,0x9df4bee6df4b276d,0xf04cdf1a58df55ca,0xb1e91df271df1fcd,0xdf583cdf4b585df4,0xf1916df816df534c,0xe151511e1df14cd,0x9b3df511bf1df14b,0xd4cdf21b4b24b121,0xf2b58df2521f7df2,0x1f91df22fcdff4cd,0x2e151514b4b14b4b,0xcdf1db5df55c4cdf,0x1ab3df511d53df05,0xa6ba5651b520e525,0x25cdf1db2e52f7df,0xb1e510a1dfa3fcdf,0xdb0e52e155db0e5d,0x3e10e50e15515511,0x550e1e53df6b11e5,0xdf2821b4b24b1211,0xb1245cdf262523f7,0x165562e151514b14,0xdf12116511f53df8,0x122f1216fcdf1d5c,0xcdfd49df10f6df0e,0xa9df4f7df125df65,0x175cdf11c58df55d,0xe198cdf7e14fcdf,0xe1db0e150e1116df,0xdf9e1785df685df6,0xe153e1eb5df5555c,0x36cdf21b4b24b120,0xf2d58df2525f7df2,0x13a1df2afcdf46cd,0x6cdf2e151514b14b,0xdf56cdf1fb5df551,0xdf3230e617511363,0xf36552e3db32328c,0xf4a1df3bfcdf96cd,0xfdb4bdb15db3b88d,0xdf315495dfdb395d,0xdf2e5885df6b5a3c,0xbdb61e5cf1df555c,0x1dbdb36acdfdb13d,0x36b3db60e5a6cdf5,0x12117f6df156566b,0xdf121efcdf148cdf,0xe58df38b2e311b25,0xfe1cfcdf107cdf11,0xdb0e150e1a63df0a,0xcdf10c5df38b30e1,0x2979df220e06e117,0x8df9f7df4818df42,0xdf2ffcdf42424281,0x85df00f3cdf347a1,0xb141b01084cdf44c,0xdf465cdf4934df46,0x3030303030e24df1,0xacdf013db05350db,0x78cdf6b10c93df39,0x4a4df6b]) b3Q b4h b4j rfl (by decide+kernel)
def b5c:=[c9::d3::a07,c9::b0j,b1W,a4z,b1l,b1h,b1N,a7e,a7f,a42,a5t,b1H,a56,b13,a4A]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6z:LevelN true b3P 7 b5c:=levelStep_fast (nl:=3277) (nx:=b4l) (decHints b3R 844 [0xf1216f7dfa6ba161,0x4df12120ddf1f8cd,0x16cf3df55db611c0,0xfce1d34df0e14bee,0x954df1facdf119cd,0x5a8cdf5611a54df1,0x42e151e1db3e1db6,0x42252242425827df,0x1df230ddf425db45,0x44554554554554aa,0xf2e54545141b4145,0xf55454f6cdf52c5d,0x863df09cdf8bcc5d,0xc3df55412e50e28b,0x7df00e49df0e0145,0x9df525f58df2e58f,0x8df5178df52050bb,0xdf40ddf29cdf8b37,0x7e500558b53f371,0xe5a6cdf2e515501,0xdf0bcdf08b5db050,0x8cdf1e50173df963,0xb10ec3df55012e5a,0x29f7df268cdf20e1,0x260ddf1acdf2db25,0x1514b4b14b4b122f,0x7acdf1db55db2e15,0x37df41db511a63df,0xcdf4a79df2f47dfd,0xf2918df4525df2ff,0x504df230ddf4fa9d,0x8fa5f22122068df4,0xf104cdfb3cdf2e14,0x125cdf1e85dfa85d,0xdf1175cdf11a34df,0x11b411d5cdf41ef1,0xd44df29cdf96cdf1,0x2acdf07cdf11c5df,0x57cdf1e63dfb63df,0xf71f49acdf447cdf,0xf3acdf1be5dfce5d,0x8cdfdbc8cdf1bb3d,0x7e4dfdb454d8cdfe,0xe00e28e4df9e4df5,0xf6bbf7df00f49df0,0xacdf16bdf3df09cd,0xea1df471df70ddf2,0xf209acdf023e9df1,0xdfd3cdf3a8df4a8d,0xdf16b1f85df0024c,0x66cdf76cdf2e1b34,0xbcdf06b1150f010,0xf117cdf10e44df6b,0xf0e1010f63dfc63d,0xdb050db6b16b8acd,0x3dfa63dfc63df56b,0xdf059df5347df5f6,0x1e5cf7df225df78c,0xdf38f90ddf3acdf1,0xea8df520e5251fa1,0x1511511515155155,0xacdf11e511551155,0x2e567cdf51d63df8,0xdb52e155151bf5df,0x14bef7df88159df5,0xf16556a38df4b14b,0x4b114b1671df7bcd,0x3df812b658bcdf56,0x59df1653e1515137,0xb14b6556ff7df882,0xfebcdf1668df4b14,0x2b653ccdf561771d,0x151473df814b114b,0x10dcdf102e165151,0x8df00659df476df0,0x71dfdccdf1877850,0x70810101012e01c,0x73df873df0bccdf1,0x1b06fcdf10177107,0x101001b08fcdf001,0x7dcdf11b09fcdf10,0xdcdf16776f06df00,0x3df0107061a81dfc,0xe12dcdf2e1671097,0xe13dcdf0e1e55df0,0x14dcdf08e1224df0,0x8dcdf1e11b31f00e,0xdcdf8e176e19dcdf,0xb3bddcdf110111bc,0xf1a73df1e13c5df3,0xdf1e1ee5df44edcd,0xe4df3b440ecdffdc,0x16161616091df11a,0x2e12d3df6b0ddf16,0xcdf2b62beecdf2b6,0xb73df8189d3df83e,0xb1404df2b62b2b61,0x41891dfaecdf1162,0x414414474740b40b,0xf74c5df2e71e4747,0xf7c73df3e7444ecd,0xf65e7fe5df445ecd,0x1477411e76448ecd,0x7146442baecdf2b4,0xf11fcdf0fcdf3bf7,0x13fcdf1195df095d,0xdf114fcdf11c34df,0xf16fcdf7fcdf1ff1,0xf40ddfbfcdf11b31,0xfcfcdf15c5dff44d,0xf1e73dfd73df70dd,0xf5df81f80ddfdfcd,0xddf1cb3df90ddf10,0xfd6fa0ddf10ddf00,0xf22fa5fce4dfbe4d,72]) b3Q b4h b4j rfl (by decide+kernel)
def b4D:L LN:=((b49++b5a)++(b5b++b5c))
theorem b7k:LevelN true b3P 7 b4D:=LevelN_append (LevelN_append b6w b6x) (LevelN_append b6y b6z)
def b7D:=toC16 b4D
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7p:783=b4D.length:=by decide+kernel
def b4E:=[e3::a4x,b2Z,b08,b2c,b2Q,b2f,b16,b11,b1i,b1v,b1U,b2O,b2R,b2P,b3O,b1D,b1F,a4B,b0R,b1r,b06,b1S,b0Q,b1z,b1m,b09,b1t,b1R,b03,b05,b01,b0V,b1B,b17,b04,b1b,b07,b0P,b0X,b0T,b0S,a4z]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7l:LevelN true b3P 8 b4E:=levelStep_fast (nl:=783) (nx:=b7D) (decHints b3R 3205 [0x60df1b2162df61f2,0xdf4b2033df4bfd9,0xfed2492df1b34f76,0x2df2d11f2eb2df86,0xf26e2df96f2b28b,0x4db6f54f2b270df4,0x80dfd6fc6fa60df2,0xf14f246fc2fe3f21,0xa1f71f219f51f2e2,0xb6f54f61f2d2fbd2,0x70df66f04ff3f56f,0x36fc0f24f41fb0f0,0xdfb2fd3f91fcda2f,0x6f450df92f81fb60,0xa6f29f60f26f39f7,0x72df11b031f82f,0x1b01b1b0a62df11b,0x7b2df01b0fb2df0,0xb12b11b07e2df11b,0x59f1b0169f104b1,0x74f1664f07f649f0,0xf10f6f0e01b01d3f,0xf1b11b11b011b0c1,0x380df010e6f06b1,0xda0dfed72f1617f1,0x62dfd4f10f50f5cf,0xac0dff4f1b280df9,0xff0f4ba0f133df4b,0xf13fe1f392df1be4,0xc0dfe7f2b84f0b2d,0x20f8d923df8e2df8,0x35f2e2df2bd7fc7f,0xf8a0df223df7c0df,0x4f67f03f57f70f05,0x15fc4fb9f37ff1fb,0xdf2c0dfd9f77ff2f,0xf87fe0fc9f26f6c0,0xdff7f97fa9f94fb7,0xdf3c0dfa7fa4f490,0xc0df08f30fd0f380,0xfe1f47fd1f590df9,0xfc90df7c0df35f13,0xdf5c0dfe9f99f89,0x6272df2b2b627f29,0x4b64b61b64cf2b2b,0x2b60c2df2b2b61b6,0x23df1e2b66b2df2b,0xd0df8d0df5d0df65,0x5f884d0df2d0df60,0x82f6d0df762b2b64,0x67d0df2e6f9f6867,0x67290df8762b2b67,0xb22b2b2fc0df2e2b,0xb2233df4b3f0df51,0xdf2e82df1b1af54,0xcd0df26cfce0df1e,0xdf3af5aa2dfbe0df,0x2803df72e0df2af2,0x4f0df523f2df740f,0x2de0df26e0df80f2,0xe0df2b3af52b20af,0x7bd25f0df23f22b8,0x572e54e0df59e0df,0x1f0df72b552b564f,0xdf52b52af2b7f2f,0xb1b0372df1b1b03e,0xf01b01b1b0852df1,0xb1b9a2df01b02c2d,0x1b0903df1b1b04b1,0xbbf0df1b0fe2df1b,0x8f0df009f0df1b01,0x736faf0df76556,0x2b2e1b001b0cf0df,0x5061b1b0df0df1b0,0xdf556560490df070,0x8fd0df5472df81e0,0xb54b54b51b5752df,0x503dfb01df50e2b1,0xf720f5a03df74af5,0x5d01df5601dfbe2d,0xf88701df401df5af,0x2fa01df72b552b6a,0x6f572e585801df79,0xf2bb01df52b2b5e,0xf590dfc01df872b9,0xf2e0df152b52b7d1,0xf0e0df1672dfc11d,0x14b11b1652dfb11d,0xdff11df4af11b14b,0xa2df65fdd0df14c2,0xf2b2b1523dfaaf58,0xdf511df133f1811d,0x11df7af75f02f611,0x12b3e0df558af2b7,0xf1d11df131f221df,0x21df52b2e1515101,0x27f12f1411df2b54,0xc0df2b2baaf52b11,0xdf01b22cf631df2f,0x31df04b262f4b641,0xdf541df0a82df1b8,0xcd0df29cf82b27d2,0x41df041df95f22b8,0xf11f2823dfb03df4,0xdfcc2dfb31dfc31d,0x2741df931df2bc2,0x41df0631df2131df,0xf2431dfbaf231df5,0x1df2141df282d31d,0xf0028f00731df053,0x1df0241df080e31d,0x37f0a31df080803,0xf1b1b07af8341df8,0xb0e42df1b1b0772d,0x2df1b1b04b1b01b1,0xdf1b1b02b1b1b0ae,0x1b07c2df1b1b0c03,0x1dfcaf1b01b651df,0x1df6d41df28f0005,0x1df151df64e0df35,0x1b01b0e41dfb0f45,0x751df1b0b41df1b0,0x1df1b01b1b01b1b0,0x94f0251df0806c4,0xf2b2b001f6551df6,0xb0c42df2b2b0872d,0x3df2b01b04b04b01,0x3df2b2b02b2b650,0xf0bf03c2df2b2b0d,0x1dfeaf0d51dfa61d,0xb861df2b643f0026,0x50df661dffaf2b62,0x961df62e0161df4,0x6e51df0761df02b6,0x61df2b90f2b2b02b,0xdf2b62b2b6047f05,0x71df371df95f0411,0xf18f0843dfa72dfb,0xdf942df271df171d,0xdf4b971df01b0a42,0xdf1b471df04b0433,0x72b0223df1bf0782,0xf12b7dd0df0ce2df,0x1a71df100b2df38,0x61df00071dfe61df,0x160f771df18778f,0x8f1070810101012e,0x99f89fc90df1bf03,0xcf4b4b11b1b21771,0x4b4b25c2df4b4b2b,0xb2de2df54b2892df,0x4b2e03df14b22b54,0xdf1b4b11b2992df1,0x81df2781df21b381,0xf881df2581df2524,0xb11b11b1e3f2a81d,0xdf55681df2e11b11,0xf51157f981df1d51,0xb1c72df04b110d0d,0xb1b04b4b0c22df04,0x2b04b1ee2df04b11,0x2df04b1f03df04b1,0x1dff81df014b1079,0x55391df091df0029,0x141f591df1191df,0x10b41df1b04b01b,0x491df1f6f04b101,0xb11f9f510a9f0105,0x2df4b4b1d72df4b4,0xc2df4b4b14b4b1b2,0x10e1b982df4b4b16,0xb52f14b1013df14b,0x84bf891df1b14b11,0x2fb91df165563bf8,0xb4b11b1b11b11b1a,0x5c91df561e12b1b1,0x4b116511a4f812b6,0x22df4b4b1f72df4b,0x8c2df4b4b14b4b1a,0xdf54b1882df4b4b1,0xb10e1b12b54b10f2,0xdf0a1dfd91df1b14,0x1dfe91df031df3a1,0xf4a1df1f91df551a,0x1c41df1b4b11b1b2,0xf1b14b11b111b11b,0xf1e51df552a1dfb1,0x4b1b1b17511d0f5b,0xb09c2df01b01b1b0,0xf2df1b1b0b72df01,0x3df1b1b02b1b1b01,0xb1b0e72df1b1b011,0xf1bdc1df1bcb1df1,0xf653f0048f1b381d,0x1df3b1df680f9b1d,0xdf01b0ea1dfc2fab,0xb1b0f81df01b01c1,0x891df1b1b05c1df1,0xf1b1b0ac1df1b1b0,0x8b1df05af06d91d,0x511df6bb1df6003f,0xf1bbcfdc1dfcb1df,0x3c1df1b5b1df1b58,0xdf1b8bf1b6b1df1b,0x131df6bf1b1df7b1,0xdf4c1df2b1df22f,0xf9c1df4b1dfa5f6e,0xc1dfdb1dffa1df46,0xdfeb1dfeaf401df6,0x2c1dfe61df67fbc1,0xf611df2d0dfcc1df,0xdf7d2df6f1df8e1d,0xb2bf4b4e1df1baa1,0xf2cfc5fb5f1b68f4,0x2f2dfbe1df2b4d1d,0xbfd1dffd0dfed0df,0xf1df6d1df5d1df2,0xe1df10f16f213df,0xf5e1df9d1df972df,0xf22f53f481df5f1d,0xf6f1df8e1dfc5fb5,0xf9bf431dfbaf231d,0xfed1df7d1df0af63,0xf19f51f7f1df1f1d,0xdf9e1df1e1df8d1d,0x32f2e1df091dfd41,0x1df3e1df3bf8f0df,0xf6e1dfe91df49f2f,0xf7e1df43f6afee1d,0xe1dff61dfb9f3f1d,0x2b2b711df45fabfa,0xb64b64b61b6af2df,0xdf2b2b693f2b2b61,0x3df2b2b62b2b6d42,0x1df6572df2b2b631,0xa5f6581df402dfff,0xe2b67d1df88df1df,0x2dfef1df2b8e0df1,0x1df686cf1dfd2f10,0xf91df6202df2e619,0x2df2b62b302df2b6,0xd5f2b62b6877f800,0xb14b14b11b14d73f,0x17cf112df6d1df11,0x2b1b42dfa02df18f,0x12b70e0df14f2df7,0x8f1802df162df42f,0x2dffa1dfea1df17,0x8d1df531df212df9,0x42f1cf1df77b02df,0xf04ff3f56f73fd5f,0xe02df1e41df1d02d,0x61df77f02df2e171,0xfc9f512df012df11,0xb1b04b1b217711e0,0x1b2ec2df01b27bf1,0x5f2df1b1b2322df0,0x13df1b1b22b1b1b2,0x2df1b422df1b1b24,0x1df2021b01b21b92,0x722df262622df29d,0xb01b01b2e0802df2,0x22df0601df061b01,0xf6822df608a0df05,0x2f31df631df2811d,0x33df4b542dfebf1b,0x1b2d1df1d1df4b27,0xfe1dfc5fb5f3d1df,0x2df342df932df2b2,0x2df1e0df2a23df6f,0xcbf288f2bf12dfe1,0x2dfed2513dfe32df,0x642dffbf2222df12,0xdf632df1b1df48f2,0x5f631df2742df442,0xdf1df2a32df2c5fb,0xf14f2842dff32df2,0x32dfdbfe22df902d,0xdf291df051dfcaf7,0x4bf9f0dfb32df032,0x1df59f042df132df,0xf701dfc32df0cf0a,0x4f142df532df261d,0xdf242df1cf071dfb,0x61b255f2b202f4d0,0xb2b64b2933df4b2b,0xd2df2b2b20d1df1,0x22b2b6af1df2b2b2,0xdf2b2b2613df2b2b,0x62552df052df2d12,0x2df2b9bf2822b1df,0x252df22b62b22b45,0xe6391df686b02df2,0xb2b61a1df6352df2,0xb2b68c4f8152df62,0xb244f61f28af2b62,0xb2b33df4b562df11,0xf2fc1df1bec1df14,0x95f24d2dff52dfcb,0xdf72b29f1df8f1df,0x42f12b72e0df29f2,0x1df2662df12312df,0xdf2062df24b1df3b,0x262dfef1df272ed1,0x42f161f23cf462df,0x1d52df1151df198f,0xf1faf77e52df2e17,0xb1b017711d9f362d,0x1b0e81df1bc92df1,0x2df1b01b482df1b0,0xe1df731df00dbfe2,0x98f69e0df182df61,0x1b0d02df66f282df,0xf2df0e1b04b1b01b,0x1df2b0e1b0c23dfd,0xb1b0e13df1b1b08a,0xb0582df1b09a1df1,0x2df1b01b01b01b01,0xf0801df061b1b068,0x6382df6087f0082d,0xbd92df1b1b0d11df,0x82df1b01b0d81df1,0x1df00032df1b01bd,0xc82dfd52df65562e,0x1b01b1b0e02df24f,0xb791df01b0bd2df0,0x1b0b3f1b1b04b1b1,0x2b1b1b1e07a1df1b,0xf05061b01b00e1b0,0x1b05656097f0b82d,0x1b943df1bf92df1b,0x1b0c81df1bb81df,0x132df1b01092df1,0xf82df167763e1df0,0xd2df01b01b1b01cd,0xf1b1b0691df01b0d,0x4b1b12b1b1b0ff2d,0x1101001b0192df00,0x7061b11b0292df1b,0x2df1b16710a7f010,0x1bcb1df1b4b11b92,0xa2dffbf0e1bdc1df,0x52df5e1df931df1,0x3df2a2df1ff1df55,0x4b4b11d6fa60dfa4,0x51df1b4b1482df1b,0x1b4b1d82df1b4b16,0xb1092df14b1bf0df,0xfa92df0e4b169f14,0x51dfdaf0e4b1b92d,0xff0df54b12b54b1a,0xdf14b1e92df14b1,0x10bf550a2df4b1f8,0x5d0df51105f3a2df,0x81dfc33df0a2df61,0xb8cf2b2b6db1df66,0xdf880cf2b6a41df2,0xdfe52df62b2b66e1,0x1b6f02dfb60df5a2,0x1df2b1b6dcf2b4b6,0x2e6491df6864b685,0xf2b2b2a1df66a2df,0xdf2b2b62b2b6901d,0xf2b181df2b2b6123,0xf883f2b60e2b7a2d,0xf1522df2b62b6830,0x1eb1df8b1df1d33d,0x1df3d2dfea2dfcbf,0x2df6d1df1941df84,0xe1dfa31dffa2df53,0x8f1002df77152df7,0x1012df176f3b2dfc,0x82df4b11b14b11b,0xe171b82df1251df1,0xdf72b125f13fe1f2,0xdf38f12b74af1403,0x2df561df7783f671,0xfe1f5b2df4b2df2b,0x1a2df0177138f113,0xdf6bf0781dfe33df,0xdf0742df442df632,0x1df6f1df8e1df541,0x2df86f1dffe1df8e,0x2df062df8de0df5d,0x1b2e0212dfe2f8d,0x806d2df04b01b04b,0x1df03a1df09d2df0,0xfa2df0808541dff3,0x1df8acf02b80f1f0,0x2d2df1d2df2b001,0xdc0dfcc0df423df,0xb1075f8ad2df818f,0xf00732df1c1df014,0xb4b04b0e5f4b9e1d,0xed2df18558bf1df4,0xb0582df1b01070df,0xdf04b104b4b04b01,0x4b101192df01cf0,0xb50b7f0105081b1b,0xdf14b0111df54b02,0x14b0ec0df14b0cd2,0xf2c1df61e8f16185,0xdf2b2b1ae1df881c,0xf0df2bb43df2b8f2,0xe2b62b17f0df2b6,0x16129ffd2df162af,0x1743df2b4b11b116,0x16164b1ef0df2b1b,0xd8f2b303df2b2b3e,0xb1f01df2be01df2b,0x812b62b0e2df2b62,0xb9af2b12b2b61e9f,0xdf2b12b61e2df2b2,0xf9b1df5043df5622,0xdf5d2dfa32df4c1d,0x52b452df2b63fd31,0x3dfbf2df72e2b3af,0xf5182df7a1f71fc4,0x51b54b51b3e5351d,0xb5c3f52b507f574b,0xca2dfba2df861df2,0xfb61dffd0df5acf5,0xf5715fcf2df7c61d,0x5a3f752b52b3af55,0xe0df59d0df7623df,0xdf5c1df1b14b11b0,0x32fe31df6d2dfb32,0xb14b1952df4b6556,0x1c0f003df1bbf4b4,0xb1b1751df1b4b11b,0x14b4b14b11b1b2b1,0x5d23df561c1f14b1,0x4b1da2df4b961df6,0x103df1d61df4b4b1,0x2df116510e1b1f7f,0x504b1ad0df14b1ef,0x32df6c1df05143df,0xb5c3f52bee1df00c,0xb52dfa52df302df2,0xf602dfcd0df0acf0,0xe0781f603df7702d,0xb0c91df50d23df52,0x2b50504b01b04b01,0x2b0b01df52b7a2df,0xf08ff23df072b2b0,0xb01df901df509c0d,0x421df52b50e2df2b,0xdf7723df0203df7,0x2df722dfdd0df0bd,0x43dfa43df343df2a,0xab1dfa81df881dfd,0xf842dff32df9c1df,0xdf1f1df141df8d2d,0x3dfbf2df252df7f1,0xf102df5f0df23fc4,0xf54f3cf462df262d,0x312dfd5f73fd5fb6,0x1dfed2df282df73f,0x3dfc82df591df45,0xf82dfb91dfaf0df0,0xb8f4a1df74f813df,0xdf1b06f4b913df1b,0xf603df5a2df4b6a1,0xb2dfc8f661dfa01d,0x6c0df2c0dfa13df3,0xf9b2dfab2df771df,0xdf10fdd423dfb13d,0x3dffd2dfc71dfd71,0xe2df221df6d0dfc1,0x3df4e2df5e2df2b3,0x21df2b21f623dfd1,0x4f921dfa21df85f8,0xf1b14b11bb6f44f5,0xdf9d2df042dfac1d,0xf55352df2f1df241,0x4b191f813df1202d,0x2df4b4b14b1b62df,0xb4b11b1682df1b81,0xf1b11df0df1b4b11,0xf4b4b14b11b1292d,0xff5f1761df556a2d,0x14b1bb2df4b13c0d,0x7d0df51e71df4b4b,0xb21df54b14b12b51,0xdfccf3a2df01b1b1,0x142dfbc1df0981,0x1f0dfcf2df83f1df,0xdf39fa13df362df8,0xdf0c62dfd62df512,0x12dfa12df11f0423,0xf5f080103df2e09,0x84b01b04b01b05bf,0x2df0c01df8f23df0,0xf35f5b2df4b2df2b,0xbf671df01bf07c0d,0xf02b812f8323df81,0x35fc21df82b0723d,0xdf5822df7c0df25f,0xdfcc1dfbb1df5543,0xabf341dfad2df242,0x7a6fc13df72b552b,0xf5623df5e62dfa8f,0x82dfb12dfc12df40,0x517f572e5551df53,0x552b4b51b54b51b5,0xdf75c0df323df72b,0xf5723df5cb2dfdb2,0x2b2bf71df081df20,0xaf5aaf52b2b1e2df,0x7bfcb1df0e2baaf9,0xfe33df642dfdc1df,0xdf552df5f1df741d,0x2df402df4f0df043,0xfc6fd43df343df66,0x33df533df78f180d,0xf4bc51dfb51df4b6,0x3df4b001df4b833d,0xdfc33df4b79f4ba3,0x3dfa61dfd01df143,0xe8fa71df70fccfd3,0x33f8d0df543df]) b3Q b7k b7p rfl (by decide+kernel)
def b7E:=toC16 b4E
theorem b7q:42=b4E.length:=rfl
def b7h:=[a4x]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7m:LevelN true b3P 9 b7h:=levelStep_fast (nl:=42) (nx:=b7E) (decHints b3R 42 [0xfbded34f46f450df,0x3f92f10fd2f60f36,0x66f41f31fa0f04fe,0x3fddf3fa2fb0f40f,0xc2f26f06f14fb2fd,0xf61f51f82f8d24f,0xf72f20fcd19f21f5,0x16f11f760df56]) b3Q b7l b7q rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b90:LowN true b3S b3P 10:=lowSearch b3W b7m (by decide+kernel)
def b30:=6049271027749298688
def b35:=[0,1,2,3,4,5]
def b6A:L N3:=[(0,8,9),(1,9,11),(2,16,20),(3,1,9),(4,0,16),(5,0,32)]
theorem b4u:baseOK b30 b35 b6A=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b61:SliceProp true b35 b30 (12297829382473034410,10,[5,4,2,1,3],false):=mkSlice (w:=1) b4u b3W b90 (by decide+kernel)
def b5L:L SliceD:=[(12297829382473034410,10,[5,4,2,1,3],false)]
theorem b6B:∀ s∈b5L,SliceProp true b35 b30 s:=fun s h=>by unfold b5L at h;rcases mc.mp h with rfl|h;exact b61;cases h
def b9R:List (Nat×L N3):=[(0,[])]
def b4v:Tabs:=(b9R.map (mkCut true b5L),[],[[]],[62],[63])
theorem b7Q:TabsP true b35 b30 b4v:=mkTabsP (cutsGood b6B (by decide+kernel)) (by decide+kernel)
def b7O:=[4611686018427387904]
def b7P:=[9223372036854775808]
def b6Y:=toC16 b4v.cuts
def b6Z:=toC16 (b4v.kws.map mkKwM)
theorem b60:DagCfg true b35 b30 b6A b4v 1 1 1 1 1 2 1 1 b7O b7P b6Y b6Z:=mkDagCfg b4u b7Q (by decide+kernel)
def b9T:L LN:=[[0]]
def b6C:=[[c9,d0,b0,c8,b6,0xffffffff00000000]]
theorem b6D:LevelN true b30 10 b6C:=levelStep_fast (nl:=0) (nx:=[]) (decHints b9T 2 [0xcafe0]) b60 (LevelN_nil true b30 9) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9S:LowN true b35 b30 11:=lowSearch b4u b6D (by decide+kernel)
def T_raw:=6049271027749298688
def wit:Circuit:=⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [13, 17]⟩], 18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool, wit.eval (List.ofFn x)=fOf T_raw x:=witOK_sound wit_legal (by decide+kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13:=⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t):13 ≤ t:=by
  by_contra! hlt; exact tooSmall_two_not (T:=T_raw) (Tp:=b30) (V:=13) (p0:=26) (p1:=58) (p2:=62) (p3:=63) (by decide+kernel) (by decide+kernel) b4u (by change LowN true b35 b30 11; exact b9S) h hlt
end PEqualNP.Outside.V_meta_129274__k13

theorem PEqualNP.Outside.V_meta_129274__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6049271027749298688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6049271027749298688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129274__k13.upper, PEqualNP.Outside.V_meta_129274__k13.lower⟩
