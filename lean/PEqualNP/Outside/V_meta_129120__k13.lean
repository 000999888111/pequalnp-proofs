import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129120__k13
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
def w0:=0xffff0000ffff0000
def w1:=0xff00ff00ff00ff00
def w2:=0xf0f0f0f0f0f0f0f0
def w3:=0xcccccccccccccccc
def w4:=0xaaaaaaaaaaaaaaaa
def w5:=0xffffffff00000000
def w6:=0x3333333300000000
def w7:=0x3030303030303030
def w8:=0xf0f0f0f00000000
def w9:=0xfcfcfcfcfcfcfcfc
def w10:=0x2222222222222222
def w11:=0xffffffffcccccccc
def w12:=0xeeeeeeeeeeeeeeee
def w13:=0xfffffffff0f0f0f0
def w14:=0xcfcfcfcfcccccccc
def w15:=0xc0c0c0c0c0c0c0c
def w16:=0x5050505050505050
def w17:=0xf3f3f3f3f0f0f0f0
def w18:=0xffaaffaaffaaffaa
def w19:=0xcccccccc00000000
def w20:=0xffccffccff00ff00
def w21:=0x303030300000000
def w22:=0xa0a0a0a0a0a0a0a0
def w23:=0xfcfcfcfc00000000
def w24:=0xf0f0f0f0c0c0c0c
def w25:=0x3333333330303030
def w26:=0xc0c0c0c0cccccccc
def w27:=0xf000f000f000f0
def w28:=0xc0c0c0c0c0c0c0c0
def w29:=0x5555000055550000
def w30:=0xffffc0c0ffffc0c0
def w31:=0xa0a0a0a0a0a0a0a
def w32:=0xf0f0f0f000000000
def w33:=0xfafafafafafafafa
def w34:=0xf0f0f0f0
def w35:=0x5500550055005500
def w36:=0xaa00aa00aa00aa
def w37:=0xffffaaaaffffaaaa
def w38:=0xa0a0a0a0aaaaaaaa
def w39:=0xcccccccc
def w40:=0xfcfcfcfcf0f0f0f0
def w41:=0xcececececececece
def w42:=0xc0c0c0c0f0f0f0f0
def w43:=0xfcfcfcfc
def w44:=0x33333333cccccccc
def w45:=0x3322332233223322
def w46:=0xffffc0c0fffff0f0
def w47:=0xf0f0f0ff0f0f0f0
def w48:=0xffa0ffa0ffa0ffa0
def w49:=0x3f3f3f3f00000000
def w50:=0xfcfcfcfccccccccc
def w51:=0xf3f3f3f300000000
def w52:=0xafafafafaaaaaaaa
def w53:=0xffff0000fffff0f0
def w54:=0xecececececececec
def w55:=0xfffffffffcfcfcfc
def w56:=0x3c3c3c3c3c3c3c3c
def w57:=0xcfcfcfcf00000000
def w58:=0x2f2f2f2f22222222
def w59:=0xaafaaafaaafaaafa
def w60:=0xf050f050f050f050
def w61:=0xf0f0f0f0fcfcfcfc
def w62:=0xffffa0a0ffffa0a0
def w63:=0x22222222aaaaaaaa
def w64:=0xa2a2a2a2a2a2a2a2
def w65:=0xccccccccc0c0c0c0
def w66:=0xccccccccfcfcfcfc
def w67:=0xffc0ffc0ffc0ffc0
def w68:=0xffffffffc0c0c0c0
def w69:=0xc0c0c0c00000000
def w70:=0x2020202022222222
def w71:=0xaaaaaaaa0a0a0a0a
def w72:=0xccccccccf0f0f0f0
def w73:=0xf0a0f0a0f0a0f0a0
def w74:=0xff00ff00fff0fff0
def w75:=0xff50ff50ff50ff50
def w76:=0x2a2a2a2a2a2a2a2a
def w77:=0x8888888888888888
def w78:=0x2323232322222222
def w79:=0xa8a8a8a8aaaaaaaa
def w80:=0xaa00aa00aa00aa00
def w81:=0xf0f0f0f0cccccccc
def w82:=0x50005000500050
def w83:=0xf0f0f0f0c0c0c0c0
def w84:=0xff0cff0cff00ff00
def w85:=0x4444444444444444
def w86:=0xaa0aaa0aaa0aaa0a
def w87:=0xececececeeeeeeee
def w88:=0x3030303fcfcfcfc
def w89:=0x2a2a2a2a0a0a0a0a
def w90:=0x50f050f050f050f0
def w91:=0xaeaeaeaeaeaeaeae
def w92:=0xd0d0d0d0d0d0d0d0
def w93:=0xffffffff0c0c0c0c
def w94:=0xff0f0000ff0f0000
def w95:=0xfff0fff0fff0fff0
def w96:=0xff000000ff0000
def w97:=0xccdcccdcccdcccdc
def w98:=0xff000000ff000000
def w99:=0xffffffff30303030
def w100:=0xa0a0a0a0a2a2a2a2
def w101:=0xe0e0e0e0eeeeeeee
def w102:=0xffffffff22222222
def w103:=0x3030303000000000
def w104:=0x30303030f0f0f0f0
def w105:=0x3232323232323232
def w106:=0xaaffaaaaaaffaaaa
def w107:=0xbabababababababa
def w108:=0xc0d0c0d0c0d0c0d0
def w109:=0xdddddddd00000000
def w110:=0xf000f000f000f000
def w111:=0xff550000ff550000
def w112:=0xffc0ffc0fff0fff0
def w113:=0x3020302030203020
def w114:=0xaaaaaaaa
def w115:=0x3f3f00000000
def w116:=0xc0c0c0ccccccccc
def w117:=0xaaaaaaaa00000000
def w118:=0xf5f5f5f500000000
def w119:=0xff0aff0aff0aff0a
def w120:=0xffff00f0ffff00f0
def w121:=0xffffff00ffffff00
def w122:=0x30003000300030
def w123:=0x1010101010101010
def w124:=0x2020202020202020
def w125:=0x3320332033203320
def w126:=0xaaaaaaaa22222222
def w127:=0xc4c4c4c4c4c4c4c4
def w128:=0xeeeeeeeecececece
def w129:=0xf2f2f2f2f2f2f2f2
def w130:=0xffffffff0a0a0a0a
def w131:=0x1030103010301030
def w132:=0x4c4c4c4c4c4c4c4c
def w133:=0x7070707070707070
def w134:=0xababababaaaaaaaa
def w135:=0xc3c3c3c3c0c0c0c0
def w136:=0xc3c3c3c3f0f0f0f0
def w137:=0xdcdcdcdcdcdcdcdc
def w138:=0xe0e0e0e0e0e0e0e0
def w139:=0xff000000ff00
def w140:=0xa000a000a000a0
def w141:=0xf0f0f0f02020202
def w142:=0x2a2a2a2a22222222
def w143:=0x3330333033303330
def w144:=0x3f3f3f3f3c3c3c3c
def w145:=0x5550555055505550
def w146:=0x55f500f055f500f0
def w147:=0x5f5f00005f5f0000
def w148:=0x8a8a8a8a8a8a8a8a
def w149:=0xc3c3c3c3cccccccc
def w150:=0xcc88cc88cc88cc88
def w151:=0xcccccccc0c0c0c0c
def w152:=0xcfcfcfcfc0c0c0c0
def w153:=0xffccffccffc0ffc0
def w154:=0x3f3f3f3f30303030
def w155:=0xeaeaeaeaeaeaeaea
def w156:=0xf3f3f3f3c0c0c0c0
def w157:=0xfaaafaaafaaafaaa
def w158:=0xaaaa0000aaaa
def w159:=0xc0c0c0cf0f0f0f0
def w160:=0x2e2e2e2e2e2e2e2e
def w161:=0x2f2f2f2f00000000
def w162:=0x3131313100000000
def w163:=0x3b3b3b3b0a0a0a0a
def w164:=0x3f3f3f3f0c0c0c0c
def w165:=0x55ff000055ff0000
def w166:=0xa8a8a8a8a8a8a8a8
def w167:=0xaaaaaaaa02020202
def w168:=0xececececa0a0a0a0
def w169:=0xeeceeeceeeceeece
def w170:=0xeeeeeeeeaaaaaaaa
def w171:=0xf0f0f0f030303030
def w172:=0xff30ff30ff30ff30
def w173:=0xffafaaaaffafaaaa
def w174:=0xffccffccfff0fff0
def w175:=0xffffccccffffcccc
def w176:=0x3f0000003f00
def w177:=0xfa00fa00fa00fa
def w178:=0xc0c0c0cfcfcfcfc
def w179:=0xf0a0f0a0f0a0f0a
def w180:=0xf0f0f0fcccccccc
def w181:=0x30303030cccccccc
def w182:=0x33333333f0f0f0f0
def w183:=0x55aa55aa55aa55aa
def w184:=0xa0a0f0f0a0a0f0f0
def w185:=0xa0f0a0f0a0f0a0f0
def w186:=0xcfcfcfcffcfcfcfc
def w187:=0xeecceecceecceecc
def w188:=0xefefefefeeeeeeee
def w189:=0xf0f0f000f0f0f000
def w190:=0xf8f8f8f8f8f8f8f8
def w191:=0xffaaaaaaffaaaaaa
def w192:=0xffffffffa0a0a0a0
def w193:=0xffffffffffffc0c0
def w194:=0xeeee0000eeee
def w195:=0xffcc0000ff00
def w196:=0x202020202020202
def w197:=0x30303030c0c0c0c
def w198:=0x303030330303030
def w199:=0x3030303cccccccc
def w200:=0x3030303f0f0f0f0
def w201:=0xc0c0c0c0e0e0e0e
def w202:=0x2222222200000000
def w203:=0x222222220a0a0a0a
def w204:=0x222222222a2a2a2a
def w205:=0x3000300030003000
def w206:=0x5510551055105510
def w207:=0x5f005f005f005f00
def w208:=0x5f5f5f5f00000000
def w209:=0x7530753075307530
def w210:=0x88888888aaaaaaaa
def w211:=0xaaaaaaaafafafafa
def w212:=0xaf00af00af00af00
def w213:=0xc0c0c0c0fcfcfcfc
def w214:=0xcececece00000000
def w215:=0xcf00cf00cf00cf00
def w216:=0xefefefefaaaaaaaa
def w217:=0xf3f3f3f3fcfcfcfc
def w218:=0xfcfcfcfc0c0c0c0c
def w219:=0xfcfcfcfc30303030
def w220:=0xff0faa0aff0faa0a
def w221:=0xff22ff22ff22ff22
def w222:=0xffaf0000ffaf0000
def w223:=0xffff00aaffff00aa
def w224:=0xffff8888ffff8888
def w225:=0xffffaa00ffffaa00
def w226:=0xffffffc0ffffffc0
def w227:=0xffffffff02020202
def w228:=0xf0f00000f0f0
def w229:=0xf500f000f500f0
def w230:=0xa0a0a0a00000000
def w231:=0xaaa0aaa0aaa0aaa
def w232:=0x3333333302020202
def w233:=0x5454545454545454
def w234:=0x5a5a5a5a5a5a5a5a
def w235:=0x7777777700000000
def w236:=0xa0a0a0a00a0a0a0a
def w237:=0xa2a2a2a2aaaaaaaa
def w238:=0xaa00aaaaaa00aaaa
def w239:=0xaaaa0000aaaa0000
def w240:=0xafafafafaeaeaeae
def w241:=0xcccccccceeeeeeee
def w242:=0xdfdf0000dfdf0000
def w243:=0xeafaeafaeafaeafa
def w244:=0xecececec00000000
def w245:=0xf0faf0faf0faf0fa
def w246:=0xf3f3f3f3cccccccc
def w247:=0xf5f5f5f5c4c4c4c4
def w248:=0xfcfcfcfcc0c0c0c0
def w249:=0xfdfdfdfd00000000
def w250:=0xfdfdfdfdcccccccc
def w251:=0xfdfdfdfdf0f0f0f0
def w252:=0xffd0ffd0ffd0ffd0
def w253:=0xffffcc88ffffcc88
def w254:=0xffffffff88888888
def w255:=0xffffffffcececece
def w256:=0xcececece
def w257:=0xc0c0c0cc0c0c0c0
def w258:=0xd0d0d0d00000000
def w259:=0x1313131300000000
def w260:=0x20202020aaaaaaaa
def w261:=0x2c2c2c2c22222222
def w262:=0x2e2e2e2e0e0e0e0e
def w263:=0x3030000030300000
def w264:=0x30303030fcfcfcfc
def w265:=0x3070307030703070
def w266:=0x3222322232223222
def w267:=0x5000500050005000
def w268:=0x50ff000050ff0000
def w269:=0x5555005055550050
def w270:=0x55ff00aa55ff00aa
def w271:=0xaaa0aaa0aaa0aaa0
def w272:=0xaaaaaaaaeeeeeeee
def w273:=0xaaaaaaaafefefefe
def w274:=0xacacacacacacacac
def w275:=0xc0c0c0c00c0c0c0c
def w276:=0xcceecceecceeccee
def w277:=0xcececece0a0a0a0a
def w278:=0xcf8acf8acf8acf8a
def w279:=0xcfcfcfcff0f0f0f0
def w280:=0xeaeaeaeafafafafa
def w281:=0xeeeeeeee0e0e0e0e
def w282:=0xeeeeeeeecccccccc
def w283:=0xf000f0f0f000f0f0
def w284:=0xf0f05050f0f05050
def w285:=0xffcf0000ffcf0000
def w286:=0xfffafffafffafffa
def w287:=0xffff0050ffff0050
def w288:=0xffff2020ffff2020
def w289:=0xffffececffffecec
def w290:=0x3c3c3c3c
def w291:=0xecececec
def w292:=0x303000003030
def w293:=0x3c3c00003c3c
def w294:=0x3f3f00000c0c
def w295:=0x505000005050
def w296:=0xcccc00000c0c
def w297:=0x22002200220022
def w298:=0xaaaaaa00aaaaaa
def w299:=0xaf00aa00af00aa
def w300:=0xee00ee00ee00ee
def w301:=0xf0f0f000f0f0f0
def w302:=0xc0c0c0caeaeaeae
def w303:=0xe0e0e0e0c0c0c0c
def w304:=0xe0e0e0e0e0e0e0e
def w305:=0xfaa0faa0faa0faa
def w306:=0x1122112211221122
def w307:=0x1131003011310030
def w308:=0x20202020eeeeeeee
def w309:=0x2020303020203030
def w310:=0x22222222eeeeeeee
def w311:=0x22222222f2f2f2f2
def w312:=0x2c2c2c2c2c2c2c2c
def w313:=0x2e2e2e2e00000000
def w314:=0x2f2f2f2f0c0c0c0c
def w315:=0x2f2f2f2f2e2e2e2e
def w316:=0x30303030c0c0c0c0
def w317:=0x3032303230323032
def w318:=0x3131303031313030
def w319:=0x3322222233222222
def w320:=0x3323222233232222
def w321:=0x333333330a0a0a0a
def w322:=0x3b3b3b3b00000000
def w323:=0x3c3c3c3c00000000
def w324:=0x3f003f000f000f00
def w325:=0x3f2f00003f2f0000
def w326:=0x5000505050005050
def w327:=0x5050000050500000
def w328:=0x5050f0f05050f0f0
def w329:=0x50f0505050f05050
def w330:=0x50fa50fa50fa50fa
def w331:=0x50ff505050ff5050
def w332:=0x5444544454445444
def w333:=0x5555550055555500
def w334:=0x5f0a5f0a5f0a5f0a
def w335:=0x5f5f0a0a5f5f0a0a
def w336:=0x6666666666666666
def w337:=0x7722772277227722
def w338:=0x8a8aaaaa8a8aaaaa
def w339:=0x8aaa8aaa8aaa8aaa
def w340:=0x8f8f8f8f00000000
def w341:=0x8f8f8f8f88888888
def w342:=0xa0a0a0a0ecececec
def w343:=0xa3a3a3a3a2a2a2a2
def w344:=0xaa8aaa8aaa8aaa8a
def w345:=0xaaaaaa00aaaaaa00
def w346:=0xaabaaabaaabaaaba
def w347:=0xacacacacaeaeaeae
def w348:=0xaeaeaeaeeeeeeeee
def w349:=0xafaf0000afaf0000
def w350:=0xafafafaffafafafa
def w351:=0xb0b0b0b0b0b0b0b0
def w352:=0xb3b3b3b300000000
def w353:=0xb3b3b3b3a0a0a0a0
def w354:=0xbaaabaaabaaabaaa
def w355:=0xbabaaaaababaaaaa
def w356:=0xc0c0c0c030303030
def w357:=0xc3c3c3c300000000
def w358:=0xcccccccc22222222
def w359:=0xcccceeeecccceeee
def w360:=0xccfcccfcccfcccfc
def w361:=0xdd00dd00dd00dd00
def w362:=0xddddddddd0d0d0d0
def w363:=0xeaeaeaeaeeeeeeee
def w364:=0xececececcececece
def w365:=0xeeeeeeee22222222
def w366:=0xeeeeeeeefefefefe
def w367:=0xf0505050f0505050
def w368:=0xf3f3f3f3d0d0d0d0
def w369:=0xf5f5f0f0f5f5f0f0
def w370:=0xfa50fa50fa50fa50
def w371:=0xfaaafafafaaafafa
def w372:=0xfcccfcccfcccfccc
def w373:=0xfcfcfcfc20202020
def w374:=0xfcfcfcfc54545454
def w375:=0xfcfcfcfcfefefefe
def w376:=0xfefefefefefefefe
def w377:=0xff10ff10ff10ff10
def w378:=0xffccffccffccffcc
def w379:=0xffffa0f0ffffa0f0
def w380:=0xffffc0c0ffff3030
def w381:=0xffffccccfffffcfc
def w382:=0xffffeeeeffffeeee
def w383:=0xfffff0f0fffff0f0
def w384:=0xffffffa0ffffffa0
def w385:=0xffffffccffffff00
def w386:=0xffffffff3c3c3c3c
def w387:=0xffffffffa8a8a8a8
def w388:=0xffffffffd0d0d0d0
def w389:=0xffffffffecececec
def w390:=0xc0c0c0c
def w391:=0x2e2e2e2e
def w392:=0x30303030
def w393:=0xc0c0c0c0
def w394:=0xaa000000aa
def w395:=0x3f0000000f00
def w396:=0x4c4c00004c4c
def w397:=0x5f0000005f00
def w398:=0x5f5000005f50
def w399:=0xccee0000ccee
def w400:=0xeecc0000eecc
def w401:=0xffaa0000ffaa
def w402:=0xffcc0000fff0
def w403:=0xffec0000ff00
def w404:=0xffec0000ffa0
def w405:=0xffff0000cece
def w406:=0x10001000100010
def w407:=0x20002000200020
def w408:=0x30303000303030
def w409:=0x50505000505050
def w410:=0xcc00cc00cc00cc
def w411:=0xff00aa00ff00aa
def w412:=0xff00ff00ce00ce
def w413:=0x20202020a0a0a0a
def w414:=0x302030203020302
def w415:=0x707070700000000
def w416:=0x80808080a0a0a0a
def w417:=0xa0a0a0a02020202
def w418:=0xa0a0a0a08080808
def w419:=0xa0a0a0acececece
def w420:=0xa2a0a2a0aaa0aaa
def w421:=0xc0c0c0c3c3c3c3c
def w422:=0xe0e0e0e02020202
def w423:=0xf000f000f000f00
def w424:=0xf0c0f0c0f000f00
def w425:=0xf0f00000f0f0000
def w426:=0xf0f0f0f08080808
def w427:=0xf0f0f0ffcfcfcfc
def w428:=0xf5a0f5a0f5a0f5a
def w429:=0x1010303010103030
def w430:=0x1032103210321032
def w431:=0x1110111011101110
def w432:=0x1133002211330022
def w433:=0x13131313ecececec
def w434:=0x1e1e1e1e1e1e1e1e
def w435:=0x2030203020302030
def w436:=0x2222222202020202
def w437:=0x222222220e0e0e0e
def w438:=0x2222222220202020
def w439:=0x2222222288888888
def w440:=0x22222222cccccccc
def w441:=0x22222222fefefefe
def w442:=0x2232223222322232
def w443:=0x2323232332323232
def w444:=0x282828280a0a0a0a
def w445:=0x2828282822222222
def w446:=0x2a2a2a2a8a8a8a8a
def w447:=0x2c2c2c2c2e2e2e2e
def w448:=0x2e2e2e2e0a0a0a0a
def w449:=0x2e2e2e2e22222222
def w450:=0x2f2f2f2f2a2a2a2a
def w451:=0x2f2f2f2faaaaaaaa
def w452:=0x2f2f2f2ff2f2f2f2
def w453:=0x3000303030003030
def w454:=0x3010301030103010
def w455:=0x3020202030202020
def w456:=0x303030303c3c3c3c
def w457:=0x3120312031203120
def w458:=0x31313131cccccccc
def w459:=0x31313131cececece
def w460:=0x3222323232223232
def w461:=0x3320202033202020
def w462:=0x3332333233323332
def w463:=0x3333333320202020
def w464:=0x3333333322222222
def w465:=0x33333333cececece
def w466:=0x33333333fcfcfcfc
def w467:=0x3b3b3b3b30303030
def w468:=0x3c3c3c3c0c0c0c0c
def w469:=0x3c3c3c3c30303030
def w470:=0x4050405040504050
def w471:=0x44444444cccccccc
def w472:=0x4454445444544454
def w473:=0x4500450045004500
def w474:=0x4e4e4e4e4e4e4e4e
def w475:=0x50505050f0f0f0f0
def w476:=0x54545454fcfcfcfc
def w477:=0x5505000055050000
def w478:=0x5575003055750030
def w479:=0x55f055f055f055f0
def w480:=0x5757575700000000
def w481:=0x5c5c5c5c5c5c5c5c
def w482:=0x5f0f0a0a5f0f0a0a
def w483:=0x5f4c5f4c5f005f00
def w484:=0x5f5f5f5f4c4c4c4c
def w485:=0x7050705070507050
def w486:=0x7272727272727272
def w487:=0x7474747474747474
def w488:=0x7732773277327732
def w489:=0x7777777770707070
def w490:=0x8888888822222222
def w491:=0x888888888a8a8a8a
def w492:=0x8a8a8a8a88888888
def w493:=0x8b8b8b8b88888888
def w494:=0x8c8c8c8c8c8c8c8c
def w495:=0x8f8f8f8f8c8c8c8c
def w496:=0xa0a0a0a022222222
def w497:=0xa0a0a0a0a8a8a8a8
def w498:=0xa0a0a0a0aeaeaeae
def w499:=0xa0a0aaaaa0a0aaaa
def w500:=0xa0aaa0aaa0aaa0aa
def w501:=0xa0e0a0e0a0e0a0e0
def w502:=0xa0f0a0a0a0f0a0a0
def w503:=0xa0ffa0a0a0ffa0a0
def w504:=0xa2a2a2a2a0a0a0a0
def w505:=0xa3a3a3a3a0a0a0a0
def w506:=0xa3a3a3a3aaaaaaaa
def w507:=0xa8a8a8a802020202
def w508:=0xa8a8a8a8a0a0a0a0
def w509:=0xa8a8a8a8a2a2a2a2
def w510:=0xaa22aa22aa22aa22
def w511:=0xaa5aaa5aaa5aaa5a
def w512:=0xaa88aa88aa00aa00
def w513:=0xaaaa00aaaaaa00aa
def w514:=0xaaaaffaaaaaaffaa
def w515:=0xaaeeaaeeaaeeaaee
def w516:=0xaafafafaaafafafa
def w517:=0xababababfefefefe
def w518:=0xacacacaca0a0a0a0
def w519:=0xacacacacaaaaaaaa
def w520:=0xaeaeaeae0c0c0c0c
def w521:=0xaeaeaeae0e0e0e0e
def w522:=0xaeaeaeaefefefefe
def w523:=0xaf50af50af50af50
def w524:=0xafa0afa0afa0afa0
def w525:=0xafaaafaaafaaafaa
def w526:=0xafafaaaaafafaaaa
def w527:=0xb3b3b3b3b0b0b0b0
def w528:=0xbbaabbaabbaabbaa
def w529:=0xbbbabbbabbbabbba
def w530:=0xc0c0c0c000000000
def w531:=0xc0c0c0c0cececece
def w532:=0xc0d0d0d0c0d0d0d0
def w533:=0xc4c4c4c4cccccccc
def w534:=0xc8c8c8c8c8c8c8c8
def w535:=0xc8d8c8d8c8d8c8d8
def w536:=0xcacacacacacacaca
def w537:=0xcacacacacccccccc
def w538:=0xcccccccc30303030
def w539:=0xcccccccc44444444
def w540:=0xcccccccca0a0a0a0
def w541:=0xcccccccccececece
def w542:=0xccd0ccd0ccd0ccd0
def w543:=0xccd8ccd8ccd8ccd8
def w544:=0xccdcdcdcccdcdcdc
def w545:=0xcd00cd00cd00cd00
def w546:=0xcecececec0c0c0c0
def w547:=0xcececececccccccc
def w548:=0xcfcccfcccfcccfcc
def w549:=0xcfcecfcecfcecfce
def w550:=0xcfcfcccccfcfcccc
def w551:=0xcfcfcfcf0c0c0c0c
def w552:=0xcfcfcfcfc4c4c4c4
def w553:=0xd0d0d0d0f0f0f0f0
def w554:=0xd1d1d1d1f0f0f0f0
def w555:=0xd8d8d8d8d8d8d8d8
def w556:=0xdcdcdcdcfcfcfcfc
def w557:=0xdd10dd10dd10dd10
def w558:=0xddd0ddd0ddd0ddd0
def w559:=0xdddcdddcdddcdddc
def w560:=0xddddddddf0f0f0f0
def w561:=0xdfdfdfdfcccccccc
def w562:=0xe0e0e0e00e0e0e0e
def w563:=0xe0e0e0e0e2e2e2e2
def w564:=0xe2e2e2e2e2e2e2e2
def w565:=0xe2e2e2e2f2f2f2f2
def w566:=0xe3e3e3e3e2e2e2e2
def w567:=0xe4e4e4e4e4e4e4e4
def w568:=0xecececec22222222
def w569:=0xececececa2a2a2a2
def w570:=0xececececaaaaaaaa
def w571:=0xecececece0e0e0e0
def w572:=0xee00ee00ee00ee00
def w573:=0xeeaaeeaaeeaaeeaa
def w574:=0xeee0eee0eee0eee0
def w575:=0xeeeceeeceeeceeec
def w576:=0xeeeeeeee02020202
def w577:=0xeeeeeeeefafafafa
def w578:=0xefccefccefccefcc
def w579:=0xefefefef22222222
def w580:=0xefefefefeaeaeaea
def w581:=0xf0a0a0a0f0a0a0a0
def w582:=0xf0c0f0c0f000f000
def w583:=0xf0d0f0d0f0d0f0d0
def w584:=0xf0e0f0e0f0e0f0e0
def w585:=0xf0f00000f0f00000
def w586:=0xf0f01010f0f01010
def w587:=0xf0f0f0f00c0c0c0c
def w588:=0xf0f0f0f050505050
def w589:=0xf0f0f0f0fafafafa
def w590:=0xf0ff0000f0ff0000
def w591:=0xf2f2f2f2f0f0f0f0
def w592:=0xf3f2f3f2f3f2f3f2
def w593:=0xf3f3f3f302020202
def w594:=0xf3f3f3f330303030
def w595:=0xf3f3f3f3a0a0a0a0
def w596:=0xf4f4f4f4fcfcfcfc
def w597:=0xf500f500f500f500
def w598:=0xf5a0f5a0f5a0f5a0
def w599:=0xf5f50000f5f50000
def w600:=0xf5f5f5f5cccccccc
def w601:=0xf7f7f7f7f0f0f0f0
def w602:=0xfa0afa0afa0afa0a
def w603:=0xfaf0faf0faf0faf0
def w604:=0xfafafafaf0f0f0f0
def w605:=0xfcfcfcfc08080808
def w606:=0xfcfcfcfc88888888
def w607:=0xfcfcfcfca0a0a0a0
def w608:=0xfcfcfcfcdcdcdcdc
def w609:=0xfcfcfcfcf4f4f4f4
def w610:=0xfefefefefcfcfcfc
def w611:=0xff00ff00ff30ff30
def w612:=0xff00ff00ffc0ffc0
def w613:=0xff00ffaaff00ffaa
def w614:=0xff02ff02ff02ff02
def w615:=0xff050000ff050000
def w616:=0xff0cff0cff0cff0c
def w617:=0xff0cff0cffc0ffc0
def w618:=0xff0eff0eff0eff0e
def w619:=0xff20ff20ff20ff20
def w620:=0xff505050ff505050
def w621:=0xff5f0050ff5f0050
def w622:=0xff88ff88ff88ff88
def w623:=0xffa0a0a0ffa0a0a0
def w624:=0xffa8ffa8ffa0ffa0
def w625:=0xffaa00aaffaa00aa
def w626:=0xffaf00a0ffaf00a0
def w627:=0xffafa0a0ffafa0a0
def w628:=0xffbaffbaffbaffba
def w629:=0xffc0ffc0ff00ff00
def w630:=0xffc0ffc0ff30ff30
def w631:=0xffcfaa8affcfaa8a
def w632:=0xffecffecff00ff00
def w633:=0xffecffecffa0ffa0
def w634:=0xffeeffeeffeeffee
def w635:=0xffefaaaaffefaaaa
def w636:=0xffff0000ffff3030
def w637:=0xffff0000ffffc0c0
def w638:=0xffff0030ffff0030
def w639:=0xffff0c0cffff0c0c
def w640:=0xffff3030ffff3030
def w641:=0xffff5500ffff5500
def w642:=0xffff8c8cffff8c8c
def w643:=0xffffa8a8ffffa8a8
def w644:=0xffffaa0affffaa0a
def w645:=0xffffaafaffffaafa
def w646:=0xffffacacffffacac
def w647:=0xffffc0c0ffff0000
def w648:=0xffffc0d0ffffc0d0
def w649:=0xffffeeccffffeecc
def w650:=0xfffff3f3ffffc0c0
def w651:=0xfffff3f3fffff0f0
def w652:=0xffffff00fffffff0
def w653:=0xffffffaaffffffaa
def w654:=0xffffffc0fffffff0
def w655:=0xfffffffff2f2f2f2
def w656:=0xfffffffffffff0f0

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w3,w129],[w41,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w31,w3,w2],[w10,w3,w2],[w3,w12,w2],[w3,w2,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [1]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w4,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [786]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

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
def s1_d_2:=[[w4,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 13599952493558414524
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,128]
def s2_QM : List Nat := [1,2,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w132,w2],[w133,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w85,w3,w2],[w16,w3,w2],[w77,w3,w2],[w22,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w4,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x1302]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2:=[[w4,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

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
def s4_d_1:=[[w31,w15],[w33,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w31,w3,w2],[w15,w4,w2],[w4,w2,w9],[w3,w2,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [0x1100]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w4,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x1203]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w3,w138],[w137,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w10,w3,w2],[w16,w3,w2],[w22,w3,w2],[w3,w12,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [1]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w4,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x1203]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 787579002338282222
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s6_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 16918593107414149834
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s7_QM : List Nat := [1,4,16,32,256,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 164946853241684554
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[1,0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,64,512]
def s8_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,2,4,5,6]]
def s8_d_3:=[[w177,w4,w3,w2],[w31,w16,w3,w1],[w132,w4,w2,w1],[w4,w534,w2,w1],[w4,w3,w2,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 5 = s8_d_3.length := rfl
def s8_d_4:=[[w31,w4,w3,w2,w1],[w16,w4,w3,w2,w1],[w22,w4,w3,w2,w1],[w4,w3,w2,w33,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 5) (nx := s8_x_3) (decHints s8_P 10 [0x3105164022]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 4 = s8_d_4.length := rfl
def s8_d_5:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (decHints s8_P 12 [0x1e17e01e123541e0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 12306273760625339080
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 17214709301288300262
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[3,1,0],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[3,1,0],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,5,6,7,9,10,11,13,14,15],[0,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,32,64,128,512,1024,2048,8192,16384,32768]
def s10_QM : List Nat := [1,8,16,256,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0xae0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 1079191527864536826
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s11_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x5e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 16918030148870662856
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 17451714848096318
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32]
def s13_QM : List Nat := [1,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x7e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12681204150587666428
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 15 12 4 16 18764998447377 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x5e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12158778622231750844
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,32,128,2048,8192,32768]
def s15_QM : List Nat := [1,2,64,256,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 202102117111825102
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,64,128,512]
def s16_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12948046500200494
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32]
def s17_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 9852900428109088956
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(3,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,7,11,15],[0,1,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,128,2048,32768]
def s18_QM : List Nat := [1,2,64,256,512,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s18_d_3:=[[w4,w3,w2,w67],[w107,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4:=[[w7,w4,w3,w2,w1],[w85,w3,w2,w1],[w4,w28,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 7 [0x14330e05]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 11 [0x7e142265e052e0]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 11230459984021724122
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[3,2,0],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[3,2,0],false),(17361641481138401520,4,[3,0,1],true),(71777214294589695,4,[1,0,2],false),(18374966859414961920,4,[2,1,0],true),(6148914691236517205,3,[2,3,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(1,[]),(4,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[(3,0,1)]),(2,[(3,0,2)]),(3,[(0,0,2)]),(3,[(2,0,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,6,7,8,9,11,12,15],[0,2,5,10,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,64,128,256,512,2048,4096,32768]
def s19_QM : List Nat := [1,4,32,1024,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 13 13 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,2,1,4,3,13,14,5,6,15,18,19,7,8,16,17],[20,21,22,28,9,10,11,12,23,24,25,26,27]]
def s19_d_3:=[[w209,w4,w3,w2],[w4,w3,w278,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4:=[[w123,w4,w3,w2,w1],[w7,w16,w4,w3,w1],[w7,w35,w4,w3,w2],[w7,w4,w3,w215,w2],[w7,w4,w3,w2,w172],[w7,w4,w3,w2,w18],[w7,w4,w12,w2,w1],[w16,w35,w4,w3,w2],[w16,w4,w3,w2,w18],[w35,w4,w3,w12,w2],[w4,w107,w3,w2,w1],[w4,w3,w92,w2,w1],[w4,w3,w137,w2,w1],[w4,w3,w138,w2,w1],[w4,w3,w54,w2,w1],[w4,w3,w12,w2,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 12 [0x14610105201]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 16 = s19_d_4.length := rfl
def s19_d_5:=[[w10,w4,w3,w2,w1],[w7,w4,w3,w2,w1],[w16,w4,w3,w2,w1],[w35,w4,w3,w2],[w22,w4,w3,w2,w1],[w4,w3,w12,w2,w1],[w4,w3,w2,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 16) (nx := s19_x_4) (decHints s19_P 142 [0x30e130eb4432322,0x435db39b23322320,0x20b003b0e14b00e2,0x44cb4ab0e2429a64,0xb0e4301104325fb2,0x837b37e0100645b6,0x1c244982b85b32b3,0x30e40030e1304323,0x27b8b0e2322bb40e,0x8b301105440c0b23,0xa71b70e06b31b373,0x7e1]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 7 = s19_d_5.length := rfl
def s19_d_6:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 7) (nx := s19_x_5) (decHints s19_P 26 [0xb010b109444b25a2,0x110021062423]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 10014469530089851642
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s20_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12385087956713516
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32]
def s21_QM : List Nat := [1,2,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 3 13 8192 67117057 549755813887 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x7e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 9852337469565601978
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,128,2048,32768]
def s22_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3:=[[w4,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 16918593098824215240
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,4,[1,0,4,2],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,4,[1,0,4,2],false),(281470681808895,4,[0,1,2,3],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,6,7,9,11,13,14,15,17,19,22,23,25,27,29,30,31],[0,1,2,4,5,8,10,12,16,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,64,128,512,2048,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s23_QM : List Nat := [1,2,4,16,32,256,1024,4096,65536,262144,1048576,2097152,16777216,67108864,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,4]]
def s23_d_4:=[[w36,w4,w3,w2,w0],[w4,w3,w2,w378,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5:=[[w4,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 12 [0x1212042130]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 16918047818366122714
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,6,[3,0,2,4],false) := mkSlice (w := 0) s24_B s18_B s18_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,6,[3,0,2,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,6,7,9,11,12,13,14,15,19,22,23,25,27,29,30,31],[0,2,5,8,10,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,64,128,512,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s24_QM : List Nat := [1,4,32,256,1024,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_6:=[[w4,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x1cfe0]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 12297862711419259130
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,4,2,3],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,4,[0,4,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,11,14,15,17,19,21,23,25,27,29,31],[0,2,8,9,10,12,13,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s25_QM : List Nat := [1,4,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4:=[[w4,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 9838897314302445818
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s26_B s6_B s6_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,4,3],false),(17361641481138401520,4,[4,3,0,1],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,11,14,15,17,19,23,27,31],[0,2,8,9,10,12,13,16,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,2048,16384,32768,131072,524288,8388608,134217728,2147483648]
def s26_QM : List Nat := [1,4,256,512,1024,4096,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 2 2 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1]]
def s26_d_5:=[[w4,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 4 [0x1100]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 9838284748886678490
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (3689348814741910323,5,[3,2,0,4],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (17361641481138401520,5,[4,3,0,1],true) := mkSlice (w := 4) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (18374966859414961920,5,[4,2,1,0],true) := mkSlice (w := 8) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (17294086455919964160,4,[4,1,0],true) := mkSlice (w := 12) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (56294136361779,4,[3,2,0],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (264913582878960,4,[3,0,1],true) := mkSlice (w := 4) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (1095216660735,4,[1,0,2],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (280375465148160,4,[2,1,0],true) := mkSlice (w := 8) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (67555025218437360,3,[4,0,1],true) := mkSlice (w := 4) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (1080880403494997760,3,[4,1,0],true) := mkSlice (w := 8) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false),(71777214294589695,6,[1,0,2,4],false),(3689348814741910323,5,[3,2,0,4],false),(17361641481138401520,5,[4,3,0,1],true),(18374966859414961920,5,[4,2,1,0],true),(6148914691236517205,4,[2,3,1,4],false),(1085102592571150095,4,[0,1,3,4],false),(14355442858917939,4,[0,2,4],false),(17294086455919964160,4,[4,1,0],true),(56294136361779,4,[3,2,0],false),(264913582878960,4,[3,0,1],true),(1095216660735,4,[1,0,2],false),(280375465148160,4,[2,1,0],true),(67555025218437360,3,[4,0,1],true),(1080880403494997760,3,[4,1,0],true),(93823560602965,3,[2,3,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(5,[]),(4,[]),(7,[]),(8,[]),(1,[]),(6,[]),(9,[]),(10,[]),(12,[]),(0,[]),(15,[]),(14,[]),(11,[]),(1,[(3,0,1)]),(13,[]),(9,[(1,0,2)]),(1,[(3,1,2)]),(0,[(1,0,1)]),(1,[(0,1,2),(1,4,3)]),(0,[(3,0,2)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(0,[(1,0,3)]),(0,[(3,1,2)]),(1,[(0,1,2)]),(8,[(1,0,1)]),(0,[(1,0,3),(1,0,1)]),(0,[(0,0,2),(1,4,1)]),(0,[(3,0,3)]),(0,[(3,0,2),(1,4,1)]),(0,[(3,1,2),(1,4,0)]),(10,[(2,0,1)]),(0,[(3,0,2),(3,0,3)]),(0,[(1,0,1),(3,0,3)]),(0,[(3,1,2),(3,0,3)]),(0,[(3,0,3),(3,1,2),(1,5,4)]),(0,[(1,0,1),(0,4,2)]),(0,[(1,0,1),(3,4,2)]),(0,[(2,0,1),(3,4,2)]),(0,[(3,1,2),(3,0,2)]),(12,[(0,0,2)]),(12,[(2,0,1)]),(0,[(1,0,3),(3,0,2)]),(0,[(1,0,3),(3,1,2)]),(0,[(3,1,2),(1,4,3)]),(0,[(3,1,2),(3,4,3)]),(1,[(3,1,2),(1,4,0)]),(8,[(1,0,2)]),(0,[(1,0,3),(3,1,2),(3,5,4)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,6,7,8,9,12,19,23,27],[0,2,5,10,13,14,17,20,22,24,25,26,28])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16,64,128,256,512,4096,524288,8388608,134217728]
def s27_QM : List Nat := [1,4,32,1024,8192,16384,131072,1048576,4194304,16777216,33554432,67108864,268435456]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 51 51 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[4,0,3,2,1,5,8,7,10,9,12,13,6,15,17,11],[16,18,19,20,21,22,23,24,25,26,28,58,64,29,59,14],[30,31,32,54,55,57,27,33,34,56,63,65,66,67,69,71],[106,141,51,53,60,61,62,70,80,153,162,35,36,68,82,86],[87,89,90,91,101,103,109,120,37,52,72,74,76,79,83,84],[98,99,100,110,111,112,113,114,115,121,122,127,128,129,154,157],[159,160,38,39,40,41,73,77,88,92,93,94,95,104,105,107],[108,116,117,118,123,124,125,126,130,132,133,134,135,136,137,138],[139,140,142,143,147,150,151,152,155,158,161,163,164,165,166,167],[175,189,190,42,43,44,45,46,47,48,75,78,81,85,96,97],[102,119,131,144,145,146,148,149,156,168,169,170,171,172,176,177],[178,182,183,184,187,188,49,50,173,174,179,180,181,185,186]]
def s27_d_4:=[[w295,w4,w3,w1,w289],[w398,w4,w3,w1,w62],[w434,w4,w3,w1,w0],[w10,w4,w2,w18,w253],[w265,w45,w4,w0],[w45,w4,w2,w18,w224],[w45,w4,w2,w253],[w85,w3,w2,w18,w62],[w85,w3,w33,w1,w62],[w16,w209,w4,w3,w0],[w16,w4,w3,w1,w646],[w206,w148,w3,w2,w0],[w206,w501,w4,w3,w0],[w206,w107,w3,w2,w0],[w145,w148,w3,w1,w0],[w145,w4,w3,w1,w62],[w209,w4,w3,w33,w0],[w488,w4,w3,w2,w0],[w4,w59,w3,w1,w62],[w4,w3,w557,w2,w0],[w4,w3,w2,w289,w384],[w4,w3,w1,w62,w379]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 13 [0x3bbcbc0b3b5500b9,0xe0b3b]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 22 = s27_d_4.length := rfl
def s27_d_5:=[[w396,w4,w3,w2,w1,w62],[w295,w4,w3,w1,w62],[w397,w4,w3,w2,w62],[w27,w148,w4,w3,w1,w0],[w27,w4,w3,w54,w1,w0],[w27,w4,w3,w1,w62],[w304,w123,w4,w3,w1,w0],[w123,w35,w4,w3,w2,w0],[w431,w4,w3,w2,w1,w0],[w10,w45,w4,w2,w221,w0],[w10,w45,w4,w2,w18,w0],[w10,w143,w4,w2,w1,w0],[w10,w233,w3,w2,w1,w0],[w10,w4,w150,w2,w18,w0],[w10,w4,w3,w2,w172,w0],[w10,w4,w360,w2,w1,w0],[w10,w107,w3,w2,w1,w0],[w442,w4,w3,w2,w1,w0],[w7,w16,w35,w4,w3,w0],[w7,w35,w4,w3,w33,w0],[w7,w206,w4,w3,w2,w0],[w7,w145,w4,w3,w1,w0],[w7,w209,w4,w3,w2,w0],[w7,w4,w59,w3,w1,w0],[w7,w4,w536,w3,w1,w0],[w7,w4,w3,w215,w33,w0],[w265,w4,w150,w18,w0],[w265,w4,w3,w18,w0],[w105,w85,w4,w2,w1,w0],[w105,w35,w4,w3,w2,w0],[w105,w4,w3,w545,w2,w0],[w105,w4,w12,w2,w1,w0],[w45,w85,w4,w2,w18,w0],[w45,w77,w4,w2,w18,w0],[w45,w4,w528,w2,w18,w0],[w45,w4,w150,w2,w0],[w45,w4,w12,w2,w1,w0],[w45,w4,w12,w2,w18,w0],[w85,w16,w3,w2,w18,w0],[w85,w22,w3,w2,w18,w0],[w85,w22,w3,w33,w1,w0],[w85,w4,w3,w2,w1,w62],[w85,w4,w3,w2,w119,w0],[w85,w4,w3,w2,w48,w0],[w85,w4,w137,w2,w1,w0],[w472,w4,w3,w2,w1,w0],[w473,w4,w107,w3,w2,w0],[w132,w4,w3,w2,w1,w62],[w132,w4,w3,w2,w48,w0],[w474,w4,w3,w2,w1,w0],[w16,w35,w4,w3,w9,w0],[w16,w234,w4,w3,w1,w0],[w16,w77,w3,w2,w18,w0],[w16,w4,w274,w3,w1,w0],[w16,w4,w3,w41,w1,w0],[w16,w4,w3,w54,w1,w0],[w16,w4,w3,w2,w1,w224],[w16,w4,w3,w2,w1,w642],[w16,w4,w3,w1,w62],[w233,w35,w4,w3,w2,w0],[w233,w3,w12,w2,w1,w0],[w35,w4,w107,w3,w2,w0],[w35,w4,w3,w41,w2,w0],[w35,w4,w3,w92,w2,w0],[w35,w4,w3,w137,w2,w0],[w35,w4,w3,w138,w2,w0],[w35,w4,w3,w54,w2,w0],[w35,w4,w3,w2,w62],[w206,w4,w3,w2,w0],[w145,w22,w4,w3,w1,w0],[w234,w4,w3,w1,w0],[w207,w4,w3,w54,w2,w0],[w207,w4,w3,w2,w62],[w334,w4,w3,w2,w0],[w336,w4,w12,w2,w1,w0],[w336,w4,w2,w1,w0],[w133,w4,w3,w33,w1,w0],[w133,w4,w3,w18,w0],[w486,w4,w3,w2,w1,w0],[w209,w4,w3,w2,w0],[w337,w4,w3,w2,w18,w0],[w337,w4,w3,w2,w0],[w148,w4,w3,w215,w2,w0],[w148,w4,w3,w2,w172,w0],[w148,w4,w3,w1,w95,w0],[w148,w3,w12,w2,w1,w0],[w22,w4,w59,w3,w1,w0],[w166,w3,w12,w2,w1,w0],[w4,w351,w3,w33,w1,w0],[w4,w107,w3,w215,w2,w0],[w4,w107,w3,w2,w1,w0],[w4,w107,w3,w2,w172,w0],[w4,w107,w3,w2,w18,w0],[w4,w107,w3,w2,w628,w0],[w4,w529,w3,w2,w1,w0],[w4,w150,w573,w2,w18,w0],[w4,w150,w12,w2,w18,w0],[w4,w150,w2,w18,w253],[w4,w3,w278,w2,w0],[w4,w3,w92,w361,w2,w0],[w4,w3,w92,w9,w1,w0],[w4,w3,w555,w2,w1,w0],[w4,w3,w137,w2,w1,w0],[w4,w3,w137,w2,w18,w0],[w4,w3,w558,w2,w1,w0],[w4,w3,w559,w2,w1,w0],[w4,w3,w138,w33,w1,w0],[w4,w3,w138,w9,w1,w0],[w4,w3,w138,w376,w1,w0],[w4,w3,w567,w2,w1,w0],[w4,w3,w155,w2,w18,w0],[w4,w3,w54,w2,w1,w0],[w4,w3,w54,w2,w1,w62],[w4,w3,w54,w2,w48,w0],[w4,w3,w54,w2,w18,w0],[w4,w3,w54,w33,w1,w0],[w4,w3,w54,w1,w95,w0],[w4,w3,w169,w2,w1,w0],[w4,w3,w574,w2,w1,w0],[w4,w3,w575,w2,w1,w0],[w4,w3,w12,w2,w1,w62],[w4,w3,w12,w2,w119,w0],[w4,w3,w12,w2,w618,w0],[w4,w3,w12,w2,w377,w0],[w4,w3,w12,w2,w221,w0],[w4,w3,w12,w2,w172,w0],[w4,w3,w12,w2,w48,w0],[w4,w3,w2,w33,w1,w224],[w4,w3,w2,w1,w288],[w4,w3,w2,w1,w62,w289],[w4,w3,w2,w1,w643],[w4,w3,w2,w48,w62],[w4,w3,w2,w18,w224],[w4,w3,w2,w18,w62],[w4,w3,w2,w18,w253],[w4,w3,w2,w62,w384],[w4,w3,w33,w1,w62],[w4,w3,w1,w95,w62],[w4,w137,w12,w2,w1,w0],[w107,w3,w12,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 22) (nx := s27_x_4) (decHints s27_P 414 [0xb0ea7daa9770b997,0x3d02ea0b8b8b0ea8,0xb8b0b8b0b7f0f977,0x5400240258d8b0,0x2d39d330e2cd28c,0x500e50050d0bd1c0,0xb5009c50e00b3b0b,0x9c52e00b3b0b5053,0xc2b0b5012020f3b5,0x1e02b8855223e08e,0x2b3018500ac809c5,0xd4520b20c3c3c0c5,0x215aa337970b37a,0x522aa33aa8b8b30b,0x95339951d48588fc,0xb5337a33aa70b33,0x3aa00e633a533aa,0xd0fd0f00221aa0b0,0xb022d0fd0f009d2d,0x5aa0a33aa2b0332,0x53d50d0bd02070b0,0x401c02021c02020b,0xbcbc0e08c0e02b02,0x83b3bbc880ac80e0,0x7f0b0b2e50b5003b,0xb4338d334510b5c,0x7daa7a70b1e35757,0x3730ea9b7f91e34d,0xeaec003aa7a70b1e,0xea2e0b0e30b30c31,0x80ac81e0bc008c01,0xa4d1ea3b83b3bbc8,0x3c30ba0b0baa0b0b,0xea90b990e30b373,0xb0b770b8b1d98b0b,0x711e0f98]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 140 = s27_d_5.length := by decide +kernel
def s27_d_6:=[[w36,w4,w3,w12,w2,w1,w0],[w300,w4,w3,w12,w2,w1,w0],[w27,w10,w4,w3,w2,w1,w0],[w27,w7,w4,w3,w1,w0],[w27,w22,w4,w3,w1,w0],[w27,w4,w3,w12,w2,w1,w0],[w31,w85,w4,w3,w2,w1,w0],[w31,w16,w4,w3,w1,w0],[w31,w35,w4,w3,w2,w0],[w31,w4,w3,w12,w2,w1,w0],[w304,w4,w3,w12,w2,w1,w0],[w123,w4,w3,w12,w2,w1,w0],[w123,w4,w3,w2,w1,w0],[w124,w4,w3,w2,w1,w0],[w10,w7,w4,w3,w2,w1,w0],[w10,w85,w4,w2,w1,w0],[w10,w16,w4,w3,w2,w1,w0],[w10,w35,w4,w3,w2,w0],[w10,w4,w3,w92,w2,w1,w0],[w10,w4,w3,w361,w2,w0],[w10,w4,w3,w12,w2,w1,w0],[w10,w4,w3,w2,w129,w1,w0],[w10,w4,w3,w2,w33,w1,w0],[w10,w4,w3,w2,w9,w1,w0],[w10,w4,w3,w2,w1,w221,w0],[w10,w4,w3,w2,w1,w18,w0],[w10,w4,w3,w2,w1,w95,w0],[w10,w4,w3,w2,w221,w0],[w10,w4,w3,w2,w18,w0],[w10,w4,w12,w2,w1,w0],[w76,w4,w3,w2,w1,w0],[w7,w16,w4,w3,w1,w0],[w7,w35,w4,w3,w2,w0],[w7,w148,w4,w3,w2,w1,w0],[w7,w4,w107,w3,w2,w1,w0],[w7,w4,w3,w215,w2,w0],[w7,w4,w3,w12,w2,w1,w0],[w7,w4,w3,w2,w172,w0],[w7,w4,w3,w2,w18,w0],[w7,w4,w3,w33,w1,w0],[w7,w4,w3,w1,w95,w0],[w105,w4,w3,w2,w1,w0],[w45,w4,w3,w2,w1,w0],[w45,w4,w3,w2,w18,w0],[w45,w4,w2,w1,w0],[w45,w4,w2,w18,w0],[w143,w4,w3,w2,w1,w0],[w85,w16,w4,w3,w2,w1,w0],[w85,w22,w4,w3,w2,w1,w0],[w85,w4,w3,w2,w33,w1,w0],[w85,w4,w3,w2,w18,w0],[w132,w22,w4,w3,w2,w1,w0],[w16,w35,w4,w3,w2,w0],[w16,w77,w4,w3,w2,w1,w0],[w16,w494,w4,w3,w2,w1,w0],[w16,w22,w4,w3,w1,w0],[w16,w4,w3,w137,w2,w1,w0],[w16,w4,w3,w12,w2,w1,w0],[w16,w4,w3,w2,w18,w0],[w16,w4,w3,w9,w1,w0],[w233,w4,w3,w2,w1,w0],[w35,w22,w4,w3,w2,w0],[w35,w4,w3,w12,w2,w0],[w35,w4,w3,w2,w33,w0],[w35,w4,w3,w2,w9,w0],[w145,w4,w3,w2,w1,w0],[w207,w22,w4,w3,w2,w0],[w133,w4,w3,w2,w1,w0],[w133,w4,w3,w1,w0],[w77,w4,w3,w2,w33,w1,w0],[w77,w4,w3,w2,w18,w0],[w77,w4,w12,w2,w1,w0],[w148,w4,w3,w2,w1,w0],[w22,w4,w3,w54,w2,w1,w0],[w22,w4,w3,w12,w2,w1,w0],[w22,w4,w3,w2,w1,w62],[w22,w4,w3,w2,w48,w0],[w22,w4,w3,w2,w18,w0],[w22,w4,w3,w33,w1,w0],[w22,w4,w3,w1,w95,w0],[w64,w4,w3,w2,w1,w0],[w166,w4,w3,w2,w1,w0],[w86,w4,w3,w2,w1,w0],[w510,w4,w3,w2,w1,w0],[w271,w4,w3,w2,w1,w0],[w4,w515,w3,w2,w1,w0],[w4,w59,w3,w2,w1,w0],[w4,w91,w3,w2,w1,w0],[w4,w351,w3,w2,w1,w0],[w4,w107,w3,w2,w1,w0],[w4,w28,w3,w2,w18,w0],[w4,w150,w3,w2,w18,w0],[w4,w150,w2,w1,w0],[w4,w150,w2,w18,w0],[w4,w3,w276,w2,w1,w0],[w4,w3,w360,w2,w1,w0],[w4,w3,w41,w2,w1,w0],[w4,w3,w92,w2,w1,w0],[w4,w3,w137,w2,w1,w0],[w4,w3,w138,w12,w2,w1,w0],[w4,w3,w138,w2,w1,w0],[w4,w3,w155,w2,w1,w0],[w4,w3,w54,w2,w1,w0],[w4,w3,w12,w2,w33,w1,w0],[w4,w3,w12,w2,w9,w1,w0],[w4,w3,w12,w2,w376,w1,w0],[w4,w3,w12,w2,w1,w18,w0],[w4,w3,w12,w2,w1,w634,w0],[w4,w3,w12,w2,w1,w95,w0],[w4,w3,w12,w2,w18,w0],[w4,w3,w2,w1,w639],[w4,w3,w2,w1,w224],[w4,w3,w2,w1,w62],[w4,w3,w2,w119,w0],[w4,w3,w2,w616,w0],[w4,w3,w2,w221,w0],[w4,w3,w2,w172,w0],[w4,w3,w2,w622,w0],[w4,w3,w2,w48,w0],[w4,w3,w190,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 140) (nx := s27_x_5) (decHints s27_P 2647 [0x711d325b30200fb0,0x51501f00e102b024,0x50448c7595f4410,0x5070050e05795f0,0x9c44585f445534f5,0xeb577ec85f707507,0x2475b25b2eb5eb5,0x34e1f56f40f2f71f,0x3399550e490e433f,0xb1f0e3a3f5b39539,0x3aa5b53583a35303,0xd7f7027f62fa550e,0x70e7f465f75fac40,0x70e27077ed76d7ac,0x782f0c0b6782f700,0x223373fd0e382f0b,0xe36633f7fa330033,0x5747443aa7a70b1,0x13311c3f1300d32d,0x4322f00e63316013,0xf35300e3e3f036b5,0xe30a1e03083a3c1,0xe3a4f0b334aa0a0,0x3a3a3a4f35b32030,0x1aa0a0e0a003300e,0xf435b57430e1055f,0x5ed443b4f45b5c4,0x232b12b2b0033fc3,0x240b2b12b2b0e03,0x5f0e3bd12bd4f443,0xe383a30030b3535,0x3fb0e33ea9d2b330,0x300e383a30030b35,0x311332e13eaad1c0,0x23374433e13ea003,0x3037311636300332,0x437731317101e60e,0xf551771447a2f774,0xb2f0a2f0b3d0b7a2,0x530ca1f31e0d3f0,0xf0050810f10f80e,0x10f10f00503dcd01,0xe70514f3f04f736d,0x4f70514764f74f30,0xd5f70020505f3f76,0xb1e050711f00b4c7,0x474324f75f7d5f00,0x5504f774f747037f,0x504d57587c5f72e0,0xb84f3c5f5750550,0xc6f50b0e25500553,0x5050e00b580bb5f8,0x4f5f4433b5f50b3e,0x45411cd5479911f5,0x41e0504414f0b959,0x5401100f0f40599,0x250144144176d194,0x1f30f69960016f0e,0x19594995544dd52,0x61030e2154452210,0x50500202b50f0688,0x2852080801e22b20,0x1e8201e522301b30,0x1e52031fadd2f41f,0x285251e80e240f20,0x82b2e21e5002b2b8,0x2521e82b2e21e51e,0x6fad281e2581e51e,0xe8240f21e541f2b2,0x1e2521e822b21e51,0x3c96f3281e2581e5,0x996101e211441443,0xe4900e204402bd06,0xf113f7471410290,0xf80f6e2f003f62f6,0xf180f6d14154f470,0xb2200b05033fb021,0x60f70f0303803b01,0xfd1e3b31f03b3b00,0x5026b0651f061f31,0x8dcdc83300cd1f05,0xdc53536bdc6b6b55,0x74c4fdcdc3d90fdc,0x7471eda0f943f6b5,0xa55441447953f6b5,0xa1e3b0fa1e35d447,0x71741165f347177a,0x52203300b32f0554,0x35360fa0f80ba5f8,0xa5f50b2e50b556b5,0xf5439955423f1144,0x7ed1449594994790,0x91f6996022041141,0x95949981f1e544fc,0x3f0e3aaebeb35535,0xc83383fa336b3037,0x20e0fb0aa3a33534,0xf330e0303000f1e0,0xf800f00f80c5563,0xcc5b0205b0e500f0,0xd050cd556b53535b,0x3e0505cc58cc533d,0xe081f35390f50cc,0x5cc58cc50e0cc505,0x4c0f2e413cd6f144,0x4c0f699630e2026b,0x26bf0f4996b1e20e,0xaa70b332359290e4,0x93fa337303f1f0e3,0x134437a33534ca33,0x7302f3676702203e,0x30667671e01e100b,0x676671e01e13702f,0x636300312f031e16,0x22f02f40e06005e1,0x3553301e3957f5b5,0xa33e3f76f312f0b3,0x3a0f0e303883377f,0xf1311ea0a41f03a0,0xe60036335e1c3fb3,0x3113443114413302,0xe324f63a30033223,0x331ea8c14f3a3371,0x1f2c05ff1f15f5d1,0x305f0e3617f047f7,0x367f0b33b0f7351f,0xb1e37369393f0b3,0x361f315f0e3aa7a7,0x53883367fa330535,0x325f0e3a570e51e3,0x3387fa33a3f53530,0x5a3e50e35370f388,0x90e3e1f43335f44a,0xe3534380f0e397f,0x500b45f449594549,0x599a7f90b40b000b,0x19495455ebc0f4eb,0x363003322331e43e,0x1440564163344116,0x32233430e14413fd,0x44f663318f933003,0x5499393355331e43,0x44313e6f1339594,0x235363830230e433,0x23354433e1828533,0x1332311636302332,0x1e41307f14402652,0x2344639302332233,0x101e21e192943933,0x1e60200e2354451e,0xe534f2202650211,0x5b120f5b15b1e2,0x6886025b44230454,0x1e18285525b201f5,0xe2501e41e10544,0x746d40564111e60e,0xe2703e100b754f,0x770676001167670e,0xc7ca1f84f772d75f,0xe286f0144114417,0x31e7c67c7c60046f,0x3b0522053e03f4f,0x1b33b50b550e0508,0x5000e2001c94f003,0x28f8002006f5005,0x40f200e25050880,0x21e51e1828552808,0x502e200fe11e602e,0x1ca6f0201e2561e,0x2f505501e82021e5,0xe2880b6f80240f2c,0x310e3281e2582e52,0x6122154452233021,0x6f35b31d00285688,0x1011008225022023,0x310e302856886144,0x41991e4b1f533f41,0x9594546996022014,0x71ed1c1f0b334141,0x6792f70220337b4f,0x113f65f92f0b792f,0xfe5f1e7d1f32f414,0xc6022031176c6ce5,0x414752f41e6c66c6,0xf31fd163f0b742f1,0xb6772f702200e7e4,0x771e172f0b772f70,0x74473e1660e0f4f,0x35f14143304e6022,0xb0b773373f25f5d,0xc2c6022071172c2c,0xf30f11e2c9c45f62,0xe4f91f44f7141442,0x452f30f91f744fd4,0xf00121022050f107,0xc44f6f2040b02050,0xbd2f94f332e03033,0x8fbfb80221b0b550,0xe05001e41e11efb,0xe0500465e4be11e6,0x7f0343f357f31e10,0xe61e09e163630037,0x3e2f317f30e06003,0x387f0b3b0f7397f9,0xb8b799793a383f8b,0x7f97a7d08fa8b0b0,0xba9e0f7ab979ec7a,0x2f327f3a8d8b38f0,0xe493930232231e4f,0x91e2495e41e91e21,0xe11e602e21e41e12,0x355f3201e2465e4b,0x838302322353530,0x1e51e280803e2505,0xe500d37f0281e258,0xe250501e866f2e21,0x1e2581e51e280801,0x302322353531e128,0x1e51e21e126e1636,0x303f347f3201e256,0x1e58383023223535,0xe2581e51e21e81e2,0x30035031e41e1281,0x465e40e167e1636,0xe050]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 120 = s27_d_6.length := by decide +kernel
def s27_d_7:=[[w36,w4,w3,w2,w1,w0],[w410,w4,w3,w2,w1,w0],[w27,w4,w3,w2,w1,w0],[w31,w4,w3,w2,w1,w0],[w15,w4,w3,w2,w1,w0],[w10,w4,w3,w2,w1,w0],[w7,w4,w3,w2,w1,w0],[w85,w4,w3,w2,w1,w0],[w16,w4,w3,w2,w1,w0],[w35,w4,w3,w2,w0],[w77,w4,w3,w2,w1,w0],[w22,w4,w3,w2,w1,w0],[w4,w28,w3,w2,w1,w0],[w4,w3,w12,w2,w1,w0],[w4,w3,w2,w33,w1,w0],[w4,w3,w2,w9,w1,w0],[w4,w3,w2,w1,w18,w0],[w4,w3,w2,w1,w378,w0],[w4,w3,w2,w1,w95,w0],[w4,w3,w2,w18,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 120) (nx := s27_x_6) (decHints s27_P 1255 [0x223122396f213023,0x238223cb0e252434,0xb1e235353037d362,0x801e25050838321,0x121b1e2581e51e28,0x143e104f0e124f0e,0xe160e160e121150e,0x127e11e602e21e51,0x201e2561e502e21e,0x6f212f3f0e234f1e,0x280e20e402210e2a,0x55449c508dec060e,0x8c5454098891b2e2,0x521e42290801b2e2,0x4ab4421b1e248554,0x15f24e410e494f41,0xd360e490e41b01e4,0xc5355340c2e4ac39,0xe41e91e51e493933,0xf0e1591e5492e451,0x21e142e176f0e144,0xf4f61e11b01e125f,0x5001e41e14b61e1,0xe163e143e11e60e,0x4d0e10e0500465e4,0xf3d434f0f1c37bdd,0x2335f206ff5f03b6,0x66bb3bba631b0cd0,0xd3b2f311d1dd4d11,0x3a320f0321f11f32,0x2b0102b10d101f16,0x608dc2f06bb1bb61,0xc76bb0bbbb061ebb,0x93f41ffc764f26f1,0x45f2d2f5000e10e4,0x7dbdb671b040f025,0x70f4710d50f166db,0x631f0560f5030f74,0x10141144116dbdb,0xb4748c580f406161,0xb115db0db504db7d,0x120e154f0e143e17,0x1d2e160e160e100e,0xf0051fac71f61f1,0x3e61e09e13e60e09,0x6f43f170e40e0600,0x507ab5d7133ffc7c,0x99b79b9b6700b252,0x45d751f2d53f23f6,0xf6b5b0f56b40c0e,0xf7481f4799b9b9a,0x54599b9b96b556b3,0xb6b9b5949b79b474,0x1b1b2e0cb1b1b59,0xf01b1b05c1b01b1b,0xf3cc1fa1f020fb1,0x1f0d1f04c5c5c4ca,0x14c1e5c4c4c05c03,0x83f1e107f44e1bb1,0x1b01e1e6f21e166f,0xf1f14b61e1fd61e1,0xe1f0323f3c0f32e1,0x61106e1663663003,0x40e06003e61e00e1,0x156f1c3eda3f130e,0x3f6f202f5039b5d7,0xbc3fa631b073f0b2,0x3f34b6ab9ab305fa,0x35d70e422f461f3b,0x4793a3a1feb312f5,0x459abab9eb55eb74,0x94ab7ab4749c5d3f,0x16f1c4f0e150eab5,0xe60e06d0074473e1,0xe100e120e1db2e11,0x40409e141160e160,0xf1f10e0600467647,0x9d32fb3f2e1dd4d1,0xb1f07d62f42f053f,0xd4f1ddbb4d67b7b6,0xfa4f6161010150f1,0xf00fcbd4ad4d6fb4,0x61e7b66002e0f2e4,0xb061e7b60ec52f06,0xb2f32fc0f67b07b7,0x2e549b3e422f471f,0xe41470f2e41e9c1f,0x98e41e91e5e2f410,0x490e460e420e4044,0xe4101fd4f1591e54,0x5091f2e4e3f481f2,0x4114116996d1f00e,0x169196101014db0e,0xe404492e451e40e,0x905504490e460e42,0x21b21e5011f42f05,0x501e82021b21b1e,0x284f2121b2e21b25,0x2808013f2f2f210e,0x1e540e2425252e25,0x60e21b0e21b1e258,0x2e21e510012280e2,0x10101688602e2020,0x2020101200e21121,0xe1581e540e24202e,0xf02200e202201e20,0x2e21e4d3f40c2f52,0x41e963f2e414f41b,0xe4141e21b280f2e,0x98e4244909046f41,0x90e46421b1e24244,0x2f90f21f62fe1f44,0x8cbcb80e1bb0f551,0xf2286f74f60f556d,0x852258cbcb836f03,0x2cb8cb2850ecb5]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 20 = s27_d_7.length := rfl
def s27_d_8:=[[w4,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 20) (nx := s27_x_7) (decHints s27_P 38 [0x3c8c0dbd0cec1cad,0x1e4b9d1b7dcd2d1b,0xe0f20f1bac9c1dfc,0x4b1b8d3d1b1e4b1b,0x4b4b1b4b4b1b3e]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 16924521742831975130
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (18446462603027742720,6,[3,2,0,1],true) := mkSlice (w := 16) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (17361641481138401520,5,[4,0,3,1],true) := mkSlice (w := 4) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (71777214294589695,5,[1,4,2,0],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (6148914691236517205,4,[2,1,4,3],false) := mkSlice (w := 0) s28_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (3472328296227680304,4,[4,0,3],true) := mkSlice (w := 4) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (14355442858917939,4,[4,2,0],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (56294136361779,4,[3,2,0],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (3689292520605548544,4,[2,3,0],true) := mkSlice (w := 16) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (17361376567555522560,4,[0,3,1],true) := mkSlice (w := 20) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (1095216660735,4,[1,0,2],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,7,[0,3,2,4],false),(18446462603027742720,6,[3,2,0,1],true),(17361641481138401520,5,[4,0,3,1],true),(71777214294589695,5,[1,4,2,0],false),(281470681808895,5,[0,2,1,3],false),(6148914691236517205,4,[2,1,4,3],false),(3472328296227680304,4,[4,0,3],true),(14355442858917939,4,[4,2,0],false),(56294136361779,4,[3,2,0],false),(3689292520605548544,4,[2,3,0],true),(17361376567555522560,4,[0,3,1],true),(1095216660735,4,[1,0,2],false),(1229782938247303441,3,[2,4,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_12
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(10,[]),(5,[]),(6,[]),(4,[]),(1,[]),(7,[]),(11,[]),(8,[]),(0,[]),(9,[]),(12,[]),(11,[(3,0,2)]),(6,[(2,0,1)]),(1,[(1,0,2)]),(11,[(3,0,1)]),(1,[(1,2,0),(3,3,4)]),(6,[(1,0,1)]),(0,[(1,0,1)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(0,[(3,0,2),(3,0,3)]),(0,[(2,0,1)]),(0,[(3,0,3)]),(0,[(3,1,2)]),(1,[(2,0,2)]),(7,[(1,0,2)]),(0,[(0,0,2)]),(0,[(1,0,1),(3,1,2)]),(8,[(3,0,2)]),(0,[(1,0,1),(0,2,4)]),(0,[(1,0,3),(1,0,1)]),(0,[(3,1,2),(3,0,2)]),(0,[(1,0,3)]),(0,[(0,0,2),(1,4,1)]),(1,[(3,0,2),(2,0,2)]),(1,[(0,0,2)]),(6,[(0,0,2)]),(0,[(1,0,1),(3,0,3)]),(0,[(2,0,1),(3,4,2)]),(0,[(2,2,1),(1,4,0)]),(0,[(3,0,2),(1,4,1)]),(0,[(3,0,2),(2,4,1)]),(6,[(3,0,2)]),(0,[(1,0,3),(3,0,2)]),(8,[(3,0,1)]),(9,[(2,0,1)]),(0,[(1,0,3),(3,1,2)]),(0,[(2,2,1),(3,4,3)]),(0,[(3,1,2),(3,0,3)]),(1,[(0,2,0),(1,4,3)]),(1,[(1,2,0),(0,1,4)]),(11,[(0,0,2)]),(0,[(2,2,1),(1,4,3)]),(1,[(0,2,0),(3,4,1)]),(0,[(3,0,3),(2,2,1),(1,5,4)]),(7,[(1,0,1)]),(7,[(2,0,1)]),(7,[(2,0,2)]),(9,[(0,0,2)]),(0,[(1,0,1),(0,0,2)]),(6,[(1,1,0),(0,2,3)]),(0,[(1,0,1),(2,2,1),(0,2,4)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,6,7,11,12,13,14,16,17,18,20,23,25,27,29,30,31],[2,5,8,10,21,26,28])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,16,64,128,2048,4096,8192,16384,65536,131072,262144,1048576,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s28_QM : List Nat := [4,32,256,1024,2097152,67108864,268435456]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 64 64 127 19 7 128 (ofL [72624976668147841,580999813345182728,64]) (ofL [1152921504606846975,1152921504606846975,8191]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,0,1,4,3,8,7,5,9,12,6,13,16,15,17,10],[14,89,18,11,97,19,20,21,22,82,68,66,86,142,64,65],[70,71,72,73,24,25,26,31,67,99,112,23,28,29,83,93],[94,95,98,103,108,121,141,43,69,76,81,85,87,96,101,105],[117,123,129,140,143,151,152,194,27,30,33,79,80,92,104,106],[109,111,118,120,124,126,127,128,131,133,134,139,144,145,148,154],[160,161,166,167,172,173,176,177,182,183,189,231,236,32,34,35],[36,74,75,77,78,84,88,90,102,107,110,113,114,119,122,125],[130,132,138,153,156,158,164,165,170,179,185,188,192,193,195,202],[203,205,206,207,229,234,237,37,39,40,41,42,91,100,116,135],[136,137,146,147,150,157,162,168,169,184,186,190,191,197,201,204],[210,215,216,218,223,227,228,232,233,235,239,316,400,413,419,433],[436,440,44,45,115,149,155,159,171,174,175,178,180,187,196,199],[200,208,212,213,214,220,222,224,226,230,238,240,38,47,48,49],[50,51,52,163,181,198,209,211,217,219,225,244,245,246,248,249],[256,257,258,268,281,283,315,318,321,324,325,326,327,331,336,342],[344,348,353,354,356,361,363,373,409,416,441]]
def s28_d_3:=[[w299,w320,w4,w2],[w229,w307,w4,w2],[w113,w29,w33,w1],[w113,w243,w1,w0],[w7,w35,w60,w37],[w7,w106,w60,w0],[w125,w29,w33,w1],[w325,w4,w2,w252],[w146,w3,w33,w18],[w243,w2,w252,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0x530df]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 10 = s28_d_3.length := rfl
def s28_d_4:=[[w140,w106,w3,w2,w0],[w36,w7,w35,w2,w37],[w36,w7,w35,w33,w0],[w36,w7,w29,w33,w1],[w36,w7,w106,w2,w0],[w299,w4,w3,w2,w173],[w27,w16,w268,w4,w3],[w27,w16,w35,w3,w37],[w27,w16,w106,w3,w0],[w27,w29,w3,w33,w18],[w229,w16,w29,w4,w3],[w229,w146,w4,w3,w2],[w96,w7,w4,w60,w0],[w96,w4,w169,w2,w0],[w31,w45,w29,w2,w1],[w179,w4,w108,w1,w0],[w428,w4,w3,w1,w0],[w305,w45,w4,w2,w0],[w131,w16,w4,w1,w0],[w131,w90,w4,w1,w37],[w131,w90,w4,w18,w0],[w131,w4,w2,w1,w37],[w131,w4,w2,w18,w0],[w131,w4,w33,w1,w0],[w430,w4,w2,w1,w0],[w306,w183,w4,w2,w0],[w306,w4,w2,w18,w0],[w307,w146,w4,w2,w1],[w432,w270,w4,w2,w1],[w455,w4,w2,w1,w0],[w113,w16,w4,w1,w0],[w113,w29,w4,w2,w1],[w113,w4,w108,w1,w0],[w113,w4,w2,w1,w0],[w113,w4,w2,w1,w37],[w113,w4,w33,w1,w0],[w7,w470,w4,w1,w0],[w7,w326,w4,w1,w0],[w7,w16,w268,w4,w1],[w7,w16,w35,w1,w37],[w7,w16,w165,w4,w1],[w7,w16,w147,w4,w1],[w7,w16,w338,w1,w0],[w7,w16,w339,w1,w0],[w7,w16,w80,w1,w37],[w7,w16,w238,w1,w0],[w7,w16,w344,w1,w0],[w7,w16,w4,w242,w1],[w7,w16,w4,w1,w94],[w7,w16,w4,w1,w111],[w7,w16,w4,w1,w222],[w7,w16,w4,w1,w285],[w7,w16,w346,w1,w0],[w7,w16,w59,w1,w0],[w7,w16,w106,w1,w0],[w7,w16,w354,w1,w0],[w7,w16,w355,w1,w0],[w7,w16,w157,w1,w0],[w7,w329,w4,w1,w0],[w7,w90,w4,w1,w37],[w7,w90,w4,w18,w0],[w7,w330,w4,w1,w0],[w7,w331,w4,w1,w0],[w7,w35,w4,w60,w0],[w7,w29,w4,w60,w1],[w7,w29,w33,w1,w18],[w7,w478,w4,w2,w1],[w7,w183,w4,w2,w0],[w7,w146,w4,w2,w1],[w7,w165,w4,w33,w1],[w7,w270,w4,w2,w1],[w7,w485,w4,w1,w0],[w7,w4,w108,w1,w0],[w7,w4,w92,w242,w1],[w7,w4,w92,w1,w288],[w7,w4,w367,w1,w0],[w7,w4,w60,w98,w0],[w7,w4,w60,w1,w111],[w7,w4,w60,w1,w0],[w7,w4,w60,w1,w223],[w7,w4,w60,w1,w37],[w7,w4,w60,w18,w0],[w7,w4,w583,w1,w0],[w7,w4,w584,w1,w0],[w7,w4,w2,w1,w173],[w7,w4,w2,w1,w631],[w7,w4,w2,w1,w635],[w7,w4,w245,w1,w111],[w7,w4,w370,w1,w0],[w7,w4,w371,w1,w0],[w7,w4,w33,w1,w111],[w317,w4,w2,w1,w111],[w457,w4,w2,w1,w0],[w318,w16,w29,w4,w1],[w266,w4,w2,w1,w37],[w460,w4,w2,w1,w0],[w105,w90,w4,w1,w0],[w105,w165,w4,w2,w1],[w105,w4,w2,w1,w111],[w461,w4,w2,w1,w0],[w125,w16,w4,w1,w0],[w125,w29,w4,w2,w1],[w125,w147,w4,w2,w1],[w125,w4,w2,w1,w0],[w125,w4,w2,w1,w62],[w125,w4,w2,w1,w37],[w125,w4,w33,w1,w0],[w45,w90,w4,w18,w0],[w45,w29,w2,w33,w1],[w45,w183,w4,w2,w0],[w45,w86,w2,w1,w0],[w45,w4,w2,w614,w0],[w45,w4,w2,w119,w0],[w45,w4,w2,w75,w0],[w45,w4,w2,w252,w0],[w45,w59,w2,w1,w0],[w45,w243,w2,w1,w0],[w320,w4,w2,w1,w173],[w143,w16,w29,w4,w1],[w143,w4,w60,w1,w0],[w325,w4,w108,w2,w1],[w16,w146,w4,w3,w1],[w16,w4,w3,w1,w220],[w35,w4,w3,w2,w220],[w35,w3,w60,w2,w37],[w35,w3,w2,w75,w37],[w29,w4,w108,w2,w1],[w29,w4,w97,w2,w1],[w29,w3,w73,w33,w1],[w29,w3,w33,w1,w48],[w269,w86,w3,w2,w1],[w269,w59,w3,w2,w1],[w146,w4,w3,w2,w18],[w146,w4,w3,w33,w1],[w482,w4,w3,w2,w1],[w86,w3,w2,w1,w173],[w86,w3,w2,w191,w0],[w86,w3,w2,w18,w120],[w86,w97,w2,w1,w0],[w511,w3,w2,w1,w0],[w4,w212,w97,w2,w0],[w4,w523,w3,w2,w0],[w4,w108,w73,w1,w0],[w4,w108,w2,w1,w0],[w4,w108,w2,w1,w37],[w4,w108,w2,w1,w648],[w4,w108,w2,w252,w0],[w4,w532,w2,w1,w0],[w4,w535,w2,w1,w0],[w4,w3,w73,w1,w287],[w4,w3,w73,w1,w120],[w4,w3,w2,w1,w621],[w4,w3,w2,w1,w626],[w4,w3,w2,w1,w627],[w4,w3,w2,w94,w75],[w4,w3,w2,w220,w18],[w4,w3,w2,w75,w222],[w4,w542,w2,w1,w0],[w4,w543,w2,w1,w0],[w4,w97,w2,w1,w94],[w4,w97,w2,w1,w222],[w4,w97,w2,w1,w0],[w4,w97,w2,w1,w287],[w4,w97,w2,w1,w120],[w4,w97,w2,w1,w37],[w4,w97,w2,w75,w0],[w4,w544,w2,w1,w0],[w4,w169,w2,w98,w0],[w4,w169,w2,w1,w94],[w4,w169,w2,w1,w120],[w59,w3,w73,w1,w0],[w59,w3,w2,w1,w173],[w59,w3,w2,w75,w0],[w59,w97,w2,w1,w0],[w106,w3,w60,w2,w0],[w106,w3,w2,w75,w0],[w108,w243,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 10) (nx := s28_x_3) (decHints s28_P 38 [0xdfdd4c7c03cddfb,0x7b00cdc0c6af4c53,0xc5c5ce30dffb0cfb,0x7c5c0cfb6c83cdc0,0x8cdcdd2af6c8c87c]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_4 : 177 = s28_d_4.length := by decide +kernel
def s28_d_5_0:=[[w406,w7,w4,w2,w1,w0],[w407,w7,w4,w2,w1,w0],[w297,w45,w4,w2,w1,w0],[w297,w45,w4,w2,w18,w0],[w122,w96,w7,w4,w2,w0],[w122,w123,w4,w2,w1,w0],[w122,w7,w16,w4,w1,w0],[w122,w7,w35,w4,w2,w0],[w122,w7,w29,w4,w2,w1],[w122,w7,w4,w2,w98,w0],[w122,w7,w4,w2,w1,w285],[w122,w7,w4,w2,w1,w638],[w122,w7,w4,w2,w1,w37],[w122,w7,w4,w2,w18,w0],[w408,w7,w4,w2,w1,w0],[w82,w179,w4,w3,w1,w0],[w82,w7,w16,w4,w1,w0],[w82,w7,w4,w2,w1,w0],[w82,w45,w4,w2,w1,w0],[w82,w29,w4,w3,w2,w1],[w82,w86,w3,w2,w1,w0],[w82,w4,w212,w3,w2,w0],[w82,w4,w3,w73,w1,w0],[w82,w4,w3,w2,w1,w94],[w82,w4,w3,w2,w1,w222],[w82,w4,w3,w2,w1,w0],[w82,w4,w3,w2,w1,w287],[w82,w4,w3,w2,w1,w120],[w82,w4,w3,w2,w1,w37],[w82,w4,w3,w2,w75,w0],[w82,w4,w97,w2,w1,w0],[w82,w59,w3,w2,w1,w0],[w409,w4,w3,w2,w1,w0],[w140,w96,w4,w3,w2,w0],[w140,w7,w4,w2,w1,w0],[w140,w4,w3,w2,w98,w0],[w140,w4,w3,w2,w1,w94],[w140,w4,w3,w2,w1,w120],[w140,w59,w3,w2,w1,w0],[w36,w96,w7,w4,w2,w0],[w36,w7,w16,w4,w1,w0],[w36,w7,w35,w4,w2,w0],[w36,w7,w29,w4,w2,w1],[w36,w7,w4,w60,w1,w0],[w36,w7,w4,w2,w98,w0],[w36,w7,w4,w2,w1,w111],[w36,w7,w4,w2,w1,w223],[w36,w7,w4,w2,w1,w37],[w36,w7,w4,w2,w18,w0],[w36,w7,w4,w245,w1,w0],[w36,w7,w4,w33,w1,w0],[w36,w317,w4,w2,w1,w0],[w36,w105,w4,w2,w1,w0],[w36,w45,w4,w2,w1,w0],[w36,w45,w4,w2,w18,w0],[w36,w143,w4,w2,w1,w0],[w36,w35,w3,w2,w33,w0],[w36,w35,w3,w2,w37],[w36,w145,w3,w2,w1,w0],[w36,w29,w3,w2,w33,w1],[w36,w4,w106,w3,w2,w0],[w36,w4,w3,w2,w625,w0],[w36,w4,w3,w2,w191,w0],[w36,w59,w3,w2,w1,w0],[w36,w106,w3,w2,w0],[w298,w7,w4,w2,w1,w0],[w27,w96,w16,w4,w3,w0],[w27,w179,w4,w3,w18,w0],[w27,w7,w16,w4,w1,w0],[w27,w7,w35,w4,w2,w0],[w27,w7,w29,w4,w2,w1],[w27,w7,w4,w2,w1,w94],[w27,w7,w4,w2,w18,w0],[w27,w45,w4,w2,w1,w0],[w27,w45,w4,w2,w18,w0],[w27,w16,w35,w4,w3,w0],[w27,w16,w29,w4,w3,w1],[w27,w16,w86,w3,w1,w0],[w27,w16,w4,w212,w3,w0],[w27,w16,w4,w3,w98,w0],[w27,w16,w4,w3,w1,w94],[w27,w16,w4,w3,w1,w120],[w27,w16,w4,w3,w1,w37],[w27,w16,w4,w3,w75,w0],[w27,w16,w4,w3,w18,w0],[w27,w16,w59,w3,w1,w0],[w27,w35,w4,w3,w2,w120],[w27,w35,w4,w3,w2,w37],[w27,w35,w4,w3,w33,w0],[w27,w29,w4,w3,w2,w18],[w27,w29,w4,w3,w33,w1],[w27,w269,w4,w3,w2,w1],[w27,w479,w4,w3,w2,w0],[w27,w146,w4,w3,w2,w1],[w27,w86,w3,w2,w18,w0],[w27,w4,w106,w3,w2,w0],[w27,w4,w3,w60,w1,w0],[w27,w4,w3,w73,w1,w0],[w27,w4,w3,w73,w18,w0],[w27,w4,w3,w2,w1,w220],[w27,w4,w3,w2,w1,w173],[w27,w4,w3,w2,w94,w18],[w27,w4,w3,w2,w75,w0],[w27,w4,w3,w2,w48,w0],[w27,w4,w3,w2,w191,w0],[w27,w4,w3,w2,w18,w120],[w27,w4,w3,w2,w18,w37],[w27,w4,w3,w602,w1,w0],[w27,w4,w3,w33,w1,w94],[w27,w4,w3,w33,w18,w0],[w27,w4,w97,w2,w1,w0],[w27,w4,w169,w2,w1,w0],[w27,w59,w3,w2,w18,w0],[w301,w16,w4,w3,w1,w0],[w229,w29,w4,w3,w2],[w177,w35,w4,w3,w2,w0],[w177,w29,w4,w3,w2,w1],[w177,w4,w3,w2,w1,w615],[w177,w4,w3,w2,w18,w0],[w96,w7,w16,w4,w1,w0],[w96,w86,w4,w3,w2,w0],[w96,w4,w3,w60,w2,w0],[w96,w4,w3,w2,w75,w0],[w414,w45,w4,w2,w1,w0],[w31,w45,w4,w2,w1,w0],[w31,w29,w3,w2,w1,w18],[w231,w7,w4,w2,w1,w0],[w231,w16,w3,w2,w1,w0],[w179,w45,w4,w2,w1,w0],[w305,w4,w3,w2,w18,w0],[w123,w124,w4,w2,w1,w0],[w123,w7,w29,w4,w2,w1],[w123,w7,w4,w138,w1,w0],[w123,w7,w4,w2,w1,w37],[w429,w7,w4,w2,w1,w0],[w131,w7,w4,w2,w1,w0],[w131,w90,w4,w2,w1,w0],[w131,w90,w4,w1,w0],[w131,w4,w2,w1,w0],[w124,w205,w4,w2,w1,w0],[w124,w263,w4,w2,w1,w0],[w124,w7,w16,w4,w1,w0],[w124,w7,w29,w4,w2,w1],[w124,w7,w4,w92,w1,w0],[w124,w7,w4,w242,w2,w1],[w124,w7,w4,w2,w1,w288],[w124,w7,w4,w2,w1,w37],[w309,w7,w29,w4,w2,w1],[w309,w7,w4,w2,w1,w0],[w435,w7,w4,w2,w1,w0],[w205,w7,w16,w4,w1,w0],[w205,w7,w4,w2,w1,w37],[w205,w7,w4,w2,w18,w0],[w453,w7,w4,w2,w1,w0],[w454,w7,w4,w2,w1,w0],[w113,w7,w4,w2,w1,w0],[w113,w45,w4,w2,w1,w0],[w113,w4,w73,w2,w1,w0],[w113,w4,w2,w1,w18,w0],[w113,w4,w2,w1,w0],[w263,w7,w16,w4,w1,w0],[w7,w267,w16,w4,w1,w0],[w7,w327,w16,w4,w1,w0],[w7,w16,w35,w4,w1,w0],[w7,w16,w29,w4,w2,w1],[w7,w16,w29,w4,w1],[w7,w16,w29,w4,w1,w0],[w7,w16,w22,w4,w1,w0],[w7,w16,w80,w4,w1,w0],[w7,w16,w239,w4,w1,w0],[w7,w16,w4,w212,w1,w0],[w7,w16,w4,w349,w1,w0],[w7,w16,w4,w110,w1,w0],[w7,w16,w4,w98,w1,w0],[w7,w16,w4,w1,w75,w0],[w7,w16,w4,w1,w18,w0],[w7,w16,w4,w1,w37],[w7,w328,w4,w1,w0],[w7,w90,w4,w2,w1,w0],[w7,w90,w4,w1,w0],[w7,w35,w4,w2,w1,w37],[w7,w35,w4,w33,w1,w0],[w7,w29,w22,w4,w2,w1],[w7,w29,w184,w4,w2,w1],[w7,w29,w4,w2,w1,w18],[w7,w29,w4,w33,w1],[w7,w165,w4,w2,w1],[w7,w147,w22,w4,w2,w1],[w7,w147,w4,w2,w1],[w7,w338,w4,w2,w1,w0],[w7,w339,w4,w2,w1,w0],[w7,w185,w4,w2,w1,w0],[w7,w80,w4,w2,w1,w37],[w7,w80,w4,w2,w18,w0],[w7,w80,w4,w33,w1,w0],[w7,w238,w4,w2,w1,w0],[w7,w86,w4,w2,w1,w0],[w7,w344,w4,w2,w1,w0],[w7,w4,w346,w2,w1,w0],[w7,w4,w59,w2,w1,w0],[w7,w4,w106,w2,w1,w0],[w7,w4,w354,w2,w1,w0],[w7,w4,w355,w2,w1,w0],[w7,w4,w242,w2,w1],[w7,w4,w110,w2,w18,w0],[w7,w4,w283,w1,w0],[w7,w4,w60,w2,w1,w0],[w7,w4,w60,w1,w0],[w7,w4,w73,w2,w1,w0],[w7,w4,w2,w157,w1,w0],[w7,w4,w2,w1,w94],[w7,w4,w2,w1,w377,w0],[w7,w4,w2,w1,w619,w0],[w7,w4,w2,w1,w75,w0],[w7,w4,w2,w1,w111],[w7,w4,w2,w1,w48,w0],[w7,w4,w2,w1,w191,w0],[w7,w4,w2,w1,w18,w37],[w7,w4,w2,w1,w285],[w7,w4,w33,w1,w18,w0],[w318,w29,w4,w2,w1],[w266,w4,w2,w157,w1,w0],[w266,w4,w2,w1,w0],[w105,w35,w4,w2,w1,w0],[w105,w29,w4,w2,w1],[w105,w80,w4,w2,w1,w0],[w105,w4,w2,w1,w18,w0],[w125,w22,w4,w2,w1,w0],[w125,w4,w2,w1,w48,w0],[w125,w4,w2,w1,w0],[w319,w4,w2,w1,w191,w0],[w319,w4,w2,w1,w0],[w45,w16,w4,w2,w1,w0],[w45,w29,w4,w2,w1],[w45,w29,w4,w2,w1,w18],[w45,w22,w4,w2,w1,w0],[w45,w80,w4,w2,w18,w0],[w45,w4,w108,w2,w1,w0],[w45,w4,w110,w2,w18,w0],[w45,w4,w73,w2,w1,w0],[w45,w4,w2,w592,w1,w0],[w45,w4,w2,w33,w1,w0],[w45,w4,w2,w1,w18,w37],[w45,w4,w2,w1,w95,w0],[w45,w4,w2,w1,w286,w0],[w45,w4,w2,w1,w37],[w143,w16,w4,w1,w0],[w143,w29,w4,w2,w1],[w143,w4,w2,w1,w18,w0],[w462,w4,w2,w1,w18,w0],[w267,w4,w3,w2,w75,w0],[w326,w4,w3,w2,w1,w0],[w16,w90,w4,w3,w1,w0],[w16,w268,w4,w3,w2,w1],[w16,w35,w3,w2,w1,w37],[w16,w29,w184,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 177) (nx := s28_x_4) (decHints s28_P 826 [0xb3b68076f8086f9b,0x36f663660b336061,0xf854f363398f0f3f,0xa30df0b3060bb30d,0xd0f78f8930df0b0,0x311f6863367ba8f,0x3809b314f050f5d3,0x817f701b3bc2fe4f,0xa5f547f65f45f55f,0x67f87f897f89f1cc,0x9f703faf0a9f8c9f,0xf99f8ba7f789f8bd,0xf195f13f708b7f77,0x1c9fd9f95f3b5fa9,0x723e9f13fa5fb5f,0x55f67f77f0802c3c,0xfd1f04f044ffbed0,0x1dcc1f0f1f4c0cb1,0xda0f080fbd90f22f,0xf4c0b12f0890f00b,0x42f0b0fa0f02c122,0x1b3bb6f0b8f0dc0c,0x495460c40b0e2f16,0x3f94c953f55405f4,0xe52252553f5dc405,0x553ff9f3ce0fe0f0,0x3f55e0ffbe0f553f,0xc050f67c28002f15,0x3be8fe4f310864ff,0x25cf4f46c23b2f1b,0xc29f43126cf6f455,0x8c427f5b8c039f46,0x37f57350c0f35f75,0xdf7af1a5f157c3c,0xaf050049fe7f00f3,0x35059f3187f113f1,0x107beaf0478f037f,0xf97fa7f45fb5f38c,0x5b0050573f2c7fd7,0x3107c5f0063f0e05,0x283f51f71f30fa1f,0xdf69b0f7fedf9f0,0x2f94f61b3b6f8fd3,0x2c193f593f1b3b6b,0x1b3bb2f9b60b6801,0xb93135b931fd201f,0xfeb10f0e636687b7,0xb10f660b60b3d6a3,0x39b0b60b00f61ce,0x7b3361f00e3c30df,0x366f74f135b5bdb,0x5b88f7b874f5b66f,0x4f26f46f8062e87b,0x56f9832d3af3e3f2,0xec85f20f375f320f,0x41f81f8b8b6d7d5d,0x2e05b5b8808d0ad3,0x31f0b0feb340f011,0xad2cd3f0eb3db09d,0xd9d1e07b7b88b35d,0x66368011330e0db8,0xb60b60f691f11633,0x5b6d80db00c4c8d0,0xf0db0e095b5b70f,0xf031fe1f0066dc7,0x1f308b140f1e0804,0x800b6e3f80346f14,0x1c9df1f60f000f7b,0x1f044f10f3d1f91f,0x1616351f6034f1e,0x6136ff3f8036168,0xf18fb71f80150f8,0xf026f10b24f9b003,0x61f5b008808b1881,0xf11338030f84f0e3,0xed80fc1f12fb1f22,0xfc00810bad39b3cc,0x4f42f882c9b832f,0x87b7d00834d39b00,0xf3ec896f98f1af8,0xf9b1b3a6f1e08007,0xf1b3f31e01ba4f85,0x2fc6fb4f3662f052,0xd6fb4fd4f85f9b37,0xbcaf4d83b6863c4f,0x6c2f5d6683b83b83,0x893f92f3b1b07f6d,0x20fa2fd8fc3f1b3b,0xcfd31b3b609f619f,0x2f79f6ec85f75f3c,0xdb9fdd0df82f1b89,0x13b3b1e1b83b69f7,0x6382fd2f2e0d2f01,0x5cd3f0eb30f065f3,0x6c8df2f0]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1:=[[w16,w29,w4,w3,w369,w1],[w16,w29,w4,w3,w1,w95],[w16,w165,w4,w3,w2,w1],[w16,w234,w4,w3,w1,w0],[w16,w147,w4,w3,w2,w1],[w16,w184,w4,w3,w1,w0],[w16,w185,w4,w3,w1,w0],[w16,w80,w3,w2,w1,w37],[w16,w238,w3,w2,w1,w0],[w16,w86,w3,w2,w1,w0],[w16,w4,w524,w3,w1,w0],[w16,w4,w3,w73,w1,w0],[w16,w4,w3,w2,w1,w94],[w16,w4,w3,w2,w1,w111],[w16,w4,w3,w2,w1,w222],[w16,w4,w3,w1,w119,w0],[w16,w4,w3,w1,w48,w0],[w16,w4,w3,w119,w0],[w16,w4,w97,w2,w1,w0],[w16,w4,w41,w1,w0],[w16,w4,w187,w2,w1,w0],[w16,w4,w578,w2,w1,w0],[w16,w59,w3,w2,w1,w0],[w16,w106,w3,w2,w1,w0],[w16,w3,w2,w157,w1,w0],[w329,w4,w3,w2,w1,w0],[w90,w4,w3,w2,w1,w37],[w90,w4,w3,w2,w18,w0],[w90,w4,w3,w33,w1,w0],[w90,w4,w3,w1,w37],[w90,w4,w3,w18,w0],[w330,w4,w3,w2,w1,w0],[w331,w4,w3,w2,w1,w0],[w35,w22,w3,w2,w1,w37],[w35,w22,w3,w33,w1,w0],[w35,w4,w3,w60,w2,w0],[w35,w4,w3,w2,w119,w0],[w35,w4,w3,w2,w75,w0],[w35,w4,w41,w2,w1,w0],[w477,w4,w59,w3,w2,w1],[w145,w29,w4,w3,w2,w1],[w145,w3,w2,w1,w18,w0],[w29,w335,w4,w3,w2,w1],[w29,w22,w3,w33,w1],[w29,w184,w4,w3,w33,w1],[w29,w4,w59,w3,w2,w1],[w29,w4,w3,w60,w2,w1],[w29,w4,w3,w73,w2,w1],[w29,w4,w3,w2,w1,w119],[w29,w4,w3,w2,w1,w75],[w29,w4,w3,w2,w1,w48],[w29,w4,w3,w2,w119],[w29,w4,w41,w2,w1],[w29,w3,w2,w33,w1,w18],[w183,w4,w3,w2,w18,w0],[w183,w4,w3,w2,w0],[w146,w4,w3,w2,w1],[w165,w4,w3,w2,w33,w1],[w270,w4,w3,w2,w1],[w234,w4,w3,w1,w0],[w207,w4,w3,w2,w1,w62],[w334,w4,w3,w2,w1,w0],[w147,w4,w3,w2,w1,w48],[w335,w4,w3,w2,w1],[w22,w4,w3,w283,w1,w0],[w22,w4,w3,w2,w1,w94],[w22,w59,w3,w2,w1,w0],[w22,w106,w3,w2,w1,w0],[w22,w3,w2,w157,w1,w0],[w502,w4,w3,w2,w1,w0],[w185,w4,w3,w2,w1,w379],[w185,w4,w3,w2,w1,w37],[w185,w4,w3,w33,w1,w0],[w503,w4,w3,w2,w1,w0],[w86,w4,w3,w2,w98,w0],[w86,w4,w3,w2,w1,w94],[w86,w4,w3,w2,w1,w120],[w86,w3,w2,w1,w18,w0],[w271,w3,w2,w1,w18,w0],[w4,w59,w3,w2,w1,w94],[w4,w59,w3,w2,w1,w0],[w4,w59,w3,w2,w1,w120],[w4,w59,w3,w2,w1,w37],[w4,w59,w3,w2,w1,w645],[w4,w516,w3,w2,w1,w0],[w4,w108,w2,w1,w18,w0],[w4,w108,w2,w1,w0],[w4,w3,w110,w2,w75,w0],[w4,w3,w110,w2,w48,w0],[w4,w3,w110,w2,w18,w37],[w4,w3,w367,w2,w1,w0],[w4,w3,w60,w2,w98,w0],[w4,w3,w60,w2,w1,w111],[w4,w3,w60,w2,w1,w0],[w4,w3,w60,w2,w1,w223],[w4,w3,w60,w2,w1,w37],[w4,w3,w60,w2,w18,w0],[w4,w3,w60,w1,w95,w0],[w4,w3,w581,w2,w1,w0],[w4,w3,w73,w2,w1,w0],[w4,w3,w73,w2,w1,w37],[w4,w3,w73,w33,w1,w0],[w4,w3,w73,w1,w95,w0],[w4,w3,w73,w1,w286,w0],[w4,w3,w2,w245,w1,w111],[w4,w3,w2,w598,w1,w0],[w4,w3,w2,w370,w1,w0],[w4,w3,w2,w157,w1,w37],[w4,w3,w2,w371,w1,w0],[w4,w3,w2,w33,w1,w111],[w4,w3,w2,w98,w75,w0],[w4,w3,w2,w1,w220],[w4,w3,w2,w1,w620,w0],[w4,w3,w2,w1,w75,w0],[w4,w3,w2,w1,w75,w37],[w4,w3,w2,w1,w623,w0],[w4,w3,w2,w1,w48,w0],[w4,w3,w2,w1,w48,w62],[w4,w3,w2,w1,w48,w37],[w4,w3,w2,w1,w173],[w4,w3,w2,w119,w18,w0],[w4,w3,w2,w75,w18,w0],[w4,w3,w33,w1,w48,w0],[w4,w97,w2,w1,w18,w0],[w4,w97,w2,w1,w0],[w4,w41,w2,w1,w18,w0],[w4,w278,w2,w1,w18,w0],[w4,w549,w2,w1,w18,w0],[w4,w187,w2,w33,w1,w0],[w4,w187,w2,w1,w37],[w4,w187,w2,w18,w0],[w4,w169,w2,w1,w0],[w59,w3,w2,w1,w18,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 177) (nx := s28_x_4) (decHints s28_P 360 [0x140f31fd2f63fa6f,0x87f5d1151f9d07b1,0xb4f14f5a9f04ffc5,0x40115d47f95f4011,0x7f7f150f13f1ebeb,0x900f834fad17c71f,0x52f610f91f61c60f,0xdf5730df950e43d9,0x5d8f64422a3f6730,0x244a1f244f2b3f35,0x100e7ff2fb1f05f,0x7080e0425f04490e,0xf825f6d815f5c1f4,0xf70f0042e040e0c4,0x6a2f6c3f515f8c92,0x30df00d1f644546b,0x9ff4f27f73f516f8,0xe1f45564f830df53,0x44c5f521f90062f6,0x40e072f8140f1f9,0xaf0770573c7daf70,0x58c7f59f0203f00a,0xf50058bd7f49f700,0xf7070e7fe8fc0f37,0x75f637735f707035,0xf07f69fcd0af01f,0xb3e6fbafcd57f9b2,0x5f90f2cbd80f02f7,0xb304d3e2f22f12f0,0x8a0f11fec15f7d89,0x4f851b0f194f3b8f,0xb6f842f7c8f384fa,0xaf007729feaff6f0,0x28af30f2f1e02af2,0xd6f804c6f8b82f30,0x3dd59af832f87755,0x63d4f25f11c2fb2f,0x9b94f39bcd17fb7f,0x950e4b3f610f49b3,0x644226af56af900f,0x3f663e455c3f61c,0xa5fe4f183f]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := (s28_d_5_0 ++ s28_d_5_1)
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append s28_l_5_0 s28_l_5_1)
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 389 = s28_d_5.length := by decide +kernel
def s28_d_6:=[[w122,w7,w4,w2,w1,w0],[w82,w27,w4,w3,w2,w1,w0],[w82,w16,w4,w3,w2,w1,w0],[w82,w4,w3,w2,w1,w18,w0],[w82,w4,w3,w2,w1,w0],[w140,w27,w4,w3,w2,w1,w0],[w140,w4,w3,w2,w1,w0],[w36,w27,w4,w3,w2,w1,w0],[w36,w96,w4,w3,w2,w0],[w36,w7,w4,w2,w1,w0],[w36,w16,w4,w3,w2,w1,w0],[w36,w35,w4,w3,w2,w0],[w36,w29,w4,w3,w2,w1],[w36,w4,w3,w60,w2,w1,w0],[w36,w4,w3,w2,w245,w1,w0],[w36,w4,w3,w2,w33,w1,w0],[w36,w4,w3,w2,w98,w0],[w36,w4,w3,w2,w1,w111],[w36,w4,w3,w2,w1,w18,w0],[w36,w4,w3,w2,w1,w95,w0],[w36,w4,w3,w2,w1,w223],[w36,w4,w3,w2,w1,w37],[w36,w4,w3,w2,w18,w0],[w298,w4,w3,w2,w1,w0],[w27,w96,w4,w3,w2,w0],[w27,w7,w4,w2,w1,w0],[w27,w16,w4,w3,w2,w1,w0],[w27,w16,w4,w3,w1,w0],[w27,w35,w4,w3,w2,w0],[w27,w29,w4,w3,w2,w1],[w27,w22,w4,w3,w2,w1,w0],[w27,w86,w4,w3,w2,w1,w0],[w27,w4,w59,w3,w2,w1,w0],[w27,w4,w3,w2,w98,w0],[w27,w4,w3,w2,w1,w94],[w27,w4,w3,w2,w1,w18,w0],[w27,w4,w3,w2,w1,w120],[w27,w4,w3,w2,w1,w37],[w27,w4,w3,w2,w18,w0],[w27,w4,w3,w33,w1,w0],[w301,w4,w3,w2,w1,w0],[w177,w4,w3,w2,w1,w0],[w96,w7,w4,w2,w1,w0],[w96,w16,w4,w3,w2,w1,w0],[w96,w22,w4,w3,w2,w1,w0],[w31,w16,w4,w3,w1,w0],[w31,w35,w4,w3,w2,w1,w0],[w31,w29,w4,w3,w2,w1],[w31,w4,w3,w2,w1,w18,w0],[w231,w4,w3,w2,w1,w0],[w179,w4,w3,w2,w1,w18,w0],[w123,w7,w4,w2,w1,w0],[w124,w7,w4,w2,w1,w0],[w205,w7,w4,w2,w1,w0],[w263,w7,w4,w2,w1,w0],[w7,w16,w4,w2,w1,w0],[w7,w16,w4,w1,w0],[w7,w35,w4,w2,w1,w0],[w7,w29,w4,w2,w1],[w7,w29,w4,w2,w1,w0],[w7,w22,w4,w2,w1,w0],[w7,w80,w4,w2,w1,w0],[w7,w239,w4,w2,w1,w0],[w7,w4,w110,w2,w1,w0],[w7,w4,w2,w98,w1,w0],[w7,w4,w2,w1,w18,w0],[w7,w4,w2,w1,w37],[w7,w4,w33,w1,w0],[w105,w4,w2,w1,w0],[w45,w4,w2,w1,w18,w0],[w45,w4,w2,w1,w0],[w143,w4,w2,w1,w0],[w267,w16,w4,w3,w2,w1,w0],[w327,w16,w4,w3,w2,w1,w0],[w16,w35,w4,w3,w2,w1,w0],[w16,w29,w4,w3,w2,w1],[w16,w29,w4,w3,w2,w1,w0],[w16,w22,w4,w3,w2,w1,w0],[w16,w22,w4,w3,w1,w0],[w16,w80,w4,w3,w2,w1,w0],[w16,w239,w4,w3,w2,w1,w0],[w16,w4,w212,w3,w2,w1,w0],[w16,w4,w349,w3,w2,w1,w0],[w16,w4,w3,w110,w2,w1,w0],[w16,w4,w3,w2,w98,w1,w0],[w16,w4,w3,w2,w1,w75,w0],[w16,w4,w3,w2,w1,w18,w0],[w16,w4,w3,w2,w1,w37],[w16,w4,w3,w1,w95,w0],[w328,w4,w3,w2,w1,w0],[w90,w4,w3,w2,w1,w0],[w90,w4,w3,w1,w0],[w35,w22,w4,w3,w2,w1,w0],[w35,w4,w3,w2,w33,w1,w0],[w35,w4,w3,w2,w1,w37],[w145,w4,w3,w2,w1,w0],[w29,w22,w4,w3,w2,w1],[w29,w22,w4,w3,w2,w1,w0],[w29,w184,w4,w3,w2,w1],[w29,w4,w3,w2,w369,w1],[w29,w4,w3,w2,w33,w1],[w29,w4,w3,w2,w1,w18],[w29,w4,w3,w2,w1,w95],[w165,w4,w3,w2,w1],[w207,w22,w4,w3,w2,w1,w0],[w147,w22,w4,w3,w2,w1],[w147,w22,w4,w3,w2,w1,w0],[w147,w4,w3,w2,w1],[w22,w4,w3,w110,w2,w1,w0],[w22,w4,w3,w2,w98,w1,w0],[w22,w4,w3,w2,w1,w48,w0],[w22,w4,w3,w2,w1,w18,w0],[w22,w4,w3,w2,w1,w62],[w22,w4,w3,w2,w1,w37],[w22,w4,w3,w33,w1,w0],[w499,w4,w3,w2,w1,w0],[w184,w4,w3,w2,w1,w0],[w500,w4,w3,w2,w1,w0],[w185,w4,w3,w2,w1,w0],[w80,w4,w3,w2,w33,w1,w0],[w80,w4,w3,w2,w1,w37],[w80,w4,w3,w2,w18,w0],[w238,w4,w3,w2,w1,w0],[w86,w4,w3,w2,w1,w0],[w271,w4,w3,w2,w1,w0],[w4,w59,w3,w2,w1,w0],[w4,w106,w3,w2,w1,w0],[w4,w525,w3,w2,w1,w0],[w4,w526,w3,w2,w1,w0],[w4,w3,w110,w2,w1,w37],[w4,w3,w110,w2,w18,w0],[w4,w3,w283,w2,w1,w0],[w4,w3,w60,w2,w1,w0],[w4,w3,w73,w2,w1,w18,w0],[w4,w3,w73,w2,w1,w0],[w4,w3,w2,w590,w1],[w4,w3,w2,w597,w0],[w4,w3,w2,w599,w1],[w4,w3,w2,w157,w1,w0],[w4,w3,w2,w33,w1,w18,w0],[w4,w3,w2,w1,w119,w0],[w4,w3,w2,w1,w94],[w4,w3,w2,w1,w75,w0],[w4,w3,w2,w1,w111],[w4,w3,w2,w1,w48,w0],[w4,w3,w2,w1,w191,w0],[w4,w3,w2,w1,w18,w95,w0],[w4,w3,w2,w1,w18,w286,w0],[w4,w3,w2,w1,w18,w37],[w4,w3,w2,w119,w0],[w4,w3,w603,w1,w0],[w4,w41,w2,w1,w0],[w4,w548,w2,w1,w0],[w4,w550,w2,w1,w0],[w4,w187,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 389) (nx := s28_x_5) (decHints s28_P 3534 [0x501df3c601df4c36,0x863f0e073f833636,0xb1e3633dd3a11df,0xc337ced6c83f5c33,0x5072f62f3e8f4fb8,0xf4cf210f16fa3f6d,0x4de41df02cf3251d,0xbb1df4c1df11f00f,0x1f1cebcd52b1fcf6,0xcb1dfcd5d318f6d0,0x48f4d38f1c33cdcd,0xd21f77b3f0e0c3f7,0xf5082f52f6bfdcd3,0x43490e426f30f4d3,0x47740e04458f428f,0xf16b1149bec7d93e,0xcb5cb4b1f502d52,0xf4f9be0fe0f2250e,0x2255c1f91f5500cb,0x4ccb55cb8de0f5cb,0xf0e104f7d6687f33,0xabfcf01dfe01dfe3,0x611df851f0e0f3f8,0xf640ffc631f14f66,0x14f51df8d9d41f61,0x771df2431fd41df0,0x524244361df44622,0x40f644ad54481f64,0x48490e4a71df54,0xe460f554554e61df,0x91dfecf44141f951,0xf028f14e3fc91dfe,0x1df1498f604f8a1d,0x4f60f81fda1df0aa,0xb91dfec662236f61,0xcb2a1f50e0cb244f,0x48490e4525cb9d65,0x5454c91df48a1df,0x52b25551f94450e4,0x1141a1df150f60e2,0xe424f634f425048f,0x2b4e91df0048b490,0xcb9f3f94450e4754,0xf91df0048490e40e,0xf954ad50e45542b4,0x2ecf449220ecb961,0x571f9fc944224412,0x2a91df1143464225,0x70e4227740e0441e,0xdfe6f9b1010170f6,0x8f50e022e20dfe20,0x5054f0225110335c,0x701df7d1e30050e0,0x6f2e00e16401dffd,0xf64f13313211df04,0xb000e16f1f0e1f56,0x1df0941df4cf2426,0x21164ff0f1272fc4,0xf0f4bda8f424208f,0x6f21112f22f11f0f,0x80f76f02f32f22c8,0x6644294f54f90f33,0x21212322d2596f22,0x7e1f65a0f02fb0f5,0xdf47755871df5a6f,0x5585af5af843dd61,0xf584f80f42f551e0,0x6b2450055b5f1f5a,0xf0f181df04281df2,0x1dfa3f418f50282f,0x21213f8fb81dfc8,0x91df46dd3fa4fbd5,0x2121b2fa8ff81df1,0x202266a81dfec50,0x200502c6f90f051e,0xff81df26f0200113,0x584af4af8b81df10,0x4f5c4f12f92f2e05,0x50051af546f4af5b,0x6b14d81df4c1df05,0xf162f2266f3252b1,0xbc81df16f191df30,0xe058b630df630df8,0xf096fd6f22f07050,0x2e050078f78f00b8,0xaf3af8421f291df4,0xfa1df08af5e0583,0xb7b0e05a0fd4f76f,0xd4a4fb2f42e05007,0xfd6f168f114222d2,0x84fd4f2232fa2fc4,0xb6f74f332d356f2d,0xe1d8f334455d1f11,0xfa2f1f0f3392f00,0x4000e12331142f0b,0xe23663420f491df,0x70c2f07071100211,0xf0e21e0220700606,0xaf2e03e11e326b18,0x31119f0e4fd2f709,0x1df8daf33800113,0xdf080e100301df88,0x8fb0b060600d01,0xe061e0808d0be2f,0xf751dfbbf7061df7,0x54fe2f072f6f841d,0xf14381df47981df4,0xf341df1709b2081d,0xe1351df3141b71d,0xf403e1151dff41df,0xbc29cf6661dfd71d,0x40f71dfa61df045,0xdf1e08800471df90,0x49005500371df071,0x6db1df004f2f0400,0x3f2f52b9a1df268f,0x128f11434642205f,0x467740e044110e24,0xf6550e40e24217f4,0x8f268f6fb1df5207,0xf01f1d1f15f352b3,0x11df61d339f0e3c0,0xdd3e3c0f800863c3,0xe3c0f35f27fbb1e3,0x64c411df6bb385f0,0xb01df869f0e0baf8,0x347f355f0e3c0f33,0xdf63675f57f65f2e,0x633ac36ef0df6901,0xf99f3362e355f800,0x8000b6330b67f677,0x68b08df0df8a01df,0xb303347f03680b,0x4e380e080c9f030e,0x6fd511df6103f0e1,0x13fb7f02e103f1e0,0x65f33bb1010164f1,0xc399f33bb3365f33,0x9ffaf0e1300c9f35,0xfe7f00d9fa5f11ff,0xf0d7fa7f31ff7fc7,0x2f00b5f95fe9f00a,0x6ab66c0e6389f36e,0x1bf8000e6ff0df11,0xf60b0bf640f66a7f,0x5f5b75f8caf5b8e1,0xe00b7c5b0b0e85b3,0xf0b80b87f0df0080,0xf0b95fb7f04bf02b,0x380f1f00b0b41f3b,0x110e0800808379f,0x86e08e9f008680b6,0x6bb103f0e14e3800,0xbf0df2e067d711df,0x2bf003f1e1cf0df0,0xd0e6345f649f3636,0xf0df2f0df60e1660,0xbfaf0df860e01e63,0x60b5bf0e66bfc7f7,0x80e12e083aaf380b,0x9c08680b61f0df0,0xdf63312e380e0d7f,0x68bf13f1607f111,0xe0116111e00e160b,0xf0808c6393f36060,0x9d6670f811df6b5,0xf0e61e063e010108,0xc397fb9feaf83f77,0xbff7fabf3eb1df33,0x8bf3bf9bf0e6fc66,0xfc0d1fd1011df56f,0xb07b27f7b57f8008,0xaf8e07bed7b67f08,0x9c00bf61f9bf5bf0,0x11e01e31313e3ce0,0x1bf14fabf7bf1bb,0xe11e31e05e14bf2e,0xf121df1e11e01e33,0xf2e0f11df36f221d,0x1dfb9f1e05e1021d,0xf6c21df366dcab59,0xfa21df231df0e671,0x31dff21df74fe21d,0x3b1b71f50f15feb4,0x97fa9f66abab1b3b,0x1dfd21df29f031df,0x1b3b3b1b60cab669,0x1df05f131dfb21df,0x1df3b1b650fab682,0x31df6921df1b3b53,0x1b61b3b3b1b666f3,0x11e01e33e11e31b6,0x24f831df6631df2e,0xb1e05e1731df2e06,0xfaf2a31df0cf5cf6,0xf16b12d9f70fbf00,0xfa7fcbf0cf12561d,0x5448dbdb81e0a702,0xf041df0053d171df,0xfb7f0edb0404f31d,0x7007101080fdbf95,0x11ebf011e9f0fbf1,0x31e43cf494e103f9,0x8f13451dfaa1df44,0xdb0c7f1cf241df00,0x3551df00f248fd7f,0x2ca5fd31df008f1,0x91df26b28f2e7f07,0xf2f0f13f17f5cf27,0x702ea1df220f0b1d,0xda31df90fc2f1b5f,0x122fcf4186ff9f24,0xf32f821df3f7f16b,0x504888f88f80012c,0x7b7b1e0521f2b1df,0xf0e0dbcbf1cf0e04,0x11e076f0e00af088,0x3dbf0141a41df221,0x101f0f631df13113,0x110255204388301,0x501f0df08007004,0x45f659f633641140,0x46cf470072110e23,0x65a51df2b51df08f,0x51e23f0df2f0df3e,0xf1e6408f6cf4521e,0xf2264641e51e2637,0x54d51df540e2e51d,0x9a1df52e21e61e25,0x81df17cf8cf5bc42,0x1bf81f8cf18f1128,0x2b5e4f2b0ff11df6,0x44781df00585d0f5,0xbf7cfd0fd0fbc007,0xf0bfd0f55ad5454c,0x11bc5a0f5bcbc5d0,0x1e026b48f21e11e3,0x1df1e034facf1133,0x484944e011331186,0xbcf0454271df4db,0x7873e0700402bf94,0xe5771e800a475070,0xdf1e8f31dfc61df1,0x7070e077800557f0,0x808a004041df05,0x500c11df0800808,0x61df1e009f500550,0xbcf045b5ba007c,0xbf05b0060fccf0db,0xe0021df05b008084,0x7552b5019f0542f0,0xf0e5454f2fccfa70,0x5f8d5f85d5f3bfd5,0x5921dfa21dfd5f8d,0x4403d0f61df84f,0x861df004dbf05007,0x1df05b0080855b00,0x7477074051e05073,0x4971df464641e25e,0xaf0df2e61e2241df,0xe05c71df4258f5e2,0x1df4ebf484940041,0xbf0df940049454e7,0x2e7002e74772e040,0x885454ebf0048484,0xf20502e5cf0df800,0x81df502891df2438,0x70ec2243b1df2144,0xe71df5b1df2443cf,0x52bd71df42321df3,0x4048b49400b21df3,0x94704c71df45b1df,0x40484945e04040e0,0x94f71df04546b1df,0x43114e047cf440e0,0x3404ab1dfb71df14,0xe1bcf04008cf4144,0x42e024521e134341,0xe1040054113470,0x1100255207388310,0x70080870fbf0707,0xe21e134341173e05,0x1402211347042e01,0x10e2366316b18f0e,0xdf7750e0681df721,0xdf65781df0cf881,0xdf6cf130c1df22ff,0xdf67bf4971df0f51,0xb8441c1df91e4121,0x51dfa51df40e0448,0xf449a71dfc5f454d,0xc5f95bf950e4541c,0x2e22c1df6242c5f5,0x671df2e51dfb51df,0x6bf644541e2771df,0x143480e455c21df6,0x40e0422002951df1,0x871e45841df44822,0x443c1df91e4301df,0x240e140e24114233,0x41df1e497740e044,0x401df91e4d81df49,0xe1343411e6fa81df,0x47042e02458f2142,0x141e04e81df41e13,0x281dff5ff5f6d6b1,0x291dfb1f4c1df4cf,0x1123f5ff5f3d61df,0xdf0e0391df721122,0x877701dff5f77761,0x91f55751df381df8,0xdf38830e7bc7c1f5,0x200bc025bbf11581,0x58801df8270e0bc2,0x1331157bc7c8f578,0xe01e21e11e350221,0x331120e123117052,0x21e11e3707005511,0x7113011072e0255,0xf5055dcf54ba1df4,0x56e05007b50058d0,0xbf6265dcf22420e0,0x5f22d2e21df33638,0xfbbf4ca1df455112,0xf08008383700081d,0x502112100107d01d,0x361dfecf44121200,0xf3e5f3e61dff91df,0x44f01dfe01df1ee5,0x1a1df700716b48f1,0xcb9f6f4fb91df52f,0xa1dfb6f142f21dfc,0xf2cf5a1df21211c7,0x3cc3cc3f61df4a1d,0xdf0ecc97fdd0dfcc,0x71458f16b1c011,0x37af7af62f6a1df7,0x3e11e272e01e11e,0x341e27e10e23221e,0x23e152e01e21e134,0x134341e25e11e01e,0x1e03e1545472e01e,0x481df661e05e11e3,0x60e5ba1df51e25cf,0xd11df636363111df,0x212216b138fe11df,0x1df6abfccf700712,0x5a1dfa2f131df322,0xf41df116b12d2f21,0x1df024249cf468f4,0x1e85e07e15e31107,0x71e5c41df00181df,0xdf800880e77b1df7,0x70705051e71e5211,0x212561dffcf00770,0xdf06f171df2b1df1,0x6f306f306f06f511,0xb14128f72f791df0,0x47007f6fea1df4d6,0x4d41df4da1df4848,0x11df2e8774074545,0x1df5e71e51e71e56,0x6b1df2121443cfab,0x43f711df43f271df,0xf43f343f343f343f,0x2f891df521df421d,0xe270074416b138f8,0xdf60e72b70e2a1f0,0x621df63636326811,0x2a1dfc6f267721df,0x22a1f3e272b120f1,0xacfe81df770e02b7,0xa1df831df6331df3,0xf3acf6b1158f2d16,0x17a1df931df6431d,0xbf23f2e54546bd2f,0x23f8b23f823f23f9,0x2b531df231df23f8,0x1f04a1dfd4fdcf2b,0x134347000e2b4402,0x9cf468f4151df2e,0x1e01e33e1371df2e,0x1e21e134341e05e1,0x5e11e01e23e152e0,0x4351df2e134341e2,0xdf2e0661df4db1df,0x5e11e01e33e1471,0x152e01e21e11e31e,0xe31e25e11e01e23e,0xe33e172e01e51e11,0xf464641e05e11e01,0xc1df22451df40c1d,0xe65541c1df540e22,0x1e51e21e61e245f2,0x52e2]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 155 = s28_d_6.length := by decide +kernel
def s28_d_7:=[[w36,w4,w3,w2,w1,w0],[w27,w4,w3,w2,w1,w0],[w96,w4,w3,w2,w1,w0],[w31,w4,w3,w2,w1,w0],[w423,w4,w3,w2,w1,w0],[w425,w4,w3,w2,w1,w0],[w7,w4,w2,w1,w0],[w16,w4,w3,w2,w1,w0],[w35,w4,w3,w2,w1,w0],[w29,w4,w3,w2,w1],[w29,w4,w3,w2,w1,w0],[w22,w4,w3,w2,w1,w0],[w80,w4,w3,w2,w1,w0],[w239,w4,w3,w2,w1,w0],[w4,w3,w110,w2,w1,w0],[w4,w3,w585,w2,w1,w0],[w4,w3,w2,w33,w1,w0],[w4,w3,w2,w98,w1,w0],[w4,w3,w2,w1,w18,w0],[w4,w3,w2,w1,w95,w0],[w4,w3,w2,w1,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 155) (nx := s28_x_6) (decHints s28_P 1325 [0x5c4360d40d9340e2,0x1ceb39f83f14193f,0xfd504a0a3fcb74ab,0x63f401f4649485f7,0xfcb4273f21ceb22,0x28c0d60d0d6ed540,0xb526c3d256cb6266,0xcdd7c52511f25cbc,0x29f6dfb4cf2f20f5,0x750e10e2331eac33,0x365f77d500a026f0,0x6fc3f18d15d3acac,0xf0521f26cd3fec21,0x326b311ac34d5030,0x1021e12250032336,0x7f0e7b3f5209b210,0x730e78737f6f0e70,0x60e20e035f710107,0x7c0e52e3f009d688,0x241f80086770a072,0xf5052770a0752686,0x2200220a00702b3,0xb31e167f31e11d11,0x9f21e189f47f4e14,0x33437f01e1a01e15,0x3f4fc4151f2e1334,0x1e01e33e161f2e0f,0xf0e117f0e11e05e1,0x14b31e177f31e19a,0x349f01e1a01e122e,0x23e152e01e21e11e,0x21e123e11e00e232,0xe1e4f0e115f0e11e,0x153e14b31e1daf31,0x1e51e11e301120e,0x7e132e01e33e172e,0xb3398f336f1e0700,0x30071f33c350f4b4,0x4f81f24f1d1f191f,0x54f0a1fad8c70f4,0x1016b1b1f34f60f,0xbb330e141f00c1f1,0x8f256f1d2cbd331e,0x766f222ffb0c75fa,0xd33bbbb33776f1e0,0x96f90f151f0e12cb,0xf0a0f012f74f63f,0x4fbb31bb1bb302f8,0xfbb003bb3bb381f2,0x10116fc3fb0f186,0xe2ab22e3f0032f1,0x2d2f21210e230e26,0xa6f94f1e670e203e,0xf55273f2e274ff3f,0xe2622ad2e60e5a4,0x1e21e5221f1e21e6,0x7b6f78af787870ea,0xfb4f52f89c9c8575,0xc9c85edc4f502f61,0x72f5589c534f9c89,0x7730e787370e054d,0x20e7572719f71010,0xe580f0062f1e80e7,0xf800880a0a0a0771,0x50577a0a0771e560,0x7a0a00e70a0a0700,0xbd331d41d9340e17,0xf5c469fe8f24bb2c,0xd4f00a0b2f0742c6,0x9f1334934d8f7d6f,0x94f4f8f42cbd0e10,0x11d352f62f0c2f04,0x1d0031d31d391f31,0xa2f101015d192f,0x1e287f61e20d229d,0x2f221299f11e24b3,0x82f71e2a04e2b8f4,0xf4f290f4e2f46464,0x4f2e6554e6f542e2,0x2e21e51e21e61e24,0x1074377487340e05,0xe72774572484f710,0x45412f00484849c0,0xa1f80088770e0a05,0x72e050570071e5,0x204f245f0e236637,0xe2c0f2286f1192f2,0x23260e255025f050,0x3231e2b1f311632,0xe200e20e1ac2260,0x52e21010110e2117,0xe5011072e0703883,0x110072e03072e01,0x70e025e03053530,0x110e00e10100e12,0x1bb3e109f13e372e,0xf2e0a6f01f55fe2f,0x14b131d1f133e1b4,0x4e11e01e364f132e,0xe140f0e123e18d,0xa2f1e61e01100e1,0xe210f2baf0e232f0,0x60066770a07211f3,0xe261e23260e2c1f,0x1231f210e27a0077,0x72e2700a0029b1e2,0xff8f6abab61e2022,0x1ceb2f4f296ffc55,0x6c4f52b79f2b52e2,0x26ab6270fab6abab,0xab36abab4bab36ab,0xf2562b6f1fe1fab,0xaaf27f2d3fec57fc,0xb2b5114ffbdc1caf,0x2b7552521c0deb52,0x2b0f2e11e37502b0,0xc8f2e105f123d57f,0x1320e323e172f2e0,0x11e046f132e14b13,0xe10102021ac9e121,0x2f8b33f33f8b1100,0xf00f79fe6fa0f00c,0x33f0033f8ba9caa4,0xaa33f8b33f8b54f,0xaa2e030f025faa0,0xaa0]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 21 = s28_d_7.length := rfl
def s28_d_8:=[[w4,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 21) (nx := s28_x_7) (decHints s28_P 36 [0xed6cdc11f73f1e4b,0x3faa3fa83f7c3ceb,0xbaa2e4b5c2e4b8c6,0xdaa01ffb4c3d93f4,0xcaafdd]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T : Nat := 2908130946733294
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (17361641481138401520,5,[1,0,3,4],false) := mkSlice (w := 4) s29_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (281470681808895,5,[1,2,0,3],false) := mkSlice (w := 0) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (14757395258967641292,4,[4,3,0,2],true) := mkSlice (w := 2) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (1085102592571150095,4,[1,0,4,3],false) := mkSlice (w := 0) s29_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (868082074056920076,3,[3,4,0],true) := mkSlice (w := 2) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (16557098929935,3,[1,0,3],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(17361641481138401520,5,[1,0,3,4],false),(281470681808895,5,[1,2,0,3],false),(14757395258967641292,4,[4,3,0,2],true),(1085102592571150095,4,[1,0,4,3],false),(71777214294589695,4,[0,1,2,4],false),(3472328296227680304,4,[0,3,4],false),(56294136361779,4,[2,0,3],false),(264913582878960,4,[1,0,3],false),(868082074056920076,3,[3,4,0],true),(16557098929935,3,[1,0,3],false)]
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[]),(5,[]),(7,[]),(6,[]),(9,[]),(8,[]),(0,[(2,0,2)]),(0,[(1,0,2)]),(7,[(2,0,1)]),(10,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(7,[(0,0,2)]),(0,[(0,0,2),(1,4,3)]),(8,[(1,0,1)]),(6,[(1,0,1)]),(0,[(0,0,2),(3,4,1)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,2),(2,4,3)]),(0,[(2,0,2),(3,0,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,6,7,10,12,14,19],[4,8,11,15,18,23,26,27,28])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,32,64,128,1024,4096,16384,524288]
def s29_QM : List Nat := [16,256,2048,32768,262144,8388608,67108864,134217728,268435456]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 24 24 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,3,2,4,5,6,8,7,9,10,11,24,25,39,27],[29,12,28,30,32,34,36,37,13,14,15,16,26,31,33,35],[38,40,42,43,17,44,75,89,18,41,46,51,52,54,55,56],[57,77,83,84,85,87,90,19,20,21,22,23,45,47,48,49],[50,53,58,59,60,61,62,63,64,65,66,67,68,69,70,71],[72,73,74,76,78,79,80,81,82,86,88]]
def s29_d_3:=[[w36,w332,w2,w0],[w36,w3,w189,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [12]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4:=[[w399,w4,w2,w1,w0],[w400,w4,w2,w1,w0],[w194,w139,w4,w2,w1],[w194,w4,w586,w1,w0],[w194,w4,w2,w1,w37],[w36,w4,w3,w73,w0],[w36,w4,w3,w189,w0],[w36,w4,w2,w372,w0],[w36,w3,w2,w37,w121],[w332,w4,w2,w1,w0],[w333,w12,w2,w1,w0],[w183,w4,w3,w2,w0],[w80,w4,w3,w73,w0],[w80,w4,w3,w189,w0],[w345,w12,w2,w1,w0],[w4,w3,w284,w1,w37],[w4,w3,w189,w1,w37],[w4,w3,w2,w1,w644],[w4,w12,w2,w1,w225],[w4,w2,w1,w225,w175],[w4,w2,w1,w225,w649]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 12 [0xb91b2b61b82b0ccd,0x2b0c6]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 21 = s29_d_4.length := rfl
def s29_d_5:=[[w394,w4,w3,w2,w1,w0],[w158,w36,w3,w2,w1,w0],[w158,w4,w3,w284,w1,w0],[w158,w4,w3,w2,w1,w37],[w158,w4,w359,w2,w1,w0],[w158,w4,w12,w2,w1,w0],[w158,w3,w2,w1,w18,w0],[w194,w4,w12,w2,w1,w0],[w194,w4,w2,w1,w0],[w139,w36,w4,w3,w2,w0],[w139,w4,w12,w2,w1,w0],[w401,w4,w3,w2,w1,w0],[w36,w27,w4,w3,w2,w0],[w36,w35,w4,w3,w2,w0],[w36,w4,w3,w110,w2,w0],[w36,w4,w3,w2,w18,w0],[w36,w4,w3,w2,w0,w121],[w36,w4,w276,w2,w1,w0],[w36,w4,w12,w2,w1,w0],[w36,w4,w2,w1,w0,w175],[w36,w3,w2,w1,w0,w37],[w300,w4,w12,w2,w1,w0],[w27,w80,w4,w3,w2,w0],[w411,w4,w3,w2,w1,w0],[w231,w4,w3,w2,w1,w0],[w179,w4,w3,w1,w18,w0],[w90,w4,w3,w1,w0],[w35,w4,w12,w2,w1,w0],[w35,w4,w2,w1,w0,w175],[w333,w4,w3,w2,w1,w0],[w80,w4,w3,w2,w18,w0],[w80,w4,w3,w2,w0,w121],[w80,w4,w12,w2,w1,w0],[w80,w4,w2,w1,w0,w175],[w86,w4,w3,w2,w1,w0],[w513,w4,w3,w2,w1,w0],[w345,w4,w3,w2,w1,w0],[w4,w514,w3,w2,w1,w0],[w4,w59,w3,w2,w1,w0],[w4,w3,w73,w1,w18,w0],[w4,w3,w73,w1,w0],[w4,w3,w284,w1,w0],[w4,w3,w189,w1,w0],[w4,w3,w189,w1,w0,w121],[w4,w3,w2,w157,w1,w0],[w4,w3,w2,w1,w613,w0],[w4,w3,w2,w1,w75,w0],[w4,w3,w2,w1,w48,w0],[w4,w3,w2,w1,w0,w223],[w4,w3,w2,w1,w0,w641],[w4,w3,w2,w1,w0,w225],[w4,w3,w2,w1,w0,w653],[w4,w3,w2,w1,w225],[w4,w3,w2,w1,w37,w121],[w4,w359,w2,w1,w0],[w4,w276,w2,w1,w0],[w4,w54,w2,w1,w0],[w4,w572,w12,w2,w1,w0],[w4,w187,w2,w1,w0],[w4,w12,w2,w1,w18,w0],[w4,w12,w2,w1,w0,w37],[w4,w12,w2,w1,w0,w121],[w4,w2,w372,w1,w0],[w4,w2,w1,w18,w0,w175],[w4,w2,w1,w0,w37,w382],[w4,w2,w1,w0,w382],[w3,w2,w1,w18,w0,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 21) (nx := s29_x_4) (decHints s29_P 240 [0xb66b3b36b7614302,0x6789678667dc0603,0x67667b224bdc0022,0xffb4c83fd1c61c,0xb08b9b165b00b2c8,0xdd740202389b662e,0xacb196bb4cab1db7,0xc4026218c7867c78,0x713455c50202471e,0x7445bbb7ed775b33,0x93b446b76b77db0e,0xe74496c8bcb0c797,0x4024203402534490,0xc559c7c34029c8c3,0x262200256c9b69ca,0x78db220021b2200,0x7ab5c027b6872b20,0x28445222c53c2848,0x59262607b687db2e,1]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 67 = s29_d_5.length := rfl
def s29_d_6:=[[w158,w4,w3,w2,w1,w0],[w139,w4,w3,w2,w1,w0],[w36,w4,w3,w2,w1,w0],[w27,w4,w3,w2,w1,w0],[w16,w4,w3,w2,w1,w0],[w35,w4,w3,w2,w1,w0],[w22,w4,w3,w2,w1,w0],[w80,w4,w3,w2,w1,w0],[w4,w3,w110,w2,w1,w0],[w4,w3,w2,w1,w18,w0],[w4,w3,w2,w1,w0,w37],[w4,w3,w2,w1,w0,w121],[w4,w12,w2,w1,w0],[w4,w2,w1,w0,w175]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 67) (nx := s29_x_5) (decHints s29_P 483 [0x394006291f27b011,0xb51b21f5e0f41c0e,0xb12b8b990e65b614,0x22080f5a0f51e14,0x653c56ab15114334,0x2ec0551151591611,0x10b3b433400a2a1f,0xcb3b5aa7ca11b51f,0x6cbb5ca8caa2bac5,0x34022070f4b0f43c,0x43bbfc438714910e,0x402203341e348788,0xe87814915431f43,0xb5344387340e34,0xd1561f1554334022,0x3fb1dfb55cb55fb0,0x1f4340042b1f2403,0x40e30e8781491544,0xd1f250a543348743,0x5550f450e3540052,0xeb4d115581f71f51,0xdfc5eb5d5eb0e52d,0xc534430f11f48753,0x785342040e1f4205,0xb34343314910e348,0xd0e53b52d0b0b7d0,0x40bad20200b0b8bb,0x3ba340f343d0fc0f,0xbd990e68d614cbc1,0xf1f20162e14b11ac,0x516d3434912060cc,0x6c3d69d4b120f5bc,0x16660f1bbc90f16d,0x43f0f01f49920201,0x8870e051e1511393,0x765b8d60d7c7d4d7,0xccc26210f2c1f282,0xb9d66786878729b2,0xe11d8cad5d78876a,0x61e18787662cc261,0xe062261e1622]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 14 = s29_d_6.length := rfl
def s29_d_7:=[[w4,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 14) (nx := s29_x_6) (decHints s29_P 34 [0xc2c7b338b0e0bb00,0xcb7e011bab15b1c3,0x4c1193134b39b0e0,299]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def stop_T : Nat := 18446674614673129678
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,9,25),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[1,2,5,0,3],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,9,[1,4,5,2,0],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,3,5,1,4],true) := mkSlice (w := 1) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,4,5,2,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,6,[5,4,0,3,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,6,[4,1,2,5,0],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (93823560602965,6,[2,1,5,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (47851476196393130,6,[2,5,1,4],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4294967295,5,[1,4,0,3,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (361700864190383365,5,[4,1,5,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (23925738098196565,5,[1,5,4,2],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4222189076152335,5,[4,0,1,5],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (16557098929935,5,[0,1,5,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12297829379609722880,5,[3,2,1,4],true) := mkSlice (w := 33) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (71777214277877760,5,[0,1,2,4],true) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (281470681743360,5,[3,0,1,2],true) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2459565876494606882,4,[2,3,5,4],true) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (6124988953138320640,4,[1,4,5,2],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12249977906276641280,4,[4,1,2,5],false) := mkSlice (w := 9) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14355442858917939,4,[5,4,0,2],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (56294136361779,4,[5,0,2,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2863311530,4,[3,2,4,1],true) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (6148914689804861440,4,[3,1,2,4],true) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4278255360,4,[1,4,0,2],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (65535,4,[1,2,0,3],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1407396358717445,4,[4,1,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (5519032976645,4,[1,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (64424509455,4,[0,1,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (47851476185251840,4,[1,2,4],true) := mkSlice (w := 33) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (187647121162240,4,[3,2,1],true) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1095216660480,4,[0,1,2],true) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (219043332147,3,[5,0,2],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (2852170240,3,[1,4,2],false) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (43690,3,[3,2,1],true) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (93823560581120,3,[3,1,2],true) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[1,2,5,0,3],false),(71777214294589695,9,[1,4,5,2,0],false),(12297829382473034410,8,[2,3,5,1,4],true),(6148914691236517205,7,[1,4,5,2,3],false),(3689348814741910323,6,[5,4,0,3,2],false),(18374966859414961920,6,[4,1,2,5,0],false),(93823560602965,6,[2,1,5,3],false),(47851476196393130,6,[2,5,1,4],true),(4294967295,5,[1,4,0,3,2],false),(361700864190383365,5,[4,1,5,3],false),(23925738098196565,5,[1,5,4,2],false),(4222189076152335,5,[4,0,1,5],false),(16557098929935,5,[0,1,5,3],false),(12297829379609722880,5,[3,2,1,4],true),(71777214277877760,5,[0,1,2,4],true),(281470681743360,5,[3,0,1,2],true),(2459565876494606882,4,[2,3,5,4],true),(6124988953138320640,4,[1,4,5,2],false),(12249977906276641280,4,[4,1,2,5],false),(14355442858917939,4,[5,4,0,2],false),(56294136361779,4,[5,0,2,3],false),(2863311530,4,[3,2,4,1],true),(6148914689804861440,4,[3,1,2,4],true),(4278255360,4,[1,4,0,2],false),(65535,4,[1,2,0,3],false),(1407396358717445,4,[4,1,5],false),(5519032976645,4,[1,5,3],false),(64424509455,4,[0,1,5],false),(47851476185251840,4,[1,2,4],true),(187647121162240,4,[3,2,1],true),(1095216660480,4,[0,1,2],true),(219043332147,3,[5,0,2],false),(2852170240,3,[1,4,2],false),(43690,3,[3,2,1],true),(93823560581120,3,[3,1,2],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(9,[]),(13,[]),(3,[]),(8,[]),(11,[]),(12,[]),(6,[]),(2,[]),(16,[]),(14,[]),(21,[]),(15,[]),(23,[]),(26,[]),(5,[]),(25,[]),(17,[]),(22,[]),(7,[]),(0,[]),(1,[]),(29,[]),(24,[]),(19,[]),(28,[]),(20,[]),(2,[(1,0,3)]),(3,[(3,0,2)]),(3,[(0,0,2)]),(6,[(3,1,2)]),(18,[]),(32,[]),(2,[(2,2,3)]),(3,[(2,0,3)]),(2,[(2,0,3)]),(2,[(3,0,2)]),(2,[(3,0,3)]),(33,[]),(3,[(3,0,2),(1,5,3)]),(2,[(3,0,2),(1,5,3)]),(0,[(3,0,2)]),(0,[(3,0,2),(1,5,1)]),(0,[(1,0,1)]),(0,[(3,1,2)]),(34,[]),(2,[(0,2,3)]),(0,[(3,1,2),(1,5,0)]),(2,[(3,3,2),(1,5,0)]),(30,[]),(27,[]),(6,[(0,1,2)]),(0,[(0,0,2),(1,5,1)]),(1,[(3,0,2),(1,5,3)]),(1,[(3,3,2),(1,5,0)]),(1,[(3,0,2)]),(2,[(0,3,2),(1,5,1)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(1,[(2,2,3)]),(6,[(3,0,1)]),(1,[(0,0,2)]),(1,[(1,0,3)]),(2,[(0,3,2),(1,5,0)]),(2,[(0,0,3)]),(1,[(0,0,2),(1,5,3)]),(1,[(3,0,4),(3,0,2)]),(31,[]),(0,[(1,0,1),(1,0,3)]),(1,[(3,0,4)]),(2,[(0,0,2)]),(2,[(2,0,3),(2,2,3)]),(1,[(2,0,3)]),(5,[(1,1,3)]),(0,[(1,0,2),(3,1,2)]),(0,[(1,1,2),(3,0,2)]),(0,[(3,0,3),(3,0,2)]),(0,[(1,0,3)]),(0,[(1,0,1),(0,5,2)]),(0,[(1,0,1),(3,0,3)]),(0,[(1,0,1),(3,5,2)]),(0,[(3,1,2),(3,5,0)]),(0,[(2,0,1),(3,5,2)]),(0,[(1,0,2),(1,0,1)]),(0,[(1,0,2),(3,0,1)]),(2,[(0,0,2),(1,3,5)]),(2,[(1,3,0),(0,5,2)]),(0,[(1,0,2),(3,1,2),(3,0,3)]),(0,[(1,1,2),(3,0,3),(3,0,2)]),(0,[(0,0,2),(1,5,4)]),(0,[(1,0,1),(2,0,1)]),(0,[(1,0,2),(3,0,3)]),(0,[(3,1,2),(3,0,3)]),(2,[(0,3,0),(1,5,4)]),(0,[(1,0,2)]),(0,[(0,0,1),(3,5,2)]),(0,[(1,0,1),(3,0,2)]),(0,[(3,0,1),(3,0,2)]),(0,[(3,0,2),(3,5,1)]),(0,[(0,0,1),(1,0,1),(3,5,6)]),(0,[(3,1,2),(3,0,2)]),(6,[(0,1,2),(1,4,3)]),(0,[(1,1,2)]),(0,[(3,0,1)]),(0,[(3,0,3)]),(0,[(0,1,2),(1,0,5)]),(0,[(1,0,1),(3,1,2)]),(0,[(1,0,2),(0,0,1)]),(0,[(1,1,2),(1,0,1)]),(0,[(1,1,2),(2,0,1)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,1,2),(3,0,5)]),(1,[(2,0,3),(3,5,2)]),(2,[(2,0,3),(0,2,3)]),(0,[(2,3,0),(3,1,2),(1,6,5)]),(0,[(0,0,1)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(0,[(1,0,3),(3,0,1)]),(0,[(2,0,2),(1,5,1)]),(0,[(2,1,2),(1,5,0)]),(1,[(1,0,3),(0,5,2)]),(1,[(1,0,3),(3,5,2)]),(2,[(1,0,3),(2,0,3)]),(6,[(3,1,2),(1,4,0)]),(0,[(0,1,2)]),(7,[(1,0,2)]),(0,[(1,0,2),(3,1,5)]),(0,[(2,0,1),(3,1,2)]),(0,[(3,0,2),(0,0,1)]),(1,[(1,0,3),(2,0,3)]),(1,[(2,2,3),(3,0,2)]),(2,[(3,3,2),(3,5,0)]),(0,[(3,1,2),(3,0,3),(3,0,2)]),(0,[(1,0,1),(0,0,1)]),(0,[(1,0,1),(1,5,2)]),(0,[(1,0,1),(2,5,2)]),(0,[(1,0,3),(3,0,2)]),(1,[(1,0,3),(1,0,4)]),(2,[(0,3,0),(3,5,2)]),(2,[(1,3,0),(2,5,2)]),(2,[(2,2,3),(0,0,3)]),(1,[(1,0,2)]),(0,[(1,0,2),(2,0,1)]),(0,[(2,0,2),(1,0,1)]),(0,[(2,0,2),(3,0,1)]),(0,[(3,1,2),(1,0,3)]),(0,[(3,1,2),(1,5,3)]),(1,[(1,0,2),(2,2,3)]),(1,[(1,0,2),(3,0,3)]),(1,[(1,0,2),(3,0,4)]),(1,[(1,2,3),(3,0,2)]),(1,[(2,2,3),(3,0,4)]),(1,[(2,4,3),(1,5,0)]),(1,[(3,3,2),(3,5,0)]),(2,[(0,3,0),(1,5,1)]),(0,[(1,0,1),(3,5,2),(1,6,0)]),(0,[(1,0,1),(3,5,2),(1,6,1)]),(0,[(1,0,3),(3,0,1),(3,0,2)]),(0,[(0,0,2),(3,5,1)]),(0,[(1,0,1),(0,0,2)]),(0,[(2,0,1),(1,0,3)]),(0,[(2,0,1),(1,5,2)]),(0,[(2,0,1),(1,5,3)]),(0,[(2,0,1),(3,0,2)]),(0,[(2,0,2),(3,0,2)]),(0,[(3,0,1),(0,0,2)]),(0,[(3,0,3),(0,0,2)]),(0,[(3,1,2),(3,5,3)]),(1,[(0,0,3),(3,5,2)]),(1,[(1,0,3),(3,0,4)]),(1,[(1,0,4),(3,0,3)]),(0,[(0,0,1),(1,5,4),(1,0,2)]),(0,[(0,0,1),(3,5,2),(1,0,2)]),(0,[(0,0,2),(1,5,1),(1,0,2)]),(0,[(1,0,2),(3,0,1),(0,0,2)]),(0,[(1,0,2),(3,1,2),(3,6,3)]),(0,[(1,0,2),(3,1,2),(3,6,5)]),(0,[(1,0,3),(3,0,2),(0,0,1)]),(0,[(2,3,0),(2,0,2),(1,6,1)]),(0,[(3,0,2),(1,1,2),(3,5,6)]),(1,[(0,0,3),(1,0,3),(3,5,6)]),(2,[(3,3,2),(3,5,0),(1,6,4)]),(1,[(0,0,3)]),(1,[(0,2,3)]),(1,[(1,0,4)]),(1,[(1,2,3)]),(1,[(3,0,3)]),(0,[(0,0,1),(1,5,4)]),(0,[(0,1,2),(1,0,3)]),(0,[(0,1,2),(2,0,5)]),(0,[(1,0,2),(0,0,2)]),(0,[(1,0,3),(0,0,1)]),(0,[(2,0,1),(3,0,1)]),(0,[(2,0,1),(3,0,3)]),(0,[(2,0,2),(3,0,3)]),(0,[(3,0,1),(3,5,2)]),(1,[(0,3,2),(1,0,5)]),(1,[(0,4,3),(1,5,0)]),(1,[(1,0,2),(0,0,3)]),(1,[(1,0,2),(1,0,3)]),(1,[(1,0,2),(3,3,5)]),(1,[(1,0,3),(2,2,3)]),(1,[(1,2,3),(2,0,3)]),(1,[(1,3,2),(3,0,5)]),(1,[(2,0,3),(3,5,4)]),(1,[(3,3,2),(3,5,4)]),(2,[(0,3,2),(2,0,5)]),(2,[(3,0,3),(2,0,3)]),(0,[(0,0,1),(1,0,2),(3,5,6)]),(0,[(0,0,1),(3,0,2),(1,6,5)]),(0,[(0,0,2),(1,0,2),(3,5,6)]),(0,[(0,0,2),(1,3,5),(1,5,1)]),(0,[(0,0,2),(1,3,5),(3,5,1)]),(0,[(0,0,2),(1,5,1),(1,5,4)]),(0,[(0,0,2),(1,5,1),(3,5,2)]),(0,[(0,0,2),(2,3,5),(1,5,1)]),(0,[(0,0,2),(3,5,1),(1,5,4)]),(0,[(1,0,1),(0,0,2),(1,6,4)]),(0,[(1,0,1),(0,0,2),(3,6,5)]),(0,[(1,0,1),(1,0,2),(0,5,2)]),(0,[(1,0,1),(2,0,2),(3,6,5)]),(0,[(1,0,1),(3,1,2),(3,6,0)]),(0,[(1,3,0),(0,0,1),(3,6,5)]),(0,[(1,3,0),(0,0,2),(1,6,1)]),(0,[(1,3,0),(0,1,2),(1,0,6)]),(0,[(1,3,0),(3,0,2),(1,6,1)]),(0,[(1,3,0),(3,1,2),(1,6,0)]),(0,[(1,3,0),(3,1,2),(3,6,5)]),(0,[(2,0,1),(3,5,2),(1,1,2)]),(0,[(2,0,1),(3,5,3),(3,5,2)]),(0,[(2,0,2),(1,5,1),(3,0,2)]),(0,[(2,0,2),(3,0,2),(1,5,6)]),(0,[(2,3,0),(0,0,2),(1,6,1)]),(0,[(2,3,0),(0,0,2),(1,6,4)]),(0,[(2,3,0),(1,0,2),(3,1,6)]),(0,[(2,3,0),(1,1,2),(3,0,6)]),(0,[(2,3,0),(2,0,1),(3,6,2)]),(0,[(2,3,0),(3,0,2),(1,6,1)]),(0,[(2,3,0),(3,1,2),(1,6,0)]),(0,[(3,0,1),(0,0,2),(1,6,4)]),(0,[(3,0,1),(1,0,2),(3,1,6)]),(0,[(3,0,1),(3,0,2),(1,6,1)]),(0,[(3,0,1),(3,5,2),(1,0,2)]),(0,[(3,1,2),(1,5,0),(1,3,6)]),(0,[(3,1,2),(1,5,0),(2,3,6)]),(0,[(3,1,2),(1,5,3),(1,5,0)]),(0,[(3,1,2),(3,5,3),(1,5,0)]),(0,[(3,1,2),(3,5,3),(3,5,0)]),(1,[(0,0,3),(1,5,1),(1,0,2)]),(1,[(2,4,0),(3,3,2),(1,6,5)]),(1,[(3,0,2),(3,5,3),(1,6,1)]),(2,[(2,0,3),(0,3,2),(1,6,1)]),(1,[(0,3,4)]),(1,[(2,0,2)]),(1,[(3,2,3)]),(1,[(3,3,4)]),(0,[(0,0,2),(1,3,5)]),(0,[(0,0,2),(2,3,5)]),(0,[(1,0,3),(0,0,2)]),(0,[(1,1,2),(0,0,5)]),(0,[(2,0,1),(0,5,2)]),(0,[(2,0,1),(3,5,3)]),(0,[(2,1,2),(1,5,4)]),(0,[(3,0,2),(0,0,2)]),(1,[(0,0,2),(2,4,5)]),(1,[(0,0,3),(1,5,1)]),(1,[(1,0,2),(2,0,3)]),(1,[(1,0,3),(0,0,3)]),(1,[(2,0,2),(1,5,3)]),(1,[(2,0,2),(3,0,2)]),(1,[(2,0,3),(1,0,4)]),(1,[(2,0,3),(1,5,2)]),(1,[(2,0,3),(1,5,4)]),(1,[(2,3,2),(1,5,0)]),(1,[(3,0,2),(3,5,3)]),(1,[(3,0,4),(0,0,2)]),(0,[(0,0,2),(1,5,4),(1,0,2)]),(0,[(1,0,2),(3,1,5),(3,6,3)]),(0,[(1,0,3),(3,0,1),(0,0,2)]),(1,[(0,0,3),(1,5,1),(1,0,3)]),(1,[(0,0,3),(1,5,1),(3,0,2)]),(2,[(0,3,0),(1,3,0),(3,5,6)]),(1,[(0,0,4)]),(0,[(0,0,1),(1,5,2)]),(0,[(2,1,2),(3,5,0)]),(1,[(0,0,3),(2,4,5)]),(1,[(1,0,3),(1,5,2)]),(1,[(1,0,3),(2,5,2)]),(1,[(1,0,3),(3,0,2)]),(1,[(1,0,4),(0,0,3)]),(1,[(1,0,4),(3,0,2)]),(1,[(1,2,3),(1,0,3)]),(1,[(1,2,3),(3,0,4)]),(1,[(2,0,2),(3,0,3)]),(1,[(2,0,3),(0,3,4)]),(1,[(2,0,3),(3,0,2)]),(1,[(2,3,2),(1,5,1)]),(1,[(2,4,0),(1,5,2)]),(1,[(2,4,0),(3,5,2)]),(1,[(3,0,2),(0,0,3)]),(1,[(3,0,3),(3,0,2)]),(1,[(3,3,4),(2,0,3)]),(2,[(1,0,3),(0,0,3)]),(0,[(0,0,2),(1,3,5),(1,5,4)]),(0,[(0,0,2),(1,5,4),(3,5,2)]),(0,[(0,0,2),(2,3,5),(1,5,4)]),(0,[(1,0,1),(0,5,2),(1,5,2)]),(0,[(1,0,1),(1,0,2),(3,1,6)]),(0,[(1,0,1),(1,1,2),(0,0,6)]),(0,[(1,0,1),(1,1,2),(0,5,2)]),(0,[(1,0,1),(1,1,2),(3,0,6)]),(0,[(1,3,0),(0,0,2),(1,6,4)]),(0,[(1,3,0),(0,0,2),(3,6,5)]),(0,[(2,0,1),(1,1,2),(3,0,6)]),(0,[(2,0,1),(3,1,2),(1,6,0)]),(0,[(2,3,0),(1,0,1),(0,6,2)]),(0,[(2,3,0),(1,0,1),(3,6,2)]),(0,[(3,0,2),(3,5,1),(1,6,4)]),(0,[(3,1,2),(1,5,3),(2,6,0)]),(0,[(3,1,2),(1,5,3),(3,5,0)]),(1,[(0,0,2),(1,0,2),(3,5,6)]),(1,[(1,0,4),(3,0,2),(0,0,3)]),(1,[(1,0,4),(3,0,3),(3,0,2)]),(1,[(0,2,4)]),(1,[(3,2,4)]),(2,[(1,0,1)]),(1,[(1,0,2),(0,0,2)]),(1,[(2,0,2),(1,0,3)]),(1,[(2,0,2),(3,0,4)]),(1,[(2,0,3),(3,0,4)]),(1,[(2,3,2),(3,5,4)]),(1,[(2,4,3),(3,5,0)]),(2,[(1,0,1),(1,0,3)]),(2,[(1,0,1),(3,0,3)]),(0,[(0,0,1),(1,5,4),(3,0,2)]),(0,[(1,1,2),(0,0,5),(1,6,4)]),(0,[(1,3,0),(0,0,1),(1,6,4)]),(0,[(2,0,1),(0,5,2),(1,6,4)]),(1,[(1,4,0),(0,0,3),(1,6,1)]),(1,[(1,4,0),(0,0,3),(3,6,5)]),(1,[(3,0,2),(3,5,3),(2,4,6)]),(1,[(0,0,3),(1,5,2)]),(1,[(0,2,3),(1,0,4)]),(1,[(0,3,2),(2,0,5)]),(1,[(0,4,0),(3,5,2)]),(1,[(0,4,3),(3,5,0)]),(1,[(1,3,2),(0,0,5)]),(1,[(2,0,3),(2,2,3)]),(1,[(2,0,3),(3,0,3)]),(1,[(2,2,3),(1,0,4)]),(1,[(2,4,3),(3,5,2)]),(1,[(3,0,2),(0,0,4)]),(1,[(3,0,2),(0,3,4)]),(1,[(3,3,2),(1,5,4)]),(1,[(3,3,4),(3,0,2)]),(0,[(1,0,1),(2,5,2),(3,5,2)]),(0,[(1,3,0),(0,0,1),(3,6,2)]),(1,[(0,0,3),(1,0,2),(3,5,6)]),(1,[(0,0,3),(2,4,5),(3,0,2)]),(1,[(0,0,3),(3,0,2),(1,6,5)]),(1,[(0,4,3),(0,0,2),(1,5,6)]),(1,[(1,0,2),(2,2,3),(3,0,4)]),(1,[(1,0,2),(3,3,2),(3,6,4)]),(1,[(1,2,3),(3,0,4),(3,0,2)]),(1,[(2,0,2),(3,0,2),(1,5,6)]),(1,[(2,0,3),(3,5,4),(3,0,2)]),(1,[(2,0,3),(3,5,4),(3,5,2)]),(1,[(2,2,3),(3,0,4),(3,0,2)]),(1,[(2,4,0),(2,0,3),(3,6,2)]),(1,[(2,4,0),(3,0,2),(1,6,3)]),(1,[(2,4,0),(3,3,2),(1,6,0)]),(1,[(2,4,3),(1,5,0),(3,0,2)]),(1,[(2,4,3),(3,0,2),(1,5,6)]),(1,[(2,4,3),(3,5,0),(3,0,2)]),(1,[(3,3,2),(1,5,0),(2,4,6)]),(1,[(3,3,2),(1,5,4),(2,6,0)]),(10,[(1,0,1)]),(10,[(2,0,1)]),(0,[(0,0,1),(1,3,5)]),(0,[(2,1,2),(1,5,3)]),(1,[(0,0,2),(0,3,4)]),(1,[(0,0,2),(1,4,5)]),(1,[(0,0,2),(3,5,3)]),(1,[(1,0,3),(0,0,2)]),(1,[(1,0,4),(0,0,2)]),(1,[(2,0,2),(3,5,4)]),(1,[(2,3,2),(3,5,0)]),(1,[(3,0,2),(0,0,2)]),(1,[(3,0,3),(0,0,2)]),(1,[(3,3,4),(0,0,2)]),(1,[(0,0,3),(1,5,1),(3,6,2)]),(1,[(0,0,3),(2,4,5),(1,0,2)]),(1,[(1,0,2),(3,0,3),(0,0,2)]),(1,[(1,0,4),(3,0,3),(0,0,2)]),(1,[(2,0,3),(3,5,4),(1,0,2)]),(1,[(2,0,3),(3,5,4),(1,5,2)]),(1,[(2,4,0),(1,5,2),(3,0,2)]),(1,[(2,4,0),(3,5,2),(3,0,2)]),(1,[(2,4,3),(0,0,2),(1,5,6)]),(1,[(2,4,3),(1,5,0),(0,0,2)]),(1,[(2,4,3),(3,5,2),(1,0,6)]),(1,[(3,0,2),(1,3,2),(3,5,6)]),(1,[(3,0,2),(2,5,3),(3,5,3)]),(1,[(3,0,2),(3,5,3),(3,3,2)]),(1,[(3,0,2),(3,5,3),(3,6,2)]),(2,[(0,3,0),(1,5,4),(1,1,6)]),(2,[(2,0,3),(1,3,0),(0,6,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,6,7,14,15,17,25,26,31,32,33,36,38,39,46,47,53,56,58,59,60,61],[0,4,5,9,10,11,24,29,34,35,37,40,41,43,44])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,64,128,16384,32768,131072,33554432,67108864,2147483648,4294967296,8589934592,68719476736,274877906944,549755813888,70368744177664,140737488355328,9007199254740992,72057594037927936,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,16,32,512,1024,2048,16777216,536870912,17179869184,34359738368,137438953472,1099511627776,2199023255552,8796093022208,17592186044416]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 408 408 32767 24 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,35185445863425,35185445863425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,2,4,5,6,9,10,7,14,11,13,12,16,22,18],[3,23,17,25,8,24,27,28,29,30,19,15,32,36,34,33],[35,26,37,40,42,39,49,52,47,38,53,45,48,46,54,66],[51,31,68,41,43,63,44,56,490,545,50,60,58,61,62,64],[89,20,65,70,71,67,73,74,75,21,72,78,79,80,81,82],[85,86,547,577,1328,69,83,84,87,88,91,132,447,483,500,1284],[57,90,92,93,408,412,485,512,578,94,95,96,97,98,99,544],[563,565,599,1354,55,100,101,110,111,413,435,489,498,518,521,546],[562,567,569,824,76,102,103,105,106,107,108,109,112,113,114,118],[122,207,409,411,418,475,476,506,508,517,520,522,552,556,579,680],[759,59,115,116,117,119,120,121,123,124,127,410,415,419,420,426],[427,434,439,444,450,452,457,465,491,493,509,511,513,514,523,527],[533,550,560,566,570,573,583,584,585,588,590,594,760,791,879,954],[1049,1278,1352,1353,125,128,129,130,131,133,140,252,416,433,445,446],[454,466,467,469,477,479,482,501,525,535,536,541,548,568,571,574],[580,587,595,596,605,635,640,751,816,822,870,880,935,1087,1320,1411],[1483,77,134,135,136,137,138,139,141,414,417]]
def stop_d_4:=[[w292,w195,w4,w2,w11],[w228,w195,w7,w4,w11],[w228,w195,w7,w12,w5],[w21,w128,w1,w46,w5],[w8,w6,w128,w1,w46],[w4,w2,w20,w46,w11],[w136,w364,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 7 = stop_d_4.length := rfl
def stop_d_5:=[[w34,w4,w14,w2,w84,w0],[w34,w4,w14,w2,w20,w0],[w34,w52,w3,w2,w84,w0],[w43,w58,w3,w2,w1,w0],[w43,w79,w3,w17,w1,w0],[w292,w4,w2,w20,w0,w11],[w293,w176,w4,w3,w9,w5],[w395,w115,w6,w4,w3,w2],[w176,w115,w6,w4,w3,w2],[w176,w115,w4,w3,w2,w11],[w176,w115,w4,w3,w9,w5],[w176,w115,w3,w12,w2,w5],[w176,w294,w4,w3,w2,w5],[w228,w7,w4,w20,w0,w11],[w228,w7,w12,w20,w0,w5],[w139,w88,w4,w3,w2,w0],[w139,w78,w26,w2,w0,w5],[w139,w78,w14,w2,w0,w5],[w139,w58,w6,w3,w2,w0],[w139,w58,w3,w2,w0,w11],[w195,w7,w4,w2,w0,w11],[w195,w7,w12,w2,w0,w5],[w402,w6,w4,w3,w2,w0],[w403,w4,w3,w54,w2,w5],[w404,w4,w3,w168,w2,w5],[w21,w89,w3,w1,w46,w5],[w21,w42,w128,w1,w0,w5],[w88,w10,w3,w2,w1,w0],[w88,w507,w3,w2,w1,w0],[w88,w79,w3,w2,w1,w0],[w88,w167,w3,w2,w1,w0],[w88,w4,w3,w2,w1,w0],[w88,w4,w3,w2,w0,w121],[w88,w4,w14,w2,w1,w0],[w88,w273,w3,w2,w1,w0],[w88,w134,w3,w2,w1,w0],[w88,w517,w3,w2,w1,w0],[w88,w3,w12,w2,w1,w0],[w257,w236,w3,w1,w0,w5],[w159,w4,w14,w2,w1,w0],[w159,w52,w3,w2,w1,w0],[w8,w89,w6,w324,w3,w0],[w8,w89,w6,w3,w1,w46],[w8,w6,w42,w128,w1,w0],[w24,w7,w4,w20,w0,w11],[w47,w78,w3,w2,w1,w0],[w47,w443,w3,w2,w1,w0],[w47,w58,w3,w1,w0,w5],[w47,w452,w3,w1,w0,w5],[w47,w4,w3,w2,w84,w0],[w47,w4,w3,w2,w617,w0],[w47,w4,w3,w2,w20,w0],[w47,w4,w3,w2,w153,w0],[w47,w3,w562,w2,w1,w0],[w47,w3,w101,w2,w1,w0],[w47,w3,w364,w1,w0,w5],[w433,w4,w3,w2,w1,w0],[w70,w149,w2,w1,w0,w5],[w70,w3,w17,w1,w0,w5],[w70,w14,w2,w23,w1,w0],[w70,w14,w2,w84,w0,w5],[w70,w14,w2,w20,w0,w5],[w203,w6,w3,w2,w174,w0],[w437,w6,w3,w2,w1,w0],[w10,w6,w3,w2,w174,w0],[w10,w149,w2,w1,w0,w5],[w10,w136,w3,w1,w0,w5],[w10,w3,w2,w20,w53,w5],[w10,w14,w2,w23,w1,w0],[w10,w14,w2,w84,w0,w5],[w10,w14,w2,w20,w0,w5],[w63,w3,w2,w20,w53,w5],[w78,w26,w2,w0,w121,w5],[w78,w3,w81,w2,w1,w0],[w78,w3,w2,w23,w1,w0],[w78,w14,w2,w1,w0,w5],[w78,w14,w2,w0,w121,w5],[w444,w136,w3,w1,w0,w5],[w445,w149,w2,w1,w0,w5],[w89,w6,w3,w2,w20,w0],[w89,w44,w3,w2,w1,w0],[w89,w136,w3,w1,w0,w5],[w142,w149,w2,w1,w0,w5],[w446,w44,w3,w2,w1,w0],[w261,w26,w2,w1,w0,w5],[w261,w3,w2,w1,w0,w5],[w261,w14,w2,w1,w0,w5],[w447,w14,w2,w1,w0,w5],[w448,w3,w2,w1,w0,w5],[w262,w3,w9,w1,w0,w5],[w160,w25,w2,w1,w0,w5],[w58,w6,w3,w2,w0,w121],[w58,w6,w14,w2,w1,w0],[w58,w6,w2,w1,w0,w11],[w58,w3,w81,w2,w1,w0],[w58,w3,w2,w23,w1,w0],[w58,w3,w2,w0,w121,w11],[w58,w2,w1,w0,w175,w11],[w7,w6,w12,w1,w46,w5],[w7,w4,w83,w20,w0,w11],[w7,w4,w2,w0,w385,w11],[w7,w4,w20,w0,w383,w11],[w7,w12,w2,w0,w385,w5],[w7,w12,w20,w0,w383,w5],[w181,w3,w216,w2,w1,w0],[w162,w4,w41,w2,w20,w0],[w458,w4,w3,w2,w1,w0],[w459,w4,w3,w2,w1,w0],[w6,w49,w128,w2,w1,w0],[w6,w154,w12,w2,w1,w0],[w6,w71,w3,w2,w20,w0],[w6,w4,w3,w279,w1,w46],[w6,w4,w3,w2,w20,w53],[w6,w4,w3,w2,w20,w46],[w6,w4,w3,w61,w1,w46],[w6,w4,w3,w40,w1,w46],[w6,w4,w41,w2,w20,w0],[w6,w4,w41,w1,w30,w5],[w6,w4,w41,w1,w46,w5],[w6,w152,w12,w2,w1,w0],[w6,w128,w2,w1,w46,w5],[w6,w128,w2,w112,w0,w5],[w232,w4,w3,w2,w20,w0],[w321,w4,w3,w2,w20,w0],[w25,w49,w12,w2,w1,w0],[w25,w4,w9,w1,w30,w5],[w25,w87,w2,w1,w0,w5],[w25,w12,w2,w23,w1,w0],[w25,w12,w2,w1,w30,w5],[w25,w12,w2,w67,w0,w5],[w44,w100,w3,w2,w1,w0],[w44,w38,w3,w2,w1,w0],[w44,w509,w3,w2,w1,w0],[w44,w79,w3,w2,w1,w0],[w44,w4,w3,w2,w1,w380],[w44,w4,w3,w2,w1,w46],[w44,w4,w3,w2,w48,w0],[w44,w4,w3,w2,w630,w0],[w44,w4,w3,w2,w112,w0],[w44,w4,w14,w2,w1,w0],[w44,w4,w2,w1,w380,w5],[w44,w4,w2,w1,w46,w5],[w465,w4,w41,w2,w1,w0],[w163,w4,w3,w2,w20,w0],[w324,w4,w136,w3,w0,w5],[w144,w100,w3,w1,w0,w5],[w144,w4,w2,w23,w1,w0],[w236,w275,w3,w1,w0,w5],[w100,w3,w2,w20,w0,w11],[w100,w3,w17,w1,w0,w5],[w38,w3,w2,w246,w1,w0],[w38,w3,w2,w84,w0,w11],[w38,w3,w2,w20,w0,w11],[w343,w14,w2,w1,w0,w5],[w4,w42,w2,w20,w0,w11],[w4,w149,w2,w1,w0,w11],[w4,w136,w3,w1,w46,w5],[w4,w19,w2,w1,w46,w11],[w4,w65,w186,w2,w1,w0],[w4,w3,w2,w247,w20,w0],[w4,w3,w2,w250,w20,w0],[w4,w3,w2,w84,w53,w5],[w4,w3,w2,w20,w46,w5],[w4,w3,w61,w1,w46,w5],[w4,w3,w40,w1,w46,w5],[w4,w72,w14,w2,w1,w0],[w4,w41,w2,w20,w0,w11],[w4,w41,w2,w20,w0,w255],[w4,w14,w2,w246,w1,w0],[w4,w14,w2,w84,w0,w11],[w4,w14,w2,w20,w0,w11],[w4,w14,w9,w1,w30,w5],[w4,w54,w1,w30,w5,w11],[w4,w2,w23,w1,w30,w11],[w4,w2,w20,w0,w640,w11],[w91,w135,w2,w1,w0,w5],[w52,w26,w66,w2,w1,w0],[w52,w26,w2,w50,w1,w0],[w52,w213,w3,w2,w1,w0],[w26,w87,w2,w1,w0,w11],[w135,w12,w2,w1,w0,w5],[w135,w188,w2,w1,w0,w5],[w65,w87,w2,w1,w0,w5],[w3,w101,w2,w1,w30,w5],[w3,w569,w2,w1,w0,w11],[w3,w170,w2,w1,w46,w5],[w3,w12,w9,w1,w46,w5],[w14,w566,w2,w1,w0,w5],[w14,w568,w2,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 7) (nx := stop_x_4) (decHints stop_P 36 [0xf75f92f07f75f92f,0xf07b0b6d7b6d7b07,0xa2f8ba2f8b85f085,0xf00e3f8b8becf8b2,0xe3fe3f0e3f2a2f85,0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 189 = stop_d_5.length := by decide +kernel
def stop_d_6_0:=[[w391,w160,w3,w2,w1,w0,w5],[w290,w56,w4,w3,w1,w0,w5],[w290,w56,w4,w2,w1,w0,w5],[w39,w89,w6,w3,w2,w1,w0],[w39,w162,w4,w3,w2,w1,w0],[w39,w6,w38,w3,w2,w1,w0],[w39,w6,w79,w3,w2,w1,w0],[w39,w6,w4,w3,w2,w1,w46],[w39,w6,w4,w3,w2,w48,w0],[w39,w6,w4,w3,w2,w112,w0],[w39,w6,w4,w14,w2,w1,w0],[w39,w6,w4,w2,w50,w1,w0],[w39,w6,w4,w2,w1,w46,w5],[w39,w163,w4,w3,w2,w1,w0],[w39,w4,w3,w2,w1,w46,w5],[w39,w4,w3,w2,w112,w0,w5],[w39,w3,w87,w2,w1,w0,w5],[w256,w162,w4,w3,w2,w1,w0],[w256,w6,w4,w41,w2,w1,w0],[w291,w259,w4,w3,w2,w1,w0],[w34,w69,w4,w14,w2,w1,w0],[w34,w69,w52,w3,w2,w1,w0],[w34,w8,w78,w3,w2,w1,w0],[w34,w8,w58,w3,w1,w0,w5],[w34,w8,w4,w3,w2,w84,w0],[w34,w8,w4,w3,w2,w20,w0],[w34,w8,w4,w3,w17,w1,w0],[w34,w8,w4,w3,w40,w1,w0],[w34,w8,w3,w101,w2,w1,w0],[w34,w10,w3,w2,w20,w0,w5],[w34,w63,w3,w2,w20,w0,w5],[w34,w6,w4,w3,w2,w20,w0],[w34,w38,w26,w3,w1,w0,w5],[w34,w4,w19,w14,w2,w1,w0],[w34,w4,w3,w2,w84,w0,w5],[w34,w52,w26,w3,w2,w1,w0],[w43,w21,w10,w3,w2,w1,w0],[w43,w21,w79,w3,w2,w1,w0],[w43,w21,w167,w3,w2,w1,w0],[w43,w21,w4,w3,w2,w1,w0],[w43,w21,w4,w3,w17,w1,w0],[w43,w21,w4,w14,w2,w1,w0],[w43,w21,w273,w3,w2,w1,w0],[w43,w21,w134,w3,w2,w1,w0],[w43,w21,w3,w12,w2,w1,w0],[w43,w88,w4,w3,w2,w1,w0],[w43,w8,w10,w3,w2,w1,w0],[w43,w8,w38,w3,w2,w1,w0],[w43,w24,w4,w3,w9,w1,w0],[w43,w10,w6,w3,w2,w1,w0],[w43,w25,w4,w2,w9,w1,w0],[w43,w56,w4,w3,w1,w0,w5],[w43,w56,w4,w2,w1,w0,w5],[w43,w49,w4,w3,w2,w1,w0],[w43,w4,w3,w57,w2,w1,w0],[w43,w4,w3,w14,w2,w1,w0],[w43,w4,w3,w2,w51,w1,w0],[w43,w4,w3,w2,w17,w1,w0],[w43,w4,w3,w2,w1,w30,w5],[w43,w4,w3,w2,w67,w0,w5],[w43,w4,w3,w17,w9,w1,w0],[w43,w4,w3,w9,w1,w30,w5],[w43,w4,w14,w2,w9,w1,w0],[w293,w4,w3,w9,w1,w30,w5],[w115,w6,w4,w3,w2,w1,w30],[w115,w6,w4,w3,w2,w1,w46],[w115,w4,w3,w2,w1,w30,w11],[w115,w4,w3,w2,w1,w5,w193],[w115,w4,w3,w9,w1,w30,w5],[w115,w3,w12,w2,w1,w30,w5],[w294,w4,w3,w2,w1,w30,w5],[w296,w4,w3,w2,w1,w381,w5],[w405,w4,w3,w41,w2,w1,w5],[w412,w4,w3,w41,w2,w0,w5],[w196,w4,w3,w17,w1,w0,w5],[w21,w88,w4,w3,w2,w1,w0],[w21,w47,w4,w3,w2,w1,w0],[w21,w70,w3,w2,w1,w0,w5],[w21,w70,w14,w2,w1,w0,w5],[w21,w10,w26,w2,w1,w0,w5],[w21,w10,w42,w3,w1,w0,w5],[w21,w10,w3,w2,w23,w1,w0],[w21,w10,w3,w2,w1,w0,w5],[w21,w10,w3,w17,w1,w0,w5],[w21,w10,w14,w2,w1,w0,w5],[w21,w78,w3,w2,w1,w0,w5],[w21,w89,w42,w3,w1,w0,w5],[w21,w89,w3,w2,w1,w0,w5],[w21,w142,w26,w2,w1,w0,w5],[w21,w142,w3,w2,w1,w0,w5],[w21,w76,w3,w2,w1,w0,w5],[w21,w58,w3,w2,w1,w0,w5],[w21,w7,w12,w2,w1,w0,w5],[w21,w25,w12,w2,w1,w0,w5],[w21,w44,w4,w3,w2,w1,w0],[w21,w56,w4,w3,w1,w0,w5],[w21,w56,w4,w2,w1,w0,w5],[w21,w100,w3,w2,w1,w0,w5],[w21,w64,w3,w2,w1,w0,w5],[w21,w167,w3,w2,w1,w0,w5],[w21,w71,w3,w2,w1,w0,w5],[w21,w126,w3,w2,w1,w0,w5],[w21,w4,w26,w2,w1,w0,w11],[w21,w4,w42,w3,w1,w0,w13],[w21,w4,w42,w3,w1,w46,w5],[w21,w4,w127,w2,w1,w0,w5],[w21,w4,w3,w72,w2,w1,w0],[w21,w4,w3,w81,w2,w1,w0],[w21,w4,w3,w2,w1,w0,w227],[w21,w4,w3,w2,w1,w0,w68],[w21,w4,w3,w2,w1,w53,w5],[w21,w4,w3,w2,w1,w30,w5],[w21,w4,w3,w2,w1,w46,w5],[w21,w4,w3,w9,w1,w30,w5],[w21,w4,w41,w2,w1,w0,w5],[w21,w28,w12,w2,w1,w0,w5],[w197,w6,w4,w3,w2,w1,w0],[w197,w44,w4,w3,w2,w1,w0],[w197,w44,w4,w2,w1,w0,w5],[w197,w4,w3,w2,w1,w0,w5],[w197,w4,w3,w2,w1,w0,w11],[w198,w8,w4,w3,w2,w1,w0],[w198,w47,w4,w3,w2,w1,w0],[w198,w47,w4,w3,w1,w0,w5],[w198,w4,w3,w2,w1,w0,w5],[w198,w4,w3,w2,w1,w0,w13],[w199,w6,w4,w3,w2,w1,w0],[w199,w4,w3,w2,w23,w1,w0],[w199,w4,w3,w2,w1,w0,w5],[w199,w4,w3,w2,w1,w0,w11],[w199,w4,w14,w2,w1,w0,w5],[w200,w8,w4,w3,w2,w1,w0],[w200,w4,w3,w2,w23,w1,w0],[w200,w4,w3,w2,w1,w0,w5],[w200,w4,w3,w2,w1,w0,w13],[w200,w4,w3,w17,w1,w0,w5],[w88,w4,w3,w2,w23,w1,w0],[w88,w4,w3,w2,w9,w1,w0],[w88,w4,w3,w2,w1,w0],[w88,w4,w3,w2,w1,w0,w5],[w88,w4,w3,w2,w1,w0,w55],[w31,w6,w4,w3,w2,w20,w0],[w31,w6,w4,w3,w1,w30,w5],[w31,w6,w4,w3,w1,w46,w5],[w31,w44,w4,w3,w2,w1,w0],[w31,w164,w4,w3,w1,w0,w5],[w31,w4,w3,w2,w20,w0,w11],[w31,w4,w3,w156,w1,w0,w5],[w31,w4,w3,w17,w1,w0,w5],[w31,w4,w3,w1,w30,w5,w11],[w420,w3,w2,w20,w0,w5],[w69,w47,w4,w3,w2,w1,w0],[w69,w70,w3,w2,w1,w0,w5],[w69,w70,w14,w2,w1,w0,w5],[w69,w10,w14,w2,w1,w0,w5],[w69,w38,w3,w2,w1,w0,w11],[w69,w71,w3,w2,w1,w0,w5],[w69,w4,w3,w2,w1,w0,w130],[w69,w4,w3,w2,w1,w53,w5],[w69,w4,w41,w2,w1,w0,w5],[w69,w4,w14,w2,w1,w0,w11],[w15,w8,w7,w4,w1,w0,w11],[w15,w8,w71,w3,w1,w0,w5],[w15,w47,w4,w3,w1,w0,w5],[w15,w70,w14,w2,w1,w0,w5],[w15,w10,w25,w2,w1,w0,w5],[w15,w10,w14,w2,w1,w0,w5],[w15,w7,w6,w4,w1,w0,w13],[w15,w25,w64,w2,w1,w0,w5],[w15,w25,w4,w2,w1,w0,w5],[w15,w25,w4,w9,w1,w0,w5],[w15,w25,w91,w2,w1,w0,w5],[w15,w25,w12,w2,w1,w0,w5],[w15,w144,w4,w2,w1,w0,w5],[w15,w38,w26,w2,w1,w0,w5],[w15,w38,w3,w9,w1,w0,w5],[w15,w38,w3,w1,w0,w5,w13],[w15,w38,w14,w2,w1,w0,w5],[w15,w498,w3,w2,w1,w0,w5],[w15,w64,w14,w2,w1,w0,w5],[w15,w79,w3,w9,w1,w0,w5],[w15,w167,w3,w9,w1,w0,w5],[w15,w71,w3,w9,w1,w0,w5],[w15,w4,w135,w2,w1,w0,w5],[w15,w4,w3,w9,w249,w1,w0],[w15,w4,w3,w9,w1,w0,w227],[w15,w4,w3,w9,w1,w53,w5],[w15,w4,w3,w9,w74,w0,w5],[w15,w4,w3,w9,w48,w0,w5],[w15,w4,w3,w48,w0,w5,w13],[w15,w4,w41,w9,w1,w0,w5],[w15,w4,w14,w2,w1,w0,w5],[w15,w4,w14,w9,w1,w0,w5],[w15,w347,w3,w2,w1,w0,w5],[w15,w521,w3,w2,w1,w0,w5],[w15,w91,w3,w2,w1,w53,w5],[w15,w91,w3,w2,w74,w0,w5],[w15,w91,w14,w2,w1,w0,w5],[w15,w52,w14,w2,w1,w0,w5],[w15,w3,w101,w2,w1,w0,w5],[w15,w3,w87,w2,w1,w0,w5],[w15,w3,w281,w2,w1,w0,w5],[w15,w3,w128,w2,w1,w0,w5],[w15,w3,w12,w2,w1,w53,w5],[w15,w3,w12,w2,w74,w0,w5],[w15,w14,w12,w2,w1,w0,w5],[w15,w14,w188,w2,w1,w0,w5],[w201,w4,w3,w9,w1,w0,w5],[w201,w3,w87,w2,w1,w0,w5],[w201,w3,w87,w1,w0,w5],[w421,w4,w3,w9,w1,w0,w5],[w257,w47,w4,w3,w2,w1,w0],[w257,w47,w4,w3,w1,w0,w5],[w116,w47,w4,w3,w1,w0,w5],[w116,w25,w4,w2,w1,w0,w5],[w116,w4,w14,w2,w1,w0,w5],[w159,w8,w4,w3,w2,w1,w0],[w159,w4,w3,w2,w51,w1,w0],[w159,w4,w3,w2,w1,w0,w5],[w159,w4,w3,w2,w1,w0,w13],[w159,w4,w3,w40,w1,w0,w5],[w178,w91,w3,w2,w1,w0,w5],[w178,w522,w3,w2,w1,w0,w5],[w178,w3,w12,w2,w1,w0,w5],[w422,w10,w3,w2,w1,w0,w5],[w303,w4,w3,w9,w1,w0,w5],[w8,w47,w10,w3,w1,w0,w5],[w8,w47,w236,w3,w1,w0,w5],[w8,w47,w52,w3,w2,w1,w0],[w8,w47,w350,w3,w2,w1,w0],[w8,w47,w3,w12,w2,w1,w0],[w8,w427,w4,w3,w2,w1,w0],[w8,w70,w6,w3,w2,w1,w0],[w8,w70,w6,w14,w2,w1,w0],[w8,w70,w3,w2,w1,w0,w11],[w8,w10,w6,w26,w2,w1,w0],[w8,w10,w6,w42,w3,w1,w0],[w8,w10,w6,w3,w17,w1,w0],[w8,w10,w6,w3,w1,w0,w13],[w8,w10,w6,w14,w2,w1,w0],[w8,w10,w6,w2,w1,w0,w11],[w8,w10,w3,w81,w2,w1,w0],[w8,w10,w3,w2,w51,w1,w0],[w8,w10,w3,w2,w23,w1,w0],[w8,w10,w3,w2,w1,w0,w93],[w8,w10,w3,w2,w84,w0,w5],[w8,w10,w3,w2,w20,w0,w5],[w8,w10,w3,w17,w1,w0,w5],[w8,w10,w3,w40,w1,w0,w5],[w8,w63,w3,w2,w1,w0,w11],[w8,w78,w6,w3,w2,w1,w0],[w8,w78,w26,w2,w1,w0,w5],[w8,w78,w3,w32,w2,w1,w0],[w8,w78,w3,w2,w1,w0,w11],[w8,w78,w14,w2,w1,w0,w5],[w8,w89,w6,w42,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 189) (nx := stop_x_5) (decHints stop_P 439 [0xf8e1df0a11df0610,0xf12df0bfab12df28,0x22df71f44f43f06f,0xdb06d03bf06b0df5,0x12f0d1df68f302df,0x5c1df07f0c1df92f,0x92f07fb7f07c1df0,0x2ec1df75f8bbc1df,0xb7b66ca5fab7b7b6,0xab0b24f66baafab0,0x7b675fa8fa26bf5f,0x8fa42df6b74fab0b,0xfa2f25b1df2f3f0c,0xb1dfa2f277f26b1d,0x23afbb1df2ab1df9,0x6285f26b1dfab1df,0x610622060a11df06,0x17f551af1ecf3060,0xb037f27f95f1fcf1,0x1dfbb1df0e27b224,0x22f6af2029b1df5b,0xad1df09d1df67af0,0x22f16af021b5f61f,0xf04f0baf22f0b5f1,0xf0606dd002f2af67,0xf612df2027f1dfe7,0xa11df0671f0bf2ea,0xf02020206d22df60,0x8f202af432df0053,0xb0df06020202120a,0xdf210e8f036f0606,0x102314b2171fc12,0x2a03023a1020202,0x3f3af4b1df87faac,0x2df027a1df8b1dff,0xdf60daf1c02df372,0xf714bf26b0df0e02,0xbab0e7bab6602664,0xb7f02ab7ba0fa0fa,0xc7fee1df2b7be7f4,0x2df9af9d1df4d1df,0x27b047b02e22dff2,0xdf81f53f7b0474f0,0x4ffe1df002022042,0xf0e0a200a300a221,0x2dfb8f3e00b4e0b8,0x42dfe8f3e0a20013,0x1ca2e03c3e017bfd,0xac1df02ec1caaeca,0x1df02024af40b024,0x12e040b020b12f0c,0x1df200207c1df100,0xdfcaf32f632f06ec,0x661b5f7f1df166f1,0xc1ed1df7b619af7b,0x1df662022f66161a,0x97f1c1df3c1df61e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w8,w89,w6,w3,w2,w1,w0],[w8,w142,w6,w26,w2,w1,w0],[w8,w142,w6,w3,w2,w1,w0],[w8,w142,w3,w2,w1,w0,w11],[w8,w76,w6,w3,w2,w1,w0],[w8,w76,w3,w2,w1,w0,w11],[w8,w449,w3,w2,w1,w0,w5],[w8,w160,w3,w2,w1,w0,w5],[w8,w58,w6,w3,w2,w1,w0],[w8,w58,w3,w2,w1,w0,w5],[w8,w58,w3,w2,w1,w0,w11],[w8,w58,w3,w1,w0,w5,w13],[w8,w450,w3,w2,w1,w0,w5],[w8,w7,w6,w12,w2,w1,w0],[w8,w6,w64,w3,w2,w1,w0],[w8,w6,w71,w3,w2,w1,w0],[w8,w6,w126,w3,w2,w1,w0],[w8,w6,w4,w42,w3,w1,w46],[w8,w6,w4,w127,w2,w1,w0],[w8,w6,w4,w3,w2,w1,w53],[w8,w6,w4,w3,w2,w1,w30],[w8,w6,w4,w3,w2,w1,w46],[w8,w6,w4,w41,w2,w1,w0],[w8,w6,w28,w12,w2,w1,w0],[w8,w232,w4,w3,w2,w1,w0],[w8,w44,w4,w3,w2,w1,w0],[w8,w163,w4,w3,w2,w1,w0],[w8,w56,w4,w3,w1,w0,w5],[w8,w164,w4,w3,w2,w1,w0],[w8,w100,w3,w2,w1,w0,w11],[w8,w38,w3,w81,w2,w1,w0],[w8,w38,w3,w2,w1,w0,w93],[w8,w38,w3,w2,w1,w0,w11],[w8,w64,w3,w2,w51,w1,w0],[w8,w64,w3,w2,w1,w0,w93],[w8,w64,w3,w2,w1,w0,w11],[w8,w237,w3,w2,w1,w0,w11],[w8,w343,w3,w2,w1,w0,w5],[w8,w79,w3,w2,w1,w0,w11],[w8,w4,w26,w66,w2,w1,w0],[w8,w4,w26,w2,w246,w1,w0],[w8,w4,w26,w2,w50,w1,w0],[w8,w4,w42,w3,w17,w1,w0],[w8,w4,w42,w3,w1,w0,w11],[w8,w4,w213,w3,w2,w1,w0],[w8,w4,w3,w72,w2,w1,w0],[w8,w4,w3,w186,w2,w1,w0],[w8,w4,w3,w587,w2,w1,w0],[w8,w4,w3,w81,w2,w1,w0],[w8,w4,w3,w2,w156,w1,w0],[w8,w4,w3,w2,w246,w1,w0],[w8,w4,w3,w2,w247,w1,w0],[w8,w4,w3,w2,w600,w1,w0],[w8,w4,w3,w2,w250,w1,w0],[w8,w4,w3,w2,w1,w30,w11],[w8,w4,w3,w2,w84,w0,w11],[w8,w4,w3,w2,w48,w0,w11],[w8,w4,w3,w2,w67,w0,w11],[w8,w4,w3,w2,w20,w0,w11],[w8,w4,w3,w17,w1,w0,w11],[w8,w4,w3,w50,w1,w0,w13],[w8,w4,w3,w40,w1,w0,w11],[w8,w4,w3,w9,w1,w0,w68],[w8,w4,w3,w9,w1,w53,w5],[w8,w4,w3,w9,w1,w30,w5],[w8,w4,w3,w1,w30,w5,w13],[w8,w4,w66,w14,w2,w1,w0],[w8,w4,w14,w2,w50,w1,w0],[w8,w52,w3,w66,w2,w1,w0],[w8,w52,w3,w81,w2,w1,w0],[w8,w52,w3,w2,w50,w1,w0],[w8,w52,w3,w2,w1,w30,w5],[w8,w3,w66,w12,w2,w1,w0],[w8,w3,w66,w366,w2,w1,w0],[w8,w3,w101,w2,w1,w0,w11],[w8,w3,w87,w2,w1,w0,w11],[w8,w3,w12,w81,w2,w1,w0],[w8,w3,w12,w2,w50,w1,w0],[w8,w3,w12,w2,w1,w30,w5],[w141,w10,w6,w3,w2,w1,w0],[w141,w10,w3,w2,w1,w0,w11],[w141,w58,w3,w2,w1,w0,w5],[w141,w6,w4,w3,w2,w1,w0],[w141,w3,w92,w1,w0,w5],[w141,w3,w109,w2,w1,w0,w5],[w24,w70,w3,w2,w1,w0,w5],[w24,w10,w7,w3,w1,w0,w5],[w24,w10,w3,w2,w1,w0,w5],[w24,w10,w3,w9,w1,w0,w5],[w24,w63,w3,w2,w1,w0,w5],[w24,w78,w3,w2,w1,w0,w5],[w24,w76,w3,w2,w1,w0,w5],[w24,w315,w3,w2,w1,w0,w5],[w24,w7,w100,w3,w1,w0,w5],[w24,w7,w4,w19,w1,w0,w11],[w24,w7,w4,w3,w1,w0,w5],[w24,w7,w4,w9,w1,w0,w5],[w24,w7,w240,w3,w1,w0,w5],[w24,w7,w3,w12,w1,w0,w5],[w24,w104,w4,w3,w1,w0,w5],[w24,w25,w4,w9,w1,w0,w5],[w24,w44,w4,w3,w2,w1,w0],[w24,w49,w4,w3,w2,w1,w0],[w24,w144,w4,w3,w1,w0,w5],[w24,w133,w4,w3,w1,w0,w5],[w24,w100,w3,w2,w1,w0,w5],[w24,w100,w3,w9,w1,w0,w5],[w24,w38,w3,w2,w1,w0,w5],[w24,w64,w3,w2,w1,w0,w5],[w24,w79,w3,w2,w1,w0,w5],[w24,w4,w28,w9,w1,w0,w5],[w24,w4,w42,w3,w1,w0,w5],[w24,w4,w3,w41,w1,w0,w5],[w24,w4,w3,w54,w1,w0,w5],[w24,w4,w3,w81,w2,w1,w0],[w24,w4,w3,w2,w23,w1,w0],[w24,w4,w3,w2,w1,w30,w5],[w24,w4,w3,w2,w48,w0,w5],[w24,w4,w3,w2,w67,w0,w5],[w24,w4,w3,w2,w20,w0,w5],[w24,w4,w3,w2,w20,w0,w11],[w24,w4,w3,w17,w1,w0,w5],[w24,w4,w3,w190,w1,w0,w5],[w24,w4,w3,w23,w9,w1,w0],[w24,w4,w3,w23,w1,w0,w55],[w24,w4,w3,w40,w1,w0,w5],[w24,w4,w3,w40,w1,w0,w11],[w24,w4,w3,w9,w1,w0,w5],[w24,w4,w14,w9,w1,w0,w5],[w24,w240,w3,w9,w1,w0,w5],[w24,w3,w563,w2,w1,w0,w5],[w24,w3,w87,w2,w1,w0,w5],[w24,w3,w12,w9,w1,w0,w5],[w180,w10,w3,w2,w1,w0,w5],[w180,w496,w3,w2,w1,w0,w5],[w180,w38,w3,w2,w1,w0,w5],[w47,w10,w3,w1,w0,w5],[w47,w6,w4,w3,w2,w1,w0],[w47,w25,w4,w3,w2,w1,w0],[w47,w236,w3,w1,w0,w5],[w47,w38,w3,w1,w0,w5],[w47,w4,w275,w3,w2,w1,w0],[w47,w4,w275,w3,w1,w0,w5],[w47,w4,w26,w3,w2,w1,w0],[w47,w4,w26,w3,w1,w0,w5],[w47,w4,w19,w3,w2,w1,w0],[w47,w4,w65,w3,w2,w1,w0],[w47,w4,w3,w14,w2,w1,w0],[w47,w4,w3,w14,w1,w0,w5],[w47,w4,w3,w186,w2,w1,w0],[w47,w4,w3,w186,w1,w0,w5],[w47,w4,w3,w50,w1,w0,w5],[w47,w4,w3,w9,w1,w0,w5],[w47,w52,w3,w2,w1,w0],[w47,w350,w3,w2,w1,w0],[w47,w3,w12,w2,w1,w0],[w70,w78,w3,w2,w1,w0,w5],[w70,w6,w14,w2,w1,w0,w5],[w70,w26,w3,w2,w1,w0,w5],[w70,w19,w14,w2,w1,w0,w5],[w70,w3,w14,w2,w1,w0,w5],[w70,w3,w101,w2,w1,w0,w5],[w70,w14,w87,w2,w1,w0,w5],[w70,w14,w2,w9,w1,w0,w5],[w260,w3,w57,w2,w1,w0,w11],[w260,w3,w14,w2,w1,w0,w5],[w308,w7,w3,w2,w1,w0,w5],[w308,w3,w2,w1,w0,w5],[w202,w44,w4,w3,w2,w1,w0],[w203,w6,w3,w72,w2,w1,w0],[w203,w6,w3,w2,w1,w0,w13],[w203,w3,w72,w2,w1,w0,w5],[w203,w3,w72,w2,w1,w0,w13],[w10,w312,w3,w9,w1,w0,w5],[w10,w313,w3,w2,w1,w0,w5],[w10,w161,w6,w3,w2,w1,w0],[w10,w161,w3,w2,w1,w0,w11],[w10,w314,w3,w2,w1,w0,w5],[w10,w103,w3,w17,w1,w0,w5],[w10,w7,w3,w17,w1,w0,w5],[w10,w6,w44,w2,w1,w0,w5],[w10,w6,w358,w3,w2,w1,w0],[w10,w6,w3,w72,w2,w1,w0],[w10,w6,w3,w57,w2,w1,w0],[w10,w6,w3,w2,w23,w1,w0],[w10,w6,w3,w2,w251,w1,w0],[w10,w6,w3,w2,w1,w0,w99],[w10,w6,w3,w2,w1,w0,w388],[w10,w6,w3,w2,w1,w53,w5],[w10,w6,w3,w2,w1,w46,w5],[w10,w6,w3,w2,w74,w0,w5],[w10,w6,w3,w2,w112,w0,w5],[w10,w6,w14,w2,w1,w0,w5],[w10,w6,w2,w50,w1,w0,w5],[w10,w25,w3,w2,w1,w0,w5],[w10,w25,w2,w9,w1,w0,w5],[w10,w44,w2,w1,w0,w5],[w10,w182,w3,w2,w1,w0,w5],[w10,w19,w3,w2,w1,w53,w5],[w10,w19,w3,w2,w74,w0,w5],[w10,w19,w14,w2,w1,w0,w5],[w10,w19,w32,w2,w1,w0,w11],[w10,w19,w2,w50,w1,w0,w5],[w10,w3,w72,w2,w1,w0,w5],[w10,w3,w72,w2,w1,w0,w13],[w10,w3,w57,w2,w1,w0,w11],[w10,w3,w14,w2,w1,w0,w5],[w10,w3,w109,w2,w23,w1,w0],[w10,w3,w32,w2,w20,w0,w5],[w10,w3,w32,w17,w1,w0,w5],[w10,w3,w32,w40,w1,w0,w5],[w10,w3,w81,w2,w1,w0,w5],[w10,w3,w81,w2,w1,w0,w11],[w10,w3,w2,w51,w1,w0,w13],[w10,w3,w2,w368,w1,w0,w5],[w10,w3,w2,w17,w1,w0,w5],[w10,w3,w2,w23,w1,w0,w5],[w10,w3,w2,w23,w1,w0,w102],[w10,w3,w2,w23,w1,w0,w11],[w10,w3,w2,w23,w1,w0,w13],[w10,w3,w2,w23,w1,w0,w55],[w10,w3,w2,w373,w1,w0,w5],[w10,w3,w2,w20,w0,w5,w13],[w10,w3,w2,w153,w0,w5,w13],[w10,w3,w17,w9,w1,w0,w5],[w10,w14,w2,w9,w1,w0,w5],[w204,w6,w3,w2,w1,w0,w13],[w204,w25,w3,w2,w1,w0,w5],[w204,w3,w2,w153,w0,w5,w13],[w439,w44,w4,w3,w2,w1,w0],[w63,w6,w3,w2,w1,w0,w13],[w63,w25,w3,w2,w1,w0,w5],[w63,w44,w2,w1,w0,w5],[w63,w182,w3,w2,w1,w0,w5],[w63,w19,w3,w2,w1,w53,w5],[w63,w3,w72,w2,w1,w0,w5],[w63,w3,w14,w2,w1,w0,w5],[w63,w3,w2,w17,w1,w0,w5],[w63,w3,w2,w20,w0,w5,w13],[w440,w6,w4,w3,w2,w1,w0],[w311,w6,w3,w2,w1,w0,w5],[w441,w3,w2,w9,w1,w0,w5],[w78,w26,w2,w1,w0,w5],[w78,w3,w57,w2,w1,w0,w5],[w78,w3,w14,w2,w1,w0,w5],[w78,w14,w2,w1,w0,w5],[w89,w6,w49,w3,w2,w1,w0],[w89,w6,w19,w3,w2,w1,w0],[w89,w6,w3,w2,w1,w0,w13],[w89,w6,w3,w2,w1,w46,w5],[w89,w6,w3,w2,w112,w0,w5],[w89,w3,w2,w17,w1,w0,w5],[w142,w3,w14,w2,w1,w0,w5],[w76,w6,w3,w2,w1,w0,w13],[w76,w25,w3,w2,w1,w0,w5],[w76,w3,w14,w2,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 189) (nx := stop_x_5) (decHints stop_P 370 [0x32f004b600161620,0x2021e5f006f1df00,0x48f01097f702df21,0x16220671fb12df20,0x2dfc8f6132df0022,0x20a8f2a42dfd8f04,0xf61042dfe22df612,0x1d2f78f6181ff22d,0x2dfc8f10136f0621,0xf6226bf2002d8fa4,0x4b662e00e606f42d,0xe60e09909660e0,0x22df00622f060616,0x671fa12df20a7f9,0xb0020202020922df,0x4b0fb063a24b04b4,0xf1d2f26f6137b606,0x10020a0e21e1aca7,0x2992008c1df02206,0xc1df99b22df4af02,0x2df0290b0a02990f,0xc1df0200202002b2,0x24cc1df20288f04b,0x95c1df20e0202020,0xdc1df2995af2009,0x2a8af8bf0a20a990,0x1ca4b1e02a7af1e0,0x2b7b1e26d1df22ec,0x21ad1df661601012,0x21211201128d1df2,0xb222ba5f23b3b60e,0xb7b2022bed1df2b7,0x22b5f11f3f0e0222,0xb20222baaf23b0b,0x1df0e1df1e61022b,0x4e1df220222f008a,0xe1df02402df9a1df,0xdf97f2af0012df27,0x2202112]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:=[[w76,w3,w2,w17,w1,w0,w5],[w76,w3,w2,w23,w1,w0,w5],[w312,w4,w3,w9,w1,w0,w5],[w313,w160,w3,w2,w1,w0,w5],[w262,w6,w3,w2,w1,w0,w5],[w262,w3,w2,w1,w0,w5],[w160,w3,w2,w1,w0,w5,w13],[w161,w58,w3,w2,w1,w0,w5],[w161,w4,w3,w2,w1,w0,w11],[w161,w3,w2,w1,w0,w5,w102],[w314,w4,w3,w2,w1,w0,w5],[w58,w6,w3,w2,w1,w0],[w58,w6,w3,w2,w1,w0,w5],[w58,w3,w14,w2,w1,w0,w5],[w58,w3,w2,w9,w1,w0,w5],[w58,w3,w2,w1,w0,w5],[w58,w3,w2,w1,w0,w5,w11],[w58,w3,w2,w1,w0,w5,w13],[w58,w3,w2,w1,w0,w11],[w315,w3,w2,w1,w0,w5,w11],[w451,w3,w2,w1,w0,w5],[w103,w44,w4,w3,w2,w1,w0],[w7,w6,w4,w3,w1,w46,w5],[w7,w6,w42,w12,w1,w0,w5],[w7,w6,w57,w12,w2,w1,w0],[w7,w6,w12,w2,w1,w0,w99],[w7,w6,w12,w2,w1,w0,w13],[w7,w6,w12,w17,w1,w0,w5],[w7,w25,w12,w2,w1,w0,w5],[w7,w44,w4,w2,w1,w0,w5],[w7,w44,w4,w2,w1,w0,w11],[w7,w144,w4,w3,w1,w0,w5],[w7,w4,w135,w3,w1,w0,w5],[w7,w4,w19,w83,w1,w0,w11],[w7,w4,w3,w17,w1,w0,w5],[w7,w4,w2,w23,w1,w0,w11],[w7,w4,w2,w23,w1,w0,w55],[w7,w4,w2,w219,w1,w0,w11],[w7,w4,w2,w40,w1,w0,w11],[w7,w4,w2,w9,w20,w0,w5],[w7,w4,w2,w20,w0,w5,w11],[w7,w4,w2,w20,w0,w11],[w7,w4,w17,w9,w1,w0,w5],[w7,w91,w2,w51,w1,w0,w5],[w7,w3,w101,w2,w1,w0,w5],[w7,w3,w12,w17,w1,w0,w5],[w7,w12,w2,w51,w1,w0,w5],[w7,w12,w2,w17,w1,w0,w5],[w7,w12,w2,w23,w1,w0,w5],[w7,w12,w2,w219,w1,w0,w5],[w7,w12,w2,w40,w1,w0,w5],[w7,w12,w2,w20,w0,w5],[w456,w4,w2,w9,w1,w0,w5],[w316,w44,w4,w3,w2,w1,w0],[w316,w44,w4,w2,w1,w0,w5],[w181,w6,w4,w3,w2,w1,w0],[w181,w4,w3,w57,w2,w1,w0],[w181,w4,w3,w2,w1,w0,w5],[w181,w4,w3,w2,w1,w0,w11],[w181,w4,w2,w50,w1,w0,w5],[w104,w44,w4,w2,w1,w0,w5],[w104,w4,w3,w17,w1,w0,w5],[w104,w4,w2,w20,w0,w5,w11],[w162,w4,w19,w41,w2,w1,w0],[w162,w4,w3,w2,w1,w0,w13],[w6,w466,w4,w3,w2,w1,w0],[w6,w56,w4,w2,w1,w0,w5],[w6,w49,w4,w3,w2,w1,w46],[w6,w154,w4,w3,w2,w1,w0],[w6,w22,w4,w3,w2,w20,w0],[w6,w22,w4,w3,w1,w30,w5],[w6,w22,w4,w3,w1,w46,w5],[w6,w38,w26,w3,w2,w1,w0],[w6,w38,w3,w2,w1,w0,w13],[w6,w342,w4,w3,w2,w1,w0],[w6,w64,w3,w2,w1,w0,w13],[w6,w79,w3,w2,w1,w0,w13],[w6,w71,w19,w3,w2,w1,w0],[w6,w4,w28,w41,w1,w0,w5],[w6,w4,w26,w14,w2,w1,w0],[w6,w4,w26,w2,w1,w0,w13],[w6,w4,w42,w3,w279,w1,w0],[w6,w4,w42,w3,w2,w20,w0],[w6,w4,w42,w3,w61,w1,w0],[w6,w4,w42,w3,w40,w1,w0],[w6,w4,w42,w41,w1,w0,w5],[w6,w4,w213,w3,w2,w1,w0],[w6,w4,w127,w2,w1,w0,w13],[w6,w4,w19,w3,w2,w1,w53],[w6,w4,w19,w3,w2,w1,w46],[w6,w4,w19,w41,w2,w1,w0],[w6,w4,w358,w3,w2,w1,w0],[w6,w4,w538,w3,w2,w1,w0],[w6,w4,w540,w3,w2,w1,w0],[w6,w4,w3,w72,w2,w1,w0],[w6,w4,w3,w72,w2,w174,w0],[w6,w4,w3,w152,w2,w1,w0],[w6,w4,w3,w279,w2,w1,w0],[w6,w4,w3,w560,w2,w1,w0],[w6,w4,w3,w168,w2,w1,w0],[w6,w4,w3,w81,w2,w1,w0],[w6,w4,w3,w2,w17,w84,w0],[w6,w4,w3,w2,w17,w20,w0],[w6,w4,w3,w2,w217,w1,w0],[w6,w4,w3,w2,w251,w1,w0],[w6,w4,w3,w2,w1,w30,w13],[w6,w4,w3,w2,w1,w30,w193],[w6,w4,w3,w2,w1,w46,w5],[w6,w4,w3,w2,w1,w46,w13],[w6,w4,w3,w2,w1,w46,w656],[w6,w4,w3,w2,w48,w0,w13],[w6,w4,w3,w2,w67,w0,w13],[w6,w4,w3,w2,w112,w0,w13],[w6,w4,w3,w2,w112,w46,w5],[w6,w4,w3,w2,w20,w0,w13],[w6,w4,w3,w2,w153,w0,w13],[w6,w4,w3,w2,w174,w0],[w6,w4,w3,w2,w174,w0,w13],[w6,w4,w3,w2,w30,w226,w5],[w6,w4,w3,w2,w46,w654,w5],[w6,w4,w3,w61,w17,w1,w0],[w6,w4,w3,w17,w40,w1,w0],[w6,w4,w3,w9,w1,w46,w5],[w6,w4,w214,w41,w2,w1,w0],[w6,w4,w41,w2,w1,w0,w13],[w6,w4,w41,w17,w1,w0,w5],[w6,w4,w14,w2,w1,w0,w13],[w6,w4,w2,w50,w1,w0,w13],[w6,w4,w2,w40,w1,w0,w11],[w6,w4,w2,w9,w1,w0,w68],[w6,w4,w2,w1,w30,w5,w11],[w6,w4,w2,w1,w46,w5,w11],[w6,w4,w2,w20,w0,w11],[w6,w28,w12,w2,w1,w0,w13],[w6,w42,w128,w2,w1,w0,w5],[w6,w3,w72,w12,w2,w1,w0],[w6,w3,w72,w577,w2,w1,w0],[w6,w3,w101,w2,w1,w0],[w6,w3,w565,w2,w1,w0,w5],[w6,w3,w280,w2,w1,w46,w5],[w6,w3,w12,w2,w1,w46,w5],[w6,w12,w2,w156,w1,w0,w5],[w232,w4,w19,w3,w2,w1,w0],[w321,w4,w19,w3,w2,w1,w0],[w25,w49,w4,w3,w2,w1,w0],[w25,w144,w4,w2,w1,w0,w5],[w25,w132,w4,w2,w1,w0,w5],[w25,w38,w3,w2,w1,w0,w5],[w25,w64,w3,w2,w1,w0,w5],[w25,w79,w3,w2,w1,w0,w5],[w25,w4,w28,w9,w1,w0,w5],[w25,w4,w26,w2,w1,w0,w5],[w25,w4,w127,w2,w1,w0,w5],[w25,w4,w3,w72,w2,w1,w0],[w25,w4,w3,w2,w23,w1,w0],[w25,w4,w3,w2,w1,w30,w5],[w25,w4,w3,w2,w48,w0,w5],[w25,w4,w3,w2,w67,w0,w5],[w25,w4,w3,w2,w20,w0,w5],[w25,w4,w3,w2,w153,w0,w5],[w25,w4,w41,w2,w1,w0,w5],[w25,w4,w14,w2,w1,w0,w5],[w25,w4,w54,w2,w1,w0,w5],[w25,w4,w2,w23,w9,w1,w0],[w25,w4,w2,w23,w1,w0,w55],[w25,w4,w2,w50,w1,w0,w5],[w25,w4,w2,w50,w1,w0,w13],[w25,w4,w2,w9,w1,w0,w5],[w25,w4,w17,w9,w1,w0,w5],[w25,w28,w12,w2,w1,w0,w5],[w25,w12,w2,w17,w1,w0,w5],[w25,w12,w2,w9,w1,w0,w5],[w44,w490,w4,w3,w2,w1,w0],[w44,w210,w4,w3,w2,w1,w0],[w44,w22,w4,w3,w2,w1,w0],[w44,w4,w356,w3,w2,w1,w0],[w44,w4,w356,w2,w1,w0,w5],[w44,w4,w42,w3,w2,w1,w0],[w44,w4,w42,w2,w1,w0,w5],[w44,w4,w3,w32,w2,w1,w0],[w44,w4,w3,w83,w2,w1,w0],[w44,w4,w3,w2,w17,w1,w0],[w44,w4,w3,w2,w217,w1,w0],[w44,w4,w2,w17,w1,w0,w5],[w44,w4,w2,w217,w1,w0,w5],[w44,w4,w2,w40,w1,w0,w5],[w44,w4,w2,w9,w1,w0,w5],[w44,w4,w2,w20,w0,w5],[w182,w4,w3,w2,w20,w0,w5],[w322,w4,w3,w2,w1,w0,w13],[w163,w4,w19,w3,w2,w1,w0],[w163,w4,w3,w2,w1,w0,w13],[w467,w4,w3,w2,w1,w0,w5],[w323,w56,w4,w3,w1,w0,w5],[w323,w56,w4,w2,w1,w0,w5],[w468,w4,w3,w9,w1,w0,w5],[w469,w4,w2,w9,w1,w0,w5],[w56,w4,w357,w3,w1,w0,w5],[w56,w4,w357,w2,w1,w0,w5],[w56,w4,w3,w57,w1,w0,w5],[w56,w4,w3,w23,w1,w0,w5],[w56,w4,w3,w1,w0,w5,w99],[w56,w4,w3,w1,w0,w5,w386],[w56,w4,w3,w1,w0,w5,w13],[w56,w4,w3,w1,w0,w5,w55],[w56,w4,w2,w51,w1,w0,w5],[w56,w4,w2,w23,w1,w0,w5],[w56,w4,w2,w1,w0,w5,w93],[w56,w4,w2,w1,w0,w5,w386],[w56,w4,w2,w1,w0,w5,w11],[w56,w4,w2,w1,w0,w5,w55],[w56,w91,w2,w1,w0,w5],[w56,w12,w2,w9,w1,w0,w5],[w56,w12,w2,w1,w0,w5],[w49,w38,w26,w3,w2,w1,w0],[w49,w4,w213,w3,w2,w1,w0],[w49,w4,w3,w14,w2,w1,w0],[w49,w4,w3,w2,w17,w1,w0],[w49,w4,w3,w2,w1,w0,w55],[w49,w4,w3,w9,w1,w0,w13],[w49,w4,w2,w9,w1,w0,w11],[w49,w52,w3,w2,w1,w0],[w49,w3,w12,w2,w1,w0,w13],[w164,w22,w4,w3,w1,w0,w5],[w164,w4,w3,w2,w1,w0,w13],[w154,w4,w3,w2,w1,w0,w11],[w154,w52,w3,w2,w1,w0,w5],[w154,w3,w12,w2,w1,w0,w5],[w144,w4,w3,w2,w1,w0,w5],[w144,w4,w3,w9,w1,w0,w5],[w144,w4,w2,w9,w1,w0,w5],[w132,w4,w14,w2,w1,w0,w5],[w483,w4,w3,w2,w0,w5],[w133,w4,w3,w17,w1,w0,w5],[w493,w4,w3,w2,w1,w0,w5],[w340,w4,w3,w2,w1,w0,w11],[w495,w4,w3,w2,w1,w0,w5],[w22,w4,w3,w2,w20,w0,w11],[w22,w4,w3,w156,w1,w0,w5],[w22,w4,w3,w17,w1,w0,w5],[w22,w4,w3,w1,w30,w5,w11],[w100,w19,w3,w2,w1,w0,w11],[w100,w3,w14,w2,w1,w0,w5],[w38,w26,w3,w2,w1,w0,w5],[w38,w26,w3,w2,w1,w0,w11],[w38,w26,w3,w1,w0,w5,w13],[w38,w26,w2,w9,w1,w0,w5],[w38,w19,w3,w2,w1,w0,w11],[w38,w65,w3,w2,w1,w0,w5],[w38,w3,w14,w2,w1,w0,w5],[w38,w3,w81,w2,w1,w0,w5],[w38,w3,w81,w2,w1,w0,w11],[w38,w3,w2,w61,w1,w0,w5],[w38,w3,w2,w17,w1,w0,w5],[w38,w3,w2,w40,w1,w0,w5],[w38,w3,w2,w84,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 189) (nx := stop_x_5) (decHints stop_P 382 [0x1f1df3c0e0aa02a0,0x2014f199a00902b0,0xaf47f3f1df006caf,0xf7f1df0632f028cc,0xdf0caf9900662285,0xf8f1df00caf669f1,0x48fc5fc5f90b2257,0x11331133bf1df71f,0xababd2f3e3f642df,0xa7fbf1df5a1dff7f,0xb0e1e8f0ca1dfd5f,0xaf0af8b8b110af7,0xf1df6a1df08fabab,0x18f033c2f1da1dfe,0xf06b0df06ab0be5f,0xdaf024f20e0ae22d,0xdf654f702df042df,0x6f76b34fab0b7e1,0xf0f5f20e02df038f,0xb0bc02df34f38f63,0x48f16d1df1c70b20,0xd1df1c7706b0010b,0x102a8facea1df0b8,0xb1136b54f3063f1,0xf8b112df67fe5f6b,0xc1df402df23b012d,0xa221c21c7d1df123,0x12df01c5fec1c20e,0xdf32412df312df22,0xe258f612df32612,0xb0b0fb58ffaf1eaf,0x78b178b1912df8,0xb912df14f1121212,0xeaf1412df23bfaf8,0xe12df7edd7f2743f,0xf211b1bf70b4b21b,0x21bf12df744f8e1d,0x33111b522df70b4b,0x11df06722df16b0b,0x9a11df0e0993060a,0x90b660310606a0a9,0xe5f1200e12412df1,0x7babab7ba22df0e1,0xb6abb0f0202abab,0xdf26f052df6065bf,0x206bf20a0202aa12,0xf8f0ab12df78f30a,0x22df7ba02a202b0b,0x6b0b3f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:=[[w38,w3,w2,w20,w0,w5],[w38,w3,w17,w1,w0,w5],[w38,w14,w2,w9,w1,w0,w5],[w64,w3,w14,w2,w1,w0,w5],[w64,w3,w2,w51,w1,w0,w13],[w64,w3,w2,w17,w1,w0,w5],[w64,w3,w2,w23,w1,w0,w5],[w237,w3,w14,w2,w1,w0,w5],[w237,w3,w2,w17,w1,w0,w5],[w505,w4,w3,w2,w1,w0,w5],[w506,w3,w2,w1,w0,w5],[w166,w4,w3,w17,w1,w0,w5],[w79,w26,w3,w2,w1,w0,w5],[w79,w3,w14,w2,w1,w0,w5],[w79,w3,w2,w17,w1,w0,w5],[w79,w3,w2,w40,w1,w0,w5],[w79,w3,w17,w9,w1,w0,w5],[w79,w3,w17,w1,w0,w5],[w79,w14,w2,w9,w1,w0,w5],[w167,w3,w2,w23,w1,w0,w5],[w71,w26,w3,w2,w1,w0,w5],[w71,w19,w3,w2,w20,w0,w5],[w71,w3,w14,w2,w1,w0,w5],[w71,w3,w2,w51,w1,w0,w5],[w71,w3,w2,w17,w1,w0,w5],[w71,w3,w2,w23,w1,w0,w5],[w71,w3,w2,w40,w1,w0,w5],[w71,w3,w2,w20,w0,w5],[w126,w3,w14,w2,w1,w0,w5],[w126,w3,w2,w17,w1,w0,w5],[w126,w3,w2,w23,w1,w0,w5],[w4,w518,w3,w2,w1,w0,w5],[w4,w352,w3,w2,w1,w0,w13],[w4,w527,w3,w2,w1,w0,w5],[w4,w28,w14,w9,w1,w0,w5],[w4,w28,w54,w1,w0,w5,w11],[w4,w28,w2,w23,w1,w0,w11],[w4,w28,w2,w23,w1,w0,w55],[w4,w28,w17,w9,w1,w0,w5],[w4,w26,w149,w2,w1,w0,w5],[w4,w26,w3,w2,w118,w1,w0],[w4,w26,w3,w2,w1,w0,w130],[w4,w26,w3,w2,w1,w53,w5],[w4,w26,w3,w2,w74,w0,w5],[w4,w26,w3,w2,w48,w0,w5],[w4,w26,w66,w2,w1,w0,w5],[w4,w26,w54,w2,w1,w0,w5],[w4,w26,w2,w17,w1,w0,w5],[w4,w26,w2,w50,w1,w0,w5],[w4,w531,w3,w2,w1,w0,w5],[w4,w42,w136,w3,w1,w0,w5],[w4,w42,w19,w2,w1,w0,w11],[w4,w42,w3,w14,w1,w0,w5],[w4,w42,w3,w2,w20,w0,w5],[w4,w42,w3,w61,w1,w0,w5],[w4,w42,w3,w40,w1,w0,w5],[w4,w213,w3,w2,w1,w0,w5],[w4,w135,w3,w2,w1,w0,w5],[w4,w135,w3,w17,w1,w0,w5],[w4,w135,w3,w9,w1,w0,w5],[w4,w135,w14,w2,w1,w0,w5],[w4,w135,w2,w9,w1,w0,w5],[w4,w149,w3,w2,w1,w0,w5],[w4,w149,w14,w2,w1,w0,w5],[w4,w149,w2,w1,w0,w5],[w4,w136,w3,w2,w1,w0,w5],[w4,w136,w3,w17,w1,w0,w5],[w4,w136,w3,w1,w0,w5],[w4,w127,w2,w17,w1,w0,w5],[w4,w127,w2,w23,w1,w0,w5],[w4,w537,w3,w2,w1,w0,w5],[w4,w19,w3,w2,w247,w1,w0],[w4,w19,w3,w2,w250,w1,w0],[w4,w19,w3,w2,w1,w46,w5],[w4,w19,w3,w2,w48,w0,w11],[w4,w19,w3,w2,w20,w0,w130],[w4,w19,w3,w2,w20,w53,w5],[w4,w19,w41,w2,w1,w0,w11],[w4,w19,w41,w2,w1,w0,w255],[w4,w19,w41,w2,w20,w0,w5],[w4,w19,w14,w2,w1,w0,w11],[w4,w151,w14,w2,w1,w0,w5],[w4,w65,w3,w2,w118,w1,w0],[w4,w65,w3,w2,w48,w0,w5],[w4,w65,w41,w2,w1,w0,w5],[w4,w65,w14,w2,w1,w0,w5],[w4,w65,w54,w2,w1,w0,w5],[w4,w65,w2,w50,w1,w0,w5],[w4,w65,w2,w50,w1,w0,w13],[w4,w3,w72,w2,w17,w1,w0],[w4,w3,w72,w2,w20,w0,w5],[w4,w3,w72,w2,w174,w0,w5],[w4,w3,w72,w2,w174,w0,w13],[w4,w3,w66,w2,w20,w0,w5],[w4,w3,w214,w2,w1,w0,w11],[w4,w3,w214,w2,w1,w0,w255],[w4,w3,w277,w2,w20,w0,w5],[w4,w3,w546,w2,w1,w0,w5],[w4,w3,w41,w2,w20,w0,w5],[w4,w3,w41,w17,w1,w0,w5],[w4,w3,w41,w1,w30,w5],[w4,w3,w57,w2,w1,w0,w93],[w4,w3,w57,w2,w1,w0,w11],[w4,w3,w551,w2,w1,w0,w5],[w4,w3,w152,w2,w1,w0,w11],[w4,w3,w552,w2,w1,w0,w5],[w4,w3,w14,w81,w2,w1,w0],[w4,w3,w14,w2,w23,w1,w0],[w4,w3,w14,w2,w1,w0,w5],[w4,w3,w14,w2,w1,w0,w68],[w4,w3,w14,w2,w1,w53,w5],[w4,w3,w14,w2,w1,w30,w5],[w4,w3,w14,w2,w74,w0,w5],[w4,w3,w14,w2,w84,w0,w5],[w4,w3,w14,w2,w48,w0,w5],[w4,w3,w14,w2,w67,w0,w5],[w4,w3,w14,w2,w20,w0,w5],[w4,w3,w14,w17,w1,w0,w5],[w4,w3,w186,w2,w1,w0,w5],[w4,w3,w186,w2,w1,w0,w13],[w4,w3,w554,w2,w1,w0,w5],[w4,w3,w244,w2,w1,w0,w11],[w4,w3,w244,w2,w1,w0,w389],[w4,w3,w168,w2,w1,w0,w11],[w4,w3,w168,w2,w20,w0,w5],[w4,w3,w168,w2,w633,w0,w5],[w4,w3,w571,w2,w1,w0,w5],[w4,w3,w54,w2,w20,w0,w5],[w4,w3,w54,w2,w632,w0,w5],[w4,w3,w54,w17,w1,w0,w5],[w4,w3,w54,w1,w30,w5],[w4,w3,w32,w2,w20,w0,w11],[w4,w3,w32,w2,w20,w0,w13],[w4,w3,w32,w2,w153,w0,w13],[w4,w3,w171,w17,w1,w0,w5],[w4,w3,w83,w2,w20,w0,w5],[w4,w3,w83,w2,w20,w0,w11],[w4,w3,w83,w17,w1,w0,w5],[w4,w3,w83,w40,w1,w0,w5],[w4,w3,w83,w40,w1,w0,w11],[w4,w3,w2,w61,w118,w1,w0],[w4,w3,w2,w61,w48,w0,w5],[w4,w3,w2,w51,w1,w0,w99],[w4,w3,w2,w51,w1,w0,w192],[w4,w3,w2,w51,w1,w0,w13],[w4,w3,w2,w51,w1,w53,w5],[w4,w3,w2,w593,w1,w0,w5],[w4,w3,w2,w594,w1,w0,w5],[w4,w3,w2,w595,w1,w0,w5],[w4,w3,w2,w156,w1,w0,w13],[w4,w3,w2,w368,w1,w0,w5],[w4,w3,w2,w17,w23,w1,w0],[w4,w3,w2,w17,w1,w0,w5],[w4,w3,w2,w17,w1,w0,w68],[w4,w3,w2,w17,w1,w53,w5],[w4,w3,w2,w17,w1,w30,w5],[w4,w3,w2,w17,w1,w46,w5],[w4,w3,w2,w17,w74,w0,w5],[w4,w3,w2,w17,w84,w0,w5],[w4,w3,w2,w17,w48,w0,w5],[w4,w3,w2,w17,w67,w0,w5],[w4,w3,w2,w17,w112,w0,w5],[w4,w3,w2,w17,w20,w0,w5],[w4,w3,w2,w217,w1,w0,w5],[w4,w3,w2,w217,w1,w0,w11],[w4,w3,w2,w118,w40,w1,w0],[w4,w3,w2,w118,w20,w0],[w4,w3,w2,w23,w1,w0,w227],[w4,w3,w2,w23,w1,w0,w130],[w4,w3,w2,w23,w1,w0,w93],[w4,w3,w2,w23,w1,w0,w102],[w4,w3,w2,w23,w1,w0,w99],[w4,w3,w2,w23,w1,w0,w254],[w4,w3,w2,w23,w1,w0,w192],[w4,w3,w2,w23,w1,w0,w387],[w4,w3,w2,w23,w1,w0,w68],[w4,w3,w2,w23,w1,w0,w11],[w4,w3,w2,w23,w1,w0,w13],[w4,w3,w2,w23,w1,w0,w55],[w4,w3,w2,w23,w1,w53,w5],[w4,w3,w2,w23,w1,w30,w5],[w4,w3,w2,w605,w1,w0,w5],[w4,w3,w2,w373,w1,w0,w5],[w4,w3,w2,w606,w1,w0,w5],[w4,w3,w2,w607,w1,w0,w5],[w4,w3,w2,w248,w1,w0,w5],[w4,w3,w2,w248,w1,w0,w68],[w4,w3,w2,w248,w1,w0,w11],[w4,w3,w2,w248,w1,w0,w13],[w4,w3,w2,w50,w20,w0,w5],[w4,w3,w2,w40,w249,w1,w0],[w4,w3,w2,w40,w1,w0,w130],[w4,w3,w2,w40,w1,w53,w5],[w4,w3,w2,w40,w74,w0,w5],[w4,w3,w2,w40,w48,w0,w5],[w4,w3,w2,w40,w624,w0,w5],[w4,w3,w2,w1,w30,w650,w5],[w4,w3,w2,w1,w30,w5,w55],[w4,w3,w2,w1,w30,w11,w13],[w4,w3,w2,w1,w30,w11,w193],[w4,w3,w2,w1,w46,w651,w5],[w4,w3,w2,w1,w46,w5,w11],[w4,w3,w2,w84,w0,w5,w13],[w4,w3,w2,w67,w0,w5,w55],[w4,w3,w2,w67,w0,w11,w13],[w4,w3,w2,w112,w0,w5,w11],[w4,w3,w2,w20,w0,w130],[w4,w3,w2,w20,w53,w5],[w4,w3,w2,w30,w226,w5,w11],[w4,w3,w61,w17,w1,w0,w5],[w4,w3,w17,w190,w1,w0,w5],[w4,w3,w17,w23,w9,w1,w0],[w4,w3,w17,w50,w1,w0,w5],[w4,w3,w17,w40,w1,w0,w5],[w4,w3,w17,w9,w1,w0,w5],[w4,w3,w17,w48,w0,w5],[w4,w3,w23,w9,w1,w30,w5],[w4,w3,w9,w1,w30,w5,w13],[w4,w3,w9,w1,w30,w5,w55],[w4,w3,w9,w1,w30,w5,w193],[w4,w3,w9,w1,w46,w5],[w4,w3,w9,w30,w226,w5],[w4,w541,w2,w17,w1,w0,w5],[w4,w66,w14,w2,w1,w0,w5],[w4,w41,w2,w51,w1,w0,w5],[w4,w41,w2,w17,w1,w0,w5],[w4,w41,w2,w23,w1,w0,w5],[w4,w41,w2,w40,w1,w0,w5],[w4,w41,w2,w20,w0,w5],[w4,w14,w54,w2,w1,w0,w5],[w4,w14,w2,w17,w1,w0,w5],[w4,w14,w2,w23,w9,w1,w0],[w4,w14,w2,w23,w1,w0],[w4,w14,w2,w50,w1,w0,w5],[w4,w14,w2,w40,w1,w0,w5],[w4,w14,w2,w9,w1,w0,w5],[w4,w14,w2,w84,w0,w5],[w4,w14,w2,w20,w0,w5],[w4,w14,w17,w9,w1,w0,w5],[w4,w2,w9,w1,w30,w5,w11],[w134,w3,w14,w2,w1,w0,w5],[w134,w3,w2,w17,w1,w0,w5],[w134,w3,w2,w23,w9,w1,w0],[w134,w3,w2,w23,w1,w0],[w134,w3,w17,w9,w1,w0,w5],[w134,w14,w2,w9,w1,w0,w5],[w519,w3,w2,w1,w0,w5],[w347,w3,w2,w1,w0,w5],[w91,w3,w2,w51,w1,w0,w13],[w91,w3,w2,w17,w1,w0,w5],[w91,w3,w2,w218,w1,w0,w5],[w348,w3,w2,w50,w1,w0,w5],[w52,w26,w3,w32,w2,w1,w0],[w52,w26,w2,w9,w1,w0,w5],[w52,w3,w152,w2,w1,w0,w5],[w52,w3,w14,w2,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 189) (nx := stop_x_5) (decHints stop_P 523 [0xbaca6b0b378f7ba,0xa6b0b0e20202306b,0xb6afaa2f002a0a0,0x4f48b7b8b002306b,0xb77b7b8b8b7b2022,0x102bc7bbcbc24f77,0x542df35bf036f40b,0x200353fddaa22df,0x4fa1011e0fb00202,0x236b432df16f0b00,0x98fab77b6054f63f,0x1c32df3bf754f16b,0x42df1ac1e8f02102,0xfa53f9d1dfa0213d,0x353f6e1dfa53f3c7,0x1dfab2faac026b0b,0xbf28f64f016b0bad,0x98f0c32df0152df2,0xdf7b8b43fb0f63f4,0x4bf7f5f4aaf8b312,0x2df7b0af68ff32df,0xfb4b0b0271fd2fc0,0xe27b104b040b8b0,0xb8b14777b611010b,0xf28f177b60b0b477,0xb0af101377b1302d,0xac376c02df4bf617,0x6006060061e060,0x210299daf66962b,0xf06020202ab5fa21,0x381f7b69afa02136,0xf7b6ed1dfa060fb1,0xac0088f026af13d2,0xb1b0f60d1dfb0f2,0x40b010b1df47b0b4,0xcfa1dfa7ba7b617b,0xbf0e060061e0600a,0xcc1dfbc1df3a4565,0x10e0fbbf1df3118b,0x32bf7ba110fbac1c,0x1542df077f206b0b,0x6b1e106d0fb13a0e,0xb7b8b7b7b8b1163f,0xcbc212df0e77b8b7,0xbcf5f7a5f8bbc7bb,0xbac1cac1c1e16cbc,0x9f58f158fe6f2e0,0xac1e40e96c452e0,0x7b7b0af791df0012,0xaf7b7bb3f7b7b0af,0xb7b18ff32df0af60,0xfa10b3f7bb3fb3f7,0xd1dfa313316b0b7a,0xafa6b0b92f3381f4,0x2df6b0b75f33d2f8,0xb0bbafa20222f054,0xa0e06b0b003226,0x22f0e03d8f202199,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:=[[w52,w3,w81,w2,w1,w0],[w52,w3,w2,w17,w1,w0,w5],[w52,w3,w2,w23,w1,w0],[w52,w3,w2,w40,w1,w0,w5],[w52,w3,w2,w84,w0,w5],[w52,w14,w2,w9,w1,w0,w5],[w240,w3,w14,w2,w1,w0,w5],[w28,w3,w101,w2,w1,w0,w5],[w28,w12,w2,w17,w1,w0,w5],[w28,w12,w2,w23,w1,w0,w5],[w28,w12,w9,w1,w0,w5,w13],[w26,w3,w101,w2,w1,w0,w5],[w26,w3,w87,w2,w1,w0,w5],[w26,w87,w2,w1,w0,w5],[w42,w3,w170,w2,w1,w0,w5],[w42,w3,w12,w9,w1,w0,w5],[w3,w57,w12,w2,w1,w0,w11],[w3,w57,w579,w2,w1,w0,w5],[w3,w57,w216,w2,w1,w0,w11],[w3,w152,w12,w2,w1,w0,w5],[w3,w152,w580,w2,w1,w0,w5],[w3,w14,w101,w2,w1,w0,w5],[w3,w14,w363,w2,w1,w0,w5],[w3,w14,w87,w2,w1,w0,w5],[w3,w14,w12,w2,w1,w0,w5],[w3,w14,w216,w2,w1,w0,w5],[w3,w14,w188,w2,w1,w0,w5],[w3,w138,w87,w1,w0,w5],[w3,w101,w2,w9,w1,w0,w5],[w3,w101,w2,w1,w0,w11],[w3,w280,w2,w17,w1,w0,w5],[w3,w570,w2,w1,w0,w5],[w3,w87,w2,w9,w1,w0,w5],[w3,w87,w2,w1,w0,w5,w11],[w3,w87,w2,w1,w0,w5,w13],[w3,w576,w2,w9,w1,w0,w5],[w3,w281,w2,w9,w1,w0,w5],[w3,w170,w2,w17,w1,w0,w5],[w3,w128,w2,w9,w1,w0,w5],[w3,w12,w83,w9,w1,w0,w5],[w3,w12,w2,w51,w1,w0,w13],[w3,w12,w2,w17,w1,w0,w5],[w3,w12,w2,w23,w1,w0,w11],[w3,w12,w2,w23,w1,w0,w13],[w3,w12,w2,w23,w1,w0,w55],[w3,w12,w2,w218,w1,w0,w5],[w3,w12,w2,w50,w1,w0,w5],[w3,w12,w2,w50,w1,w0,w13],[w3,w12,w2,w9,w1,w53,w5],[w3,w12,w2,w9,w74,w0,w5],[w3,w12,w2,w1,w30,w5,w13],[w3,w12,w2,w1,w30,w5,w193],[w3,w12,w2,w1,w46,w5],[w3,w12,w2,w67,w0,w5,w13],[w3,w12,w2,w112,w0,w5],[w3,w12,w2,w30,w226,w5],[w3,w12,w17,w9,w1,w0,w5],[w14,w87,w2,w1,w0,w5],[w14,w12,w2,w9,w1,w0,w5],[w14,w188,w2,w9,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 189) (nx := stop_x_5) (decHints stop_P 152 [0xbbafa1e3b1e1df2,0x6b0b07f330e636b,0x42df8b1c4b0222f3,0xe7faa201120a23bf,0xa6bf00ace1df6bf0,0xfb0b0f1df2ec1c2e,0x9f1f1df13b152df,0x14b248f1c2f004b,0x222f020202202aa0,0x8b992200a3e022f0,0x3b3b0e2a3b3b8b,0x612dff8f006b0b,0x1faf13afeafeaf21,0xb0df0009f002b0df,0xe96d0e0912df1996,0xe012b9691df996c1,0xa2a1ec1caa1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4)))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1084 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w114,w15,w4,w3,w9,w1,w0,w5],[w114,w4,w26,w3,w2,w1,w0,w5],[w114,w4,w3,w14,w2,w1,w0,w5],[w114,w4,w3,w2,w17,w1,w0,w5],[w114,w4,w3,w2,w40,w1,w0,w5],[w114,w4,w3,w2,w20,w0,w5],[w39,w21,w6,w4,w3,w2,w1,w0],[w39,w21,w4,w3,w2,w1,w0,w5],[w39,w31,w6,w4,w3,w2,w1,w0],[w39,w8,w10,w3,w2,w1,w0,w5],[w39,w8,w6,w4,w3,w2,w1,w0],[w39,w8,w38,w3,w2,w1,w0,w5],[w39,w8,w4,w3,w32,w2,w1,w0],[w39,w202,w6,w4,w3,w2,w1,w0],[w39,w10,w6,w2,w1,w0,w5],[w39,w10,w3,w32,w2,w1,w0,w5],[w39,w103,w6,w4,w3,w2,w1,w0],[w39,w103,w4,w3,w2,w1,w0,w5],[w39,w7,w6,w4,w2,w1,w0,w5],[w39,w7,w4,w2,w9,w1,w0,w5],[w39,w6,w210,w4,w3,w2,w1,w0],[w39,w6,w22,w4,w3,w2,w1,w0],[w39,w6,w4,w42,w3,w2,w1,w0],[w39,w6,w4,w42,w2,w1,w0,w5],[w39,w6,w4,w3,w32,w2,w1,w0],[w39,w6,w4,w3,w2,w17,w1,w0],[w39,w6,w4,w2,w17,w1,w0,w5],[w39,w6,w4,w2,w9,w1,w0,w5],[w39,w38,w3,w2,w1,w0,w5],[w39,w4,w42,w3,w2,w1,w0,w5],[w39,w4,w3,w41,w2,w1,w0,w5],[w39,w4,w3,w57,w2,w1,w0,w5],[w39,w4,w3,w14,w2,w1,w0,w5],[w39,w4,w3,w54,w2,w1,w0,w5],[w39,w4,w3,w2,w17,w1,w0,w5],[w39,w4,w3,w2,w118,w1,w0],[w39,w4,w3,w2,w23,w1,w0,w5],[w39,w4,w3,w2,w50,w1,w0,w5],[w39,w4,w3,w2,w48,w0,w5],[w256,w4,w3,w41,w2,w1,w0,w5],[w291,w4,w3,w54,w2,w1,w0,w5],[w34,w21,w8,w4,w3,w2,w1,w0],[w34,w21,w4,w3,w2,w1,w0,w5],[w34,w69,w8,w4,w3,w2,w1,w0],[w34,w69,w4,w3,w2,w1,w0,w5],[w34,w15,w8,w4,w3,w1,w0,w5],[w34,w15,w4,w3,w9,w1,w0,w5],[w34,w15,w91,w3,w2,w1,w0,w5],[w34,w15,w3,w12,w2,w1,w0,w5],[w34,w8,w10,w3,w1,w0,w5],[w34,w8,w6,w4,w3,w2,w1,w0],[w34,w8,w38,w3,w1,w0,w5],[w34,w8,w4,w26,w3,w2,w1,w0],[w34,w8,w4,w26,w3,w1,w0,w5],[w34,w8,w4,w19,w3,w2,w1,w0],[w34,w8,w4,w3,w14,w2,w1,w0],[w34,w8,w4,w3,w14,w1,w0,w5],[w34,w8,w4,w3,w9,w1,w0,w5],[w34,w8,w52,w3,w2,w1,w0],[w34,w8,w3,w12,w2,w1,w0],[w34,w10,w6,w3,w2,w1,w0,w5],[w34,w10,w19,w3,w2,w1,w0,w5],[w34,w63,w19,w3,w2,w1,w0,w5],[w34,w6,w4,w19,w3,w2,w1,w0],[w34,w4,w26,w3,w2,w1,w0,w5],[w34,w4,w19,w3,w2,w20,w0,w5],[w34,w4,w3,w14,w2,w1,w0,w5],[w34,w4,w3,w2,w51,w1,w0,w5],[w34,w4,w3,w2,w17,w1,w0,w5],[w34,w4,w3,w2,w23,w1,w0,w5],[w34,w4,w3,w2,w40,w1,w0,w5],[w34,w4,w3,w2,w20,w0,w5],[w34,w3,w12,w2,w9,w1,w0,w5],[w43,w21,w4,w3,w2,w9,w1,w0],[w43,w21,w4,w3,w2,w1,w0],[w43,w21,w4,w3,w2,w1,w0,w5],[w43,w15,w4,w3,w2,w1,w0,w5],[w43,w15,w4,w3,w9,w1,w0,w5],[w43,w8,w4,w3,w2,w9,w1,w0],[w43,w8,w4,w3,w2,w1,w0],[w43,w10,w3,w2,w9,w1,w0,w5],[w43,w10,w3,w2,w1,w0,w5],[w43,w7,w4,w3,w2,w1,w0,w5],[w43,w7,w4,w2,w9,w1,w0,w5],[w43,w6,w4,w3,w2,w9,w1,w0],[w43,w6,w4,w3,w2,w1,w0],[w43,w167,w3,w2,w9,w1,w0,w5],[w43,w4,w28,w3,w2,w1,w0,w5],[w43,w4,w28,w3,w9,w1,w0,w5],[w43,w4,w28,w2,w9,w1,w0,w5],[w43,w4,w3,w2,w23,w1,w0,w5],[w43,w4,w3,w2,w9,w1,w0,w5],[w43,w4,w3,w2,w9,w1,w0,w11],[w43,w4,w3,w2,w9,w1,w0,w13],[w43,w4,w3,w2,w9,w1,w0,w55],[w43,w273,w3,w2,w9,w1,w0,w5],[w43,w3,w12,w2,w9,w1,w0,w5],[w115,w4,w3,w2,w1,w30,w5],[w296,w4,w3,w2,w1,w53,w5],[w196,w21,w4,w3,w2,w1,w0,w5],[w196,w15,w4,w3,w9,w1,w0,w5],[w196,w4,w3,w2,w23,w1,w0,w5],[w413,w4,w3,w2,w40,w1,w0,w5],[w21,w31,w4,w3,w2,w1,w0,w5],[w21,w15,w4,w3,w2,w1,w0,w5],[w21,w15,w4,w3,w9,w1,w0,w5],[w21,w8,w10,w3,w2,w1,w0,w5],[w21,w8,w4,w3,w2,w1,w0,w11],[w21,w24,w4,w3,w2,w1,w0,w5],[w21,w10,w6,w3,w2,w1,w0,w5],[w21,w10,w4,w3,w2,w1,w0,w5],[w21,w10,w3,w2,w9,w1,w0,w5],[w21,w10,w3,w2,w1,w0,w5],[w21,w7,w4,w3,w2,w1,w0,w5],[w21,w7,w4,w2,w9,w1,w0,w5],[w21,w6,w4,w3,w2,w1,w0,w13],[w21,w25,w4,w3,w2,w1,w0,w5],[w21,w77,w4,w3,w2,w1,w0,w5],[w21,w22,w4,w3,w2,w1,w0,w5],[w21,w38,w3,w2,w1,w0,w5],[w21,w166,w4,w3,w2,w1,w0,w5],[w21,w79,w3,w2,w9,w1,w0,w5],[w21,w79,w3,w2,w1,w0,w5],[w21,w4,w28,w3,w2,w1,w0,w5],[w21,w4,w28,w3,w9,w1,w0,w5],[w21,w4,w28,w2,w9,w1,w0,w5],[w21,w4,w26,w3,w2,w1,w0,w5],[w21,w4,w26,w2,w1,w0,w5],[w21,w4,w42,w3,w2,w1,w0,w5],[w21,w4,w42,w3,w1,w0,w5],[w21,w4,w3,w14,w2,w1,w0,w5],[w21,w4,w3,w2,w17,w1,w0,w5],[w21,w4,w3,w2,w23,w9,w1,w0],[w21,w4,w3,w2,w23,w1,w0],[w21,w4,w3,w2,w50,w1,w0,w5],[w21,w4,w3,w2,w40,w1,w0,w5],[w21,w4,w3,w2,w9,w1,w0,w5],[w21,w4,w3,w2,w1,w0,w5],[w21,w4,w3,w2,w1,w0,w5,w11],[w21,w4,w3,w2,w1,w0,w5,w13],[w21,w4,w3,w2,w1,w0,w5,w55],[w21,w4,w3,w17,w9,w1,w0,w5],[w21,w4,w3,w17,w1,w0,w5],[w21,w4,w14,w2,w9,w1,w0,w5],[w21,w4,w14,w2,w1,w0,w5],[w21,w134,w3,w2,w9,w1,w0,w5],[w21,w134,w3,w2,w1,w0,w5],[w21,w52,w3,w2,w1,w0,w5],[w21,w3,w12,w2,w9,w1,w0,w5],[w21,w3,w12,w2,w1,w0,w5],[w415,w4,w3,w2,w1,w0,w5],[w416,w4,w3,w2,w17,w1,w0,w5],[w230,w8,w4,w3,w2,w1,w0,w11],[w230,w4,w26,w3,w2,w1,w0,w5],[w230,w4,w3,w14,w2,w1,w0,w5],[w417,w4,w3,w2,w61,w1,w0,w5],[w418,w24,w4,w3,w2,w1,w0,w5],[w31,w69,w4,w3,w2,w1,w0,w5],[w31,w15,w8,w4,w3,w1,w0,w5],[w31,w15,w6,w4,w3,w1,w0,w5],[w31,w15,w4,w3,w51,w1,w0,w5],[w31,w15,w4,w3,w9,w1,w0,w5],[w31,w15,w4,w3,w1,w0,w5,w93],[w31,w15,w4,w3,w1,w0,w5,w11],[w31,w15,w4,w3,w1,w0,w5,w13],[w31,w8,w6,w4,w3,w2,w1,w0],[w31,w8,w4,w3,w2,w1,w0,w11],[w31,w24,w4,w3,w2,w1,w0,w5],[w31,w24,w4,w3,w1,w0,w5],[w31,w6,w4,w28,w3,w1,w0,w5],[w31,w6,w4,w42,w3,w1,w0,w5],[w31,w6,w4,w19,w3,w2,w1,w0],[w31,w6,w4,w3,w2,w1,w0,w13],[w31,w6,w4,w3,w17,w1,w0,w5],[w31,w25,w4,w3,w2,w1,w0,w5],[w31,w4,w28,w3,w1,w0,w5,w11],[w31,w4,w26,w3,w2,w1,w0,w5],[w31,w4,w19,w3,w2,w1,w0,w11],[w31,w4,w19,w3,w2,w20,w0,w5],[w31,w4,w65,w3,w2,w1,w0,w5],[w31,w4,w3,w14,w2,w1,w0,w5],[w31,w4,w3,w2,w61,w1,w0,w5],[w31,w4,w3,w2,w51,w1,w0,w5],[w31,w4,w3,w2,w17,w1,w0,w5],[w31,w4,w3,w2,w23,w1,w0,w5],[w31,w4,w3,w2,w40,w1,w0,w5],[w31,w4,w3,w2,w20,w0,w5],[w31,w4,w3,w17,w1,w0,w5],[w31,w4,w3,w1,w30,w5],[w419,w4,w3,w2,w1,w0,w5],[w69,w8,w10,w3,w2,w1,w0,w5],[w69,w8,w4,w3,w2,w1,w0,w11],[w69,w6,w4,w3,w2,w17,w1,w0],[w69,w22,w4,w3,w2,w1,w0,w5],[w69,w38,w3,w2,w1,w0,w5],[w69,w4,w3,w14,w2,w1,w0,w5],[w69,w4,w3,w2,w17,w1,w0,w5],[w69,w4,w3,w2,w1,w0,w5,w13],[w69,w4,w14,w2,w1,w0,w5],[w69,w52,w3,w2,w1,w0,w5],[w15,w302,w4,w3,w2,w1,w0,w5],[w15,w178,w4,w3,w2,w1,w0,w5],[w15,w8,w10,w3,w2,w1,w0,w5],[w15,w8,w7,w4,w3,w1,w0,w5],[w15,w8,w6,w4,w3,w2,w1,w0],[w15,w8,w22,w4,w3,w1,w0,w5],[w15,w8,w38,w3,w2,w1,w0,w5],[w15,w8,w64,w3,w2,w1,w0,w5],[w15,w8,w4,w26,w2,w1,w0,w5],[w15,w8,w4,w3,w2,w51,w1,w0],[w15,w8,w4,w3,w2,w1,w0,w93],[w15,w8,w4,w3,w2,w1,w0,w11],[w15,w8,w4,w3,w9,w1,w0,w5],[w15,w8,w4,w3,w1,w0,w5,w13],[w15,w8,w4,w14,w2,w1,w0,w5],[w15,w8,w91,w3,w2,w1,w0,w5],[w15,w8,w52,w3,w2,w1,w0,w5],[w15,w8,w3,w12,w2,w1,w0,w5],[w15,w24,w4,w3,w2,w1,w0,w5],[w15,w10,w3,w2,w1,w0,w5,w13],[w15,w7,w6,w4,w2,w1,w0,w5],[w15,w7,w4,w3,w57,w1,w0,w5],[w15,w7,w4,w3,w1,w0,w5,w99],[w15,w7,w4,w3,w1,w0,w5,w13],[w15,w7,w4,w2,w51,w1,w0,w5],[w15,w7,w4,w2,w1,w0,w5,w93],[w15,w7,w4,w2,w1,w0,w5,w11],[w15,w7,w4,w9,w1,w0,w5],[w15,w7,w91,w2,w1,w0,w5],[w15,w7,w12,w2,w1,w0,w5],[w15,w6,w22,w4,w3,w1,w0,w5],[w15,w6,w4,w3,w2,w1,w0,w13],[w15,w6,w4,w2,w1,w0,w5,w11],[w15,w25,w4,w3,w2,w1,w0,w5],[w15,w25,w4,w2,w1,w0,w5],[w15,w25,w4,w2,w1,w0,w5,w13],[w15,w56,w4,w2,w1,w0,w5],[w15,w208,w4,w3,w2,w1,w0,w5],[w15,w22,w4,w3,w51,w1,w0,w5],[w15,w22,w4,w3,w9,w1,w0,w5],[w15,w22,w4,w3,w1,w0,w5,w93],[w15,w22,w4,w3,w1,w0,w5,w11],[w15,w22,w4,w3,w1,w0,w5,w13],[w15,w38,w3,w2,w1,w0,w5],[w15,w64,w3,w2,w1,w0,w5,w13],[w15,w166,w4,w3,w9,w1,w0,w5],[w15,w117,w4,w3,w9,w1,w0,w5],[w15,w71,w3,w2,w1,w0,w5],[w15,w4,w274,w3,w2,w1,w0,w5],[w15,w4,w274,w3,w1,w0,w5],[w15,w4,w520,w3,w2,w1,w0,w5],[w15,w4,w65,w2,w1,w0,w5,w13],[w15,w4,w3,w241,w2,w1,w0,w5],[w15,w4,w3,w66,w2,w1,w0,w5],[w15,w4,w3,w41,w2,w1,w0,w5],[w15,w4,w3,w41,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1084) (nx := stop_x_6) (decHints stop_P 2601 [0xa1aa0021a10a100,0xaa20aca060aa02a,0x7a7a717a13320a0a,0xaa7b7ba66a7a7a7a,0xfec7ba736637ba0b,0x95fecf26f1df612d,0x1df16f4b2f7fafaf,0xb6d1fad13dfa2f5a,0xfe3f2146fa1b2df4,0xa28b2df0af13df95,0x3df783df128c2df0,0xc53dfc43df1a1204,0xa3b3b113b3b61e21,0xfda3dffc3dfb63df,0xf5b3df0a1d3df27,0x4df544df10d6f329,0x44df71af12e3df64,0x85f2be3df1ee3df9,0xb2a44df1b17f7fcf,0xdfb44df1b37f70b4,0x14dfd44df27f1cf3,0x54dff44df1ff3df0,0xf03200222ca20322,0x23b22b20b202494d,0x223b3b4b8a1df228,0x4df1002f3b3b2e3f,0xdf24b20ec4df010d,0xb05c11b6a1df77a1,0x42f0aa2f2214bdbd,0x34b4df8c314b269f,0x14bdb0bb195f4b20,0xdf965df5b4df1d26,0x2b25df1b35df1e15,0xb22425df32002201,0xba2f4b4b223b20b4,0xf3179f06b4dfa1e3,0xfb4b4b0127f33051,0x525df00b0b004b4b,0xb54b0d540b0b404b,0xd0d0e4b8b4b8b4b4,0xdf0d0d0b1af4b0b0,0xb24b3db005c0da71,0xb30bb9a1df2247f4,0xfb12df57f22f9f24,0xd5fa0bf67f024e1d,0x72df026b24f55f0b,0xb1dff3f02f22df0,0x272dfca1dfda1df4,0x26b88fab0b432df6,0x2298f3bf4ab1df0,0x6c09fab7bff8f603,0x52dfa52df6572df0,0x772df06cb52dfabc,0x2dfab462df162df6,0x23dfa72df006c36,0x20e0990fa1df24e0,0xf0b7a2dfa123df99,0xf3067f06bba2dfd9,0x8b1df30224e0423d,0xdf723df90b0a0039,0x2bb1dffb2df04c2,0x23df028b1df823df,0xf029b1df025c2df9,0xad2dfb23df42aff3,0x3df02ca1df06c2df,0xd2dfac0dfdbf02c2,0x133dfc72df0327,0x1dfda1df6e0cd2df,0xea1df2992b2b02bb,0x2df333dfe72df099,0x90e024b1df26e00e,0x3dfd53dfcb883df9,0xb6e1feb453df4d65,0x3dfabf53df363dfd,0xdb622b5b1df26ce5,0x6b283dfab0b383df,0xf5e3df622b6b1df2,0x6b0f3dfab0b6f3d,0xd4df1ca4df677f2,0xfab3c4df15c4df10,0xda4df602026c2c4d,0x6b4e4dfab0b2f4df,0xdf8c777f46b1df8b,0xdf19e4df775dfea4,0x3d805dfff4df0e05,0x29b1df02dc605df,0xdf15f0b91ffa4dfa,0xb4df1d303cf6b925,0xc235dffc535df130,0x6f0b11b4dfa067f9,0xfad3089f6bb45dfc,0xdf70f955df332b4d,0x76cd6770f3fcc855,0x3175f4df13b4df7b,0x7720fab770c0b773,0x7750f6b77765dfbc,0xbc77f78b75b1df8b,0xdfbbbcbc32af73bc,0xdf9c5df5c5dfcb5,0xf9f3ed07d8c5dfe7,0x5c1df24d1df6d1df,0xc1df4af97f44f22f,0xc1df1c1df3af0e23,0xf87fa7fc7f0c1dff,0x1dfa71f461df461d,0x24b210610014b2bf,0xf9f32d42df60d1df,0x2f72df212f26d1df,0xc1df7c1df1e21e02,0x3df71b5af0e212ff,0x22d62087f20cf098,0xb27b201101001002,0x23b3b4b2e2823b22,0x3b3b5af23b3bb7f,0xd6fec1df2005c011,0x3df212f24d1df320,0x7f2e21b271e1229d,0xfbb70e1bb7f212fc,0xd4df1064af2ba4d,0x1b6af77af4b21012,0x8afbc1df06dc1df2,0xa4dfacc1df0f21df,0x12f230bb12f83f1b,0x89f12f28c1df179f,0xdf183f12f2ac1df1,0x7f2a012f8c1dfac1,0x660a7f2abb5dfbb9,0xfd405501b9fe4f10,0xf9599af0e5a5f4fd,0x1e58d1dfad1df5b5,0xa5f5fdfd781df5fd,0x550550090e23b055,0xb221b5aaf4bcbc40,0x551b1b55aaf593b1,0xbb3402df06f20bb0,0x152df652dfbbbaf0,0x5df2a75df00052df,0x61b75df61fbb03f3,0x20ad0655df755df2,0x6218f06f26f0202,0xdfe8f629fc5fa73f,0x2dff82df02c13852,0xfce1dfb2f3f1dfb8,0x3d2dfeb2df217e1d,0x3df21302dfef1df0,0x1dfab03df113df50,0x3df853df0cb4c39f,0x2002208e1dfd7f05,0x873df973df0bba02,0x29b9be7f087f04f2,0xd7ffbfce1df00b2f,0x31df82b7b7b2b39f,0xfaa0cf04f8d31dfd,0x49f05c2d31dfd31d,0x32c3df0d6f2cf32f,0x8f1614df4e3df20,0xf934dfd24df2128f,0xd02284dfcaf3234d,0xf0b784df021a4dfd,0x3194df32a4dfa355,0xb30b3994df594df,0x26b0bb2fa33836b3,0xfaa4dfbb3a4df0bb,0xdf32a33af34b8a4d,0xb39a4df6a4df35a4,0xbb2fa33836b30b30,0x8f14fa1d4df066b0,0xe5f6b702df55f0b3,0x1dfab4df3d4df063,0x5d4df0f21df34f7f,0x4a4df68f1dfeb4df,0xe1dfa1f1dfa6d4df,0xffb4df0e3ef1df37,0x36b30b7c4df38d4d,0xb3ef1df0f1dfa0e,0xe1dfa9d4df002f6b,0x8f36bf5f55f0bf,0x3bd4dfac4df30033,0xdfa0e36b30bcc4df,0x391df0b8e1dfaee1,0x5df6b0b308f6bc2f,0x5dfd05df5a4df88,0x985dfb2face1dfa3,0xff25dfe75df6a4df,0x83f1b65dff75df61,0x305df0e361fa312f,0xfa133f25df3085df,0xf185df051f6b0b04,0x5df7a4dfad31c65d,0xf4cf0bb30d65df28,0x30e23012f32e65d,0xb3430b391f342f30,0xf4b26b0bdda33536,0x183f4b2189f02079,0x5df8a4dfc85df12f,0x30c1df33b65df168,0xc3d05df39a4dfa0e,0xbd7fa0e36b30b19,0x5df1aa4dfd85df6b,0xe31c1df33f75df68,0x36b30be75df318c0,0xb0b6e1dfa085df0e,0x5df2c85dfd85df06,0x85df30a33c1df3a8,0x6b30b30b3985df38,0xbe7fab85df333b3,0x3795df3e85dfa36b,0x936b30b30b3995df,0xf6b0be7faa95df33,0xd5df8b5dfbb2d5d,0xa00b5dfaa7fa32f2,0xda1c5dfa5b5ba0e2,0x8faddaa8aec82ba6,0xe02030ec1caa32f3,0x93430b3031342f11,0xdf675df90b0a0053,0x28b2df1d0ac2acd4,0xfed4dfb84dfcc2df,0x2026194df0020c4d,0x2103df220425df0e,0x2363f164f102102,0x60922df26026247b,0x200101652dfbb60a,0x26f6260b22df260,0x2dfea2df32b2df66,0x220200bc2df20aa,0x24b803df24b3e24b,0x4b24b23b3b004b2e,0x606e3df3b3b224b2,0xde3df3068f2b22df,0x4df722df226f02f0,0xf522df012f3df365,0xdf414df8d3df754d,0x1dac2514df330fe3,0x34df834df5c0600,0xfd22df6022026f20,0xf1c4df105c16922d,0x215e4df60e020c4d,0xf1616fa22dffd4df,0x4df17e4df17b8f4d,0x5c1522df47bcd33e,0x2ae4df21ce4df10,0x2605c026047b02,0x5df20425df210212,0x75df26f202020187,0xdf20ac2020cd4df9,0x45df2021dd4dfa75,0x211b75df61f2030,0xb7b20d35df755df1,0x7bc75dfaf4df7b17,0x7b7b0b0b7b66117b,0x665df77b36b7bb3f,0x67b7bcde35df37b7,0x6cd7b7bcd7b7bcd6,0xf7b7b522dfa22df6,0xdf0eacb3f7bb3fb3,0xb0b21d223acacbf4,0x22acac1d33ace6f0,0x1dacac1dac1d1d,0xee0cf4df2e01ee6f,0xf5e092e02b2e082f,0x22df65695462b482,0xb42b459499468f6d,0x104b0e12095952,0x4b3b540b0b412211,0xb24b224b4b202205,0xd1e3b223b3b66224,0xd82df092dfe92dfd,0x2154f78f6a82df2b,0x7fc2df5d2dfcb2df,0x4df12bf53f6ac2df,0x4dfdf3df2114df17,0x5dfa3ab0b47b027b,0x33694df3b84df3e8,0x6b32b0b33794df0b,0xb0e353f78fa3383,0xdf6d4dff94df8c6b,0x2bf78f654fa3d905,0xdf7c4df0a4df1d13,0xdf021fc635df0d65,0x4df0e391f3cf4265,0xb3285df38d4df7d,0x2dfa0e36b33485df,0x6b0bca1df332bf13,0x3b95df3632a4df63,0xb3fb0b33c95df0b3,0xbda1df330e633936,0x572df03c100a06b0,0x92dfdd1cbf110600,0x4bf06a82dfc82dff,0x174f1063b2df56f1,0x22116a2dfa4b2df1,0x2df0a32303df3606,0x1c8f642dfd8f637b,0xfab2df2c5f1403df,0xf6303116bf069b2d,0x29b2dfa1173f642d,0xdf20e13ab2df21e1,0x29f74f19c2dfbb2,0x24b2211852dfb8f6,0x8fe52df0e31c8f33,0xfa42df6a20a1211d,0x32db2df2322319b,0x2dfa20a1216e52df,0x403df23f52df6156,0xf2e93df173f0629f,0xdfa8f139f121d63d,0xff32df081f90fad3,0x364df164df06f54d,0xdf564df1f32df49f,0xf1964df1764df3c3,0xe1500e101074f73,0xb0101b64df0140e5,0x9909113c3df11912,0x1912b0101d64df01,0xf0110d0df06c3df1,0x774df99092b00d0d,0x113e3df2874df062,0x74df0e14b21f32df,0x2fa8f5bf1c24df2c,0xe236f924df542dfd,0x11222cfd2f042df0,0x110111e21ea31df,0x14141010011b64df,0x1564df1764df1515,0x3202312145051e,0x20ab8bf0bb06a03c,0x784df206684df206,0xdf0952df060552df,0xb0b2b0b8f3e0f85,0x62df322389982b,0x4b2990c8f00b8f1e,0xf1d94df14b1c94df,0xe020a52df2e0042d,0x432df1e51e40f8f3,0xf1e0262dffa4df22,0xbb4598f0050400f8,0x3c06600103c10e0,0x3c0e63c060600f1e,0x23c100200f00f06,0xe023c11e0281f122,0x100d0df005c10060,0xf2e06616652df03c,0xc63c0603c6060600,0x600f2b60063c3c63,0xf00f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w15,w4,w3,w57,w2,w1,w0,w5],[w15,w4,w3,w14,w2,w1,w0,w5],[w15,w4,w3,w54,w2,w1,w0,w5],[w15,w4,w3,w54,w1,w0,w5],[w15,w4,w3,w282,w2,w1,w0,w5],[w15,w4,w3,w32,w9,w1,w0,w5],[w15,w4,w3,w32,w1,w0,w5,w13],[w15,w4,w3,w2,w51,w1,w0,w13],[w15,w4,w3,w2,w17,w1,w0,w5],[w15,w4,w3,w2,w118,w1,w0,w5],[w15,w4,w3,w2,w23,w1,w0,w5],[w15,w4,w3,w2,w218,w1,w0,w5],[w15,w4,w3,w2,w50,w1,w0,w5],[w15,w4,w3,w2,w1,w0,w5,w130],[w15,w4,w3,w2,w1,w0,w5,w99],[w15,w4,w3,w2,w1,w0,w5,w192],[w15,w4,w3,w2,w1,w0,w5,w55],[w15,w4,w3,w2,w1,w0,w93,w13],[w15,w4,w3,w2,w1,w0,w11,w13],[w15,w4,w3,w2,w1,w53,w5],[w15,w4,w3,w2,w74,w0,w5],[w15,w4,w3,w2,w48,w0,w5],[w15,w4,w3,w23,w9,w1,w0,w5],[w15,w4,w3,w9,w1,w0,w5,w13],[w15,w4,w3,w9,w1,w0,w5,w55],[w15,w4,w41,w2,w1,w0,w5],[w15,w4,w14,w2,w1,w0,w5],[w15,w91,w3,w32,w2,w1,w0,w5],[w15,w91,w3,w2,w1,w0,w5,w13],[w15,w3,w12,w32,w2,w1,w0,w5],[w15,w3,w12,w2,w1,w0,w5,w13],[w201,w4,w3,w241,w2,w1,w0,w5],[w201,w4,w3,w2,w1,w0,w5],[w302,w4,w3,w2,w1,w0,w5],[w116,w8,w4,w3,w2,w1,w0,w5],[w116,w6,w4,w2,w1,w0,w5],[w116,w4,w3,w32,w1,w0,w5,w13],[w116,w4,w3,w2,w50,w1,w0,w5],[w116,w4,w3,w2,w1,w0,w5,w13],[w116,w348,w3,w32,w2,w1,w0,w5],[w116,w3,w12,w32,w2,w1,w0,w5],[w178,w4,w3,w2,w9,w1,w0,w5],[w178,w4,w3,w2,w1,w0,w5],[w258,w8,w10,w3,w2,w1,w0,w5],[w258,w10,w3,w2,w1,w0,w5],[w258,w4,w3,w2,w1,w0,w5],[w303,w4,w3,w2,w1,w0,w5],[w424,w4,w3,w2,w20,w0,w5],[w8,w24,w4,w3,w2,w1,w0,w5],[w8,w24,w4,w3,w2,w1,w0,w11],[w8,w180,w4,w3,w2,w1,w0,w5],[w8,w47,w4,w3,w2,w1,w0],[w8,w47,w4,w3,w2,w1,w0,w5],[w8,w47,w4,w3,w1,w0,w5],[w8,w70,w3,w14,w2,w1,w0,w5],[w8,w70,w3,w2,w1,w0,w5],[w8,w10,w58,w3,w2,w1,w0,w5],[w8,w10,w6,w4,w3,w2,w1,w0],[w8,w10,w6,w3,w2,w1,w0],[w8,w10,w6,w3,w2,w1,w0,w5],[w8,w10,w4,w3,w2,w1,w0,w11],[w8,w10,w26,w3,w2,w1,w0,w5],[w8,w10,w19,w3,w2,w1,w0,w5],[w8,w10,w3,w14,w2,w1,w0,w5],[w8,w10,w3,w109,w2,w1,w0,w5],[w8,w10,w3,w2,w9,w1,w0,w5],[w8,w10,w3,w2,w1,w0,w5,w102],[w8,w10,w3,w2,w1,w0,w5,w11],[w8,w10,w3,w2,w1,w0,w5,w13],[w8,w10,w3,w2,w1,w0,w11],[w8,w10,w3,w1,w0,w5,w13],[w8,w63,w3,w2,w1,w0,w5],[w8,w78,w3,w2,w1,w0,w5],[w8,w142,w26,w3,w2,w1,w0,w5],[w8,w142,w3,w2,w1,w0,w5],[w8,w76,w3,w2,w1,w0,w5],[w8,w58,w4,w3,w2,w1,w0,w5],[w8,w58,w3,w2,w1,w0,w5],[w8,w103,w4,w3,w14,w2,w1,w0],[w8,w7,w6,w4,w3,w2,w1,w0],[w8,w7,w4,w3,w2,w1,w0,w11],[w8,w7,w4,w3,w1,w0,w5,w13],[w8,w7,w52,w3,w2,w1,w0,w5],[w8,w7,w3,w12,w2,w1,w0,w5],[w8,w104,w4,w3,w1,w0,w5],[w8,w6,w77,w4,w3,w2,w1,w0],[w8,w6,w22,w4,w3,w2,w1,w0],[w8,w6,w38,w3,w2,w1,w0],[w8,w6,w4,w28,w3,w2,w1,w0],[w8,w6,w4,w26,w3,w2,w1,w0],[w8,w6,w4,w26,w2,w1,w0],[w8,w6,w4,w42,w3,w2,w1,w0],[w8,w6,w4,w42,w3,w1,w0],[w8,w6,w4,w3,w14,w2,w1,w0],[w8,w6,w4,w3,w2,w17,w1,w0],[w8,w6,w4,w3,w2,w9,w1,w0],[w8,w6,w4,w3,w2,w1,w0,w11],[w8,w6,w4,w3,w2,w1,w0,w13],[w8,w6,w4,w3,w17,w1,w0],[w8,w6,w4,w3,w1,w0,w13],[w8,w6,w4,w14,w2,w1,w0],[w8,w6,w4,w2,w1,w0,w11],[w8,w6,w52,w3,w2,w1,w0],[w8,w6,w3,w12,w2,w1,w0],[w8,w25,w4,w3,w2,w1,w0,w5],[w8,w49,w4,w26,w3,w2,w1,w0],[w8,w49,w4,w3,w2,w1,w0],[w8,w154,w4,w3,w2,w1,w0,w5],[w8,w132,w4,w3,w2,w1,w0,w5],[w8,w235,w4,w3,w2,w1,w0],[w8,w77,w4,w3,w2,w1,w0,w11],[w8,w341,w4,w3,w2,w1,w0,w5],[w8,w22,w4,w3,w2,w1,w0,w11],[w8,w38,w4,w3,w2,w1,w0,w11],[w8,w38,w26,w3,w2,w1,w0,w5],[w8,w38,w3,w14,w2,w1,w0,w5],[w8,w38,w3,w2,w9,w1,w0,w5],[w8,w38,w3,w2,w1,w0,w5],[w8,w38,w3,w2,w1,w0,w5,w11],[w8,w38,w3,w2,w1,w0,w5,w13],[w8,w38,w3,w2,w1,w0,w11],[w8,w38,w3,w1,w0,w5,w13],[w8,w64,w3,w2,w1,w0,w5],[w8,w237,w3,w2,w1,w0,w5],[w8,w79,w3,w2,w1,w0,w5],[w8,w71,w3,w2,w1,w0,w5],[w8,w126,w3,w2,w1,w0,w5],[w8,w4,w28,w3,w2,w1,w0,w11],[w8,w4,w28,w3,w9,w1,w0,w5],[w8,w4,w28,w3,w1,w0,w5,w13],[w8,w4,w26,w3,w32,w2,w1,w0],[w8,w4,w26,w3,w2,w1,w0,w5],[w8,w4,w26,w3,w2,w1,w0,w11],[w8,w4,w26,w3,w1,w0,w5,w13],[w8,w4,w26,w2,w9,w1,w0,w5],[w8,w4,w42,w3,w1,w0,w5],[w8,w4,w127,w3,w2,w1,w0,w5],[w8,w4,w533,w3,w2,w1,w0,w5],[w8,w4,w19,w3,w2,w1,w0,w11],[w8,w4,w151,w3,w2,w1,w0,w5],[w8,w4,w65,w3,w2,w1,w0,w5],[w8,w4,w3,w66,w2,w1,w0],[w8,w4,w3,w66,w2,w1,w0,w5],[w8,w4,w3,w547,w2,w1,w0,w5],[w8,w4,w3,w41,w2,w1,w0,w5],[w8,w4,w3,w152,w2,w1,w0,w5],[w8,w4,w3,w14,w32,w2,w1,w0],[w8,w4,w3,w14,w2,w1,w0,w5],[w8,w4,w3,w14,w2,w1,w0,w11],[w8,w4,w3,w14,w1,w0,w5,w13],[w8,w4,w3,w54,w2,w1,w0,w5],[w8,w4,w3,w32,w2,w1,w0,w11],[w8,w4,w3,w32,w1,w0,w13],[w8,w4,w3,w83,w2,w1,w0,w11],[w8,w4,w3,w81,w2,w1,w0],[w8,w4,w3,w81,w2,w1,w0,w5],[w8,w4,w3,w81,w2,w1,w0,w11],[w8,w4,w3,w2,w61,w1,w0,w5],[w8,w4,w3,w2,w51,w1,w0],[w8,w4,w3,w2,w17,w1,w0,w5],[w8,w4,w3,w2,w118,w1,w0],[w8,w4,w3,w2,w23,w9,w1,w0],[w8,w4,w3,w2,w23,w1,w0],[w8,w4,w3,w2,w50,w1,w0],[w8,w4,w3,w2,w50,w1,w0,w5],[w8,w4,w3,w2,w40,w1,w0,w5],[w8,w4,w3,w2,w9,w1,w0,w11],[w8,w4,w3,w2,w1,w0,w130],[w8,w4,w3,w2,w1,w0,w93],[w8,w4,w3,w2,w1,w0,w254],[w8,w4,w3,w2,w1,w0,w68],[w8,w4,w3,w2,w1,w53,w5],[w8,w4,w3,w2,w1,w30,w5],[w8,w4,w3,w2,w74,w0,w5],[w8,w4,w3,w2,w84,w0,w5],[w8,w4,w3,w2,w48,w0,w5],[w8,w4,w3,w2,w67,w0,w5],[w8,w4,w3,w2,w20,w0,w5],[w8,w4,w3,w17,w1,w0,w5],[w8,w4,w3,w40,w1,w0,w5],[w8,w4,w3,w9,w1,w0,w5,w13],[w8,w4,w14,w2,w9,w1,w0,w5],[w8,w52,w28,w3,w2,w1,w0,w5],[w8,w52,w26,w3,w2,w1,w0,w5],[w8,w52,w3,w14,w2,w1,w0,w5],[w8,w52,w3,w32,w2,w1,w0],[w8,w52,w3,w2,w9,w1,w0,w5],[w8,w52,w3,w2,w1,w0,w11],[w8,w28,w3,w12,w2,w1,w0,w5],[w8,w26,w3,w363,w2,w1,w0,w5],[w8,w26,w3,w12,w2,w1,w0,w5],[w8,w3,w14,w12,w2,w1,w0,w5],[w8,w3,w14,w188,w2,w1,w0,w5],[w8,w3,w101,w2,w1,w0,w5],[w8,w3,w87,w2,w1,w0,w5],[w8,w3,w12,w32,w2,w1,w0],[w8,w3,w12,w2,w9,w1,w0,w5],[w8,w3,w12,w2,w1,w0,w11],[w141,w10,w3,w2,w1,w0,w5],[w141,w10,w3,w2,w1,w0,w5,w102],[w141,w4,w3,w2,w1,w0,w5],[w426,w4,w3,w2,w1,w0,w5],[w24,w10,w4,w3,w2,w1,w0,w5],[w24,w10,w3,w2,w1,w0,w5],[w24,w10,w3,w2,w1,w0,w5,w11],[w24,w7,w4,w3,w2,w1,w0,w5],[w24,w7,w4,w3,w1,w0,w5],[w24,w7,w4,w3,w1,w0,w5,w11],[w24,w6,w4,w3,w2,w1,w0,w5],[w24,w77,w4,w3,w2,w1,w0,w5],[w24,w22,w4,w3,w2,w1,w0,w5],[w24,w22,w4,w3,w1,w0,w5],[w24,w100,w4,w3,w2,w1,w0,w5],[w24,w100,w3,w2,w1,w0,w5],[w24,w100,w3,w2,w1,w0,w5,w11],[w24,w4,w28,w3,w2,w1,w0,w5],[w24,w4,w19,w3,w2,w1,w0,w5],[w24,w4,w19,w3,w2,w1,w0,w11],[w24,w4,w3,w14,w2,w1,w0,w5],[w24,w4,w3,w32,w2,w1,w0,w5],[w24,w4,w3,w83,w2,w1,w0,w5],[w24,w4,w3,w2,w9,w1,w0,w5],[w24,w4,w3,w2,w1,w0,w5],[w24,w4,w3,w9,w1,w0,w5],[w24,w4,w3,w9,w1,w0,w5,w11],[w24,w4,w3,w9,w1,w0,w5,w55],[w24,w240,w3,w2,w1,w0,w5],[w24,w3,w12,w2,w1,w0,w5],[w180,w4,w3,w32,w2,w1,w0,w5],[w180,w4,w3,w2,w1,w0,w5],[w47,w4,w3,w32,w1,w0,w5],[w47,w4,w3,w2,w1,w0],[w47,w4,w3,w2,w1,w0,w5],[w47,w4,w3,w2,w1,w0,w13],[w47,w4,w3,w1,w0,w5],[w259,w4,w3,w54,w2,w1,w0,w5],[w259,w4,w3,w2,w1,w0,w5],[w70,w4,w3,w14,w2,w1,w0,w5],[w70,w3,w14,w2,w1,w0,w5],[w260,w3,w57,w2,w1,w0,w5],[w202,w6,w4,w3,w2,w1,w0,w13],[w202,w4,w3,w2,w17,w1,w0,w5],[w436,w3,w66,w2,w1,w0,w5],[w438,w25,w4,w3,w2,w1,w0,w5],[w10,w310,w3,w2,w1,w0,w5],[w10,w160,w3,w2,w1,w0,w5],[w10,w161,w3,w2,w1,w0,w5],[w10,w58,w3,w2,w1,w0,w5],[w10,w103,w6,w3,w2,w1,w0,w5],[w10,w7,w6,w3,w2,w1,w0,w5],[w10,w7,w3,w2,w1,w0,w5,w11],[w10,w6,w464,w3,w2,w1,w0,w5],[w10,w6,w4,w3,w2,w1,w0,w13],[w10,w6,w42,w3,w2,w1,w0,w5],[w10,w6,w3,w92,w2,w1,w0,w5],[w10,w6,w3,w109,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1084) (nx := stop_x_6) (decHints stop_P 4016 [0x3df4df31ff4df10a,0x4dfb94df8c173f06,0x52df064bf562df1d,0x6610e03c11e0bb18,0x603c6060600f2e0,0xe0200f00f003c63c,0x95df3bf320203c10,0xf195df0e12c94df0,0x281f12e65dfd94d,0x1e94dfa623214b1,0xe0295df13145df01,0x1263f0211e051f10,0xdf202603ca25df12,0x2181fb25df121625,0xc25df121725df20,0x13cf4b281f91f4b2,0xdf01e1d25df4b21e,0x51e4009f3e020b52,0x62df925df2288f1e,0x52df0450009f1e03,0x1e51e407bf3e020c,0xbf1e0462df0b220b,0xe0fb0e41df045007,0xb4b0b1e51e408bf3,0x1df3c2e0e41df0b4,0x2df5040e08bf00e4,0xf1e65df034454055,0xdf0d2fe65df21d2,0x92b2b0652df2e00d,0xe00d0df875df64f9,0x3c100d0df00902b2,0xdf6bf9bf99092b01,0x4cf852df4d4dff42,0x33b31dfb31df0b0b,0x31df11c32df662df,0xdf20295df0b31dfb,0x36f1195df121095,0xf1210c5df205c5df,0xc01d2e025bf11c5d,0x2e01000e11d00a03,0x221599540b0b40a1,0x902b003c0e01d1,0x902b00762df01d,0xe01001000e1a099a,0xa122159a540ba41,0x9900a00a0a003c0e,0x1f62df0632023121,0xb0b1136b00121131,0x1fd62df0236b30b6,0xdf1213cf20021e05,0x1395df0e62df1b25,0xe010bb016c5df00,0x1010011e020672df,0x72df12211e51e401,0x1a2df0450e050e07,0x129b11cf0600604b,0x60e086982b62b606,0x20e100203199000e,0x6005393430b30312,0xe00e12090b00360,0x599540b0b4021001,0x20972df0e022112,0xb0b17ab17b667b99,0x736baba0f6b0cab0,0xeab0c7b7babab37,0xfa0f0b0c0b1eab0c,0x3df210cabab0ca0,0xdf2a03df21020223,0x2022f13df2105b2,0x1e0133df0c72df1e,0xf4e1dfb23dff22df,0x72df1e51e402723d,0x20112df6c2df0d,0x202020450e72df,0x3df031e20e020e02,0x73823df3c23df342,0x22abf200531b343,0xf5a3df71ba72df20,0xdf2aebf6e1df132d,0xf01a2df0282df182,0x4bebfb2f84f78f1c,0x2dfa0e089981e2b0,0xe06099004b0bbf28,0x3a3df60a2dfa1360,0xf782df100e10bbf6,0x1dfe1f682df1382d,0xfaae9fe9f071df07,0x2df582df0d1f882d,0xcb4a3dfe9fe9f048,0xf82df1853df011dd,0xf6266682df882df0,0xd1fa7e1df1fbfeb,0x3df1dd01db6382df,0xbe82df0092df2106,0xf54f84f5a3dfe9f2,0xd1f782df021ce1d,0x3df06a3df04b4e06,0x5afb82df1dd21197,0xb63df4b8a3df0e06,0xdf2e09a3df2882df,0x1282df6aa3df62a2,0xd1fa61dfa61df221,0xf22c63df982dfd1f,0xf00882dfe9fd1fd1,0x3b3b4b3a2dfd1fd1,0x3b3b682df0e211e0,0xdf11e0ca3df030e0,0x3930b30b30213483,0xb00203192df02008,0x61cf61a2dfe7f90,0x83df692df60433df,0xf6392dfe7fd83dfc,0x1df871dffb22a83d,0xf31dff31df3bfb87,0x92df2280f492df3b,0xa1df2492df292df5,0xebf6f31dff31df2e,0x92df20f1df1493df,0xcf01a2df0992df0b,0x11f1df493df11e01,0xf020089981e2b04b,0x99004b0a92dfb92d,0xdf11e040f04a2df0,0x1e51e404b114f793,0xb0c92dfd92df0200,0xe020e0660045004,0xa2df63f1df5a3df6,0xdfaf0df2b9a3df3,0x20e0935f35f92baf,0x2df00a2df2a2df2c,0xdf35f35ffa1df03a,0xd3df0a2bd2df3074,0x1974df5a2df0e01c,0xe0a74df001074f00,0xc3df5c32f1b74df0,0x351103035a2df004,0xb20e9f21450a0200,0xdf0e3a303030d9f0,0x336b30b1e3df30e3,0xb0bbbfa03308b2df,0x2dfa9c2df8f3df16,0xa2dfd9f0bfa2dfc9,0x7e3df10e3df616bc,0x82dfaa92dfaac2df,0xe3df37e3df0e3113,0xb992dfa330c2df38,0xa2c2df09f3df06b0,0xbda2dfd9f0b892df,0x30b339e3df0e3006,0xa3c2df32c2df336b,0x1df0b482dfa792df,0x4df6b0b6b9a2df49,0x82dfa0217e3df307,0x2df312174dfbbfa7,0xf3df1e10e01e102c,0x82df23c2df3d2dfc,0xdf614df1e3df2008,0xb323e35c2df008e3,0xc2df33d2df336b30,0xe32036b0b582dfa2,0x682df2230e2331b0,0x14df37e3df2e371b,0x82dfa0e3236b30b6,0x31b372232136b0b1,0xdf3371b2331b3323,0x30b2260e3a303574,0xb292dfa03302236b,0xf1ea1aa100e1a6b0,0xa022aeca1c22124d,0x5a2dffa2dfae9f0a,0xb24df21103ec1caa,0x622033f24df934df,0xa3231074dfe64df,0x74df11e0ccf031e,0x3032535343430313,0x200a74df1450a00,0x2021f74df0613210,0xb0211003000e103,0x1f90b0a003032393,0xd2df20e0208c1ad,0xd84df33194df6207,0xdf338c308b2dfa0a,0xfbb08b2df302ab84,0x94df323e84dfa94d,0x194df32027c1df34,0x930b30b302b84df3,0x2038b2df0a0083,0x21e0223294df290b,0xb61df22c84df53f2,0xf0b0df0b0dfb61df,0xdf3e2df394df6b2d,0x330b0df0b0df282,0xdf3220b0df0b0df0,0xb324ba2e033bd84,0x94df11e02020e03b,0x89981e2b04b1c5fb,0xb06a2dfbb2df0200,0x4df11e0202099004,0x83930b30b30313f9,0xb00303cb2df0200,0xf35a4df31e020209,0x83930b30b3034a4d,0xb00303eb2df0a00,0x4df432df1e020209,0x51e402ca4dfd5fea,0xa2df298f3e02001e,0x202045002005407,0xe7021f7f4b4df11e,0x46f2020081b1b81,0x2df21005df71b002,0xf1bec2df71d2dfd9,0xb2df1ab4df064b2d,0x6d2df8d2dfac0df3,0x21b9d2df70b4b210,0xf08c2df0a1495df3,0x23142fb84df61c2d,0xef1df1c84df63020,0xb21d84df30b92df2,0xcfe84df595df3324,0xcc4df030e0303314,0xf0023e0a1e035343,0x2105df1064533c2d,0x6aa2df320218f11,0xdf233202311242f1,0xdf218e4df69f1f84,0xdf72d2df5d2df192,0x4df13ff4df1021b2,0x1094df23200219e,0x40b32021de4df13,0x2dfad2df0cd2df23,0xdf024c2df6c2dffb,0x2454e01e2df00e2,0xe05df15c4df775df,0x8c23202020d4df3,0x5c323020128c233,0x9c4df25c206f64f,0x10695df322ea2df2,0xbd2df0a8c3002020,0x2133194df795df02,0xdf2205df12bf0230,0xbb0234b28c03282,0x2023216c4dfd75df,0xd2df020035020210,0x2dd2df0221452004,0x205df6b2df2895df,0x2df4e2df1e2302df,0x1b0df1b0df0098,0x294df21b0df1b0df,0xf232394df0e20321,0xf31331332022494d,0xdfa36b30b00e103c,0xf1d6b0b303032a82,0x37c4dfe75df594d,0xc4df300300367f31,0xf0a3930b0010e020,0xf61f90b00303dc2d,0x361fa32383f1f75d,0xf0e3085df305df0e,0xe0b82dfa0313089,0x2df0ed2df6b0b303,0xdf204d2df1c2dfbd,0x500552e05e2df8c2,0x18c4df185df051f4,0x4dfad234d2df3231,0x3f3f33011285df69,0xdf63f0e021e00e10,0xe02001b1b77021c4,0x1b0b2df22002020,0x722117b2df271b0e,0x82df227c2df1b1b7,0x2110e02071b0032c,0xb003202001b1b770,0xf505df11e0202071,0xe02001e51e4021e5,0x4500203206d2df0,0x4f605df88f1e0202,0x1e51e4022c4df2,0xba2df207d2df2e02,0xfd2df02545002050,0x2df705df11e082f0,0x1e51e409d2df170,0xf08d2df0e06e2df0,0x9d2df0ca2dfec2d,0x5df0b1e02020450,0x1e51e4023c4df0b8,0x50020400b20e0200,0xa33c95df63325244,0x85df905df31794df,0xb30b3265df311334,0xfd82dfa336b36b30,0xb0b30b1df0e3fc2d,0x5df0b1e0fb00b06,0xe51e400b4c4df0ba,0xd2df00b0e01c001,0xb04454000b0400b,0xbb05df11e0b90df0,0x1c001e51e400b10,0x3345000b00b1d2df,0x5df31894dfa33cd6,0xb3731133585dfc0,0x82dfa336b36b30b3,0xb0b32af0e32d2dfe,0xd05df3994dfa0e36,0xe36b30b19c020e3,0x7f2333d2dff82dfa,0x10211331336b0b06,0xd2df092dfa0e36b1,0x23126b0b0f3f2335,0x30331a94dfd95df3,0x8b0b4a2df2695df0,0xdfb84df323bfd2df,0x1a2df2495df33795,0x633194df332392df,0x5df30e02302692df,0x2dfa3930b0220249,0xdf090b0e0ed2df49,0xdf232323595dfd95,0x3b3b8b8b226628b2,0x92df2895df2dd2df,0x5df3b3b00233b3b5,0x92dff95df638f1ba,0xdfa23b6e2df8b1cf,0x3a5df6a1ea5dffa2,0xa5df6a10b5dfaa20,0x5df8c11ea2e92df3,0xfda5df6aa0202ada,0xfada5dfaa20a692d,0xeca8ba1ca3e23a5d,0xa2aa2e2df00ea3ba,0x5dfaaec1c24b1df2,0xdf4a5dfaa1d5dffa,0x5dfa2c0ea2a2a5a5,0x3e08aec82ba1caab,0xec1ca0a00ea3e2df,0x5e2df0e02102aa,0x5dfbb12d5df9900a,0xe2df22112a1a214b,0xb3b8b8b225b5df22,0xb8b8b2d1f24e2df3,0xdf03b3b000e2a3b3,0x1bb5c10e01cf09e2,0xe025e089981e2b02,0xe2df00902bbe2df1,0x2b07e2df8e2df60c,0x2df61e0699002009,0xb5c10e02020020ce,0xe051b1b54774021b,0xdf2602002020e024,0x71b002001b70ae2,0x74021342f11e0202,0x202011051b1b547,0x24b4b0220066071b,0xf640f64f2df04b4b,0xb221ddfbf100de2d,0xdfbe0df82b7b7b2,0x2df4b4b2201108be,0xe0dfbe0dfee2df0f,0x3dfbe0dfbe0df22b,0x74df0e201d1f4bba,0x3dfff2df19f105cc,0xdf115f2df9f2df7b,0xf19f4b4b1f0df1f0,0xdfee2dfaf2df2229,0x136f2df0e201e1f0,0x3df113df133cb201,0xcbf021a484df1270,0x3df022003df213df,0x3b3b004b3e24b7d0,0xb0e20e4b903df24b,0x4b4b1e2023b3b224,0x209f1dfa84df00e2,0xf611df82b7b7b2b2,0xdfb13df02208611d,0x5f2df203df24bde2,0x2df2611df611df22,0xdf2142f060e2025b,0x3df7e03df56f3f2,0xb2603dfef2df21bc,0xdf213148fff4df1d,0x3dfbf2df513df1f2,0xf012df1984df27f0,0xf013df613df18e4d,0xdfe95df6f2dfdf2d,0xdfde2df21373fa84,0x100e2010256f2813,0xf32114cf0bb0e202,0xe202b03df19f603d,0x221342f100103df1,0xf2011051b1b54774,0xf71b2256ff6f22cb,0xf813df1203df913d,0xf431df112211603d,0x4b0f2dfc13df431d,0xdf2313df19f56f4b,0x1431df431df28c1,0xf2413dfcf2df11e2,0x95df602103df8c1d,0xe3bfb8b8bfb226ae,0x913df222f2df2e21,0xb5df13b3b229f2df,0xb2200a13df2e21a0,0x11283b3b82b8b8b2,0x2af2dfc13df2cbf0,0x1e202301023b3b1e,0x2211342f100e13df,0x2011051b1b547741,0x271b1e21b1bd13df,0xdff23df3e022e020,0x4520505040400d62,0x62df0e0233df0032,0x523df212dfd23dfb,0x333df001e51e41e0,0x445e01e51e401fe0,0x5df11e020200e45,0x40e0202001412dfe,0xfdbf7e025e01e51e,0x123df22923df03b,0x520e020e05050404,0xf05df02522542244,0x3df2e020e020058f,0x4452005223df22a2,0x23df00e205225422,0x312dfe23dfc62df3,0x251b1b54774623df,0x202023df0220e02,0x1b54774202020202,0x5e25741b741e251b,0xbacb0915df24b0bb,0x4b3003223057f3ac,0xb3430b3003391f30,0xb0b33cbacba33536,0x5dfa33df8c8c02a6,0xfb2f28c8c1d5dffa,0xdfc32dfb33df6e1d,0xdf5f0df771df771,0xf4b0533df733df5f,0xdf82b7b7b2b0de2d,0xf04b4b085f0df5f0,0xf32300a5f0df5f0d,0x1e03c33df34bd33d,0x90b1e083930b30b3,0x2ac015df33af3df2,0xb1e0223e02202200,0xe09cb22db89981e2,0xb64b1211200e2990,0x2a64b64b64b64b64,0x62b04b6011012162,0xe10d022084b6867b,0xe03c0010110d0da1,0x60606060606003c0,0x2b09b060e0110101,0x622643df896862b6,0xff93df00991900e1,0x1a3df0e0a1e01c,0x89981e2b1e014c21,0x9900743df843df00,0x6062e06060992b2b,0x1e019b2160606060,0x661e0896862b62b,0xff43df953dfdd990,0xd0a53df090f0a43d,0xb43dff43df253dfd,0xf01fbf020563df20,0x6216220622cbee2d,0xe1df039fcb224df2,0xfeb553df4d753df8,0xf06dcf06482df1e1,0x43df353df04ce63d,0x164bcb2e6cb0607,0xf6161882b2b00101,0xeb6eb6e81df6153d,235]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w10,w6,w3,w109,w2,w1,w0,w5],[w10,w6,w3,w32,w2,w1,w0,w5],[w10,w6,w3,w2,w129,w1,w0,w5],[w10,w6,w3,w2,w17,w1,w0,w5],[w10,w6,w3,w2,w9,w1,w0,w5],[w10,w6,w3,w2,w1,w0,w5,w102],[w10,w6,w3,w2,w1,w0,w5,w11],[w10,w6,w3,w2,w1,w0,w5,w13],[w10,w6,w3,w2,w1,w0,w102],[w10,w6,w3,w2,w1,w0,w13],[w10,w6,w2,w1,w0,w5,w11],[w10,w25,w4,w3,w2,w1,w0,w5],[w10,w25,w3,w2,w1,w0,w5],[w10,w25,w3,w2,w1,w0,w5,w13],[w10,w49,w3,w2,w1,w0],[w10,w49,w3,w2,w1,w0,w5],[w10,w4,w3,w14,w2,w1,w0,w5],[w10,w4,w3,w2,w61,w1,w0,w5],[w10,w4,w3,w2,w51,w1,w0,w5],[w10,w4,w3,w2,w17,w1,w0,w5],[w10,w4,w3,w2,w23,w1,w0,w5],[w10,w4,w3,w2,w40,w1,w0,w5],[w10,w4,w3,w2,w20,w0,w5],[w10,w19,w3,w32,w2,w1,w0,w5],[w10,w19,w3,w2,w1,w0,w5,w13],[w10,w19,w2,w1,w0,w5,w11],[w10,w65,w3,w2,w1,w0,w5,w13],[w10,w3,w66,w2,w1,w0,w5],[w10,w3,w57,w2,w1,w0,w5],[w10,w3,w14,w2,w1,w0,w5],[w10,w3,w92,w2,w1,w0,w5,w11],[w10,w3,w92,w9,w1,w0,w5],[w10,w3,w137,w2,w9,w1,w0,w5],[w10,w3,w109,w2,w9,w1,w0,w5],[w10,w3,w109,w2,w1,w0,w11],[w10,w3,w362,w2,w1,w0,w5],[w10,w3,w365,w2,w1,w0,w5],[w10,w3,w32,w2,w1,w0,w5,w11],[w10,w3,w32,w1,w0,w5,w13],[w10,w3,w83,w2,w1,w0,w5,w11],[w10,w3,w2,w61,w1,w0,w5],[w10,w3,w2,w129,w1,w0,w5,w11],[w10,w3,w2,w51,w1,w0,w5],[w10,w3,w2,w17,w1,w0,w5],[w10,w3,w2,w23,w9,w1,w0,w5],[w10,w3,w2,w23,w1,w0,w5],[w10,w3,w2,w50,w1,w0,w5],[w10,w3,w2,w40,w1,w0,w5],[w10,w3,w2,w9,w1,w0,w5,w102],[w10,w3,w2,w9,w1,w0,w5,w11],[w10,w3,w2,w9,w1,w0,w5,w13],[w10,w3,w2,w9,w1,w0,w5,w55],[w10,w3,w2,w251,w1,w0,w5],[w10,w3,w2,w1,w0,w5,w93],[w10,w3,w2,w1,w0,w5,w99],[w10,w3,w2,w1,w0,w5,w68],[w10,w3,w2,w1,w0,w5,w388],[w10,w3,w2,w1,w0,w5,w655],[w10,w3,w2,w1,w0,w5,w55],[w10,w3,w2,w1,w0,w102,w11],[w10,w3,w2,w1,w0,w68],[w10,w3,w2,w1,w0,w11,w13],[w10,w3,w2,w1,w53,w5],[w10,w3,w2,w1,w30,w5],[w10,w3,w2,w74,w0,w5],[w10,w3,w2,w67,w0,w5],[w10,w3,w2,w20,w0,w5],[w10,w3,w129,w9,w1,w0,w5],[w204,w65,w3,w2,w1,w0,w5,w13],[w204,w3,w2,w1,w0,w5,w13],[w63,w6,w3,w2,w1,w0,w5],[w63,w4,w3,w2,w40,w1,w0,w5],[w63,w4,w3,w2,w20,w0,w5],[w63,w19,w3,w2,w1,w0,w5,w13],[w63,w19,w2,w1,w0,w5,w11],[w63,w3,w2,w40,w1,w0,w5],[w63,w3,w2,w9,w1,w0,w5],[w63,w3,w2,w1,w0,w5,w11],[w63,w3,w2,w1,w0,w5,w13],[w63,w3,w2,w20,w0,w5],[w310,w3,w2,w1,w0,w5],[w311,w3,w2,w1,w0,w5],[w89,w6,w42,w3,w2,w1,w0,w5],[w89,w6,w3,w2,w1,w0,w5],[w76,w6,w3,w2,w1,w0,w5],[w76,w49,w3,w2,w1,w0],[w76,w49,w3,w2,w1,w0,w5],[w76,w3,w2,w9,w1,w0,w5],[w76,w3,w2,w1,w0,w5,w68],[w76,w3,w2,w1,w0,w5,w11],[w76,w3,w2,w1,w0,w5,w13],[w76,w3,w2,w1,w0,w68],[w76,w3,w2,w1,w30,w5],[w76,w3,w2,w67,w0,w5],[w160,w3,w2,w1,w0,w5],[w161,w4,w3,w2,w1,w0,w5],[w58,w4,w3,w2,w1,w0,w5],[w58,w3,w2,w1,w0,w5],[w103,w6,w4,w3,w2,w1,w0,w13],[w103,w4,w3,w14,w2,w1,w0,w5],[w103,w4,w3,w2,w17,w1,w0,w5],[w103,w4,w3,w2,w1,w0,w5,w11],[w103,w4,w3,w17,w1,w0,w5],[w103,w3,w12,w2,w1,w0,w5],[w7,w264,w4,w3,w2,w1,w0,w5],[w7,w6,w4,w42,w3,w1,w0,w5],[w7,w6,w4,w3,w57,w2,w1,w0],[w7,w6,w4,w3,w2,w1,w0,w99],[w7,w6,w4,w3,w2,w1,w0,w13],[w7,w6,w4,w3,w17,w1,w0,w5],[w7,w6,w4,w2,w9,w1,w0,w5],[w7,w6,w4,w2,w1,w0,w5,w11],[w7,w6,w3,w12,w2,w1,w0,w5],[w7,w6,w12,w2,w1,w0,w5],[w7,w25,w4,w3,w2,w1,w0,w5],[w7,w56,w4,w3,w1,w0,w5],[w7,w4,w19,w2,w9,w1,w0,w5],[w7,w4,w19,w2,w1,w0,w5,w11],[w7,w4,w19,w2,w1,w0,w11],[w7,w4,w3,w57,w2,w1,w0,w11],[w7,w4,w3,w14,w2,w1,w0,w5],[w7,w4,w3,w83,w1,w0,w5,w11],[w7,w4,w3,w2,w61,w1,w0,w5],[w7,w4,w3,w2,w51,w1,w0,w5],[w7,w4,w3,w2,w17,w1,w0,w5],[w7,w4,w3,w2,w23,w1,w0,w5],[w7,w4,w3,w2,w219,w1,w0,w5],[w7,w4,w3,w2,w40,w1,w0,w5],[w7,w4,w3,w2,w1,w0,w5,w93],[w7,w4,w3,w2,w1,w0,w5,w55],[w7,w4,w3,w2,w1,w0,w99,w11],[w7,w4,w3,w2,w1,w0,w11,w13],[w7,w4,w3,w2,w20,w0,w5],[w7,w4,w3,w17,w1,w0,w5],[w7,w4,w3,w1,w30,w5],[w7,w4,w2,w23,w9,w1,w0,w5],[w7,w4,w2,w9,w1,w0,w5,w11],[w7,w4,w2,w9,w1,w0,w5,w55],[w7,w19,w12,w2,w1,w0,w5],[w7,w3,w57,w12,w2,w1,w0,w5],[w7,w3,w57,w216,w2,w1,w0,w5],[w7,w3,w12,w2,w9,w1,w0,w5],[w7,w3,w12,w2,w1,w0,w5,w99],[w7,w3,w12,w2,w1,w0,w5,w11],[w7,w3,w12,w2,w1,w0,w5,w13],[w7,w12,w2,w9,w1,w0,w5],[w104,w6,w4,w3,w2,w1,w0,w5],[w104,w4,w19,w2,w1,w0,w5,w11],[w104,w4,w3,w2,w40,w1,w0,w5],[w104,w4,w3,w2,w1,w0,w5,w11],[w104,w4,w3,w2,w20,w0,w5],[w104,w3,w170,w2,w1,w0,w5],[w104,w3,w12,w2,w1,w0,w5],[w264,w4,w3,w2,w9,w1,w0,w5],[w264,w4,w3,w2,w1,w0,w5],[w162,w4,w3,w41,w2,w1,w0,w5],[w162,w4,w3,w2,w1,w0,w5],[w6,w25,w4,w3,w2,w1,w0,w5],[w6,w25,w4,w3,w2,w1,w0,w13],[w6,w44,w4,w3,w2,w1,w0],[w6,w44,w4,w3,w2,w1,w0,w5],[w6,w44,w4,w2,w1,w0,w5],[w6,w182,w4,w3,w2,w1,w0,w5],[w6,w163,w4,w3,w2,w1,w0,w5],[w6,w49,w4,w42,w3,w2,w1,w0],[w6,w49,w4,w3,w2,w1,w0],[w6,w164,w4,w3,w2,w1,w0,w5],[w6,w208,w4,w3,w2,w1,w0],[w6,w133,w4,w3,w2,w1,w0,w5],[w6,w77,w4,w3,w2,w1,w0,w13],[w6,w210,w4,w3,w2,w1,w0,w13],[w6,w22,w4,w28,w3,w1,w0,w5],[w6,w22,w4,w42,w3,w1,w0,w5],[w6,w22,w4,w19,w3,w2,w1,w0],[w6,w22,w4,w3,w2,w1,w0,w13],[w6,w22,w4,w3,w17,w1,w0,w5],[w6,w38,w3,w2,w1,w0,w5],[w6,w64,w3,w2,w1,w0,w5],[w6,w79,w3,w2,w1,w0,w5],[w6,w71,w3,w2,w1,w0,w5],[w6,w126,w3,w2,w1,w0,w5],[w6,w4,w353,w3,w2,w1,w0,w5],[w6,w4,w28,w3,w2,w1,w0,w13],[w6,w4,w28,w2,w9,w1,w0,w5],[w6,w4,w28,w2,w1,w0,w5,w11],[w6,w4,w26,w2,w1,w0,w5],[w6,w4,w42,w19,w3,w2,w1,w0],[w6,w4,w42,w3,w2,w1,w0,w5],[w6,w4,w42,w3,w2,w1,w0,w13],[w6,w4,w42,w3,w2,w1,w46,w5],[w6,w4,w42,w3,w2,w112,w0,w5],[w6,w4,w42,w3,w9,w1,w0,w5],[w6,w4,w42,w2,w1,w0,w5,w11],[w6,w4,w127,w2,w1,w0,w5],[w6,w4,w19,w3,w2,w17,w1,w0],[w6,w4,w19,w3,w2,w1,w0,w13],[w6,w4,w19,w2,w1,w0,w11],[w6,w4,w65,w3,w2,w1,w0,w13],[w6,w4,w3,w72,w2,w1,w0],[w6,w4,w3,w72,w2,w1,w0,w5],[w6,w4,w3,w72,w2,w1,w0,w13],[w6,w4,w3,w66,w2,w1,w0,w5],[w6,w4,w3,w41,w2,w1,w0,w5],[w6,w4,w3,w57,w2,w1,w0],[w6,w4,w3,w14,w2,w1,w0,w5],[w6,w4,w3,w92,w2,w1,w0,w5],[w6,w4,w3,w553,w2,w1,w0,w5],[w6,w4,w3,w109,w2,w1,w0],[w6,w4,w3,w54,w2,w1,w0,w5],[w6,w4,w3,w32,w2,w1,w0,w13],[w6,w4,w3,w171,w2,w1,w0,w5],[w6,w4,w3,w83,w2,w1,w0,w5],[w6,w4,w3,w2,w61,w1,w0],[w6,w4,w3,w2,w61,w1,w0,w5],[w6,w4,w3,w2,w591,w1,w0,w5],[w6,w4,w3,w2,w129,w1,w0,w5],[w6,w4,w3,w2,w156,w1,w0,w5],[w6,w4,w3,w2,w17,w1,w0,w5],[w6,w4,w3,w2,w17,w1,w0,w13],[w6,w4,w3,w2,w190,w1,w0,w5],[w6,w4,w3,w2,w23,w9,w1,w0],[w6,w4,w3,w2,w23,w1,w0],[w6,w4,w3,w2,w50,w1,w0,w5],[w6,w4,w3,w2,w40,w1,w0],[w6,w4,w3,w2,w40,w1,w0,w5],[w6,w4,w3,w2,w9,w1,w0,w13],[w6,w4,w3,w2,w1,w0,w102],[w6,w4,w3,w2,w1,w0,w99],[w6,w4,w3,w2,w1,w0,w192],[w6,w4,w3,w2,w1,w0,w68],[w6,w4,w3,w2,w1,w53,w5],[w6,w4,w3,w2,w1,w30,w5],[w6,w4,w3,w2,w1,w46,w5],[w6,w4,w3,w2,w74,w0,w5],[w6,w4,w3,w2,w48,w0,w5],[w6,w4,w3,w2,w67,w0,w5],[w6,w4,w3,w2,w112,w0,w5],[w6,w4,w3,w2,w20,w0],[w6,w4,w3,w2,w20,w0,w5],[w6,w4,w3,w17,w9,w1,w0,w5],[w6,w4,w41,w2,w1,w0,w5],[w6,w4,w14,w2,w1,w0,w5],[w6,w4,w2,w17,w1,w0,w5,w11],[w6,w4,w2,w50,w1,w0,w5],[w6,w4,w2,w9,w1,w0,w5,w11],[w6,w28,w12,w2,w1,w0,w5],[w6,w42,w3,w280,w2,w1,w0,w5],[w6,w42,w3,w12,w2,w1,w0,w5],[w6,w3,w12,w2,w17,w1,w0,w5],[w6,w3,w12,w2,w9,w1,w0,w5],[w6,w3,w12,w2,w1,w0,w13],[w232,w4,w3,w2,w1,w0,w5],[w463,w4,w3,w2,w1,w0,w5],[w25,w77,w4,w3,w2,w1,w0,w5],[w25,w491,w4,w3,w2,w1,w0,w5],[w25,w22,w4,w3,w2,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1084) (nx := stop_x_6) (decHints stop_P 4524 [0x1064b14b102cb606,0xf1953df0963df1dd,0xa43df660260660e9,0x3df1e1f582df0d7f,0xb7f053df0dd20087,0x1e1210e2db6cb220,0x20cb0682df2363df,0x2266cb6cb66cb0e,0x1216d43df882b2b0,0x81df6ebeb7e2df62,0x43df00226622eb6d,0x9fe1fe1f11463dfe,0x61dfe1fe1f682dfe,0xb0e2e1fe1fc61dfc,0x82df22e13b3b4b24,0x20113b28b23b3b8,0xf13e209b02022022,0xdf82b7b7b2b1dd39,0x3df10018ce0dfce0,0xf21ece0df22a8fb5,0x9e01011e00e210e1,0x9e11e91e2b1e01e1,0x1e11e012e03e95e0,0xe03e189981e2b1e0,0x8c20201e91e2b991,0x202026060662020,0x60acac2020a36306,0x20202020acac1d60,0x1f61f2020a3245df,0x6112020ad2020666,0xb67b60b6767b67b1,0x67b11cd161376367,0xb67b67b67b67b67b,0xcf12b3f7b1167b67,0x2b863df0a63df010,0x73df2163df1263df,0x26212d53dfe1f2b6,0xfc53df212113b116,0x13b22ab3b3b2163d,0xdfe1f02b773df221,0xb7e0220020122a53,0x81e2b011022992b2,0xa0990e091221899,0xd1fbf11e029a5df0,0xb1001f43df563dfd,0x8c8c991e089981e2,0xdfdd9b084f028c20,0x371df4bf973dfce1,0xffe0dffe0df371df,0xb1cbf21853df063d,0xdffe0df82b7b7b2,0xe0dffe0df01108fe,0x3df020843df2066f,0x101060060e06094,0x99093c543df0690e,0x24b6026011e026bb,0x4b61e24b763df4b,0x64b4b660d2161202,0xb0d0d004b664b64b,0xb1020020220882b2,0x982b62b61e066219,0xdb6db0e12993e086,0x1e263b63b68b6ab6,0x72df201120e10211,0x223b2827b22b08,0x3dfd1f163df3b3b2,0x9023df20200920d1,0x2022cbfd1f100929,0x13b0df3e16060661,0x3b0df3b0dfabab2e,0x3b0df82b7b7b2b22,0xf3b0df022083b0df,0x1a6020626063b0d,0xfdd039f03e10e606,0xb7b7b2ba82dfd63d,0xf118de0dfde0df82,0xdf171dfde0dfde0d,0xd1dde0dfde0df171,0xdf873df6060acac1,0xd7fdda53df121b43,0xfee0df271df271df,0x2bf82df963dfee0d,0xe0dfee0df82b7b7b,0xee0dfee0df10018e,0xf6020aa04f473df2,0x3df0101763df173d,0x373df1010053df27,0xdf82b7b7b2bb82df,0xdfdd04f8c31dfc31,0xb7e051f0c31dfc31,0x953df263df992b2,0xcf89981e2b00101,0x16020661ad99dd11,0x63df9e0df9e0df7e,0xf82b7b7b2b092dfa,0xd000cf89e0df9e0d,0xdf2069e0df9e0dfd,0xdf0bb22573df2173,0xf1dd0202273df0f2,0xfdd1212373dfb53d,0xd2473df0f2dfb53d,0x4b5c14b164e0ad0d,0xe2b4b1e0960153df,0x206212994e089981,0x20c82df24e13b60,0x7b222b8b23b3bcbf,0x21e020113b2283b2,0xe09a53df121253df,0x2282b222b9901010,0x995e05e15e010e09,0x92292b222b2b222b,0x53df23e020119228,0x2b2b2993e04c1213,0x20e09228922b22,0x9b1216220200606,0x92282b222b9920e,0x53df3b3b9b020220,0x2b3b3b2cbf3b3b2a,0x664b1e23b2287b22,0x2163b2020264b64b,0x3b3b008e2df22621,0x10110283b222b8b2,0xb3e99e0de1de0101,0xb3b60e292292b222,0x203b3b211212e1f3,0x3b28b23b3b2d1f20,0xe2b02fe020e01101,0x453df22e53df1e91,0x92292b222b3e99e0,0xde100e100fe0101,0x2001e91e2b3e99e,0xf53df1e91e2b02fe,0x22b3e99e0653df22,0xde1de010192292b2,0xcd11e91e2b3e99e0,0x67b67b67b67b67b1,0xab00fe167b67b67b,0xdfae0df6cab7b7b,0xdf673df863df6cae,0xe0df7babe82df5b1,0xab7bab7bae0dfaba,0xae0df6cae0df6c7b,0x10160060662e060,0xf22990610110690e,0x73dfa73df02bc73d,0x1a73df23e020122b,0x992021e09b73df12,0x2060e092282b222b,0xb303583df0123611,0xf1120e1836b30b30,0x636b30b6b0b3e73d,0xb67b3e1202020206,0x76367b67b60b6767,0x60b67b67b67b1e13,0xec7b113a6367b67b,0x3dfe73df2b683df2,0x3df212113b0e1218,0x661e1323b0b2308,0x8d0df8d0df7e1602,0x8d0df82b0b0b2b33,0xf8d0df300388d0df,0x10100e11e0118d0d,0x389982b0b0b2b091,0xb6020620e1299322,0x20192df22121e13,0x222b8b23b3b1f2df,0x2e02113b2283b20b,0x9f73df121e73df2,0x2280b222b992021e,0xb67b67b67b3e1009,0xfe13a6367b67b60,0x231df6bab0b0bab0,0x1df683df36b231df,0xdfab231df0b6b36b,0x6b6b330b0b30b231,0x64b64b64b64b3e13,0xb00fe1622a64b64b,0xdf931df3bab1c1ca,0x1df1c3ba22a3b931,0xaa22a3b931dfab93,0xb62b605fe0200a22,0x9e0883df22696962,0xdf292292b222b3e9,0xdfee1df0393dfe14,0xfeb193df551df293,0xb0792dfe83df093d,0x4b4bcbcb22cbcb0c,0xb7b40fe1df393df0,0xfdbf83df5ebeb547,0xfebeb4b85f4bf83d,0x1dfebeb892df093d,0xb6060ebeb551df55,0x14f893df014b0e1c,0xe15ebeb547b7b40,0xebc92df593df114b,0xebeb761df761dfeb,0x41e01e19e03e11e0,0xe45445e09e11e51e,0x41e01e11e0111e00,0x52e451e03e11e51e,0x50100e13e00e101e,0x993df1e51e4050e1,0xe15e0114514f4b4b,0x601e15e56e455e05,0xdf4b4b14b1e10d60,0xd0d3f2df04b0d92,0xd4b7b47b4881df4b,0xf4b2e02110d54b50,0x504693df14b1593d,0x1e52e454b04b1e0,0x5449e0de1de03e10,0xe100fe03e11e54e4,0xe54e45449e0de100,0x5449e0de1de03e11,0x40f63c03e11e54e4,0xf696451df62b040f,0x1692f6b93df6fd0d,0x2b02b04e1fd0df9e,0xf92df0e93df09090,0xfd0df2bfd0dfa0f9,0x9451df2b451df2b9,0x2030fd0df9fd0df,0x35343431e012210e,0x30a3df0031e0a005,0x620611035344500,0x6540b641e0122110,0x606062e06062e059,0x626699000e606060,0xdf62b09e2df6069b,0x6f93df635f696af0,0xaf0df6066a3df0e0,0xf8a3df69635f62b6,0x3a3df4a3df6aa3d,0x9a3df0090902b02b,0x5f2b35f35f935f00,0xaf0df2baf0df2b93,0x3df714df35f935f9,0xacc4df1185df09f,0x342f69f039d4df03,0xdfad4df3c65df3a3,0x43dfa0e36b30bbd4,0xc5df036b30b6b0ba,0x902b02b0e05b0206,0x119900a0e0a080,0xea3dffa3df49f313,0xdf03000b3df01200,0x2b3df08f3df001b3,0xcf3b3df00e3f32df,0x113322002c3df12,0x3df1105c3dfa2a02,0xf1190fcb32f0e24b,0x3df000b3df221b3d,0xffa3df32f7c3df3b,0xdfe90df341df341d,0xfe90df1e90f11e90,0xdf5a2df2b3dfe90d,0x1df341dfe90dfe90,0x2cf3e90dfe90df34,0x12e0114b3df149f,0xdf0164df05050404,0x1451511551101f54,0x3df3234fb3df0d6f,0xf0e1db3df5b3df0c,0x18e4df3fa0dffa0d,0x3df981df11eb3df1,0x6b3df11fa0df111c,0xf9b3dffa0dffa0df,0x2fa0dffa0df6f2d,0x2156f105c24cf010,0xf000e156f9b3df02,0xc3df3625df30b25d,0xf7c3df1d4df49f16,0xf3345df101012c3d,0xc3df11bb3df08c3d,0x1ac3df11db3df09,0xdf020df4df2eb3df,0x9f56f42f56f11ff4,0x101005df00101006,0xb70e1fb3df7b667b,0xf0df0f0df6bab0b0,0xbc3df10af37736b0,0xc3df0e1fb3df0e1,0xf0dfabab111c3df,0xe65df2c3dfacac1e,0xdf0b0b2d4df8b3df,0xf5c3df332f0df2f0,0x3e01e2f0df11b43d,0x49e19e03e19e0101,0xf1cb3df31e54e454,0x4cf20bb3df19f04c,0xdb19c3dfcb3df19f,0xac3df25f1221125f,0xdf11bc3dfa81df11,0xdf25f25f90f11711,0xb3df32f10021e711,0xe1010e02e33df5c0,0x24b3df11b3dfa000,0xf10b5df0208a5df,0xdfba5df00af2df09,0x2e1d6f04b3df12b3,0x992b2b091100d6f0,0x3230209932f8c3df,0x3df6d3df2305d3df,0x4df02069f21e134d,0xe17b667bbf2df0ff,0xf9d0df6bab0b0b73,0x3df2e137736b9d0d,0xdf9d0dfabab116d,0xe19d0df9d0df339d,0xb0bfb1165f22db1,0x3b5d0df5d0df3bfb,0xdf65f65f1e13223,0xdf5d0df335d0df5d,0xb01165f0201e15d0,0x1101a02080902b02,0x22011099a00965f0,0xbd0df540b0b45e10,0xdf3e102205bd0df,0xacb05c24b5c01ebd,0x2209a1df3a7d3df,0x3430b3030e2304b3,0x3dfa2f3cba33536b,0x22036b30b6b0b38d,0x3df1121134df2021,0xda3df12544df2204,0x7944df6f1dfd44df,0xdf1b7d61dfd61df,0x3df11211b8e0df8e,0x8e0df0b0bc02dfff,0xe0df8e0df118e0df,0x21c43df211211218,0x44df3f44df31e211,0x122111b31b37373a,0xdf02fcb0122071b1,0x3230174df12cb654,0x3df591df0be83dfa,0x4df0130360116bbd,0x31536b3430b30317,0x6b0b1136b30b3211,0x20033010100e1211,0x2133133534303302,0xb0bcbacba36b30b3,0x1f2320184df03206,0x3dfdcf2684df062e,0xb2784df002f30ed,0xb0b1bf3df0fd3df3,0x33a7604df0dd3dfa,0x302203a030b0ac1d,0xb30033994df594df,0x3acba33836b30b30,0x6b0b31e3df2e3f23,0xdf014b066036b30b,0x82b7b7b2b0c5fd94,0xf114b1661e18ebeb,0x1dfebeb6a2df3e3d,0x303a0ebebe61dfe6,0x339a4df6a4df304b,0xa33836b30b30b300,0xb34e3df3ecf33cb,0xf022022036b30b6b,0xb1b547740d5f0b4d,0x3df2cb1e25e3df51,0xb7a2df21b1b0e25e,0xdf01202201b27271,0x81b1b81e70f7f5b4,0x46f21121220e1211,0xd25df1201b27271b,0x704dfd14df593df2,0x4dfcd3df1b104df7,0x4b21159fad3df0eb,0xdf13321ba14df70b,0x1122e136b30b37c4,0xbc4df06b0b38e3df,0xab0b16f3dff83df6,0xe3dfce3df6b1f3df,0x4df70bcb23091fa,0x93df208f03121b3,0xf311b404df7804df,0x3df324dfc2f0435d,0xdf1bbf0df904df19,0x5df9a2dfbd3df404,0x4df7293df1c0b093,0xb0b804dfe31df90,0x4df3214df30e65df,0x1bb14df70b4b20bc,0x18fcd4df14b00332,0x3df121e1ebeb7b7b,0x671dfebebaa2dffe,0x114df9cebeb671df,0xdfe73df20ef3df12,0x131bbc4df3127a04,0x1c14df711814df1e,0x73df22071b2111b1,0x4df4e2127b04df2a,0xfe43dff14df28f1f,0xf3df1e1143df024d,0xf291df0bc04df0b7,0x170b2cb2023e4b0d,0x37d04df243df2232,0xdf03205c021cb0e2,0xf6e3df1cb90f0bf4,0x1010169f32322f3d,0x313133f43dfa0330,0xf0136b0b36b30b32,0x2853dfacc4dfd05d,0xe25df0061395f3cb,0x91f0002f321dcf02,0x1220330332cb3002,0x63366830b3001010,0xb30b3004df2131cb,0x5df03200bb6b0b36,0xdf03cf02321cb091,0x3b25df0123df714,0xdf131032120e15df,0x14df12231320125,0x1ee3dfff3dfbe3df,0xb7e0df7e0df775e,0xdf965df1e7e0df0b,0x10d4df3b35df0ec4,0x60323029c03030e2,0x12524df113210260,0xf131f4df01230331,0xf1b65df03200a65d,0xf25df379f33a2383,0x131053dfa1313133,0x5df6b0b36b30b113,0x27f3953dfa3100c6,0x3df114df1814df13,0x7d0df5e16f3df2ce,0x1e7d0df0b0b7d0df,0xdf2300fc4dfd65df,0x20cb0e10e0233814,0x223f3df887700220,0xdf211221b2722cb6,0xf00221b27271bae2,0xb1b11253df224f3d,0x22001b27271b321,0x11cb225f3df55440,0x201b27271b321b1b,0x740e5f135df01202,0xf112121151b1b547,0xb27271b321121159,0x24f235df02202201,0xf3df51b1b547740,0xf1e20f3df453df22,0x6601b27271bba2d,0x2df335df01a14df,0xf54911df911df407,0xed3df1e15b9fc55d,0x4df11a14df0e168f,0x11dfe04dfca2df10,0xdf08d1df204df0e9,0xdfb14df06b0df6b0,0xdf40f5f435df0165,0xf065df54bf0dfbf0,0x4df1e4df1f3df523,0x22dffd3df553df42,0x1f3dfea3df214df7,0x404df37f17fb14df,0xebf0dff04dfda2df,0x202209d1df504df0,0xb5477400b535df02,0x20b653df220b51b1,0xb0b01b27271b0b1e,0xb04b0b000b0bfbf,0xb0bf65df735df,0xb0b50beb540b0b4,0xb1af1e0bcb1ccb1c,0xb0beb1e0b604df0,0x35df010b06600beb,0xf41df540b0b400b8,0xb704df110b2e150b,0x41df0b0bf41df0b0,0x565df0b00b6d00bf,0x540b0b400b935df0,0xdf1c0b0b50be31df,0x4df0bfcf0b0b753,0xdf0b0be31df0b0b8,0x1c14df1a3630be31,0x30b3ae3df3ef3df3,0xdd3df3e16b36b30b,0x66b60b6ab6522df6,0x6bab0b0bab9e16ec,0xb6b6b131df131df,0x630b131dfab131df,0xdc4df3a35df313a3,0x631e16b36b30b373,0x4df311c14df3113a,0x30b0b36b0b377fa0,0xf00cb3133036b6b3,0x5df514df00220090,0xeb7b7bde3df06f97,0xcbcb90fdb2f3dfeb,0xfcbcbebcb90f90f,0xf2314df90f6e3df9,0xa2df414dfebeb247,0xb471df471dfebebe,0x3e75df318c123ebe,0x3533dfa0e36b30b3,0xb6b0b3614df195f2,0x2003301239c36b30,0x233714df0e36b101,0x1236b30b6b0b127f,0xa5df001524df323,0xdf241df241df38f,0xf1dcf0e12b0df2b,0x4df1edcf11222e19,0xb0df2b0dffa2dfd1,0x2b0df241df241df2,0x1ccba06b5df2b0df,0xc5dfaa23b324df8b,0xf8b1cc93df221a01,0xeafa3df123b424d,0xd5df12a213b3df0,0xe2a90f2a207a5df,0x14df2e1f2f14df00,0xb3b2e211212b3dfd,0xcb3b28b23b3b2a3,0x47740bb602200e20,0x624df0e02151b1b5,0xdf221b2722cbcb21,0xb2df21b1b0e2624,0xf02202201b27271b,0x151b1b547740391,0x270e1b0e2cb0e210,0x4df01e200e2a53df,0x34df0784df021a9b,0x27434dfa24dfa]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:=[[w25,w4,w28,w3,w2,w1,w0,w5],[w25,w4,w19,w3,w2,w1,w0,w5],[w25,w4,w65,w3,w2,w1,w0,w5],[w25,w4,w3,w32,w2,w1,w0,w5],[w25,w4,w3,w32,w2,w1,w0,w13],[w25,w4,w3,w2,w17,w1,w0,w5],[w25,w4,w3,w2,w9,w1,w0,w5],[w25,w4,w3,w2,w1,w0,w5],[w25,w4,w2,w9,w1,w0,w5],[w25,w4,w2,w9,w1,w0,w5,w13],[w25,w4,w2,w9,w1,w0,w5,w55],[w25,w3,w12,w2,w1,w0,w5],[w25,w12,w2,w1,w0,w5],[w44,w4,w19,w2,w1,w0,w5],[w44,w4,w3,w2,w1,w0],[w44,w4,w3,w2,w1,w0,w5],[w44,w4,w3,w2,w1,w0,w11],[w44,w4,w2,w1,w0,w5],[w182,w4,w19,w3,w2,w1,w0,w5],[w182,w4,w3,w2,w1,w0,w5],[w322,w4,w3,w2,w1,w0,w5],[w163,w4,w3,w2,w1,w0,w5],[w56,w4,w3,w2,w9,w1,w0,w5],[w56,w4,w3,w2,w1,w0,w5],[w56,w4,w3,w9,w1,w0,w5],[w56,w4,w3,w1,w0,w5],[w56,w4,w2,w9,w1,w0,w5],[w56,w4,w2,w1,w0,w5],[w49,w4,w3,w2,w9,w1,w0],[w49,w4,w3,w2,w9,w1,w0,w5],[w49,w4,w3,w2,w1,w0],[w49,w4,w3,w2,w1,w0,w5],[w49,w4,w3,w2,w1,w0,w5,w68],[w49,w4,w3,w2,w1,w0,w5,w11],[w49,w4,w3,w2,w1,w0,w5,w13],[w49,w4,w3,w2,w1,w0,w68],[w49,w4,w3,w2,w1,w0,w11],[w49,w4,w3,w2,w1,w0,w13],[w49,w4,w3,w2,w1,w30],[w49,w4,w3,w2,w1,w30,w5],[w49,w4,w3,w2,w67,w0],[w49,w4,w3,w2,w67,w0,w5],[w49,w3,w155,w2,w1,w0],[w49,w3,w155,w2,w1,w0,w5],[w49,w3,w12,w2,w1,w0],[w49,w3,w12,w2,w1,w0,w5],[w164,w4,w3,w2,w1,w0,w5],[w164,w4,w3,w2,w1,w0,w5,w11],[w154,w4,w3,w2,w1,w0,w5],[w154,w4,w3,w2,w1,w0,w5,w13],[w132,w4,w3,w2,w1,w0,w5,w13],[w476,w4,w3,w2,w9,w1,w0,w5],[w480,w4,w3,w2,w9,w1,w0,w5],[w481,w4,w3,w2,w9,w1,w0,w5],[w208,w4,w3,w2,w9,w1,w0,w5],[w208,w4,w3,w2,w1,w0,w11],[w484,w4,w3,w2,w1,w0,w5],[w133,w4,w3,w2,w1,w0,w5,w11],[w487,w4,w3,w2,w9,w1,w0,w5],[w235,w4,w3,w2,w9,w1,w0,w5],[w235,w4,w3,w2,w1,w0,w13],[w489,w4,w3,w2,w1,w0,w5],[w77,w4,w3,w14,w2,w1,w0,w5],[w77,w4,w3,w2,w17,w1,w0,w5],[w77,w4,w3,w2,w23,w1,w0,w5],[w210,w4,w3,w2,w17,w1,w0,w5],[w492,w4,w3,w14,w2,w1,w0,w5],[w340,w4,w3,w2,w1,w0,w5],[w341,w4,w3,w2,w1,w0,w5],[w22,w4,w28,w3,w1,w0,w5,w11],[w22,w4,w26,w3,w2,w1,w0,w5],[w22,w4,w19,w3,w2,w1,w0,w11],[w22,w4,w19,w3,w2,w20,w0,w5],[w22,w4,w65,w3,w2,w1,w0,w5],[w22,w4,w3,w14,w2,w1,w0,w5],[w22,w4,w3,w2,w61,w1,w0,w5],[w22,w4,w3,w2,w51,w1,w0,w5],[w22,w4,w3,w2,w17,w1,w0,w5],[w22,w4,w3,w2,w23,w1,w0,w5],[w22,w4,w3,w2,w40,w1,w0,w5],[w22,w4,w3,w2,w20,w0,w5],[w22,w4,w3,w17,w1,w0,w5],[w22,w4,w3,w1,w30,w5],[w100,w3,w2,w1,w0,w5,w11],[w497,w4,w3,w2,w61,w1,w0,w5],[w38,w4,w26,w3,w2,w1,w0,w5],[w38,w4,w3,w14,w2,w1,w0,w5],[w38,w26,w3,w2,w1,w0,w5],[w38,w19,w3,w2,w1,w0,w5],[w38,w3,w14,w2,w1,w0,w5],[w38,w3,w2,w9,w1,w0,w5],[w38,w3,w2,w1,w0,w5,w11],[w38,w3,w2,w1,w0,w5,w13],[w342,w4,w3,w2,w1,w0,w5],[w504,w4,w3,w2,w17,w1,w0,w5],[w64,w4,w3,w2,w51,w1,w0,w5],[w64,w3,w2,w51,w1,w0,w5],[w64,w3,w2,w9,w1,w0,w5],[w64,w3,w2,w1,w0,w5,w93],[w64,w3,w2,w1,w0,w5,w11],[w64,w3,w2,w1,w0,w5,w13],[w508,w4,w3,w2,w40,w1,w0,w5],[w166,w4,w3,w2,w23,w1,w0,w5],[w79,w3,w2,w9,w1,w0,w5],[w512,w4,w3,w2,w20,w0,w5],[w117,w4,w26,w3,w2,w1,w0,w5],[w117,w4,w3,w14,w2,w1,w0,w5],[w117,w4,w3,w2,w17,w1,w0,w5],[w117,w4,w3,w2,w40,w1,w0,w5],[w117,w4,w3,w2,w20,w0,w5],[w167,w3,w2,w9,w1,w0,w5],[w71,w19,w3,w2,w1,w0,w5],[w71,w151,w3,w2,w1,w0,w5],[w71,w3,w66,w2,w1,w0,w5],[w71,w3,w2,w9,w1,w0,w5],[w71,w3,w2,w1,w53,w5],[w71,w3,w2,w74,w0,w5],[w126,w3,w2,w61,w1,w0,w5],[w126,w3,w2,w9,w1,w0,w5],[w4,w352,w3,w2,w1,w0,w5],[w4,w353,w3,w2,w1,w0,w5],[w4,w28,w3,w41,w1,w0,w5],[w4,w28,w3,w14,w2,w1,w0,w5],[w4,w28,w3,w54,w1,w0,w5],[w4,w28,w3,w2,w17,w1,w0,w5],[w4,w28,w3,w2,w23,w1,w0,w5],[w4,w28,w3,w2,w1,w0,w5,w55],[w4,w28,w3,w2,w1,w0,w11,w13],[w4,w28,w3,w23,w9,w1,w0,w5],[w4,w28,w3,w9,w1,w0,w5,w13],[w4,w28,w3,w9,w1,w0,w5,w55],[w4,w28,w2,w23,w9,w1,w0,w5],[w4,w28,w2,w9,w1,w0,w5,w11],[w4,w28,w2,w9,w1,w0,w5,w55],[w4,w26,w3,w14,w2,w1,w0,w5],[w4,w26,w3,w32,w2,w1,w0,w5],[w4,w26,w3,w2,w1,w0,w5,w13],[w4,w26,w2,w9,w1,w0,w5],[w4,w42,w19,w3,w2,w1,w0,w5],[w4,w42,w3,w2,w17,w1,w0,w5],[w4,w42,w3,w2,w1,w0,w5,w11],[w4,w42,w3,w9,w1,w0,w5],[w4,w127,w3,w2,w1,w0,w5,w13],[w4,w127,w2,w9,w1,w0,w5],[w4,w19,w3,w72,w2,w1,w0,w5],[w4,w19,w3,w66,w2,w1,w0,w5],[w4,w19,w3,w277,w2,w1,w0,w5],[w4,w19,w3,w41,w2,w1,w0,w5],[w4,w19,w3,w14,w2,w1,w0,w5],[w4,w19,w3,w168,w2,w1,w0,w5],[w4,w19,w3,w54,w2,w1,w0,w5],[w4,w19,w3,w32,w2,w1,w0,w11],[w4,w19,w3,w32,w2,w1,w0,w13],[w4,w19,w3,w83,w2,w1,w0,w5],[w4,w19,w3,w83,w2,w1,w0,w11],[w4,w19,w3,w2,w17,w1,w0,w5],[w4,w19,w3,w2,w118,w1,w0],[w4,w19,w3,w2,w50,w1,w0,w5],[w4,w19,w3,w2,w1,w0,w130],[w4,w19,w3,w2,w1,w53,w5],[w4,w19,w3,w2,w74,w0,w5],[w4,w19,w3,w2,w48,w0,w5],[w4,w19,w3,w2,w20,w0,w5,w13],[w4,w19,w41,w2,w1,w0,w5],[w4,w19,w14,w2,w1,w0,w5],[w4,w19,w32,w2,w1,w0,w11],[w4,w19,w2,w50,w1,w0,w5],[w4,w19,w2,w40,w1,w0,w5,w11],[w4,w19,w2,w9,w1,w0,w5,w11],[w4,w19,w2,w20,w0,w5,w11],[w4,w151,w3,w66,w2,w1,w0,w5],[w4,w151,w3,w2,w1,w53,w5],[w4,w151,w3,w2,w74,w0,w5],[w4,w65,w3,w32,w2,w1,w0,w5],[w4,w65,w3,w32,w2,w1,w0,w13],[w4,w65,w3,w2,w153,w0,w5,w13],[w4,w65,w2,w9,w1,w0,w5],[w4,w65,w2,w9,w1,w0,w5,w13],[w4,w65,w2,w1,w0,w11],[w4,w3,w241,w2,w9,w1,w0,w5],[w4,w3,w72,w2,w1,w0,w5],[w4,w3,w72,w2,w1,w0,w13],[w4,w3,w66,w2,w9,w1,w0,w5],[w4,w3,w66,w2,w1,w0,w5],[w4,w3,w66,w2,w1,w0,w13],[w4,w3,w66,w2,w1,w53,w5],[w4,w3,w66,w2,w74,w0,w5],[w4,w3,w214,w41,w2,w1,w0,w5],[w4,w3,w214,w2,w1,w0,w5],[w4,w3,w277,w2,w1,w0,w5],[w4,w3,w41,w2,w9,w1,w0,w5],[w4,w3,w41,w2,w1,w0,w5,w11],[w4,w3,w41,w2,w1,w0,w5,w255],[w4,w3,w41,w2,w1,w0,w5,w13],[w4,w3,w57,w14,w2,w1,w0,w5],[w4,w3,w57,w2,w9,w1,w0,w5],[w4,w3,w57,w2,w1,w0,w5],[w4,w3,w57,w2,w1,w0,w5,w99],[w4,w3,w57,w2,w1,w0,w5,w11],[w4,w3,w57,w2,w1,w0,w5,w13],[w4,w3,w57,w2,w1,w0,w11],[w4,w3,w152,w2,w1,w0,w5],[w4,w3,w152,w2,w1,w0,w5,w13],[w4,w3,w14,w32,w2,w1,w0,w5],[w4,w3,w14,w2,w9,w1,w0,w5],[w4,w3,w14,w2,w1,w0,w5],[w4,w3,w14,w2,w1,w0,w5,w11],[w4,w3,w14,w2,w1,w0,w5,w13],[w4,w3,w14,w2,w1,w0,w5,w55],[w4,w3,w92,w2,w1,w0,w5,w11],[w4,w3,w92,w9,w1,w0,w5],[w4,w3,w556,w2,w1,w0,w5],[w4,w3,w109,w2,w9,w1,w0,w5],[w4,w3,w109,w2,w1,w0,w11],[w4,w3,w362,w2,w1,w0,w5],[w4,w3,w561,w2,w1,w0,w5],[w4,w3,w244,w54,w2,w1,w0,w5],[w4,w3,w244,w2,w1,w0,w5],[w4,w3,w168,w2,w1,w0,w5],[w4,w3,w54,w2,w1,w0,w5,w11],[w4,w3,w54,w2,w1,w0,w5,w389],[w4,w3,w54,w2,w1,w0,w5,w13],[w4,w3,w282,w2,w9,w1,w0,w5],[w4,w3,w582,w2,w20,w0,w5],[w4,w3,w32,w81,w2,w1,w0,w5],[w4,w3,w32,w2,w61,w1,w0,w5],[w4,w3,w32,w2,w17,w1,w0,w5],[w4,w3,w32,w2,w40,w1,w0,w5],[w4,w3,w32,w2,w20,w0,w5],[w4,w3,w32,w17,w1,w0,w5],[w4,w3,w32,w50,w1,w0,w5,w13],[w4,w3,w32,w40,w1,w0,w5],[w4,w3,w32,w9,w1,w0,w5,w13],[w4,w3,w171,w2,w61,w1,w0,w5],[w4,w3,w83,w9,w1,w0,w5],[w4,w3,w83,w9,w1,w0,w5,w11],[w4,w3,w81,w2,w1,w0,w5],[w4,w3,w81,w2,w1,w0,w11],[w4,w3,w2,w61,w9,w1,w0,w5],[w4,w3,w2,w61,w1,w0,w5],[w4,w3,w2,w61,w1,w0,w11],[w4,w3,w2,w129,w1,w0,w5,w11],[w4,w3,w2,w51,w17,w1,w0,w5],[w4,w3,w2,w51,w9,w1,w0,w5],[w4,w3,w2,w51,w1,w0,w5],[w4,w3,w2,w51,w1,w0,w5,w93],[w4,w3,w2,w51,w1,w0,w5,w11],[w4,w3,w2,w51,w1,w0,w5,w13],[w4,w3,w2,w51,w1,w0,w13],[w4,w3,w2,w156,w1,w0,w5],[w4,w3,w2,w156,w1,w0,w5,w11],[w4,w3,w2,w17,w9,w1,w0,w5],[w4,w3,w2,w17,w1,w0,w5],[w4,w3,w2,w17,w1,w0,w5,w11],[w4,w3,w2,w17,w1,w0,w5,w13],[w4,w3,w2,w17,w1,w0,w5,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1084) (nx := stop_x_6) (decHints stop_P 4668 [0xf144df693df2191f,0x21b334df7534df81,0x3df210e24df824df,0xf212027634df22f7,0xf0227734df22b73d,0x4df2031412dfb25d,0x34df258f0e62dfd3,0x244df1349f223dfe,0x11e65df81f2044df,0x24dfb53df344df32,0x2202202234dfd2fe,0x51b1b547741391f1,0xd3f2a53df0e21001,0x44df070e1b2281f,0x81f22112201e24df,0x4df731df731dfd2f,0xdf731df2ac1df2b3,0xdfcf2df11e210731,0x10e2022ac1df2c34,0x82b8b8b2b1a1c5df,0xf2a53df102183b3b,0xb3df5bf344df144d,0x1e3b3e21e3b1e8b4,0xf244df4b3df1e202,0x21e3b1e8b144dfca,0xb1e23e3b1e8b04fe,0xdf122123e16e23e3,0x4d3df1154df11083,0x11b17711354df711,0xd73df3271b23211b,0xfdc3df1e1444df22,0x1df7744dfdafe44d,0xf3d0df1b7141df14,0xf2644df3e11b3d0d,0xe123b21b28b27216,0xf1b7141df141df79,0xdfbc71b3d0df3d0d,0x102201b3d0df73d0,0x48fb35df00e12121,0x126e151b1b547740,0x4df11e21c53df122,0x11b171715b3df125,0x2b44df20e120e11b,0x21b722771b1b2df2,0x12dfc35df12111b2,0xdf11e21e11b1b770,0xf22c44df2111b6b3,0xb221b722771bdf2d,0xdf054dfec3df1e21,0x21e1b1e7844dfe02,0x1e21e1b1e7de2112,0x3df2105e20e71b77,0x22102207454df218,0x1b1b547741391f11,0xb1b22d53df210015,0x2201e1022071b221,0x361e1536b3430b30,0xb30b6b0b3554df11,0x12210202f200cb36,0x5ebeb540b0b40220,0x2f02fcbcb02f1001,0x54df02fcbcbebcb0,0xf754dfebeb5a1df6,0x1df571dfebeb2b2d,0xc64df1e10ebeb57,0x48e1010111e01001,0x64df10132231e51e,0xe100e11e01010d,0xf1964df151514141,0x4df050504040ad3d,0xe1011453b2df036,0xdf0160601133f33f,0xdf5b0df4133f15b0,0x64df533f33f545b0,0x7f1dfbc1df464df0,0xdf41e1066033f33f,0x33f33f545b0df5b0,0xdf75f264df954df5,0x60506040603e1d54,0x3ffd44e133f3e160,0xdf45b0df4533f43,0x1e10033f533f55b,0xdf1e51e40504111e,0x1dfcc1dfa64df664,0xf1e51e4113e0458f,0x54df07f864dfa54d,0x4e45444e0504fe0e,0x30374df1474df1e5,0x1e011f64df3274df,0x51e40540110100e1,0x4df0d4df3230142e,0x1df274df3374df47,0x43431e01e11e03dc,0x5e09e19e03e15353,0x31e01e11e00e4544,0x1e11e01e15353434,0xe135533443451e0,0x1e12e0300213112,0x13e01e11e51e41e,0x3111e52e451e03e1,0xdfda0dfb0fb0f221,0x1474df60601e1da0,0x74df0311da0df10b,0xa0dfda0dfef2df02,0xdf5da0df50b40b4d,0x674df0e030022da0,0x1274df10374df4e0,0x52e45300504824df,0xe51e41e01e11e01e,0x5445e0be1be03e11,0x51e41e01e11e00e4,0x451e03e13e01e11e,0xe41e01e11e01e52e,0x5e09e19e03e11e51,0x41e01e11e00e4544,0xe01e11e01e11e51e,0xe45e01e11e52e451,0x4404fe000fe11e51,0x1e51e45e01e10e45,0x1e11e52e457e05e1,0xa1ca0a674df0a66a,0xcf09e10119aeca2b,0x961c62b0ccfccf6c,0xc990902b02b06ec6,0xe19561df2b561df1,0x82ba6da0220a22a1,0xa60ea1e100e18aec,0x1caec1ca0674df06,0x1e10220a9ecaa2b,0xf1d0df540b0b4022,0x2df774df6e151d0d,0xf4b2df874df1e192,0xdf661df1d0df1d0d,0xe121d0df1d0df661,0x51e4100112211e02,0xe0b74df10e01101e,0x50e05cd3df974df0,0x218b4df202010024,0x200a24df19b4df1,0x60114b30a4b3220,0x114b22300223230e,0x4b224b3b4b8b4b22,0x233b3b020204b2,0x4b0e2025243b3b,0x540b0b40220134b1,0x24b24b2011053b4b,0xdf020384df23b3b2,0x2323110003df0484,0x9110e021e00e23,0x112211e0920b2992,0x1599540b0b4100,0xf02afbf990900201,0x2121184dfa65df39,0x445df31f45df10cf,0xc284f20ac2020aa3,0x11342f11e0203008,0xf0a0053534343100,0xe0208c045003384d,0x40b0b41001138c11,0xdf29908c01105995,0x6774df884df06bb4,0xb4c4df16c4df1021,0xe4df1315df60e02a,0xdf16644df584df72,0xf47bcdab0b17b415,0xe4df10615df1dd3d,0x47b02027be4df1e,0x2021f74dfd75df26,0x25df220023da05df,0x5f0b30c25df00275,0xfa784df023725df1,0x5df002ac1dfc735d,0x23545dfc6f0b3005,0xb0270fa55df661f0,0x7b6617b715df17b7,0x84df7b7b0b0c0b7b,0xcd37736b7bb3f7b0,0xdf667bcd67bcd67b,0xfb3f7b7bdd3df584,0x915dfacacb3f7bb3,0xc0bf65df0bacaaac,0xc1d2ac1d33ace6fa,0x2e01ee6f00ac1d2a,0xae082f01fe0a15df,0x4df61e51e40e082f,0xe54e4544ed3df688,0x4b0204b24b9b5df1,0x22cb0e2984df3b3b,0xb3b611df0205b2df,0x2283b27b222b8b23,0x20201a102101e23b,0x5dfa020202021aa0,0x4a5dfa20ebf02c3a,0x94df033aebf5a5df,0xf0df82b0b0b2b024,0xf22c84df088f0df8,0x642dfe84df00e64d,0xf38f0df8f0df0b0b,0xfd84df30e3dfc84d,0xa08f0df8f0df8b1d,0x22dba30307b5df3,0x894df0b3303694df,0x4df33836b32b0b33,0xffa5dfa6b0b322f8,0x4f028c20a84f1d5d,0xb0bd8fa94df33a08,0xf20337f0df7f0df0,0xdf82b0b0b2b0303d,0xdf022087f0df7f0,0xf4e08b5df7f0df7f,0xb0b2b09b8f1e0b8,0xb5df99322389982b,0xdf3b3ba0204b24b9,0x200b0df2230e2f84,0x22b8b23b3b303df0,0x5df223b2283b20b2,0xdf1e3df2c8f5e0ab,0x21e09b24df22094,0xe092280b222b992,0x40110100104b0e12,0x2022054b3b540b0b,0xb2e3df266224b24b,0x206001dac23ac1e3,0xe10e606011606036,0xc94dfc5f0d94df03,0xdf82b7b7b2b9b2df,0x6e0df1186e0df6e0,0xff61dff61df6e0df,0xe13e0116e0df6e0d,0x89981e2b09110100,0x1199c5f4b4be94df,0xab2df4b3e1606066,0xf4b0d0d403df04b0,0xd4b7b2b7b2bc81d,0xd6060661e10d84b8,0xbb2df4b4b14b1e10,0xf4b0d0d403df04b0,0xd4b7b2b7b2bb81d,0xdf4b2e02110d84b8,0x1e09c24df14b13e3,0x98981e2b994b04b,0xbb00ad70fb55df20,0xdf61f0bb3645df20,0x9e8f1e0e8f4e08b5,0x4b389982b0b0b2b0,0x7b17ab10b0b9934b,0x6b7b6d7b666d7b6d,0x6d60b0b67bab3773,0x21021ab0cabab7b,0x2ac212033022020e,0x38b8b31730220200,0x30b30b38b38b3113,0xe367ba7ba336b36b,0x6e0eb5df6b0b38b0,0x709d42df1e0d42df,0x22ba4df899872b2b,0x20db00e2099bf1df,0x2df2b4df02e2db1e,0x73b4df7da4df4043,0xe25e3df51b1b5447,0x220070e1b5e3df1,0x1e21e51e45e0222e,0x1e02204520052200,0x1e51e41e0225e022,0xe0eb5df450e051e2,0x51e405f8f1e0f8f4,0x45d5f221b4df1e,0x1e21e51e405fe02,0x5e20e454425e053e,0xe21e51e405fe0200,0xe20e45444e053e01,0xe11b3e1202022115,0xb1b81e7221b1b772,0xe11e01171b022081,0x72b2b7090e190100,0x99f7f226b4df8998,0xb30391f03e12020,0x38b4df1e1536b343,0x1d202036b30b6b0b,0xb0b4039c01221cb,0x1eeb10015ebeb54,0x6006060061e060e,0xe0cf4df90e023c06,0x8c996e3df66962b3,0xb05df273f06793df,0xdf505dfdc705df3d,0x1e060e01ab4df074,0x50e03c3c06006006,0xb4df55443e0a15df,0xa5df893df1d456b,0x335dffc835df249f,0xb4df174df135df9c,0xdf11a5df993dfa1e,0xbc45dfc6f0b31155,0xb21cb4df03745df6,0xf21bd55df7365df4,0x65df4b2c74df274d,0xdf874df1be55df74,0xf075df064df11974,0xdf175df364df2a5d,0xdf464df1e24df374,0x4dfe24dfd74df275,0x85df964dfdb4df66,0xcb4df603df474df7,0x603dfe74dfa64df0,0xebf6493df8cdb4df,0x217e3df3074df03,0x220218c4df00121,0x1f24df18e3df0121,0xd0df1e1c54df100e,0xfed0df0b0bed0dfe,0xed0dfed0df33ed0d,0x70b102106a5dfdb2,0xdf0fc4df11b1e4df,0x393df1dbc4df4dc4,0x9c435dffc935df13,0x24b202c2df3174df,0x1121b165df7565df,0xdf03c2dfbc4df102,0x110e07a5df00703,0xe0475df50e0b54df,0x54df202453355443,0xf1fe3df854df1215,0x91101010011034d,0x9918fdd4df992b2b,0x2f4df02db2383df2,0xdb202170b26f3df7,0x1db65f1245f4df22,0x321dbf81df8f4df0,0xaf4df4b1db25f05c,0x3222f3df5e4df62b,0xdb2063dfa483df8c,0x38e4df3dc05dffaf,0x61df415df01dbad1,0xb1db0bb70bbf3df9,0x9f163df224715df4,0x231b44dfb15df17,0x923df4c15df0089f,0x225df01155df1202,0xf1355df134f15df0,0x31c44df025df325d,0xf583dfdb5df9b3df,0x5df21015d3dfd65d,0xdf22dba30301fca3,0x35df0b330e033d35,0xb0e30e4df36b33e,0xd3df263dfa051f6b,0x20db020134555df1,0x5df1e21b2722dbdb,0x665df73e4df63f75,0xdf1e2724df1b1b77,0x3df00e2070e1b624,0x5df022e53df22028,0x5df74e4df4088f85,0xf3df51b1b5447776,0xe2071b0f3df2e20,0xdf022f53df2200b0,0x44770c70b400b955,0x71b0b1e20b51b1b5,0xb1c0b00b0fb0bfb0,0x55df04b0e0bdb1cd,0x40b0b0c0b0b400ba,0x2e4df0b0b50b5d54,0xdf4683df8b5d3e0b,0xdb025f0454dfa04,0xddb25f25fdbdb25f,0x75df4b4b25fdbdb5,0xc75df7b7e4df64fb,0x2f3df5d5d091df7b,0x3df226e4df25f6cb,0xf3733dfa331e5d7d,0x5df0b33285dfa12d,0x118e4df0e36b3358,0xb4e326b0b9b1df33,0x3371b2331b0e2331,0x10e36b333d3df300,0x3154df814df6b0b1,0xe18b1a323254df23,0x4df3116b716d3df0,0x76b0b73354df71c1,0x21e0223e0202113,0x255001e21e51e44e,0xe44e021e02200452,0x2452244001e21e51,0xf040b301155df120,0xf0455df20221fe4d,0xa23df20f4df4d15d,0xb04df748bc73df8b,0xf101220e177734df,0x31df531df3e1cc3d,0x2cf531df531df225,0x2e11b9e1de24e122,0x71b771e21e1b1e72,0x762df0020105e20e,0xdf00e20363df21e0,0xdf1e201010e20343,0xc73f4df401106f3,0xdf002151b1b54477,0x25c2df221b1b16f3,0x2443df2463df271b,0x4f4df00134df2002,0x5c2df1b1b24b0df7,0x20e02010e0bb71b2,0x1e51e40110225e02,0x2e0202450e051221,0xe02452005220022,0x51e41e022555e022,0xe024521e051e21e,0x51e41e022445e022,0x5cdb450e051e21e,0x7f4dfa2314df0dba,0x10110301310dba3,0x3430b3122136f4df,0xdb65f6b0b33536b,0x5f65fdb1db0165f1,0x10165fdbdb5ddb6,0xd5d540b0b4122166,0x10d6f1e5d300355,0xb6100bb1652df05c,0x4df2cb5e4df5c014,0x24b803df0302026f,0x4df2cb6e4df5c04b,0xf81e1df2b5c0327f,0xdf414df5c0200e1d,0xf8d3df22834dfce4,0x3df1b5df5c229f4d,0xf0bb069f10e30ad3,0xe0aec1df313214c,0x1369f3142f11e023,0x451e053534343100,0x21d3df314b201002,0x563df8a5df001020,0xf0df11c33dfaa5df,0xb0fb0f22333f0df3,0xf0d3df3f0df3f0df,0x3f0df3f0df002d3d,0xe02ca5df0e0ba5df,0xdf005df003142f11,0x1001e51e410018f3,0x20100202451e00e,0x2113f62df185df,0x4df0bb973df2d5df,0xdf13229f1852dfab,0xfbf0b5dffc1df305,0x332084f022b5df20,0x133dcdc0b0b73fdc,0x5dcdc540b0b4122,0x38e4df4b2dcdc011,0xe4df614df020169f,0x4b21120022934dfd,0x2061fc1df12934df,0xe062a3df0200a3df,0x3df0550011060061,0x3e020e0245053ca9,0x1e21e51e40113e02,0x2234b24b20214505,0x363b1120204b2626,0x3b002664b64b64b2,0x1201002202822b3b,0x1e0622121020e010,0x8c993e05695460b4,0xe4b8c204b04b204b,0xb40220330d0d330,0xd0d011050d4b540b,0x5df261fdba0bbdb0,0x310dba3215dfa481,0xf01010e3adba1301,0x30c0b3301103115d,0xad6b0b33536b3443,0xddbad1db01ad10db,0xdf315df660101dba,0xc0b515df40110bf3,0x55d5d544961df0b0,0xdf0bb14b1e5d3003,0xf030202115df2bb4,0x5df2cb0bb24b903d,0xbb20903df03221,0x615df0a34dfee4df,0xe0972df0e0210a12,0xab7bcdab67babab1,0xb71ab17b7b6e22df,0xa0f6b0cab0b0b1ea,0xab0b0b0c37736bab,0xc2df21ab0ca0fa0f,0x272df030bf00e208,0xf13a3a63863dfa03,0xb3733b15df31555d,0x15df336b36b30b30,0xa3963dfa6b0b0e3c,0xb30bf12df33c65df,0x36b30b6b0b000e36,0xa63dfaf23df4d2df,0xb000e36b472df311,0xfb5df0e132dbf6b0,0x5a62df05500110e0,0xdf202229f45220e0,0xb1b01010e2020b63,0x77401102cf3df221,0x1b0df112051b1b54,0x3df271b1b0df0e20,0x2cf3df1b1b1122c6,0xf221b0df1b1b7711,0x20201e10171ba03d,0x54774221b1b777e1,0xb3e171b022051b1b,0x77221b1b77112111,0x206260171b221b1b,0xe65df13cf00e360,0x12020110d1df3032,0x30b333cf3091f03e,0xb30b6b0b11536b34,0x272df301e120e136,0x1122d63df0c5df,0x72df335e0df5e0df,0x5e0df5e0df372df1,0x115e0df5e0df0b0b,0xe12020b22df684df,0xc2dfd25df3091f05,0xdf2d0df540b0b49,0x2d0df2d0df4e152d,0xf2d0df861df861df,0x3dfeb4df1e122d0d,0x7ff25df1322cf12c,0x6f784df39f1c5dfc,0x33212149f9c20202,0x40b0b4339c9c0b0b,0xf29c9c100159c9c5,0x12113df125df3d2d,0x113df2103cf31021,0xc7f1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:=[[w4,w3,w2,w596,w1,w0,w5],[w4,w3,w2,w118,w9,w1,w0,w5],[w4,w3,w2,w118,w1,w0,w13],[w4,w3,w2,w247,w1,w0,w5],[w4,w3,w2,w601,w1,w0,w5],[w4,w3,w2,w190,w1,w0,w5,w11],[w4,w3,w2,w23,w50,w1,w0,w5],[w4,w3,w2,w23,w40,w1,w0,w5],[w4,w3,w2,w23,w9,w1,w0,w5],[w4,w3,w2,w23,w9,w1,w0,w11],[w4,w3,w2,w23,w9,w1,w0,w13],[w4,w3,w2,w23,w9,w1,w0,w55],[w4,w3,w2,w23,w1,w0,w5],[w4,w3,w2,w23,w1,w0,w5,w11],[w4,w3,w2,w23,w1,w0,w5,w13],[w4,w3,w2,w23,w1,w0,w5,w55],[w4,w3,w2,w23,w1,w0,w11],[w4,w3,w2,w23,w1,w0,w13],[w4,w3,w2,w23,w1,w0,w55],[w4,w3,w2,w218,w9,w1,w0,w5],[w4,w3,w2,w218,w1,w0,w5],[w4,w3,w2,w219,w9,w1,w0,w5],[w4,w3,w2,w219,w1,w0,w5],[w4,w3,w2,w374,w9,w1,w0,w5],[w4,w3,w2,w374,w1,w0,w5],[w4,w3,w2,w50,w9,w1,w0,w5],[w4,w3,w2,w50,w1,w0,w5],[w4,w3,w2,w50,w1,w0,w5,w11],[w4,w3,w2,w50,w1,w0,w5,w13],[w4,w3,w2,w50,w1,w0,w13],[w4,w3,w2,w608,w1,w0,w5],[w4,w3,w2,w40,w9,w1,w0,w5],[w4,w3,w2,w40,w1,w0,w5],[w4,w3,w2,w40,w1,w0,w5,w11],[w4,w3,w2,w40,w1,w0,w5,w13],[w4,w3,w2,w40,w1,w0,w11],[w4,w3,w2,w40,w20,w0,w5],[w4,w3,w2,w609,w1,w0,w5],[w4,w3,w2,w9,w375,w1,w0,w5],[w4,w3,w2,w9,w249,w1,w0],[w4,w3,w2,w9,w249,w1,w0,w5],[w4,w3,w2,w9,w610,w1,w0,w5],[w4,w3,w2,w9,w1,w0,w5,w227],[w4,w3,w2,w9,w1,w0,w5,w130],[w4,w3,w2,w9,w1,w0,w5,w93],[w4,w3,w2,w9,w1,w0,w5,w102],[w4,w3,w2,w9,w1,w0,w5,w99],[w4,w3,w2,w9,w1,w0,w5,w254],[w4,w3,w2,w9,w1,w0,w5,w192],[w4,w3,w2,w9,w1,w0,w5,w387],[w4,w3,w2,w9,w1,w0,w5,w68],[w4,w3,w2,w9,w1,w0,w5,w55],[w4,w3,w2,w9,w1,w0,w227],[w4,w3,w2,w9,w1,w0,w68],[w4,w3,w2,w9,w1,w0,w11,w13],[w4,w3,w2,w9,w1,w53,w5],[w4,w3,w2,w9,w1,w30,w5],[w4,w3,w2,w9,w74,w0,w5],[w4,w3,w2,w9,w48,w0,w5],[w4,w3,w2,w9,w67,w0,w5],[w4,w3,w2,w9,w20,w0,w5],[w4,w3,w2,w375,w1,w0,w5],[w4,w3,w2,w250,w1,w0,w5],[w4,w3,w2,w251,w1,w0,w5],[w4,w3,w2,w1,w0,w68],[w4,w3,w2,w1,w636,w5],[w4,w3,w2,w1,w637,w5],[w4,w3,w2,w1,w53,w381,w5],[w4,w3,w2,w1,w647,w5],[w4,w3,w2,w1,w30,w5,w68],[w4,w3,w2,w1,w30,w5,w11],[w4,w3,w2,w1,w30,w5,w13],[w4,w3,w2,w1,w30,w5,w193],[w4,w3,w2,w1,w30,w68],[w4,w3,w2,w1,w46,w5],[w4,w3,w2,w611,w0,w5],[w4,w3,w2,w612,w0,w5],[w4,w3,w2,w74,w53,w5],[w4,w3,w2,w84,w0,w5],[w4,w3,w2,w48,w0,w5,w11],[w4,w3,w2,w48,w0,w5,w13],[w4,w3,w2,w629,w0,w5],[w4,w3,w2,w67,w0,w5,w68],[w4,w3,w2,w67,w0,w5,w11],[w4,w3,w2,w67,w0,w5,w13],[w4,w3,w2,w67,w0,w68],[w4,w3,w2,w67,w30,w5],[w4,w3,w2,w112,w0,w5],[w4,w3,w2,w20,w0,w5,w11],[w4,w3,w2,w20,w0,w5,w13],[w4,w3,w2,w20,w0,w11],[w4,w3,w2,w153,w0,w5],[w4,w3,w2,w153,w0,w5,w13],[w4,w3,w2,w53,w652,w5],[w4,w3,w2,w30,w226,w5],[w4,w3,w129,w9,w1,w0,w5],[w4,w3,w17,w9,w1,w0,w5],[w4,w3,w9,w1,w30,w5],[w4,w41,w2,w9,w1,w0,w5],[w4,w14,w2,w9,w1,w0,w5],[w272,w3,w171,w2,w1,w0,w5],[w272,w3,w2,w61,w1,w0,w5],[w211,w151,w3,w2,w1,w0,w5],[w211,w3,w66,w2,w1,w0,w5],[w211,w3,w2,w1,w53,w5],[w211,w3,w2,w74,w0,w5],[w91,w3,w2,w51,w1,w0,w5],[w52,w26,w3,w2,w1,w0,w5],[w52,w3,w14,w2,w1,w0,w5],[w28,w3,w12,w2,w1,w0,w5,w13],[w28,w12,w2,w9,w1,w0,w5],[w42,w3,w12,w2,w1,w0,w5],[w65,w12,w2,w1,w0,w5],[w3,w66,w12,w2,w1,w0,w5],[w3,w66,w366,w2,w1,w0,w5],[w3,w57,w12,w2,w1,w0,w5],[w3,w57,w216,w2,w1,w0,w5],[w3,w14,w12,w2,w1,w0,w5],[w3,w14,w188,w2,w1,w0,w5],[w3,w92,w2,w1,w0,w5,w102],[w3,w109,w2,w129,w1,w0,w5],[w3,w109,w2,w1,w0,w5,w102],[w3,w101,w2,w1,w0,w5],[w3,w564,w2,w1,w0,w5],[w3,w155,w2,w1,w0,w68],[w3,w155,w2,w1,w30,w5],[w3,w155,w2,w67,w0,w5],[w3,w87,w2,w1,w0,w5],[w3,w281,w2,w1,w0,w5],[w3,w365,w2,w1,w0,w5],[w3,w170,w2,w40,w1,w0,w5],[w3,w170,w2,w20,w0,w5],[w3,w128,w2,w1,w0,w5],[w3,w12,w32,w2,w50,w1,w0,w5],[w3,w12,w32,w2,w9,w1,w0,w5],[w3,w12,w32,w2,w1,w0,w13],[w3,w12,w171,w2,w1,w0,w5],[w3,w12,w83,w2,w1,w0,w5],[w3,w12,w2,w61,w1,w0,w5],[w3,w12,w2,w51,w1,w0,w5],[w3,w12,w2,w17,w1,w0,w5],[w3,w12,w2,w23,w9,w1,w0,w5],[w3,w12,w2,w23,w1,w0,w5],[w3,w12,w2,w50,w1,w0,w5],[w3,w12,w2,w40,w1,w0,w5],[w3,w12,w2,w9,w1,w0,w5,w11],[w3,w12,w2,w9,w1,w0,w5,w13],[w3,w12,w2,w9,w1,w0,w5,w55],[w3,w12,w2,w1,w0,w68],[w3,w12,w2,w1,w53,w5],[w3,w12,w2,w1,w30,w5],[w3,w12,w2,w74,w0,w5],[w3,w12,w2,w67,w0,w5],[w3,w12,w2,w20,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1084) (nx := stop_x_6) (decHints stop_P 3598 [0x40b0b4095e11e011,0x34b24b2991e25995,0xe4df8d3df4b0e022,0x20b299002009002a,0xb3b314b120204b29,0xdf220200e2fd4df3,0x53b4b540b0b4bc2,0x1d3b28b23b3b011,0x4300900b3021212e,0x991001599540b0b,0x79f1303a020213df,0xdf383f2389f03133,0x4df383f2313dfbb3,0x34dfcb3df383f2b3,0x200cfa3ed2313dfb,0x1010379f01013a20,0x33536b3430b3389f,0xf0bf30faf3316b0b,0xdfaa273df2c5df71,0xd0df3131bb3dfcb4,0x3df83f1133cd0dfc,0xdfcd0dfb0fb0fb0,0xfcd0df912dfeafcd,0xaa373df3c5dfcd0d,0x31df00234df83f00,0x2dfc12df33631df6,0xc5df631df631dfe1,0x3dfdb4dfaa473df4,0x31dfc34df234dfcb,0x413dfb03df331df3,0xdf331df44f1bf43f,0x14e05c5df010331,0x131e51e400101001,0xf9e120201e104531,0x540b0b4dd0dfdd0d,0xf30035dd0dfdd0df,0x16e0a00dd0dfdd0d,0x5a954a0b41010010,0x6c5df0100993223,0x51e400101033556e,0xdf3179f34531131e,0xdf0d34dffe4df714,0xdf12155df289f4d2,0x4df552e07c5df412,0xd2df00500e34df0f,0xe051f4558f455df4,0x2231e51e41010556,0xc7e120201e101453,0xcccc540b0b433ccc,0xf814df1cccc30035,0x9f513df225df5d2d,0x89f348f02155df27,0x3df1e1eb3df2e130,0x11814df11ea0dfeb,0xf325dfea0dfea0df,0xfea0dfb0fb0f613d,0xdf012df355dfea0d,0x67b67b11ea0dfea0,0xd0df6d0dfabab7e1,0xd0df6b70b0bab336,0xd0df37736b6d0df6,0x100e11e0116d0df6,0x99540b0b4091103e,0x62df0e0a09932235,0x1e0052df4e061f07,0xb2b34b4b309052df,0x224b39989982b0b0,0x200972df034b4b3,0x402df22f35df0f9f,0xdf2045df020bb223,0x2145df29fbb22d45,0x5df2245df1203020,0x12345df2cfbb22e4,0x22f45df2445df312,0xf322055df2545df3,0xdf159f322bb2645d,0xdfe5f22745df06d2,0x283f29f2cf322155,0x902b2f9f6e0f9f3,0xdf1e0152df00f9f0,0xf899872b2b709152,0x1e01199f9f22f35d,0x51159f1150100e1,0x55df1e51e46d2df0,0xf0e10e0145e5f222,0x9f1e009f4e08c5d,0xdf1e51e47d2df005,0xe010114524f22b45,0x85df514101001e16,0x5df0505040400e17,0xdf1e51e48d2df017,0x702df6afd55dfc45,0x1e07bf4e09c5df45,0xb220b1e51e4057bf,0xd41df2e0d41df450,0x8bf0e0d41df1e0fb,0xb1e51e4058bf1e0,0x11e01144540b4b4b,0x1e4054011410100e,0x50b7af365df0b1e5,0xb3df0e167b67b114,0xdfabab1e1fb3df1f,0xb70b0babad0dfad0,0x7736bad0dfad0df6,0xa6e0aad0dfad0df3,0x540ba4a2e0a00a0a,0x204b51f99322359a,0x4b30e4df0d0d3320,0xb4dc2df4b604b03,0x4b1004b50d4b540b,0xd4b191df4b0d0d01,0xf4b5c14b163e0ad0,0xb0b431e0930004d,0xde03e1994e059954,0x5e20e45449e0de1,0x1e21e51e405fe020,0x3e15e20e45449e0,0xe20e45449e0de1de,0xe5aaf55202093b5,0x45bc0e5050551b1b,0x11b221baaf5bc4bc,0xe45449e0de1de03e,0x17e011355334430,0x1e15e56e455e07e1,0xf16060d22df884df,0x1e4f19f0df11785d,0x5dfa14df1a14df2e,0xdf0d55df0ec2dfe5,0x40e9f0df865dfc03,0xf55df9f0df49f0df,0x1ed1df5e4f5ad1df,0xf0175df4e0ac5df1,0x1d55df1104dfe55d,0x9d2df1e0504334df,0xf001e52e459d2df0,0xf5375df60609595c,0x9f1e4f1204dff55d,0xd4fd4fdfd0e5050b,0x3e155a5f5a5f0e5f,0x49e0de100e100fe0,0xcc5df001e54e454,0x51e40e0475df05fe,0xa1df165df1e4df1e,0x1e54e45449e023f6,0xe21e51e405fe0200,0x3e15e20e45449e01,0x20e45449e0de1de0,0x1e51e405fe02005e,0x15e20e45449e01e2,0x7b60b60c67b67b3e,0xb0c00fe13a6367b6,0x51df251df6b0c0b0,0xc3ab1df265df36b2,0xb30b251df0c0c0b0,0x8b4b8b36b6b330b0,0xb04b0fb4b4b00e4b,0xb4b0b2e4df0d0d4,0x3df04b00d2df4b0e,0xf4b0d971df0d0dd0,0x54b50d4b0b40b4b0,0xe04b0e08b4b4b0d,0xdf4b552df2e0fb4b,0x34df4b4bbe4df604,0x53e4540b00b1e054,0x9e0de1de03e1001e,0x11355334430e4544,0x5e56e455e05e17e0,0xb1e1ca0df60601e1,0xf01d2df465df0b10,0xfca0dfe03df0365d,0xb40b4b0fb0fca0d,0xca0df5ca0dfca0df,0x4e0dc5df11ca0df5,0x365df1704df465df,0x50b00b1e05534df1,0xfe03e1001e52e4,0x11e54e45449e0de1,0x49e000fe100fe03e,0xec5df001e54e454,0x65df0b1e51e405fe,0xe45449e00b7a1df5,0xb6768b118b1a1e54,0xe1bc710c3df16767,0x77b15df31c14df32,0x3df77f15df2d2df,0x77abb0f77abbcbcf,0x11bc776bbc776c0b,0x4df76767b673df8b,0xdfbcbc634df171a0,0x77abbcbc0e373c15,0x4df3e177bc776b0b,0x6b0f6ab6a22df658,0xe16768b6511df66c,0xe1511df3e11c3df2,0xabb0fb0fabc14df2,0xdf6c511df511df6c,0xfa0fab013df77025,0x7ab6c511dfab511d,0x67b3e1bc776cb0f7,0xb67b67b60b60c67b,0xc0b0b0c00fe16760,0xb6c051df051df6c0,0x1df0c0c0b0c0b770,0xb770b0b770b0b05,0x4df76767b773df8b,0xdfbcbc734df171b0,0x7abbcbc70b0e7d15,0x93b9977bc776c0b7,0x771b1e91e545540e,0x71b1ebc1e545541b,0x45454545454541b7,0x5df991b771b1e50e,0xe91e5490e540e9fc,0xd6c2e545575df545,0xdf6c865df6cfd6cf,0x4545454545454e04,0x663e061efd1e50e,0x610111e01016006,0xacac873df0d5df99,0xf49f044df1eb4df1,0xfd90df13119c2c3d,0xdfd90df0b0bd90d,0xdf34d1df3b65dfd9,0x6003e1d90dfd90,0x116060506040606,0x54811df811df49e1,0xdf075df57d1df7cf,0x75dffd434f8af275,0xf4811df45811df45,0x6fb5f5375df5811d,0xd6f00902bd6f3e0d,0x52df0e01100d6f10,0x6fa75df992b2b096,0x4dfb33df3d5df990,0xf03118c0813df1ab,0x90dfc90df852df73,0xfc90dfc90df0b0bc,0x36d1df085df3f75d,0x13e211c90dfc90df,0x1e1b1e7112111b3e,0x1171b221b1b771e2,0xe7221b1b777e13e2,0x220071b1e21e1b1,0x1e21e51e46e022e,0x25e0222e02045220,0xe051e21e51e41e02,0xe51e405fe0200450,0x5e20e45449e01e21,0xe21e51e405fe0200,0xa115e20e45449e01,0x3e13c3df1aa2a20a,0xdaa095dfa0195df0,0xcec1c119aeca2ba6,0x621cf662620aeca1,0xb6022033a83df1e,0x6226096041df62b6,0xf60b6595df574df3,0xdf495df36636041d,0xe8c041df041dfbb1,0x8c28cd83dfc83df0,0xdfd95df332084f02,0xf0df6f0df0b0be52,0x92b0b0b2b0220336,0xf022396f0df6f0df,0xdfe93df6f0df6f0d,0x4df23bac5df8bdc5,0x14df2a5dfb74df67,0x101f21df1144df1d,0xdf03e1d64dfc64df,0xb2b02a5df1100f21,0x219938f1a5df992,0xd93df02f0022001,0xfb2b00ec5df2b1e,0x2018800cc5df90,0x2b02f007a5df0011,0x2fe121199a1e090,0xe3bab8b8bab00fe2,0xe23e05e23e3b1e21,0x82b8b8b2b0112e03,0x23b3b22122183b3b,0xe0224e03b3b0e2df,0x3b92b8b8b2b06bb1,0x1e2df23b3b3e293b,0xdf00a10b5df13b3b,0xf33dfaa0e20ea8a5,0x8aec82ba6da1221,0x21b5df2ec1c00aa0,0x1e03aa5dfb83dfa3,0xe0936b30b30b3022,0xd5df8cfbfaa6b0b1,0xf3e0df1c1c562df2,0x84f0e28c5baa3e0d,0xf82b6d6d2b122100,0x8c011a83e0df3e0d,0xdfaa3e0df3e0df8c,0xf3d5dfd83df8cc83,0xdf4f0df1c1c662d,0xb5c22608c84faa4f,0xdf4f0df3bfb6d6df,0xdf8c8ca22a3b4f0,0x1e606024f0df4f,0x60e01a3df1e0802b,0x2b88be2df62e01cf,0x60660200e600882b,0x24e08862b0e021e0,0x6260e2882b2b8800,0xdf20011e08864b00,0xa5df002822b88ce2,0xf95df0933dfa5ba3,0xb4c3dff52df4b5df,0xdf4e0df3b8b1c1c8,0xdfa25b5df2a3b4e0,0x1ca8b0e2a2c2c124,0xc1c8ba22aaeca3ba,0xb4e0df4e0df3b8b1,0xb4e0df1c3ba1e2a3,0xa22aa22a3b4e0df8,0xe2b3e90cfe006fe1,0x440cfe004fe11e91,0xcfe006fe15e20e45,0x4fe11e54e45440,0x2e01e54e45440cfe,0x1c2b00062df8b5df,0x1df9b5dfa1e82b1c,0xf862dfa3b5df0a8a,0xea1e8a1ca2b0962d,0xb5df080802b02b01,0x21e8a2b1ca3e8a0a,0x162dfcb5df1e00e,0xe293b3b92b8b8b2b,0x2b02b09e201e201,0x3b922022093b03b9,0x206fe15e293b2b3b,0xe21e3bab8b8babde,0x20ead7e15e23e3b1,0x34d0df4d0df112db,0x4d0df3bfb0b0bfb3,0x4d0df32233b4d0df,0xd1e18b03fe14d0df,0xec66b60b6ab6cd6c,0xf6bab0b0bab3a636,0x8b8b36b031df031d,0x31dfab031df0b6b3,0x36b6b330b0b30b0,0xb2b0262dfeb5df1e,0x1e203e23e82b1e8,0x8808802b02b09e2,0xe2df1005e23e8202,0x2207c5df00772df5,0x1992009333df20e0,0x220211912b3e10,0x2080902b02b0112,0x5df1009902092b02,0x992b2b0fb5df016c,0x2b02b0e020022022,0x90020200e1008090,0xabab1102e25e1219,0xb82b8b8b2b223b3b,0xf1a13b3b0e2083b3,0xaa2a20aa3e16c3d,0x6daa0c5dfa01c5df,0x1cec1c118aec82ba,0xdf0a5df1d39faeca,0xdf17c3df5c3df0d5,0x1d1d2244df2120a5,0x2e0df1c1caa21d20,0x82b6d6d2baa2e0df,0xf102182e0df2e0df,0xf28c3df2e0df2e0d,0xdf1a5dfa0cfa4c5d,0x2c5df016c5df18c3,0xc5df1010aa0a21ea,0xcaa8aec82ba6daa3,0xf1e0df1c1c3e0ec1,0x25b51f51faa1e0d,0xb5e2df7c5df1010e,0xdf1e0df82b6d6d2,0xe0df1e0dfa11a81e,0xf3e1ac3df1e1ad11,0x110ad20ead11ac3d,0x6d2baa0e0df0e0df,0x80e0df0e0df82b6d,0xf10e0df0e0dfa02a,0xf22c5dfc13dffb5d,0x4df12a5dfa026c5d,0x44dfa12123c5df34,0x11a24c5dfc13df3,0x2025e13b2e18b3e1,0x90902b02b09e201e,0xe293b2b3b3b92020,0xb0362df8c5df1e05,0x1e293b3b92b8b8b2,0x902b02b09e201e20,0x93b2b3b3b9202090,0x682f000fe10115e2,0x69682f62b082f82f,0x2b0682f682f682f,0x2df0ac5df090902b,0x1df2bfc5dfa0f96e,0x51df2b351df2b935,0xc5df1e09af95cf93,0x92b8b8b2b0462df9,0x9e201e201e293b3b,0xb9202090902b02b0,0xe10115e293b2b3b3,0xdfb90df6b90df0d,0xb90df6966d62b0b9,0x902b02b061c61c6,0x1df6d91c0dc5df09,0x2b6d2b9151df2b15,0x1cd111c9151df96d,0xd1e18b8e1bc3df2e,0xc66d6ab6cdcd6cdc,0xb6d6dab6a6a6ec66,0xa6c831df831df6ca,0xab831df6daba8b8b,0x8baaab8ba6c831df,0xa8b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4)))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1178 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w390,w4,w3,w2,w1,w0,w5],[w392,w4,w3,w2,w1,w0,w5],[w114,w15,w4,w3,w2,w1,w0,w5],[w114,w8,w4,w3,w2,w1,w0,w5],[w114,w6,w4,w3,w2,w1,w0,w5],[w114,w4,w19,w3,w2,w1,w0,w5],[w114,w4,w3,w2,w9,w1,w0,w5],[w393,w4,w3,w2,w1,w0,w5],[w39,w31,w4,w3,w2,w1,w0,w5],[w39,w8,w4,w3,w2,w1,w0,w5],[w39,w10,w4,w3,w2,w1,w0,w5],[w39,w10,w3,w2,w1,w0,w5],[w39,w7,w4,w3,w2,w1,w0,w5],[w39,w6,w4,w3,w2,w1,w0],[w39,w6,w4,w3,w2,w1,w0,w5],[w39,w6,w4,w2,w1,w0,w5],[w39,w22,w4,w3,w2,w1,w0,w5],[w39,w126,w3,w2,w1,w0,w5],[w39,w4,w19,w2,w1,w0,w5],[w39,w4,w3,w32,w2,w1,w0,w5],[w39,w4,w3,w171,w2,w1,w0,w5],[w39,w4,w3,w2,w61,w1,w0,w5],[w39,w4,w3,w2,w9,w1,w0,w5],[w39,w4,w3,w2,w1,w0,w11],[w39,w272,w3,w2,w1,w0,w5],[w39,w3,w12,w2,w1,w0,w5],[w34,w15,w4,w3,w2,w1,w0,w5],[w34,w8,w4,w3,w2,w1,w0],[w34,w8,w4,w3,w2,w1,w0,w5],[w34,w8,w4,w3,w1,w0,w5],[w34,w10,w3,w2,w1,w0,w5],[w34,w6,w4,w3,w2,w1,w0,w5],[w34,w71,w3,w2,w1,w0,w5],[w34,w4,w19,w3,w2,w1,w0,w5],[w34,w4,w151,w3,w2,w1,w0,w5],[w34,w4,w3,w66,w2,w1,w0,w5],[w34,w4,w3,w32,w1,w0,w5],[w34,w4,w3,w2,w9,w1,w0,w5],[w34,w4,w3,w2,w1,w0,w13],[w34,w4,w3,w2,w1,w53,w5],[w34,w4,w3,w2,w74,w0,w5],[w34,w211,w3,w2,w1,w0,w5],[w34,w3,w12,w2,w1,w0,w5],[w43,w4,w3,w2,w9,w1,w0,w5],[w43,w4,w3,w2,w1,w0,w5],[w196,w4,w3,w2,w9,w1,w0,w5],[w21,w8,w4,w3,w2,w1,w0,w5],[w21,w6,w4,w3,w2,w1,w0,w5],[w21,w4,w3,w2,w9,w1,w0,w5],[w21,w4,w3,w2,w1,w0,w5],[w230,w8,w4,w3,w2,w1,w0,w5],[w31,w15,w4,w3,w2,w1,w0,w5],[w31,w15,w4,w3,w1,w0,w5],[w31,w8,w4,w3,w2,w1,w0,w5],[w31,w6,w4,w3,w2,w1,w0,w5],[w31,w4,w28,w3,w1,w0,w5],[w31,w4,w19,w3,w2,w1,w0,w5],[w31,w4,w3,w2,w9,w1,w0,w5],[w31,w4,w3,w2,w1,w0,w5,w11],[w31,w4,w3,w2,w1,w0,w5,w13],[w69,w8,w4,w3,w2,w1,w0,w5],[w69,w4,w3,w2,w1,w0,w5],[w15,w8,w4,w3,w2,w1,w0,w5],[w15,w10,w4,w3,w2,w1,w0,w5],[w15,w10,w3,w2,w1,w0,w5],[w15,w7,w4,w3,w2,w1,w0,w5],[w15,w7,w4,w3,w1,w0,w5],[w15,w7,w4,w2,w1,w0,w5],[w15,w6,w4,w3,w2,w1,w0,w5],[w15,w22,w4,w3,w2,w1,w0,w5],[w15,w22,w4,w3,w1,w0,w5],[w15,w64,w4,w3,w2,w1,w0,w5],[w15,w64,w3,w2,w1,w0,w5],[w15,w117,w4,w3,w2,w1,w0,w5],[w15,w4,w28,w2,w1,w0,w5],[w15,w4,w3,w32,w2,w1,w0,w5],[w15,w4,w3,w2,w51,w1,w0,w5],[w15,w4,w3,w2,w9,w1,w0,w5],[w15,w4,w3,w2,w1,w0,w5,w93],[w15,w4,w3,w2,w1,w0,w5,w11],[w15,w4,w3,w2,w1,w0,w5,w13],[w15,w4,w3,w9,w1,w0,w5],[w15,w91,w3,w2,w1,w0,w5],[w15,w3,w12,w2,w1,w0,w5],[w116,w4,w3,w32,w2,w1,w0,w5],[w116,w4,w3,w2,w1,w0,w5],[w8,w10,w4,w3,w2,w1,w0,w5],[w8,w10,w3,w2,w1,w0,w5],[w8,w7,w4,w3,w2,w1,w0,w5],[w8,w6,w4,w3,w2,w1,w0],[w8,w6,w4,w3,w2,w1,w0,w5],[w8,w77,w4,w3,w2,w1,w0,w5],[w8,w22,w4,w3,w2,w1,w0,w5],[w8,w38,w4,w3,w2,w1,w0,w5],[w8,w38,w3,w2,w1,w0,w5],[w8,w117,w4,w3,w2,w1,w0,w5],[w8,w4,w28,w3,w2,w1,w0,w5],[w8,w4,w26,w3,w2,w1,w0,w5],[w8,w4,w19,w3,w2,w1,w0,w5],[w8,w4,w3,w14,w2,w1,w0,w5],[w8,w4,w3,w32,w2,w1,w0],[w8,w4,w3,w32,w2,w1,w0,w5],[w8,w4,w3,w2,w9,w1,w0,w5],[w8,w4,w3,w2,w1,w0,w5,w11],[w8,w4,w3,w2,w1,w0,w5,w13],[w8,w4,w3,w2,w1,w0,w11],[w8,w4,w3,w1,w0,w5,w13],[w8,w52,w3,w2,w1,w0,w5],[w8,w3,w12,w2,w1,w0,w5],[w24,w4,w3,w2,w1,w0,w5],[w24,w4,w3,w2,w1,w0,w5,w11],[w202,w6,w4,w3,w2,w1,w0,w5],[w10,w7,w3,w2,w1,w0,w5],[w10,w6,w4,w3,w2,w1,w0,w5],[w10,w6,w3,w2,w1,w0,w5],[w10,w4,w19,w3,w2,w1,w0,w5],[w10,w4,w3,w2,w9,w1,w0,w5],[w10,w4,w3,w2,w1,w0,w5,w11],[w10,w4,w3,w2,w1,w0,w5,w13],[w10,w28,w3,w2,w1,w0,w5],[w10,w19,w3,w2,w1,w0,w5],[w10,w3,w92,w2,w1,w0,w5],[w10,w3,w109,w2,w1,w0,w5],[w10,w3,w32,w2,w1,w0,w5],[w10,w3,w2,w129,w1,w0,w5],[w10,w3,w2,w9,w1,w0,w5],[w10,w3,w2,w1,w0,w5,w102],[w10,w3,w2,w1,w0,w5,w11],[w10,w3,w2,w1,w0,w5,w13],[w63,w4,w19,w3,w2,w1,w0,w5],[w63,w19,w3,w2,w1,w0,w5],[w63,w3,w2,w1,w0,w5],[w76,w28,w3,w2,w1,w0,w5],[w76,w3,w2,w1,w0,w5],[w103,w6,w4,w3,w2,w1,w0,w5],[w103,w4,w3,w2,w1,w0,w5],[w7,w6,w4,w3,w2,w1,w0,w5],[w7,w4,w28,w3,w1,w0,w5],[w7,w4,w19,w3,w2,w1,w0,w5],[w7,w4,w3,w57,w2,w1,w0,w5],[w7,w4,w3,w2,w9,w1,w0,w5],[w7,w4,w3,w2,w1,w0,w5,w99],[w7,w4,w3,w2,w1,w0,w5,w11],[w7,w4,w3,w2,w1,w0,w5,w13],[w7,w4,w2,w9,w1,w0,w5],[w7,w3,w12,w2,w1,w0,w5],[w104,w4,w19,w3,w2,w1,w0,w5],[w104,w4,w3,w2,w1,w0,w5],[w6,w77,w4,w3,w2,w1,w0,w5],[w6,w210,w4,w3,w2,w1,w0,w5],[w6,w22,w4,w3,w2,w1,w0,w5],[w6,w117,w4,w3,w2,w1,w0,w5],[w6,w4,w28,w3,w2,w1,w0,w5],[w6,w4,w42,w3,w2,w1,w0,w5],[w6,w4,w19,w3,w2,w1,w0],[w6,w4,w19,w3,w2,w1,w0,w5],[w6,w4,w3,w32,w2,w1,w0,w5],[w6,w4,w3,w2,w17,w1,w0,w5],[w6,w4,w3,w2,w9,w1,w0,w5],[w6,w4,w3,w2,w1,w0,w5,w11],[w6,w4,w3,w2,w1,w0,w5,w13],[w6,w4,w3,w2,w1,w0,w13],[w6,w4,w2,w1,w0,w5,w11],[w6,w3,w12,w2,w1,w0,w5],[w25,w4,w3,w2,w1,w0,w5],[w25,w4,w3,w2,w1,w0,w5,w13],[w49,w4,w28,w3,w2,w1,w0],[w49,w4,w28,w3,w2,w1,w0,w5],[w49,w4,w3,w2,w1,w0],[w49,w4,w3,w2,w1,w0,w5],[w471,w4,w3,w2,w1,w0,w5],[w132,w4,w3,w2,w1,w0,w5],[w475,w4,w3,w2,w1,w0,w5],[w208,w4,w3,w2,w1,w0,w5],[w133,w4,w3,w2,w1,w0,w5],[w235,w4,w3,w2,w1,w0,w5],[w77,w4,w3,w2,w9,w1,w0,w5],[w77,w4,w3,w2,w1,w0,w5,w11],[w77,w4,w3,w2,w1,w0,w5,w13],[w22,w4,w28,w3,w1,w0,w5],[w22,w4,w19,w3,w2,w1,w0,w5],[w22,w4,w3,w2,w9,w1,w0,w5],[w22,w4,w3,w2,w1,w0,w5,w11],[w22,w4,w3,w2,w1,w0,w5,w13],[w38,w3,w2,w1,w0,w5],[w64,w3,w2,w1,w0,w5],[w166,w4,w3,w2,w9,w1,w0,w5],[w117,w4,w19,w3,w2,w1,w0,w5],[w117,w4,w3,w2,w9,w1,w0,w5],[w71,w3,w2,w1,w0,w5],[w126,w3,w2,w1,w0,w5],[w4,w530,w3,w2,w1,w0,w5],[w4,w28,w3,w2,w9,w1,w0,w5],[w4,w28,w3,w2,w1,w0,w5,w68],[w4,w28,w3,w2,w1,w0,w5,w11],[w4,w28,w3,w2,w1,w0,w5,w13],[w4,w28,w3,w2,w1,w0,w68],[w4,w28,w3,w2,w1,w30,w5],[w4,w28,w3,w2,w67,w0,w5],[w4,w28,w3,w9,w1,w0,w5],[w4,w28,w2,w9,w1,w0,w5],[w4,w26,w3,w2,w1,w0,w5],[w4,w42,w3,w2,w1,w0,w5],[w4,w127,w3,w2,w1,w0,w5],[w4,w19,w3,w32,w2,w1,w0,w5],[w4,w19,w3,w2,w40,w1,w0,w5],[w4,w19,w3,w2,w9,w1,w0,w5],[w4,w19,w3,w2,w1,w0,w5,w11],[w4,w19,w3,w2,w1,w0,w5,w13],[w4,w19,w3,w2,w1,w0,w11],[w4,w19,w3,w2,w20,w0,w5],[w4,w19,w2,w1,w0,w5,w11],[w4,w151,w3,w2,w1,w0,w5],[w4,w539,w3,w2,w1,w0,w5],[w4,w65,w3,w2,w1,w0,w5],[w4,w65,w3,w2,w1,w0,w5,w13],[w4,w3,w241,w2,w1,w0,w5],[w4,w3,w66,w2,w1,w0,w5],[w4,w3,w41,w2,w1,w0,w5],[w4,w3,w57,w2,w1,w0,w5],[w4,w3,w14,w2,w1,w0,w5],[w4,w3,w92,w2,w1,w0,w5],[w4,w3,w109,w2,w1,w0,w5],[w4,w3,w54,w2,w1,w0,w5],[w4,w3,w282,w2,w1,w0,w5],[w4,w3,w32,w2,w50,w1,w0,w5],[w4,w3,w32,w2,w9,w1,w0,w5],[w4,w3,w32,w2,w1,w0,w5,w11],[w4,w3,w32,w2,w1,w0,w5,w13],[w4,w3,w32,w2,w1,w0,w13],[w4,w3,w32,w1,w0,w5,w13],[w4,w3,w171,w2,w1,w0,w5],[w4,w3,w588,w2,w1,w0,w5],[w4,w3,w83,w2,w1,w0,w5],[w4,w3,w83,w2,w1,w0,w5,w11],[w4,w3,w2,w589,w1,w0,w5],[w4,w3,w2,w61,w1,w0,w5],[w4,w3,w2,w129,w1,w0,w5],[w4,w3,w2,w51,w1,w0,w5],[w4,w3,w2,w17,w1,w0,w5],[w4,w3,w2,w118,w1,w0,w5],[w4,w3,w2,w190,w1,w0,w5],[w4,w3,w2,w604,w1,w0,w5],[w4,w3,w2,w23,w9,w1,w0,w5],[w4,w3,w2,w23,w1,w0,w5],[w4,w3,w2,w50,w1,w0,w5],[w4,w3,w2,w40,w1,w0,w5],[w4,w3,w2,w9,w1,w0,w5,w11],[w4,w3,w2,w9,w1,w0,w5,w13],[w4,w3,w2,w9,w1,w0,w5,w55],[w4,w3,w2,w1,w0,w5,w130],[w4,w3,w2,w1,w0,w5,w93],[w4,w3,w2,w1,w0,w5,w102],[w4,w3,w2,w1,w0,w5,w99],[w4,w3,w2,w1,w0,w5,w254],[w4,w3,w2,w1,w0,w5,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1178) (nx := stop_x_7) (decHints stop_P 17905 [0xf2e15b01e19b21e1,0xb0e140e170e1785d,0xe1de23e121150e11,0xb771e21e1b1e700f,0xb2e09b2e05e20e71,0xe5df44e0f45df005,0x9d5df51e0fb41e03,0x5fe0200200851e0,0x6e053e01e21e51e4,0x2df01105e20e4544,0xf100111e09b2df06,0x90402b2e010492d,0x7092f3e0207c0605,0x7ca22a899872b2b,0x7c1e0902b003c0e,0xa0e080fa0990092f,0x202050a04072e0a0,0x70275fa07fa1e020,0x2020e02008a1b81e,0x271b0020a22c21e0,0x2a212a1222da2a27,0xe200322a2a27272a,0x1b81e70a85f02201,0x21b2722cbcb22a8a,0xe2a27271ba1e2a1e,0x7272a2a212a14ca0,0xb220a00e2022a2a2,0xa2f03e21b2722dbd,0x8a1b81e7e3f7a70a,0xb45df10071ba1e2a,0x5d5dfeb5df5e010,0x2b00b5dffa5df1e,0x2bb6e0bbbb050904,0xe092f00bb1e0902b,0x899872b2b70992f1,0x1e19b01e199a22a,0x14e5df41e102e15b,0xe1ad5df51e1fb41e,0xe03e18d5df211851,0x5e20e45449e0de1d,0x2121552df4b2101,0xdf0db200229b220e,0x2523b2427b202d42,0x72214b6b1df124b2,0x2e21b4b3b1b74b8b,0x1e24b4b2bb1df24b,0xf223b3b66224b24b,0x3dfac2df21e3b21a,0x2613df0222c220d7,0x1b2427202533df03,0xdf227f2e2c0f2252,0x722117f8b1df14b1,0x1bfcf2237f1e1b1e,0x1b0e237f295f221b,0x1e19b21e12d617,0x2b17b1019a3df0e1,0x4b64b121121813b1,0x11e264b61b64b676,0x4b24b24b24b11212,0xb21e13b2e24b24b2,0x18e3dfc83df113b3,0xdf0e100e10c3df3e,0x3c0df0e12b0e1941,0xb64b121f1f1180e1,0x4b64b64b64b64b64,0xdf6e13c0df7e1622,0xb941df941dfab6a1,0xf3b3c0df3c0df3ba,0xdfa0f3bfcf227a1d,0x22ab3b3c0dfab3c0,0xdf004df13b223b8b,0xe100115c5c11234,0x141621df101214df,0xb224bc1f151190df,0x1df621df70e157f4,0xb190df190df1b762,0x7f0e177f229a1df1,0xe1190df1621df115,0x4df111e190df47f1,0x1c64df8e16a4df73,0x15a0df2e1e01df2e,0x21ca1df225a1df0e,0xa1dfecf2af8a1df1,0xf1b7e01dfe01df7e,0xdf3e11b5a0df5a0d,0x21b28b2721af2da1,0x1dfe01df79e123b,0x1b5a0df5a0df1b7e,0x1b5a0df75a0dfbc7,0x4c2117a4df834df1,0xd64df0e1c44df211,0x1b11b17171a64df1,0xfab1df9a1df13e21,0xe11e1b1e75b1df17,0x11e216a1df122120,0xb11b1717147f1f3f,0x95f220b1df221e11,0xf221b221b722771b,0x12212219a4df934d,0x7f35e21212121212,0x1b1b37373fa1df36,0x1b1e7de20e11b1b3,0x15e20e71b771e21e,0xe021215f4df4b210,0x4df0db200229b220,0x22523b2427b2023e,0xb72214b9b1df124b,0x3b1b774b4b4af8b4,0xe24b224b2e21b4b,0x3b2da1df223b3b66,0x1d05df3e19b2111e,0x1b0e170e170e100e,0x7e1de23e121180e1,0x1e21e1b1e726e11b,0x15b6e15e20e71b77,0xe11b9e1de23e12be,0x1b771e21e1b1e722,0x2280f2205e20e7,0xdf0485df875df232,0xe2521b2427202975,0xdf13af13e27a1df0,0xe20b1df221b1b9a1,0x7f1e237f1e1b1e70,0x11cf5df21171b3,0xe1785df185df0e1,0x511b14171e1185df,0x21e11b3e11e21121,0x1b771e21e1b1e711,0x1df5df21171b221b,0x1185df5e1d05df21,0x1b11b171710185df,0xb3e11e211885df21,0x7221b1b771121e11,0xbb1171b1e21e1b1e,0x5df0e1e05df011bb,0x1ea5dfda5df10168,0x151090df141841df,0x7f0e124b24b11b1f,0xf3f1e1090df57f15,0x1df7090df090df11,0xf090df1b7841df84,0xdf17f2287f1b090d,0x885df8e1090df090,0x15b22e11b2e172e1,0xe722e11b7e1de23e,0x20e71b771e21e1b1,0x1df5df3e15b2115e,0x170e170e1cf5df0e,0x23e12111b0e11b0e,0x1b1e726e11b7e1de,0x15e20e71b771e21e,0x226df0e1916df22e,0xe18b0e1026df0e1,0x1121180e13b0e1fb,0xe26e13b2e18b3e12,0x21e3bab8b8bab01f,0xf162df05e23e3b1e,0x82df0e07c0e02c2d,0x2df41e010592df1f,0xba2df500f0f400ca,0x7c1df005f010f500,0xf1e51e405af3e020,0xf1e08c1dfa5f22a7,0x55c1df1e0504005a,0x5e0f73dfbc2df004,0xe06af02fe0523df,0xf1c1dffc1df3c1df,0xf001e51e4020cc1d,0x5e01e51e401fe07a,0x83dfcc2df00e4544,0xf0513df0e02c0e00,0xdf41e0323df0623d,0x343df5003d400543,0x7f1e0202020bd500,0x28d1df97fad1dfa,0xfc7f7e02001e51e4,0xc1df22ec1df05c1d,0x45221e050504040a,0xfdc2df2252254224,0x202020200200283d,0xe202e202202202,0xc1df30d1df3bc1df,0xe051b31b1b34373d,0x202020202b7f0221,0xe251b1b547742020,0xdf2e05e25741b741,0x3b3df0105b2e09e3,0xe08d3df2b4e010e0,0xe06d3df91e04d2b1,0x4fe0200c3f00881,0xd1df228af1e91e2b,0x2b3e9b7f6e093e04,0xdfa34df292292b22,0xb44df0e24c0e2ba4,0x4df7223212164df1,0xe74df1b22fc72218,0x20220d0f228d1b22,0x1b54774097fb5f02,0xf4d1df227d1df51b,0x1df221b1b0e27d1d,0x9b0e01b27271b2ac,0x805df0e0905df0e0,0x1df41e0c05df44e0,0x851e0b05df51e0b4,0xe51e405fe0200200,0x454426e053e01e21,0x2705df0e22d8e20e,0x12925df1c45df3cf,0x20f722835df72232,0x2cc1b22735df1b22,0xaf2206d1df00e202,0xf40a7fed1df01e28,0xb1b54477aaf79d1d,0xb7d1df2e27d1df51,0xe071b2ec1df221b1,0xf0805df0e0ef5df0,0x45df110f45df245d,0x1df400445df44e02,0x1df500345df50038,0x44e021e0220020d1,0x1e0522001e21e51e,0xdf0e0ff5df0e0452,0x45df0245df3e0905,0xdf400255df41e012,0x6f500155df500211,0xe0220e02055df20b,0x51e21e51e41e0225,0x2be05bae04521e0,0x1e21e51e405fe020,0xe20e454422e053e0,0xf1a05df0e0bb0e05,0xdfba5df0e010e45d,0xf4001d5df400ca5,0xf09d500fc5df5003,0x1e05af4e00e1dff4,0x1e51e4c7f1e055af,0x5df5e04597f229af,0xfe02005b202fe005,0x53e01e21e51e405,0xf2e05e20e454422e,0xf0e0b05df2e0006d,0x44e0345df0e0155d,0x921df41e05e5df,0x1e405fe020020085,0x4426e053e01e21e5,0x106df2e05e20e45,0x255df0e0c05df2e,0x1e0fb42e0445df0e,0x701df51e05e5df5,0x1e51e405fe020020,0xe454426e053e01e2,0xf5df0e05b0e05e20,0x6df44e0ef5df0e0f,0x6df51e0fb41e010,0x200200c71df51e00,0xe01e21e51e405fe0,0x5e20e454426e053,0xb1e201220906df21,0x80f20816df1e209,0xfb0e20f26df8b0e2,0xe20d26df3b0e20fb,0xf0e1df1e00e27d80,0x3b92b8b8b2b08c1d,0xb09e201e201e293b,0x1e2093b03b902b02,0xe293b2b3b3b927af,0xee1df0ebb7f1df05,0xf010e45df1605df0,0xdf0a5df14f01685d,0x54021df021df44a5,0xf5cf6f1df59cf9cf,0xf24b24b8e1df8f1d,0xf1f1df0f1dff9ff9,0x1df32fd7fddd7fb2,0x9cf9cfb2f4e1dfce,0xdf021df76e1dfcaf,0x4f1b9cf9cf1b7021,0x22f1e1df226f1df1,0x9b0e2029cf9cfbaf,0x2f45df2125b01e2,0xe20212785df20212,0x250e21b0e240e270,0xffe1df01fe204f4e,0x1e1b1e7dd4e1df9c,0x2e23e1b1e7e7f2e2,0x5e20e71b777e1df,0xdf00af5df655df0e,0x5090402b02bb07f5,0xdf00cc5df2c5df00,0xbbb5e0bbfb5df0c5,0xe0d5f00bb00902bb,0x89981e2b093cd5f1,0x3399bf1df4b4bf7f,0xf3413df0322c2301,0x3a43df733df3b23d,0xa33df33536b3430b,0x3348fa33b22dfa33,0xaf612df316fa12df,0xb36b30b30b371f3e,0xf0e3302df28fa336,0xc2330336b0b31c1d,0xf464df3a44dfa324,0x3730b3174df3984d,0xa3a3574df331b36b,0xf368fb12df3344f3,0x6b30b30b3912dffa,0xf3ecf33e5fa336b3,0xdf036b30b6b0b338,0x4df0112df0ebb922,0xf5df465df722dfff,0x8f5df395df522dfb,0x5455f55f425cf1bf,0xa5dfc12df521f21f,0xfa012df702df26f0,0x18f58f412dfabf1d,0xf18fc2f06f34f06f,0xb55f0b0b55f21f21,0xf3c12df6b21f21f6,0xbaf22f1e1df1bf0b,0xb2a22dfa0321f21f,0x12df5b0212dfa239,0x8fb12df565df16fa,0xb0c30c0b43495df6,0x56b21f321f6b5340,0x2dfadaf4a5df0bf3,0xfae02dfaf5f24fd2,0x3aeca6ba0ba1ca08,0x4fc2f21f312df3aa,0x21f6b55f0b0b55f3,0x55f317f44f36b21f,0xb21f21f6b55f0b0b,0x21f0b6b397f71f36,0x36b6b330b0b30b0e,0x723df0d03df00220,0x90400b0200123df0,0xf31e02c0384f3050,0xb30b302132df354,0x20378f0a008393,0x111e09b7c011090b,0x1b2df692df0100,0xdf05090402b0e011,0x9b07c01a2df05a2,0x599542b2b4074f3e,0x3c0e07cf8f2263f,0x74f0e07c00902b0e,0x2df090902b02b0e0,0xb7c9b3c09988f0c3,0x3c3c03c3c0263c09,0xb02b03c63c0792df,0x27c603c03c090902,0xb6e21df60e03c026,0x8f6900f600f00f62,0xc6063c07c602bf69,0x3c063c07c6063c07,0xf62b6e21df67c606,0xf964f63bf69600,0xe21df2b900f2b00f,0xf900f9e21df2b,0xdf0e0221e09b2c1e,0x400b0e0023df0823,0xf300f33df2005090,0x8f63f1e09b02c084,0x542b2b402c8f08fe,0x902b2e02c00599,0x92b0a8f4bf88f02c,0x34dfcb0309900200,0x4df3cb0cb0da4dfb,0xdf264dfcb1cbcb43,0x722954df1cbcb884,0x2231bcbeb1b70b0b,0xf02209b24c200cb3,0xf08f7bff42df542d,0x5ebeb547b7b400d2,0xc4c22cbcb4cdb36f,0x4f81f4ccbcbebcb4,0x5bfebeb21af236f6,0x61df361dfebeba8f,0xfe0115df5e0ebeb3,0x2b2e040f3e09b01,0x6e03c0040f5e092e,0x5695462b47e08bf9,0xb459499481f6b8f6,0xb110dbdb95952b42,0xb0db0555dfa25dfd,0xb35dfb25dfdb0e1d,0x1b70b0b72211dbdb,0x2635df2db31bdb5d,0xb09b2d20435df3db,0xb2d2d22dbdb2d20d,0x52df0222ddbdb2dd,0x9f7ba42df4063f1,0x55d5d52b4681df7b,0xd36f22d8f66cb36f,0xf5df655df01001e5,0xb0110e0725df100a,0x90402b09bbb1e02b,0xbb995df03c5df050,0xbb00902b9bbb8e0,0xb4093c74f1e074f0,0xf22052df599542b2,0x14b755df124b9908,0x1b4b3b1b74b8b722,0xf24b0200e20201e2,0xb24b1e24b4b2b95d,0xfb8f9b2202020224,0xb2cb0e2d8f3b3b3b,0x32df020204bf23b3,0x248b23b3b042df2f,0xe0223b2253b27b2,0x2b0e0625df0955df,0x5df2002200509040,0xe029b21e0221e0a9,0xdf09b23e02002022,0x42df226bf5bf2c32,0x224992021e0902b6,0xc230ed330092252b,0x3b13df3313df0322,0xdf0b33b43dfd33df,0xf33536b33d433643,0x2dfa33f52df633eb,0x133e52dfb52df3a5,0xb36b30b30b39bf31,0xf0e373f652dfa336,0x19b21e16b0b33c1d,0x1e18b5df2e15b01e,0xe1fb41e16e5df0c,0xc85df1150e1501df,0x6ab663f6952df3e1,0xfe13a636ec66b60b,0x1df6bab0b0bab00,0x3a7f9bf36b501df5,0x501dfab501df0b6b,0x3136b6b330b0b30b,0x673df8c2df272df1,0x2f62df0ed3c2f121,0x213df0762df22c,0xf540b0b4d4fc62df,0x3df2a62df35a9fa9,0x2df0ebf3962df204,0x82df0662df67c607,0xb2df992dfe62df1b,0xd62df11862dfc2f2,0x54c51dfc51df405f,0xdf172df005a9fa9f,0x62df088f562df262,0x62dfb62df0362dfc,0xa9f5c1df0d62df04,0xe19b01e140f01a9f,0x1912b12b100e1001,0xc001011aa3df1218,0x5060406003c0e03,0xe03c00117c101606,0x60606060606003c0,0xfd83df11991900e1,0x1df0e111f2e16f3d,0x12c0df0e12b0e1a4,0xdf0e1dc3df0e180e,0x3c003c017c12c3,0x103e160606060606,0x2b02b04e12c0df3e,0x262df0372df09090,0x2c0df2b2c0dfa0f9,0x9a41df2ba41df2b9,0x4df012c0df92c0df,0x100e100115c011fa,0xdf1814df15151414,0x5040400e12e0314,0x101892df06a2df05,0x1e11e01010d72df,0x72df151514141abf,0x50504040472df1a,0xf1145362df0772df,0xc0dfce11b4dfb04d,0xabf13c0e03c04e11,0x672df0505040401,0x506040603e1572df,0x44e11c0df3e16060,0xf451c0df41c0dffd,0x1c0df5d51df4d51d,0x4df0482df01c0df5,0xabf0e01c72df013b,0x1972df1515141410,0x10fe00e11e0872df,0xdf11e54e45444e05,0xb114c2116c4dfe34,0x10b103f0e1944dfc,0xe120e11b14a0df17,0xa2df01bbf066030,0x4821df821df40c2f,0xf1e154a0df4a0df5,0x1472df0e164fe72d,0xf462dff72df11bbf,0xdf821df4a0df4a0d,0x2df4a0df4a0df821,0xdf3e09b07c0bb009,0x2952df1e51e40782,0x10a92df1004e4df2,0xf0f400da2df41e0,0xc582df07a2df0505,0x82df1e07c03c2e07,0x82df050504040e07,0x192df3c45562df0a,0xe03c0269b27c60bb,0xf00f546721df40,0x82df6882df6500f6,0xc0b92df3c03c3c06,0xc050503c403c4063,0x406063c07c603c03,0x1df463c07c605060,0x982df65600f54672,0xf400ffd4e72df6,0xf5721df4721df45,0xe17c01e120100f50,0x14b181912b12b103,0xc0e03c003e17f4df,0xe160605060406003,0x606003c0e03c001,0xc119900e16060606,0xdf0e19f4df2e19b7,0x601df0e12b0e1dc0,0xf0e1af4df0e180e1,0x3c003c03e18f4d,0x103e160606060606,0x2df090902b02b09e,0x1dfa0f9762df0c8,0xdc0df2b9dc0df2b6,0xdf9601df9dc0df2b,0x10120292df101601,0xe82df3e0207c1e0,0x3223899870b0b7,0x402b2e010c92df1,0x7c03c2e07c60509,0x5b6e19900e82df0e,0x1100fe000fe1011,0xe54e45449e000fe1,0xdf3e080f03b2df01,0x40d92dfca5df03a2,0xe05b2df32231e51e,0xd92df0014a2df14,0xdf0a9f050504042e,0x1206dfa114500e92,0xdf0e18f4df7f4df1,0x5f10b12d85df1b85,0xd85df0e16b141f11,0x160602bf682df2e1,0xa2df03e1872df0e,0xf4962dff92dfc2f0,0x11541f41f5415f15,0xf41f15f15f41f41f,0x9f4df011bbbb1141,0x15162f141c9f1011,0x2df11b85df14c5df,0xf01e16060674f678,0xcabc9fc9fab001ab,0xdfd92df6c62f62f6,0xfc9f4c62df5affa2,0x2a2df562f62f54c9,0x2f62fc2f4e1df46f,0xe1af4df4b1122116,0xf171011df14c5df0,0x1d85df3e11b12a0d,0x82df11c85dfd85df,0x972df0e1606098f8,0x6f0a62df9a2df3e1,0xa0df2a0df272df04,0x11df4011df011df2,0xa0df2a0df011df40,0x1e12a0df52a0df52,0x1f0e1bf4df4b1122,0x1f80df171b01df1b,0xf1e85df0e120e11b,0x982df11195df295d,0xfa72df0e160603bf,0xdfbbf1bbf1e1f80d,0x2df046f0b62dfaa2,0x1dff80dff80df27,0x1df4b01df4b01dfb,0xdf5f80dff80dfb0,0x4b2df011f80df5f8,0xcf4df0c82df0e2,0xdfbc0df4f4ffa2df,0xf9bf505f05f54bc0,0x85dff92df0e29a2d,0x2246f19bf1095dff,0x5df695df0a2df121,0x82df372df6b2df49,0xfa2df06060c32dfa,0xf72dfaa2df0772df,0x182df146f1392df1,0xfbc0df282df382df,0xe92df005f05fbc0d,0x5fd62dfa9fd62df0,0xbc0df4bc0df405f0,0xbbb8e10005f505f5,0xcd82dfae162f3e15,0xc6c9f6ab63cd5f63,0x692f6e82df662f66,0xc9fc9fab9e1abf11,0xa2df6c62f62f6cab,0xfab18fb2f0b2dfe,0xc9fab6c62fab62fa,0x162f6c62f6cc9fab,0x1df0e1bb2e15b7c1,0x13a0df0e1fb0e111,0x206df0e120e13b0e,0x6ab67c7c67c7c3e1,0x167c67c67c66c67c,0x11dfab9e1c72df3e,0xf3a0df6cab111df1,0x4b2df3b2df6c3a0d,0xfa0fabf62df7c1df,0xfab6c3a0dfab3a0d,0xdf6c111dfab111d,0xdf7c2e13a0df6c3a,0x1f01df0e1bb11316,0x80e11a0df0e1fb0e,0x7c11326df0e120e1,0x67c7c9e1d72df3e1,0x7c66c67c6ab67c7c,0xdff01dfab67c67c6,0xa0df1a0df6cabf01,0x1df6b2df5b2df6c1,0xa0dfa0fab172df8c,0x1dfab6c1a0dfab1,0xc1a0df6cf01dfabf,0x80f0fb2df01a0df6,0xe02b5df0db2df3e0,0xc2df32231e51e41,0x552e0db2df1012e0,0x2df050504040e033,0x21e14500cb2df0ab,0xe1bb3e15b01e19b,0xdf0e140e10c0e10,0x5df0e120e150e1eb,0x50604062e03e1c8,0x1eb0df3e102e1606,0x50504040bb2df5e,0xdffd4ab2df0eb2df,0x851df45eb0df4eb0,0xdf5eb0df5851df4,0x8f3df04e2df0e0eb,0xc9b02c3e05c2df03,0x24f8a3df10e09b02,0x22e089981e2b021,0x30205090400b2e,0x2b02b2e02c02c2c,0xdf4d2df2c02c0909,0xd2df009900201d2,0xf9f3dff83df5e2df,0xfc2df04c2df3c2d,0x3df7d2df1652df5b,0xdf15d2dff5f28f5b,0xf2b2bc3fed2dfcd2,0xe72f892b2b1e890d,0x2b2e00e2c0e0891,0x2df0ad2df090902b,0x2b0262df9d2df08d,0x72f92b890df890df,0xdfbd2df6d2df972f,0x2d2df3d2dffcfdd2,0xd2df0090902b02b0,0xf72f9b7f00ed2dfc,0xb890df2b972f2b72,0xdf72f972f9890df2,0xae2df08c4df0303,0xf134f014df11e05c,0x4f4e01e51e409e2d,0x20e050504040e0d,0x362df0e0be2df30e,0x5407e2df8e2df0,0x203df3345009e2df,0xa303136b4dfd34df,0xf2df13cbfa3ef2df,0xf2df1f2df3cf2df5,0x3d0fbf2df9f2df12,0x3f6b30bd9f3d9f0b,0xdf19fa3a36ba3f3a,0x2df6f2df03c0fdf2,0xb304f2df3f2df3af,0xade2df6b36b30b30,0xa2d2df1d2dfff2df,0xa0ba1caa8faee2df,0xdf56f0f2dfaeca6b,0xf0b0bd9f7e2df462,0xbd9f6ba3fa3f6bd9,0x6ba3fa3f6bd9f0b0,0x3ed330b0ea3f0b6b,0xc2330301137b4df3,0x464df31844dfa324,0x322154df133984df,0x220331b36b3730b,0x33a43df733df3022,0x536b3430b3f13df0,0x19f33aa33d2dfa33,0x9f2df3295fdf2df2,0x6b0b2ac1dfbf2df2,0xf11036b6b330b0b3,0x22df03cd4df0703d,0xdf11e09b02c0110e,0x9981e2b021daf6d4,0x400b2e02072f1e08,0xf300143df2005090,0xdf603df002c0503d,0x2c0202990020de2,0xf2e4df952df1e09b,0xe51e402ed4dfe02d,0x403df0e23df2e01,0x503d400743df41e,0xdf002c2e02c30205,0x540ee2df803df562,0xc0a0e02024500200,0xe4dfaee4dfa2c032,0x2e08a982ba2ba02d,0x2050a040a2e0a0a,0xa0a0a0a2e0a0a03,0xa990020a903df30a,0x3dfa52df39b2c2c,0xfa03df48f31f4dfb,0xdf113dff03dffe4d,0xdf3ec0df0b2b34f4,0x8a0df6b832b0bec0,0x53dfa1e0898a0df3,0xa0a0a2e0afc2df0a,0x62dfc03df030a0a0,0x8a0df92b0b0b2b06,0x13dfe03df398a0df,0x902b00b0cbf327f0,0x113dff03df0090,0xf2b8a0df0b9bc1df,0x96b330b0b30b8a0d,0x2021e02022020e03,0x2105df3205df31e0,0x2022e08393730b30,0x2020202020e020e0,0xb0020320021e0220,0x40f0e43df0323290,0xf1165df0923df1e0,0x913df1312df215d,0x2df002c2e01e51e4,0xe0a9f1e0453df03e,0xf5003d400843df41,0x43df200bd500443d,0xe0813df203df3002,0x913df00f2df29f0,0xdf6f43df132df450,0xdfde4dfa03df6306,0x5dfe15dfb23dffe4,0x612df3e15df11356,0xfab025dfd13dfeaf,0x31f6caba90dfa90d,0xf15dfa13df6c31f,0xdf1e2df02c553df2,0x335d2df653df22e2,0xf540b0b402533df0,0xc0f2c13df0531f31,0x13df203df3103df2,0x31f31f0b0b862dfe,0xf2df31f2dfc13df3,0xcc1dfd13dfa13df2,0x2d23331f31fdc1df,0x5df331130f4dfa32,0xc25df30e10ed33c5,0x730b3221133c35df,0xf302c320331b36b3,0xf30226d2dfa2fd2d,0xe2df033b43dfd33d,0x33d433943df0b33c,0x22223dfa3f33536b,0x54f6b0b2ec1df233,0xdf8c406df8c053df,0xdf31f4dfee4dfb03,0x6fa12df3e52dfb52,0xe15dfb13dfe15df1,0xc1e3d765dfd23df1,0x3df365dfa23df1ed,0x2c853df207d2df75,0xdf332fc2dfec2df0,0xdcdc0b0be62dfd43,0xf2df35f2dfc23df3,0x540b0b408c2df20c,0x2c0f2c23df35dcdc,0x23dfa23df006e2df,0xdcdc0d1dffc1dfd,0x3a23df30e0153df0,0xdbf05b02c0a13df,0xb53df0053534343,0x51e44e0b33df03fe,0x300e454401fe01e,0x5df3365df31e080f,0xe0a53534343202f1,0x3df30ab2dfc33df7,0x504040200337ff2,0x33443450e0dbf205,0x3df0ebb253df0355,0xdfd43df12f4df0c0,0xe13df43fbf5df465,0x13f4fc43df125df1,0x33dfed43f325cf21,0xc0df4785df685df5,0x5d4fd4f54ac0dfa,0xf20209d2dfc53df0,0x3df0e0c62df0813d,0xdfc62dfa9f56fe3,0xdf0d4fd4fac0dfac,0x4f540b0b4c7f0c43,0xa33df3933df5d4fd,0xd4f37e1df26e1df2,0xf4df2e03df2e2d4f,0x1e722144f665df13,0x2333df2f23df1e1b,0x201e2bd2df2485df,0x19f22223df1b1b20,0x2e2f23df23df2df2,0x4722771b8c2df020,0x221b2251b221b722,0xf4f4df0f03df1e20,0x4025df71f765df9b,0x2df20e051b1b5477,0xdf913df20201e2cd,0xdf29e2dfd62dfc43,0x7003df22423df9f2,0x1b220dbf201e1b1e,0x78f0e01b22572247,0x13df903df2353df2,0xf302dfc23df173f0,0x1e490df70e21c13d,0xf433df1b1ec0f1b7,0xf2603df585df233d,0xf2dd2df4d2dfd53d,0x1b28b2724bf2803d,0xdfe33df29f2e23b2,0xdf490df78e2dfb62,0x19f1b1ec0f1b7490,0xdf490df7df2dfa3f,0xdf1bc0fc0f1b7490,0xfbc79c2df0220133,0x221b72271bc0f7c0,0xd23df3113df2e21b,0x31b1b37373d13df3,0x25b22c22dbf21b1b,0xe1b1e7ee2ed2df1e,0x1b771e2bf2df2e21,0x2cd03dfa01fe20e7,0x6df053dff52df35b,0x6dff43dfb22df340,0x3261df0bfb30e230,0xdf6b3b3fb0b261df,0xdf33b3b390df3390,0x2df2c2c22c80f153,0xb20b28b22c22c20e,0x53dfe43df2e23b23,0xb0b8bae2df072df2,0xb390df390df3b8b0,0xbef2df32353df233,0xdf390df3b8b0b0b8,0xaf0e2153df33b390,0xdf8b390df0b3b26,0xdf1a322332230b39,0xdfd22dfad06df753,0xa229b22c22ca1653,0xa0e2216df2c953df,0xbe51dfae51df1cfb,0xdfa290dfec8afb8,0x2c80fb53dfa83b29,0xfc53df453df2c72f,0xb1c1c8bbe2df172d,0xa3b290df290df3b8,0xc2cff2dfa2d53df2,0x23b28b28b22c2c22,0xf3b8b1c1c8b2e23b,0x53dfa3b290df290d,0x90df1c3b27af0e2b,0x2aa22a3b290df8b2,0xb2a73df20432dfa2,0x5b0d63dfc63df229,0x565df273df1272df,0x470e2139fed402df,0x470c9c0df0c9c0df,0x8c2df51b1ef6f51b,0x63df0373df10e22c,0x63df263dfb73df29,0x2df2b63dfa63df23,0x21b28b272042dff3,0x3df573df39f2e23b,0x7fbf563df272df77,0xf6f1b79c0df9c0df,0x7863df220cf1bf6f,0xf6f1b79c0df9c0df,0x2df1e2373df1bf6f,0x271bf6f7f6fbc78c,0xe63df2e21b221b72,0x144f665df1be4df2,0xf29c2df1e1b1e722,0xf202473df21122c0,0x63df873df3e2463d,0x3df0e2173df1b1b7,0x2473df9c2df2e286,0x1b1b272277271b3e,0x4df30e2a32e21b22,0x6b3730b3664df3e6,0x324c23764df331b3,0x30b303983df02200,0x3cbacba33836b30b,0xb3883df25a1df20e,0xe05c7e036b30b6b0,0xe02b0e00e111f02f,0xdf0e080e090e02b0,0x100114b3df0e0ec3,0x3df191912b12b101,0x94e093e0193df129,0x4c9b0301e91e2b3e,0xdfcb22110e20209b,0x70b0b7564dfcbf64,0xa74df2631bcbeb1b,0xb24c00cb764df362,0x3df02200cb9b24c9,0xb82b7b7b2b024fba,0xcb124c4c20e18ebe,0xcb4ccb4ccb4ccb4c,0x214ccb4ccbebcbeb,0xebeb1d2df493df21,0x393df0cbebeb4d4d,0xfcb0e4c9b4c0cb9b,0xb4dcb693dfcba93d,0x3dfcbebcbebcb4dc,0xdf893dfcb0a3dfd9,0xf1f2a3dfe93df793,0x3c3dfb93df0093df,0x2b4d0593dff5fe5f,0xeb1e94f8eb2b2e4d,0x1193df1c93df1e18,0xdf11eb194f14d14d,0xd6a1df112a3dfe93,0x3dfeb94f94feb1e4,0xd1df1a3dff93df99,0xf4deb2d2df3d2df4,0x4feb3e4deb4d4d94,0x121194f94feb94f9,0x1b60b676db6db122,0x9b120e132236db6,0xdb6db112d121e101,0x6db6db66c6db6ab6,0xb1101da3df0e16db,0x15d12b2b11ea3df7,0xb0115d5d1121cb18,0x65df0e07f5df0e0b,0xb09bbb1e02bb1e0a,0xdf05c5df05090402,0xbb5e010bbbb01c65,0x2b02b09bbb1e09b,0x90e0101bb0bb0909,0x3df89981e2b09119,0xf4b22119924f22ca,0x4b8b7965df4b985d,0xdf262e21b4b3b1b7,0xb29b0200e2020d65,0xb24b24b24b11e219,0xb220202e24b24b24,0x21213b3b9b220209,0x63df0204d2df22cb,0xb27b222b8b23b3b2,0xb2e020e0113b2283,0x221e020205090402,0x202200e65df21e0,0x1e0202020202022e,0x1493df29b21e09b2,0x992021e093a3df12,0xf1010092282b222b,0x2e100fe0101316d,0xd2b1e19d3df2b1e1,0x1881e17d3df91e14,0xf1e14d3dffc3df1e,0x9e0de10116a3df1c,0xcb3df11e91e2b3e9,0x6db6db12d1916df1,0xb6db6db66c6db6ab,0xe100e17c3df3e16d,0x2b1e1ad3df411df1,0x1180e17a0df0e14d,0xfab1e11b3dfbe14d,0xdf6cab411df411d,0xdffa3df6c7a0df7a,0xa0fab6d2df8af0b3,0xab6c7a0dfab7a0df,0xdf6c411dfab411df,0x40f007a0df6c7a0,0x9b011e0f06df02fe,0x2b60e07b3df1e010,0x3df66b3df61e82b6,0x80e02b0e02b3e069,0xf0e00d3df0e080e0,0xe81e2b3e89e0e83d,0x116df5b5b2d5b5b1,0xb05b005b0016df00,0x116df5b005b05b05,0xf09b6169b6165b00,0x82b6b21df6069b3d,0xdf893df649f4b61e,0x2df6cc3df4b00793,0xf6b21df4b2b6004c,0x2b1e05e82b2bb21d,0x2df004b0080802b0,0xf2b2b4b2b2b3e88d,0x9fe080f003e8b21d,0xe2b3e0106c3df010,0xdfdb3dffa3df1e91,0xe02b3e0993df7a1,0x72f0080e090e02b,0xe2b3e91e0eb3df7e,0x2e02b9e07c001e91,0xbd3df00016df5e08,0xb62b600109b011e0,0xa93df61c3df61e82,0x80e02b0e02b00fe0,0xf0e01d3df0e080e0,0xbb1e81e2b3e84c2d,0x7b3df00bd3df000e,0x9b8b3df009bbb00,0x8c3df090902b02b,0xdf12e0110119b3df,0x1f111f11f12b1aa0,0xe1c93df19c3df191,0x11f011f902b02b00,0xb2b9d2df0ac3df09,0x1f892b2b1eaa0df2,0xf5c3df4c3df891e1,0x4f8e1df2d3dfbc3d,0x11f11f9f5f702df0,0xf2baa0df2b911f2b,0xe211f911f9aa0d,0x1df5b0f06df0e05b,0x5b5b085b05b5b0a2,0xb5b116df5b005b00,0xf6068c3df0116df5,0xd3df261e82b6a21d,0xb2160a3dfd93df23,0x80802b02b09b6129,0x3df200ad2df00200,0xe8e53dff53df001d,0x22b2b8b2b222b2b3,0x8a21df8b2b2a21df,0x20e00e82821e8228,0x6b3df4b1c3df4b0e,0xb0d4b8b4b690df4b,0x9f4b23d3df24b3b4,0xdf19b4b029b204b4,0x1690df1293df19c3,0x13bf1f1f1ff1f18b,0x3dfe93df111b3df1,0x8b2a3df4de93df2a,0x1f3b8b690df690df,0xd3df2db3df3bf1ff,0xb3dfdd2dfbd2df25,0xf463df022d3df20f,0x1f8bf1ff1f3b363d,0xdf8b2690df28b3bf,0x2b2690df22b8b690,0x3b2f1f23b690df8b,0x1f3b82f1f283bf1f,0x2b02b2e00e20e1f,0x1d3df2004b020909,0xfac3df0bb3df4b00,0x21df521df2b0372d,0xb3df9c3fc3f92b5,0xa3dff93df25d3df2,0xf122d3df212b3df1,0x2b02b04a3df5a3d,0xeb3df009c3f0c3f9,0xd2dfed2dfcd2df00,0xc3fc3f9ed2df72fc,0x2b2b8b222b9c3f2b,0x521df8b2b2521df2,0xf3b82c3f2893b229,0x6db1e1212110e0c3,0x236db61b60b676db,0xb6db4e12d120e132,0x636db66b60b6ab6d,0x7b1101fd3df0e13a,0x81ec12b2b110e3df,0x9b12d1ec1c1121a1,0xb60b6ab6db6db3e1,0xe3df3e13a636db66,0x3df901df1e100e13,0xf0e1901df2b1e17e,0x1ed3df1180e1201d,0xb0bab1e12e3dfbe,0x6b201df201df6bab,0xb6b36d1df1e3df3,0xb30b201dfab201df,0x9b5b136b6b330b0,0xb05b05b05b2e015b,0x1014e3df15b05b05,0x3df181812b1901df,0x802b02b0ed3df15e,0xe8fd2df06e3df080,0x8901df2b901df2b3,0x100fe03e19b1011e,0x41e15f3df41e102e,0xe14f3df51e1e11df,0x3f3df0f3df1e1851,0x11de3dfee3df1e1,0x11e54e45449e0de1,0x5b05b2e015b09b5b,0x3df15b05b05b05b0,0x518141e11df101fe,0x4040ce3df11f3df1,0x3e2df02f3df05050,0x1df4e11df4584884,0xf3a223ed338585e1,0x3354df3b84df674d,0x64df331b36b3730b,0xf3df3df3df303a03,0x3430b30033ef3dfc,0xdf33093dfa33536b,0xb6b0b3af3df38a1,0x43e02b5df7e036b3,0xdf0050e050e040e0,0x405fe0ff3df00c55,0x9a1dfdf3df31e51e,0x5334430e4544be03,0xf534dfa04df03035,0x2cbed334f020f94d,0xb71103f604dfcb2,0xdf31b13f13f1b70b,0x3204df2b74df2304,0x704df05c5c0364df,0xdf414df504df0c1f,0xdf400104df34fd14,0x13f13f54d21dfd21,0x904df804df90f115,0xf1604df190f193df,0x3f47f1704df1472d,0x3f7e2df404df13f1,0x3fd21dfd21df13f1,0x1015b1013e013f1,0x14df59e19e09e19e,0xb1e54e454404fe1e,0xea5df1614dfdb22d,0x1b70b0b70e1c04df,0x32231b6a0df6a0df,0xdf125f10105c15c1,0xf1101714df2e1224,0xdf14411c14df581d,0x1c04df113f1516a0,0xdf11e04dfd04df0e,0xdf0b55df2e01e6a0,0xe050504040e02d55,0xe0324df0e0d55df0,0x14df11e05c424df0,0x4df0572df0034f10,0xe51e40e01204dff0,0xe11e0450e05001,0xdf06c5df05050404,0x924df524df00b55,0x1e51e4abf010015e,0x4df57f024dfc04df,0x4df1e51e4050e160,0xf2e04534fdd59f51,0xe050504040e06c5d,0x55dfd55df0d55df3,0xf0672df4e0624dfc,0xdf159f1304dfa14d,0x1e52e45012e05a04,0xb1f024df4b224b00,0x1b7590df590df711,0x4dfdf3df1bc1fc1f,0xfe55dff04df0e2a1,0x2259f0df3df0065d,0x5df665df014df020,0x5c0293df724df56,0xdfa72df1024df15c,0xf1c1fc1f590df590,0xf704df1e04dfd04d,0x4dfc1fc1f704df13,0x9f0114df08e2dfb1,0xffbf763df563df05,0x4590df590dfc1fc1,0x1fc1f590df4590df,0x4f2e011c1f5c1f5c,0x20e050504040e0f,0x5df265df0f55df0e,0x772df4e0824df16,0xf159f1404dfb14df,0xdf09e2df1e05a04d,0xbbb8e01e52e459e2,0x4e053e0abf10fe05,0x124dff14df1e51e4,0xf1e54e454406fd7f,0x5c5b0bb924df524d,0xf2bfb00e15c5c202,0x80fb2bba0df0ba0d,0xff3df08945f045f9,0x6df324df202624df,0x24df524df110e0b0,0xdfba0df1d72df119,0xf45f12bba0df1ba0,0x4df224df1945f145,0x5c0904df804df172,0x5c5c92b5c5c2b01e,0x45f902b02b01e5c9,0xe2df0824df0945f0,0x2b945f2b45f45f9b,0x45f9ba0df2bba0df,0x1c24dfdb22db45f9,0x1b70b0b73e18b5df,0x32231bf90dff90df,0x5e1010f24df165f1,0x4dff71df2e1c24df,0xf151f90df14411e2,0xdf11b24df0e1a24d,0xff90df33f90dff90,0xe100bb0115e0f90d,0xe050e040e040e02,0xf01c55df0e020e05,0x11011de0100034d,0xf1d24df151514141,0xce2df5e053e0a24d,0x2202121e54e4544,0x7b2b0daf7d4df012,0xdcb0e18ebeb82b7b,0x1044df1374df0e14,0x1231211b1eb1710b,0xbde2df144df1121e,0xbeb061df061dfebe,0xf0224c2320030e2e,0xaeb82ba7ba0a9d4d,0x7acbacb12a133aa8,0xba3221acba1b70ba,0xdf2a33cba0baacbc,0x1cebeba244df2ca1,0xdfcbd44df003aeba,0xe0cb483dfcb3015,0x4df02200cb29b24c,0x2df9e4df5e4df74,0xb547b7b400444dfe,0x1cbcbdb544df5ebe,0xf0bcb7221cb864df,0xbeb1bfc7cb0b284d,0x3cb2c74df2cb31bc,0xb4c2cb4c2cb4c2cf,0x544dfe72df344dfc,0x644dfebeb2da1df2,0xdf161dfebebee2df,0x1013e2003ebeb161,0x3305df0220031e20,0x10e23833b3730b30,0x32323232321230e2,0xe231e2cb2cb1e232,0xdf066032323b0b31,0x1054df195df1074,0x21df40312df415df,0x15b9fb9f54c21dfc,0xf1ce3df1cb4c120e,0xf344df11d84df1dc,0x84df0b1113f0e181,0xf74dfb9f11fc7113,0x11d74df2118d1b11,0xf0e1f44df1d34df3,0xf2dfe44df11054d,0xc21dfc21dfb9fb9f,0xdf002f02f0b9fb9f,0x4df495df325df174,0x3325df003425df85,0xdf311df4912dffaf,0x54df523f23f54311,0x4ce84df2cb225df2,0x4df2be3dfae3dfcb,0x1d2f444df593dff8,0xb654df73312164df,0xfc7311df0b484df0,0xf084df23f554df1b,0x2454df18d1b23f23,0xfd34df3c34df2d0f,0xdf254df104df754d,0xb0bfa1dfea1df854,0x2df454df323f23f0,0xdf23f23f4f2df33f,0x6323f23f311df311,0x31c54df15b14c1a3,0xb30b3254df3a54df,0x6544df9e16b36b30,0x6ec66b60b6ab636f,0x481df3e1774df2e1,0xce1801df3e1584df,0xf801df6bab0b0bab,0xb801df0b6b6b801d,0x3212a2230b801dfa,0x730b3225df3335df,0x3df1a4c1211b36b3,0x4df12113a630e1ed,0x84df0b11a24df187,0xdf211b16b1fc7116,0xd1dfb54df30e1c54,0xb6b330b0b36b0b37,0x5df3300322022036,0xa75df30101ed33c8,0xb3430b30033d75df,0x12a23993dfa33536,0x2df31b84df3674df,0xb30e20b1df233bb,0x4dfa3f331b36b373,0xf36b30b6b0b32296,0x4df9d4df1d1d983d,0x3dfcf3df3595dfa8,0x325df68fb12df3ef,0xc1efc0325df354df,0x4df335dfa54df1e9,0x42df744dfb93df09,0x4df784df2cb2cb5,0xdfa54df534df1215,0xc0b0b3367f2afa84,0xf36f2df274df39c9,0x9c9c1b70b0b7af2d,0x2df2d0f2274df31b,0x9c9cfcfc9c9c1185,0xf0b1fc84df0bbbb0,0x3f8f5df395df784d,0x2003525df0754df4,0xf164dfed43f325cf,0xf121df4f45dfe45d,0xf11503f03f54121d,0x12cb2cbc93df194d,0xdf13f604df1f44df,0xf11f3f1c84df1604,0xb756f974df03f03,0x4df1b03f03f1b70b,0xf2ce1df2574df347,0xdf121df03f03f3e7,0xf3df1e203f03f121,0xe7425df44f595dfd,0xe93df2e20e11e1b1,0x4df054df2e22a3df,0xe1b1e7704dfbbfc8,0xf19f0e21c54df211,0x7271b863df22b64d,0xe11b221b1b27227,0x71f695df0220220,0x2b54df51b1b54774,0x93df2c45df2f54df,0xf1212e2b54df5e2f,0xf22964df1b1b534d,0x771b23bf2df29f2d,0x21b1b221b7227722,0x44df22883df221b2,0xf274df0af3df0e22,0xdf790df70454df38,0xdf1bd0fd0f1b7790,0x4dfd45dfe54df064,0x3df493df294df214,0xb2725bf2644df21a,0xfe44df2e23b21b28,0xf7404dff72df974d,0xfd0f1b7790df790d,0x4df1221d54df1bd0,0x1b7790df790df763,0xfa3f9f2df1b1ed0f,0x1bd0f7d0fbc7bf2d,0x1b790df72790df27,0xdf31e2d0f1b2d0f2,0x1b37373854df3a84,0xc22c54df21b1b31b,0x1e1b1e702fe25b24,0x71b771e2df2df2e2,0xba7e21b6e272e20e,0x4dfff3dfa4ca1e25,0x4dfd22dfa426df09,0x21df1cfba706dff8,0xfec8afb8b321dfa3,0x4d4c0e183bacfaac,0xdf1194dfd84df14c,0xf18b11c1904df804,0x4c4c21122113b1ac,0xb23b28b28b24c4c2,0x1c1c8b24c224c223,0xdf2a3bacfacf3b8b,0xcf1c3bff2dfa2294,0x2321df2a3bacf8ba,0xacfa2acf2a321dfa,0x20694df1e20b83df,0x5dfd94df0a04df0e,0x71894dfedc02df49,0x70ccc0df0ccc0df4,0x34df51b1ed3f51b4,0x4df1994df00e24c5,0xdf4a4df3a4df2259,0x2794df224a3df3a3,0x3b21b28b272642df,0x4dfe94df894df2e2,0x4df282df182df0a,0xf1b7cc0dfcc0df7a,0xf1e2994df1bd3fd3,0x7cc0dfcc0df7534d,0x22b94df1b1ed3f1b,0xbd3f7d3fbc7003df,0x202201b221b72271,0x54774071f695df02,0x22d0f2634df51b1b,0x3df0e212a94df200,0x2382df1a4df2e25a,0xb3e2a94df634df1e,0x3df0e2c94df1b1,0x221b221b722771b2,0x18d5df1bb4df11e0,0x100e11e51e41e01e,0x5e1de3df1012c4df,0xc4df41e102e1be0,0x4df51e19a0df41e1,0x9e1011f2f51e1eb,0x8b4df1e00e45445e,0xe11e51e41e01e121,0x1ee3df103c4df100,0xc4df41100e13e00e,0xb4df5119a0df4111,0xf8b4df1e1f2f511f,0x451e03e101e1bb4d,0xdf10ccfccf01e52e,0xfdb4df01d34dfcb4,0x9a0df9a0df40203d,0x4dfccf15f2ff2f54,0x402b2e016a3df04c,0xdf1014b4df15090,0x50404051f2f1419a,0xa005f2f4f2ffd450,0x4c329b4df1100232,0x3002c32ab4df0011,0x2f6b53440c30c0b4,0x5c4dfa1e155f2f3f,0x50a040a2e011cf0,0xb4df1ccf300ccfa0,0x1151f2f1410b1015,0x4df311cb4df9b4df,0xb4df0050504040d3,0xb4203df300db4dfa,0xdf0b435f2f4f2f0,0x2f6b539a0df3449a,0x1e19b21e1f2f355f,0x100e1895df3e15b0,0x50e180e140e10c0e,0xe01102e120e120e1,0xb3e1202020202022,0x2b02b025e182e18,0x1e15e23e82020808,0xe1bb3e15b01e19b2,0x180e140e10c0e100,0x1f05df0e120e150e,0x5b05b05b2e01102e,0x9e102e15b05b05b0,0xf0ac4df050504040,0xa51df4584884403d,0x5b7e08585a51df4,0x43e010e0b65df01,0x20e050e050e040e,0x44e0203fe020020e,0x25e053e01e21e51e,0xe22c2005e20e4544,0xf65df4b135b05b00,0x2c3220014b483df3,0x853440c30c0b4300,0x25b02c21e055838,0x2020202005b02c0,0xc4df025b5b002c20,0x88540b0b40582dfe,0x402cf32fc4df235,0x8488430020050504,0x5e03522533422435,0xe040e02e100bb011,0xe020e050e050e040,0xfe01005c01bd4df0,0x5151414101101100,0x53e0044df11d4df1,0xe2001e54e45444e0,0x4b00114c32211001,0xb4300e22df3c95df,0x883885340b0c30c0,0x22e015b04c21e15,0xd4df120020020202,0x21181812b10b1013,0xf2080802b00b0311,0x233e8503df304d4d,0x2823951df32951df,0xdf10100e111f0183,0xf15191412b15c2d4,0xe00e103d4df17c5d,0xe2b090e190100e11,0x9daf228d4df89981,0xf1d95df0e1f1f219,0x11b13b1718b11d4d,0xb20200e124c21212,0x20603df22121e13,0x222b8b23b3b963df,0x3f00113b2283b27b,0x5090402b2e020c,0x2201014d4df20022,0x23e0205d4df20101,0xe09594df121144df,0x92282b222b992021,0xfe0315df4e09b6e0,0x3c2e040fae040f0a,0x51e47e0ae4df56e0,0x44344df6dd4df61e,0xdb110dbdb1e54e45,0xdb0db0275dfd25df,0xdb7221dbe25df0e1,0xb20f7db0b935df0b,0xb2d2032231bdb5d1,0x2db2d2db2d20db09,0x52df7e4df022db2d,0xb8e4df7b0e4df409,0xdf55d5d544d71df7,0xdf22fd4df66cb544,0xe010bb1001e5d544,0x2d5df4007cdc4df0,0x8c5df0505030f400,0x9bbb4e0bbec4df0,0xf1e0782df0e0bb1e,0xdf1e51e4053c782d,0x124b45e02df226e4,0xf8b4b72214b375df,0x4b3b1b774b4b7e5d,0x20fc4df24b2e21b,0xb20d4df24b0200e2,0x209b2200e24b224,0xf3b3b982dfdd4df2,0xf23b3b2cb0e2fd4d,0xf2a63df02020803d,0x7b2248b23b3bb63d,0x5df0e0223b2253b2,0xe5df41e0ac4df057,0xc202020505074008,0xf2e09b20e022e022,0x21e4df644df2a82d,0x52021e0504794df2,0xdf5b0e0522542244,0x5b05b2e05b5b0716,0x4df05b05b05b05b0,0xfec0df2b0b82df2f,0xdf0f4df1e82bec0d,0x2b0844df4b1df3f4,0xdf04f4df080802b0,0xf2bec0df2b3e88a0,0x15b09b5b11e8ec0d,0xb05b05b05b05b2e0,0xdf1019f4df15b05,0x1bf4df181812b1dc,0x80802b02b0944df,0x2b3e8213df0cf4df,0x1e8dc0df2bdc0df,0xb02bb0010010bb10,0xdf09c5df05090402,0xb1e0bbbb1e0bbcc4,0x82df1e0d82df0e0b,0x69f89981e2b093cd,0x1102299012df4b4b,0x1230e20e120300e2,0xe2323232323231,0x3e2db2db220300e2,0x3505df0b330342f0,0xb31e23833b32b73,0xf5e010675df1003b,0xb02bc4df1e021c5d,0xb2e0bbbb05090402,0xe82df1e0bb2e02b,0x870b0b709e82df1e,0xc16df20993223899,0x2020202022e025b0,0xf40f82dfa05df020,0xdf58854b41dfb41d,0x504040b44df22705,0x4884513df0205808,0xb09b218225722458,0x202020202022e015,0x71281df101e05df1,0x2b0c44df1218181,0x3e8613df02080807,0x19b100e182287227,0xe102e1de05e15b10,0x1e1fb41e19e5df41,0x4df11851e1cd5df5,0x5449e0de16b4df7b,0xbb101355334430e4,0x606df1011fe3df10,0xa4df100e15e01010,0x113d5df411fa4dfe,0xd5110d5df51130f4,0xf11dc5dfac5df119,0x1001e14b4df5b4d,0xf1c15df151514141,0xf05050404011f44d,0x1e51e4813df0915d,0xffe1df615df515df,0xf3df10210145312d,0xdf41100e17e00e10,0x1dd5df5117411ae5,0xb4df8b4df4e11b51,0xe1017b4df8b4df1b,0x120e15e56e455e07,0xd4df0e11f3df14b2,0x11c1f0e16060b8fd,0x117711be5df7c0df,0x111b1b11ed5dfe4f,0xf1cb4df9b4df1122,0x1c15df16c4df7c4d,0x4df2e1e4f17c0df1,0x29f715df054df105,0xe4fe4f39f0615df0,0x7c0df47c0df7c0df,0xe4f5e4fe4f7c0df4,0xf3df0020e011e4f5,0x1e005f5e0506df02,0x5df5007400ce5df4,0x4df0022001b500fd,0x4df9c4df0db4dfab,0xf715df0e0915df8c,0x894df1615df1e44d,0x13df0913df1e0504,0xf100e1001e52e459,0x5e13f3df101416d,0xe5df41e102e100fe,0xdf51e1651df41e1d,0xdf11c11df51e11e5,0xe0de10116b4dfbb4,0xf100e11e54e45449,0x5e14f3df101516d,0x1e1e14df02e100fe,0x1a01df41e1ee5df4,0x1e5dfdd5df1e1851,0x11eb4dffb4df1e1,0x11e54e45449e0de1,0xf3df101616df100e,0x41102e100fe05e15,0xf51e1ee5df51e1fb,0xe5dfae5df1e1cb0d,0x110c4df1c4df1e1d,0x1e54e45449e0de10,0x6040606006009e1,0x4df0b4df2e160605,0x9e19f5df7cf6e11b,0xe17cf2e1c01df110,0xcf54c01dfc01df44,0xfa15df815df57cf7,0x47cffd4412df0f1d,0xc01df4c01df457cf,0xfe011e017cf57cf5,0x10013b4df2b4df07,0xe100100100100100,0xe51e44e052e04000,0x1f1dfd15dfb15df1,0x20e11e54e454458f,0xed4df5e15b1019b1,0x6c6a90df6ab6c8f6,0x1675f6105df631f6,0xc0e100e1785df3e,0xe150e131f0e140e1,0x16b4df7b4df1e121,0xe1a90df2e1125df1,0xdfab154df7e131f2,0xf31f6caba90dfa90,0xdf025dff15df6c31,0xab31fa0fab31f8d1,0xdfaba90dfab6c31f,0x2e031f6c31f6ca90,0x706df1e05b0e09b,0x10e0f45df0104fe,0xe0fb41e0fe5df44e,0x10851e02e5df51,0x6b4df7b4df1e02,0xdf1e51e40e0525df,0x23f5b1df425df225,0x4f13df7e052e0400,0x19b120e11e54e454,0x5b2e01104e15b10,0xe15b05b05b05b05b,0x40e10c0e100e19b3,0xf0e120e150e180e1,0xdf2e1725df11ca4d,0x954df5e182e1c41,0x625df080802b02b,0xbc41df2b3e8023df,0x80f3201e8c41df2,0x23a2a23fa3dfa203,0x31314a5df331012,0x33f75dfb75df30e,0xb34433c75df0b330,0x35df3535df133536,0xd35df2f25df3131e,0x31b36b3730b32232,0xf1ad16b0b32291f3,0x13e3df1fd3dfa16d,0xc24df5e12db2db0e,0xb5df70f110c24df1,0x1cc1cc170f70f11c,0x5df4e1774df874df,0xb0b733cccc1e1f3,0xccc32231bcccc1b7,0xe14e3df10bb1bb1c,0x17b5df0e12db2db0,0xdf11234df134df10,0xf130f4114d5df081,0x4df0e103f1510a0d,0xe1045df1c04df1c0,0xb0b70a0df0a0df1,0x31b0a0df0a0df1b7,0x1210a0df0a0df322,0xf12212115e3df122,0x9b5df0e15e211b3d,0x110f5df711d24df1,0xa4df21211b11b177,0x171d04df1045df17,0xc54df21e11b11b17,0xdf223df22f25df21,0x7722771b0cf22135,0x11b221b1b221b722,0x6e3df1e3df00e201,0xab5df03e20b3df22,0x1f5df7a35df409bf,0x2b54df51b1b57477,0xe2ba4df2aa4dfd0f,0x1b994df121b54df0,0x22771b230e291f1b,0xd4df9e1221b221b7,0x3b21b28b272d8f2f,0xdf3e1bb5df2e12e2,0xfb0df3e12f5df741,0x2e16a4df8a4df2e1,0x2e1fb0df3e1e04df,0x741df741df7c54df,0xf1bfb0dffb0df1b7,0xdfbc7173df22235d,0xb72271bfb0df7fb0,0xb16df1cd0e11b221,0xf5e17e3df10e3df1,0xb6ab6a42df60e4d,0xdf3e13a636ec66b6,0x20f11e24df0e1cb5,0x1150f0e150f0e1fb,0x5dfbe1584df684df,0xf6bab0b0bab1e114,0x1dfa35df36b50f50,0xb50fab50f0b6b39d,0xe2136b6b330b0b30,0x5df102fe212e3df0,0x1145df71b24df1f3,0x4df21b1b11b1b177,0x79a4df25a4df22c5,0x75e2d35df21e1b1e,0xe11e21bae20e71b7,0x2e05e15b1019b123,0xbb3e120202020202,0xe140e10c0e100e1,0xe120e150e1d11df,0x400e127e102e14c,0xbc4323df02050504,0x72245d11df4d11df,0xb1019b120e11b225,0x202022e01104e15,0xe1db5df3e120202,0xe180e140e10c0e10,0x102e14c0e120e150,0x8080702b00e127e,0xe1822872273e8a02,0xf121e15b1019b120,0x6bf21e4df1e1806d,0xe12e23b21b28b272,0xf0c1e100e18b5df3,0x1df0e1fb41e13f5d,0x18d5df21e150e140,0x83f2be179f114c1e,0xb7b51dfb51df71e1,0x5df1b401df401df1,0x1dfbc7423df2254,0x21b72271b401df74,0x3dfcd3df00e201b2,0xdf04e22b3df1e2dd,0xdf7745df409bfab5,0x1e251b1b574774f5,0x2a94dfd0f2d54df0,0x1e2392df89ff94df,0xa94df1210e2d54df,0x23df0e2645df1b1b,0x21b221b722771b24,0x20025b5b004c2002,0xe05b0125b009b4c2,0xb082025b04c204c0,0x5df2e04c2025b025,0x871c1c700492dfb4,0xf5d5dfa00a1e2a1e,0xca47008b2df7b2d,0xe21a52e858470c1c,0x208080702b04ca1,0xdf20822872273e8a,0xdf220023b3df0906,0x225ba83df009ba06,0xe0202020202022e0,0xdf400592dfe45df2,0xb6fb6f54211df211,0x164df1e2925df5,0x4001592dfbbe45df,0x40c211df0c211df4,0x1925df551eb6f554,0x5040404c164df1e2,0x55df205b6f0b6f,0xb6fbc4523df623df,0x1b22572245b6f4,0xc25b000e5b005c5b,0xe05b015b5b009b5,0x85b05b5b05c5b05c,0x5c5b05b5b05b5b0,0xf5df655df115df1e,0x1b2df792df692dfa,0xf3e82b1e990df2b0,0xdf755dfb35dfb25d,0xdf0884df264df6b1,0x9b9b5c5c25c1115,0x990df0c990df42b0,0x355df52e85842b0c,0xf212f2855df455df,0x2b02b0434df334d,0x23df0955df088088,0xdf2b990df2b3e88,0x3df0b06dfa01e899,0x9bc06df2a00a4b,0x40a2e0235b783df,0xdfa55df1330a050a,0xb55df0ed3177f565,0xdf540b0b40892df,0xdfe55df354c0df4c,0xdf10364df377f065,0x30c0b43002c32f55,0xdf34c0df6b53440c,0x50504041e0554c0,0xc0df0b4300f55df0,0x6b3340b354c0df44,0xdfd06df8c6d4df35,0xad4df8c5b3df8a3,0x583df9be06df28c,0xc2e4df28c5b683df,0xdc8c3d8c3d8ce8f8,0x7f8c205df8cdc8c,0x15df16feda12df8c,0x992dfbf5df465df2,0xdc3e3d014df2b2df,0x65dfc35dfc25df3e,0x984df464df8b1df6,0x73df2865df1215df,0xd43d0014df673df2,0xedc5dc43d0c3d0c3,0x65dfc55dfa55df52,0x3d0bf3df18b1df26,0x765df365df1edc1e,0xedc1e3d4edcad1df,0x5b3e011e040f001,0x109b011e040f02fe,0xe51e40e0a65df1e0,0x3e0564df6965df61,0xe050e050e040e04,0x45449e07f3df0e02,0x21025b02d201e54e,0x2d00225b5b002d2,0x2d2002020202005b,0xf022129b61325b00,0x31e82b60b606c65d,0xb00764df32d65df2,0x43005c2df37d5df4,0x83885340b0c30c0b,0x80802b00b1e058,0x332b222b33e83002,0xe5b00bb5b0038228,0x5b5b009bbb25b000,0x5b05b005b0bb001,0x5b5b0bb5b05b05b,0xfa92dfbb0315df1e,0xc0df6c0df400b92d,0x375dfe25df588546,0x9b0bb0864df9b1df,0x1b92dfa92dfbbbb,0xc6c0df0c6c0df440,0xf075df551e855440,0x20c1df2475df175d,0x504040483df383df,0xe23df0575df05808,0xdf46c0df4584884,0x5b5b00220085856c,0x200122009b0e2002,0x2202020202005b0,0xc92df675df1e022,0x3e23e82b1e8b2b,0xc0e242006c2df0e2,0x2214e280e250e20,0x3e8202080802b02b,0xdb2df9e0d16df5e2,0x1db2df0e033554e0,0xdfc33df050504040,0x1e400e75df2e0b33,0xe0e16df4532231e5,0xd92df0e011b5df16,0x402c2df1c2df3e0,0xd92df0d4f050504,0xe51e400085df0054,0x1e2db3df24532231,0xdf3df13b5df12020,0x2d35df2f25df1b1b,0x23df1e1b1e70e232,0xd73df2c73dfc0f2f,0x373df020f23df0e2,0xb2251b272247271b,0xdf4b5df00fe00e21,0xe92df085df00eb2,0x2545df964df2291f,0x50504040e0b94df2,0x504040083df2020,0x42244520dbf21e05,0xf1e0522552254224,0xe05b5df07fe0f16d,0xdf22645df1e51e44,0xf73df183dfae0c94,0x1e4544dbf2e053e0,0xeb3df02205225422,0x202020202022e02,0x40cb2dfe75df0202,0x40405e251b1b5477,0xdf22dbf251b01b50,0x5741b74283df2e73,0x6df010e01e21bae2,0x1bb01106fe010002,0x1514141011011001,0x40e00e1a64df1215,0x20e050e050e040e0,0x22e050042e02c0e0,0x52254221e45440e0,0xb5df010cfe080f00,0xa22a1e51e43e0106,0x50e050e040e043e0,0xe027e02c0e020e0,0xf0052254221e4544,0x2b5df010cfe0126d,0x1e40e0285df1e010,0xb64df22135df1e5,0x50e050e040e043e,0xe02c00108d5df21e,0x254221e45441e028,0x120203e2fb3df252,0xdf4cfdf3df13b5df,0xf0e2235df1b1b114,0xe21e1b1e70e2b64d,0x473dfc0f2133df11,0xe2133df1e2673df2,0x247271b473df0200,0x2c00221b2251b272,0xe082e02b6e05bbe0,0x105d5df012e02c5,0xe0a22a1e872b2b70,0x80e040e00c3e02a,0x73e82c0e020e050e,0xdf226df218228722,0xf23e4df10c3df9a3,0x53f220ce4df2d42d,0x2e23b21b28b27220,0x11214df11685df11,0x10214df11bb685df,0x211b1a6f171d01df,0xc64dfd64df1885df,0x7d01dfd01df770e1,0x2975df1b1ea6f1b7,0xcd01df47533df1e,0xea6f51b470cd01df,0x3df1e20975df51b1,0x1ba6f7a6fbc72c53,0xe07c001b221b7227,0x82e02b2e010e05bb,0x11e07f5df007c5e0,0x61e82b62b6001020,0xfe0f64df6985df,0xe050e080e040e00c,0xe2b3e85c2df0e020,0xaa3df326dfa11e81,0xaf8fa4e4df12c3df,0x6ba0ba1c230a2a03,0xf1b85df13aa3aeca,0xc3112e85df11314d,0x16b141f115f10b14,0xa85df03311e85df1,0xb15fed30a5f495df,0x6b41f41f6b15f0b0,0xf3a5f095dff85df3,0x5340b0c30c0b43eb,0xb0e156b41f341f6b,0x15f0b30b0e41f0b6,0xf36b41f6b315f30b,0xdf426df1d7d4df41,0xf5e4df1d3c3dfba3,0x1d7bff42df1d9e4d,0xd0f22df21d06f4df,0xdf1e9c1dfc1dfc21,0xf415df1d85f1d305,0xdf0a2df8f5df395d,0xdf1415dfd14df414,0xfd94df10a2df2795,0x35df1e9c1efcf94d,0x2df9cab1df595df3,0xf3e9c3efc68fedb1,0x5f695dfd75dfa75d,0xfc4fca43df733dfb,0x2e9c59c4fc0cfc0c,0x695dfc85dfa85df5,0xc3e9c1c52df0b5f2,0x25b080f201e9c1ef,0x2020202200223e0,0x2df995df02002002,0x314b6d5df4b1301a,0x1e82b0b0b2b434df,0x3bb1df22435df3,0x802b00b022009b4b,0x4384f30a95df2080,0x83885340b0c30c0b,0x2f51df233e80e058,0xbb01832823f51df3,0x1101101108fe0100,0x1812b12b10011bb0,0xe1374df1d95df18,0xe040e00c7e083e0,0x22df0e020e050e08,0xe02001e81e2b3e8e,0xe81e2b001020110f,0x20e025e086e01e21,0x20e020e020e020e0,0xf526df5e23e820e0,0x7fa69fbb0bb04c3d,0x5df815df61f61faf,0x5df1f14dfea2dfb1,0xdff14df514df011b,0x107b5df0474df1a5,0x1f01fea2df2a2df,0x1df14f933df2a5df,0xf01f54c6fc6f423f,0xbc6f43fc12df501,0xf6b01f01f6bc6f0b,0x4faa5df7a5df3a5d,0x1f01f0bf3c12df1,0xca3df626dfa8d4df,0x52dfa6e4dfa5c3df,0xa0ba1c230a2a03a0,0x61f3a61fa3aeca6b,0x4df2a2df01f515df,0x7f2b5dfe95df1351,0x6bc6f0b0bc6f0318,0xdf5a5df36b01f01f,0xdf03574df387f8a5,0x6f1309af8b5dff95,0x1f01f6bc6f0b0bc,0x9af9a5df6a5df36b,0xb0c30c0b43a33df3,0x56b01f301f6b5340,0xb0e01f0b6bed0bf3,0x1f036b6b330b0b30,0x51f6c3df0726df5,0x2b0251f00251f3e,0xf0051f051f050904,0xdf42e04a2df1b5d,0xf51ec4f545c0df5c,0xaf3b5dfe35df535d,0x5df00b84df674df3,0x404014a2df00bb1b,0x5b5df4b5df05050,0xc0df44b33dfc33df,0x4f55440c5c0df0c5,0xf4a5dfe95df551ec,0xede12df13af23b5d,0xc0df45c4f4c4ffd4,0x1c4f5c4f55c0df45,0xc3dfda3df826dfad,0xad152dfad7e4df17,0xd0ef1df2ad0df4df,0x1eccad70fad70f2a,0xb5df11ada2fad42f,0xb7b5df11714df117,0xf170f10714df11b,0x5df9b5df1cc1cc17,0xe1774df874df1bb,0xdfb75df3ecc1e70f,0x3dfed1dfab5dff75,0xc70f470fb43dfd3,0x2ecc5cc470f0c70f,0xab5df4a5dff95df5,0xccedf12df0ed1df2,0x926df1ecc1e70f3e,0xb0bb024b24b9c3df,0xc1f024df1c15df1b,0x45df1b1fb1f024df,0x1c84df03fc84df10,0x33dfec5dfb1fb1f1,0xdf05cf285df4cf0e,0xdf7773df873df573,0x1fb1f1b78c0df8c0,0x5df5a5df1a5df1bb,0x1b5df44f2232f28a,0x225cf2b5df3b5df,0xb1fb1fed44f43f02,0x8c0df48c0df8c0df,0xb1f5b1fb1f8c0df4,0xac3dfa26df11b1f5,0x915dfbb0bb02020,0x4dfec5df0e0fa2df,0x4df15cf79f89f197,0xf05f0a4df1a4dfe9,0x85df0f4ff4ffa2d,0xf4c43dfd4fc43df0,0x4ff4f54421df421d,0xa5df6a5df2a5df5f,0xf7b5df71f22caf29,0x21225cf8b5dfab5d,0x4f4ff4fed71f43f1,0x5f4f5421df4421df,0xbbc3dfb26df00f4f,0xa15dfbb0bb024b24,0xf124df0b2dfd15df,0xa4dfe94df124df59,0xcf0b2df46f0a4df2,0xdf973df573df8cf8,0xb7f11dff11df7773,0xdf3a5df1b8cf8cf1,0xf226f1dfaa5df7a5,0x8cf8cfed1bf43f1b,0x8cf5f11df4f11df4,0x206f1df3f1df8cf5,0x22020e05b025b02,0x220025b022025b,0xf00e200225b20022,0x1e81e705a2df3c5d,0xf210e212e2635df2,0x208808807070394d,0xb2002200f33df202,0xe272e24272e23e89,0xf0e210e082e25282,0x12200e20ee21dc3d,0x17171814df14c5df,0x122112112111b11b,0xdf2e21e1b1e74c21,0x7673df200e202043,0x72e24272e20e71b7,0xe11b2e2521b2e2,0x22020e05b025b022,0x220025b022025b0,0xe210225b200220,0xe21e87676065c5df,0x9b210e212a74df2,0x2002002008080707,0xe2723e8063df2002,0x82e252e28272e242,0x22e02ec3df0221e0,0x22002020202020,0x7406a2df6c5df022,0xb74df2e251b1b547,0x4040f94df210e212,0x20020051b01b50,0xe25741b742c21022,0x1b2e252e272e242,0x2022e015b02210e,0x2002200200200202,0x1817171017c5df12,0x4c21122112112118,0x3df2022080807070,0xe8163df200220014,0x282e272e24272e23,0x25b02200e182e25,0x20020020202022e,0x2df8c5df02200220,0xdf2e25885477407a,0x494df210e212c74,0x200200580850404,0x425848842c200220,0xe252e25272e242e2,0xe082]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w4,w3,w2,w1,w0,w5,w68],[w4,w3,w2,w1,w0,w5,w55],[w4,w3,w2,w1,w0,w68],[w4,w3,w2,w1,w0,w11,w13],[w4,w3,w2,w1,w53,w5],[w4,w3,w2,w1,w30,w5],[w4,w3,w2,w74,w0,w5],[w4,w3,w2,w48,w0,w5],[w4,w3,w2,w67,w0,w5],[w4,w3,w2,w20,w0,w5],[w28,w3,w155,w2,w1,w0,w5],[w28,w3,w12,w2,w1,w0,w5],[w19,w3,w170,w2,w1,w0,w5],[w19,w3,w12,w2,w1,w0,w5],[w3,w12,w32,w2,w1,w0,w5],[w3,w12,w2,w9,w1,w0,w5],[w3,w12,w2,w1,w0,w5,w11],[w3,w12,w2,w1,w0,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1178) (nx := stop_x_7) (decHints stop_P 1232 [0x2022e01fc3df0221,0x2200220022002020,0x417101ac5df12200,0x74df2112211511b1,0x5040404c2112211d,0x243df200220050,0x425741b742c20022,0xb2e25272e24272e2,0xdf1e20e11b2e2521,0xf2200e2000fe22d3,0x1e759f46f8cf615d,0x1e72f94df2e21e1b,0xb772673df2e23e1b,0x52e272e242e20e71,0xc26df210e21b2e2,0x20202022e014d3df,0x1df101dc5df12020,0xf12151c11df14165,0xf02050504040d74d,0x1df4c11dfbc4243d,0xf1e21b22572245c1,0xdf715df03fe25d3d,0x1e7b14dfaa2dfec5,0x283f2122d0f23e1b,0xe2023e1b1e72212,0x20e71b772c0f0e20,0x8d5df0e21b6e276e,0x3df0d26df2002122,0x2020202022e026d,0xdf40ba2dffc5df02,0xfbd5df54921df921,0xe74df22735df5c5,0x4343df0205050404,0x245921df45f5dfbc,0xe26df82f11b22572,0xf00ae4df017d3df0,0x82f05090402b008b,0x19f5df0d5df182f0,0xf141a01df1e14df0,0xf74df1ed5df15176,0xf0fd5df050504040,0x1df46f5dffd4443d,0x5a01df4a01df45a0,0x6df209f1df50e5df,0x2022e028d3df0f2,0x2df1d5df02020202,0xf701df540c0c40ca,0x84df22835df5701d,0x43df020505040401,0x5701df4701df0c45,0x41df5b01b2257224,0x5b0641df005b5b06,0x5b05b05b05b05b00,0x2d5df05b5b0641df,0x588540c0c40da2df,0x4df4af7e5df935df,0x8e5df05050404028,0xc458448844743df0,0xdfb90df185850c40,0xc2e019d3df0036,0x90df0b90df050904,0xf1410c1013d5df1b,0x4df1be5df151cb0d,0xce5df05050404038,0xf4cb0df0c4843df0,0xb0df50c40c45cb0d,0xf136dfcd1cb0df5c,0xd8e4df1ad3dfea3d,0xd0c0c005dfcd09fc,0x505dfcd50fcd50fc,0xdf14d5df1cde3fcd,0xf150f120f10c1c14,0xdf12f5df0f5df150,0xc0c775df584df684,0xc75df1e50f7c2df0,0x50f943dfaaf1f5df,0xf0c20f0c0e50f0c,0x115b02e11e50f0c2,0xfb41e1616df41e10,0x1df51e1516df51e1,0xdf1e1416df21e1b7,0xde105e12c4df3c4,0x2e11e54e45440cfe,0xf1e15c116f3df40f,0xfbfb1e1036df221d,0x1e1e26df0c0df1e1,0xf1e1c26df21e17d8,0xdf110114c4df5c4d,0xdf2e1221df3e1606,0x640f0d84df5e10c0,0x69640f62b040f40f,0x2b0640f640f640f,0x3df0506df090902b,0xdf2b0c0dfa0f945,0x21df2b221df2b90c,0x2e10c0df90c0df92,0xf0e1a16df0e15b2d,0x16dfe71df1e1f24d,0x101df0e1fbfb1e1b,0x1202fe14c113b0e1,0x3b20b2ab22d22d1e,0x3bab0b0bab2e23b2,0x32233b101df101df,0x101dfab101df0b3b,0xf2d2e1322332230b,0xf0e1826df0e18e3d,0x36df181df1e1034d,0x301df0e1fbfb1e11,0xf2e12d114c1180e1,0x22d2d1e127e1224d,0x3b23b28b2ab22d2d,0x1df3bab1c1cab2e2,0xc3ba22a3b301df30,0xa3b301dfab301df1,0xd16df11e0a22aa22,0xf3df010c2df726df,0xc2b05b2dfe16df0f,0xdb0dfdb0df92b1c1,0x80fa2280f0a22a9,0x22b080f80f280f02,0xfb02202e23b2928b,0xb2b751df0751df2b,0x9db0df0db0df980f,0x2b02b02cb53dfa8,0x3dfa202f16df2909,0xb0df2bdb0df1c9b5,0xb11fbba22aa22a9d,0xf524df11606df11b,0x924df5c524df924d,0x7d17d1e70df1bcf1,0x6ebb194df1926df1,0xf0e19ebb2bb5bbb2,0xde70dfbcfbcfe70d,0x1dfa26dfe16df3e7,0xcffbe70dfc53df0e,0xe7d87dfbe70df1eb,0x26df626df526df82,0xd22df26f28f1df2b,0x70dfbcfe70df3e7d,0xdf12f1f21e7dbcfe,0xb18b8b1724df1926,0x2113b3b13b3b18b8,0x1e8b0bfe24c0e211,0x6df2d53df2e21e3b,0xe23e3bb73df2e212,0x3b2e28b2e2fb28b2,0xf2c3f20e13b2e282,0xdf6b2dfa26df506d,0xdf2e21e3b1e8b824,0x210e2806df212294,0x8fe24a4df23a4df,0xe2f16df23e3b1e8b,0x2e2fb2e23e3b22c3,0xe23b2e282e28b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 274 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w114,w4,w3,w2,w1,w0,w5],[w39,w4,w3,w2,w1,w0,w5],[w34,w4,w3,w2,w1,w0,w5],[w31,w4,w3,w2,w1,w0,w5],[w15,w4,w3,w2,w1,w0,w5],[w8,w4,w3,w2,w1,w0,w5],[w10,w4,w3,w2,w1,w0,w5],[w10,w3,w2,w1,w0,w5],[w7,w4,w3,w2,w1,w0,w5],[w6,w4,w3,w2,w1,w0,w5],[w77,w4,w3,w2,w1,w0,w5],[w22,w4,w3,w2,w1,w0,w5],[w117,w4,w3,w2,w1,w0,w5],[w4,w28,w3,w2,w1,w0,w5],[w4,w19,w3,w2,w1,w0,w5],[w4,w3,w32,w2,w1,w0,w5],[w4,w3,w2,w9,w1,w0,w5],[w4,w3,w2,w1,w0,w5,w11],[w4,w3,w2,w1,w0,w5,w13],[w3,w12,w2,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 274) (nx := stop_x_8) (decHints stop_P 1978 [0x72df5b5b05b5b0,0x2df05b0d62df5b5b,0xdf5b5b0bbf05b038,0x85b5b0fb5b5b0541,0x9b209b5b285b5b0,0x9b209b0e05b025b,0x5b25b025b082025b,0xdf7007fecf09b5b2,0x2e3f1e87541df541,0x208080702b0a2f2,0xb1822872273e885f,0xf29b19b9b0b1df25,0xf47f1652df5b9a1d,0x482dfda1df17f152,0xb1f72dfca1df92f1,0xfb7ef0df1ef0df7f,0xf281b86f186f1b81,0xf95f2af21e2ffa1d,0xb2721af28a1df127,0xea1df12e23b21b28,0x86f171ef0df137f1,0xdf247f11b86f186f,0x1df5a1df6a1dffa1,0x1b7ef0dfef0df77a,0xfcf2257f1b86f86f,0x72271b86f786fbc7,0xb1c1df05b01b221b,0xdf5b8b1df09b09b9,0x72dfbb1df17f0552,0xc62dfab1df75f01,0xf0c1df4fb099f87f,0x4ff0df0e92dfff0d,0x12f580e0ffbff0df,0x96f596f0c92df96f,0x97f20a4f4af260f8,0x202022e026b1df0,0xdf4067f3af020202,0x96f96f54ff0dfff0,0x404077f229b1df5,0xaf287f0596f096f5,0xc45b1dff3f4b1df4,0x2257224596f496fb,0x72df5b5b05b5b01b,0x9b5b0362df5b5b02,0xb5b5b0001df5b5b0,0x5b085b5b085b5b0f,0x82df5b5b0292df5b,0xb05b05b5b09b5b08,0x5b5b09b5b09b5b05,0xb05b5b05b5b085b0,0xc1dfc7ffc1df09b5,0xdf001df2b0cc1dfb,0x6af0d1df1e82b001,0x802b02b0ec1df1af,0xe8dc1df07af08808,0x8001df2b001df2b3,0x9b19b9bdd7c5b11e,0x1152df5b0e1dfaaf,0xb19d04fb2f76fbaf,0xfbf0ff0f1f0ff0ff,0x810f10f110f10f81,0xf1392df6e1df8af1,0xf7c1682df4e1df92,0x9af18d1df7d1dfd7,0xc1dfbc1df7ced1df,0x10f7cf0f7cf0f7cc,0x7f7c1e1df7c10f7c,0x1df04fb2fbaf17c0,0xf1f0f1a5fad1df9d,0x7e1df110f110f1f0,0x2f1e10f1ef0fb5f1,0xf6d1df67f8e1df2,0x1df1e10f1ef0f3e1,0xc9b9b302df2c5bac,0x2df5b6f1dfcaf9b2,0xfbf1df8af4d1df05,0xf9f1dfb7f5af472d,0xb3da4f28fc2f162d,0xebd8bdfb3d1e66ff,0x3f1df99fd5ff7f82,0xe1dfee1df402df2c,0xd2cdc1df2c32f2cf,0x2cbd2cbd2c66f2c3,0xf1df2c85f2c7f1df,0xf1df6d1dfef1df8,0x5f1ebd3d66f66f3d,0x1df14ffcf18f08fc,0x1ebd3d66f66f3d1f,0xb1df28fc2fd5ff7f,0xf3d3ebd5b1dff3f4,0x1e5b01ebd66f3d66,0xf05b0582df05b09b,0xb5b0a1f5b5b0572d,0x85b5b085b5b0fb5,0xdf5b5b0492df5b5b,0x5b5b9b9b0e5b0672,0xb09b05b09b05b09b,0xb5b09b5b5b09b5b5,0x9b5b5b085b5b085,0xd1dfc02df09b5b5b,0xf1e82ba1fa1f2b07,0xb02b034f95fdaf38,0xe1df0e02df080802,0xe8a1f2ba1f2b3e8e,0xdf5b412df5b0e9b1,0xb85b4d5ba1f5b112,0x212df5b612df5b85,0x4df5f8d1df58f48f,0xdf860df84da1fa1f,0xf27feaf012df8860,0xdf84da1fa1f4d06,0xfaf312df8860df86,0xdfa1f8fe1df6b1df,0x4da1f4d8a1f4d860,0x860df8860df8a1f,0x6f1bf5b09b09b05b,0xdf4fb076fed09d1,0x4f580fb4bb0df0bb,0x2dff12df085b4f0b,0xdf71f75f0592df52,0xcf5f0922df5c0372,0x5c05090402b2e05,0x9d1df16f1bfed05c,0xdfbb0df4a5fad1df,0xf44f5b4fb4f54bb0,0x4f50404043f37f68,0x1df0722df05b4f0b,0xdf45b4f4b4ffd40f,0x4f5b4f5bb0df4bb0,0x9b4c9b4c5b702dfb,0xe2f98f64f5bd22df,0x2df63ff12dfe12df,0xf132dfb7f7c1df78,0xbfc1e93ffbfc262d,0xf54f53f82e8d88df,0x6f34f3bf4c26f52,0x4cec1df4ce22df4c,0xc8d4c8d4c93f4cfc,0x78f4ca2f4cf22df4,0x3f93ffc43fb5f88f,0x64f54f53f1e8dfc9,0x1df5a1df6a1df98f,0x1e8dfc93f93ffc7a,0x4f77f74f2bf432df,0xf93ffc3e8d1f1df1,0xb03e8d93f93ffc93,0xf05b19b5b1a1f5b5,0x5b1642df05b1982d,0xb1fb5b5b1b11df5b,0xf5b5b185b5b185b5,0x5b5bb8f5b5b1692d,0x5b05b2e05b15b09b,0xc8f15b05b05b05b0,0x181812b1b11df101,0x802b02b026f1d8f,0x3e83f1df0a42df08,0xe8b11df2bb11df2b,0x772df5b5b05b5b01,0x5b09b5b036f5b5b0,0xe5b0f92dfdf0df0e,0xb5b085b5b0e0ffb0,0xb5b0792df5b5b085,0x5b5b09b5b0542df5,0xb05b05b05b09b5b0,0xb5b09b5b05b05b05,0x1df9afd42df6bf05,0x54df0dfdf0df40ed,0xdf8a1dff8fe8f588,0xdf05808504040e22,0xdf458488432f0f42,0x5b08585df0df4df0,0xf25b0872df25b05b,0xf05b0a82df05b0d2,0xb25b0441df25b05b,0x9b5b2825b0825b0f,0x5b09b0025b09b20,0x5b09b5b220202020,0xf2b01e1df8bf05b2,0xbf1e82b441df441d,0x802b02b0f22df227,0x22b3e87f1df02080,0x2df9b05b182288b2,0x10bfc12df5b09b2a,0x148f03a2df40f19b,0x2b00fc1df006bf0,0xaf140f040f050904,0xdf4fb1b4fed010fb,0xdf10a2df7b0dfe52,0x81e0ffb7b0df47b0,0x76f1d92df76f9bf5,0x52df73f160f876f5,0xa92df892dfc52df9,0xf81f4bff32df17f1,0xdff52df852df042d,0x7b0df1ed0baf1062,0xf1a52df15176f141,0xb52df05050404078,0x76f476ffd48f1df0,0x6f57b0df47b0df45,0xa2df9b2d5b176f57,0xfa12df5b912df9b4,0xf5a2df2d19b1b12d,0x1df2de8f1012df38,0xcc2d20f2d20f2d0d,0xde3f2d7bf2d52f2d,0x62df73f186f47f12,0xfa22df8af1e82df5,0xfa62df20ffb1b22d,0xffb0e20f11a2df20,0xcc52f152f52f81e0,0x1662df18d54f53f8,0x152f120f120f144f,0x62df962df762dfcc,0x1e20f54f53f47f1b,0xf462dfcc52f52fcc,0x2fccc5f9b1df862d,0xc52fcc1e20fcc1e5,0xdf06a2df80f052fc,0x5b09b05b080f312,0xf05090402b2e09b,0xdf972df73f080f08,0x12df0e7fce1dfd82,0xb0df4022fa72df0f,0xf599f99f548b0df8,0x432df57fabf462d,0x8b0df4fb096f87f,0xf099f580fb48b0df,0x4040bdd5ff7f8599,0xdfd72dfc72df5050,0xfd4d5ff7f87f0e72,0xf48b0df4599f499f,0xbc8f99f599f58b0d,0xbb58fc02df7a2dfb,0xb09fbbc7fbbd42df,0x9bbb5b5c1df9bbb5,0x9dbb9dbb30fbb30f,0x52dfbbecfbb8bfbb,0x4fb2f062dff52df8,0x16fb4f1bf16f1bf0,0xdf662df1e9d1e30f,0xfb2f88fea1dff82,0x2df3e9d1e30f04f1,0xfef1df3af092dfa7,0x9d89dfb2e30ffb30,0x2dfc82dfb82df82e,0xfa7f3c1df992df19,0x1e30f3e9db7f8c1d,0xafdaf46f2d8f1e9d,0xb28b2726af2f8f2e,0x25b29b25b3e23b21,0xe1dff82dfa52df9b,0x7e80dfe80df768f7,0xdf762df1b1ee2f1b,0x4ffa1df2b62df962,0xdf798f8d64f98f6,0xe2fe2f1b7e80dfe8,0xf08f2b92df2abf1b,0x2df2182df282df18,0xfbc7e5f24f75f299,0x2e80df271be2f7e2,0x2e80df2fb7e80df7,0xb2e2f21be80df7fb,0xf1b82e2f281be2f1,0xa42dffa1df86f2e2,0xf2fafe02df9a2df2,0x1b28b2727af2f42d,0xb25b29b25b3e23b2,0x8e1df092dfb52df9,0xab0dfab0df7722df,0x862df1ba4fa4f1b7,0x2df74f2bf2b92df2,0x2f2992df2e62dff6,0xfab0df7c32dfa8f9,0xdf1b1ea4f1b7ab0d,0xaf2e72dfd72dfc72,0x728fbdc2f28fc2f4,0x772271ba4f7a4fbc,0xb0df7fb2ab0df2fb,0x82a4f281b1b221ba,0x1f9b4af96f2a4f1b,0xd7f7a2df3a2df9ba,0xb0df9b0dffb922df,0x2df7d6cf6cf7dfb9,0xfe9b3bf2af46f5a,0xdfb9b0df9b0dffb0,0xdf6a2df7d6cf6cf7,0x6cffb402df97f9a2,0xb0dffb7d6cffb6cf,0xf7d6cf7d9b0dffb9,108]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10:=[[w4,w3,w2,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 48 [0x9b17fecf57f9b95f,0xf9be0f9b85f9b27f,0x7f9b60f9b60f9be0,0x1df5a1df9b92f9b3,0x60f1ee0f1afa2f8a,0xf75f9a1df6a1df1e,0xa1df1e60f1ee0ffc,0xf3e60fe3f07f47f7,0x1e60f1ee0]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18446674614673129678
def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 9) (p2 := 25) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129120__k13

theorem PEqualNP.Outside.V_meta_129120__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674614673129678 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674614673129678 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129120__k13.upper, PEqualNP.Outside.V_meta_129120__k13.lower⟩
