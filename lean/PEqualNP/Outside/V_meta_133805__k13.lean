import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133805__k13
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
def q8e (vs:LN) (w vi vj:Nat) (ng:B) (r:Nat):Nat:=let q:=q8 vs w r;Nat.lor q (if q.testBit vi^^ng then Nat.pow 2 vj else 0)
def r3e (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w vi vj:Nat) (ng fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&Nat.blt vj 6&& !(vs.contains vj)&& !(m6 w vj)&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8e vs w vi vj ng r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSliceEq {u R T E R' E' G d L vs w vi vj ng fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3e u R T R' G d vs w vi vj ng fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3e,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,w6⟩,vj6⟩,vjn⟩,wjv⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr vjn;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r0e:∀ r,q8e vs w vi vj ng r<64:=fun r=>by unfold q8e;change Nat.lor _ _<2^6;exact Nat.or_lt_two_pow (r0 vs w r w6 fun v hv=>R6 v (hvs v hv).1) (by split;exact Nat.pow_lt_pow_right (by decide) vj6;decide)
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
 let f:a4->a4:=fun r=>⟨q8e vs w vi vj ng r.val,r0e r.val⟩
 have hne:∀ r i,i≠vj->(q8e vs w vi vj ng r).testBit i=(q8 vs w r).testBit i:=fun r i hi=>by unfold q8e;rw [n3,q9,decide_eq_false hi,baf,bof]
 have hvjn:vj ∉ vs:=decide_eq_false_iff_not.mp vjn
 have heq:∀ r,(q8e vs w vi vj ng r).testBit vj=((q8 vs w r).testBit vi^^ng):=fun r=>by unfold q8e;rw [n3,r1 vs w r vj hvjn,wjv,bfo,q9,decide_eq_true rfl,bat]
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases ivj:i=vj
  · subst ivj
    by_cases ivi:vi ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp ivi;obtain ⟨j6,jR⟩:=hR' j hj
      have hb:∀ r:a4,c1 (f r) (m4 (m9 i))=(c1 r (m4 (m9 j))^^ng):=fun r=>by rw [n1,n1,o5 ⟨i,i6⟩ (f r),o5 ⟨j,j6⟩ r];exact (heq r.val).trans (by rw [r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2])
      cases ng
      · rw [show q3 f (h8 (m4 (m9 i)))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;simpa only [Bool.xor_false] using hb r];exact .inl (m3m (m3m jR))
      · rw [show q3 f (h8 (m4 (m9 i)))=f6 (h8 (m4 (m9 j))) from funext fun r=>by change c1 (f r) _ = !(c1 r _);simpa only [Bool.xor_true] using hb r];exact h1 (.inl (m3m (m3m jR)))
    · exact .inr (.inl ⟨w.testBit vi^^ng,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),heq r.val,r1 vs w r.val vi ivi]⟩)
  · by_cases iv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
      rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r,hne r.val vs[j] ivj];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
      exact .inl (m3m (m3m jR))
    · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),hne r.val i ivj];exact r1 vs w r.val i iv⟩)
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
def g_bank:=gB [0xffffaaaaffffaaaa222222222222222200f000f000f000f0cc00cc00cc00cc00aa00aa00aa00aa0033003300330033008888888888888888ffffffffff00ff00,0xffccffccffccffcc77007700770077005500550055005500dd00dd00dd00dd00c0c0c0c0c0c0c0c000cc00cc00cc00cc00aa00aa00aa00aaa0a0a0a0a0a0a0a0,0x3333333333003300ff22ff22ff22ff22ff000000ff000000ffffccccffffcccc7777777777007700444444444444444444cc44cc44cc44ccf000f000f000f000,0xf000f000f000f00eeeeeeeeeeeeeeeeffffffffaa00aa00cccccccccc00cc00eecceecceecceeccbb00bb00bb00bb0022aa22aa22aa22aa88aa88aa88aa88aa,0x33cc33cc33cc33ccaaaaaaaaaa00aa000000ff000000ff00ffffff00ffffff008800880088008800ffaaffaaffaaffaaaa22aa22aa22aa22ffffffff33003300,0x2a2a2a2a2a2a2a2ad0d0d0d0d0d0d0d05555555555005500f030f030f030f030c0ccc0ccc0ccc0ccffffffffcc00cc00bb88bb88bb88bb883030303030303030,0xff44ff44ff44ff444c4c4c4c4c4c4c4cb0b0b0b0b0b0b0b0ffc0ffc0ffc0ffc0f050f050f050f050ffa0ffa0ffa0ffa0f0f00000f0f000008080808080808080,0xffffffff77007700cc44cc44cc44cc440f0f00000f0f000000ff000000ff0000aa0aaa0aaa0aaa0affffffff8888888800c000c000c000c000a000a000a000a0,0xff88ff88ff88ff88cc0ccc0ccc0ccc0c00880088008800880fff00000fff0000f0f0c0c0f0f0c0c0f0ff0000f0ff0000ffffffff0000ff002200220022002200,0x88cc88cc88cc88ccffffffffdd00dd00bbaabbaabbaabbaaffffffffff88ff88cc4ccc4ccc4ccc4caa2aaa2aaa2aaa2af0c0f0c0f0c0f0c055aa55aa55aa55aa,0xaaaa0000aaaaee22ee22ee22ee227070707070707070ffff00ccffff00ccaaaa8888aaaa88880f00ff000f00ff0000ff00cc00ff00cc0fff0aaa0fff0aaa,0xaaaaaa00aaaaaa004444444444cc44cceeeeeeeeeecceeccccffccffcc00cc006666666666666666aa88aa88aa88aa880c0c0c0c0c0c0c0c3333330033333300,0xffffffffffffff000000000000aa00aa00f0f0f000f0f0f0ffffeeeeffffeeeecc88cc88cc88cc888888888888aa88aa2222222222aa22aaffffffffffccffcc,0x50505050505050500a0a0a0a0a0a0a0afcfcfcfcfcfcfcfc0000cccc0000ccccddccddccddccddcc332233223322332233aa33aa33aa33aa0000ffff0000ff00,0xb000b000b000b000d000d000d000d000ee00ee00ee00eeffaaaaaaffaaaaaaf000ff00f000ff0050f050f050f050f03f003f003f003f008f008f008f008f00,0x2a222a222a222a22eeaaeeaaeeaaeeaa33ff33ff330033000000000000cc00ccdddddddddd00dd00cceecceecceeccee00ff00ff0088008877aa77aa77aa77aa,0xff00aa00ff00aaff00aa00ff00aa00fafaeaeafafaeaeafcccfcccfcccfccc0f0f0a0a0f0f0a0aff30ff30ff30ff30fff0fff0fff0fff05f005f005f005f00,0x88c888c888c888c8e0e0e0e0e0e0e0e0c0eac0eac0eac0eaa0eca0eca0eca0ecfafaaaaafafaaaaafaaafaaafaaafaaafff0f0f0fff0f0f0ff0f0000ff0f0000,0xffffffffbb88bb88ffff8888ffff8888ddaaddaaddaaddaaeeeeeeeeee22ee22bbbbbbbbbb88bb88ccfcccfcccfcccfcaafaaafaaafaaafa88a888a888a888a8,0xff00ee00ff00eef0f0e0e0f0f0e0e0c0f0c0f0c0f0c0f0a2a2a2a2a2a2a2a2fafafafafafafafa55cc55cc55cc55cc33333333220022002222222222002200,0x66cc66cc66cc66cc77ff77ff77007700aaeaaaeaaaeaaaeaccecccecccecccec44f444f444f444f422f222f222f222f2f000f0f0f000f0f0fff00000fff00000,0x88888888880088008888888888cc88ccddddddddddccddccffffffff880088003333333333333300aaaaaaaaaaaaaa00ffffffff220022002288228822882288,0xc4c4c4c4c4c4c4c4f4f4f4f4f4f4f4f4f2f2f2f2f2f2f2f2aaaa2222aaaa22223333222233332222cccccc00cccccc000000ffaa0000ffaaee00ee00ee00ee00,0xf0fcf0fcf0fcf0fc80888088808880880808080808080808f8f8f8f8f8f8f8f8eac0eac0eac0eac0cfcccfcccfcccfccf700f700f700f7008a8a8a8a8a8a8a8a,0xf0ffc0ccf0ffc0cc0fff0ccc0fff0cccaaa0aaa0aaa0aaa0a8a8a8a8a8a8a8a8a000a000a000a000ecececececececec2a0a2a0a2a0a2a0aa0aaa0aaa0aaa0aa,0xfff0ff00fff0ff00afffaaaaafffaaaafaeafaeafaeafaeaf0000000f00000000000faaa0000faaa0f003f000f003f00fcffccccfcffccccf000f030f000f030,0xffd0ffd0ffd0ffd08808880888088808f010f010f010f01000e000e000e000e0ffe0ffe0ffe0ffe0ff00f000ff00f000ffccccccffccccccfcfcccccfcfccccc,0xddffddffdd00dd009900990099009900ff66ff66ff66ff6600300030003000300050005000500050f040f040f040f040ffb0ffb0ffb0ffb0f020f020f020f020,0xffffbb00ffffbb00cccccccccc44cc44ffffffffff22ff2222ee22ee22ee22eecccccccccceeccee77777700777777007744774477447744ffff2200ffff2200,0xffff4444ffff4444888888aa888888aa555577775500770088228822882288221144114411441144bbeebbeebbeebbeebbbbbb00bbbbbb000000bb000000bb00,0x5500770055007700ff330000ff330000aaeeaaeeaaeeaaeeffffffffaa88aa88cccc4444cccc4444cccceeeecccceeeecccc8888cccc8888ccaaccaaccaaccaa,0x7878787878787878babababababababaaeaeaeaeaeaeaeae8c8c8c8c8c8c8c8cdcdcdcdcdcdcdcdccecececececececeffffffffaaaaaa00ffffffffaaaa8888,0xb3a0b3a0b3a0b3a080cc80cc80cc80cc4ccc4ccc4ccc4cccb300b300b300b3004c004c004c004c008f888f888f888f887f007f007f007f0040cc40cc40cc40cc,0xc000c000c000c0004c444c444c444c4480aa80aa80aa80aa2aaa2aaa2aaa2aaad500d500d500d5002a002a002a002a008c0c8c0c8c0c8c0ccacacacacacacaca,0xf000a000f000a000cfffceeecfffceeef000f010f000f010f0ffe0eef0ffe0ee0fff0eee0fff0eee0f3f0a2a0f3f0a2af3f0f3f0f3f0f3f0cf00cf00cf00cf00,0xf000f050f000f05000f050f000f050f0f000f500f000f5000f005f000f005f00f0ffa0aaf0ffa0aaff0faa0aff0faa0afff0aaa0fff0aaa0fffffaaafffffaaa,0xf0fff000f0fff000cfffcccccfffccccf0f00030f0f00030f0c0ffccf0c0ffcc0f0cffcc0f0cffcc0f3f00000f3f0000ff303030ff30303000ff003000ff0030,0xfffff000fffff0000000ffcc0000ffccffff3030ffff3030f0f0a0a0f0f0a0a0faffaaaafaffaaaafff000f0fff000f0ffafaaaaffafaaaafffaaaaafffaaaaa,0xf0f00000f0f0fffff0f0fffff0f0aaffaaaaaaffaaaaf0f000f0f0f000f0f0f0f000f0f0f000afafaaaaafafaaaaff000f00ff000f0000ff00f000ff00f0,0xcc3ccc3ccc3ccc3caa5aaa5aaa5aaa5a22e222e222e222e244e444e444e444e45454545454545454eaeaeaeaeaeaeaea3232323232323232c8c8c8c8c8c8c8c8,0xa020a020a020a020cc80cc80cc80cc80004c004c004c004cff4cff4cff4cff4cee0eee0eee0eee0ef070f070f070f0700080008000800080ff80ff80ff80ff80,0xa8a0a8a0a8a0a8a50d050d050d050d0aa80aa80aa80aa80ff2aff2aff2aff2a002a002a002a002a0c8c0c8c0c8c0c8c30b030b030b030b0c040c040c040c040,0xffff2222ffff2200ffffffff99009900f0a0f0a0f0a0f0a0ff50ff50ff50ff5022a222a222a222a2445444544454445444c444c444c444c42232223222322232,0x2222222222ee22ee777777777777770077777777774477440000777700007700ffff7777ffff770088ff88ff88008800ffffffff000077006666666666cc66cc,0x88448844884488441122112211221122ddeeddeeddeeddee4488448844884488ccffccff8800880077cc77cc77cc77ccbbbbbbbbbbbbbb00ffffffff0000bb00,0xffff7700ffff7700ffffffff0088008888888888888888aa3333333333cc33ccbb22bb22bb22bb22bbccbbccbbccbbcc11cc11cc11cc11cc3377337733003300,0xffffffff0000aa00ffff44ccffff44ccbbbbbbbbbb00bb00ffffffffbb00bb00eeeeeeeeee00ee00ffffffffee00ee0000000000770077000000770000007700,0xcc00dd00cc00dd0033ff22aa33ff22aaaaff88ccaaff88ccffffffffcc88cc8855ff44cc55ff44ccaa008800aa008800aaccaaccaaccaacccccccccc88008800,0xaa00aa22aa00aa22ffffffffff00cc005555555544004400aaaaaaaa88008800ffffffffff0055003300332233003322cc00cc88cc00cc88cc00ee00cc00ee00,0xffff0000ffff00ccaaaaaaaaaa22aa22aaaaaaaaaa88aa88eeeeeeeeeeaaeeaa8888aa888888aa88ffffffffff003300aa00aa88aa00aa885500dd005500dd00,0xffffcc00ffffcc00ff005500ff005500ff00ffaaff00ffaa0000aa000000aa00ffffaa00ffffaa000022002200220022cccccccccccccc00bbbbbbbbbbaabbaa,0xcccc00cccccc00ccccccffccccccffccaaaa00aaaaaa00aaff003300ff003300ff00ffccff00ffccff00cc00ff00cc005544554455445544]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x7e7e7e7e7e7e7e7e
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[1,2,3,4,5,6],[0,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4,8,16,32,64]
def s0_QM:List Nat:=[1,0x80]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 3 4 0x555 0xfff s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s0s:=Packed.states g_in3 g_bank 9
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 15 [0x1710fe84e43f634db2c8df90fb85bc3ea2d372097505b45c0b58778099]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
def s0_x_2:=toC256 s0_d_2
def s0_d_3:=s0s 12 [0x1401660db0581be0dd09b820120181e004f]
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nx:=s0_x_2) (s0h 12 3 [0xd0340d]) s0_cfg s0_l_2 rfl (by decide+kernel)
def s0_x_3:=toC256 s0_d_3
def s0_d_4:=s0s 1 [63]
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nx:=s0_x_3) (s0h 6 3 [0]) s0_cfg s0_l_3 rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 5:=lowSearch s0_B s0_l_4 (by decide+kernel)

def s1_T:Nat:=0xacacacacacacacac
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[2,3,5,7],[0,1,4,6])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[4,8,32,0x80]
def s1_QM:List Nat:=[1,2,16,64]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 15 16 0x1111 0xffff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 9
def s1h:=Packed.hints s1_code
def s1_d_2:=s1s 1 [63]
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nx:=[]) (s1h 0 3 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 3:=lowSearch s1_B s1_l_2 (by decide+kernel)

def s2_T:Nat:=0x6666666666666666
def s2_R:List Nat:=[0,1]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2],[0,3])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[2,4]
def s2_QM:List Nat:=[1,8]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 3 4 5 15 s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in2 g_bank 9
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [31]
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 3:=lowSearch s2_B s2_l_2 (by decide+kernel)

def s3_T:Nat:=0x6aec6aec6aec6aec
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xcc00cc00cc00cc00,3,[0,2],false):=mkSlice (w:=10) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xf000f000f000f000,3,[0,1],false):=mkSlice (w:=12) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false):=mkSlice (w:=1) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xcc00cc00cc00cc00,3,[0,2],false),(0xf000f000f000f000,3,[0,1],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
def s3_C:=uC [0x20840c40481847881a0310f08340620040c2048188190310520620c40c4088184190300f10740620e40c208818401030060080080013]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[2,3,5,6,7,9,11,13,14],[0,1,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[4,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def s3_QM:List Nat:=[1,2,16,0x100,0x400,0x1000,0x8000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 19 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (66,8) else (64,8)) else (bif bt v 7 then (61,8) else (60,8))) else (bif bt v 6 then (bif bt v 7 then (59,8) else (29,8)) else (bif bt v 7 then (22,8) else (15,8)))) else (bif bt v 5 then (bif bt v 6 then (65,7) else (40,7)) else (bif bt v 6 then (34,7) else (33,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (32,7) else (23,7)) else (bif bt v 6 then (10,7) else (9,7))) else (bif bt v 5 then (bif bt v 6 then (8,7) else (7,7)) else (65540,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65539,6) else (65538,6)) else (65542,5)) else (bif bt v 4 then (65541,5) else (65536,5)))) else (bif bt v 2 then (bif bt v 3 then (65544,4) else (65537,4)) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s3s:=Packed.states g_in4 g_bank 9
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 13 [0x3fcd35831ca7c1a2bc8c9feb17c359418e362aee412b58ab49c028ba9c28b5ccab477fd7]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=[]) (s3h 2 22 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
abbrev s3L4:=LevelN true s3_T 4
theorem s3g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s3_T 3 19 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16 s3_x_3 Wp hs=true):s3L4 Wp:=levelStep_fast (nx:=s3_x_3) hs s3_cfg s3_l_3 rfl h
def s3d4_0:=s3s 32 [0x21f31ce34bbe6288669630620729f2a21014f8343e1882027cd82c7c2208d8b704881c7eb025b5f440a3e80e21f27a23b8c711ef88ab2cd5ddedf9c2091e55af6975cd3d3904bb018faf3812e0af3d]
set_option maxHeartbeats 0 in
theorem s3l4_0:s3L4 s3d4_0:=s3g4 (s3h 30 22 [0x53a369d3ecd241322579dade7d416]) (by decide+kernel)
def s3d4_1:=s3s 26 [0x3fcab2fab67f88747d3b6ec18f886053e1b10c885c7debac9ebfa39c65e1af2ec2a17710987c31caa77c9e5936203223e2e112c977ceb105783df]
set_option maxHeartbeats 0 in
theorem s3l4_1:s3L4 s3d4_1:=s3g4 (s3h 37 29 [0x13d449904c9f5c78be10a7dddc0e63c8ee2c00f8eb829]) (by decide+kernel)
def s3_d_4:=(s3d4_0++s3d4_1)
theorem s3_l_4:s3L4 s3_d_4:=(LA s3l4_0 s3l4_1)
def s3_x_4:=toC256 s3_d_4
abbrev s3L5:=LevelN true s3_T 5
theorem s3g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s3_T 4 19 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16 s3_x_4 Wp hs=true):s3L5 Wp:=levelStep_fast (nx:=s3_x_4) hs s3_cfg s3_l_4 rfl h
def s3d5_0:=s3s 32 [0x8883464f963755d6f1f7c8815c22085f2cd0b2b8620bae104051870d6c4614825c07c8810b342c091c04711c05191a2ad17b45e412380b03f]
set_option maxHeartbeats 0 in
theorem s3l5_0:s3L5 s3d5_0:=s3g5 (s3h 206 22 [0x2cf0cf07e32905391cd664bf61b7b142cdb2ecb9c56c14d67535e41089160a2f589ca6111ca34514a71094bc28bc50885a36cea28439419e29e927dc534098e5159d730927cf65283f0f287ac3cad0a2f426bd28900ce5052b275a1ba93389e2b9d4]) (by decide+kernel)
def s3d5_1:=s3s 32 [0x7eb167dee9d9f88cbb03f602fe5dfb0816a3e21f24421051eb882c1390c4870b1c690f870b5e4fbe440d0a2084f2c191a3948330e889f]
set_option maxHeartbeats 0 in
theorem s3l5_1:s3L5 s3d5_1:=s3g5 (s3h 179 34 [0x5b2012c64171b61004a198228010c6cd801a8c098e0092322872280c9cc153219e85b2ff80341920048197f285b080238cc6f29e7c0461bf8e77183006638bd7e7ea0228c0441f6128220aac1b00431dd9d32115806432200e8613ff00623de6b7c7f00fc7051bb003e1d17e0180e242170ff7c2cb8a5]) (by decide+kernel)
def s3d5_2:=s3s 5 [0x1f758faea6d811d9f]
set_option maxHeartbeats 0 in
theorem s3l5_2:s3L5 s3d5_2:=s3g5 (s3h 29 38 [0x8045180703804f1d701386100883201b8eb8a0268c84c0049180260c516c]) (by decide+kernel)
def s3_d_5:=(s3d5_0++(s3d5_1++s3d5_2))
theorem s3_l_5:s3L5 s3_d_5:=(LA s3l5_0 (LA s3l5_1 s3l5_2))
def s3_x_5:=toC256 s3_d_5
def s3_d_6:=s3s 18 [0x3e028206100080a03c040a00b306d82c0900c0dd0400c009f]
set_option maxHeartbeats 0 in
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nx:=s3_x_5) (s3h 219 22 [0x82e38b52b8b8dd7a2ca106c9425d874b2c72de8d60be7cb9f0f8917a2ca1026b0db4241514b7f4e70b8dac2be504e8cd4246576787e84720a9365a286ec699b32145c5df53b788820e9a42874c8e8bd757f7b25208ba28b2ca169509a12b782520ae8a16cbbb2e9]) s3_cfg s3_l_5 rfl (by decide+kernel)
def s3_x_6:=toC256 s3_d_6
def s3_d_7:=s3s 1 [0x7f]
theorem s3_l_7:LevelN true s3_T 7 s3_d_7:=levelStep_fast (nx:=s3_x_6) (s3h 11 22 [0x2eeeeeeee95]) s3_cfg s3_l_6 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 8:=lowSearch s3_B s3_l_7 (by decide+kernel)

def s4_T:Nat:=0x3ceeffea3ceeffea
def s4_R:List Nat:=[0,1,2,3,4]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,2,18)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x5555555555555555,8,[1,3,2,4],false):=mkSlice (w:=0) s4_B s3_B s3_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x5555555555555555,8,[1,3,2,4],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[1,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,26,27,28,29],[0,2,4,16,20,24,25,30,31])
set_option maxHeartbeats 0 in
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000]
def s4_QM:List Nat:=[1,4,16,0x10000,0x100000,0x1000000,0x2000000,0x40000000,0x80000000]
def s4_C16:=toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 0x1ff 0x200 (ofL [0x40201008040201,0x201008040201008,0x8040201008040,0x40201]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffff]) s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in5 g_bank 9
def s4h:=Packed.hints s4_code
def s4_d_8:=s4s 1 [0xff]
theorem s4_l_8:LevelN true s4_T 8 s4_d_8:=levelStep_fast (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 7) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L:LowN true s4_R s4_T 9:=lowSearch s4_B s4_l_8 (by decide+kernel)

def s5_T:Nat:=0x1ff0f1a01ff0f1a0
def s5_R:List Nat:=[0,1,2,3,4]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,4,20)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x3333333333333333,8,[2,3,4,0],false):=mkSlice (w:=0) s5_B s3_B s3_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x3333333333333333,8,[2,3,4,0],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[5,7,8,12,13,14,15,20,21,22,23,24,25,26,27,28],[0,1,2,3,4,6,9,10,11,16,17,18,19,29,30,31])
set_option maxHeartbeats 0 in
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[32,0x80,0x100,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000]
def s5_QM:List Nat:=[1,2,4,8,16,64,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x80000,0x20000000,0x40000000,0x80000000]
def s5_C16:=toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in5 g_bank 9
def s5h:=Packed.hints s5_code
def s5_d_8:=s5s 1 [0xff]
theorem s5_l_8:LevelN true s5_T 8 s5_d_8:=levelStep_fast (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 7) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L:LowN true s5_R s5_T 9:=lowSearch s5_B s5_l_8 (by decide+kernel)

def s6_T:Nat:=0x6868686868686868
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s6_B s2_B s2_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s6_B s2_B s2_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s6_B s2_B s2_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1],false),(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[3,5,6],[0,1,2,4,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[8,32,64]
def s6_QM:List Nat:=[1,2,4,16,0x80]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 3 31 32 0x421 0x7fff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65544,5) else (65539,5)) else (65541,4)) else (6,3)) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s6s:=Packed.states g_in3 g_bank 9
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 1 [0x588023e]
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nx:=[]) (s6h 2 6 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl (by decide+kernel)
def s6_x_2:=toC256 s6_d_2
def s6_d_3:=s6s 7 [0x178796209f60f2cac8025a558c0f]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=s6_x_2) (s6h 8 6 [0x1ce10]) s6_cfg s6_l_2 rfl (by decide+kernel)
def s6_x_3:=toC256 s6_d_3
def s6_d_4:=s6s 3 [0x2c08004f]
theorem s6_l_4:LevelN true s6_T 4 s6_d_4:=levelStep_fast (nx:=s6_x_3) (s6h 28 6 [0x1e42e1bb312279187c866]) s6_cfg s6_l_3 rfl (by decide+kernel)
def s6_x_4:=toC256 s6_d_4
def s6_d_5:=s6s 1 [63]
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nx:=s6_x_4) (s6h 8 6 [0x8499]) s6_cfg s6_l_4 rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 6:=lowSearch s6_B s6_l_5 (by decide+kernel)

def s7_T:Nat:=0x3cc83cc83cc83cc8
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x5555555555555555,6,[1,2,3],false):=mkSlice (w:=0) s7_B s6_B s6_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x5555555555555555,6,[1,2,3],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[3,6,7,10,11,12,13],[0,1,2,4,5,8,9,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[8,64,0x80,0x400,0x800,0x1000,0x2000]
def s7_QM:List Nat:=[1,2,4,16,32,0x100,0x200,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in4 g_bank 9
def s7h:=Packed.hints s7_code
def s7_d_6:=s7s 1 [0x7f]
theorem s7_l_6:LevelN true s7_T 6 s7_d_6:=levelStep_fast (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 5) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 7:=lowSearch s7_B s7_l_6 (by decide+kernel)

def s8_T:Nat:=0x3cea3cea3cea3cea
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x5555555555555555,6,[1,2,3],false):=mkSlice (w:=0) s8_B s6_B s6_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x5555555555555555,6,[1,2,3],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[1,3,5,6,7,10,11,12,13],[0,2,4,8,9,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s8_QM:List Nat:=[1,4,16,0x100,0x200,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in4 g_bank 9
def s8h:=Packed.hints s8_code
def s8_d_6:=s8s 1 [0x7f]
theorem s8_l_6:LevelN true s8_T 6 s8_d_6:=levelStep_fast (nx:=[]) (s8h 0 4 [0]) s8_cfg (LevelN_nil true s8_T 5) rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 7:=lowSearch s8_B s8_l_6 (by decide+kernel)

def s9_T:Nat:=0x6a6a6a6a6a6a6a6a
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s9_B s2_B s2_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[1,3,5,6],[0,2,4,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[2,8,32,64]
def s9_QM:List Nat:=[1,4,16,0x80]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 15 16 0x1111 0xffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 9
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [63]
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 4:=lowSearch s9_B s9_l_3 (by decide+kernel)

def s10_T:Nat:=0x3e3e3e3e3e3e3e3e
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s10_B s2_B s2_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[1,2,3,4,5],[0,6,7])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,4,8,16,32]
def s10_QM:List Nat:=[1,64,0x80]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 7 8 0x1249 0x7fff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in3 g_bank 9
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [63]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 4 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 4:=lowSearch s10_B s10_l_3 (by decide+kernel)

def s11_T:Nat:=0x3cee3cee3cee3cee
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xaa00aa00aa00aa00,3,[1,2],false):=mkSlice (w:=9) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s11_B s9_B s9_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s11_B s10_B s10_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xaa00aa00aa00aa00,3,[1,2],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[1,2,3,5,6,7,10,11,12,13],[0,4,8,9,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s11_QM:List Nat:=[1,16,0x100,0x200,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 3 63 64 0x41041041041041 0xfffffffffffffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (0,1))
def s11s:=Packed.states g_in4 g_bank 9
def s11h:=Packed.hints s11_code
def s11_d_5:=s11s 1 [0x7f]
theorem s11_l_5:LevelN true s11_T 5 s11_d_5:=levelStep_fast (nx:=[]) (s11h 4 6 [36]) s11_cfg (LevelN_nil true s11_T 4) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 6:=lowSearch s11_B s11_l_5 (by decide+kernel)

def s12_T:Nat:=0xaaecaaecaaecaaec
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s12_QM:List Nat:=[1,2,16,0x100,0x400,0x1000,0x4000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 9
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x7f]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 3 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 4:=lowSearch s12_B s12_l_3 (by decide+kernel)

def s13_T:Nat:=0x8282828282828282
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[1,2],true):=mkSlice (w:=1) s13_B s2_B s2_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[1,7],[0,2,3,4,5,6])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,0x80]
def s13_QM:List Nat:=[1,4,8,16,32,64]
def s13_C16:=toC16 s13_t.cuts
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 63 64 65 0xfff s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in3 g_bank 9
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [63]
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nx:=[]) (s13h 0 4 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl (by decide+kernel)
theorem s13_L:LowN true s13_R s13_T 4:=lowSearch s13_B s13_l_3 (by decide+kernel)

def s14_T:Nat:=0xff0faea0ff0faea
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x8888000088880000,3,[2,3],false):=mkSlice (w:=19) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xcc00cc00cc00cc00,4,[0,2,4],false):=mkSlice (w:=10) s14_B s10_B s10_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0x4400440044004400,3,[2,4],false):=mkSlice (w:=10) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_3:SliceProp true s14_R s14_T (0x2222000022220000,3,[2,3],false):=mkSlice (w:=17) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_4:SliceProp true s14_R s14_T (0x3030303030303030,4,[0,3,4],false):=mkSlice (w:=4) s14_B s10_B s10_L (by decide+kernel)
theorem s14_s_5:SliceProp true s14_R s14_T (0x5050505050505050,4,[1,3,4],false):=mkSlice (w:=4) s14_B s10_B s10_L (by decide+kernel)
theorem s14_s_6:SliceProp true s14_R s14_T (0x1010101010101010,3,[3,4],false):=mkSlice (w:=4) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_7:SliceProp true s14_R s14_T (0x4444000044440000,3,[2,3],false):=mkSlice (w:=18) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_8:SliceProp true s14_R s14_T (0x1111111111111111,6,[2,3,4],false):=mkSlice (w:=0) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_9:SliceProp true s14_R s14_T (0xc0c0c0c0c0c0c0c,3,[3,0,4],false):=mkSlice (w:=2) s14_B s1_B s1_L (by decide+kernel)
theorem s14_s_10:SliceProp true s14_R s14_T (0xff00ff00ff00ff,4,[2,0,1,4],false):=mkSlice (w:=0) s14_B s12_B s12_L (by decide+kernel)
theorem s14_s_11:SliceProp true s14_R s14_T (0x33003300330033,3,[2,0,4],false):=mkSlice (w:=0) s14_B s1_B s1_L (by decide+kernel)
theorem s14_s_12:SliceProp true s14_R s14_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s14_B s10_B s10_L (by decide+kernel)
theorem s14_s_13:SliceProp true s14_R s14_T (0x2222222222222222,4,[4,2,3],true):=mkSlice (w:=1) s14_B s13_B s13_L (by decide+kernel)
theorem s14_s_14:SliceProp true s14_R s14_T (0x1100110011001100,3,[2,4],false):=mkSlice (w:=8) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_15:SliceProp true s14_R s14_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s14_B s11_B s11_L (by decide+kernel)
theorem s14_s_16:SliceProp true s14_R s14_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s14_B s7_B s7_L (by decide+kernel)
theorem s14_s_17:SliceProp true s14_R s14_T (0x3333333333333333,7,[0,2,3,4],false):=mkSlice (w:=0) s14_B s8_B s8_L (by decide+kernel)
theorem s14_s_18:SliceProp true s14_R s14_T (0x303030303030303,3,[3,0,4],false):=mkSlice (w:=0) s14_B s1_B s1_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x8888000088880000,3,[2,3],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0x4400440044004400,3,[2,4],false),(0x2222000022220000,3,[2,3],false),(0x3030303030303030,4,[0,3,4],false),(0x5050505050505050,4,[1,3,4],false),(0x1010101010101010,3,[3,4],false),(0x4444000044440000,3,[2,3],false),(0x1111111111111111,6,[2,3,4],false),(0xc0c0c0c0c0c0c0c,3,[3,0,4],false),(0xff00ff00ff00ff,4,[2,0,1,4],false),(0x33003300330033,3,[2,0,4],false),(0x3300330033003300,4,[0,2,4],false),(0x2222222222222222,4,[4,2,3],true),(0x1100110011001100,3,[2,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0x5555555555555555,7,[1,2,3,4],false),(0x3333333333333333,7,[0,2,3,4],false),(0x303030303030303,3,[3,0,4],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
 · exact s14_s_3
 · exact s14_s_4
 · exact s14_s_5
 · exact s14_s_6
 · exact s14_s_7
 · exact s14_s_8
 · exact s14_s_9
 · exact s14_s_10
 · exact s14_s_11
 · exact s14_s_12
 · exact s14_s_13
 · exact s14_s_14
 · exact s14_s_15
 · exact s14_s_16
 · exact s14_s_17
 · exact s14_s_18
def s14_C:=uC [0x620611080c408221009318842032020884044c611080c98822100243104446108888010810f0804103084406208800f01c0340600b0802100280480800e01802804006008008001e]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[1,3,5,6,7,9,11,12,13,14,15,20,21,22,23,24,25,26,27],[0,2,4,8,10,16,17,18,19,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def s14_QM:List Nat:=[1,4,16,0x100,0x400,0x10000,0x20000,0x40000,0x80000,0x10000000,0x20000000,0x40000000,0x80000000]
def s14_C16:=toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 30 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (59,10) else (58,10)) else (61,9)) else (bif bt v 8 then (60,9) else (57,9))) else (65540,7)) else (bif bt v 6 then (65538,7) else (27,7))) else (bif bt v 5 then (bif bt v 6 then (22,7) else (19,7)) else (bif bt v 6 then (11,7) else (10,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (4,7) else (3,7)) else (65536,6)) else (bif bt v 5 then (15,6) else (13,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (9,6) else (8,6)) else (65544,5)) else (bif bt v 4 then (65541,5) else (65539,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (12,5) else (7,5)) else (65537,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s14s:=Packed.states g_in5 g_bank 9
def s14h:=Packed.hints s14_code
def s14_d_4:=s14s 30 [0x112cba3a85b2a9c9ce8529468ad0b7cac5510e80f88c7326429f198b510928503a2b420e9fa394f5f36314a726490ac653f6a53d40b88e89d06494286453921df362c7a72a08563251b5243a05c4731a85050a0938951c8e215593c940a179]
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nx:=[]) (s14h 4 33 [0x68bb]) s14_cfg (LevelN_nil true s14_T 3) rfl (by decide+kernel)
def s14_x_4:=toC256 s14_d_4
abbrev s14L5:=LevelN true s14_T 5
theorem s14g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 4 30 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s14_PM s14_QM s14_C16 s14_x_4 Wp hs=true):s14L5 Wp:=levelStep_fast (nx:=s14_x_4) hs s14_cfg s14_l_4 rfl h
def s14d5_0:=s14s 32 [0x150a6b6355ebdd4452334504bd43d886b3c2872a407d6b8388a148c50222f42251994f50940c4fc8727a841c8f9464a06146843a1f29420612687ca3ca41414390579]
set_option maxHeartbeats 0 in
theorem s14l5_0:s14L5 s14d5_0:=s14g5 (s14h 94 33 [0x16c33252948dfcd860e6c912a4b1debbe67b784cfedf8c9dbf298660b31500cd67d894677daad115ac1262a02693ec4ab5ac144a142a76a7663b]) (by decide+kernel)
def s14d5_1:=s14s 32 [0x44cf2a3eae491238efc22a55fa4c47324e455db4cd9269c90a478894486a9052a76a902d740895dc822b8fd23d450c87196841d0f447691ca7aabd33a73a7b8bc33a52a46ebd7ba428fa390d147ed]
set_option maxHeartbeats 0 in
theorem s14l5_1:s14L5 s14d5_1:=s14g5 (s14h 85 41 [0x4e17c497c9c78d0d420ecfd1653ee829d4ed353a4341b8c07cd8c6c60fefcde533594cdbef7780315da7d8070bb7dae]) (by decide+kernel)
def s14d5_2:=s14s 32 [0xe914d6caaa92f94d1144a2a0a7b27a04be4d3d9128819d4f5092251da2be16d40cba1152257ac882a221d955db48590e9c9465daaf4ada839d188a34282953b21df2cd8f05042a7651a142a6ac8740b3634141129258767951967eb]
set_option maxHeartbeats 0 in
theorem s14l5_2:s14L5 s14d5_2:=s14g5 (s14h 117 38 [0xff19611b21f9ce15803e5f08700f97d8129ffad36575fe618bbdd1ff10ff3aaff92de2bfeffff0dffdab9ff5d19da56aa594123a1727f6883fa10650ea509d04e6]) (by decide+kernel)
def s14d5_3:=s14s 12 [0x226d1a7665a22674a7aa197a32d3739cbc2bda13d94a8cfa2e9eb26bb95c857d]
set_option maxHeartbeats 0 in
theorem s14l5_3:s14L5 s14d5_3:=s14g5 (s14h 15 56 [0x1398731e2ff2aef6]) (by decide+kernel)
def s14_d_5:=((s14d5_0++s14d5_1)++(s14d5_2++s14d5_3))
theorem s14_l_5:s14L5 s14_d_5:=(LA (LA s14l5_0 s14l5_1) (LA s14l5_2 s14l5_3))
def s14_x_5:=toC256 s14_d_5
abbrev s14L6:=LevelN true s14_T 6
theorem s14g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 5 30 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s14_PM s14_QM s14_C16 s14_x_5 Wp hs=true):s14L6 Wp:=levelStep_fast (nx:=s14_x_5) hs s14_cfg s14_l_5 rfl h
def s14d6_0:=s14s 32 [0x7c4a1024ba3bf08fad527a23d8909307c47902152624414125b0828ed0f44353c22a441d2594f49891f20a440d102f4c9450878875079]
set_option maxHeartbeats 0 in
theorem s14l6_0:s14L6 s14d6_0:=s14g6 (s14h 430 33 [0xa812e2b742f9da510d11dae281260548618856cc824936654ab66cbf30c7985483743920856cc864729332654ab66cbf3288f1586216216f0362e2c43289374322085825bca09b5c50867e4c93a5011458866442ef2c6c625a545885c44640a250be766149cdad6216b5e56d5159ccf27b3424534f558a9562a5328a9537966,0xafc84550c541da6a8b128c5409e14ba84853a278a9344f0ee5b2b31638f188b24539dd1d68e27e24c30a84a7cd1e9a09305ea30e3d7ba5cadcbd30ba70666511629d0e66445ca3919da9fb8cea4b9344c4a43a19bb94c1bd1e61aa610bba57cec51]) (by decide+kernel)
def s14d6_1:=s14s 32 [0xe73f994f6633f9843ded2878455891a29519f5fb438976d22f897a428fd50a57a221411ff8454815ed11292fa046647e84a05db48aa05e9460a15210e1e894627b]
set_option maxHeartbeats 0 in
theorem s14l6_1:s14L6 s14d6_1:=s14g6 (s14h 409 107 [0x6e1112a106c3108dd67dc838d530c68cc772a5499c06a2110f70ee98298aa3be513e3834481778a87de333e93426a541f9d72268a479f578986f41290521ed9ef38bab934520a43a47223865c2385c363271074c3166a27b39650295f118c81359e5b306f4177146e11319b34d429d249b445894504552085cd1e2a13442ee8f,0x1763e80c94b0fdbf2d8d0d86770efcc62be34795f1a3c09876300ec31bb08fea4190e34ec4cc44a74d1647403a4b442429f02ece13d2466b0facaea514c3593085efd68f437c6fa1810beb618439a2b0897b7c5f9056c6bf37180570941c6619dc3bf3618060912a7e34]) (by decide+kernel)
def s14d6_2:=s14s 12 [0xa19fcd67b34899c3465a226bf68d52eda3a5527be1157a7f]
set_option maxHeartbeats 0 in
theorem s14l6_2:s14L6 s14d6_2:=s14g6 (s14h 142 72 [0x895fb8fb71df8d8809aba041811877e61883080885c1c171004c5d51433021bd04380c2bae3d54408b5f0d363a3e7040605da0462ed8114bbf1b8e084f8e8118b8e24432386048780402e045ae0452e3bf30043aee0a4044ae87e687c00885d00dcb89bab68629f2]) (by decide+kernel)
def s14_d_6:=(s14d6_0++(s14d6_1++s14d6_2))
theorem s14_l_6:s14L6 s14_d_6:=(LA s14l6_0 (LA s14l6_1 s14l6_2))
def s14_x_6:=toC256 s14_d_6
def s14_d_7:=s14s 16 [0x78128480a87a13789b4620f80a0818407ea01e140ec73d]
set_option maxHeartbeats 0 in
theorem s14_l_7:LevelN true s14_T 7 s14_d_7:=levelStep_fast (nx:=s14_x_6) (s14h 324 33 [0x2f44f56c48637a160a9dc9045e4f53bac135793c328a6189ab0eeb93ee284e14245eaf4ab2b7a410e77244d954546e4324f17f69502e8d07c54951b9048bc9e9f8dd4661793ced41428651c674c960dd63b54cc912a45ea88adb9595216bd52d2cf3642f8970b92f0b96bd452667bf12146ead4a44e55ea89e2ad6b156b5ae7e,0x54db922788bc968be2582a3442f27a14624771c3212b151a4f178c4354ee4f178604f36ff30b9ee6c8c5b54e11d095255117aaf32cb72b9c56dcf14c7b6c49654ee64]) s14_cfg s14_l_6 rfl (by decide+kernel)
def s14_x_7:=toC256 s14_d_7
def s14_d_8:=s14s 1 [0xff]
theorem s14_l_8:LevelN true s14_T 8 s14_d_8:=levelStep_fast (nx:=s14_x_7) (s14h 9 33 [0x2d6b5ad6b5cf]) s14_cfg s14_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L:LowN true s14_R s14_T 9:=lowSearch s14_B s14_l_8 (by decide+kernel)

def s15_T:Nat:=0x1818181818181818
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
def s15_Z:List SliceD:=[]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=fun _ h=>by cases h
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[3,4],[0,1,2,5,6,7])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide+kernel)
def s15_PM:List Nat:=[8,16]
def s15_QM:List Nat:=[1,2,4,32,64,0x80]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 0 63 64 65 0xfff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s15s:=Packed.states g_in3 g_bank 9
def s15h:=Packed.hints s15_code
def s15_d_2:=s15s 15 [0x281668e770c48bc2751a6f9ba96731388d81852f505b45c0b58778099]
theorem s15_l_2:LevelN true s15_T 2 s15_d_2:=levelStep_fast (nx:=[]) (s15h 0 3 [0]) s15_cfg (LevelN_nil true s15_T 1) rfl (by decide+kernel)
def s15_x_2:=toC256 s15_d_2
def s15_d_3:=s15s 12 [0x1401660db0581be0dd09b820120181e004f]
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nx:=s15_x_2) (s15h 12 3 [0x340d00d]) s15_cfg s15_l_2 rfl (by decide+kernel)
def s15_x_3:=toC256 s15_d_3
def s15_d_4:=s15s 1 [63]
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nx:=s15_x_3) (s15h 6 3 [0]) s15_cfg s15_l_3 rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 5:=lowSearch s15_B s15_l_4 (by decide+kernel)

def s16_T:Nat:=0x8018801880188018
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x8888888888888888,3,[2,3],true):=mkSlice (w:=3) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xff00ff00ff00ff,5,[0,1,2],false):=mkSlice (w:=0) s16_B s15_B s15_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3],true):=mkSlice (w:=4) s16_B s0_B s0_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x8888888888888888,3,[2,3],true),(0xff00ff00ff00ff,5,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3],true)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
def s16_C:=uC [0x20020280841c4190084084020208f10040211e20680841c8108190200f1044022024044148084090110320220e4044188084010110220221e10680420c80886841a0210d08240410440420c8108784120110520420240823c4090100788320208120410440841081080102080204200404410808831021022040080080027,0x3441d01007883a0200d10640411a20680843c20d0104688120210f08240420620480441041501040040a010a]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[3,4,15],[0,1,2,5,6,7,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[8,16,0x8000]
def s16_QM:List Nat:=[1,2,4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 49 0x1fff 0x2000 0x4002001 0x7fffffffff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (65540,9) else (188,9)) else (bif bt v 8 then (177,9) else (151,9))) else (bif bt v 7 then (bif bt v 8 then (76,9) else (72,9)) else (65543,8))) else (bif bt v 6 then (bif bt v 7 then (189,8) else (62,8)) else (bif bt v 7 then (58,8) else (57,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (54,8) else (22,8)) else (65539,7)) else (bif bt v 6 then (55,7) else (53,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (52,7) else (16,7)) else (bif bt v 6 then (15,7) else (9,7))) else (bif bt v 5 then (bif bt v 6 then (8,7) else (7,7)) else (2,6)))) else (bif bt v 3 then (65544,4) else (65537,4))) else (bif bt v 2 then (65542,3) else (65541,3))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def s16s:=Packed.states g_in4 g_bank 9
def s16h:=Packed.hints s16_code
def s16_d_2:=s16s 4 [0x236298d199846453192c023e]
theorem s16_l_2:LevelN true s16_T 2 s16_d_2:=levelStep_fast (nx:=[]) (s16h 0 52 [0]) s16_cfg (LevelN_nil true s16_T 1) rfl (by decide+kernel)
def s16_x_2:=toC256 s16_d_2
abbrev s16L3:=LevelN true s16_T 3
theorem s16g3 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s16_T 2 49 0x1fff 0x2000 0x4002001 0x7fffffffff s16_PM s16_QM s16_C16 s16_x_2 Wp hs=true):s16L3 Wp:=levelStep_fast (nx:=s16_x_2) hs s16_cfg s16_l_2 rfl h
def s16d3_0:=s16s 32 [0x8d19ea1448f85289659454992a8d2c76b0fb0b5616147c192a953b4a30fb0d6e0a287c39ecdcf20e9614e0e824c946d3398b3111451c1b041a28c967202287c4bc6b5191475b25ab4ca3a29a2d4a34e09192cc32045b0a50c7805123e5]
set_option maxHeartbeats 0 in
theorem s16l3_0:s16L3 s16d3_0:=s16g3 (s16h 10 52 [0x4fefb1fded20]) (by decide+kernel)
def s16d3_1:=s16s 32 [0x90f2599fc6d1fe0b33e874a2a52158968428f83b04aa548d52d33609f412a86de28c1a3e49928d8a468cc839047da28ca1fe10147c2e625d26a4f64cd84cc4f909742f60a52924d20a3a549745903bd8a468af710147c292e33d477923e5]
set_option maxHeartbeats 0 in
theorem s16l3_1:s16L3 s16d3_1:=s16g3 (s16h 7 52 [0x232d23]) (by decide+kernel)
def s16_d_3:=(s16d3_0++s16d3_1)
theorem s16_l_3:s16L3 s16_d_3:=(LA s16l3_0 s16l3_1)
def s16_x_3:=toC256 s16_d_3
abbrev s16L4:=LevelN true s16_T 4
theorem s16g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s16_T 3 49 0x1fff 0x2000 0x4002001 0x7fffffffff s16_PM s16_QM s16_C16 s16_x_3 Wp hs=true):s16L4 Wp:=levelStep_fast (nx:=s16_x_3) hs s16_cfg s16_l_3 rfl h
def s16d4_0:=s16s 32 [0x51465d84dc228cc9614d3e49a1365af332299a5893673277e1266452d48146cf04c89d21b187829875a23a0932293cb2d9022d76851ff8b7088b4e8a5728778092ed062811fd87782f3d]
set_option maxHeartbeats 0 in
theorem s16l4_0:s16L4 s16d4_0:=s16g4 (s16h 48 52 [0x847a9033c481ef626c0f79af9d96a267c7ec8d31f3256e7f7a311887f70c0c1bd7]) (by decide+kernel)
def s16d4_1:=s16s 32 [0x3bc3663fa8923b0c5d5143e28a32ec26cb0a69f24d0313676a3625eb0b25b623e28bd6164d9da8d7ab9433b8295ced0d78fdc28b7438f91a76f3b27451d69ed58fa3a295da90d386b5f]
set_option maxHeartbeats 0 in
theorem s16l4_1:s16L4 s16d4_1:=s16g4 (s16h 51 61 [0x1356e029649401370093ab90a028e01432fc051dbf0143008f9bc04ec027e013b37adf809bb7edeaa8095804bc02565545f80939bebafd550047c04046c044a224f8fa93]) (by decide+kernel)
def s16d4_2:=s16s 32 [0x25d1495bedc13b995c9720b7468f944248f14a720495b93823c51bec24bb458a247c8d48b6a387c51266e64e9014d5e09912274ef46d4bf7104d6d47c517ee209d3bd1b357246ba8537]
set_option maxHeartbeats 0 in
theorem s16l4_2:s16L4 s16d4_2:=s16g4 (s16h 52 83 [0x2136e05bd694c4b9a457cc0a2d9d6d40860dd0c16eb2811324d0993b0a89b81509b7d5e51261baa093]) (by decide+kernel)
def s16d4_3:=s16s 32 [0x529cb1455e8e48f146f78a2dd321fecc48d9a58531f4124fa5c2363f98b2bd2a1fcc298e4b924dfc149f498a443fd9891ad451463d820af4784643e298b989357e0f480a247c3e6e0aefb25df]
set_option maxHeartbeats 0 in
theorem s16l4_3:s16L4 s16d4_3:=s16g4 (s16h 68 97 [0x41bea606350c2b81a1bde78145449a4543455232ddba22dd234547f78147509a3a931ee080f78908c4064da5]) (by decide+kernel)
def s16d4_4:=s16s 32 [0x4aa2962976a31fecdba76a1447c526d23e09d25d1492d91ac4945143e5d3e1fb0298e4a944ec2149f4e87c8d624ab314c3b051a70876585143e1ec2b91bc96dfadf92a8a5f24ed8372c4aa774144fa6df]
set_option maxHeartbeats 0 in
theorem s16l4_4:s16L4 s16d4_4:=s16g4 (s16h 60 106 [0xaf02b12bc8a260d9968e9036de0df206911ae26baae91a91ebc42406788c4046250306c4a24cdd70322893]) (by decide+kernel)
def s16d4_5:=s16s 5 [0x54e3e46b729ba95121149d49793b]
set_option maxHeartbeats 0 in
theorem s16l4_5:s16L4 s16d4_5:=s16g4 (s16h 10 114 [0xde451302c1a85481b]) (by decide+kernel)
def s16_d_4:=((s16d4_0++(s16d4_1++s16d4_2))++(s16d4_3++(s16d4_4++s16d4_5)))
theorem s16_l_4:s16L4 s16_d_4:=(LA (LA s16l4_0 (LA s16l4_1 s16l4_2)) (LA s16l4_3 (LA s16l4_4 s16l4_5)))
def s16_x_4:=toC256 s16_d_4
abbrev s16L5:=LevelN true s16_T 5
theorem s16g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s16_T 4 49 0x1fff 0x2000 0x4002001 0x7fffffffff s16_PM s16_QM s16_C16 s16_x_4 Wp hs=true):s16L5 Wp:=levelStep_fast (nx:=s16_x_4) hs s16_cfg s16_l_4 rfl h
def s16d5_0:=s16s 32 [0x1c21c11ac8411ad844302052f924209175dfb8fbdf500a5f2885862dbbd61f7bdc078290eb08e80a5f288596c92105d7809648b181f]
set_option maxHeartbeats 0 in
theorem s16l5_0:s16L5 s16d5_0:=s16g5 (s16h 245 52 [0xb7a6861214c49869ebb6454af37d3cb6d0e6f0dc14cbb96efdb54b0f1d228559215293216ec50c24298926d3bd6c8a95e5ba6df68736df3e9dceb74accb61cea65252669a93b734b50d093916c2765512860e1234a54a7d4f139e6ded901f32260659121d3d2bc46c29812a664c0c31e53b5f5e23374c53b496c353ced7db2cb,0x5ed0a5f49207f761cf218fccbb9b4419f8a4fb482ac1ccbe98d518f65cd61a73a6583e051e21e77bc29142ac90a8d090]) (by decide+kernel)
def s16d5_1:=s16s 32 [0x4222845a1263f40a2da0a3e295dfb28be78b2db85b9235a0b235788b604f8a4f2c491acc44b8235f0891169558f9be4976a91f14ae517dfd24bf1083d]
set_option maxHeartbeats 0 in
theorem s16l5_1:s16L5 s16d5_1:=s16g5 (s16h 280 144 [0x340a1c054e02a34fe540096c014f80a6c01438703ff3cc6a052e1c099c0e3812d9012d88a3f4205265daa028f78a3700a2c80a1d528131a3d0a96a53dd2e1147ebc2e0e6fa0e04f6026b1fc85914ba95067d01418027f2f009ec49a8c83e04ee4be04e6a204de9e04d60711762a4d8a381338702632f883fa042621d7a0bad94,0x2cb202bf0f8e06064e200bfd46817d90016b80b7c24ebd19d6ca25b06e7bfa7df210fdfe05de02eb017380b8d3f3dfc0b7c421f805b6bf9fa83816b802a7005a602ab674d6154059e1c0b2d7fce05864057e3750833f00a9c05763bc3bdc5dcf940abc04d647fe312a02b7202b3014b87028f50a84055e10155a2d2c5029f2a,0x3fa156d5a78b9c4ebcce0e70a270307017d80b3c0055ece92c0a05869f4061e00c2cbc030703e7]) (by decide+kernel)
def s16d5_2:=s16s 15 [0x688d46e5125215c91aec8dba2469c0fc5144f6ac114e4909f]
set_option maxHeartbeats 0 in
theorem s16l5_2:s16L5 s16d5_2:=s16g5 (s16h 144 59 [0x21ac280e1805ac204068e0054c3812398502b70141810068602472aa06864171cc51019f80cec0566027f30a066e2e048e03372aa76819980cbc060e02fb2027b00dd8053c80cac064e4063e4e80c5c020611ea2df02df093813b80c8c04e601b700a580c7c3818181d3efadf4e05ae3f40c6c203170017f9352b80626404e63,0x1fabe838677f8109805bc06c601532fa0656030f0200d7cff5340d7c93e72f44064e030b01ad80d5cbe81a9b3bfc0d4ca69ea069e034b]) (by decide+kernel)
def s16_d_5:=(s16d5_0++(s16d5_1++s16d5_2))
theorem s16_l_5:s16L5 s16_d_5:=(LA s16l5_0 (LA s16l5_1 s16l5_2))
def s16_x_5:=toC256 s16_d_5
def s16_d_6:=s16s 13 [0x140a03c2802c090880df040240303c009f]
set_option maxHeartbeats 0 in
theorem s16_l_6:LevelN true s16_T 6 s16_d_6:=levelStep_fast (nx:=s16_x_5) (s16h 201 52 [0x2885287e8aab6af6afc7a8bb294eed35b04e4451b208482b3b3e8b4f64cb1e6211ffc52188462341d8845da12133891d1fbef608418272167096aa6963e13b0798211ffc621884623418847621499e5d97b3b9a36f59db15d88dbd5f6c576235f4f53108fbcd853f6eec423]) s16_cfg s16_l_5 rfl (by decide+kernel)
def s16_x_6:=toC256 s16_d_6
def s16_d_7:=s16s 1 [0x7f]
theorem s16_l_7:LevelN true s16_T 7 s16_d_7:=levelStep_fast (nx:=s16_x_6) (s16h 14 52 [0x32c30ed1a3bb]) s16_cfg s16_l_6 rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 8:=lowSearch s16_B s16_l_7 (by decide+kernel)

def s17_T:Nat:=0x8282860482828604
def s17_R:List Nat:=[0,1,2,3,4]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,2,6),(3,1,9),(4,1,17)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xff00ff00ff00ff,8,[0,4,1,2],false):=mkSlice (w:=0) s17_B s16_B s16_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xff00ff00ff00ff,8,[0,4,1,2],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[2,9,10,15,17,23,25,31],[0,1,3,4,5,6,7,8,11,12,13,14,16,18,19,20,21,22,24,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[4,0x200,0x400,0x8000,0x20000,0x800000,0x2000000,0x80000000]
def s17_QM:List Nat:=[1,2,8,16,32,64,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s17_C16:=toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 0xffffff 0x1000000 (ofL [0x1000001000001,0x1000001000,0x1000001000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in5 g_bank 9
def s17h:=Packed.hints s17_code
def s17_d_8:=s17s 1 [0xff]
theorem s17_l_8:LevelN true s17_T 8 s17_d_8:=levelStep_fast (nx:=[]) (s17h 0 4 [0]) s17_cfg (LevelN_nil true s17_T 7) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L:LowN true s17_R s17_T 9:=lowSearch s17_B s17_l_8 (by decide+kernel)

def s18_T:Nat:=0x68ea68ea68ea68ea
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xff00ff00ff00ff00,6,[0,1,2],false):=mkSlice (w:=8) s18_B s6_B s6_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xff00ff00ff00ff00,6,[0,1,2],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[1,3,5,6,7,11,13,14],[0,2,4,8,9,10,12,15])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,32,64,0x80,0x800,0x2000,0x4000]
def s18_QM:List Nat:=[1,4,16,0x100,0x200,0x400,0x1000,0x8000]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 0xff 0x100 0x101010101010101 0xffffffffffffffff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 9
def s18h:=Packed.hints s18_code
def s18_d_6:=s18s 1 [0x7f]
theorem s18_l_6:LevelN true s18_T 6 s18_d_6:=levelStep_fast (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 5) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 7:=lowSearch s18_B s18_l_6 (by decide+kernel)

def s19_T:Nat:=0x3ceaffea3ceaffea
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x5555555555555555,7,[3,1,2,4],false):=mkSlice (w:=0) s19_B s18_B s18_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x5555555555555555,7,[3,1,2,4],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[1,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,26,27,28,29],[0,2,4,16,18,20,24,25,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000]
def s19_QM:List Nat:=[1,4,16,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 0x3ff 0x400 (ofL [0x4010040100401,0x4010040100401,0x4010040100401,0x40100401]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in5 g_bank 9
def s19h:=Packed.hints s19_code
def s19_d_7:=s19s 1 [0xff]
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nx:=[]) (s19h 0 4 [0]) s19_cfg (LevelN_nil true s19_T 6) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L:LowN true s19_R s19_T 8:=lowSearch s19_B s19_l_7 (by decide+kernel)

def s20_T:Nat:=0x1ffa1ffa1ffa1ffa
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x3333333333333333,5,[0,2,3],false):=mkSlice (w:=0) s20_B s0_B s0_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x3333333333333333,5,[0,2,3],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000]
def s20_QM:List Nat:=[1,4,0x2000,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 31 32 0x4210842108421 0x7fffffffffffff s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in4 g_bank 9
def s20h:=Packed.hints s20_code
def s20_d_5:=s20s 1 [0x7f]
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 4) rfl (by decide+kernel)
theorem s20_L:LowN true s20_R s20_T 6:=lowSearch s20_B s20_l_5 (by decide+kernel)

def s21_T:Nat:=0x3ffffee03ffffee
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,24,28),(3,0,8),(4,0,16)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s21_B s20_B s20_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x5555555555555555,6,[1,2,3,4],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],[0,4,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,4,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def s21_QM:List Nat:=[1,16,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s21_C16:=toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 0xff 0x100 (ofL [0x101010101010101,0x10101010101010,0x101010101010101,16]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in5 g_bank 9
def s21h:=Packed.hints s21_code
def s21_d_6:=s21s 1 [0xff]
theorem s21_l_6:LevelN true s21_T 6 s21_d_6:=levelStep_fast (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L:LowN true s21_R s21_T 7:=lowSearch s21_B s21_l_6 (by decide+kernel)

def s22_T:Nat:=0x6e6e6e6e6e6e6e6e
def s22_R:List Nat:=[0,1,2]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s22_B s2_B s2_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[1,2,3,5,6],[0,4,7])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,4,8,32,64]
def s22_QM:List Nat:=[1,16,0x80]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 7 8 0x1249 0x7fff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in3 g_bank 9
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [63]
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 4:=lowSearch s22_B s22_l_3 (by decide+kernel)

def s23_T:Nat:=0x1ff01ff01ff01ff0
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x3333333333333333,4,[2,3,0],false):=mkSlice (w:=0) s23_B s22_B s22_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x3333333333333333,4,[2,3,0],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000]
def s23_QM:List Nat:=[1,2,4,8,0x2000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 9
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 1 [0x7f]
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nx:=[]) (s23h 0 4 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl (by decide+kernel)
theorem s23_L:LowN true s23_R s23_T 5:=lowSearch s23_B s23_l_4 (by decide+kernel)

def s24_T:Nat:=0x3ffffaa03ffffaa
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,24,26),(2,24,28),(3,0,8),(4,0,16)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s24_B s23_B s23_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x5555555555555555,5,[1,2,3,4],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],[0,2,4,6,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def s24_QM:List Nat:=[1,4,16,64,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s24_C16:=toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 0x3ff 0x400 (ofL [0x4010040100401,0x4010040100401,0x4010040100401,0x40100401]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in5 g_bank 9
def s24h:=Packed.hints s24_code
def s24_d_5:=s24s 1 [0xff]
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nx:=[]) (s24h 0 4 [0]) s24_cfg (LevelN_nil true s24_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L:LowN true s24_R s24_T 6:=lowSearch s24_B s24_l_5 (by decide+kernel)

def s25_T:Nat:=0x2e2e2e2e2e2e2e2e
def s25_R:List Nat:=[0,1,2]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
def s25_Z:List SliceD:=[]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[1,2,3,5],[0,4,6,7])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide+kernel)
def s25_PM:List Nat:=[2,4,8,32]
def s25_QM:List Nat:=[1,16,64,0x80]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 0 15 16 0x1111 0xffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in3 g_bank 9
def s25h:=Packed.hints s25_code
def s25_d_2:=s25s 1 [63]
theorem s25_l_2:LevelN true s25_T 2 s25_d_2:=levelStep_fast (nx:=[]) (s25h 0 3 [0]) s25_cfg (LevelN_nil true s25_T 1) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 3:=lowSearch s25_B s25_l_2 (by decide+kernel)

def s26_T:Nat:=0xaefcaefcaefcaefc
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s26_B s1_B s1_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s26_s_0
 · exact s26_s_1
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def s26_QM:List Nat:=[1,2,0x100,0x1000,0x4000]
def s26_C16:=toC16 s26_t.cuts
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 2 31 32 0x4210842108421 0x7fffffffffffff s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65541,1))
def s26s:=Packed.states g_in4 g_bank 9
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 2 [0xdb3669d]
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nx:=[]) (s26h 0 5 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl (by decide+kernel)
def s26_x_3:=toC256 s26_d_3
def s26_d_4:=s26s 1 [0x7f]
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nx:=s26_x_3) (s26h 2 5 [25]) s26_cfg s26_l_3 rfl (by decide+kernel)
theorem s26_L:LowN true s26_R s26_T 5:=lowSearch s26_B s26_l_4 (by decide+kernel)

def s27_T:Nat:=0xaaafececaaafecec
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,0,16)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xff00ff00ff00ff,5,[0,1,4,2],false):=mkSlice (w:=0) s27_B s26_B s26_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xff00ff00ff00ff,5,[0,1,4,2],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[2,3,5,6,7,10,11,13,14,15,16,17,18,19,21,23,25,27,29,31],[0,1,4,8,9,12,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s27_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def s27_C16:=toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in5 g_bank 9
def s27h:=Packed.hints s27_code
def s27_d_5:=s27s 1 [0xff]
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nx:=[]) (s27h 0 4 [0]) s27_cfg (LevelN_nil true s27_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L:LowN true s27_R s27_T 6:=lowSearch s27_B s27_l_5 (by decide+kernel)

def s28_T:Nat:=0x3ffe3ffe3ffe3ffe
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0x5555555555555555,5,[1,2,3],false):=mkSlice (w:=0) s28_B s0_B s0_L (by decide+kernel)
def s28_Z:List SliceD:=[(0x5555555555555555,5,[1,2,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s28_s_0
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s28_QM:List Nat:=[1,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 1 7 8 0x1249249249 0x7fffffffff s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 9
def s28h:=Packed.hints s28_code
def s28_d_5:=s28s 1 [0x7f]
theorem s28_l_5:LevelN true s28_T 5 s28_d_5:=levelStep_fast (nx:=[]) (s28h 0 4 [0]) s28_cfg (LevelN_nil true s28_T 4) rfl (by decide+kernel)
theorem s28_L:LowN true s28_R s28_T 6:=lowSearch s28_B s28_l_5 (by decide+kernel)

def s29_T:Nat:=0x3aa03aa03aa03aa
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s29_B s25_B s25_L (by decide+kernel)
def s29_Z:List SliceD:=[(0x3333333333333333,3,[0,3,2],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,32,0x80,0x100,0x200]
def s29_QM:List Nat:=[1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s29_C16:=toC16 s29_t.cuts
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s29_PM s29_QM s29_C16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in4 g_bank 9
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [0x7f]
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nx:=[]) (s29h 0 4 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl (by decide+kernel)
theorem s29_L:LowN true s29_R s29_T 4:=lowSearch s29_B s29_l_3 (by decide+kernel)

def s30_T:Nat:=0xaaafccccaaafcccc
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,20,21),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0x5555555555555555,4,[1,2,3,4],false):=mkSlice (w:=0) s30_B s29_B s29_L (by decide+kernel)
def s30_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3,4],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[2,3,6,7,10,11,14,15,16,17,18,19,21,23,25,27,29,31],[0,1,4,5,8,9,12,13,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[4,8,64,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s30_QM:List Nat:=[1,2,16,32,0x100,0x200,0x1000,0x2000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def s30_C16:=toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s30_PM s30_QM s30_C16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in5 g_bank 9
def s30h:=Packed.hints s30_code
def s30_d_4:=s30s 1 [0xff]
theorem s30_l_4:LevelN true s30_T 4 s30_d_4:=levelStep_fast (nx:=[]) (s30h 0 4 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L:LowN true s30_R s30_T 5:=lowSearch s30_B s30_l_4 (by decide+kernel)

def s31_T:Nat:=0x8008800880088008
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,3,11)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s31_B s13_B s13_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[3,15],[0,1,2,4,5,6,7,8,9,10,11,12,13,14])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[8,0x8000]
def s31_QM:List Nat:=[1,2,4,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s31_C16:=toC16 s31_t.cuts
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 0x3fff 0x4000 0x4001 0xfffffff s31_PM s31_QM s31_C16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 9
def s31h:=Packed.hints s31_code
def s31_d_4:=s31s 1 [0x7f]
theorem s31_l_4:LevelN true s31_T 4 s31_d_4:=levelStep_fast (nx:=[]) (s31h 0 4 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl (by decide+kernel)
theorem s31_L:LowN true s31_R s31_T 5:=lowSearch s31_B s31_l_4 (by decide+kernel)

def s32_T:Nat:=0x9990999099909990
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xff00ff00ff00ff,4,[2,0,1],false):=mkSlice (w:=0) s32_B s13_B s13_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xff00ff00ff00ff,4,[2,0,1],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[4,7,8,11,12,15],[0,1,2,3,5,6,9,10,13,14])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[16,0x80,0x100,0x800,0x1000,0x8000]
def s32_QM:List Nat:=[1,2,4,8,32,64,0x200,0x400,0x2000,0x4000]
def s32_C16:=toC16 s32_t.cuts
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s32_PM s32_QM s32_C16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 9
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [0x7f]
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nx:=[]) (s32h 0 4 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl (by decide+kernel)
theorem s32_L:LowN true s32_R s32_T 5:=lowSearch s32_B s32_l_4 (by decide+kernel)

def s33_T:Nat:=0xffe0ffe0ffe0ffe
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s33_B s10_B s10_L (by decide+kernel)
def s33_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def s33_QM:List Nat:=[1,0x1000,0x2000,0x4000,0x8000]
def s33_C16:=toC16 s33_t.cuts
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 31 32 0x4210842108421 0x7fffffffffffff s33_PM s33_QM s33_C16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 9
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [0x7f]
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nx:=[]) (s33h 0 4 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl (by decide+kernel)
theorem s33_L:LowN true s33_R s33_T 5:=lowSearch s33_B s33_l_4 (by decide+kernel)

def s34_T:Nat:=0x3efe3efe3efe3efe
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s34_B s10_B s10_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s34_QM:List Nat:=[1,0x100,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 15 16 0x111111111111 0xffffffffffff s34_PM s34_QM s34_C16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 9
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [0x7f]
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nx:=[]) (s34h 0 4 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl (by decide+kernel)
theorem s34_L:LowN true s34_R s34_T 5:=lowSearch s34_B s34_l_4 (by decide+kernel)

def s35_T:Nat:=0xa8aca8aca8aca8ac
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
def s35_Z:List SliceD:=[]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=fun _ h=>by cases h
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide+kernel)
def s35_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s35_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s35_C16:=toC16 s35_t.cuts
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s35_PM s35_QM s35_C16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 9
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [0x7f]
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nx:=[]) (s35h 0 3 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl (by decide+kernel)
theorem s35_L:LowN true s35_R s35_T 4:=lowSearch s35_B s35_l_3 (by decide+kernel)

def s36_T:Nat:=0xacfcacfcacfcacfc
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s36_B s25_B s25_L (by decide+kernel)
def s36_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s36_s_0
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s36_QM:List Nat:=[1,2,0x100,0x200,0x1000,0x4000]
def s36_C16:=toC16 s36_t.cuts
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 63 64 0x41041041041041 0xfffffffffffffff s36_PM s36_QM s36_C16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s36s:=Packed.states g_in4 g_bank 9
def s36h:=Packed.hints s36_code
def s36_d_3:=s36s 1 [0x7f]
theorem s36_l_3:LevelN true s36_T 3 s36_d_3:=levelStep_fast (nx:=[]) (s36h 0 4 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl (by decide+kernel)
theorem s36_L:LowN true s36_R s36_T 4:=lowSearch s36_B s36_l_3 (by decide+kernel)

def stop_T:Nat:=0x66ff6fff66aa6f88
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,1,17),(5,0,32)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0xf000000000000000,3,[0,1],false):=mkSlice (w:=60) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0xff0000000000,4,[2,0,1],true):=mkSlice (w:=40) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0xff00ff0000000000,5,[0,1,2,4],true):=mkSlice (w:=40) stop_B s32_B s32_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xc0c00000,3,[0,3],false):=mkSlice (w:=22) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0xaaaaaaaa,6,[4,2,1,3],false):=mkSlice (w:=1) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xc0c00000c0c00000,4,[5,0,3],false):=mkSlice (w:=22) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0xcccc,4,[0,3,2],false):=mkSlice (w:=2) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0x101010101010101,3,[5,3,4],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0x3333333333333333,6,[0,5,4,2,3],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0xa0a0a0a,5,[1,3,4],false):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[5,1,3,4],false):=mkSlice (w:=1) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0x303030303030303,5,[0,5,3,4],false):=mkSlice (w:=0) stop_B s26_B s26_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0xcccccccc,5,[2,4,0,3],false):=mkSlice (w:=2) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0x1111111111111111,4,[5,2,4,3],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xf000,3,[0,1],false):=mkSlice (w:=12) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[5,2,4,0,3],false):=mkSlice (w:=2) stop_B s24_B s24_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0xf0f00000f0f0000,6,[5,0,1,3],false):=mkSlice (w:=16) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0x111100001111,3,[5,3,2],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xf0f0000000000000,4,[3,0,1],true):=mkSlice (w:=52) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0xaaaa,4,[1,3,2],false):=mkSlice (w:=1) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0xf0000000,3,[0,1],false):=mkSlice (w:=28) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[5,1,3,2],false):=mkSlice (w:=1) stop_B s34_B s34_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0xa0a00000a0a0,4,[5,1,3],false):=mkSlice (w:=5) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0x5555555555555555,5,[1,5,2,4,3],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0x555500005555,4,[1,5,3,2],false):=mkSlice (w:=0) stop_B s36_B s36_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f00000f0f00000,6,[5,0,1,3],false):=mkSlice (w:=20) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xffff,7,[3,0,1,2],false):=mkSlice (w:=0) stop_B s18_B s18_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0xf0f0,6,[0,1,3],false):=mkSlice (w:=4) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xc0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,5,[5,0,3,4],false):=mkSlice (w:=2) stop_B s34_B s34_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0xc0c00000c0c0000,4,[5,0,3],false):=mkSlice (w:=18) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xf0f0f0f,8,[0,3,1,4],false):=mkSlice (w:=0) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0xf0000000f000000,3,[0,1],false):=mkSlice (w:=24) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0xc0c00000c0c0,4,[5,0,3],false):=mkSlice (w:=6) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_34:SliceProp true stop_R stop_T (0x5050000050500000,3,[1,5,3],false):=mkSlice (w:=20) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_35:SliceProp true stop_R stop_T (0xcccc0000cccc,5,[5,0,3,2],false):=mkSlice (w:=2) stop_B s34_B s34_L (by decide+kernel)
theorem stop_s_36:SliceProp true stop_R stop_T (0x33333333,4,[0,3,4,2],false):=mkSlice (w:=0) stop_B s35_B s35_L (by decide+kernel)
theorem stop_s_37:SliceProp true stop_R stop_T (0xff00ff00,5,[0,1,2,4],true):=mkSlice (w:=8) stop_B s32_B s32_L (by decide+kernel)
theorem stop_s_38:SliceProp true stop_R stop_T (0x505000005050,3,[1,5,3],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_39:SliceProp true stop_R stop_T (0xffffffff,9,[4,2,0,3,1],false):=mkSlice (w:=0) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_40:SliceProp true stop_R stop_T (0xf0f00000f0f0,7,[5,0,1,3],false):=mkSlice (w:=4) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_41:SliceProp true stop_R stop_T (0x505050505050505,4,[1,5,3,4],false):=mkSlice (w:=0) stop_B s36_B s36_L (by decide+kernel)
theorem stop_s_42:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[5,4,2,1,3],false):=mkSlice (w:=1) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_43:SliceProp true stop_R stop_T (0xffff0000ffff,8,[5,0,1,3,2],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
theorem stop_s_44:SliceProp true stop_R stop_T (0xf000f0000000000,4,[4,0,1],true):=mkSlice (w:=40) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_45:SliceProp true stop_R stop_T (0x3030303,3,[0,3,4],false):=mkSlice (w:=0) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_46:SliceProp true stop_R stop_T (0xf00000000000000,3,[0,1],false):=mkSlice (w:=56) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_47:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,9,[5,0,1,3,4],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_48:SliceProp true stop_R stop_T (0xa0a0a0a0,4,[4,1,3],false):=mkSlice (w:=5) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_49:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[5,4,0,1,3],false):=mkSlice (w:=4) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_50:SliceProp true stop_R stop_T (0xf0f0f0f0,7,[4,0,1,3],false):=mkSlice (w:=4) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_51:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,5,[4,5,1,3],false):=mkSlice (w:=5) stop_B s33_B s33_L (by decide+kernel)
theorem stop_s_52:SliceProp true stop_R stop_T (0x55555555aaaaaaaa,9,[3,0,1,2,4],true):=mkSliceEq (w:=0) (vi:=0) (vj:=5) (ng:=true) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_53:SliceProp true stop_R stop_T (0x3030303030303030,4,[0,5,4,3],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_54:SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[3,4,0,1],true):=mkSlice (w:=32) stop_B s31_B s31_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xf000000000000000,3,[0,1],false),(0xff0000000000,4,[2,0,1],true),(0xff00ff0000000000,5,[0,1,2,4],true),(0xc0c00000,3,[0,3],false),(0xaaaaaaaa,6,[4,2,1,3],false),(0xc0c00000c0c00000,4,[5,0,3],false),(0xcccc,4,[0,3,2],false),(0x101010101010101,3,[5,3,4],false),(0x3333333333333333,6,[0,5,4,2,3],false),(0xa0a0a0a,5,[1,3,4],false),(0xa0a0a0a0a0a0a0a,6,[5,1,3,4],false),(0x303030303030303,5,[0,5,3,4],false),(0xcccccccc,5,[2,4,0,3],false),(0x1111111111111111,4,[5,2,4,3],false),(0xf000,3,[0,1],false),(0xcccccccccccccccc,6,[5,2,4,0,3],false),(0xf0f00000f0f0000,6,[5,0,1,3],false),(0x111100001111,3,[5,3,2],false),(0xf0f0000000000000,4,[3,0,1],true),(0xaaaa,4,[1,3,2],false),(0xf0000000,3,[0,1],false),(0xaaaa0000aaaa,5,[5,1,3,2],false),(0xa0a00000a0a0,4,[5,1,3],false),(0x5555555555555555,5,[1,5,2,4,3],false),(0x555500005555,4,[1,5,3,2],false),(0xf0f00000f0f00000,6,[5,0,1,3],false),(0xffff,7,[3,0,1,2],false),(0xf0f0,6,[0,1,3],false),(0xc0c0c0c,4,[0,3,4],false),(0xc0c0c0c0c0c0c0c,5,[5,0,3,4],false),(0xc0c00000c0c0000,4,[5,0,3],false),(0xf0f0f0f,8,[0,3,1,4],false),(0xf0000000f000000,3,[0,1],false),(0xc0c00000c0c0,4,[5,0,3],false),(0x5050000050500000,3,[1,5,3],false),(0xcccc0000cccc,5,[5,0,3,2],false),(0x33333333,4,[0,3,4,2],false),(0xff00ff00,5,[0,1,2,4],true),(0x505000005050,3,[1,5,3],false),(0xffffffff,9,[4,2,0,3,1],false),(0xf0f00000f0f0,7,[5,0,1,3],false),(0x505050505050505,4,[1,5,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[5,4,2,1,3],false),(0xffff0000ffff,8,[5,0,1,3,2],false),(0xf000f0000000000,4,[4,0,1],true),(0x3030303,3,[0,3,4],false),(0xf00000000000000,3,[0,1],false),(0xf0f0f0f0f0f0f0f,9,[5,0,1,3,4],false),(0xa0a0a0a0,4,[4,1,3],false),(0xf0f0f0f0f0f0f0f0,9,[5,4,0,1,3],false),(0xf0f0f0f0,7,[4,0,1,3],false),(0xa0a0a0a0a0a0a0a0,5,[4,5,1,3],false),(0x55555555aaaaaaaa,9,[3,0,1,2,4],true),(0x3030303030303030,4,[0,5,4,3],false),(0xf0f0f0f00000000,5,[3,4,0,1],true)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact stop_s_0
 · exact stop_s_1
 · exact stop_s_2
 · exact stop_s_3
 · exact stop_s_4
 · exact stop_s_5
 · exact stop_s_6
 · exact stop_s_7
 · exact stop_s_8
 · exact stop_s_9
 · exact stop_s_10
 · exact stop_s_11
 · exact stop_s_12
 · exact stop_s_13
 · exact stop_s_14
 · exact stop_s_15
 · exact stop_s_16
 · exact stop_s_17
 · exact stop_s_18
 · exact stop_s_19
 · exact stop_s_20
 · exact stop_s_21
 · exact stop_s_22
 · exact stop_s_23
 · exact stop_s_24
 · exact stop_s_25
 · exact stop_s_26
 · exact stop_s_27
 · exact stop_s_28
 · exact stop_s_29
 · exact stop_s_30
 · exact stop_s_31
 · exact stop_s_32
 · exact stop_s_33
 · exact stop_s_34
 · exact stop_s_35
 · exact stop_s_36
 · exact stop_s_37
 · exact stop_s_38
 · exact stop_s_39
 · exact stop_s_40
 · exact stop_s_41
 · exact stop_s_42
 · exact stop_s_43
 · exact stop_s_44
 · exact stop_s_45
 · exact stop_s_46
 · exact stop_s_47
 · exact stop_s_48
 · exact stop_s_49
 · exact stop_s_50
 · exact stop_s_51
 · exact stop_s_52
 · exact stop_s_53
 · exact stop_s_54
def stop_C:=uC [0x10a0c422720e20844e20842845c831138cb90522708021241a4a80f82905012620087c65c8211388011f09310243e098628820250482084682008d02304420c47c1082010423e10047c0f01d03806c0d01903005c0b01502804c620820c59040240440800f01c0340608290b0160280480800e01802804006008008003d,0x20826232e2088ac6289388a106a271931044643144bc04c4190f90692718625e02242e314cc48289388b907a2720f24e0c025c629178ca90422718925e20020c87c04c4110d04a0c4a2f10223e20420887c6109590b8c422710721431041c89c1700988221f05a22e41c89c8288311384190905842c31089c620958c490424,0x3144188c40548211888b90723119420946232e4108c44189a10a8c422720c20844e2084c805483d138c513108010643e62e022310cc420c9a0c5100a312171884620cc41062d179060c423120a2623164c48389888b90623120c18844e4124c480462d1880890b8c5b3121718a46242e31489c25c62d1790a8c42311f,0x31701118b66240a4c46588151888a102a3118526222830a8c441c988cb90523119510746203242e316cc4c28a300459880894510633101120c18a66242a20e8c4c5c0446299880c90b8c533130c01118a66209c450835189028c423110618845e41841a8a825c6211790693101518846212e2048d00548311890b8c5a311c,0x61e022310cc483c9884b88023401520f46222e41e8c4624988c4107a3120b2624283128c4620988311962094624184c4850621188cb905a3121718a45e40a4108c4814831189008c4a3120120c4624024168c4804621189009311962014623284028c48048211888b100a3118520c4622284028c446c85062193900907a311f,0x1119720b66202222e41ecc4c500446259884a8c423120518b46223651e122cc4c2024462d9898b8488c5b3118518b46203242e310cc41a904083a3101610646861011a418cc4854850621939878488c433130809118866262e122310cc4614621188c4083a3101510646823642c310c9c04483c6219880c90a8c433118,0xc90a0c4b31011214188662022428312cc404485c62198808906105b3121721618864e618022310cc446ca3c0459894c9078c433119321718864e51e516022cc404465c821988cd945808b31314011188662336510022cc4e6c8548506221380c944048b3101928808d662614418416cc40448306219880890790433115,0x10780a8c433118520f46202a514418cc44548311880a9449063312011074620d84009a18790a84533101710646802a32e410cc40648306299884a900a3120c20b46241041e8c40546548219890610423120b20f46262602a310cc483c65c82d9880a90b8c433120120546223641e416cc4e4c05485c6221898a9060c533119,0x72e60a0223110c424485c6219884690b8c433109d31701118886260a62e0223110c41a0489060c433108a21718866241820e8c425485c621988088468c433131519020a64e12a4108c40442286219884a90623109119720866271e12232e4110c445420d1a1008c2a3121618546232a4108c44089a1078cb90433117,0x1108d18b6620226101223110c486ca20235989c280890b8c5c3130501118866202212242e3170c4c2023483d9884890b8c5b3101108d21718b86211a42e316cc4e3cc140446221880884c90b8c5c3109921718b66271060a0223110c481482d1880898b8488c443130f09120866230a4108c4c202348219898b84690433114,0x22122310cc404424462d98848906105b313970110911888620226101223170c4044a3c2459888008123401111b28f09186272e02211a3110c4044a20245988089878488c443101131709118b86202232a114cc426485c621988488cb905b3111b29308d66271e12232e4170c4044a20235989cd808944046c3113,0x61e122416cc4c3ca140459888f987942808c3130828501166202212a310cc461482d189cb8088450c443130808d20b66262e11a416cc4c1404462d98942945808b3138f28528b01186271060a0223170c4e5cc1404462e189cb80884a8c44310f]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[3,7,8,9,10,11,13,14,17,19,21,23,25,26,29,30,32,33,34,35,36,37,38,39,40,41,42,43,45,46,48,49,50,51,52,53,54,55,57,58,61,62],[0,1,2,4,5,6,12,15,16,18,20,22,24,27,28,31,44,47,56,59,60,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[8,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x4000000,0x20000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x400000000000000,0x2000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,4,16,32,64,0x1000,0x8000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x8000000,0x10000000,0x80000000,0x100000000000,0x800000000000,0x100000000000000,0x800000000000000,0x1000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 334 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x10000040000,0x400001000004,0x10000040000100,0x400001000004000,0x40000100000,0x1000004000010,0x40000100000400,0x4000010000,0x100000400001,0x4000010000040,0x100000400001000,0x10000040000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (585,10) else (568,10)) else (bif bt v 9 then (556,10) else (472,10))) else (bif bt v 8 then (bif bt v 9 then (461,10) else (86,10)) else (bif bt v 9 then (67,10) else (61,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (37,10) else (33,10)) else (95,9)) else (bif bt v 8 then (74,9) else (70,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (69,9) else (64,9)) else (bif bt v 8 then (63,9) else (62,9))) else (bif bt v 7 then (bif bt v 8 then (60,9) else (59,9)) else (bif bt v 8 then (57,9) else (55,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (50,9) else (47,9)) else (bif bt v 8 then (45,9) else (42,9))) else (bif bt v 7 then (bif bt v 8 then (41,9) else (38,9)) else (bif bt v 8 then (36,9) else (31,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (30,9) else (26,9)) else (bif bt v 8 then (22,9) else (18,9))) else (bif bt v 7 then (65540,8) else (52,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (49,8) else (48,8)) else (bif bt v 7 then (46,8) else (43,8))) else (bif bt v 6 then (bif bt v 7 then (39,8) else (35,8)) else (bif bt v 7 then (34,8) else (32,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (29,8) else (27,8)) else (bif bt v 7 then (25,8) else (21,8))) else (bif bt v 6 then (bif bt v 7 then (13,8) else (12,8)) else (bif bt v 7 then (6,8) else (3,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65538,7) else (24,7)) else (bif bt v 6 then (23,7) else (20,7))) else (bif bt v 5 then (bif bt v 6 then (19,7) else (17,7)) else (bif bt v 6 then (16,7) else (10,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (9,7) else (8,7)) else (bif bt v 6 then (5,7) else (4,7))) else (bif bt v 5 then (65544,6) else (15,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (14,6) else (11,6)) else (65542,5)) else (bif bt v 4 then (65541,5) else (65539,5))) else (bif bt v 3 then (bif bt v 4 then (65537,5) else (7,5)) else (65543,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65536,4) else (2,4)) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 9
def stoph:=Packed.hints stop_code
def stop_d_5:=stops 27 [0x2b14764daa29e5bf4ed2b449e54d2edb1e29e40277114f479005eb2b53517a26252a0056983e2babd1f2ed12724c85cd24364c87601bd65b56a3d00dd96e7c5bf8f14264fc84c9842c4caf]
theorem stop_l_5:LevelN true stop_T 5 stop_d_5:=levelStep_fast (nx:=[]) (stoph 0 337 [0]) stop_cfg (LevelN_nil true stop_T 4) rfl (by decide+kernel)
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 334 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x10000040000,0x400001000004,0x10000040000100,0x400001000004000,0x40000100000,0x1000004000010,0x40000100000400,0x4000010000,0x100000400001,0x4000010000040,0x100000400001000,0x10000040000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 32 [0x834fcf14de49400332f748fc92bf0665f59a40388fc40a1534fdc157db1f6f5e70f343ffc0971f0e8718fc0821f1dd2388f60972bb26508f4c87e0822bb264e21327e1887e00c32f274123f388479846f000957ac38ef]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 50 337 [0xc1576ef2cc940d432b21a3a1a076fa1a86881cb1d136ebf0d7e1869b70d82a750d7e359ff2354c6d9]) (by decide+kernel)
def stopd6_1:=stops 32 [0x1c542817e9985c84500312f04c00625e119db04f700133b00897d241e4c800e1a1f9062011f1d95e4984fc2126ab007a823e3b4c27e003395ba08a3604aec027adea3765ba3ef460c1e6c4bc131d29043e3b4b5322b538bf]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 69 342 [0x1e35136581548d5390d98c86d3fb7c360c65fc9760c9765f874ff50d7e3b0c2a2725ec0a954368d7aeec1be59faca586deb7dd26d]) (by decide+kernel)
def stopd6_2:=stops 32 [0x569843db818e567bb178818d56b0c32f4a52bf42b51c947eabb3b554133daf51f8262e6ed274aec9fb8ea005d823e3bae52b744c50d1433d172182866a4c47e09733b94921321f962aec017e08fbd]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 62 348 [0x675c97697ae73292ec1cb81cbba6bd6c468692ab0186cbf92ec18d63b50d1ccd52815f8557e18071db6ebf0c35fc6bf0c033ad48d5cd]) (by decide+kernel)
def stopd6_3:=stops 32 [0xf79887e20c56b1d8424e57f12ec00672b7411444314ecf9638619ac98c28a002197d447e4e9265e95a6f00498274331d2000665ee91fb230030cbc9d8c85653f448f6e06395b9600c1f0bc9d70c3b0061cac9d1030fbb]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 62 351 [0x30c950dda52ee55e64bb4bc3dbcb7325d9a1cf5a5d9897ee1f1ab2f70fcb32b65db2154cb3dcbb93992ecd96]) (by decide+kernel)
def stopd6_4:=stops 32 [0x266674d821f1d865351fc6245018f147d00cee2368c7de54f0f619930aaa467b61a3f2fd233d74c9f9a2c33d8b9860a804a65e41a3f90c50a00e8b2fb051fb9ea001197c027e79a317b83252c735400bd187c767b99abf]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 69 355 [0xe728079c30aa46b91ae46ab3ee1f22472add867da81b1e0699ab5a01afe181b86d3afe1dbafe1890d81ba6bd6d3afe1a4360701b6e9035fc33a869cdb]) (by decide+kernel)
def stopd6_5:=stops 32 [0x8e5b009b0c7c7ae80064d4f8becf4b352cb4b24be86245b6d8e110fc02e67641a7e5897b00c80899dd8a4f601cae206087ed248a7d4ccce91043e3b6fc323f244814256191f4033b8888813e3c8660a7ae18212ec0395c40c10fba5b122fd]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 36 356 [0x18463a6499fd28ddb696e8c72dc05a799291c105a38169e4ae4168ecdb66]) (by decide+kernel)
def stopd6_6:=stops 32 [0xfb6106abc43d73937c010a5e00d33d3c51f403969e10ed350d323e1e805ccec834fcb12f6019009f6776a8447b70600ca86babb1169a3d9724980069843e2f31ed143b887da578835595bc1069a9798aa0061b1e97265e002396c00cc0fbd]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 22 337 [0x7b62c05db73edb7619973763bb6cec3b76]) (by decide+kernel)
def stopd6_7:=stops 32 [0x1319e972c11f845450c109b9c8f6c184dc26f2eca5ae5ee10452f56d400bb107c76eca3ae8eaa2a2bdbae8ea9df3897da64c57a00f32f3ed3f9c9ec00465f01923f3f6723d98ac30cc00d33d4acbec06068fbd]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 44 362 [0x34b2dc2a23dc86ee3308f65b33f447a181bb0e5d95c376aeaca913244a9166]) (by decide+kernel)
def stopd6_8:=stops 21 [0x16da5b20fc01830cf8bd5747eb8c62aad186c7aaeae615b70c2e517a98b1dcc3158f5c28bb57d8ee6186af403ba8e14eeda1fabac2f4225d806168fbd]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 16 363 [0xeb439764cd8a855bab90d835db6dcb7]) (by decide+kernel)
def stop_d_6:=(((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++(stopd6_7++stopd6_8))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 (LA stopl6_7 stopl6_8))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 334 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x10000040000,0x400001000004,0x10000040000100,0x400001000004000,0x40000100000,0x1000004000010,0x40000100000400,0x4000010000,0x100000400001,0x4000010000040,0x100000400001000,0x10000040000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 32 [0x18e2fed7e4fee14b7d0221e460840a7f00099d13f4b4e27f6df8df823810fbddba0990fc41d647864ded89960057e0822fb23ce27f011915907efbd00099f9c423c620c22c04ff]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 299 337 [0x391aab6c09920f26a181ef512350f32f265d05b082505be19474161ec576e04f8e4aa9be1f94c055412421db93a2350a954311c22848aca0f0e5e59faef1d322ffd4ef1d41bda9db226c0799f0c163ec418258c91c286ab50cdd1499062aad7d5f85b6623459aba571f0b6759ff2b2cd5d9db4d8c761be598fe51dd648094779,0x167dc3f6f2ebd52e77632028db6184f8a6c2d1a3022628833904ab0e20e2d6f3cf1a361ca20c2515bcba2ffd52c779c3886db4bceb5940c7241beaff207d543b72fa638adb9c9be8d456edb0f22bcc627e886aef38dcfa0d7799437412a]) (by decide+kernel)
def stopd7_1:=stops 32 [0xe187f00cee53240867b2bd4019f8424c3d53d8057e18237b749fb64f601e023e7a5b9f4f30fdeec227e20bbe819079a2e36132affa0453b4b4128027f292422842bd7f7ef24bf8638ef]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 301 362 [0xd62fb032e74b147416093bca0b3d34175e677274f8acd4a6920855081944dbdb45c6dfdd191743dde0baf1169a1ab983975a7ecb85f05d384ba0b9f1f682e5c906508414d85816ee05b7abe0b8f0898831247e30bb302e1cbff63cf69345ce793d36bb2ca33961ad1e73ede5582dfdcf6c16eef70fb323e2bf77cf420cf38edb,0x66025c4a17c765125ec477c38767076b7060b8a31f4873db4d3776ad9f0b4181e054e5017fe48301d941e620bf7060fc17fe12442cc760bf70ae8a256c0be72502f5c0bef6496060be74b05ef84a7dc17be12a1048320b05eb995e3c8fbd55b043829600bcf24305e78a240bc702efcafd660aa177b711911d402edd6d89a7b3,0x183e3d1d]) (by decide+kernel)
def stopd7_2:=stops 32 [0xe487f345867b3f7ddae6182cfdc33b3354026023e38009b266132098af8804a6106801219f962bd97e097d7143fa857e019019db008a044da937b0011900127f483f803c08fbf]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 395 387 [0x29346a9255c9540db21b865892e0cc3a1bdb273c32c497a563073a676c8968865892f46f4b45bfb725387b0cf14f07ea49b966d070a6a5a24390d2152a97c970c3580cb6b562cdd65b4aac886fe42a07d4ac6bad9119615c772c136b39728dd6dfcbad2d01141db8543d88424079a836c8ae3a2ca190ae523ec850a6432f2643,0x121ec477c326ac8e24c390c1facc54960755bab0940b0a68fd44644d3591d68c79a216b0466db2352c459c4ea950d171cc6a409448c56418ccdbca1898b008831247e308f8bd55b51051b40f74d7ad00a86a08b96a3e3970d0cbe9b7468435842fb7681ee1a1db816e23226c83c33e1e49d3f9a322194492f08b44511b501bd8,0x19672e89780bcab325a2194e61f5b9498c0eaa50e715486dfd63b41e5865f4c61b4d736e938a9e2d98adb8178250be5]) (by decide+kernel)
def stopd7_3:=stops 32 [0x689d4fca2085fdfbc92fefde19192462fefaf00618e89d57e6040c3e7b0097864defaf00cfc40c5f6b0c27f0040a2a6173a0f953c70a00972ac28007850f9f95a1fc00865478bf]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 321 424 [0xd6eb58a990d4efbd65fbd59128b2351d8fb47bc2eb5840d65fbd2318c576ca776bad04ad8e6525f2351dcca13e3535c2db58e610f2e77c0aa7c6b2f5c37cb3579fc37c8842bb0297609884f9ae207ec31436051d0c4d852e12c487cc976ccbefe4a18228e844c52e12c4a385f8a1731607cc4760ae4f61d5ba77db30f1e2e60b,0x98a16ded143826a3ef29fcd26a3ef096756a8848e572c90c6f2f6c88570cb067dd861e7e5599f761041c3e3fb3b619f760c432ef9e535ab59f74cc1f1da16573a55b2ecfe1f70f8ef9d5db36f9f7f5b389b928b2551d864f78ac883]) (by decide+kernel)
def stopd7_4:=stops 32 [0x73d0221e689ff722f5ccecf967efbb70c335930631d1eec72c6313127e119d9437e0195062bb10456a7b00219510019f8424cf89ec02bf0c11bdba4fd117b48315ebd78030bf]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 387 444 [0x2b71801c2e47a216dbf80dff0323c38399d2ccfefe32e42cddbb0733bdfdd60ac1cbe48393cc35d703181cbeb60e57253ee0e572af898c8d442380b40e4f7bfa0ee25aaac3d8187b21b52c0cc32087e6b10fbc072381c7e07138070f81c6e07178639b042553abb6ccd21d14f7b14fe69621f78389d2c1c3e0480dff3bc99f03,0xf483a5cc0e87038bdae06343944b458a7f3425a3ef9609074781d0e33e06323bf2febef4b44e70e8e77c4fcb9aeb834bdb609884f94d7103f6052fbf8397c1df125105f0660c1c4ed707e70e8e958956944ac5a5bbbab106ade2958839fc0e7706b788628fb2c1595c20e7f0690fa8d6ac1cee4ae9da8eb4b0c1c3ed728d0f63,0x1d9e3d26c61ca34221b3fe5af52483afce83adc2963ea963a2b88e0d2f6c3be24a20be0c18391daf4fe70f2e978936944bc49693156eaade297883abc0ea7072c3071fb5c934074781c6e064787074fa599]) (by decide+kernel)
def stopd7_5:=stops 32 [0xcfc237b8819beba6c80067f10337d749fb68c9ed592fc33247d345867b1730c148cbac4025308340090cfcbf48beba61fd42800464021e48cfddf27debc027f29242285fee92fda3a2ff]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 337 474 [0x51a89515d7c8ce22a2c2c3d895b6461151108978cec5a8dbd3d75c99ffae920dbe0683062e6c532ac95ca5b65fc3e6aeb76bae23c6c328c18ea0956ad3aee28e7fcd434854aac0bb8b1ff350ca7d38bb8a38834e45c9b3369cad63e94c9e96a22e33883790b6152c2739e215ca28c2c194fa71461471069cc3d3c11b4e5bd1f4,0x60ab7c368ae42a8eaef3b47e36acb0fc18f414e0b2356ec33ae48015ab64aa19b75ff71a9148fed16b3ee1f48c72428e559476505a9039f70f8ec755c79ce3b2695d765fc329cc0ca0123128ebae1b2575d28188db75fc970da1a5aeb9451c40d14f2628e28e20d24dabaf4fe6bf865112f14381328f5652f294ec0652881]) (by decide+kernel)
def stopd7_6:=stops 32 [0x69354fe00432a13f881821f6d7031229f5334bc5022082266a7411977864004fe52485fc227b00cfc237b8819beba448feed2be019fc40cdf5d27e88814f6a9a7ee09be19827d005fb610fb]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 300 500 [0x1a4b1336cedf29c8fb1e7a7c8e5d06746d221c87f0fa3ec64908e55bb90abbc54326275c6c8551e13aad7cf1b559267f6c44410634c0c2424701626794176ceb2f2cf9bae2543c95528c8ff2fdcaf8c276d7ad0fb1016b3ee1f4487301bb55652d941626794169b0e7dc3e5b1145ce0c525c4210642a241bd365e59ab97b35ab,0xcaf5df2ef23f3f48d4ed18692d2188a3b282ca2576a69b6c562731c61ec9aed4b34d352930ad73b8a21ec1693d691835fc84e84f3887104a0b5352cde7afb8833fa72eaa5db5f8f13ce267941681271c9547778d4c04c42108e0]) (by decide+kernel)
def stopd7_7:=stops 32 [0x1ea9fac68fbdd9aa5f804be53b005f98e117b69e1089fd634be0222af106aaf6d1a65fe208087c6f5ca00e1841a7e58afe53865f6f717a87f7d78008c75019fb0613611be952195fbcc3f803c18faf]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 230 525 [0x2352a8ef2090fe0875b251de5de3337b455dda76fead3fc81a5a9cff29da3cd25a43133c11d5666f3d446faa759d83dc4bd82c60f810f627284a13b3ca0b19c14f4548692e36c9b503586a07282a154349fe9e0b3634edfd59a7138d034b07b2da35873f0620d491a9d4376d6c8c2a239d69cb24e79d927794160b27e37f2643,0x18483f6270447115508ec552a0423b6447288e4b0311c8f41396d2b648576c3d90e3b1a92f]) (by decide+kernel)
def stopd7_8:=stops 32 [0xb145957f29cd2fb7d87f00118ea00467ee980467d00cbc2146de54a5f7d78067f29921b7bfacf086deeaa2bf101177bc106991f3e804fe52483fc9f089ec017e6b8847b0049979a6113f80f8bf]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 290 460 [0xdd88227e776e821ee25dd5d96490ad77f8e8457c215b2627a8bb08ab8229e08a38089f9d7680f81089b8223e64b089a41e8347266d2112f2b63ec79e9342112725ac4758223e0dd1f5ad8445cec7c221e28c21084f8c238441c10ff0969610ff33574010f76b08779de66b421ce12064fc217e086f821be75de510edb28cfa43,0x6e8420b3c670de304288d88cfc223e4ec233e481ed7fa52ca3307aed88222e2ff08c7ade56b0467c1c02c489ce6b08cbadab6118f25934b1d810773bcb358e845bc84ef09d0cdd193139c41ed8461d4c229e16212589faabb39c59312dd308af92c4210ff0627d29822fe08e1189e117701147288295b045bc93ac957ca337b2,0x3eb40224e4c4e2d62dcd146]) (by decide+kernel)
def stopd7_9:=stops 32 [0x4e1ff0b2a984a1fbebc008654088809f9526d88849ec027e793f8067e78437ba89f84648fe019f9e10deea1fa9838ff051818f6f39007953fc047f00b3a7f7f8fe01e347e21675eefd0feb9401c308334bf]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 294 549 [0x673ab8475cffe43cadd7658448473c65d57ae7f77c449843296b1130646a3d016ffba046fdceed5e3c677df6b79f7618046dcad9d17449c5ec19f6211476add20a112b118f482863cd718a7603c44a739821624210c91d3084515c76238fb113b09dd1284f4e7f94ec235e481ed4dd8469c9ba15a8627d2117f099e5120cb3a7,0x8fb8873d10045bccac1de684f3c789e21761ec170e730f64b7fc3b71dc3864b2dc98215b3b9f0604addb149620bfdb5811bf5b0cf4660b2f63a519617845ff08ef823de08f3822be7705a1b1cca7934fef6d3772de11658448611df7b8fe99d7]) (by decide+kernel)
def stopd7_10:=stops 32 [0x80c1000119009b43f60c26ca3270fb0851578027ca90896c027eff6117f7b4a11152f5a5f005aa34f497e5a8447b00b98e8fb65a50098c20d3f5a48414e8d4e2105aaf73837803c20faf]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 247 571 [0x5914870ca3048fc210ee84864f1d092f824aeffc248e091f8607593073bbb14165059475337d12d20b2594161ec6068f10c6d5235075b618320ca353b797612370627d33f59676c8245e25a43133c32acccb910a73787b158b9897b09c0244e090f8242e090789f1e6d42aad5d358adbd8ae1c0903823fe56c011f724ec25e43,0x1f92fb55ad46b0a0d8261fe6b85f5cd4ec7ecc2b86e8659da2b8fb17b4b6cc125f7fe126f0c4bd8248e092b824ce8f3ff093b9de0126f0499cd1e20c43b8048fc6]) (by decide+kernel)
def stopd7_11:=stops 32 [0x745eaa6262c6c5d9804c57cf9fe2e3f802c53f7747f5948017e8d3e65fa62a3fc4c7f00b4a7f888c3cff8680029d1a7c4a74fdc29def47f70cb4a01318f00172cfca7089edb006010fbf]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 276 591 [0x70c4744e0d31069d12c317b1058bd8a50e505916893ca0b29cf5d0c239f99168b41823024620b09c4944978d076f17a1058bd092e505a5699e73d09d49c55a67ae764196f4e7f94ec6a903da9cff2cf308d4afa5897289ab5f34c412dc4155db43cb96e25221ec628be8be8319c6d96cb62be53c987a1060967ad54c30bf9969,0x16e0c00e66a448a602621084700d2582a19313ae35bccb22858951d73219497108613926d1be0c5c8b7c360a87930472c51811a1031050154b6437185113240ea16d7ec8]) (by decide+kernel)
def stopd7_12:=stops 28 [0x1574c8d15546c62a80642a5c7ca3fc7d1fc748063683049b385cc6c61a80632e0f83450cf47801730c1238b4c57515b47351c722e5007130fbf]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 271 601 [0x86121097f8ea99b19a1b1cca7934f84c7d4ddcb8485c6112186498ebb98227beade7c33f62282131714a717a18584483104c3d6dd5130457a18585825ee0260e481ec5b28906dfa76c25fe025de0c4fa502f8212f73d5258113483d068e51842109f18470977828d4b30438a33e90d8b60fd8ba1a76c25ce59034b1545925a43,0x42c4262e02cc50132f25afd90e1886894e6d2d069d12c328bb8bfa2130720aa56c56cb0f75455b0ca7930f420c12c130f0608b05f9690c267969ae8bf6c1fb095b09939914870c1090c499be89696281327140e5b7e1c3d92c3b70e19471]) (by decide+kernel)
def stop_d_7:=(((stopd7_0++(stopd7_1++stopd7_2))++(stopd7_3++(stopd7_4++stopd7_5)))++((stopd7_6++(stopd7_7++stopd7_8))++((stopd7_9++stopd7_10)++(stopd7_11++stopd7_12))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA stopl7_3 (LA stopl7_4 stopl7_5))) (LA (LA stopl7_6 (LA stopl7_7 stopl7_8)) (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 stopl7_12))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 334 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x10000040000,0x400001000004,0x10000040000100,0x400001000004000,0x40000100000,0x1000004000010,0x40000100000400,0x4000010000,0x100000400001,0x4000010000040,0x100000400001000,0x10000040000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 32 [0x64a1a58310811fc03c4fceb0b0814278213f804fe5248450bfbfd8443cbf885ecaf4248197f78097d6ba27e968247011c422c34478248c3fbfe8218ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 904 337 [0x2444d87dcac83fcdb6c87e43cc52a2b56f2c22839bafa41aee43f3cc666fe85fcbbce9d6868c5531905c661817fa2162860e43ec4366b121918421c395558fbb1a199ba0e39287b085f0ae502e751f4244f4078573e8b57735f0dfcf0a7145ec762c63204c603fd119f7722b8e94c76c8aecc3ec4f38835c4146e91883744c76,0x6122cd2ed29a289e798e22c21f16558e881f873acfbe547994c31ee5848d55cf26d28d133698b35884d04779f24bc7991d6ca16a0fb1538444d88e9e7d1296253c2653ca38800a5d128cf3736e1bf9e1e8394bec5ce24b781368bd107e0ba663c60a6125e287431cc7426d404ed9236102143666b55f564519186db6e3632d94,0x4ad406f606cc78835c65e244b4229c41b895a809db25fe633370e214a05860dfeb6c9346630d3ed2ff343768537edf4417f23a66db4719e8fb09b410a1b4c10d91973a4cbac6508e88245f184ae7420ca12b57ad944c632711c10be8bd8ed5fa511b58f16b5849df77233864887b114f10c082ed262d3d8ce52decd9f7c7cab0,0xa79a199b98f9ec42358eab4acb363f621d5cc52f06795793d0f623bf9087cab8f2bd56041457a18e31757ea55a61a69ad19b696f38d3ed471516d26a36a638c21b5466c690a9ea1b6f14b5d3429c66c9686b70a3a9032db31b9625e1268c8260c214b6981bcb7e43712c13d4210c6f6322b7a3d113125f91d441a9c8c1928874,0x18605ecc5c4440be41786c48874610b58e53bb6e69ce328ae77c2ab20b9c7713e15c93f86a6b645745ecb62c320b884f86c1783f68f21f9821c21929e132995547ccab2d2a8e2ba2c9a93994c705e3a6b139433371001471401c]) (by decide+kernel)
def stopd8_1:=stops 32 [0x11032fad3a4ff294c9c323488831028d3648c7fbfe86249fc027f292422840887922feef97da0dc3f804fc22f6517f7fb10849032fe9062fad1818ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 918 338 [0x8633fcec81d7ef7075b94780eaf26181d4e35b24ae78395c0e4f00e075331c3bc458e883f4439d81d3e11c3d80c1f3ac0e9703a3c864303a1c0e7f30c8eb1f7f31039ddbf8039dcceefec330dc1cce072f81cae072787f33e0e470e838fced82a0e37038bc00e270387d0eae0e176bef8385c839d3a3b06f38f7875880379d96,0xb40c4de14747c4156e055781e2e15c0767ad83adc77c6182f89640f0f303730073b91e80e9731081986408361cac1e0e43341a020eff227374105fd83f944b145cca03b301c2e0a60def23204d01077b81dde56e83b9d1e03b7c08a2b46ff4cf4388406cf95b2076bbdc1d9e62892300e670397c231c0716513cf46388ff5651,0x1f5e07d390678aa707cf81efe07bb9d470dd107cb934e03e3c6c1f0e670cf1c7f56b07bf903ddcea41ede05e31aca3a63c790fcc0de140c407b381ebe07ab81e9e078b81e1e078381dce01e8e079f887103b5c0ebf2383a7c90156e055781e6e07978a03c9c0f1f08a53f99301d2e074781c6e0717801c1ea60dff037dc0ddf4,0xd22847c52100f2660817100faf5352f294e100709b09e89333b003ffc2647a102200ff70353a01fde6284ca03e9cca5e519db983f9c0c2085197b21ade1b9407cf992b9427640fdf33f4745cc1807bfa9a420e11103f5c22d80c873adcc1f9e41c027acd5c74a2e6c20192e403ddcc95ca47d920fc7217b10e9dc707df81f6e0,0x23c9bd91f163a20420c2f320843898d166b0a667a6820fe0083b808378d612723e2c74d6104f2b410677ba020be020aeafb0ecf4209e62be0411c73d8171e05c385840fc6be7278816250fb124420631c3bc45840dc102f0403c0fff301d228204e080f8a707f381fbe07e78347074f8202e102e03f1c03efc0fb700f6f32611,0x19c1652234a2678210841463c27088b906108878220e270d41f4087f917b1dc583a9c2181746d0919308d4160fd11ddd6087b83505043bc010e7010df20c28771610b70ea4185261086b89d14f1c5a3bc51ad5a0867bdd010c7010bf2202c5b085b8d6c20215ea624c210a773c1cae07278c70ef116109f0ef38425c2b94c484,0xbfc9e0457c1157638439c10c7041dc105f478834450114f0451c0c113f0113709841318efd1c1d5e4830dd1e20d11608978270089392efd908a2288a3300e4d27bf086f8217e0837958415dce511445184984223e]) (by decide+kernel)
def stopd8_2:=stops 32 [0x4428879041a427c1ae3f804fc22085fcd125f5af8491a3d492feb18be02227efecd53fbfb31c02144109fc027f292421b28a10221443c8208315eff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 775 529 [0xf49db48a16089f8089390cc9db6087f80877b5955d411bf046dc8072766867f084f808d798234ee7afba24a26b9e2c8a27794163ca2119f18e35c20465cac231e1ae131c1c9f8ad14e74ef08c3808bfa3e8d6eb4c2117708f0b021808b79913f16529d544a69858089ba9938ec58d911ac48eab14612899e21144519c1651c31,0xca3a120f00487c12170483c51d8902dc280903823fe0608e79ff08c79045dc8430c510ceda450a1993df8445c10f75768433d91a9722b5108103080887999bc794423ee1ae131ebd89918e2c82823de1589de08a71011073337944cf1087d88420dd587a0892423ce4cf2811df00475c21c418f09c239e7fc47059a10728ac2f,0x107e448b0c2b8cd0e82b4849fc85e88741237639b3f6049fc51bf1da1093b824de0933824ae09178a252127730b00a0244e463b049bc218244e1874463b012672193147092f84c1ffa771c092b90c98b242183ff1923b2195145388d62771c41b8cc5729afff1d0241e2ff009238247e09078b612370e88848bc34427a12271a,0x4b3c04b1c12bf30b18812b708e5108a7101e2771c255e31ca627c17804a9c63b04a7c51c352438886fc251e09438efc253e618b6e5a440bbc274279c57199e9ac9f8487c129724ef0f631e8d1087b0248e561ec08af92d6084a3c85ec4a2288413c07358deb0a3c4ee98b3fccf9add18f45ec411ad584a1c2b8874a69fd8adc7,0xd993f71c4095b9d35db09af809ab90c4dd84b9c13fb04d3c13470241e538db6099f904cdc0ef066f75bb94e132f0868041fc08c39dc6804c762d84c1c12ff144ef008cb8a337bae3e13273b098f8262e0987847047f609738260e025fe7612f7012ef201c9db097387f9fc25be096b8cf88b0b219938fe20254ed63a27e2b5d8,0x5b09b384805c7107099b825cea630868db5c]) (by decide+kernel)
def stopd8_3:=stops 32 [0x1b28ff6a17f7fb7ef3c217f6aa27f97afefde10ff10517b69921fa213f804fc415e9968cac3ce1e51fc00e4fd0f086859c3c6038427f009fca49086ca2834ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 613 621 [0x460d82f19c4d9398f1886c5919d82a5528911c360bc746624930480c4d63a63e40aa2c8c205e63b6441ec74c76591933ca6443b1e13890394288c65ad54daf54a2182631dfa381869c6a463ea509e130480cb59d3e49504c78f6231c54063da815089084a2405dacd9ca2679466f50246ece24623ecc944cf0ca286e0cdeeb67,0xe464addb0fb3284bb1a0de8868513a55b31e887b15341dfe687c15ba67c450df3c9a4f97a34d3bd6cfe8c323ea6d7ceedd592181464cb19f53b4a3ab3e1381682c7aa111477c4255ac8c00b2fb1b277c465d9396fd33e0ac1dba30020b824763c84ea9528b60944cf1097d884219d5944e43d9308887b0437935e47497c72511,0x2cf09e91be49504271f3141ec759899e240c226d18f09c9f19af2c9a754935d0c8b9af4d6e99611100890887113c099905eb0ec18369ab359358fbb1e220b157884951460cbda6068bd2c84dc174a2bd104894610af18072afa16e26060d42cae1aaf55d18110f626789818763c2728e99f68cf432269fd2e6c96ab622b6ddcf,0x678c1b82c958723e8]) (by decide+kernel)
def stopd8_4:=stops 32 [0x1691fc0284fca3199829c7f009f9b28a022f6d40089fb4c109b089fc027eff6fde117f7b4a234549457da848f5944fe013f08bd943bcf6628e1e2d53f804fe524810ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 762 397 [0xb9a199368fd3489f8b47f5bbce206227e2053dc084223e30980e5157814ef098028de0a338291e1930539c14df0c4d6bc28de0a3390c6ba0a6b8299e0609938263e0917808bb840f0703b9c0d9764a050fc142f24281e6cd0e1c01d13e3c098b89b3c8339bf3e14c708e89ebfb21c47a1c22519277ae6c3b1584c3cccf20ce6f,0xf14e85937109c2a6e0a9798288ef584228d1e15093a84c80726cef4d293a1f536be777743d8c15270547c274221e20511ce94770f63a538545c6388e8a13a15637e535e148f090a878231e01f9e60647829ee4241909e08c23a263944086427e247c64bc42a1e26c20629f8a0a7b990527cc30849947e98b4c97881507053fc,0xb87687e16d82aae099f8078781b4e0c4154f086fc57854fc249e3a055bc156730551c1537052bc155f00525c3ac0555c439e83c78c8266e656275de5192b77e64bc4054bd6c0a4398a20db07088ac8fa15270ce8b08553d4c5ed1e20aa399b0513cc22c26c265e608cf85e8cdd1d0582e1b05e0513ce8547c151726e2153f131,0xa2159f06e817068f106a8b200a2b8181826be411bf6bc1fae6064f8d78ae5026ae411b70333c2428ae0ac382aee60acb87fcc66c1ac295097b107b0269e0b6109f0b643f64333741e99b4d266051053bcec158f0ae156f04d1c11af0331c92369ba17c198e07e158704e52db055fc2b8559c1ba29a07bf857105f008d38600ab,0x57dc730f629c22423ae09c2bde0b787b0b22f620acfb5a0a5b9328f1004ddcce0e11e706d5eb0af382bbeb7880aeb82b9e0708ebb9cdb3dbc480f01d7940ae38a0555c051bc1467202b7e0adb81826ce094f8239e7fc181fbe078b90335c0ca73056bc15a72182695e146f0519c846b880acb82b1e04855fc0ddf307b0dca11,0x398583cc1b0a5f9851e206760f9cc02c0e01c360bd6717421c4a21215ef02e03f9cc0cdf04409ac270d82f1d05c2bfe123]) (by decide+kernel)
def stopd8_5:=stops 21 [0x68a19e8b90f943051c25a433526100948418ff3d19d8ce47f01213f2c42ca0bf1fc01b29fe6e3357f]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 465 706 [0x37e52427ec6fd00bd1464d122cb511826cca164a843d898360be3c6181786ca309cb090842568d885e87460452223b62152a893a8650b2543939916086ca586a22c52a11d1644b64361ec6415dacaca3ad90a6448a84da87a62d98a71e318e294091d2e28679d8436256cdde705d1cc31154489c87b29a105e1b40b821392991,0x852d10c6c9440886fc57e4494608df94d78d44e6aa1be2c9b889823d157a1a95723296a668ca7935af4ed5788635d457aa0db5a140223d44f614a05351291a729d087189046e288e318fb478d28860988efc48e11a4a1d82256224437f19df890462288c18d35376b14628863a4528143327bf8ceb1cc6948e63c419230e9488,0x83441cc30e9e88df95a0a7b05c456823ea3189cf54390593b112090c75e0e7522b3529e131abea41a3c025da2ecd62a475e7289fa293c14f45a2b35453c2695f31baf108d71118272818b643e]) (by decide+kernel)
def stop_d_8:=((stopd8_0++(stopd8_1++stopd8_2))++(stopd8_3++(stopd8_4++stopd8_5)))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA stopl8_3 (LA stopl8_4 stopl8_5)))
def stop_x_8:=toC256 stop_d_8
def stop_d_9:=stops 19 [0x1fca1201b2140080a03c0402bc0e06812110060900c0f0027f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nx:=stop_x_8) (stoph 727 337 [0x5915d72b9036d193636464de53e14f7f19c6e6366dca54398da36112166a7cc6ee3d5417326e34810c114714e50cd840452a16e628e3430c1bc78f94a40d42d464411436cc5e38e3d68e89e838e9c89a69b6e50ccdc2cc51c41b05e350f9d79c710e1baa724682c0536638fd59164c955bae531b211bcdbe38e3751f1c73e463,0x39b71b91a5234e7735dc884a041bf36c644518075cdc76781aa38cd82e19518bc6cacb3590369cb46c1f82946cf1c6cb51825c520b86ceff1e34a923942742a70a0606c9910c0384f285a89b8ec5a990d5144a2286c171294b14dc42368d8e634efceb4f34c9b05d392628a221681136164c268e332b38f554e48d09a091a8e3,0x66307285d4584128d98e2a1a6b013c09b0692da37b9dbd9aeb1025164a64de41718915aa5f856f16057976bb18272418b14450d82e2fa3926355e86994544585160ffd7e4ca9ad56eacc3988999cad131a56a80d6006ab5b937246c23e286cc6d57ac556638d5ec908de58615af8d1459c7284af558312ed38d52d64d57fb35b,0x54722e3882384398c49b1645c1c0110df08ac8865b208da33272406ab6d37c9ac470e4a1b68ab3644d66fc80d07b6d619ba2f18dd0e449b0c91885484a323aeb63ad3cd493905c74d555a6f5b58871ca06612e1236abd62a7f885a89a811bb86bf6cc6d369a5bbda10a2430e75f9288a1b05d2bcfb50375e519313fc8c139ecd,0x8deb9540ae091c79520d451a71a99ab1aa362072edb05a2f1db49b6db89ae20f96904248092a3942f193252d04d1da4f135796b32]) stop_cfg stop_l_8 rfl (by decide+kernel)
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 19 337 [0xc91a0ad123238c8c5e38d1c18e3]) stop_cfg stop_l_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 7421773853659656072
def wit : Circuit := ⟨[⟨.or,[2,4]⟩,⟨.or,[1,0]⟩,⟨.and,[0,1]⟩,⟨.and,[4,0]⟩,⟨.or,[8,9]⟩,⟨.not,[8]⟩,⟨.or,[5,3]⟩,⟨.or,[12,10]⟩,⟨.and,[11,7]⟩,⟨.and,[6,3]⟩,⟨.not,[15]⟩,⟨.or,[16,14]⟩,⟨.and,[13,17]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 12) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133805__k13

theorem PEqualNP.Outside.V_meta_133805__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7421773853659656072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7421773853659656072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133805__k13.upper, PEqualNP.Outside.V_meta_133805__k13.lower⟩
