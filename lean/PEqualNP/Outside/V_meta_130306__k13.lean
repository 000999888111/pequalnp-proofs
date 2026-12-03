import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130306__k13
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

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+72,ws)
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
 | 0,st,a=>(a.reverse,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→BS→List (List Nat)
 | 0,_=>[]
 | n+1,st=>let s:=rf st;let p:=rSt ws w ((s.1>>>nw)&&&15) (adv s (nw+4)) [];gW (mW rs s.1) p.1::rSs rs ws w nw n p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n (0,0,d)
end Packed
open Packed
def g_bank:List (List Nat):=toC16 [0xaaaaaaaa00000000,0xf0f00000f0f00000,0xffccffccffccffcc,0xcc00cc00cc00cc,0xff000000ff0000,0xaa00aa00aa00aa,0x2222222222222222,0xff000000ff000000,0x3333000033330000,0xffffccccffffcccc,0xa0aaaaa0a0aaaaa,0xf0f00000f0f0000,0xffccccccffcccccc,0xaaaa0000aaaa,0x3300330033003300,0xcc00cc00cc00cc00,0xf00ff000f00ff00,0xff22ff22ff22ff22,0xffccffcc00000000,0xff33ff00ff33ff00,0xcccccc00cccccc,0xffffff00ffffff00,0xaa00aa00aa00aa00,0xffffcccc00000000,0xf0fffff00000000,0xf000f000f000f0,0xf000f000f000f000,0xfff0ff00fff0ff00,0xa0aaaaa00000000,0xff000000ff00,0xcccc0000cccc0000,0xaaaa0000aaaa0000,0xff00cc00ff00cc,0x8888888888888888,0xcccc0000cccc,0xff0cffccff0cffcc,0xf0cffcc0f0cffcc,0xf0c0f0c0f0c0f0c0,0xff330000ff330000,0xcceecceecceeccee,0xffff00aaffff00aa,0xcc00ff00cc00ff00,0xf0fcccc0f0fcccc,0xc0ccccc0c0ccccc,0x33cc33cc33cc33cc,0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a0,0xf0f30000f0f30000,0x22002200220022,0xfafaaaaaf0f00000,0xdd00dd00dd00dd00,0xff00ffccff00ffcc,0xf0c0f0c0f0c0f0c,0xff550000ff550000,0xcc00cccccc00cccc,0xffff2222ffff2222,0xf0f00000f0f0,0xffff0000ffff00,0xff00cc00ff00cc00,0xffcccccc00000000,0xccffccccccffcccc,0x5050505050505050,0xff002200ff0022,0x3333330033333300,0xff003300ff003300,0xcc44cc44cc44cc44,0xff0affaaff0affaa,0xffff0022ffff0022,0xaa00aaaaaa00aaaa,0x33000000330000,0xffffaaaaffffaaaa,0xffcc0000ffcc0000,0xf0f05050f0f05050,0xff0f0000ff0f0000,0xff00ffaaff00ffaa,0xf0f03030f0f03030,0xf0f0f000f0f0f000,0xaa22aa22aa22aa22,0xff30ff30ff30ff30,0x5555000055550000,0x22aa22aa22aa22aa,0xffcc0000ffcc,0x3030303030303030,0xaa88aa88aa88aa88,0xf0f0c0c0f0f0c0c0,0xf0fa00aaf0fa00aa,0xaa88aa8800000000,0x88aa88aa88aa88aa,0xf3003300f3003300,0xf0fcccc00000000,0x33ff000033ff0000,0x8888aaaa8888aaaa,0xfcfcccccfcfccccc,0x33bb00aa33bb00aa,0xccffcc00ccffcc,0xeecceecceecceecc,0xccc0ccc0ccc0ccc,0xffdd0000ffdd0000,0x8888888800000000,0xaaaaaa00aaaaaa,0xfff00000fff0000,0xaa88aaaaaa88aaaa,0xccccffccccccffcc,0xffddffdd00000000,0x3333cccc3333cccc,0xa00aa000a00aa,0xcc000000cc0000,0xdddd0000dddd0000,0xaa000000aa0000,0xf2f22222f2f22222,0x222200002222,0xcccceeeecccceeee,0xffccffff00000000,0xffffa0a0ffffa0a0,0x3333002233330022,0xcfcfcfcf00000000,0x4444444444444444,0x22ff222222ff2222,0x2222000022220000,0xff222222ff222222,0xff33cc00ff33cc00,0xf0c0ffccf0c0ffcc,0xaa000000aa,0xaa00aa00000000,0x202222202022222,0xcccccc00cccccc00,0xf0cffcc00000000,0xffccff00ffccff00,0x44cc44cc44cc44cc,0xfafaaaaafafaaaaa,0xf0f000f0f0f000f0,0xf0003300f0003300,0xf0f0fafaf0f0fafa,0x220022aaaaaaaa,0xf5005500f5005500,0xaa00aa0000000000,0xf0c0c0c0f0c0c0c0,0xaa222222aa222222,0xffff00ccffff00cc,0x2222222200000000,0xffc0ffc0ffc0ffc0,0xf0f0c0c0f0f0c0c,0xff88ff88ff88ff88,0x5f5f00005f5f0000,0xaaaa8888aaaa8888,0xff00fff0ff00fff0,0x33ff330033ff3300,0xaaaafafaaaaafafa,0xa08aaaa0a08aaaa,0xf0d0f0d0f0d0f0d0,0xaaaa888800000000,0xf0c0c0c0f0c0c0c,0xcf00cf00cf00cf00,0xffffffccffffffcc,0xffff3300ffff3300,0xaaaa2222aaaa2222,0xf0000000f00000,0xff88ff88ff00ff00,0xffaaff00ff00ff00,0xff002200ff002200,0xf050f050f050f050,0xf3f00000f3f0000,0xcc00ee00cc00ee,0xf0c0f0f0f0c0f0f0,0xaaaa000000000000,0x2222aaaa2222aaaa,0xcccc4444cccc4444,0x55ff000055ff0000,0xff0fffccff0fffcc,0xfaf0aa00faf0aa00,0xf3f03300f3f03300,0xffffffcc00000000,0xffcccc00ffcccc,0xf0ccccc0f0ccccc,0xff220000ff220000,0x55445544ffccffcc,0xffffdddd00000000,0x22222200222222,0xffccddccffccddcc,0xa2a22222a2a22222,0xff00ccccff00cccc,0xf0f0ff00f0f0ff00,0xf0fff000f0fff00,0x2200220022002200,0xeecceecc00000000,0xcc0ccc0ccc0ccc0c,0xd0d0d0d0d0d0d0d0,0xcccc0c0ccccc0c0c,0x88008800880088,0xaaaa00aaaaaa00aa,0xcccc00cccccc00cc,0xf0cffff00000000,0xa0aa00aaa0aa00aa,0xceceeeeececeeeee,0xccff0000ccff0000,0xf0f0f000f0f0f00,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0x3f3f00003f3f0000,0xffffaa00ffffaa00,0xf0f20022f0f20022,0xf0ff00ccf0ff00cc,0xce00ee00ce00ee,0xff02ff22ff02ff22,0x77007700ff00ff00,0xcc22cc22cc22cc22,0xcc44cccccc44cccc,0xcfccffcccfccffcc,0xffffcc00ffffcc00,0xa0a0f0f0a0a0f0f0,0xffff8888ffff8888,0xf0f0f000f0f0f0,0xcfcf0000cfcf0000,0xdd000000dd0000,0xaaaa00000000,0xaa88888800000000,0xff88ff8800000000,0xff22ff00ff22ff00,0xdd00ff00dd00ff00,0xfcccfcccfcccfccc,0xa00aa000a00aa00,0xaa888888aa888888,0x3300000033000000,0x7700770077007700,0xffaaffaaffaaffaa,0xaaffaaaaaaffaaaa,0xffaaff00ffaaff00,0x50f050f0f0f0f0f0,0x5500ff00ff00ff00,0x33bb000033bb0000,0x8800aa008800aa,0xff55cc44ff55cc44,0xeeeecccc00000000,0x8822882288228822,0x22aa222222aa2222,0xff0affaaff00ff00,0xff0cffcc00000000,0x2222aaaaaaaa,0xf00cc000f00cc00,0xfdccddccfdccddcc,0xeeeecccceeeecccc,0xcc88cc00cc88cc,0xaaaaaa00aaaaaa00,0xff005500ff005500,0x5500550055005500,0xaaaa0a0aaaaa0a0a,0xfffff0f0fffff0f0,0xfccffcc0fccffcc,0xf02ff220f02ff22,0xf0000000f0000000,0xf0f02020f0f02020,0xcc44cc44cccccccc,0x4444cccccccccccc,0x22ff000022ff0000,0xf00af000f00af00,0xcc00cc88cc00cc88,0xf5005500ff00ff00,0xf00cc000f00cc,0xf3f30000f3f30000,0xccccfcfcccccfcfc,0xff000f00ff000f00,0x33ff00cc33ff00cc,0xf0f0fcfcf0f0fcfc,0xf000f0f0f000f0f0,0x4c4c4c4c4c4c4c4c,0xc0c0c0c0c0c0c0c,0xfafafafafafafafa,0xf0f0a0a0f0f0a0a0,0x7777000077770000,0xaaa0aaa0aaa0aaa,0xff33dd00ff33dd00,0xf0f00aa0f0f00aa,0xf5c45544ffccffcc,0xf3000000f30000,0xf0ccccc00000000,0x8a8a8a8a00000000,0xf0f2f0f2f0f2f0f2,0xcc22ee00cc22ee,0x22ee22ee22ee22ee,0x2200222222002222,0x3311000033110000,0xcccccceeccccccee,0xaaccee00aaccee,0x3300332233003322,0xf000faaaf000faaa,0x22aa00aa22aa00aa,0x222222aaaaaaaa,0xaa0aaaaaaa0aaaaa,0xff0fffff00000000,0x8a8a8a8a8a8a8a8a,0xeecccccceecccccc,0xbb33aa00bb33aa00,0xcceecccccceecccc,0xff22ff22ff00ff00,0xaa002200aa0022,0xccfcccfcccfcccfc,0x3f003f003f003f00,0xf0c00000f0c00000,0xff333300ff333300,0xaaa0aa00aaa0aa00,0x3300ff003300ff00,0xb0b0b0b0b0b0b0b0,0xa0a0a0a0a0a0a0a,0xfafa0000fafa,0x505000005050,0x50f050f050f050f0,0xaa0aaa0aaa0aaa0a,0x333b00aa333b00aa,0xfff2ff22fff2ff22,0xf2002200f20022,0xc0eccee0c0eccee,0xff0cff8cff0cff8c,0xa2002200a20022,0xff0cccccff0ccccc,0xdd22dd22dd22dd22,0xf0f0d0d0f0f0d0d0,0xeeeecccccccccccc,0xcc66cc66cc66cc66,0x44cc44cccccccccc,0x55444444ffcccccc,0xc0c8c8c0c0c8c8c,0xfff0ff50fff0ff50,0xcc33ff00cc33ff00,0xff0affaa00000000,0xcc33cccccc33cccc,0x2020202020202020,0xff00ffaaff00ff00,0xcc00ee00cc00ee00,0xff300000ff300000,0x33ff33cc33ff33cc,0xcc33cc00cc33cc00,0xffcc3300ffcc3300,0x5a5a5a5a5a5a5a5a,0xffff5050ffff5050,0x4444cccc4444cccc,0xffffc0c0ffffc0c0,0xaaaaeeeeaaaaeeee,0xff2f2222ff2f2222,0xff330022ff330022,0xfafafafaf0f05050,0xf080f080f000f000,0xaff88cc0aff88cc,0xfdccddccffccffcc,0x22cc22cc22cc22cc,0xcceecceecccccccc,0xf0f05050f0f0f0f0,0xff220022ff220022,0xffffff22ffffff22,0x2f22ff222f22ff22,0xffdddddd00000000,0xcc00cceecc00ccee,0xfaf00000faf0000,0xff0000aaff0000aa,0xcc00ccaacc00ccaa,0xffddccccffddcccc,0xcaeccee0caeccee,0xeeccee00eeccee,0xf3007300f3007300,0xffff22aaffff22aa,0x22a222a222a222a2,0xffffaa22ffffaa22,0x888888aa888888aa,0xffa2ff22ffa2ff22,0xcffcccc0cffcccc,0x3f33ff003f33ff00,0x3302332233023322,0xcccecceeccceccee,0xceceeeee00000000,0xceceeeeecccccccc,0xffff888800000000,0x88888800888888,0xff888888ff888888,0xff00ff22ff00ff22,0xcccceeeecccccccc,0xf222f222f222f222,0xbb330000bb330000,0x3333220033332200,0x44cccccc44cccccc,0xa000a000a000a0,0xdd00dd00ff00ff00,0xc0eac0eac0eac0ea,0xccee00aaccee00aa,0xcc00eeaacc00eeaa,0xccaaee00ccaaee,0xff3fff00ff3fff00,0x8800aaaa8800aaaa,0x88aaaa0088aaaa,0xfff0ccc0fff0ccc,0xff0fcc0cff0fcc0c,0xaa00aa22aa00aa22,0xaa88aa00aa88aa,0x2288228822882288,0xfcc0fcc0fcc0fcc,0x33cc330033cc3300,0xccff0000ccff00,0xff33ffccff33ffcc,0xaa22aa00aa22aa00,0xc0c0ccc0c0c0ccc,0xaa000000aa000000,0xfffcffccfffcffcc,0x3330330033303300,0xeeeeeeeeeeeeeeee,0x88cc88cc88cc88cc,0xffff4444ffff4444,0xeeeeaaaaeeeeaaaa,0x5050000050500000,0xafaf0000afaf0000,0xcccc8888cccc8888,0xccccc0c0ccccc0c0,0xa0a0aaaaa0a0aaaa,0xc0c0eaeac0c0eaea,0x888800008888,0xf0aafa00f0aafa,0xff55ff00ff55ff00,0xc000c000c000c0,0xcc000000cc,0xaa22aaaaaa22aaaa,0xc0cccc00c0cccc,0xffff00f0ffff00f0,0xffff3030ffff3030,0xfac8aa88f0c00000,0xfaf8aa88f0f00000,0x22ee00cc22ee00cc,0xf0a0f000f000f000,0x77447744ffccffcc,0xf2f22222f0f00000,0xfaf0aa00f0f00000,0xaff00000aff0000,0xf3c03300f3c03300,0xff0c0000ff0c0000,0xfff0cc00fff0cc00,0xf03ff000f03ff00,0x3f3fcccc3f3fcccc,0xcfccffcc00000000,0x88ff888888ff8888,0xdfdfdfdf00000000,0xaa22aa2200000000,0xff220000ff22,0xff00dd00ff00dd00,0xeecceecccccccccc,0xcccc4444cccccccc,0xff005500ff00ff00,0x22f222f222f222f2,0xdddddd00dddddd00,0xba30ba30ba30ba30,0x55cc55cc55cc55cc,0xff88ffaaff88ffaa,0xc8c0c8c0c8c0c8c,0xccee0000ccee0000,0xcccccc44cccccc44,0xf0f0f050f0f0f050,0xd0d0d0d0f0f0f0f0,0x30ba30ba30ba30ba,0xaa20aa20aa20aa20,0x8888aaaa00000000,0xf0fafaf00000000,0x77770000ffff0000,0xff550000ffff0000,0xaaaaaa00000000,0xffc00000ffc00000,0xcf000000cf0000,0xcc00ffcccc00ffcc,0xf0f00030f0f00030,0xcfffcccccfffcccc,0xffcfccccffcfcccc,0xfffcffcc00000000,0xf0f0f0c0f0f0f0c0,0xaabbaaaaaabbaaaa,0xf0f3f0f0f0f3f0f0,0x88aa888888aa8888,0x8a8aaaaa8a8aaaaa,0xff30ff00ff30ff00,0xcf00ff00cf00ff00,0xcfcfffff00000000,0xccc0ff00ccc0ff00,0xaffaaff00000000,0xf0ff0000f0ff0000,0xf0c0ccccf0c0cccc,0x8888000088880000,0xcc000000cc000000,0xc0f0c0f0c0f0c0f0,0xaa00aa88aa00aa88,0x3030000030300000,0xc0c0f0f0c0c0f0f0,0xf0f0fff0f0f0fff0,0xc8c8c8c8c8c8c8c8,0xfcfcfcfcfcfcfcfc,0xf000f050f000f050,0xf888f888f888f888,0xe4e4e4e4e4e4e4e4,0x4444f4f44444f4f4,0x5050d0d05050d0d0,0x7070707070707070,0xff00a000ff00a000,0x5f5f0a0a5f5f0a0a,0x5050fafa5050fafa,0xcccc8c8ccccc8c8c,0x3030f0f03030f0f0,0x5050f0f05050f0f0,0x5555aaaa5555aaaa,0xffff0c0cffff0c0c,0xaaaaf0f0aaaaf0f0,0xff00aa00ff00aa00,0xff0faa0aff0faa0a,0xc0c0ccccc0c0cccc,0xaaaaeaeaaaaaeaea,0x4040404040404040,0x8c8c8c8c8c8c8c8c,0xff00aa00ff00aa,0xafafaaaaafafaaaa,0x55ff00aa55ff00aa,0x44004400440044,0x55f5000055f50000,0xaaaaffaaaaaaffaa,0x5f005f005f005f00,0xff3300aaff3300aa,0xf3f30022f3f30022,0xfafccee0fafccee,0xffff0022ffff00aa,0xfa08aa88f0000000,0xffff88aaffff88aa,0xf0c00000ffccffcc,0xf08ff880f08ff88,0xff88888800000000,0xdd00ff22dd00ff22,0xcc00ff22cc00ff22,0xf0f0f020f0f0f020,0xf0f000d0f0f000d0,0xf2f00220f2f0022,0x22ff00cc22ff00cc,0xff332222ff332222,0xfff02220fff0222,0xff222200ff2222,0xf0002000f00020,0xf000f0d0f000f0d0,0xcc00ee22cc00ee22,0xf000f222f000f222,0xee00cc00cc00cc,0xff44ffccffccffcc,0x5544ffccffccffcc,0xaaee00cc00cc00cc,0xcc00ee00cc00cc,0xccaaee00cc00cc,0xff22ffeeff22ffee,0xff223322ff223322,0x2fff22222fff2222,0xff222f22ff222f22,0xcc44cceecc44ccee,0x3fbf00aa3fbf00aa,0xf0caf8c0f0caf8c,0xc000ea00c000ea,0xf0c0faeaf0c0faea,0x22002200aa00aa,0x22ee22ee00cc00cc,0x33bb00aa33330000,0xaa00aa00aa,0xa0a20022a0a20022,0x8822aa008822aa,0xa0a02222a0a02222,0xaa08aa8800000000,0x8aa88aa08aa88aa,0xaa0000aaaa0000aa,0xcfffcccc00000000,0xffcfcccc00000000,0xf50a55aaf50a55aa,0xff5d0000ff5d0000,0xff5dffdd00000000,0xaa08aaaaaa08aaaa,0xff0cffff00000000,0xa20022aaaaaaaa,0xa0affff00000000,0xf0affaa0f0affaa,0xfff3ff00fff3ff00,0xf080f080f080f080,0xf080f080f080f08,0x8800888888008888,0x7777770077777700,0xff20ff20ff20ff20,0xdf00df00df00df00,0xf2f02200f2f02200,0xf020f020f020f020,0xd000d000d000d0,0xdd000000dd000000,0xfdf0dd00fdf0dd00,0xee22cc00ee22cc00,0xffddff00ffddff00,0x222022202220222,0x2222ff222222ff22,0x2222002222220022,0x2222220022222200,0xddd0dd00ddd0dd00,0xe0ceecc0e0ceecc,0xddffccccddffcccc,0x8800aa008800aa00,0xae0ceeccae0ceecc,0x88aa88aa00000000,0xcc440000cc440000,0xccecccecccecccec,0xcc4ccc4ccc4ccc4c,0xfcdcfcdcfcdcfcdc,0x33aa330033aa3300,0xcccc0088cccc0088,0xf0f000a0f0f000a0,0x2a002a002a002a,0x2200aa002200aa,0x3322330033223300,0xffccffeeffccffee,0xaa00aaaa00000000,0xdddd0000ffff0000,0x55ff0000ffff0000,0x22aa000022aa,0xaa220000aa22,0x3300bbaa3300bbaa,0xff2aff2aff2aff2a,0x80aa80aa80aa80aa,0x8080aaaa8080aaaa,0x20aa20aa20aa20aa,0x2020aaaa2020aaaa,0x22aaaaaa22aaaaaa,0x22aaaa0022aaaa,0x88aaaaaa88aaaaaa,0x2200aaaa2200aaaa,0xff22ffaaff22ffaa,0x88aa00aa88aa00aa,0xaa22aa00aa22aa,0xceeeceeeceeeceee,0xa222a222a222a222,0xa000aaaaa000aaaa,0xa0aaaa00a0aaaa,0x2222a2a22222a2a2,0xaaa0aa00aaa0aa,0xcceeeeeecceeeeee,0x222222aa222222aa,0x2222aa222222aa22,0xeecceeeeeecceeee,0xffc00000ffc0,0xffffff30ffffff30,0xff300000ff30,0x33cc000033cc0000,0xcc330000cc330000,0xf0f0ccccf0f0cccc,0xc0ffcc00c0ffcc,0xfffcffccf0f00000,0xffffcc00ffffcc,0xcc0ccccccc0ccccc,0x7755000077550000,0x33f033f033f033f0,0xcc003300cc003300,0xf3330000f3330000,0xf0ff0000f0ff00,0xce00ee00ce00ee00,0xfd00dd00fd00dd00,0xcecceecccecceecc,0xaa08aa88aa08aa88,0xf5f50000f5f50000,0xcc00cc00000000,0xcccc0000cccc00,0xcc0000cccc0000cc,0x8800880088008800,0xff008800ff0088,0xff00ff88ff00ff88,0xeecc0000eecc0000,0x1133000011330000,0xaa000000aa00,0xeac0eac0eac0eac0,0xeeccaa00eeccaa00,0x8a008a008a008a,0xaa008800aa0088,0x5500ff005500ff00,0x22aa000022aa0000,0xaa220000aa220000,0x3f3f3f003f3f3f00,0xc0c0ffc0c0c0ffc0,0xdd550000dd550000,0xccffcc00ccffcc00,0x30003000300030,0xffcc00ccffcc00cc,0x55dd000055dd0000,0x3300333033003330,0xf2f2f2f2f2f2f2f2,0xf4f4f4f4f4f4f4f4,0xecececececececec,0x3232323232323232,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0xf8f8f8f8f8f8f8f8,0xe0e0e0e0e0e0e0e,0xee00ee00ee00ee00,0xee00ee00ee00ee,0xf0faf0faf0faf0fa,0xddccddccddccddcc,0xf5f0f5f0f5f0f5f0,0xfcf0fcf0fcf0fcf0,0xccc0c8c0ccc0c8c,0x5a5a00005a5a0000,0x5a5a00005a5a,0xafaf5050afaf5050,0x5050aaaa5050aaaa,0xaaaa5050aaaa5050,0xffff8080ffff8080,0xd8d8d8d8d8d8d8d8,0x8888f8f88888f8f8,0xf0f0b0b0f0f0b0b0,0xcccc8080cccc8080,0xff00a000ff00a0,0xececa0a0ececa0a0,0xa0a0ececa0a0ecec,0xdcdc5050dcdc5050,0x1010505010105050,0x5050dcdc5050dcdc,0x5050101050501010,0xeaeac0c0eaeac0c0,0xaeae0c0caeae0c0c,0x3f3f2a2a3f3f2a2a,0x3333aaaa3333aaaa,0xfff0aaa0fff0aaa,0xf0f0aaaaf0f0aaaa,0xd5d5c0c0d5d5c0c0,0x5d5d0c0c5d5d0c0c,0xea00ea00ea00ea00,0x5555404055554040,0xaaaa2a2aaaaa2a2a,0xffffa2a2ffffa2a2,0x5555040455550404,0xe0e0a0a0e0e0a0a0,0xd0d05050d0d05050,0xccccf0f0ccccf0f0,0xa0a0e0e0a0a0e0e0,0xf000fcccf000fccc,0xaeaeeeeeaeaeeeee,0xeeeeeaeaeeeeeaea,0xeeeeaeaeeeeeaeae,0xeaeaeeeeeaeaeeee,0x8080808080808080,0x444400004444,0xbbbb0000bbbb0000,0xa0a00000a0a0,0xfafa0000fafa0000,0xc4c4c4c4c4c4c4c4,0xffff0a0affff0a0a,0x8888cccc8888cccc,0xc0c00000c0c0,0xaeaeaeaeaeaeaeae,0xa2a2a2a2a2a2a2a2,0xaaaaa0a0aaaaa0a0,0x5555505055555050,0x80c0cccc80c0cccc,0xff0faaaaff0faaaa,0xc044c400c044c4,0x50f0000050f00000,0x5500ffaa5500ffaa,0x5f0f00005f0f0000,0xcc004400cc0044,0xc0000000c00000,0xff3f0000ff3f0000,0xaaeeaaaaaaeeaaaa,0xf0f0f030f0f0f030,0xc00cc000c00cc,0x44c444c444c444c4,0xffffaa0affffaa0a,0xa0f0a0a0a0f0a0a0,0xffaa0000ffaa0000,0x55000000550000,0xa0f0a0f0a0f0a0f0,0xaaff0000aaff0000,0xaafaaafaaafaaafa,0xffaaaaaaffaaaaaa,0x5555550055555500,0xffff4c4cffff4c4c,0xb3b30000b3b30000,0xf0c03300ffccffcc,0xa2aaaaa00222222,0xfafaaaaaf0f20022,0xfffcccc0fffcccc,0xa2aaaaa00220022,0xf0c00000ffcccccc,0xf08ff8800000000,0x50d050d0f0f0f0f0,0xffaaff22ff22ff22,0x5500ff22ff22ff22,0xff22ffaaff22ff22,0xff225500ff22ff22,0xddff0000ddff00,0xddff2200ddff22,0x22aa22aa22222222,0x7722ff22ff22ff22,0xaaaa222222222222,0xff227722ff22ff22,0x4444cceecceeccee,0x44eecceecceeccee,0xf05cc440f05cc44,0x44cc44eecccceeee,0xcc44ee44cccceeee,0xf0caf8c00000000,0x77007722ff00ffaa,0xdd00dd88ff00ffaa,0xf08ff880f00ff00,0x88aa88aa00220022,0xa08aa8800000000,0x50455440f0cffcc,0xa0a888800000000,0x55045544ff0cffcc,0xcfff3000cfff30,0xaaaa88aa00220022,0xccccccc0ccccccc,0x5f5dffdd00000000,0xa0a20022aaaaaaaa,0xff0cffccff00ff00,0xfffffcc0fffffcc,0xa2aaaaa0a2aaaaa,0xf3fffff00000000,0x5f5fdddd00000000,0xff0fffcc00000000,0xaaa88aa0aaa88aa,0xfffccff00000000,0xa0a02222aaaaaaaa,0x3f3fcccc00000000,0xd0cddcc0d0cddcc,0xffffddccffffddcc,0xceffccccceffcccc,0xfa00aa00f0000000,0xf0affaa0f00ff00,0xf0affaa00000000,0xf0fffcc0f0fffcc,0xf0f0ffccf0f0ffcc,0xf7550000f7550000,0xfafbaaaafafbaaaa,0xaa8888aaaa8888aa,0xf0c0c0f0f0c0c0f0,0xffccccff00000000,0xf080ff88f080ff88,0x22ff220022ff2200,0xff22dd00ff22dd00,0x88008800000000,0xff22cc00ff22cc00,0xf0d00000f0d00000,0xf0d00000f0d0000,0xdddd2222dddd2222,0xdd00ddccdd00ddcc,0xff22ff02ff22ff02,0xdd00ddd0dd00ddd0,0xeecccccc00000000,0xbf3faa00bf3faa00,0xaaccaacc00000000,0x3388338833883388,0x33bb330033bb3300,0xff5500aaff5500aa,0xffd50000ffd50000,0xff44cc44ff44cc44,0xeee0ccc0eee0ccc,0xff2aff00ff2aff00,0xf0c0d0c0f0c0d0c0,0xf0c0d0c0f0c0d0c,0xffccddcc00000000,0xff888888ff000000,0x88ff888800ff0000,0x2f2f00000f0f0000,0x88008800aa00aa,0xff222222ff000000,0x22ff222200ff0000,0xaf0f00000f0f0000,0xbb33aa0033330000,0xf0fa00aaf0f00000,0xeeaacc00cc00cc00,0xbbaa330033003300,0xaa000000aa00aa,0xffccddccffccffcc,0xcc88cc00cc00cc,0xcc00eeaacc00cc00,0xaa22222200000000,0xff30cc00ff30cc00,0xcc00ff30cc00ff30,0x30ff00cc30ff00cc,0xff33cf00ff33cf00,0xffff33ccffff33cc,0x33cc000033cc,0xf3f0c0c0f3f0c0c,0xf0c3f0c0f0c3f0c,0x33cccc0033cccc,0x3300ffccffcc,0xfcc00000fcc0000,0xf0330000f0330000,0xf000ffccf000ffcc,0x33c033c033c033c0,0xf3f0f0c0f3f0f0c,0xf0f3f0c0f0f3f0c0,0xf000ff00f000ff00,0xf3f0f000f3f0f00,0xa08aa880a08aa88,0xc000cc00c000cc,0xf0c0fcc0f0c0fcc,0x33ffcc0033ffcc,0xaa88aaaa00000000,0x220000aaaaaaaa,0xf0f0f0c0f0f00000,0xff00cc00ff0000,0xaa88aaaa0000aaaa,0xaa228800aa228800,0xff33ccccff33cccc,0xff0000ccff0000cc,0x33f0000033f00000,0x33f0330033f03300,0xf0c0ff00f0c0ff00,0xa0a88880a0a8888,0xfcf0ff00fcf0ff00,0xc00ff000c00ff00,0x33f3330033f33300,0xcff00000cff0000,0xf3f33300f3f33300,0xc0cffcc0c0cffcc,0xc0c000ccc0c000cc,0xc0c0cc00c0c0cc00,0xc0c00cc0c0c00cc,0xcccccc00000000,0xf0d0d0d0f0d0d0d0,0xffcfcfcf00000000,0xaaaa0000aaaa00,0xccffffccccffffcc,0x33330000333300,0xf0f00000f0f000,0xf00000f0f00000f0,0xaaff0000aaff00,0x33ff000033ff00,0x77ff000077ff0000,0xff880000ff880000,0x77000000770000,0xff770000ff770000,0x88ff000088ff0000,0xff88ff00ff88ff00,0xff008800ff008800,0xff007700ff007700,0xff77ff00ff77ff00,0x7744774477447744,0x8888ff888888ff88,0xddff0000ddff0000,0x22000000220000,0x2202220222022202,0x2222f2f22222f2f2,0x2222020222220202,0x44cc000044cc0000,0xcccc8800cccc8800,0xf0f0a000f0f0a000,0xcccceecccccceecc,0xaaccaaccaaccaacc,0x55ff44cc55ff44cc,0xaa00eeccaa00eecc,0xaa00faf0aa00faf0,0xaaf0fa00aaf0fa,0xaa000a00aa000a,0xee00cc00ee00cc,0xff44ffccff44ffcc,0x4c4ccccc4c4ccccc,0xffa0ff00ffa0ff00,0x5f00ff005f00ff00,0x5f5fffff00000000,0xddccffccddccffcc,0x2a2a00002a2a0000,0x8a8a00008a8a0000,0xeeaacc00eeaacc00,0xaa880000aa880000,0xaaee00ccaaee00cc,0x88aa000088aa0000,0xaaa00000aaa0000,0xaa0a0000aa0a0000,0xffccff44ffccff44,0x3030baba3030baba,0xffcc5544ffcc5544,0x22aa22aa00000000,0xd5d50000d5d50000,0xaa80aa80aa80aa80,0x3f0000003f0000,0xc0ff0000c0ff0000,0xff00c000ff00c0,0xc000ff00c000ff00,0xffc0c0c0ffc0c0c0,0xc0ffc0c0c0ffc0c0,0xff8aff8aff8aff8a,0x7575000075750000,0x30ff000030ff0000,0xff003000ff0030,0xffcfff00ffcfff00,0xff303030ff303030,0xcfcfcf00cfcfcf00,0x3030ff303030ff30,0x30ff303030ff3030,0xaaaa8800aaaa8800,0xf0f0c000f0f0c00,0x5577000055770000,0x3300ffcc3300ffcc,0xffcfffcf00000000,0xffccfffcffccfffc,0xffcc0f0cffcc0f0c,0xf0c00000f0c0000,0x3300330000000000,0x300030f0f0f0f0,0xffffffccffff0000,0x330000ffff0000,0xaaaa0088aaaa0088,0xf0f000c0f0f000c,0xf0f03000f0f03000,0xaaaa88aaaaaa88aa,0xffffccff00000000,0x300330003003300,0x3300f3f03300f3f0,0xaa88aa00aa88aa00,0xf0c0f000f0c0f000,0xf0c0f000f0c0f00,0x3333ff003333ff00,0xccccff00ccccff00,0xf000c000f000c0,0xf000f030f000f030,0xf030f000f030f000,0xc000f000c000f0,0xf333f000f333f000,0x333000003330000,0x33f300f033f300f0,0x3303000033030000,0x3333f0f03333f0f0,0xf5550000f5550000,0x3333300033333000,0xfff0f000fff0f00,0xeeceeeceeeceeece,0x33f3000033f30000,0x3333003033330030,0xfff00000fff00000,0xffccff0cffccff0c,0xaa00aaa0aa00aaa0,0xffcccfccffcccfcc,0x30303000303030,0x8888aa888888aa88,0xccfcccccccfccccc,0xa0a00000a0a00000,0xcc000000cc00,0x330000003300,0xfffff000fffff000]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x1818181818181818
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,0x80]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 0xfff s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 15 [0x8b17516a9e2cc8e114,0xd2111aaa63496c5aa8,0x48ef44ba4955469e58,0x915591caae3862c70c,0x52909]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
def s0_x_2:=toC16 s0_d_2
set_option maxHeartbeats 0 in
theorem s0_n_2:15=s0_d_2.length:=rfl
def s0_d_3:=s0s 12 [0x3c3a478c1e6463e10f,0xd0ff43c974790a8fb8,0x528f2131e79a3e]
set_option maxHeartbeats 0 in
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nl:=15) (nx:=s0_x_2) (s0h 12 0 [0x340d00d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide+kernel)
def s0_x_3:=toC16 s0_d_3
set_option maxHeartbeats 0 in
theorem s0_n_3:12=s0_d_3.length:=rfl
def s0_d_4:=s0s 1 [7]
set_option maxHeartbeats 0 in
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nl:=12) (nx:=s0_x_3) (s0h 6 0 [0]) s0_cfg s0_l_3 s0_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T:Nat:=0x380038003800380
def s1_R:List Nat:=[0,1,2,3]
def s1_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false):=mkSlice (w:=1) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[0x80,0x100,0x200]
def s1_QM:List Nat:=[1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 0x1fff 3 13 0x2000 0x4002001 0x7fffffffff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s1s:=Packed.states g_in4 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_5:=s1s 1 [15]
set_option maxHeartbeats 0 in
theorem s1_l_5:LevelN true s1_T 5 s1_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s1h 3 1 [0x33c1]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T:Nat:=0xacf4acf4acf4acf4
def s2_R:List Nat:=[0,1,2,3]
def s2_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0xcccccccccccccccc,5,[2,3,0],true):=mkSlice (w:=2) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0xcccccccccccccccc,5,[2,3,0],true)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[2,4,5,6,7,10,11,13,15],[0,1,3,8,9,12,14])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[4,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s2_QM:List Nat:=[1,2,8,0x100,0x200,0x1000,0x4000]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s2s:=Packed.states g_in4 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_5:=s2s 1 [15]
set_option maxHeartbeats 0 in
theorem s2_l_5:LevelN true s2_T 5 s2_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s2h 3 1 [0x13c1]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T:Nat:=0x8e8e8e8e8e8e8e8e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,7],[0,4,5,6])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,0x80]
def s3_QM:List Nat:=[1,16,32,64]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 0x1111 0xffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (_:Nat):Nat×Nat:=(65536,65536)
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 0 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0xa8aea8aea8aea8ae
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s4_B s3_B s3_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,7,11,13,15],[0,4,6,8,9,10,12,14])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,32,0x80,0x800,0x2000,0x8000]
def s4_QM:List Nat:=[1,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65541,5) else (65540,5)) else (65538,4)) else (65537,3)) else (0,2)) else (65544,1))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 15 [0xd1b1bf1711d1755b1b,0x8ece1d5611755f1755,0x9928eab28eab18d841,0x8189740dab48dab38d,3]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
def s4_x_3:=toC16 s4_d_3
set_option maxHeartbeats 0 in
theorem s4_n_3:15=s4_d_3.length:=rfl
def s4_d_4:=s4s 12 [0xc3a47c60f9918fc21f,0xf1e91f143e3823eb07,0x383e187c20f9e1]
set_option maxHeartbeats 0 in
theorem s4_l_4:LevelN true s4_T 4 s4_d_4:=levelStep_fast (nl:=15) (nx:=s4_x_3) (s4h 16 1 [0xf95ac84b]) s4_cfg s4_l_3 s4_n_3 rfl (by decide+kernel)
def s4_x_4:=toC16 s4_d_4
set_option maxHeartbeats 0 in
theorem s4_n_4:12=s4_d_4.length:=rfl
def s4_d_5:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nl:=12) (nx:=s4_x_4) (s4h 12 1 [0x2e82e8f4]) s4_cfg s4_l_4 s4_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T:Nat:=0xacacacacacacacac
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,32,0x80]
def s5_QM:List Nat:=[1,2,16,64]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 0x1111 0xffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (_:Nat):Nat×Nat:=(65536,65536)
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 0 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T:Nat:=0x2e2e2e2e2e2e2e2e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
def s6_Z:List SliceD:=[]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,32]
def s6_QM:List Nat:=[1,16,64,0x80]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 0x1111 0xffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (_:Nat):Nat×Nat:=(65536,65536)
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 0 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T:Nat:=0x38a038a038a038a
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s7_B s6_B s6_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,8,0x80,0x100,0x200]
def s7_QM:List Nat:=[1,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65541,1))
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 2 [0x1e68d8a1e]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 2 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
def s7_x_3:=toC16 s7_d_3
set_option maxHeartbeats 0 in
theorem s7_n_3:2=s7_d_3.length:=rfl
def s7_d_4:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nl:=2) (nx:=s7_x_3) (s7h 3 2 [0x122]) s7_cfg s7_l_3 s7_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T:Nat:=0x2aee2aee2aee2aee
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide+kernel)
def s8_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x800,0x2000]
def s8_QM:List Nat:=[1,16,0x100,0x400,0x1000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (_:Nat):Nat×Nat:=(65536,65536)
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 0 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:Nat:=0xacccf4d4acccf4d4
def s9_R:List Nat:=[0,1,2,3,4]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xff000000ff,4,[1,2,0],false):=mkSlice (w:=0) s9_B s3_B s3_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0xf0f00000f0f00000,3,[0,1,3],false):=mkSlice (w:=20) s9_B s5_B s5_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0x3030303030303030,3,[4,0,3],true):=mkSlice (w:=4) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_3:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f0,5,[4,3,1,0],true):=mkSlice (w:=4) s9_B s7_B s7_L (by decide+kernel)
theorem s9_s_4:SliceProp true s9_R s9_T (0xcc00cc00cc00cc00,5,[2,4,0],true):=mkSlice (w:=10) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_5:SliceProp true s9_R s9_T (0x5555555555555555,4,[1,2,3,4],false):=mkSlice (w:=0) s9_B s8_B s8_L (by decide+kernel)
theorem s9_s_6:SliceProp true s9_R s9_T (0x5500550055005500,3,[1,2,4],false):=mkSlice (w:=8) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_7:SliceProp true s9_R s9_T (0xff000000ff000000,3,[0,1,2],false):=mkSlice (w:=24) s9_B s5_B s5_L (by decide+kernel)
theorem s9_s_8:SliceProp true s9_R s9_T (0xcccccccccccccccc,6,[3,2,4,0],true):=mkSlice (w:=2) s9_B s1_B s1_L (by decide+kernel)
theorem s9_s_9:SliceProp true s9_R s9_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s9_B s2_B s2_L (by decide+kernel)
theorem s9_s_10:SliceProp true s9_R s9_T (0xff00ff00ff00ff,6,[1,2,4,0],false):=mkSlice (w:=0) s9_B s4_B s4_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xff000000ff,4,[1,2,0],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0x3030303030303030,3,[4,0,3],true),(0xf0f0f0f0f0f0f0f0,5,[4,3,1,0],true),(0xcc00cc00cc00cc00,5,[2,4,0],true),(0x5555555555555555,4,[1,2,3,4],false),(0x5500550055005500,3,[1,2,4],false),(0xff000000ff000000,3,[0,1,2],false),(0xcccccccccccccccc,6,[3,2,4,0],true),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xff00ff00ff00ff,6,[1,2,4,0],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
 · exact s9_s_3
 · exact s9_s_4
 · exact s9_s_5
 · exact s9_s_6
 · exact s9_s_7
 · exact s9_s_8
 · exact s9_s_9
 · exact s9_s_10
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(4,[(1,1,2)]),(4,[(0,0,2)]),(4,[(2,1,2)]),(4,[(2,0,1)]),(8,[(2,1,3)]),(3,[(2,0,3)]),(4,[(1,0,2)]),(9,[(3,0,2)]),(10,[]),(8,[(3,2,3)]),(10,[(2,1,3)]),(8,[(3,1,3)]),(4,[(1,0,1)]),(8,[(0,2,3)]),(10,[(0,1,3)]),(4,[(0,0,2),(1,3,1)]),(10,[(0,0,3)]),(8,[(1,1,3),(2,4,2)]),(10,[(2,0,3)]),(8,[(0,1,2)]),(8,[(0,1,3),(1,4,2)]),(9,[(0,2,3)]),(8,[(3,1,2)]),(8,[(0,1,3),(3,4,2)]),(8,[(2,1,3),(3,1,3)]),(10,[(1,1,3),(2,4,2)]),(10,[(0,0,1)]),(8,[(3,1,2),(1,4,3)]),(8,[(3,1,2),(3,4,3)]),(10,[(1,1,3)]),(10,[(0,1,3),(1,4,2)]),(8,[(1,2,3),(0,4,1)]),(8,[(1,1,3),(0,4,2)]),(8,[(3,2,3),(2,2,3)]),(8,[(0,2,3),(3,4,1)]),(8,[(2,1,2),(1,4,3)]),(8,[(2,1,2),(3,4,3)]),(10,[(3,1,3)])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[2,4,6,7,10,12,13,14,15,18,19,22,23,26,27,29,31],[0,1,3,5,8,9,11,16,17,20,21,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[4,16,64,0x80,0x400,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x80000000]
def s9_QM:List Nat:=[1,2,8,32,0x100,0x200,0x800,0x10000,0x20000,0x100000,0x200000,0x1000000,0x2000000,0x10000000,0x40000000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 47 47 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (64,11) else (62,11)) else (198,10)) else (bif bt v 9 then (181,10) else (162,10))) else (bif bt v 8 then (bif bt v 9 then (147,10) else (143,10)) else (bif bt v 9 then (132,10) else (131,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (126,10) else (124,10)) else (bif bt v 9 then (123,10) else (121,10))) else (bif bt v 8 then (bif bt v 9 then (120,10) else (73,10)) else (bif bt v 9 then (72,10) else (48,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (47,10) else (34,10)) else (bif bt v 9 then (33,10) else (25,10))) else (bif bt v 8 then (146,9) else (103,9))) else (bif bt v 7 then (bif bt v 8 then (84,9) else (71,9)) else (bif bt v 8 then (63,9) else (61,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (55,9) else (32,9)) else (bif bt v 8 then (29,9) else (28,9))) else (bif bt v 7 then (bif bt v 8 then (26,9) else (21,9)) else (23,8))) else (bif bt v 6 then (bif bt v 7 then (22,8) else (20,8)) else (bif bt v 7 then (18,8) else (16,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65543,7) else (19,7)) else (bif bt v 6 then (17,7) else (15,7))) else (bif bt v 5 then (bif bt v 6 then (14,7) else (13,7)) else (bif bt v 6 then (12,7) else (11,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (10,7) else (9,7)) else (65544,6)) else (bif bt v 5 then (65541,6) else (8,6))) else (bif bt v 4 then (bif bt v 5 then (7,6) else (6,6)) else (65542,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65540,5) else (65536,5)) else (bif bt v 4 then (5,5) else (4,5))) else (bif bt v 3 then (65539,4) else (65538,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65537,4) else (3,4)) else (2,3)) else (bif bt v 2 then (1,3) else (0,3))))
def s9s:=Packed.states g_in5 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [0x1c679ead661]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 47 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
def s9_x_3:=toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3:1=s9_d_3.length:=rfl
def s9_d_4:=s9s 18 [0x4a67a623e4e3d1e053,0x79e430e369e8c6d0f5,0xcab692c62447c9c1c6,0xd1fa346a29956f2594,0xaea2f573f44e571178,0x341ebf47269e862ce4,0x63687ae5312714b27,0x1271372734137e]
set_option maxHeartbeats 0 in
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nl:=1) (nx:=s9_x_3) (s9h 3 47 [0x67e2c3]) s9_cfg s9_l_3 s9_n_3 rfl (by decide+kernel)
def s9_x_4:=toC16 s9_d_4
set_option maxHeartbeats 0 in
theorem s9_n_4:18=s9_d_4.length:=rfl
abbrev s9L5:=LevelN true s9_T 5
theorem s9g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 4 47 47 18 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16 s9_t.perms s9_x_4 Wp hs=true):s9L5 Wp:=levelStep_fast (nl:=18) (nx:=s9_x_4) hs s9_cfg s9_l_4 s9_n_4 rfl h
def s9d5_0:=s9s 40 [0x46fcae7b3c0b6aee2f,0x399e88dd5e7d17869,0x4c96fd16d5ec7ed217,0x84f93c112d96da12d9,0x9e1c61d24f57d1d993,0xbd73d0749e847c3a4,0xa4dc1c7703a4dc7a77,0xa3f681d3c0e77047c3,0x8f90893c38c8449e7a,0xa3988ffa27871fa278,0x23e4f08db9e8f4d2e7,0xdbb8670e36970ce1c6,0xc6f09e1c613e4f0e33,0x1c38d5fc9e1c7689e1,0x9ed91c38d911c38da1,0xdc1c62f0e358123871,0x697047cce11b7047c]
set_option maxHeartbeats 0 in
theorem s9l5_0:s9L5 s9d5_0:=s9g5 (s9h 66 47 [0x3403dfeea2f28bc024,0x83feb7edf98bdc852b,0xad312056cdc15893,0x273ece9a1dd7758570,0x333cfa10e603]) (by decide+kernel)
def s9d5_1:=s9s 40 [0x323b11f6447b423e4f,0x2e1bae1ee978f747e5,0x7960c7e31370bc11af,0x84bdc2dac28fcca6e1,0x7c7e24f70bcd2e7039,0xf90a8d196df12f93cf,0xc97c9e13e4be4f1271,0x6c627d178a67d16c49,0x9a3714d99593c68fd1,0x3fa2f14d84f93fd195,0x2790bfa2d9f0fa2e89,0xf89849e7c23d32d261,0xc11a65be8dcf09849e,0xf04ffa346e08d79e8d,0xd7a39fa18b2f1effa2,0x2c48fd61c7ed2]
set_option maxHeartbeats 0 in
theorem s9l5_1:s9L5 s9d5_1:=s9g5 (s9h 48 52 [0x656a33cc157037d15e,0xb919bbdfcdcb00dd82,0x15979bdf06b2c2b90a,0xcf30]) (by decide+kernel)
def s9d5_2:=s9s 40 [0xc65bf42965e329f45e,0xb81cd6347eb163ff47,0x11a53a4f1ebf45e69e,0x8bc234f9c9e7cac8ae,0xc5e58f1f90bbe279f3,0xce7d2f89eb223f1897,0x3eb179f5f027be65c0,0xc7e11a29a4f1277c4f,0x90bbc27846aca93d64,0xad0c6b2e373ed32f2b,0x4699893cfbc6e3da11,0xe11a7e24f08d333270,0x19a278a684f93d6645,0xd13da7034633351f8d,0xd190996ed0d196c49c,0xd1c4278]
set_option maxHeartbeats 0 in
theorem s9l5_2:s9L5 s9d5_2:=s9g5 (s9h 73 60 [0xf22613002b82709006,0x63009006cf9c0467c,0xacc90832410c12449d,0x5f448024260f7e7cf5,0x33805]) (by decide+kernel)
def s9d5_3:=s9s 40 [0x427cbcb363f1a36457,0x9f09f2784f8c597862,0xf95ccc427c9eb3a3f2,0x418b2bb41892b8c4ac,0xf8fcc7c7e63f5a11fb,0xfd6945ed2d7039ad18,0xc09eb563f5a91fad38,0xeb5bc09ef049c9e297,0x2a12bad78fc204a84a,0xcae7ae3f0811372bb4,0x26fc09e084dc9ed04d,0x7884f69c2218d6c46e,0x73683d6576824e5712,0x1cda0f5f039b4127e0,0x6cc7e24ec8aed05df8,1]
set_option maxHeartbeats 0 in
theorem s9l5_3:s9L5 s9d5_3:=s9g5 (s9h 71 59 [0xc030a5ece2a60b5100,0x20806bc3e03fafcf30,0x91ffff9e47e3ff67ff,0x8ffe04922547d06008,0x695208c267e19f3]) (by decide+kernel)
def s9d5_4:=s9s 3 [0x2dc8fd6dc7eb6a3f]
set_option maxHeartbeats 0 in
theorem s9l5_4:s9L5 s9d5_4:=s9g5 (s9h 7 47 [0x1414428]) (by decide+kernel)
def s9_d_5:=((s9d5_0 ++ s9d5_1) ++ (s9d5_2 ++ (s9d5_3 ++ s9d5_4)))
theorem s9_l_5:s9L5 s9_d_5:=(LevelN_append (LevelN_append s9l5_0 s9l5_1) (LevelN_append s9l5_2 (LevelN_append s9l5_3 s9l5_4)))
def s9_x_5:=toC16 s9_d_5
set_option maxHeartbeats 0 in
theorem s9_n_5:163=s9_d_5.length:=by decide+kernel
abbrev s9L6:=LevelN true s9_T 6
theorem s9g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 5 47 47 163 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16 s9_t.perms s9_x_5 Wp hs=true):s9L6 Wp:=levelStep_fast (nl:=163) (nx:=s9_x_5) hs s9_cfg s9_l_5 s9_n_5 rfl h
def s9d6_0:=s9s 40 [0xcf647eb763f841d25d,0xd28fc696117e10df95,0xc845e844325f3371f8,0x1b08bf0bd17a17a2fd,0x845f6908af0827cbe1,0x25b1f9fa8fe1702f82,0xde8fcc9c7e64e1d25f,0x5eb81d25f5bf0e92fa,0x41d25ef41d25fb81d2,0xbe11a1d25f7c1d25ff,0x7495c27c3a4be1d268,0x7c3a7817c107497da0,0x6ee7a2f9088fee1089,0x9e1c770bfe87f73d1,0x1c77]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s9l6_0:s9L6 s9d6_0:=s9g6 (s9h 445 47 [0x9a72501535014625,0x404a114e5cba4025d1,0xb2a4bc02ab5120052a,0x8120af395250b84556,0xa6a23998c1176249ac,0x7019501833ce4a42,0x4ab555acfb91454fb4,0x2904556b2baa9b8797,0xa5a801dd94df0f00cd,0xa928900574dfe37fa8,0xa748016189072526fc,0x40517435c0330fd916,0x2b927a7fbf69090029,0x9825725defaa41df62,0x7863998c318fcfcfe,0x443067980bbe919805,0x4da0fa527572e4da7a,0x9c3e91755b172e9d3a,0xc7ca0fa94f22661152,0xe1f3ca9465a97604a,0x4a39452874587addbb,0x348a548483de9334a9,0x229d049ad84839294a,0xc054d653d3759458d6,0xcdb3249a6956a2413e,0x94f2abc1f9a90b27cc,0x566925aa9090743eb5,0x6aedf6f9aa65fd83ab,0xac958fd427e029a575,0x13e4fa4]) (by decide+kernel)
def s9d6_1:=s9s 40 [0x2fae08fc38c5e1c63f,0xb11f17dc11f27dc11f,0xdb85e08db85f215b85,0xc2fdc09f2fdc345e08,0xb857b910bef2e17ed5,0x9c0be0ae17ee322bb4,0x7e42a13e5f2157c5fb,0xbe2f25f1fae18bcf2c,0x2dae38fd7147f707e4,0x7ea5f09f25d2ffa25d,0xacbe7ee3f3f7f45ff4,0x97ca6c7e537e8bfe8c,0xf996fa2f9308ffd130,0x237d17df7a2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s9l6_1:s9L6 s9d6_1:=s9g6 (s9h 556 76 [0xa30b915be4e1237495,0x21dbedf590bdcc08e6,0xc39386b900538ae4a9,0x67679f281dbe4e016,0xe731165cd7a73ecc,0x79faa7f5eaa7f5af67,0x14feba911bbddfda85,0xbeba213eae7cf52a30,0x3f74101e7cf534377b,0x5a6bcd351c621df9f,0x5ae4891fa65f23fe10,0x8c523356aa3129d380,0x3cfba8203218029ca8,0x22315e15e5afab49d,0x8217a7cd2b59d0ebaf,0x2385c6193fd2f452ca,0xf913f2c5e5e90175c2,0x4fbee58853e6efb2f2,0xe592aac269911c4d36,0x35c12bc20ec1048244,0x92fc038e661cdc131c,0x37e35d612092ea28ba,0x10cd42005188eb27e,0xad980730188b2e085f,0xce9dcc45b5f220ae43,0xbf5ea73018b5faf895,0x9e6029dfcf377c4596,0xdbb7acfb9402cefbbf,0xcd25659202b5cfc014,0x400a54155aa7a7fbf6,0x58b9250926bd64f942,0xfb7d9bb5223e611ccc,0xda8f8ba801c80d34ed,0xba74e9b87b274e8b49,0x49e52712485253145c,0x907760835f06e4493a,0xf6d3f011ccc617226,0x92f672925c85f93a37,0x27463ac08ce9d20cf3,0x7b765ae47ed2012156,0]) (by decide+kernel)
def s9d6_2:=s9s 40 [0xd1a2f7a345f08df45e,0x9e8bf6bd17c27fd17f,0xe9915da7a2bfa885f7,0x1f9a1ffae05f05e8bf,0x8be11af89e7ca3f29d,0x27be64577c4265fb4f,0xc236d17c234d13df70,0x9797c236213c235e13,0x5708d685732f1f8469,0xa589e3da11a4f08d64,0x2b8469f695c85c7e11,0x29a3f14d345f08d3f9,0x84f9a278468fc2447e,0x6468aed0d15ed1a2f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s9l6_2:s9L6 s9d6_2:=s9g6 (s9h 587 72 [0x4a67e034c01ddb244e,0x1e9b0bf95800646b8c,0x30218037340ad64ea0,0x5397e03635a001bdb2,0xf5a1bfafc06b6af7ee,0x80fed01d9a1163bf01,0x41360102d6cfc0806,0xb7452ca90370f907f8,0x27593eddba4240c9fe,0x87cfec1e1ecdfb76f,0x4b269090269a2954b1,0x85680e0d1076082412,0xe603263e6b3fc100,0x420054d663c0600a72,0x65aab492ba00866d6a,0xed90746746056aa211,0x8868900866cd64010,0x1d5a04535390044b4,0x5ad50231a80116d098,0xa6008e684d36023,0x84c0021dacc114a9a6,0xadaf8122d0048357fe,0xcdfe6a17f91d52400e,0xa30251b220433a246e,0xa26008cfc05c6d6a54,0x1d9a04b35d82cb0255,0x727448598c02b31d80,0xebb025db30b80463b7,0x12ec8f8f0176a29d8,0x361889772280224024,0x7724e66300996c804c,0x45d813139009a6c21,0x265a24026db32bd0a3,0xad004e36b224cfc8c0,0xc030044804f3446013,0x1c8a0114d01c9b048,0x9fec296403b00966ca,0xc772012ed9224e8619,0x604c4e491273925d98,0xf1f9f9fbfc8598c117,0x14a42809f6efe956b1,0xc8ab56907577348480,0xbb9127430c294485,0x50225a2b23b76220c6,0xc0a068933e7027db3,0x40285b13905fd4f0cf,0x23b00119d08a58022d,0x731188a5214cff0180,0x2626032]) (by decide+kernel)
def s9d6_3:=s9s 40 [0xfae48ff81a2782344f,0x3e4265fb413e5f1a31,0xc9e13ec8ae13f109e1,0x8c48fc626d17c7b427,0x9fb45f18b1fda18b2f,0xd0c697d72c7e53e3f2,0xdae05f0568bed2d15e,0x8fcfa47eb9e3f5cd1f,0x9c09e7c63f14b1f994,0xf10be5423f2a1885f7,0xc42b84b8fc4dc7e26,0x1109e0a213da442b84,0x7029b4e0571ed6853e,0x9915da]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s9l6_3:s9L6 s9d6_3:=s9g6 (s9h 629 158 [0x46601922403b3a4480,0xff100118051b406242,0x39089298a76ec38790,0xce421165a90bec8048,0x680281a0321b81f467,0x3b64014cd0052b40a4,0x46a400a86819f38005,0x80156d02a9a054b40a,0xa56e7ce0070c05635,0x44bb003e7ce056a33c,0x3a1e40e1c088700533,0x99f387013e8029dacc,0x9c0ad6d6bb5e719f3c,0x47d45f63aa4239c0cf,0x25c0a96921972ecc70,0x240025c002b9a9e9e2,0x2d9ba9e028b9702bda,0x553653afea9090053,0xd92a055b6049302c1a,0x26c863998c11578162,0x4450168dac8059b40b,0xb06815ed94030679c9,0x3f63120012ca443480,0x8f1cde6fbfd8a5eaf6,0x8abfc446f37cc7904,0x7299848014a3add4f2,0xad40b66c014dbb711f,0x5bb64ac2036693a80,0xf8df8fa8473316118e,0xdf477ecc05c37aefa0,0x172d66acc7ca772045,0x900299e1d520102298,0xa31042bbf5502e9a13,0x6a818176d0120251d1,0x1200050174d91280bc,0xd0f208a12017ad0f59,0xda273fa1c7f6602f9b,0x70e0603539038702f,0x588a6060b59ab39f2a,0x1b530309b592bd42b2,0x514f463fc950311a06,0xc06c02f5aa30a5900,0x17ed019250274a428,0x8674018ad1d406136,0x3250186d8fff60097a,0x4c50188d9931fb1202,0xf57a91ff132548063b,0x11d6511d690b58884a,0x960192d80643630661,0xf0209fd99e0d984422,0x29b005a4679a51d9af,0x200cc6c78f00cb6c03,0x3fcc45d1c78fa86cc4,0x8048024077210ffb08,0x1060120804]) (by decide+kernel)
def s9d6_4:=s9s 19 [0xc3f283f1031fb2e057,0x8fd74c7eba23fe03fa,0x5f1271f893f02f998,0x7e2efc0be3d63f1ebe,0x663f3fb1f1fd8fc5dc,0x1f88fcccc7c6]
set_option maxHeartbeats 0 in
theorem s9l6_4:s9L6 s9d6_4:=s9g6 (s9h 339 205 [0xff3ce476763a738073,0x14602e452088118945,0xc45973598020a592,0x112531559d20089084,0x3088ec7ac2fc802242,0x53eb22cb9423242503,0xcaeb564af50ad73f04,0xcd2750900294759165,0x5790a4436834af55e4,0x5b099eb275bb23c701,0x77c7b0651f728fbc8b,0x80cc1165a8b072bf9e,0x15941866cc3615f052,0xa95c8242fe7ce55bd7,0x1770cdd4c06608b2e6,0x2d36afb9ca1d4a2ee5,0x6390a8e95791d72a4,0xee5677015dcd257abc,0x208eb22cb4623ac8ac,0x5188eb22b3b959dd3,0x53eb22cb95d022cc20,0x4fac8abee55f740204,0x7dcabeea5804341811,0x30801521a0c4475915,0x801521a0d5797418b,0x960251]) (by decide+kernel)
def s9_d_6:=((s9d6_0 ++ s9d6_1) ++ (s9d6_2 ++ (s9d6_3 ++ s9d6_4)))
theorem s9_l_6:s9L6 s9_d_6:=(LevelN_append (LevelN_append s9l6_0 s9l6_1) (LevelN_append s9l6_2 (LevelN_append s9l6_3 s9l6_4)))
def s9_x_6:=toC16 s9_d_6
set_option maxHeartbeats 0 in
theorem s9_n_6:179=s9_d_6.length:=by decide+kernel
def s9_d_7:=s9s 20 [0x8547f707e1d23f843f,0x8d1fbe1ffa1f92e8fc,0x4c7f687e13e3f343f0,0xd90dda0de20fde0fc8,0x161ff01f8f68fc10f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s9_l_7:LevelN true s9_T 7 s9_d_7:=levelStep_fast (nl:=179) (nx:=s9_x_6) (s9h 968 47 [0x5f904bc9932e45f74b,0xa5d5f7c44b0da6c2af,0xb9774bd025eaf00a6d,0x9793265c8bf7fa5f4a,0xd26c04bf7d06d36118,0x2ae5dd2f4095b6fa56,0x2f2fe6dbefb0feb2dd,0x7873756db152f2fefb,0xae5b98b0cb8fdfbf7d,0x1f6cdcdd5b014eabb,0xdb9b9b934f8bfdf7be,0x116bad9172e932f4cb,0x2dd27421972f086d9f,0xd7a162f22012e02dc0,0x3666fadc3ac52f5ab,0xa42dcd29f2dccc5e49,0x4f4f425ba5abd7eb14,0xd34c05748029b700b2,0xf4b272451a8b27c893,0xbb77ad18d20dbea78f,0x1c418e6db1cddbf43d,0x965235438fd3e9d3c3,0x9b9b6db6e1e1eddaab,0xe6e9f93f370f0f6e9d,0x3db87b76e6e6e0f0f,0xab08e90d2384e7c8e0,0xc023ebaa31d53fcfcf,0x238047388cfecfe011,0x2321b31c71bb775c60,0x8e812b919e60121f7f,0x76edb1d27001772700,0xd274cecf3e0eddd41c,0x3b775f84434afe34e9,0x48e48af941c2f3b760,0xb981d1a348e38df63f,0xeb5c71f1f5eafc00b0,0x7e4894c04234439210,0x3e024033cc47c9c385,0x48790d5908e9380ecf,0x861c3ef1b08e90d238,0xeb410a06dc70072477,0xd238047740087e0fc1,0xa23e971f4db61fa211,0xa2bfaf7f4a3e947f66,0x3095ba586d36130965,0xb374b74b74adcddd2f,0xd6e9625ba5abd76812,0x1681280b111c8bff4b,0xfa5707d2c0e1d23a54,0x2f4869058085631113,0x6778023ba0a5211df1,0x3469f5c90d901de364,0x7263190975ebf2097a,0x8259a188c87074b08,0x23bb808e93874bc225,0x6220d9b28fb5fe8ca5,0x4159890c06b80946c8,0xaea256e6d80474a559,0x6d06f47186cd9c6625,0xf3787db9b8c4a7c69c,0x91b317c0e1d2081ee6,0xcc6460702fa150cc44,0x4b2d7423a44d6620de,0x1c033cc7592bd5e904,0x2af015c02dcc906239,0x216bac331602dcc241,0x5b158a02d5d84410b0,0xc74838dd7f1bfa38c7,0xc727bbcb01d8e021be,0x33cc531b374191bde3,0x18ecc8861a0e49630,0xf3fac1018048721b18,0x6facdf580475ba36bc,0xc0414a42dcd260f796,0x111d64617730bba915,0x1062cc2005488c3]) s9_cfg s9_l_6 s9_n_6 rfl (by decide+kernel)
def s9_x_7:=toC16 s9_d_7
set_option maxHeartbeats 0 in
theorem s9_n_7:20=s9_d_7.length:=rfl
def s9_d_8:=s9s 1 [31]
set_option maxHeartbeats 0 in
theorem s9_l_8:LevelN true s9_T 8 s9_d_8:=levelStep_fast (nl:=20) (nx:=s9_x_7) (s9h 33 47 [0xe6dbae52d7e6db2cbe,0x7e297ab97c5f00978b,0x16b96bb6dd]) s9_cfg s9_l_7 s9_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T:Nat:=0x7a207a207a207a2
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xcccccccccccccccc,5,[0,2,3],false):=mkSlice (w:=2) s10_B s0_B s0_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xcccccccccccccccc,5,[0,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,32,0x80,0x100,0x200,0x400]
def s10_QM:List Nat:=[1,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_5:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s10h 3 1 [0x23c1]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T:Nat:=0x88ba88ba88ba88ba
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
def s11_Z:List SliceD:=[]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=fun _ h=>by cases h
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide+kernel)
def s11_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s11_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (_:Nat):Nat×Nat:=(65536,65536)
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 0 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x8fa08fa08fa08fa
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[2,8,16,32,64,0x80,0x800]
def s12_QM:List Nat:=[1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (_:Nat):Nat×Nat:=(65536,65536)
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 0 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0xaac0aac0aac0aac0
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s13_B s5_B s5_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[64,0x80,0x200,0x800,0x2000,0x8000]
def s13_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (_:Nat):Nat×Nat:=(65541,65541)
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 1 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:Nat:=0xaac0ff44aac0ff44
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,18,22),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xcc00cc00cc00cc,3,[0,4,2],true):=mkSlice (w:=2) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xc0c0c0c0c0c0c0c0,5,[3,4,0],true):=mkSlice (w:=6) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0x5555555555555555,4,[1,2,3,4],false):=mkSlice (w:=0) s14_B s12_B s12_L (by decide+kernel)
theorem s14_s_3:SliceProp true s14_R s14_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s14_B s13_B s13_L (by decide+kernel)
theorem s14_s_4:SliceProp true s14_R s14_T (0xf0f00000f0f00000,3,[0,1,3],false):=mkSlice (w:=20) s14_B s5_B s5_L (by decide+kernel)
theorem s14_s_5:SliceProp true s14_R s14_T (0xcccc0000cccc0000,3,[0,2,3],false):=mkSlice (w:=18) s14_B s5_B s5_L (by decide+kernel)
theorem s14_s_6:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f,4,[3,0,1,4],false):=mkSlice (w:=0) s14_B s11_B s11_L (by decide+kernel)
theorem s14_s_7:SliceProp true s14_R s14_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_8:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_9:SliceProp true s14_R s14_T (0xc0c0c0c0c0c0c0c,3,[4,0,3],true):=mkSlice (w:=2) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_10:SliceProp true s14_R s14_T (0xcccccccccccccccc,6,[4,2,3,0],true):=mkSlice (w:=2) s14_B s10_B s10_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xcc00cc00cc00cc,3,[0,4,2],true),(0xc0c0c0c0c0c0c0c0,5,[3,4,0],true),(0x5555555555555555,4,[1,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[3,0,1,4],false),(0x5050505050505050,3,[1,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xc0c0c0c0c0c0c0c,3,[4,0,3],true),(0xcccccccccccccccc,6,[4,2,3,0],true)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[(0,0,1)]),(8,[(3,2,3)]),(1,[(2,1,2)]),(1,[(1,0,1)]),(1,[(2,0,2)]),(9,[]),(10,[(1,2,3)]),(10,[(2,0,2)]),(1,[(3,0,2)]),(10,[(2,0,2),(1,4,3)]),(10,[(0,0,3)]),(10,[(2,0,3)]),(8,[(1,0,2)]),(10,[(2,0,2),(3,4,3)]),(8,[(3,0,3)]),(8,[(3,2,3),(1,4,0)]),(10,[(3,2,3)]),(8,[(1,0,2),(0,4,3)])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[2,6,8,9,10,11,12,13,14,15,22,23,25,27,29,31],[0,1,3,4,5,7,16,17,18,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[4,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s14_QM:List Nat:=[1,2,8,16,32,0x80,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 26 26 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (56,9) else (50,9)) else (bif bt v 8 then (45,9) else (42,9))) else (bif bt v 7 then (bif bt v 8 then (38,9) else (36,9)) else (bif bt v 8 then (34,9) else (32,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (30,9) else (28,9)) else (bif bt v 8 then (27,9) else (24,9))) else (bif bt v 7 then (63,8) else (59,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (57,8) else (53,8)) else (bif bt v 7 then (52,8) else (49,8))) else (bif bt v 6 then (bif bt v 7 then (43,8) else (41,8)) else (bif bt v 7 then (39,8) else (35,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (33,8) else (21,8)) else (bif bt v 7 then (20,8) else (18,8))) else (bif bt v 6 then (bif bt v 7 then (16,8) else (12,8)) else (31,7))) else (bif bt v 5 then (bif bt v 6 then (23,7) else (22,7)) else (bif bt v 6 then (19,7) else (17,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (15,7) else (14,7)) else (bif bt v 6 then (13,7) else (11,7))) else (bif bt v 5 then (bif bt v 6 then (10,7) else (9,7)) else (8,6))) else (bif bt v 4 then (bif bt v 5 then (7,6) else (5,6)) else (65544,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (65541,5)) else (bif bt v 4 then (65540,5) else (6,5))) else (bif bt v 3 then (65539,4) else (65538,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (4,4) else (3,4)) else (bif bt v 3 then (2,4) else (1,4))) else (bif bt v 2 then (65537,3) else (0,3))))
def s14s:=Packed.states g_in5 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 6 [0x575c56baa39047fa4a,0x1124a09314d24aec8e,0x126]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 26 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
def s14_x_3:=toC16 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3:6=s14_d_3.length:=rfl
abbrev s14L4:=LevelN true s14_T 4
theorem s14g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 3 26 26 6 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s14_PM s14_QM s14_C16 s14_K16 s14_t.perms s14_x_3 Wp hs=true):s14L4 Wp:=levelStep_fast (nl:=6) (nx:=s14_x_3) hs s14_cfg s14_l_3 s14_n_3 rfl h
def s14d4_0:=s14s 40 [0xc9611a29e4e0420259,0x1fe8f853d76c960853,0x9f352ee8f823412c35,0x27c51ab502258e0820,0x49a977c7608c94b208,0xe258a68f497023410f,0x5c316423410634849b,0x23d3ef1d84689c92c8,0x7612218b229ac8b2bc,0xccec315424cd12cce4,0x4960827c31a4ced914,0x84f92db04f92c27c4e,0xcbc65933d3ff2c84c,0x8b867a67e595e50c59,0xbd218b268218b8bce1,0xacb212618b227218b2,0x197]
set_option maxHeartbeats 0 in
theorem s14l4_0:s14L4 s14d4_0:=s14g4 (s14h 11 26 [0x16e48debb7fbe31cc]) (by decide+kernel)
def s14d4_1:=s14s 20 [0x1862e04c862cb60c59,0x25af6b22c844862e0e,0x23432ca00b225af7b2,0x4c96686390933432cb,0x4386c8b41262096a82,0x43865a04a0b2112c8b,0xb43862725a041125a0,0x4489c96870d7c4]
set_option maxHeartbeats 0 in
theorem s14l4_1:s14L4 s14d4_1:=s14g4 (s14h 7 31 [0xbe7ccbc92]) (by decide+kernel)
def s14_d_4:=(s14d4_0 ++ s14d4_1)
theorem s14_l_4:s14L4 s14_d_4:=(LevelN_append s14l4_0 s14l4_1)
def s14_x_4:=toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:60=s14_d_4.length:=by decide+kernel
abbrev s14L5:=LevelN true s14_T 5
theorem s14g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 4 26 26 60 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s14_PM s14_QM s14_C16 s14_K16 s14_t.perms s14_x_4 Wp hs=true):s14L5 Wp:=levelStep_fast (nl:=60) (nx:=s14_x_4) hs s14_cfg s14_l_4 s14_n_4 rfl h
def s14d5_0:=s14s 40 [0x1f8c78bc98c762023d,0xb611ab0bc29e2f14f,0x38213e5e1c17c5e04b,0x8b6382c8b638218ba,0x6a1fafa8fd7cc7e382,0xc8516c30a2e84f8a2f,0xfd7dc7664a3d0428b6,0xe9345e08d1e92f2fc8,0xc18ba38a3f043d25b1,0x34317413e2dbe645b7,0x8ec234112c235916c2,0xa3d3f91f846882790b,0x31a2e84a8fc2447629,0xc8d16c]
set_option maxHeartbeats 0 in
theorem s14l5_0:s14L5 s14d5_0:=s14g5 (s14h 134 26 [0x116998c4665a8ce088,0x21d7d04679caafe72a,0x786fbc10bb7d8bcad,0x50af04407cfdb5e77e,0x797e507f039143810b,0xa69f7e5e1610d3cdf9,0x4452f1fe53eecfe4fa,0x9d2a9cd47d26450f9f,0xbfbbbb914bd253aa66,0x426dbb701a57f052]) (by decide+kernel)
def s14d5_1:=s14s 40 [0x3ec8b613e18ba6763f,0xc9e0827c960827cb61,0x185e4ba13e209ea827,0x54ba18cf4b218ffcba,0x596418b218cfcba183,0x8b62031755062e820c,0x6c4e4764cac8b6bf6c,0x8498ec24d916cd1591,0x8b6d87621916d5322d,0x503d5fd1f82105b1c0,0x1f84c8ed7fc7e34e3b,0xbe8f45ec7c8063e403,0x3863f1c3105e1051d8,0x70c7c]
set_option maxHeartbeats 0 in
theorem s14l5_1:s14L5 s14d5_1:=s14g5 (s14h 160 50 [0xfddaf5d79813461fe3,0x5f76de237caf9d61fe,0x8d9bef8391ff030128,0xaf4f229de31121ff70,0xc036e0c14f8ca114fc,0xf65bb65cfdb6fcf2cb,0x4a51d4b1c972d2cbd0,0x37ad3667bc306d558b,0x95ab1f2b570abc529b,0x37d605965a82c9a223,0x662112c62255f7b653,0xe7845cf28884433088,0x339b59b9c87643]) (by decide+kernel)
def s14d5_2:=s14s 3 [0x4e4b61123e089105e,2]
set_option maxHeartbeats 0 in
theorem s14l5_2:s14L5 s14d5_2:=s14g5 (s14h 17 85 [0x6b37321d97711ace07,0xd26c37bb33]) (by decide+kernel)
def s14_d_5:=(s14d5_0 ++ (s14d5_1 ++ s14d5_2))
theorem s14_l_5:s14L5 s14_d_5:=(LevelN_append s14l5_0 (LevelN_append s14l5_1 s14l5_2))
def s14_x_5:=toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5:83=s14_d_5.length:=by decide+kernel
def s14_d_6:=s14s 15 [0x7a47e287e3823f583f,0x9f1f9a1f8468fdf0fc,0xf1c3f043b643b0c3d0,0x103f743f543]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s14_l_6:LevelN true s14_T 6 s14_d_6:=levelStep_fast (nl:=83) (nx:=s14_x_5) (s14h 421 26 [0x3544cf3229ce01255a,0x8a159c111524500302,0x56f2b6f2deaee4bb1c,0x519a9dd10ebcd46695,0x55dd8cc79c92fca13,0x8aa88cd221400abc00,0x85401ce4de695e0881,0x3926f4cd55ee6e6f1e,0x14e5538f2d4cd2f98f,0xa8cc23157a57a774e1,0xa8277114f44d39211,0x31d7569d2a9cd17d33,0x6a6a4f9fc78f5423e0,0x820d3a71a793ae4c7,0x6bc1fc3c54841084a1,0x820a9422952a6eb4b7,0xebf152194654128585,0x94b6a44fa5bbff6f19,0xeb4e8fcbdc5a941000,0x227d29d6ef647d7fad,0x1177334b38a0254d51,0xa588880b2c4454119a,0xc758330f720b46c882,0xaf43404d90eca719a8,0x89400c096f72c004dc,0x1154e44ee229e80114,0x4b2bee548f83a61560,0x67da4e8f80cc02acc7,0x18305643a4faacdf]) s14_cfg s14_l_5 s14_n_5 rfl (by decide+kernel)
def s14_x_6:=toC16 s14_d_6
set_option maxHeartbeats 0 in
theorem s14_n_6:15=s14_d_6.length:=rfl
def s14_d_7:=s14s 1 [31]
set_option maxHeartbeats 0 in
theorem s14_l_7:LevelN true s14_T 7 s14_d_7:=levelStep_fast (nl:=15) (nx:=s14_x_6) (s14h 19 26 [0x8a209451218c63312,0x18ea5]) s14_cfg s14_l_6 s14_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T:Nat:=0xacccacccacccaccc
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s15_B s5_B s5_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def s15_QM:List Nat:=[1,2,16,32,0x100,0x200,0x1000,0x4000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (_:Nat):Nat×Nat:=(65541,65541)
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s15h 1 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T:Nat:=0x2eee2eee2eee2eee
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s16_B s6_B s6_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s16_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (_:Nat):Nat×Nat:=(65541,65541)
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 1 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0x35f80cc035f80cc
def s17_R:List Nat:=[0,1,2,3,4]
def s17_E:List (Nat×Nat×Nat):=[(0,14,15),(1,0,2),(2,11,15),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x505050505050505,3,[4,1,3],false):=mkSlice (w:=0) s17_B s6_B s6_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0xc0c0c0c0c0c0c0c0,3,[4,3,0],true):=mkSlice (w:=6) s17_B s5_B s5_L (by decide+kernel)
theorem s17_s_2:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4],false):=mkSlice (w:=4) s17_B s7_B s7_L (by decide+kernel)
theorem s17_s_3:SliceProp true s17_R s17_T (0xaa00aa00aa00aa00,5,[1,2,4],false):=mkSlice (w:=9) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_4:SliceProp true s17_R s17_T (0x8888888888888888,3,[4,3,2],true):=mkSlice (w:=3) s17_B s5_B s5_L (by decide+kernel)
theorem s17_s_5:SliceProp true s17_R s17_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_6:SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,6,[1,3,2,4],false):=mkSlice (w:=1) s17_B s10_B s10_L (by decide+kernel)
theorem s17_s_7:SliceProp true s17_R s17_T (0xcccccccccccccccc,4,[4,3,0,2],true):=mkSlice (w:=2) s17_B s15_B s15_L (by decide+kernel)
theorem s17_s_8:SliceProp true s17_R s17_T (0xf000f000f000f0,3,[1,4,0],false):=mkSlice (w:=4) s17_B s6_B s6_L (by decide+kernel)
theorem s17_s_9:SliceProp true s17_R s17_T (0xff00ff00ff00ff,4,[1,4,0,2],false):=mkSlice (w:=0) s17_B s16_B s16_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x505050505050505,3,[4,1,3],false),(0xc0c0c0c0c0c0c0c0,3,[4,3,0],true),(0xf0f0f0f0f0f0f0f0,5,[1,0,3,4],false),(0xaa00aa00aa00aa00,5,[1,2,4],false),(0x8888888888888888,3,[4,3,2],true),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,3,2,4],false),(0xcccccccccccccccc,4,[4,3,0,2],true),(0xf000f000f000f0,3,[1,4,0],false),(0xff00ff00ff00ff,4,[1,4,0,2],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
 · exact s17_s_2
 · exact s17_s_3
 · exact s17_s_4
 · exact s17_s_5
 · exact s17_s_6
 · exact s17_s_7
 · exact s17_s_8
 · exact s17_s_9
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(6,[(2,0,3)]),(6,[(0,0,3)]),(5,[(1,1,3)]),(2,[(2,0,3)]),(5,[(2,1,3)]),(9,[]),(3,[(1,1,2)]),(3,[(2,0,1),(1,3,2)]),(3,[(2,0,1)])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[2,3,6,7,15,16,17,18,19,20,22,24,25],[0,1,4,5,8,9,10,11,12,13,14,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[4,8,64,0x80,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000]
def s17_QM:List Nat:=[1,2,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 18 18 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (28,7) else (13,7)) else (bif bt v 6 then (11,7) else (6,7))) else (bif bt v 5 then (65544,6) else (14,6))) else (bif bt v 4 then (bif bt v 5 then (12,6) else (10,6)) else (bif bt v 5 then (9,6) else (8,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (4,6) else (3,6)) else (65541,5)) else (bif bt v 4 then (65539,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (65540,4) else (65538,4)) else (bif bt v 3 then (5,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s17s:=Packed.states g_in5 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_4:=s17s 6 [0xa56603b84e601b84e,0x17370b035370b423e8,0x3447a]
set_option maxHeartbeats 0 in
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s17h 8 18 [0x240902b]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide+kernel)
def s17_x_4:=toC16 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4:6=s17_d_4.length:=rfl
def s17_d_5:=s17s 20 [0xb85eb880a56b84225e,0xeb814a5ab823e5e0e3,0x7e0ae16ae442f3cb85,0xe175e442e8d48fcd1c,0xef41b8548ec4847c49,0xd61ed61f85c8f48442,0x1771f]
set_option maxHeartbeats 0 in
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nl:=6) (nx:=s17_x_4) (s17h 60 18 [0x82ac701f02ad84bbc1,0x54dc1074c4c7d01620,0xb4854c0af4748308,0x19eeca856]) s17_cfg s17_l_4 s17_n_4 rfl (by decide+kernel)
def s17_x_5:=toC16 s17_d_5
set_option maxHeartbeats 0 in
theorem s17_n_5:20=s17_d_5.length:=rfl
def s17_d_6:=s17s 9 [0xef07e14a3fb43fb83e,0x7e087e407f107e487,28]
set_option maxHeartbeats 0 in
theorem s17_l_6:LevelN true s17_T 6 s17_d_6:=levelStep_fast (nl:=20) (nx:=s17_x_5) (s17h 185 18 [0xcb6b7814718c6ade48,0x29926894d6f4702ada,0x618c1f3204bd880a84,0x278224f9745eae2a95,0x3fbdeded21ffd319f3,0x8678eac6a8563bf7d2,0xafc1117ffb38e705bf,0xc31ff7eff7de7858c7,0x2c17b49719f33a897b,0x624218bc1cc858a890,0xe666618c9498931e66,0x6624131]) s17_cfg s17_l_5 s17_n_5 rfl (by decide+kernel)
def s17_x_6:=toC16 s17_d_6
set_option maxHeartbeats 0 in
theorem s17_n_6:9=s17_d_6.length:=rfl
def s17_d_7:=s17s 1 [31]
set_option maxHeartbeats 0 in
theorem s17_l_7:LevelN true s17_T 7 s17_d_7:=levelStep_fast (nl:=9) (nx:=s17_x_6) (s17h 21 18 [0xcdf7ece11cea7f029f,0x1b23876]) s17_cfg s17_l_6 s17_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T:Nat:=0x888088fa888088fa
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s18_B s4_B s4_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xcccccccccccccccc,6,[0,2,3,4],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,11,15,23,27,31],[0,2,8,9,10,12,13,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,16,32,64,0x80,0x800,0x8000,0x800000,0x8000000,0x80000000]
def s18_QM:List Nat:=[1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s18s:=Packed.states g_in5 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_6:=s18s 1 [31]
set_option maxHeartbeats 0 in
theorem s18_l_6:LevelN true s18_T 6 s18_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s18h 4 1 [0x37bc1]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T:Nat:=0x888fafa0888fafa
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,17,19),(2,0,4),(3,23,31),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s19_B s12_B s12_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,19,23,27],[0,2,8,10,16,17,18,20,21,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x8000000]
def s19_QM:List Nat:=[1,4,0x100,0x400,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 2 2 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (1,3)) else (0,2)) else (65537,1))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 2 [0x3046a43636]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 2 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
def s19_x_3:=toC16 s19_d_3
set_option maxHeartbeats 0 in
theorem s19_n_3:2=s19_d_3.length:=rfl
def s19_d_4:=s19s 5 [0x376837783d5837843d,28]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=2) (nx:=s19_x_3) (s19h 1 2 [7]) s19_cfg s19_l_3 s19_n_3 rfl (by decide+kernel)
def s19_x_4:=toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4:5=s19_d_4.length:=rfl
def s19_d_5:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_5:LevelN true s19_T 5 s19_d_5:=levelStep_fast (nl:=5) (nx:=s19_x_4) (s19h 12 2 [0x1992b2]) s19_cfg s19_l_4 s19_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T:Nat:=0x808a808a808a808a
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
def s20_Z:List SliceD:=[]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=fun _ h=>by cases h
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide+kernel)
def s20_PM:List Nat:=[2,8,0x80,0x8000]
def s20_QM:List Nat:=[1,4,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (_:Nat):Nat×Nat:=(65536,65536)
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 0 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T:Nat:=0x80808f8a80808f8a
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xaa00aa00aa00aa00,3,[4,2,1],true):=mkSlice (w:=9) s21_B s6_B s6_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s21_B s20_B s20_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s21_B s11_B s11_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xaa00aa00aa00aa00,3,[4,2,1],true),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,7,8,9,10,11,15,23,31],[0,2,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,0x80,0x100,0x200,0x400,0x800,0x8000,0x800000,0x80000000]
def s21_QM:List Nat:=[1,4,16,32,64,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 3 3 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (bif bt v 2 then (65540,3) else (65537,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s21s:=Packed.states g_in5 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 1 [0x1edb449]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 3 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
def s21_x_3:=toC16 s21_d_3
set_option maxHeartbeats 0 in
theorem s21_n_3:1=s21_d_3.length:=rfl
def s21_d_4:=s21s 3 [0x585e3da2fb43d]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=1) (nx:=s21_x_3) (s21h 2 3 [25]) s21_cfg s21_l_3 s21_n_3 rfl (by decide+kernel)
def s21_x_4:=toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4:3=s21_d_4.length:=rfl
def s21_d_5:=s21s 1 [31]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=3) (nx:=s21_x_4) (s21h 9 3 [0x23c0b34]) s21_cfg s21_l_4 s21_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T:Nat:=0x80ee80ee80ee80ee
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s22_B s3_B s3_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,4,8,32,64,0x80,0x8000]
def s22_QM:List Nat:=[1,16,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s22h 2 1 [65]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def stop_T:Nat:=0xfa3b88aaf0330022
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,24,28),(3,1,9),(4,0,16),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,5,[1,2,5,3],true):=mkSlice (w:=17) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x8888000088880000,3,[3,5,2],false):=mkSlice (w:=19) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x303030303030303,5,[0,4,5,3],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x303030300000000,4,[0,4,3],false):=mkSlice (w:=32) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xa0a00000a0a0,3,[3,1,5],true):=mkSlice (w:=5) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0x5555000000000000,3,[1,3,2],true):=mkSlice (w:=48) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[3,0,5,2],false):=mkSlice (w:=18) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xf0f00000f0f,4,[0,5,1,3],false):=mkSlice (w:=0) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xffff000000000000,5,[1,2,0,3],true):=mkSlice (w:=48) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xcccc000000000000,3,[3,0,2],false):=mkSlice (w:=50) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x8080808080808080,3,[3,5,4],false):=mkSlice (w:=7) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xff00ff00ff00ff,6,[0,5,4,2,1],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xa0a0a0a000000000,5,[1,4,3],true):=mkSlice (w:=37) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xf0f0f0f00000000,6,[0,4,1,3],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,6,[1,5,4,3],true):=mkSlice (w:=5) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[3,0,5,4],false):=mkSlice (w:=6) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xa0a00000a0a,3,[3,1,5],true):=mkSlice (w:=1) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xf000f000f000f0,4,[0,5,4,1],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xc0c0c0c000000000,3,[3,0,4],false):=mkSlice (w:=38) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0x55550000,3,[1,3,2],true):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[2,1,4,5,3],true):=mkSlice (w:=1) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xffffffff,6,[4,2,3,0,1],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xf000f000000000,3,[0,4,1],false):=mkSlice (w:=36) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xcccccccc00000000,4,[3,0,2,4],false):=mkSlice (w:=34) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,8,[3,0,5,4,1],false):=mkSlice (w:=4) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[0,5,4,1,3],false):=mkSlice (w:=0) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0x55555555,4,[4,2,3,1],false):=mkSlice (w:=0) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xaaaa0000,3,[1,3,2],true):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[2,1,4,3],true):=mkSlice (w:=33) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xffffffff00000000,9,[3,0,4,2,1],false):=mkSlice (w:=32) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xf0f0f0f0,4,[4,3,0,1],false):=mkSlice (w:=4) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xa0a0a0a0,3,[1,3,4],true):=mkSlice (w:=5) stop_B s6_B s6_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xaaaa0000aaaa0000,5,[1,2,5,3],true),(0x8888000088880000,3,[3,5,2],false),(0x303030303030303,5,[0,4,5,3],false),(0x303030300000000,4,[0,4,3],false),(0xa0a00000a0a0,3,[3,1,5],true),(0x5555000000000000,3,[1,3,2],true),(0xcccc0000cccc0000,4,[3,0,5,2],false),(0xf0f00000f0f,4,[0,5,1,3],false),(0xffff000000000000,5,[1,2,0,3],true),(0xcccc000000000000,3,[3,0,2],false),(0x8080808080808080,3,[3,5,4],false),(0xff00ff00ff00ff,6,[0,5,4,2,1],false),(0xa0a0a0a000000000,5,[1,4,3],true),(0xf0f0f0f00000000,6,[0,4,1,3],false),(0xa0a0a0a0a0a0a0a0,6,[1,5,4,3],true),(0xc0c0c0c0c0c0c0c0,4,[3,0,5,4],false),(0xa0a00000a0a,3,[3,1,5],true),(0xf000f000f000f0,4,[0,5,4,1],false),(0xc0c0c0c000000000,3,[3,0,4],false),(0x55550000,3,[1,3,2],true),(0xaaaaaaaaaaaaaaaa,8,[2,1,4,5,3],true),(0xffffffff,6,[4,2,3,0,1],false),(0xf000f000000000,3,[0,4,1],false),(0xcccccccc00000000,4,[3,0,2,4],false),(0xf0f0f0f0f0f0f0f0,8,[3,0,5,4,1],false),(0xf0f0f0f0f0f0f0f,7,[0,5,4,1,3],false),(0x55555555,4,[4,2,3,1],false),(0xaaaa0000,3,[1,3,2],true),(0xaaaaaaaa00000000,6,[2,1,4,3],true),(0xffffffff00000000,9,[3,0,4,2,1],false),(0xf0f0f0f0,4,[4,3,0,1],false),(0xa0a0a0a0,3,[1,3,4],true)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(0,[(2,0,3)]),(17,[]),(18,[]),(19,[]),(12,[(1,0,2)]),(13,[(2,0,3)]),(20,[(2,1,4)]),(14,[(2,0,3)]),(20,[(1,1,4)]),(21,[]),(22,[]),(20,[(2,2,4)]),(11,[(0,0,1)]),(20,[(0,1,4)]),(20,[(3,1,2)]),(23,[]),(20,[(0,2,4)]),(20,[(0,1,2)]),(11,[(0,2,3)]),(24,[(1,0,3)]),(20,[(3,1,4)]),(20,[(0,0,2)]),(25,[(1,2,4)]),(26,[]),(14,[(0,0,3)]),(13,[(2,1,3)]),(25,[(0,0,4)]),(12,[(2,1,2)]),(12,[(3,0,1)]),(24,[(1,0,4)]),(27,[]),(20,[]),(20,[(3,1,2),(1,5,4)]),(14,[(3,2,3)]),(12,[(3,0,2)]),(14,[(1,2,3)]),(24,[(2,3,4)]),(20,[(0,2,4),(3,5,1)]),(12,[(2,0,2)]),(20,[(3,1,2),(0,0,2)]),(20,[(1,1,4),(0,5,3)]),(24,[(3,0,3)]),(13,[(0,1,3)]),(28,[(2,1,3)]),(29,[(0,0,2),(1,5,4)]),(25,[(3,2,4)]),(24,[(1,3,4)]),(24,[(2,0,3)]),(12,[(0,1,2)]),(20,[(0,2,4),(1,5,1)]),(11,[(0,1,4)]),(24,[(0,0,3),(1,5,4)]),(24,[(1,0,4),(0,5,2)]),(24,[(2,0,4)]),(8,[(2,0,3)]),(13,[(2,0,1)]),(12,[(2,0,1)]),(28,[(3,1,3)]),(24,[(0,0,3)]),(24,[]),(14,[(2,0,2)]),(12,[(0,0,1)]),(13,[(2,0,3),(1,4,1)]),(12,[(1,1,2)]),(12,[(3,1,2)]),(12,[(1,0,1)]),(28,[(0,1,3)]),(29,[(1,0,4),(3,0,2)]),(24,[(2,3,4),(1,5,0)]),(11,[(0,2,3),(3,5,0)]),(24,[(0,3,4)]),(20,[(2,2,4),(3,5,1)]),(24,[(3,0,4)]),(29,[(0,2,3),(2,2,4)]),(24,[(3,3,4),(1,5,0)]),(20,[(3,1,2),(3,5,4)]),(28,[(2,2,3)]),(13,[(1,0,3)]),(12,[(0,0,2)]),(24,[(0,0,4)]),(24,[(3,3,4)]),(13,[(1,1,3)]),(29,[(3,0,2),(2,5,4)]),(24,[(1,3,4),(0,5,2)]),(29,[(0,0,2),(3,5,4)]),(21,[(1,2,4)]),(14,[(2,0,2),(1,4,3)]),(24,[(1,3,4),(2,5,0)]),(29,[(0,3,2),(0,0,2),(1,4,6)]),(29,[(1,4,0),(0,3,2),(3,6,5)]),(11,[(0,3,4)]),(24,[(0,0,3),(3,5,4)]),(21,[(3,2,4)]),(20,[(1,1,4),(0,5,0)]),(29,[(2,2,4),(1,5,0)]),(20,[(2,1,4),(3,1,4)]),(29,[(0,0,2),(1,0,4)]),(28,[(3,1,2)]),(20,[(1,1,4),(0,5,2)]),(20,[(0,0,2),(3,5,4)]),(29,[(1,0,4)]),(24,[(3,0,3),(1,0,4)]),(29,[(0,2,3),(1,0,4)]),(28,[(0,2,3)]),(29,[(3,2,4),(1,5,0)]),(20,[(2,1,4),(0,0,2)]),(28,[(1,2,3)]),(29,[(3,0,2),(2,0,4)]),(20,[(1,1,4),(0,1,4)]),(24,[(0,0,3),(1,0,4)]),(28,[(0,1,2)]),(29,[(3,2,4),(3,5,0)]),(11,[(0,2,3),(3,5,1)]),(13,[(0,0,3)]),(12,[(2,0,1),(1,3,2)]),(30,[]),(29,[(0,0,2),(3,5,1)]),(20,[(0,0,2),(0,2,4)]),(29,[(2,0,4),(3,5,1)]),(29,[(3,0,2),(3,5,1)]),(24,[(1,0,4),(2,5,3)]),(29,[(0,2,3),(3,0,2)]),(29,[(0,2,3),(0,0,2)]),(20,[(0,0,2),(1,5,4)]),(29,[(0,2,3),(1,2,4)]),(29,[(1,2,4),(2,5,0)]),(29,[(1,2,4),(3,0,4)]),(20,[(0,0,2),(3,5,3)]),(20,[(3,1,2),(3,5,4),(0,0,2)]),(28,[(3,2,3)]),(29,[(3,0,2),(1,5,4)]),(24,[(2,1,3)]),(29,[(1,4,0),(1,4,2),(0,3,2)]),(29,[(2,2,4),(3,5,0)]),(29,[(3,0,1),(2,5,4)]),(29,[(2,2,4),(3,5,1)]),(29,[(0,2,3),(2,0,4)]),(29,[(1,0,4),(0,5,3)]),(29,[(1,0,4),(0,5,2)]),(29,[(2,1,4),(1,5,0)]),(29,[(0,0,2),(1,4,5),(0,3,6)]),(29,[(1,0,4),(1,2,4)]),(24,[(3,0,3),(2,0,4)]),(20,[(0,1,4),(0,0,2)]),(0,[(1,1,2)]),(29,[(0,2,3)]),(29,[(1,0,4),(0,5,1)]),(24,[(2,1,3),(0,5,2)]),(28,[(0,2,3),(3,4,1)]),(29,[(1,4,0),(3,5,2),(3,6,1)]),(29,[(0,2,3),(3,0,1)]),(29,[(2,0,4)]),(29,[(0,0,2)]),(29,[(2,0,2)]),(29,[(1,2,4)]),(29,[(3,0,2)]),(29,[(2,0,2),(1,5,4)]),(29,[(3,0,1),(1,5,4)]),(29,[(1,0,4),(3,2,4)]),(29,[(1,0,2)]),(29,[(2,2,4)]),(24,[(3,3,4),(3,5,0)]),(31,[]),(29,[(3,0,1)]),(29,[(2,0,4),(3,5,2)]),(29,[(0,0,1),(1,5,4)]),(29,[(3,0,2),(3,0,1)]),(29,[(0,0,2),(3,0,1)]),(24,[(0,3,4),(1,5,0)]),(29,[(1,0,2),(2,5,4)]),(29,[(2,1,4)]),(29,[(1,0,4),(2,5,3)]),(29,[(2,2,3),(1,0,4)]),(24,[(3,0,3),(3,5,4)]),(29,[(3,0,4)]),(29,[(2,0,2),(3,5,1)]),(13,[(3,1,3)]),(29,[(3,0,4),(3,5,2)]),(29,[(2,1,2),(1,5,0)]),(29,[(2,1,2)]),(29,[(1,0,4),(2,1,4)]),(29,[(0,2,3),(2,1,4)]),(29,[(0,0,2),(3,0,2)]),(29,[(3,0,2),(0,0,1)]),(29,[(1,0,4),(2,0,4)]),(29,[(3,4,2),(1,5,0),(0,3,2)]),(28,[(0,2,3),(1,4,1)]),(29,[(3,0,1),(3,5,2)]),(29,[(2,1,4),(3,5,0)]),(29,[(0,2,4),(3,5,1)]),(29,[(0,0,4),(3,5,1)]),(29,[(0,2,4),(1,5,0)]),(29,[(2,2,3),(3,0,4)]),(29,[(0,2,3),(0,0,1)]),(24,[(1,0,3),(0,5,4)]),(29,[(0,0,4),(3,5,2)]),(29,[(2,2,3),(3,0,2)]),(29,[(3,0,4),(3,5,1)]),(24,[(1,0,4),(3,3,4)]),(29,[(2,2,3),(0,0,2)]),(29,[]),(28,[(1,1,2)]),(24,[(3,0,4),(1,3,4)]),(29,[(3,2,4),(3,5,1)]),(29,[(0,2,3),(0,1,2)]),(29,[(1,2,4),(0,5,0)]),(13,[(3,0,3)]),(29,[(0,2,4)]),(29,[(0,0,4)]),(29,[(3,2,4)]),(29,[(0,0,1)]),(29,[(3,0,4),(2,1,4)]),(29,[(0,1,2)]),(29,[(1,0,4),(0,1,4)]),(29,[(2,2,3),(0,2,4)]),(20,[(0,1,4),(2,1,4)]),(13,[(0,1,3),(1,4,2)]),(29,[(0,2,4),(3,5,0)]),(29,[(2,2,3),(2,2,4)]),(29,[(2,2,3),(0,0,4)]),(29,[(0,4,0),(1,4,0),(3,5,6)]),(29,[(3,0,2),(3,5,4)]),(29,[(2,1,2),(1,5,4)]),(29,[(2,2,3),(2,0,4)]),(29,[(3,0,1),(0,0,1)]),(12,[(0,1,2),(3,3,0)]),(24,[(2,4,0),(1,4,3),(0,6,2)]),(29,[(0,0,4),(1,0,4)]),(12,[(0,1,2),(1,3,0)]),(24,[(2,3,4),(3,5,0)]),(29,[(0,1,4)]),(29,[(0,1,2),(2,5,4)]),(29,[(2,1,4),(2,5,0),(3,6,2)]),(29,[(0,0,2),(1,4,5),(3,3,6),(3,7,2)]),(29,[(0,0,1),(2,5,4)]),(29,[(3,0,2),(0,5,4)]),(29,[(2,0,2),(3,0,2),(1,5,6)]),(29,[(0,0,2),(1,0,2)]),(29,[(2,1,0),(3,5,2),(0,3,2)]),(29,[(3,3,2),(0,0,2),(1,4,6)]),(29,[(0,1,4),(3,5,0)]),(24,[(2,0,3),(3,5,4)]),(29,[(0,0,2),(1,0,2),(3,5,6)]),(29,[(0,0,2),(1,4,5),(3,3,6)]),(29,[(3,0,2),(0,5,1)]),(29,[(0,1,4),(1,5,0)]),(29,[(1,4,0),(3,3,2),(3,6,5)]),(29,[(2,2,3)]),(24,[(2,0,4),(1,5,3)]),(29,[(3,4,2),(3,5,0),(0,3,2)]),(29,[(1,0,2),(3,0,4)]),(20,[(0,1,4),(1,1,4),(3,5,6)]),(29,[(3,0,2),(3,0,4)]),(20,[(0,0,2),(3,5,1)]),(28,[(2,1,3),(3,1,3)]),(12,[(1,0,2),(2,3,1)]),(29,[(3,0,1),(0,5,2)]),(29,[(2,0,4),(0,0,2)]),(20,[(0,0,2),(2,4,5),(3,5,3)]),(29,[(1,4,0),(3,0,2),(3,6,4)]),(29,[(1,4,0),(2,4,2),(3,6,0)]),(29,[(2,1,2),(3,5,0),(1,4,6)]),(29,[(0,0,2),(2,5,4)]),(29,[(3,3,2),(0,0,2),(2,4,6)]),(29,[(2,0,2),(3,0,2)]),(29,[(1,0,4),(3,0,1)]),(24,[(2,1,3),(2,0,3)]),(29,[(1,0,4),(0,0,1)]),(29,[(3,0,4),(2,1,2)]),(29,[(3,0,4),(3,0,1)]),(29,[(2,1,2),(3,5,0)]),(29,[(1,4,0),(0,0,2),(3,6,5)]),(29,[(0,0,2),(3,0,4)]),(14,[(2,0,2),(3,4,3)]),(29,[(0,0,2),(1,4,5),(2,4,5)]),(29,[(3,0,4),(0,1,2)]),(29,[(3,4,0),(3,0,2),(1,6,5)]),(29,[(3,0,4),(2,0,2)]),(29,[(0,0,2),(1,4,5),(0,1,6)]),(29,[(3,0,4),(0,0,1)]),(29,[(1,0,4),(0,1,2)]),(24,[(2,1,3),(2,5,0)]),(29,[(1,4,0),(0,0,2),(3,0,2)]),(29,[(0,0,2),(2,1,4)]),(29,[(2,1,4),(3,4,2),(0,3,2)]),(29,[(3,0,2),(2,1,4)]),(29,[(3,0,1),(3,5,4)]),(28,[(2,1,2),(3,4,3)]),(29,[(3,0,4),(2,0,4)]),(29,[(0,0,4),(2,1,2)]),(29,[(0,2,4),(3,0,1)]),(29,[(2,2,4),(3,0,1)]),(24,[(2,1,3),(1,3,4)]),(24,[(2,2,3),(1,3,4)]),(20,[(0,0,2),(2,1,5),(1,6,4)]),(29,[(3,0,2),(0,1,4)]),(29,[(0,0,4),(0,1,2)]),(29,[(0,2,4),(0,0,1)]),(29,[(2,1,4),(2,2,4)]),(24,[(2,1,3),(1,0,4)]),(29,[(0,0,4),(3,0,2)]),(29,[(2,2,4),(0,0,1)]),(29,[(0,0,4),(1,0,2)]),(29,[(2,1,4),(0,2,4)]),(29,[(0,0,4),(3,0,1)]),(29,[(0,1,0),(0,5,2),(1,6,4)]),(29,[(0,0,2),(0,1,4)]),(24,[(2,2,3),(2,0,3)]),(29,[(2,0,4),(3,0,1)]),(24,[(2,2,3)]),(29,[(2,1,0),(0,0,2),(1,4,6)]),(28,[(3,1,2),(1,4,3)]),(29,[(1,4,0),(0,0,2),(2,4,6)]),(29,[(0,0,1),(3,5,4)]),(28,[(1,1,3),(2,4,2)]),(24,[(0,0,4),(1,0,3)]),(29,[(2,0,4),(0,1,2)]),(29,[(0,0,2),(1,4,5),(3,5,2)]),(24,[(2,1,3),(2,0,4)]),(24,[(2,2,3),(1,0,4)]),(29,[(2,1,4),(0,0,2),(1,5,6)]),(24,[(1,4,0),(0,0,3),(3,6,5)]),(29,[(0,0,2),(2,2,4)]),(24,[(2,1,3),(0,5,0)]),(29,[(2,4,0),(3,5,2),(1,0,2)]),(29,[(2,4,0),(0,0,2),(1,4,6)]),(29,[(2,1,0),(3,4,2),(0,3,2)]),(24,[(2,1,3),(2,5,4)]),(20,[(0,0,2),(2,1,5),(3,6,4)]),(29,[(0,1,0),(3,4,2),(0,3,2)]),(28,[(1,2,3),(2,4,1)]),(29,[(1,4,0),(0,1,5),(0,3,5)]),(29,[(0,0,2),(0,2,4)]),(29,[(0,2,4),(3,0,2)]),(24,[(0,4,0),(1,0,3),(3,5,6)]),(28,[(0,1,3),(3,4,2)]),(29,[(0,0,2),(2,1,5),(1,4,5)]),(29,[(2,1,4),(1,5,0),(0,3,2)]),(29,[(3,4,2),(0,3,2),(3,0,2)]),(29,[(2,1,0),(0,0,2),(2,4,6)]),(29,[(3,4,2),(3,5,1),(1,6,0)]),(29,[(2,2,4),(3,0,2)]),(29,[(2,1,2),(2,4,0),(1,5,6)]),(29,[(3,4,2),(3,5,1),(0,3,2)]),(24,[(3,0,3),(3,5,1)]),(20,[(0,0,2),(0,4,2),(1,1,6)]),(29,[(0,4,2),(2,1,5),(1,6,0)]),(28,[(3,1,2),(3,4,3)]),(29,[(2,1,4),(3,5,0),(0,3,2)]),(29,[(2,1,0),(3,4,2),(1,5,6)]),(29,[(2,4,0),(3,5,2),(3,3,2)]),(24,[(1,4,3),(2,1,3),(0,5,2)]),(29,[(3,4,2),(1,5,0),(3,3,2)]),(29,[(2,1,2),(1,5,4),(2,6,0)]),(29,[(2,1,4),(3,0,2),(1,6,5)]),(29,[(2,1,2),(0,4,0),(1,5,6)]),(29,[(0,0,2),(2,1,5),(2,4,5)]),(24,[(2,1,3),(1,0,3)]),(24,[(2,2,3),(1,0,3)]),(28,[(2,2,3),(3,2,3)]),(29,[(0,1,4),(0,0,2),(1,4,6)]),(24,[(3,0,4),(1,5,3)]),(24,[(2,4,3),(1,5,0),(0,6,2)]),(29,[(3,4,2),(0,3,2),(0,0,2)]),(29,[(2,4,0),(3,5,2),(3,0,2)]),(29,[(2,1,0),(3,4,2),(1,5,6),(0,3,2)]),(29,[(0,0,2),(2,4,5),(3,5,2)]),(24,[(1,0,3),(3,5,4)]),(29,[(2,4,0),(1,4,2),(3,5,6)]),(24,[(3,0,3),(3,5,2)]),(29,[(0,1,0),(0,3,2),(1,5,6)]),(29,[(2,1,4),(0,3,2),(1,5,6)]),(29,[(1,4,0),(3,0,2),(0,5,2)]),(24,[(2,2,3),(2,0,4)]),(29,[(2,4,0),(3,0,2),(1,6,4)]),(24,[(3,0,4),(3,3,4)]),(29,[(2,1,2),(2,4,0),(3,6,2)]),(29,[(0,3,2),(0,0,2),(2,4,6)]),(24,[(2,1,3),(2,5,4),(0,5,2)]),(24,[(2,0,4),(3,5,1)]),(29,[(0,4,0),(1,4,0),(3,6,2)]),(24,[(2,1,3),(2,5,0),(0,5,2)]),(24,[(0,0,4),(1,5,3)]),(24,[(1,4,0),(0,0,3),(2,4,6)]),(24,[(1,0,3),(3,0,4)]),(21,[(0,1,2)]),(29,[(0,1,4),(1,4,0),(0,0,2)]),(29,[(0,1,4),(1,4,0),(3,0,2)]),(12,[(3,0,1),(3,3,2)]),(29,[(2,4,0),(1,0,2),(3,4,6)]),(29,[(0,1,2),(2,4,0),(3,6,2)]),(29,[(2,1,4),(2,4,0),(3,6,2)]),(24,[(1,4,0),(2,1,3),(0,5,2)]),(24,[(2,0,3),(3,0,4)]),(29,[(0,4,0),(2,1,5),(1,4,0)]),(29,[(1,4,0),(3,0,2),(3,6,4),(3,7,5)]),(24,[(0,0,3),(3,5,1)]),(29,[(0,3,2),(0,0,2),(1,4,6),(3,6,2)]),(29,[(2,1,4),(3,4,2),(1,6,0)]),(29,[(2,1,0),(0,0,2),(3,0,2)]),(24,[(0,3,4),(3,5,1)]),(29,[(0,3,2),(0,0,2),(3,6,2)]),(29,[(0,0,2),(1,4,5),(3,3,6),(3,7,2),(2,1,8)]),(24,[(2,1,3),(0,0,4)]),(24,[(0,2,4)]),(29,[(2,1,0),(1,5,4),(2,4,0)]),(29,[(0,4,0),(1,4,0),(0,6,2)]),(29,[(0,4,0),(1,4,0),(3,6,2),(1,7,5)]),(29,[(2,4,0),(3,4,0),(3,6,1)]),(29,[(0,1,0),(3,4,2),(0,3,2),(1,5,7)]),(29,[(1,4,0),(2,4,2),(3,6,1)]),(12,[(2,0,2),(3,0,2)]),(24,[(2,3,4),(3,5,1)]),(29,[(2,1,4),(3,5,3)]),(24,[(2,1,3),(3,0,4)]),(29,[(1,4,0),(2,4,2),(3,6,5)]),(24,[(2,1,3),(3,3,4)]),(29,[(1,4,0),(3,4,0),(3,6,1)]),(24,[(2,2,3),(3,3,4)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[1,5,16,17,20,21,28,29,30,31,33,35,37,39,43,47,48,49,51,52,53,57,59,60,61,62,63],[0,2,3,4,6,7,8,9,10,11,12,13,14,15,18,19,22,23,24,25,26,27,32,34,36,38,40,41,42,44,45,46,50,54,55,56,58])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,32,0x10000,0x20000,0x100000,0x200000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x800000000,0x2000000000,0x8000000000,0x80000000000,0x800000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,8,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x4000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 436 436 0x1fffffffff 27 37 0x2000000000 (ofL [0x2000000001,0x8000000004000,0x10000000,0x40000000020,0x100000000080000,0x200000000,0x800000000400,0x1000000,0x4000000002,0x10000000008000,0x20000000,0x80000000040,0x200000000100000,0x400000000,0x1000000000800,0x2000000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (126,12) else (120,12)) else (bif bt v 11 then (116,12) else (100,12))) else (bif bt v 10 then (bif bt v 11 then (98,12) else (90,12)) else (145,11))) else (bif bt v 9 then (bif bt v 10 then (129,11) else (118,11)) else (bif bt v 10 then (112,11) else (109,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (108,11) else (107,11)) else (bif bt v 10 then (104,11) else (103,11))) else (bif bt v 9 then (bif bt v 10 then (102,11) else (93,11)) else (bif bt v 10 then (92,11) else (91,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (88,11) else (84,11)) else (bif bt v 10 then (83,11) else (81,11))) else (bif bt v 9 then (bif bt v 10 then (76,11) else (75,11)) else (bif bt v 10 then (74,11) else (73,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (72,11) else (71,11)) else (bif bt v 10 then (70,11) else (69,11))) else (bif bt v 9 then (bif bt v 10 then (66,11) else (65,11)) else (bif bt v 10 then (59,11) else (57,11)))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (55,11) else (53,11)) else (bif bt v 10 then (51,11) else (48,11))) else (bif bt v 9 then (86,10) else (85,10))) else (bif bt v 8 then (bif bt v 9 then (79,10) else (77,10)) else (bif bt v 9 then (68,10) else (67,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (64,10) else (63,10)) else (bif bt v 9 then (62,10) else (61,10))) else (bif bt v 8 then (bif bt v 9 then (60,10) else (58,10)) else (bif bt v 9 then (56,10) else (54,10)))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (50,10) else (47,10)) else (bif bt v 9 then (46,10) else (45,10))) else (bif bt v 8 then (bif bt v 9 then (44,10) else (42,10)) else (bif bt v 9 then (40,10) else (38,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (37,10) else (34,10)) else (bif bt v 9 then (33,10) else (31,10))) else (bif bt v 8 then (52,9) else (49,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (43,9) else (41,9)) else (bif bt v 8 then (39,9) else (36,9))) else (bif bt v 7 then (bif bt v 8 then (35,9) else (32,9)) else (bif bt v 8 then (30,9) else (28,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (27,9) else (26,9)) else (bif bt v 8 then (25,9) else (19,9))) else (bif bt v 7 then (29,8) else (24,8))) else (bif bt v 6 then (bif bt v 7 then (23,8) else (22,8)) else (bif bt v 7 then (21,8) else (20,8)))) else (bif bt v 5 then (bif bt v 6 then (65544,7) else (18,7)) else (bif bt v 6 then (17,7) else (16,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (15,7) else (13,7)) else (bif bt v 6 then (12,7) else (10,7))) else (bif bt v 5 then (bif bt v 6 then (9,7) else (8,7)) else (65542,6))) else (bif bt v 4 then (bif bt v 5 then (65541,6) else (14,6)) else (65543,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65540,5) else (65539,5)) else (bif bt v 4 then (65537,5) else (11,5))) else (bif bt v 3 then (bif bt v 4 then (7,5) else (5,5)) else (bif bt v 4 then (4,5) else (3,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (6,4) else (2,4)) else (bif bt v 3 then (1,4) else (0,4))) else (bif bt v 2 then (65538,3) else (65536,3))))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 10 [0x8d88c20b1040039500,0x810b8900c44ce4550,0xde25270043c6c46112,0xf7982487bc5fcc1243,0xe607322f302912baf0,0xc5]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 436 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:10=stop_d_3.length:=rfl
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 436 436 10 0x1fffffffff 0x2000000000 (ofL [0x2000000001,0x8000000004000,0x10000000,0x40000000020,0x100000000080000,0x200000000,0x800000000400,0x1000000,0x4000000002,0x10000000008000,0x20000000,0x80000000040,0x200000000100000,0x400000000,0x1000000000800,0x2000000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nl:=10) (nx:=stop_x_3) hs stop_cfg stop_l_3 stop_n_3 rfl h
def stopd4_0:=stops 40 [0xd364588d215d01f0c6,0x704d2240e0d2269c44,0x48c8935886449a1f1,0x67c41087410018843,0xf8636e081260104980,0x7c41024c07c31a600,0x80350700f8a1043038,0xc4202620db3602151,0x8436c44062118836c8,0xd26b11359344062070,0x6502083001ca846226,0x23c00395080ab0043e,0xa2a50400ca40700470,0xac408394ca4090400c,0x2001cb5908041cae0c,0x9541b6232a862ac650,0x40a846040102a081c1,0x2c410729c3402c4100,0x10040b3282ac054328,0x41766504b800bb328,98]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 8 436 [0x61994a3ce518ca31c7,0x398e]) (by decide+kernel)
def stopd4_1:=stops 40 [0xab20e0ca04176e0ca,0xc44034cca040099cca,0x462f00148446c428d2,0x51b11a3489bca9cd1a,0x15f0a1361034aa4019,0x262288404380b0664a,0xa08028048884119248,0x84d04085c469120810,0xa0241a469358993492,0x217119410b88e1a410,0x92078b610f18018c48,0xc938c81e49c6c44e26,0x802051864401a518d2,0x4110b10401020878c0,0x84a50824107cc4a520,0x167092bc3de70ae097,0x92083e62fe8084bcc,0x2139de385704bc3e68,0xf209992b825e223404,0x450428012f1129924a,0x101059884057040]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 16 438 [0x5330cc350f6a398675,0x150cc73ce19d]) (by decide+kernel)
def stopd4_2:=stops 33 [0x11559c21041c2ccd1,0x2890120810a09c2801,0x488841144202022ab,0x2290140241041ca24,0xc1015c105441202b82,0x42020b38080920820e,0x70b340420a8820b340,0xfc931ef1292c890410,0xc870695e60d2687bc5,0x99014483b5e0c64842,0xc99432892660810124,0xe03e5081930b322d70,0x32a690226770651040,0x2286c0cba070692070,0x7225344c46bc70956e,0xe506498bc44a649810,0xe129423b5e12932bb5,0x62f30799263b5]
set_option maxHeartbeats 0 in
theorem stopl4_2:stopL4 stopd4_2:=stopg4 (stoph 5 439 [0x1bd039837401b915]) (by decide+kernel)
def stop_d_4:=(stopd4_0 ++ (stopd4_1 ++ stopd4_2))
theorem stop_l_4:stopL4 stop_d_4:=(LevelN_append stopl4_0 (LevelN_append stopl4_1 stopl4_2))
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:113=stop_d_4.length:=by decide+kernel
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 436 436 113 0x1fffffffff 0x2000000000 (ofL [0x2000000001,0x8000000004000,0x10000000,0x40000000020,0x100000000080000,0x200000000,0x800000000400,0x1000000,0x4000000002,0x10000000008000,0x20000000,0x80000000040,0x200000000100000,0x400000000,0x1000000000800,0x2000000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=113) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x4f20ba82750558449b,0x9e17501f0d64444e,0x5693c00abc61b84ea,0x1d1003391095803691,0x8b20045030d1003382,0x887d401b4832009e08,0x7dc2ba00ce4403e1ac,0x80369109693c2bbf0a,0x993584ed100359113b,0x290111000c54511001,0x11001c736910200406,0x910fb8037111588037,0x1113c8037110061336,0x84f51003591001f937,0x4f30a802791001c935,0x9e4456600da00c2e,0x88f0045186c013cc32,0x619b004f229400da08,0x92204010a4433600d]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 5 436 [0x14528e9b5]) (by decide+kernel)
def stopd5_1:=stops 40 [0x4412e00da4415200da,0xf22081006b22cc00d6,0x27910200410a41b004,0x40101acd9100359138,0x36800f893c4d2009e4,0x401124409c1b48b102,0xda4408020449b220,0xdc04007c4da26904,0x7d80371100506e1844,0x826401b48807e37110,0x8ad4013c8841401b48,0x241d006d15b8ae8033,0x912028792241f006d2,0x126d13040698f8942e,0xc6e30f8dec3a37b01f,0xc86043e400670568c0,0x1860060643021c00c0,0x87229006504385691c,0x10e25600ca0]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 16 437 [0x4cc8332cc733cf3e72,0x3ca20cc730cc73]) (by decide+kernel)
def stopd5_2:=stops 40 [0x870018ce0873c00ce,0x8700c8ce0876800ce,0x368644013c19ea09d,0x2c06d0c88026864410,0x8028c06e0042126b10,0x2b51c00d61c0046041,0x99007c358700518114,0x1d0030dcc800abc622,0xec62140b2002031482,0x8cab21d0430e904007,0x1a68c3708741156090,0x181914dd3000c4300,0x62100067c0c8a09f8,0x35870019f1061f5004,0x4fc00c508a07789f80,0x7c1ab3580075fc358,0x833e1ca0067c0d5450,0x6e0016a675a01f0d69,0x4dc11a00450f00f86b,0xdc1070043370400c91]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 47 441 [0x75494d48d853569503,0x3faa366d1918473aa3,0x33aa20cea51ea899fb,0xcc338ccaba1c33a84,0x8f5]) (by decide+kernel)
def stopd5_3:=stops 40 [0xb6e9800cedc11e00cc,0xdcdd3000643007c0c6,0x3b70e00190c4250018,0x93db800609b9ba9003,0x4c019cd007c3580213,0x81c010c01f191adb82,0x1c014219b8c0033371,0x700f8670e00852676e,0xc03e06a9ac3807c318,0xd601f10acd6d803e1a,0xa7dc1024ce542d01f0,0x3be1ca127f0a799f0,0x968c0c6e0ef8a0e53,0xc2c21824e80184566e,0xc6e0022b2790bc013,0x4374dc431004f0022b,0x4dc080071c62300030,0xdc00310ccdc080188,0x9e80181914435003]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 30 446 [0xcea39946a8332a9ca,0x7c33cc331cfa556955,0x198e6599e69996694a,0]) (by decide+kernel)
def stopd5_4:=stops 40 [0x3923032280188c9e,0x86e30dc0801894dc,0x310ecdc4390030dc,0x1800621e9b8c4e009e,0xe00b030dc980060d6a,0x200181928a07880186,0x36c01b81024c00c450,0xdb0401180831c1b810,0x31c23013102188c040,0x17a6e040ef006e0404,0x114083800c10a20018,0xa040ef006a040ef1c0,0x2000eb3707001817a8,0xa58323010007588450,0xc4326020031080045,0x8cdc0ef0018dc55300,0x18dc001d618dc00185,0xd643fcc00d60045e,0x130200406290882102,0x3001859184c0800c46,0x1018a402a40080c521,0x1b6080]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 26 450 [0x4708433a842b9d5a1a,0x47fc31e3d150524465,43]) (by decide+kernel)
def stopd5_5:=stops 40 [0x201f28406d82004108,0x8e108c40880c420100,0xa436040080c5201101,0x3c0110c9e040080c40,0x7004f0026b278a8c01,0x8836c61b400ae49e19,0x6836c02036b106d935,0x6865c10036810026b3,0xe4da1881c1b4db10c3,0xacda0ef0400da0400a,0xb1b488a009e04003,0xb2c6d00185942301de,0x2c66e180ef006e000e,0xce4670e001d6670050,0x42a32d40075ba33800,0x20b71894040db287c0,0x10144a036c8143a130,0xda827480c608109203,0xa61565d02581767515,0x82fea1d22]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 62 452 [0x1aa4646b18b43da091,0xcc88331cea122779de,0x171e84f32cfd97ecb4,0x244b2458675410d548,0xaa22a22a1cc240b2cc,0xe639c636fae641]) (by decide+kernel)
def stopd5_6:=stops 40 [0x3c4f6009e1532050ea,0x106d40a70042911c01,0x36a70027d37354e002,0xc0801188a42a7001c7,0x37066c006370031493,0x18053800646270cd80,0x7a7000c13727002c19,0x29c6d0026d27a7382,0x801369b40a73836b1,0x74e0021069c0141b8,0xac57a009e1d3802845,0x821c20c019c57a0041,0x396670438a08033,0x106010a083001ca6e5,0x290a041061ca74d004,0x67500057e670200396,0x81000e514855019d00,0xc4085215402ac10042,0x40a41810021f148550,0xf26705590f95658200,0x50003]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 25 456 [0xaa19925271d639ffaa,0x219d1ff3fe198667fc,0x3320cd34d5]) (by decide+kernel)
def stopd5_7:=stops 40 [0xa0002d4cea027a00ce,0x8023c010a3c00394dc,0x51528027a8000d533a,0xc080072995401000c8,0xb19d41c11d40006499,0x620465506c00cea002,0x402b2154013832a8,0x401021541b0200855,0x86c0067020043e6550,0x11e0e53a4b0400833a,0x4115654a08ab4071bc,0x72d63a41072943a902,0x10143a81072b032c10,0xa016208e3a11811c74,0xf119800c6e506080cb,0x10a98003d4ce2c3004,0x7ab10214856a0ab040,0x314e58a0831d3aa415,0xd51811c7aa]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 84 459 [0x22ac7a8667fcab1f5f,0x9b3ad674a6aa451c33,0x5d7c8d97526ff5fea6,0xc87afebf54a4f34c47,0x7ebaf9e6d49bf37ed4,0x6679ae699c6659da9d,0x739d6779c7d7f5fed1,0x1ccb33cdf36cead9c6,0xdf9bfea6f33cc33]) (by decide+kernel)
def stopd5_8:=stops 40 [0x96a6080cbd416208e3,0xc564f09d95480148,0x11249e13d34f002912,0xb028d604002d452140,0x6e8146d4a0ad146d00,0x12d146e4a15f146d05,0x8d4dc241010014a404,0x28da0028628da0800,0x28148a07980146d009,0x6146e4c04005214100,0x4dc240800614a40968,0x338c000c291400188d,0x42800688a339e000bb,0x12c4085214482ac100,0x700405214080541485,0x176290a0017710ce09,0xb3381000bb20850200,0xb3281000bb3681000b,0x6368005df03381000b,0x14080101cd428005d9,0x4034d0a0ab040082,2]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 33 472 [0x4723946728fb47ff5f,0x906751cea9b8d2554d,0xff8e5c72f3cbfef228,0xae7fbfef69]) (by decide+kernel)
def stopd5_9:=stops 40 [0x441c0a42b10220290a,0xa5202e41002029480,0x28d60058e4f020042b,0xb0158da0ab704d4600,0x8834c9a6c15600da0a,0xac55851b40100699b5,0x7369038146d36c428d,0x9128c0800a4481002c,0x60100148c05882002,0x60016148c0200a0523,0x81af146e002ca05230,0x8880148c1827f146e1,0x541b86000978a460c0,0x148a1800a0522800b2,0x860713f8a450c0e1af,0x839e08e91c00b25422,0x6098b4ab1cf0418e90,0x76558240b2ac2aea15,0xd8196082eca1d412e1,0x1819615640a1d4082e,0x1564]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 49 475 [0xdfa433089cf6c1df15,0x1883be1a98c7efa8c4,0x539c6b34db07805e65,0x3c223c69f30780466,0xcd73a4e06758ceb1d5,0x330cc731ccf34]) (by decide+kernel)
def stopd5_10:=stops 40 [0x49d317851d20899cab,0x6d0848014536874430,0x1b8018bc9e0910028a,0xa6d3188027837c7dc0,0x46b002c28a6d020028,0x46d16580346b137803,0xda2a7281346d0feb83,0xe12200d22450654e68,0x993659612200d2244d,0x4d613b095006b225b1,0x5450031a93c12a0066,0x4f31b80278204a800c,0x102547fc022812a15a,0x54b0c01ac008dc31b8,0xcc86348a0b2de2a42,0x58058346e0044d2780,0x86b22780268211c803,0x1ac98100348511c803,0x68da0b10068d68c00d,0x1c1a369b62346d62ac,8]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 20 478 [0x803c41b18f1c81e115,0x41e3118c7ee191a078,0x124]) (by decide+kernel)
def stopd5_11:=stops 40 [0x20801a44a302006912,0x4513690344ec019c16,0x18ecdc00c724d95480,0xd44d9006a380dc080,0xcdc08708003150c940,0x966a60031b20026d14,0xb408022a9966aa0081,0x66800b5338d3c022b9,0xd0a13700050960c8c1,0x8518082be1426e040a,0x2000a1d08c0494002,0x284b230101000a146,0x5b609d003a760d6080,0x251e15f36457ec13a1,0xe10f0043020cd8037,0x80074cdc016301b81,0x370058d06cca0160d9,0xb1b20805836400e9d8,0xe9a58226cd2c5f0160,0x32821c57c8e0ad504,0x21e50]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 28 483 [0xa30ce277ad1823a97f,0x98433aebf14a49919a,0xe9b26c64d8d21986a1,0x1ca]) (by decide+kernel)
def stopd5_12:=stops 40 [0x904c4090908701a0ca,0x20051482410138424,0x59e6e040402a212482,0x1021401ac4422f8400,0x90988a1b41000b39b8,0x9044de2904d84c558d,0x22521c136442089b34,0x8c009050da0810a080,0x2c4100444202002ce,0x6d4863f26e431e9361,0x337230090698045990,0x28100280c745020011,0x800754dc08380089a,0x8cc006704003aa2114,0x1d30c6e0009bb06e16,0x3618dc0f1001366e00,0xc323060004d9b825a1,0xe000af2c191804002b,0xd002d30c6e000c8b66,0x4280386b620415e6]
set_option maxHeartbeats 0 in
theorem stopl5_12:stopL5 stopd5_12:=stopg5 (stoph 39 487 [0x5084b3a86a1a84a69b,0x34cc2198e61adba9e7,0x7ad6a186d866553ccb,0x530698e15e5d2d43d]) (by decide+kernel)
def stopd5_13:=stops 40 [0x112c470a1b5885549b,0x9425a1824e84282007,0x7065926d88cb2588a1,0xa21448214100428920,0x88502a8c8265920080,0x981000b742810045da,0x22050ca0400811da14,0x144103832db622065e,0x1001672084002080a2,0xca93c0800c090428,0x4d68c8be4b96a80278,0xb113610b889a8c009c,0xa6db10699b51b11271,0xb23ae81c1a63ae0101,0xb440281c1a655a09c1,0xb40800ca9b430281c1,0xb45aa0801b410a0101,0xa718122f9a60059d01,0x8c080138a251813219,0xb1040118512]
set_option maxHeartbeats 0 in
theorem stopl5_13:stopL5 stopd5_13:=stopg5 (stoph 74 494 [0x7a9086334d433aa629,0x85ef53861226cc3308,0x16a8b4a48161227fe3,0x66d9d43f78c89292c8,0x86a40b5b4694b62399,0xe35bc7f9ade3aadc3e,0x7cb0a02e2b80ea10ad,0x2a99e70ae230d42ae4]) (by decide+kernel)
def stopd5_14:=stops 40 [0x5e18e6e001132ca118,0xd413a609fc31cdc303,0x2f00324c001133706b,0x227919c0118f919c6,0x609d0e7e447b228de0,0x7430ec15a10f60ad5d,0x432e524ab06c867d82,0xe6f582e5258d06cd81,0xcec17290158366c482,0xf055ec13a92c163643,0x42c9d0e1b04e865d82,0x20649aa4a407e99760,0xf094a50b820499aab8,0x6909209787cd212412,0x4825e17f424904bc44,0x9041c51245c12f192,0x2920839820ab821437,0x600950a1f0b8202108,0x4820e0451]
set_option maxHeartbeats 0 in
theorem stopl5_14:stopL5 stopd5_14:=stopg5 (stoph 44 481 [0xe615558c5b5169d63a,0x7e003f2320fc06841,0x7f403f801fb00fd0,0xe00804040001ff00ff,0xff807f45503f22b20f,0xf60b378ee184020ee0,0x1ad]) (by decide+kernel)
def stopd5_15:=stops 40 [0x808a23048202282160,0x30a86c84041666cae0,0x2a8212108381544842,0x83d43c420a8d43c420,0x81305042540b336420,0x21241013010a092083,0xb82021084841c08565,0x4042101082d2084242,0x412424820428248570,0x904085045160241043,0x8e1482410434114580,0x94120880a250482022,0x120950a2504824828,0x22901602413a0228b,0x228a4123008a250482,0x249704045148241120,0x4041fa849208c1021,0x48d212124118484249,0x41242482480fd42490,0x492080841d21241054,0x411854424904041668,0xaa404842740551212,0x180550e908]
set_option maxHeartbeats 0 in
theorem stopl5_15:stopL5 stopd5_15:=stopg5 (stoph 64 514 [0xa866d4dbfea10cc356,0xe1cf5f68b3a1cd9833,0x8259d5017566ce6cbe,0x9ba16b06610d59aa11,0x4c11cea1ab16756685,0x5066d]) (by decide+kernel)
def stopd5_16:=stops 40 [0x544154485704055109,0x2cd09080841ea24210,0x24211202a884840550,0x20820f51212410546a,0x130504904a8166849,0x9241013080a09209d,0x909d014048491804c1,0x2b82028084980500e,0x8b820e1082ae080a02,0x3548480fd32c232393,0x467081266a844650c9,0x820f98949e5203f49b,0x820ebc25291481292e,0x4bc2526d5e1290a33a,0x75eac90840b1bc78a,0xef0f796612f3249e21,0xb9044659841f317f34,0x4838c5fe4137783f49,0x5e17f40ef2099363af,0xbd2aef0bf851996107,0x120ebc65de0]
set_option maxHeartbeats 0 in
theorem stopl5_16:stopL5 stopd5_16:=stopg5 (stoph 41 523 [0x20f010703b841c0ef5,0xed0e74106866083c04,0x257deaba6fb820d077,0x10806dcc21004cb084,0x24282111f984220896,0x1d7984]) (by decide+kernel)
def stopd5_17:=stops 40 [0x75e0bd38c20ebca121,0x9a02f541e293428364,0xc10215c1ac11c07c9b,0xae5a842732d4884a13,0x64166207203f4da085,0x2701f28c086c82cc21,0xa1e41021413844820,0xca24421b20a1e410b2,0xda2210450da0808d5,0x414369220286d4828e,0xd20a1e5203f4a1b492,0x840b19078c82820f21,0x9acc82e42240b10488,0x84045ae78842730478,0x698e6120d30fd404d,0x2e41369234834d8481,0xc6901fa698ecc826d9,0x9b8c3b320d335b9059,0x193e407e9a6c9b20]
set_option maxHeartbeats 0 in
theorem stopl5_17:stopL5 stopd5_17:=stopg5 (stoph 20 493 [0x84c040c0f30b5421e,0x84c36d841002c1098,0x182d6]) (by decide+kernel)
def stopd5_18:=stops 40 [0x901fa20d31d203f4d3,0x2cc74850788e9020e3,0x2a9361e6ca65d328c8,0x1e620e30f3505c879b,0x42ca0d91c1e6a0f11c,0xb09d869cd5502164ea,0x1b21e20a01d3305aca,0x84ae04203213502cc3,0x5c0a0064249540b30c,0x367b160c6cf60418d9,0x31b262f063a7b08886,0xe38358311e93bd84bc,0xa24410a08e38448214,0x665ae4c08cb0470d5c,0x24249302289410a816,0xd2493024090926c981,0x4a092604c1094c0aa1,0x92408b64e92441014,0x88540b34249106081,0x608ed93a]
set_option maxHeartbeats 0 in
theorem stopl5_18:stopL5 stopd5_18:=stopg5 (stoph 17 532 [0x19d7931619d783cdc1,0x2b0cc730cea]) (by decide+kernel)
def stopd5_19:=stops 40 [0x9121c80a24432650ba,0x4214b9014369014807,0x136b9b021081ae0450,0x304081859a026c64d8,0x2402103608201a6487,0x31dd26c10598832d70,0x21593a441c2cc9b0b,0x42827085022ab2acc,0x8a250482150144889,0x751210d405122243be,0x50490147085022ab28,0x243ba50ea2433e80a2,0x9744051222432650ea,0x2e40510a2480a40488,0x8a404289083943a89,0xe6c0a02066bb50ab5c,0xcfb04084ae0440665a,0xc9d42ac9301dd32c90,0xe19304659219360658,0xba304081920b34065a,4]
set_option maxHeartbeats 0 in
theorem stopl5_19:stopL5 stopd5_19:=stopg5 (stoph 40 514 [0xe60afc3a9223092236,0x9efa962f3afe3aafc3,0x85c33042e1982f7d49,0x660828042e0209010,0xc00860042e0218010c,0x18210]) (by decide+kernel)
def stopd5_20:=stops 40 [0xc0904040c930410103,0x420ec0cb5c2a208cb5,0x4caf50cb0416700cb2,0x20aa1962a2082cccb0,0x65b3a81059901996cb,0xfd432c132ed432c154,0x6665920b31dd32c132,0x4ae050022d092420e1,0xa74822852acc26047,0x1224c40a80e34c1724,0x3a481af943a9310405,0xcb4c4182040d302361,0xc78a64050f220c0d7c,0x80a2449982034d320a,0x4a1d5488304081d220,0x7ca104180b6996405b,0x51040503e5280441c0,0x110701a68502267287,0x2028e10ac440a38428,0x9527811b0b30904248,0x197704f381]
set_option maxHeartbeats 0 in
theorem stopl5_20:stopL5 stopd5_20:=stopg5 (stoph 35 523 [0x8012086067086067e6,0x10a80858042a23d421,0x19010a4298c582160c,0xd91610d00868043202,0x8a4219114b02]) (by decide+kernel)
def stopd5_21:=stops 40 [0xd704f16db82791a47e,0x8ec50dc2ad28e0dc2d,0x6fc5a988c5a94e4571,0x12e8d718a70878c53c,0xc8de5b0abc625d1b63,0x276323992e8e318978,0x287404db0e44798225,0x4e0654dac4306e0da,0x4050654f218340e0da,0x19704e0da2df4050da,0x40e03e4da1974050f2,0xb410b89c1b48d208ba,0xb410a81c1b408b6dc1,0xb408b75c1b450e80a1,0x77d98ca1f081c0699,0x33943a999477c1144a,0x7094369023a9436813,0x9436875f11436b11,0x311]
set_option maxHeartbeats 0 in
theorem stopl5_21:stopL5 stopd5_21:=stopg5 (stoph 34 496 [0x19086c0436126e8c35,0xc1610e07058438021b,0xc52af1b610c8084381,0xdbf6f8c5298c6df385,0x36fdbc210e8]) (by decide+kernel)
def stopd5_22:=stops 40 [0xba028e11266928e0da,0x114708c33594706d0e,0xc1b440280a38448ab4,0xa1b4cda80a1b48ee81,0xa2506056ca1f06c680,0x1d463b02288c2a3008,0x1811e23b2809b04539,0x38c2da59c605f8f131,0x238e30c8967185acb,0x234d1ae30238c21e3,0xc60469c666f2cd1b63,0xc091bcf28cce2598ab,0xc091ccd34718c08d38,0x2c411c682216208e38,0x11129b2d817238d9cc,0x982126180ad9b260,0x8ada82e4130e465aa3,0x1d3d810832fb02506c,0x7898ec0842126056c4,0x188c2b6]
set_option maxHeartbeats 0 in
theorem stopl5_22:stopL5 stopd5_22:=stopg5 (stoph 16 541 [0x3169cb505e6df0d621,0x57b9341e77fc62d]) (by decide+kernel)
def stopd5_23:=stops 29 [0x2f0ad9d26041c56cf1,0x8b28364c0ad9129b26,0x317941d3d844541b3d,0x96a08f49dec25ea0d9,0x8e931784a4eaec3af1,0xbc4598bc2fe6598bd5,0x9d6f1d063b0ebc84f6,0x262f1d262f0949d061,0x1daf19262f0bf9928f,0x23d9e79156cefc8ae3,0xe45746099fc78b3df2,0x8387911e28fc8ab0cb,0x24b5241e44791ff22b,0x198a]
set_option maxHeartbeats 0 in
theorem stopl5_23:stopL5 stopd5_23:=stopg5 (stoph 59 543 [0x1cd371d1dea9c73aa7,0x69d33af067c19d7833,0x9e1b4efd9b6833a678,0x1d4646a8e469b1e1cd,0x9d67353ccee778c480,0x1dcee40be4ccef543]) (by decide+kernel)
def stop_d_5:=((((stopd5_0 ++ (stopd5_1 ++ stopd5_2)) ++ (stopd5_3 ++ (stopd5_4 ++ stopd5_5))) ++ ((stopd5_6 ++ (stopd5_7 ++ stopd5_8)) ++ (stopd5_9 ++ (stopd5_10 ++ stopd5_11)))) ++ (((stopd5_12 ++ (stopd5_13 ++ stopd5_14)) ++ (stopd5_15 ++ (stopd5_16 ++ stopd5_17))) ++ ((stopd5_18 ++ (stopd5_19 ++ stopd5_20)) ++ (stopd5_21 ++ (stopd5_22 ++ stopd5_23)))))
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl5_0 (LevelN_append stopl5_1 stopl5_2)) (LevelN_append stopl5_3 (LevelN_append stopl5_4 stopl5_5))) (LevelN_append (LevelN_append stopl5_6 (LevelN_append stopl5_7 stopl5_8)) (LevelN_append stopl5_9 (LevelN_append stopl5_10 stopl5_11)))) (LevelN_append (LevelN_append (LevelN_append stopl5_12 (LevelN_append stopl5_13 stopl5_14)) (LevelN_append stopl5_15 (LevelN_append stopl5_16 stopl5_17))) (LevelN_append (LevelN_append stopl5_18 (LevelN_append stopl5_19 stopl5_20)) (LevelN_append stopl5_21 (LevelN_append stopl5_22 stopl5_23)))))
def stop_x_5:=toC16 stop_d_5
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_5:949=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 436 436 949 0x1fffffffff 0x2000000000 (ofL [0x2000000001,0x8000000004000,0x10000000,0x40000000020,0x100000000080000,0x200000000,0x800000000400,0x1000000,0x4000000002,0x10000000008000,0x20000000,0x80000000040,0x200000000100000,0x400000000,0x1000000000800,0x2000000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=949) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0xc9b841d65f268430fc,0x547b1b147d26c6c51e,0xb136cfa3d8d88226d0,0x88e27c47470839c6c4,0x3a1125f08e8e507a8d,0x8e844883d86c4413e2,0x23a4c0bc97a1963f0,0xe30c4e971842746942,0x841d08424b082f4bd2,0xe8417a7a841c5ca7a,0x447f107a84089847e,0xaa6423b42044c2109a,0xc7e240862f4b9c317a,0x418fc3650c5e8bdc20,0x423e53028441290898,0x28441294d08b1f2981,0xd4171c4f973a82f415,0x10b915e60b94b]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 80 436 [0x72835ce599b4d37da2,0xe216d042529a1ed042,0xeb6e6b553376a6fa9b,0xe33821ee186ce735b5,0x24d1e3c4a51ffcd5d8,0x1d419d06ad1ce5]) (by decide+kernel)
def stopd6_1:=stops 40 [0xc37889c613c8890cbe,0x727d21400c37920c00,0xa2cde367c84fa236,0x2ea00de442ea00de44,0xbafc2dc4fc5d4b7dc,0x79bc4ea3f8578c0c7e,0x2751dd113a96e8800b,0x2af185e80182de191c,0xf105ba43822ed21c7f,0xbd10959768829cbe67,0xe889f0c34457843a22,0x220180d6440301bc19,0x8fe111643d5164006f,0x22006f22001da6f20c,0xb74427e5ba21f52ef7,0x109097db8574af45f0,0xd023fa22772ed]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 80 438 [0xb5fb410d044867db75,0x3c7f833a0d51b9b86a,0xcea12833a8675086c3,0xcf3c7cf3cf9d249220,0x2b5ca5066399666f3f,0xaf1e8338f50ccabae3,0x3a8e6459903e59cdeb,0x2bd50cc7]) (by decide+kernel)
def stopd6_2:=stops 40 [0xbc88006e9bc2c2889f,0x388800629bc8835c01,0x811100188a04440062,0x88010188e227800623,0x800c2c8d2204006234,0x60d59bc2ba0061bc8,0x21e6f22044062520,0x6d26f22001ee6f22,0x2926f2200d066f22,0x15a006f220035a6f22,0xc88f003791000a5379,0x86f044400d6088801b,0xf001bc8801c3591003,0x9100886f124400de44,0x8de44d001bc8801037,0x166f22489006f2200c,0x100369102006f22009,0x220058da440381bc88,0xa910037910e006f]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 162 452 [0xeda8f55370cf1f8fd5,0x3a0ce9baf59d56ddbc,0xdd70d547195d3632ab,0xe640fd1bb68330b6aa,0x7a9b8675518fbf0d53,0x73c7f1fa9bb6de7979,0xe9bae737cf9f3db7cc,0x419e3e74bad5202f1f,0x928736d102e8dcdeb5,0x528cb19963af6ab5ae,0x739b91b9be7ac7cb16,0x7c7cd9ba9575e81f8d,0xf9ee7dab76f39bd73e,0x369bae43ed1b9be7ce,0xbd73955673956edae4,0x691]) (by decide+kernel)
def stopd6_3:=stops 40 [0x379100106f2200e8de,0x378add10037910ae80,0x27d1001ab37910036b,0x14a2ec2223c7aa20e7,0x866cb719b1fd22227d,0xfe882a4bb248811d68,0x74412e5dae444fb428,0xa0d8fe88204b74598b,0x222dd1142f91022075,0x7c47f2691fd1202ddb,0x11e6881143e913027c,0x69045da20480f36c88,0xbd440981b6087c4bb2,0xa883ecbd44a0bd3088,0x15d2bd104c9768bf17,0x4420a5daa]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 80 498 [0x5ceb54b9c72a696737,0xb4553721cda166f5d7,0x59d2de1678b3e5c02d,0x4b0f322cd16dc6cb38,0x16454b2c5972c8c166,0x2c8889648b6265c58a,0x9b7e756af671628590,0x3245d7731cfb3af663,0x673acef3ccf730cd87,0x139d]) (by decide+kernel)
def stopd6_4:=stops 40 [0x2ba578d5ba2bcad47f,0xa241f2ed120e97656e,0x3f02b4613c3566d657,0x186d095e42ec29c606,0x30ce087c85789580,0x8790af0871818ed087,0x863031da18600619c1,0x833c60637433f213e1,0xb7c81b01eb9006037,0x4e5700181b02384eb9,0x80603702b7013c10e1,0x186452558439149573,0x91480c06d067914936,0xd86189595610e25655,0x1e2560301b419e2564,0x4704380c0670438679,0x1c315e10e78af08700,0x876457843b42bc2]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 175 499 [0x83f81897507ec478f5,0xa28225e174d483f833,0xecba092fc0fe8ed03f,0x611240ff06d0434112,0xff143120ff0a7458c3,0x12e4ba6a781ff03081,0xfe8e0800768200141,0x8c7f1fea07f83e2fee,0xf23080003fe026e0fe,0x16129b2e328201094a,0x291953fe2504022a9e,0x546e30df65e6504041,0x4cca080c2523282021,0x504062a9d9630d8429,0x956ada919410084a46,0x61a6c202010d840212,0x21cc3aa48ca745d040,0x1074df48ab1a4ab1a4,0x383610300941028a08,0x60102808103c23610,0x40e02]) (by decide+kernel)
def stopd6_5:=stops 40 [0xc30c06033833c30c8f,0x78af0c32c55861822a,0xc36872ac30c315e186,0xf8679e27c30da24ab0,0xd913e19ed09f0cf0c4,0xb0cf044d8678227c33,0x8827c33c713e19e589,0x360378f00c06f067,0x6f006580de680301bc,0xb01b408060368100c0,0x700c06b0e0180de005,0x7f002301ac00460378,0xf63223d8c8822ec644,0xc708c073a8c05ea108,0x72f8728c07a95a8e2d,0xe1fb2bf764006f640b,0x1f5c85de]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 195 445 [0xc7b45555195d30c7da,0xd7639cf7dac8f73dee,0xbebd7d4d27234e4694,0x3b2021040e6d37d8,0xfdf08144ffc7f1f081,0x4120210380840c3ef,0x1050ed042949b4cb95,0x18288aa9431b6820b0,0x708341b3754d369484,0x5b68d9b22aa37ed0c9,0x294107808385103e61,0xe2a821115445541080,0x8694d2a083c755d041,0xeed3bf7041209b4107,0xddb17174fb08281269,0xa7dfb19410586a685e,0xed1ed041a1a96fb68b,0x10782083804100398,0xf8f1c821111fb8210,0xc911721090f7e45]) (by decide+kernel)
def stopd6_6:=stops 40 [0x7213e4ef90bbc9f0b7,0x6064732000dd37858,0xc45026400311cc80,0xc47323c00311c0990,0x30de48d0030dec8008,0x646816400311a003f6,0xbdc855e30f5c80061,0x187582c840625243a3,0xd08c7fc81ce4f821fb,0x427c2a72176481643a,0x3fe6c85b84be42ed76,0x87ecab059081d643a,0xb6c85ba478ff90a17c,0x822ec164287d64604f,0xb23036db02c879a47,0x3660061bc16e3031f8,0xde0d71b52bf70da95e,0x1b50030]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 101 530 [0xd5478f4cbfbc78e455,0x8a557a6ea17564ba85,0x12f7f4d07ea5587d04,0x9b866439d359c1d6a3,0xcdbc59906752ccf3a6,0xea451e39066d8f5ee1,0xca2518f73dc723d20c,0xff2f7bdf9c95bf92b7,0xa0916b85b5af5b]) (by decide+kernel)
def stopd6_7:=stops 40 [0x7a00607686471a2c6f,0x8bb1b50b72f8d3461,0x7f4911fc6ccb176366,0x310cdc00606470d34,0xc4387d400c36b7002,0x30d613f0030dedc380,0xcf86b0019f0de13f00,0x7e3031ebba60c3b400,0x1f52030e919f031ea2,0xea1de27e5b8e19f0e7,0xb2dc3afe16e27e3141,0xa006f0cf81aa7afc1a,0xdc1001b9b8f0037b75,0x33b7000c6e6e0018de,0xc8dedcd001bdb8010,0x5807c27b70e00676e0,0xdaf85b89fda2dc07c2,0xdc16a57]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 239 538 [0xcdc31c1f0d4338f522,0x1610f45ff4aa411959,0xda220ccba1a084226f,0x35e9de33ce82da07eb,0x580b6d07dfd74ab411,0xb9d556b3d16699d7e7,0x3589da597f2ff54112,0xcda92951986739d5a7,0x59e6499979736cfa17,0xc78f5086c730ccb3c4,0x6a38cacf55587fbf2a,0xd78f40f95486554a55,0x1c1f8f56c7ac78f555,0x2759d52555b4123d7b,0xf3aaae7aaa799d4b39,0x365fd4aad2a8c2a9cf,0x5b7434b74348e7d26d,0x22fed997f8cebf3a2a,0x6e86dd0d3d20cc8732,0x99842a97f2ff9eaaa9,0xe5fcd97d208df0ea92,0x563459b2c6104a2f]) (by decide+kernel)
def stopd6_8:=stops 40 [0x647aee08d0f53df0b7,0x704795bb820e3b7704,0x6063b7e062df74c2bf,0xfb87063b5094317bba,0x4271ff706097bba915,0x1916fb824caf69f0b7,0xeddc60addc6071dbf,0x1df0af1c85257ee1ca,0x3e16ff0354b71df0a7,0x4f216fc2dfe21596fb,0x30da1211818fc12d18,0x5caf2e90030de27700,0x6374db400c378db43,0x97a006060dd4705846,0x613c4f974802786115,0x274584313e2c2109d1,0xb086]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 122 552 [0x5955d751f3a7090867,0x3f57b38486082430d5,0x82440c1210ae722ac7,0x2aa8f6d048a3384880,0xaaada552a9048c2bcf,0x92ce12180918048a08,0xfa593539c5d5848812,0xef1848e3a41238a089,0xf54d20868227e17411,0x91c5068aab5c355a,0x9204709b848e02124,0xa3f70c371ce176addb,0x1d8e73]) (by decide+kernel)
def stopd6_9:=stops 40 [0xd378585913e2c2d09f,0xd3782000dd370f000d,0xd3780060dd3700060d,0xf1fc0320dd379a000d,0x23f915862f48ac7f42,0xc0c8e06086e97a86,0x621c1ae0080c43035c,0x915fd035caf1c1ae00,0xd80186f2498e2bc35e,0xc5188e00199186f09,0xe8c370dbc00c370200,0x78c47000e38c368013,0xdc0021e30323810008,0x1c1f70030dc2b10030,0xc0c1ee8e0400303dd,0xfc8c3709e400c3700,0xe48c3784f400c3780,0x3032381000a48c4700,0x30dc2eb0030dc00292,0x2b30030da37100]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 198 585 [0xd574dbca8f50fbf75e,0x8f54323d63d06a12a3,0x99e6999b09bad5543d,0x8ca8ed8866b9b10e65,0x6a5e5c881d32fb4410,0xf2e438e5e5d30cbcb8,0xd5244cbf97e430c32,0x7db6d4842d97ebdfda,0xe3e199b48435289210,0xd5bb6d490832209bcb,0xd4dbb6d490637bdefe,0x9043ed5bfb87b6eaab,0xd5a9208718f6ab55d4,0x86ab4400c821b5210,0x73d5670d1063fbd553,0xa55a1893cd7367e188,0x92147db6d20868212b,0xd208682108]) (by decide+kernel)
def stopd6_10:=stops 40 [0x3730030de28d0030de,0xe80186f0018186b51c,0xb5186f09880186f04,0x40623810f00188e00,0x3032387800c2c8d1e0,0x61b41000c0c8a0400,0x186e040015a311c940,0x188e0415f186e040ad,0x48e046800622811a00,0x8c04003192281000c6,0xe04003342301250018,0x40400623010100188,0x41c0062381000c2c8c,0x30423810700188a0,0xe0061b81000c108a04,0x80061bc0060459b811,0x60647001c18191c9,0xb0646801018191c24,0xc6e0022d18191c003,0x37001b48c0c8e0022d,0x22a0060647000c0d5]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 281 469 [0x4b6282da096805b55a,0x51b9b86a825c013708,0x75c05b1089c17bf0d,0x33737084bc21e12e8,0x4169b09b871f07f42b,0xd343da07605049769,0xaba6e5e5c65365db41,0x372e32a5e5c2503fa2,0x8a474d84ddb58fd504,0x7c04db426cdcbcb9b0,0x4db426cd84d84d9b09,0x1e9b09b36115009800,0xbed0435410dcb9ca36,0x13080946f2f2e92821,0x4a098c1be8426212f4,0xa821ab754132809901,0x79749450df6821366e,0x6701158a099804a379,0x394135009a4504d002,0x6c141340a09ac76821,0x16d04da2213408c682,0x516d045832504d029a,0xddbaa22aa6c6834123,0x86822d040f8ca17f6a,0x78e12f0d7097404318,0x533c31f5cdc21091c4,0xc78eac0c2768ced1d,0xddbf7e10fdffbe1370,0x37085b1ca46aa]) (by decide+kernel)
def stopd6_11:=stops 40 [0x13000c37260018191c,0x6160c8c020030323,0x800c0c8e0e00303238,0x6080c8e001819d238a,0x80186e3c0040621800,0x30b23009e00188c07f,0x61b44810018853c00,0x1900dee80061bc1520,0x300186f04b80186d00,0xc1020061bd9800c35b,0xde4c0061bc1020061a,0x238080101885520030,0xc471300186e2600406,0x46010020310ca40080,0x30100203108040080c,0x801018591800406704,0x4f17680278bb400c37,0x4dc1b70030dc0092a,0x30de0030324de00303,0x930030de006ea]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 383 560 [0xc41f883e11ce3d421a,0x1884b8236edb6254b8,0x16c4270142f8c426f1,0x426f11686aaddb6406,0xd1184dc0dc2063c708,0x11551e385a6f18d535,0x708bc21380a84e4027,0x3988d4631c26e13383,0x436ca504232827401,0xc6821b76fb122191ed,0xbbe36c6a21286461f6,0x2085b410844d62c21e,0x8226a97411df19061f,0xd43e834555aed2086,0xa1a084226a17d17eda,0x5ae18683551aa65b4b,0x740fb4821a08909d47,0x213b0ea0230d06aa91,0xa5ae41aad769043411,0x85b544b087a77d504a,0x277151c5f41a381aa6,0xc7a750e3c75286a50c,0x5f1fc644279013c08,0x9ded0a437d0b4d84f4,0x352109b108510c5a16,0xc3f1226c5a919109e0,0xf4504f8027b0112d26,0x9de77d1d2eb4974109,0x778427a1413b80914,0x9de93bd2109fc2427e,0x1f87c2505020214000,0xa09e435270a1fec48a,0x52da3737281366e6ed,0xc3d04355d0bcad76d3,0x424e158b426cddbb61,0xb084be0a31a0a081b8,0x48260011b0a0a0c1]) (by decide+kernel)
def stopd6_12:=stops 40 [0x3c1b6009e0db0030de,0x800c378638278007c9,0xd8200311a003101bcd,0x1f26d06d82006d06,0x40863836b102186d02,0x800c408d360400623,0x800c108d0e04006234,0xee0061b840e0061b80,0x120061bc2460061bc2,0x616108d0e0030b2344,0xe3801bc1de0061bc00,0x7001633783bc013c1d,0x860700188e00163278,0x7070018a11c300061b,0x870e0030421c006283,0xb81f60061b8a870018,0xc9e0990030da01f861,0x400c370024c93c0125,0x400c3685f400c37033,65]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 371 609 [0xd063d0d5b4105f91ba,0x49105083e16af855f0,0x944b6821ed050a1b4d,0x694db0c421ab53fcb0,0x86a8286010d7d2ff9,0x8bf09ec050e283f8b,0xa827c11e86a7021440,0x28a1e0b57d5f0a2406,0x410b6828b01aa6a488,0x14388c4d9b09f45743,0xc21d72fe17d0851002,0x2909f847a1a842e10d,0xc216db089b61085181,0x340427f11e86ad4fc2,0x21460af45fc2eddb0a,0x2c28901aa0a3805000,0x55051e0281010a347b,0x31a2a8c6829011a0d1,0xda291a084a69043431,0x8aa82921416d052202,0xd46aa31a0a50505262,0x6554134807c2950416,0xfaa09c404d42b5d700,0x78c58524028f118b41,0xa5851522a34547dad,0x9c85144eb84a08529a,0xc9fa0ae2ea82951da0,0x1956fb4b4b295e4b27,0x8ac2ea9614b007fb41,0x17e0b0862d0d55bb71,0xe59052e0293018f1ec,0x3dcb26a4298041340a,0x113d8b56aca1363411,0x89ea5843d85865285e,0xe4d484a098fb4821a0,0x821043471212889b5a,0xd0be9bf690432f2e12,0x690434113]) (by decide+kernel)
def stopd6_13:=stops 40 [0x758837800c10e90e,0xf000eb27800758c378,0xbd0045e4f0022f106,0x483031ba1e230bdb03,0x812630f50830324f5,0xdd0830a1f81036cbd,0x289c040db047c8418c,0xe5e84043182321010c,0xc30424a302f4bd081d,0x81de5a840ef1c7a841,0xa103acbd1c302f4f50,0xf95c3031ba103ac41e,0x876cc0430e922d2c18,0xc2c65e877862f554c1,0x2f4ddc317a93618bd0,0x7f98b722f0c5e87586,0xc4410812df334696e8,0x20b72031284c16e30f,0]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 129 664 [0xdb41a5859116718d67,0xae9772ea9befe31b76,0xcb35ce738c69316b4b,0x4bae953535518fbf0c,0x74593836765bc2fb49,0x9c165725b3a2ec1756,0x62f1fadc17568b82d8,0x1ca56a5b45b16c419b,0x25eb6d322d996d0b8f,0xa85ae2e2bcb605aca6,0xcb18158584247acb4b,0x5a82c94963fd517cca,0xfb1ef55b9296498b4e,0x116a5b10c]) (by decide+kernel)
def stopd6_14:=stops 40 [0x29810c3e5302203129,0xa41522031294c30b1f,0x1b60881d21b60880c4,0x22030a25008807c9d2,0x20310252d811018948,0xfa218fe0880c608482,0x8fe32e3f9358fe5463,0x2ec36ca1745723fa4e,0x2e08bb044d65d86da0,0x7609274bb1880a1f43,0xc11763182036c115c9,0x8fed1e3f820eb2ec3b,0x3e43bcb17688a3fb48,0xef2f43acb17630b28,0x5ea058cbd2bb1c4f98,0xce4578e3772bc70759,0xeb74578]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 156 668 [0x7fd196c90b8e94bac7,0x54e45284b664a59116,0x91094cdcd0a12c31eb,0x9e2c2123d6e8501611,0x199e2d9aad60cd93d8,0x68c7a14058b8bd4e96,0x5cce1674b69066123d,0x259a2cd96f7eb1e322,0x6dfb7cb38f59331893,0xb1747e8fdb4c58bece,0xdf2a076f922d8a1654,0xfca61922c897921cda,0xf9e48a3c7e205866db,0x64599a74fdb9976645,0xcc39cc7abdcddd59de,0x7ce339ccab30]) (by decide+kernel)
def stopd6_15:=stops 40 [0x51ec6f228beb9c8af,0x80a4a9605d97c13ab,0x854c517c156b0be04b,0xc54c10a3e82ac12c3e,0x7c5c498c9f17110127,0xe4e920417e748b8862,0x10b893e2e2c89f5c17,0x9f1712c4d8217126c,0x5fd62f42fca17c2e22,0x943e82fd813e93e3f8,0x9f2ec105fd63e4105f,0xbfd85e820bf606d824,0x63cbbcaf0bfd820f50,0x1012f12f41177ac3ac,0x12f4407f17ab84049d,0x12297248ad264ef810,0xaf2f32c5c922962e41,0x31f30]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 89 673 [0xa9a490662e55690675,0x6705b4105d29af7999,0x176d43e387c68f9be8,0x14337b69bec5f5eb17,0xdd8f08b8b85ee17bb3,0xf52123f30b845e822e,0x7e3fb9ef0c8f70be2f,0x6ec7bbb1c]) (by decide+kernel)
def stopd6_16:=stops 40 [0x51fd284317a5e218bd,0xa521bd93f28decbb69,0x6dae08b0dd241012c4,0xcd06dac1432ed24a58,0x4f879ac2ed6482ed22,0xc0c94cc04b0eb6970c,0x344af5cb031ba4812,0x4b2a1d64854c11d6b,0x448e40eb0975840eb,0x3ac91cb1760891cbb,0x7c09605b904a812519,0x93ac54c1103acdf561,0x12904b08144a81101b,0x609610ac9485c82584,0xc2a61a65f025841821,0x8cb0b74a51fc215617,0x854c10699f42a650ba,0x24a52ec21412c3e]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 42 675 [0x2592d54926aa3c7ee2,0xbb4bc83363e865517f,0xa48b38c7a986651217,0x22ed0c0e181]) (by decide+kernel)
def stopd6_17:=stops 40 [0xbc9bc4f63fc604b0f3,0xe27b1f6713d97b3800,0xe9c00bd4de9c10600d,0x8ff38dfcbd1419c00d,0x4e006f4e001b26f223,0xed53841cfa814e3af5,0x24e00291c9c0043cd,0x3810028de9c0030a47,0x14e00291a0046228de,0x4e0029169c00b0a468,0x46228eb9c0040a4587,0x129cde9c00314de04,0xe3c00de9c00524de9c,0xb93800637824e006e4,0x646f349c00de9c0031,0x53801b40a70037a700,0x5874e006f4e0058da0,0x20d69c0041bc3a7003,0x4e00]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 135 677 [0x556a433aa745d48675,0x5356ddfad066de1ceb,0x7da0cc933aaac7fed2,0x6a5fcbf97970ccff9e,0xd4ffaae9b4953fe7fd,0x767c6cf8eab3d1a636,0x5597e6d3366eb59e3c,0xaada6cdb59c21366eb,0xe5ea9a6ea9a6c8aa88,0xaa915555b5d26ceaa5,0xa2ccaab5439d574aad,0xa51e75]) (by decide+kernel)
def stopd6_18:=stops 40 [0x63e670cd97a33618bd,0x88c4ab9c5831f20a70,0xd1fe7142fa706097a0,0x5d829c50fa9cc09f26,0xe505e829cc0db044da,0xfe3a7283d474e1073c,0x15a289e2bd105b95e8,0x84384195e2560051b4,0xe10e00519c10e28257,0xf86180146706184195,0x6f0678a093e19e1064,0x1bc4f61065e84180c0,0x6f04184497c282030,0x394bda039657d00830,0xf537a8020833ac20c,0x146f6a041067584180,0x148e001cb146f25480,0x1060030a470204180]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 94 685 [0x75cb367591eeac7ae7,0xd4056c324d920ad40e,0x57202b8015b8cab0a,0x846246525215d80ae8,0x890af405780e2461b0,0x8415e8366d215e0aa0,0x85783b308c48ca3891,0xe23f9057c082bd16ed,0x57e182be10f0b00057,0x616083fe416000b040,0x16100af8147fa4f16e,0x9ff3fea2]) (by decide+kernel)
def stopd6_19:=stops 40 [0x16148d0208300291a,0x522c3820c00a45820c,0xaf0439628eb0830020,0x1e83e4234c97a396e8,0x833742041963e4204,0x7ad363f980832f4224,0x6f25580146f0668419,0x57d0141006f2568014,0x1bc282003d4dea057e,0x1bc00dfc51bc95e005,0x95e4920051bc00afc5,0x80146f6a19d2be80ce,0xd40006c99cd3a378ce,0x47f2490c5e8ce84497,0x28dea0f000a4392c,0x290e001ca28de4b3,0x28daa00800a42a802,0xa41a80010290e4b50,0x8eb041ca28eba0004,0xa0156]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 118 704 [0x1ffa87c4aa82c2055a,0x5860aefddfaa60b087,0x2e9aa4d82c309ebe98,0x881b4ae4161897cbfb,0xf85881a9220b101505,0x439d47f6d2c4916bfa,0x29a75ffbfef6a42c50,0x22d7d2163048675411,0x59002c51d4858e129,0x910c4f495d5ea82169,0xf71ff690592231eab8,0x170b28058c0921628a,25]) (by decide+kernel)
def stopd6_20:=stops 40 [0x2c11028e70443e28eb,0xf50b400dea000524ce,0x19d4000637a81e006,0xd001bc003949ea0f0,0x2a80200675000c8dea,0xd4afa000419d401003,0x4011e3acf07297b402,0x418eb2a51fe806a95f,0xd40324af041ca55d00,0xf41b15f42b15f40a15,0x558eba008a1d541811,0x401203ae8360475d00,0x15f4013032c110f957,0xcc00a378b04415f436,0x9c180146f6a3832bc8,0x9e3850028dad470a55,0x8cc317a46600]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 283 714 [0x7ead48e6459ebf54d3,0xfd7fa4d8e87d4d75fd,0x7e78fe5524f5f366f5,0xfaff53af58f1ea4558,0x36b5c8addb39459d6b,0xa10aa46c2526694d11,0xfb4dfa6dd7d3d7d34e,0x7dff7ebf5d7fa6feba,0xefd7cb5fd7ea446cdd,0x6fd26fea9230befd7f,0xff48dfa4dfa75faa6a,0xdf36936a33abceab5a,0x5dcd2928552aebf5d7,0x259c6b38caa45afebf,0xff2225d48971d8917d,0x91563c7205912ea199,0x5ab2af6aa451c81619,0x96245d7a775ceada22,0x2fd842fbdbaf912fa,0xf84d7c89737cde5f99,0x7cb36a7734a48baacd,0xf9b6659da2e94ebf5d,0xbfaff7abb9967d9a67,0x5c5fbafee74d0e9a1e,0xe19ebe99ab19af912c,0x12209494de799b55eb,0xd63c65123095d5ea82,0x331842f6d55b5]) (by decide+kernel)
def stopd6_21:=stops 40 [0x3c003d4deb4003d4de,0x68003d4de00183d4de,0x52bcb0c7f00c83d4de,0x521da9e0014874c0f,0x521da810014856a040,0x1d7a800814836a0020,0x10edd408f1d7a82ac1,0x350839c26a047584d5,0xd7a83443b4b14317a1,0x1073ea0470ebd40831,0xffd457962822af51c,0xb314fab315fa825cab,0x9811edb515faab15fa,0xd417208ebd408a1d5a,0x3adb6a0475ea0558eb,0x3ecafd4098197a8120,0x37b56c2bf504c957a8,0xdbc00a]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 116 748 [0xd8738d4873217d4d9b,0x62d294d292492433cc,0x4d3885f535e925354c,0xe6498f531cb6c48a31,0xfea4917ae7b25968b8,0xbfde0cf9a96d0665c3,0xe5569372d4e5a2e94a,0xe539fb826525239ecd,0x5dc8679c8be73d4d53,0x4b69a]) (by decide+kernel)
def stopd6_22:=stops 40 [0x38e28da004fa28de,0x13b0028d613b0028de,0x18a291c0033228d6,0xa368006286148e04,0xa35892c00a378e1c,0xb8a470bdc00a35892c,0xde0022e18523810008,0xde003f228de2790028,0xd613d0028d613d0028,0xde2eb0028de0039228,0xde2b30028da3710028,0xd628d0028d628d0028,0x9e2f90028de3730028,0xa378025b93c5f200,0x48a37800c68a378464,0xe80146f1138a27801c,0x880146b04e80146b04,0xb5146f0d480146f09,0xc00523410f00148b00,0x20522c78016148d023,0x1e00]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 205 681 [0x312d7bd29a84359797,0xc25ca253574cba5b2e,0xdbdbb6f7bdfd4cb85e,0xf1fc7ededdb86dda96,0x58fe3e31232821c7ed,0xa6dedfb6fd2329225b,0xb2c25217b826d04b76,0x129ab859822f1c5e30,0x611318f532d0c2f803,0x5d3d2ed04252929860,0x651448426d3486255d,0x36eed97fd2b7b7b76c,0x21fa96cbf0e1cdab91,0x57366fa936aed49125,0x42cf67aba5217c857,0x6eaf6edd5136862465,0xabc62cf57b76c65462,0x59a0a3fabc624da67,0x299e17d8b7f510be81,0x150fa0be81059e]) (by decide+kernel)
def stopd6_23:=stops 40 [0x82be28de0815a28de,0x41000a4702000c2916,0xd000a45820015111c2,0x800a46820064291608,0x68148d4a0028da092,0x16148d040400523410,0x8148b041c00522c100,0x459bc11e0051bc1000,0x51bc0035451bc0050,0x30a47001c0c2916980,0xa46800615111c2400,0xa4580160c291a04003,0x3780080c29161c0030,0x1a007190a45861400a,0x60070b0a4681003829,0x8bec00a37801c10291,0x28de009724f17d8027,0xa439e0020290e0ff00,0x46813c00291a24f000,0x521c25a289e7800b0a,0x120400]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 172 764 [0xaafbff7ea96d67b6da,0xf9bab7adbdbe7a6fdf,0x4299e6b9b69b6cdb7e,0xa0e1eaaf2f2f5430d8,0xceda7b5f7fefae6aed,0x60d3556d354db55572,0x518874fe94b6a21eb4,0xd8bc5f147e8fd5eddb,0xb7305a49a9744ae9a6,0xb7b7adbe78f79d4635,0x2e399e64dcbb45d147,0x2da896bd1568ac972f,0x776cbfa67d4d4367c6,0x4d5da547b4d97e329b,0x8ca56adb50fb6aa455,0x13084b9ee694]) (by decide+kernel)
def stopd6_24:=stops 40 [0x2a400a36890200290a,0xd6010051bdd000a358,0x9349e0046a4f008028,0xc0051bc12e0051b400,0x4080146b660028d6c,0x2ec51bc0080a8887,0x78005d93c002ec81bc,0x46f001cd2780101cd3,0x291a040080a4393001,0x10e040080a42810020,0xde0040b0a46801015c,0xde0018228de1b70028,0xde24f0028de0019228,0xde0930028de1730028,0x993c156009e0ab0028,0x2e400a379c0a278006,0x1a6c0051bc02b0a378,0x5582006d055820029,0x3102146d02001a66d]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 313 781 [0xcc226a908494d6a821,0x2461b085a55287db3e,0x4f69a15bdbdbb6328e,0xd26cfb31896d365f8c,0x4bb410944f49b4d97f,0x3da084e155a957574f,0x7d2b7b7b76c65042f1,0x630addbabe69ce19a6,0xc6b9f396719b4e369c,0x8bc5e313daeabac7f8,0x66f9c62d24a669a6b9,0xfa59ea821dc586679b,0xf38ce1fce779df9d34,0xdbee2e5e5d5db50fa5,0x6efc55c8a5972f97db,0xd5fa6fda98c55dbf7b,0x7ef5757fbfef57aafb,0xd5c6262d4d50431897,0x1694c7a9da5843d4cb,0x169a9557536d5c6265,0x292945cbe5e9dbd4a5,0xae957574d29665db2d,0xea94ce658baaab55ea,0x7ef695e2cbeffbd5d5,0x49125318aba6a8218c,0x32f97d55eb36a6aae9,0x73574ababa343e45c6,0xe851ce2e851df2fb6c,0xd5ea94de664baabb72,0x4636d5]) (by decide+kernel)
def stopd6_25:=stops 40 [0x2e4100148d027028da,0x200291a0402b0a468,0x200291a040100a469b,0x10291a1c0800a44870,0x28de040040a448100,0x28de1770028de2070,0x28d61230028d61230,0xa4487002c291a2090,0xa44801610291a1c00b,0x146e180028de005840,0xa051b80140a378c00,0x3800a4587001029060,0x140a458c0e00291430,0xa3787005029141c0,0x20051b403f0a3783ec,0xa0051bc19a0051bc13,0x51bc20a0051b42f,0xe0008148b6c0028def,0x8fed3e37ec0020522d,0x9d38b147b224]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 253 693 [0x5316a43220ae94d421,0x570c743536da90b642,0x9063c1b518dbb61948,0x2b016d00c8c2432a09,0x63e0327099065803,0xca005b62291c5230c9,0x8220ca405b80326110,0xb118518d54432e0196,0xd50c28b48244a31ea5,0xa226d3624412231318,0x30019782189194d12d,0x5a5d8dbb7188ca6c43,0xb4f6bb1189aa8c4214,0x1f6baf50c93570c285,0x1c3866403310f50dea,0xe19780cb4066803330,0x29c615b8a28c430a16,0xd8406538c335018282,0x970eb863b70c14478f,0xd2298615c0ec433001,0x510e19b08f469ed463,0xce0066e1ea1bd4319,0x2b914518866c3b1687,0x1ca41867203360520c,0x7f6bb1eb8638866c3b,0x1448c25757aa085298,0x78151550c48ca08465,0x209b16872af7eda20b,0x1af85f]) (by decide+kernel)
def stopd6_26:=stops 40 [0x8fab028b70416a28eb,0xcbd0a7d028fa9414e2,0x852521048451f81073,0x2352f5704146e92080,0xd8a18a2ed24a146d84,0x98a2ee40a2ed268146,0xb3010a3ac228147a87,0x4a448430a3f073c317,0xa5eae0c28dd240830a,0x817657980c28f50c46,0x2bc344515e39ef0af7,0x5608eb1cf04558e782,0xb90147582a828eb241,0x417628eb0bb885784,0x76082ecaf0417640eb,0xbe057820bb2ac105d9,0x880e69d617658bb0b,0x1560881d6]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 108 762 [0xfe3833a156ab67c9ff,0x2182ff018000ce8705,0x6373e0cc302039860,0xc08a218286e0c1006,0x33b11c307050cec06,0x30a1c18480c1c0610,0x80ce8352510c300616,0xd049174867813dc19d,0x9f00cf00b8b867a030,0x9f80c3c3067a033c01,0xbe0c44067e03101c1,0x4c18a088626031217,0x801a7fe5ff79144315,0x3160bf8cff9ffb8586,0xf862e0ff86821abf8c,0x41bf786320ff86300f,0x1a180c681068]) (by decide+kernel)
def stopd6_27:=stops 40 [0x11028292a044034ceb,0x15852521720880a4a4,0x8dc97c088301485822,0xa17518516e58e3f855,0xac5d855821b93e82ac,0xc2ad8136d82acbb0ab,0x72ed014147d200d32e,0x410a3ce3021479822c,0x300851f2c100a36c2c,0x3e4c16147c825028f9,0xd8a3f0c35097a5940a,0x78a3e4c0888a3e4c0d,0xb25417a63b0a374c09,0x386ec52686140a3d4,0x164a83d4c761c29153,0x9f083a24e8e89e27c7,0x886275244317a3a218,0x3a2c89f683a24f8e]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 129 836 [0xb4e5b16794cd9497d5,0x624e5b0e793cd29698,0x4458c4a32e916cc90b,0x38c7effbd29662cda9,0xb9202d097f7f0b9144,0xe3118b8b84574458b8,0x8c4df9bf1717661cc5,0x26365dd2e278bfbfef,0x9664ba25dc2d98d179,0x65cf2ed171305d02ed,0x654b2c5e63c4b979e3,0x142c8975225932f8a1,0x9f767d9f47f3e205b7,0x3e3c719d1fb8e1b8f9,0x1efdd7a3c747a]) (by decide+kernel)
def stopd6_28:=stops 40 [0x30af6a31fc784304bd,0xbd6a51fd2ec317a38b,0x4f8eb7c15e18fc7d60,0xfa0b17c5bc67c5ba60,0x3e3ce3027c79be4050,0x7c01b4f982036c2c41,0xe00da1091452ec4243,0x8a5d8489479761221b,0x4d1bc51e00d1bc1222,0xd37837c00629bc0051,0xe0df0021e6f06f8038,0x1be7801bc1be003dcd,0x7ca3c01bc1be0031bc,0xdf0028a6f25e802783,0x40837c01b4005149e0,0x2ec10a29761be00b1b,0xcbb095109006d16145,0x8cbb1651092e44247f,0x1091e32e44247]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 131 838 [0x45b7a0f3928f1ca4d5,0x8ef3be3108433e954e,0x3c48a219b042a8c8b6,0xcdc39b87128c4331ce,0xaad4483c6b56b0ed61,0x2add50be3a02340075,0x318ca086aa3b685e9,0x8631cf18c78f55018e,0x9f63d28b68ef3be310,0xed5f63bec672243223,0xdab76c338e39b34833,0x48e53861b284323]) (by decide+kernel)
def stopd6_29:=stops 40 [0x6348d0849e00691a,0x1a37801409a378424,0x79a2dc00fe9a378a0c,0x2a12200da2cb345b93,0x48b8346d0b28489721,0x7091346d0fe94347d0,0x691a09100502691a2a,0x8244006348d0489e00,0xfe9a468a0c24401a46,0x799378489a3cc24400,0x71e3fa68db2cb09134,0x244bb481224da258f6,0xf180912e4246917698,0x950018a6f0ff80346,0x400879bc12a0045cde,0x97e6f04a800f737825,0xde0953c00de09500,0x18de0812a00d60812a,0x70d60950070de09500,0x9bc12a3fe00de09500,0x237278254011b]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 202 846 [0xce57d8efb1c5b1e251,0xa5f2f228cbefd1dfa3,0xdb6219b271cd8bfc48,0xf747baca44610c8f6a,0x58c6ddbea6314a6210,0x6dd5e3abc718866323,0x8976354a6b16d5e38b,0xc65f16c78944f38967,0x1ccbfa67128944b328,0x941af73326612219a7,0xd9eeb2916e686a8211,0x50e1e35895639c8a3d,0x3c6dc4addbb7c61e35,0x1887aa4ff5aa4fe9fc,0x624555d249556d1665,0x7b459d5176abdae25d,0x1da1ceba5556edc]) (by decide+kernel)
def stopd6_30:=stops 40 [0x950058da0950400da,0x7aa409527c25429cbe,0x96e46e18bd0812a3fe,0x46f0b280346e04a961,0xe5c801e3346e001e33,0x45c8b2b549722cad4,0xb2b5593a2ca58b9165,0xe003f268de2c3c65c8,0xe0039268de13d0068d,0xe0033268de13b0068d,0x40018a691c0072268c,0xc01a368006286348e0,0xc01a37892c01a378e1,0xc31a47130401a338bd,0xcd1b4009f4d1bc0045,0xd1bc0130cd19c0071,0x4013c72600d19c3ee0,0x289a37846401a378cd,0x4e80346f1139a27801,0x9880346f0]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 181 859 [0xb6522308a44bb56db1,0x1a4c7498eb9c33aaca,0x45b1e2516d070e729b,0xe31e3d363b6210c78d,0x53df7ba6e31ae475c8,0xef63f1fd8f148f6abc,0x8c7ac8f478bef2827b,0xdc8388726c6851d0a3,0x1994621eaa339c6e41,0x8f6e9f30d3521235b7,0x4487ed0431c33c7f1f,0x31318f1db1595128d1,0xc5944a25b12890e90e,0xfdaaf4d843bc225b12,0xf68210e51aa0e1db10,0x55468a243]) (by decide+kernel)
def stopd6_31:=stops 40 [0xbc5fa009e2fd3c00de,0xe1e0018d2387802629,0x23c00d23410f00348,0x582b4d13c78016348d,0x820064691608d001a4,0x3c00bfc31bd2801a36,0xa4380064c7378017f9,0x74c0018d21c22a0031,0x1a007031a472600346,0xe005831a4681000c69,0x8b340070d22c013249,0x8de4c00d1bc00e3234,0x13c08010348552006,0x1a37800609a3788e4,0xc00d1bc02b1a3785cc,0x6b102346d004068de6,0x8d020158d23409c1a3,0x5020080d234d810034,0xde3000d1b808008348,0x5068]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 269 866 [0x4d8ed8d50c2ec023aa,0xd25251b0871267946b,0xb410c4dc6a6ca25f3e,0x863d5343f69a1ea6d,0xaa8c7091aa68bea9b1,0x3c63556edc63dcb091,0x4328c7891bc78f12ce,0x6b55d2aab76e31e3dd,0x22095d89463528c63c,0xf0910ce3122b76ca31,0x5a4d88e679c43d5776,0x1c4a3128a30328b43c,0x2f226c73870f8a0f14,0x3db7638ec71c5a1e5f,0x35b718d903ac5b638e,0xdb4a6210c6c91b6db6,0x631ac6294dbb7d4c6d,0x97c533896757e2518a,0xc4a3f79462513cca31,0x5bb6d89146e71b6259,0x24f93f18d54624d8d5,0x31e3c4a2da0e1ce536,0x11ea]) (by decide+kernel)
def stopd6_32:=stops 40 [0x1ff600346f005068dc,0x6e108e4b7b068bd44d,0x47270b744f1ec219c9,0x68b78c68b74c08d1d6,0x60468f34050d1f4162,0x9820346d858823479c,0xb2a9006d89d8045137,0xb1c00d713b0400db13,0x33218d513b0020d713,0x33220d70400664db00,0xd44dd0400e44cb00,0x18a8c840018b811c08,0x2a101000c546424a00,0x18a211508380062a,0x3000314dd6ad004f84,0x3378035893601abc9f,0x6d92582006d925806b,0x8e004530c6e822f700,0x1170c8c8009b1170c,16]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 152 865 [0x1c63c7a6c76c4218f1,0x764f522893635d8ebb,0xb17fac63d7b553bd36,0xb017f886d63b1ab27a,0x21b580910db448c30d,0xcee1b78486dc1ef7bc,0x2494c436f01f916eb0,0x86dc2d485290dc005,0x49bc186336cb23b7b7,0xe1b884c5a04224290a,0x610dc40437301b90cf,0xcc23e5c37201ba0680,0xa4929ad7aedd6b970d,0xe9dfb14a4ada3e21c3,0xd446a92920926a9a9a,0x1bb0084375010d]) (by decide+kernel)
def stopd6_33:=stops 40 [0x3e6a6009b3530400db,0x727c008ba8375ad401,0x71cdb6b9004d806b,0xd76009f940043cdb08,0x50400db040043c8216,0x5620031ba6aa009b35,0x3ee0081ba107dc01ba,0x28007b9b6726080196,0x80100f742c022a93f,0x60007b9bad7a0801b6,0x4f20031ba01407b9ba,0x26ea1a8027c021993e,0xd713d008ae6f04003f,0xdb13d0018d713d3c00,0xe27a0801b627a69e00,0xe0800e49b60072431a,0x4f8043727dafc013,0xd67801bad82009f439,0x46806c3378021d93e5,1]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 182 886 [0xbc5f8c0a45f8bf48bf,0x124f6ab4d4d06a9ef7,0xc5212c31a524188434,0xb49c76d3f7fef842d4,0x486b0f8d29209b574d,0xababa7271e4e34e4e3,0xef7e4e34e4e3c9c6d4,0x4c6219f52f7a5ef4bd,0x5a8fc294852938d3f7,0x906af51b63d4b6298c,0x485290d43c3a0cea94,0x7eff737e6fef61dec3,0x9249874938d24cfe3a,0xa4752b071885294886,0x26219872046930da9c,0x5924831fe937e6fd59,0x879fd5d52b289bf4c5,0xa5251d2ac9211ab248,0x349201]) (by decide+kernel)
def stopd6_34:=stops 40 [0x27c036393ad8a009d,0x6b4cf0087a4fb648,0x78026693c996009e98,0x5ecde301004f804cf2,0x26993c013449eb400,0x5086370b34f00378,0xa12c8d000b50a1378,0xa13702000a1378f00,0xa13680100a1378200,0x88378005096368100,0x3549e3c00b06464005,0x18193c7801819bc01,0xf9e0ad27c1000b532c,0x3c15a6e80b04b80b04,0xf00c08e043c2be6e84,0x1901609d0802c1ba10,0x9087806846424a3c01,0x8780164642023c011,0x784b49f]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 195 603 [0xdedc604e55bb691e8f,0xfd42620ea14924bb1e,0xcbfea7a1cdc3f4df7e,0x870896c7aac625b776,0x387d48cb66cda524d8,0x8786f423c709518848,0x28786f6031e3dbb43d,0x1b7e96d06f60821bd0,0x37e01be80df05533c2,0x878421c080e0006fe0,0x9e84380010f48a0529,0xc37b01c08184d4b59e,0xac9b1396c37b0494c3,0xe842fa117818c7a938,0x8505f62aaa80d249a,0x10e0c06f82a866b0e,0xc386010e140708037d,0x180e24071003870430,0x71403880a88c38401c,0xedc210e302a230e2c0,0xe38071a03620a88ed,0x80dfc0714037e01c28,0xe045071a038001c5,0x11d241c7]) (by decide+kernel)
def stopd6_35:=stops 40 [0x3e78005b9bc0082c9f,0x1126f0012527c3c401,0x15a4dca0015a6d9e00,0x7c2b4313e15ba09b94,0x2b49f0ad644fb40ad2,0xf8569626c105693608,0xf013c15a209f1c15a4,0x438400674a15f26c57,0xbc0346036a500c06d0,0x3a1000579b810004d9,0xcdc241010042420969,0xcde0810200d508004d,0xdd0800324d7080086,0xc9b0812600d7082e60,0x800a1bc11c13e0050,0x46d80904f840158dd,0x400a2341013836c262,0x10100ac8c840]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 296 606 [0x747d1248292aa48292,0xa8fa086fb417e0a187,0xe3c26b09696d05fa2b,0xf787201293697bdef0,0x575ef186fa9a4d53de,0x5e929a0e4452534d4d,0x76d07242ab1f0940fe,0x3a6c24b87b2fdae9b9,0xa0dd004a0e145505fc,0x2839214898eaae9749,0x74d87263a6c65070e,0x3086da139564baa0e5,0x9b36328393154430e9,0x61ca0aa37ed765df01,0x74df68dc38fa525043,0xa0bfc3691e8f6d5bd5,0xe54042da8f55d37d,0xf68300141cb80941cb,0x4109ca086839815410,0x109cab76d043da087b,0x35087320354c36d354,0xa09aa0c08574efd884,0x1cd8a88429884c4039,0xa436e1ce088436d354,0x439d01320686a936ed,0xcf808439501cf0a85c,0x109940742136c3a001,0x746283a2010872c13,0x900421cb8b690e7455,0x873c283a601d280e]) (by decide+kernel)
def stopd6_36:=stops 40 [0x4d80904d820120db,0xa0dd080031cde0f3,0x20e0021070017a4f84,0xc01422a107000c7458,0xbd35c200506a841,0x136003742000893787,0xc0021150800224422c,0xe001964f004d727826,0xc2d10018de980026cd,0x9b0c8e0009b38191,0xce1bc0026cb0646890,0x4d9b40026c81bc0026,0x4d9bc0026cb1b40800,0xa093c0026c41bc3800,0x30527800630537801,0xbcaa60033e60200658,0x8dc016031ba002bc31,0x4641003819190015e1,0x31ba25a189f0070b06,0x1e200]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 198 927 [0xe90507442a14dbb69,0xa01d48a0ea0074e021,0xee7289c1d775d5043a,0x443e4e34a4a26c7430,0x71268757d0fb3a0eac,0xd371a7030a4a21644,0xeb05075a03ac154c8,0x9341a5650434d0b1c3,0xe2a883ae110e9fd212,0x10896d444c7b410875,0xbae1d8026843b005af,0x70ecc076403b10b88d,0xa75e93ae6e6e10ed04,0x5a6e90816d64a32814,0x876a0aab5db4d376a,0xbaae3c78844c7a1a22,0x646d8a6030c4604226,0x82590d2f1948b6bb12,0x876403b11498ea7fa6,0x3a4071e3d5076427f,0x876c09161db80ed852,0x98a56071d241db8225,0x43b801d]) (by decide+kernel)
def stopd6_37:=stops 40 [0xe120400321225a189d,0xf000b70c6f001370c6,0x374c000c6e800c18e6,0x31bc005ec31bc03f06,0xec8def00031ba00224,0x2bcda04002bcde0015,0x2bcd60015e58da0400,0xe20d60015e20de1c00,0x26d93c013649e0015,0x24c01c35c01c0c935c,0x286f1c704f8aa8027c,0x11c36c55410036c01c,0x38511a0471c1b788,0x928835c00449c3781,0x74013c00224e084580,0xa59636810014b3693,0x9f001a247804df2780,0xc13744b5913ed04b4,0x30727c900]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 213 948 [0xc71fe3fd9fb3faaac7,0xb1fa18e1a687b1cad1,0x9a18ed0c78e560e385,0xb4a10e8a3a48247686,0x241dc84a8632ac63fe,0x4d1b5046a08e24551d,0x1551125b4109b4cbf2,0x5a6eaba6eb490ee851,0x5bdbb4825569a4da6a,0xadedd356f494d55bd5,0x574aa8210896d04232,0x3bb09885310a52410d,0xde00ee8442920ef004,0x3be09885310877a021,0x7b56eda534920877a0,0x489040b6a2303da8c,0xd09ca6dddb2fdb516d,0xf8366c3bf14922ac65,0x14a48215a461d]) (by decide+kernel)
def stopd6_38:=stops 40 [0xcb25881196612009f,0x2164810028851204e,0x196481004085926c08,0x2e01bc013849e0402a,0x5c01032c018593c00c,0x24d35b30024d3782,0x810061a6b0030d27b3,0x71a410b08100a0d50,0x16e6f260016e6f020,0x802781000b72085520,0xb72c6d020016e6d1be,0xe69bc981002085800,0x60058db4c0801b6980,0xa900208580204766f2,0xb60a90036c011d93c0,0x7085e20440cba400b1,0x510a0441c19608010,0x212172080104241002,0x16d81002085820042b,0x2004102]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 333 960 [0x2184db8750a4205292,0x210ab2c21c7c78f8cb,0xef0844b720184354a6,0x431085596d4bded0b5,0xd49e61ea6a4430290d,0x52479906a12085617,0xa2fc5fd42199661a49,0xd0ae2ea8b7191c0f6a,0x30aa821e95bdbb49b4,0x5da085a45b0c8607b4,0x5bdb8c4b69b2fca27a,0xa1e95bdba5232821e9,0x749ddefec7b7b70869,0xc48ba77d0bc5f54d54,0x62570db12ed06a8338,0x112d8f55f5252add57,0xd4d3558c89362d4c62,0x9e3aa2b864a80e3866,0x8fe92538618f84b492,0x1042a70c333fe7fea9,0x785b14904ffa486246,0x877d7b152861ec7a7,0xa4ef686a7784095a3,0x52c618840b62779de1,0xd45a1091ab42568db1,0x9de109116036c54e1,0xa78ea8e046554204b3,0x63d0d6216c5a12b874,0x43253467995c388c0c,0x59a9a33cfefa916]) (by decide+kernel)
def stopd6_39:=stops 40 [0x7278027293c9c6009e,0x13a49e0059e4f004e,0x5ed91bca824c019e,0xe4f0428027860c013c,0x978c00978c009f002c,0x93cd800699bc16200,0x26f15626f11426800c,0x10036c75c10036db62,0xb85c1b60103836c804,0x209c1b63ae09c1b608,0x40860c01b481c13640,0xda0080a1b410a0801b,0x69c60400db040059c,0x34c2c410036e3020,0x69a340105636c2c41,0x1408d360080db6c080,0x736810018136810018,0x601003641000c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 439 921 [0x84224263f54d2aa081,0x10d7a9196c225b1aa0,0x8870896c6a8214a59e,0xedfb7f683cf154302d,0xd50776039b1b7edf18,0x4487a03a1ea42443,0x1e2c36a55f0c4210e7,0xd11dc5874149782f16,0xe1e902fe1c5878b0c3,0xdbf425fc25fc2c8b2f,0xcee30dbdbb12e771db,0x2512da0865e9308718,0xa1690f4c453d7614c4,0x43bd010e7407b6c247,0xc4e5b0f244421e0048,0xf50045fb429686294,0x2c5fb42d17e1021ea8,0x439e02fc5fb02c5ff2,0x25b7491a1a3d2471e8,0x7a48fa161eb06e923e,0xba48c3ca01e08e8579,0xb8cec79d8d29dbc647,0xf6fdbc3496e763b61e,0x3b7a421486d87ae036,0xec76c21ec0cec79d8d,0x7b42d8421ec84e763c,0x1ed00f600436edc6d8,0x860e861f621ed8a186,0x8042b8ba187c0ba186,0x742d8940c621e580f0,0xec43d311dbfb10f705,0x87862a83be01d188db,0x4a3ea6312ec43dd1d8,0x9961ee88bb765ccb6e,0x79803c4010f636edc7,0x4a1a1ea43de0303188,0xabe1ef80879a23d087,0x4b717310eda43d40af,0x1087aa038b0c21a0a,0x1f109887d087c203e0,0xf97f0ea8342b4b9886,0x21d300ed2e401a48b,0x60b0b90061f1890067,0x87ef0f7c54ee3e843a,0x9732c3d605f0e31ea5,0x421ed82f47ccb2e65,0x55d5d24494912babd5,0x3aa08631fbfef0f382,0x8c75eb89362d48c8f5,0x63da8bc7dad85f62da,0xaa8d4]) (by decide+kernel)
def stopd6_40:=stops 40 [0xf02001126d0200a0d9,0x639b4013b49e009d64,0x2ca0db3000b1b200b0,0x4496368016506c80,0xa6001ca9bbb001636c,0x86000639bc0141ca9b,0x80140639bc6000639b,0x27d3bc013c0140639b,0x1af374c00506e8e1af,0x163470c0e27f374c0e,0x793a6000d79ba60700,0x2c66e1827f274c0d,0x25e6c98111006c98,0x2264f0e002266f18,0x6cb506e8e00226a11c,0xf00e44780113506e00,0x7993c00b4c9e009e24,0x1221d21c0390833c02,0xf000224de001]
set_option maxHeartbeats 0 in
theorem stopl6_40:stopL6 stopd6_40:=stopg6 (stoph 278 814 [0xb49b1aa084646b1781,0x26d04212a3d0b62518,0xe8a1b2ea3f6d751f84,0x4e0e294976aada3b9d,0x63d1b631e3d07c8234,0xf7fba52109a77291ab,0x8fdb328e21eb81a7b5,0xf1fb621c3e601f2809,0xc9a1c43ac044d0e38f,0x18c6dc3ac0d07db458,0xaa0f9c5252da693682,0x43361458c3e7141f40,0x33701f28aa8849a1c,0x8c33801f30afbd07ce,0xd13433e0744d8fef45,0x4ca399468f47cca347,0xcc327fb330c7fa4aad,0x29451b69a4fb4aad54,0x8c018ca99c7da3e461,0x86fb1ed5421b47a3ea,0x7fb556d23d1e1f48a4,0x68f1875a021f402aa0,0x1a90843ab0113ae10f,0x48c64f0c1f0eb407d0,0xeac07b478c3109f43,0x31e3a4c3518610c5a1,0x4e0c95ab0fa8107c80,0xaac821a0898f436f6e,0x94131fe9077228226b,0x3683eb01f5820]) (by decide+kernel)
def stopd6_41:=stops 40 [0xbc9ea009ed800224de,0x72bc00ea93c0075441,0xc8af119109ee73aa39,0xa4fb668fe902749fb5,0x276916e98274b75c13,0x4895e60274bd6cf1fc,0x52257aa09d29139d51,0xeda23f9cca7d95e9f2,0x84c4b76d31fd709893,0x4f873c027fa07393e9,0x7393a1cf489f4c1ce,0x9c43a33d50e0e733cc,0x259a16a57852f22bc3,0x3f0218797a1425831f,0xc84941427c840a70a1,0xc84041427c840a1d07,0x484481426e840a12c7,0xd084047]
set_option maxHeartbeats 0 in
theorem stopl6_41:stopL6 stopd6_41:=stopg6 (stoph 64 943 [0xdfd5345e32835451a2,0xa908473e9743528c6b,0xaf06c1f600fb030799,0x2b0fb407da0e575783,0x4b665b42cacd4b0fb4,0xb4ccccb5c5af2d816c,0x1ddd64e9f]) (by decide+kernel)
def stopd6_42:=stops 40 [0xfea8105a9d6b82d49f,0x5a93e16a146579cd8,0x582f525827ec682ed2,0x82dec162eec102f49,0xd5c10f1ba10f403d6c,0xa0db0898f1ea103c4b,0x43c58db0f33c5da43d,0xcb2f855cf13e5263fa,0x27c384f13e52a3f9e0,0xba4b04bd8d0599e10b,0x7e96e3a760b7b061e5,0x5ed82c59a7fd82dec2,0x10f1da1066cbd0a7b0,0x10f1ba18610f1da10e,0xe420e997b63017a19e,0x12ac172125583]
set_option maxHeartbeats 0 in
theorem stopl6_42:stopL6 stopd6_42:=stopg6 (stoph 48 1006 [0xc19b14354ecc1624e1,0x5336c2ca537db3f67e,0x93d73e72db4161d65d,0x3e82db4961984732cd,0xa843a0b0d5]) (by decide+kernel)
def stopd6_43:=stops 40 [0xb07cd8d05c84b1a0f9,0x23ec17a12c163e4202,0xcbdb01465e899d82f4,0x49609d0892c1bb6022,0xd2f474ec17b60c3cbd,0x61b5cbd6d5b05ed84f,0x162e41582e53fec17b,0x9251e46421e1433e6c,0x121ed08c84bc78f908,0x224047919087a41f21,0x890f1646420799e3e4,0x82ae10f1ba10a4cbd0,0x374214a97a10f0659f,0x2ec21e10b37438421e,0xcb176b882c9f20b11b,0x8f08d9b6b8f1636c82,0x5d878962ecf0ed93eb,0x424a]
set_option maxHeartbeats 0 in
theorem stopl6_43:stopL6 stopd6_43:=stopg6 (stoph 76 1012 [0x70e76fbea2ea9fef56,0xd9386a9d93b37df3a,0xc9618ceb3a8429eb77,0x5b593a76e25a66d9d7,0xceb3fbef2fac9c21e0,0xd73e6cdb9f39cfa33b,0x6639caa362ccf364c,0xccd8ec10b]) (by decide+kernel)
def stopd6_44:=stops 40 [0x5d84c89297624a58bb,0x62f4494416e24a30e,0xbd0a710b27bc062f7f,0x41ea3829c41ce14ea0,0x3ca2ad20959363829d,0x5610e908f087d05584,0x34847861e82ac30e51,0x9c33f413619f289b0c,0x4c27e605195e126083,0x492063749047863b52,0x5da4d018db5c1031ba,0x70c4fa42c18db0f30c,0x7c384313e19618be15,0x323d57040c6a8610b2,0x1c287e041552f44d42,0x1055411f210e303742,0x11c608c840470a270,1]
set_option maxHeartbeats 0 in
theorem stopl6_44:stopL6 stopd6_44:=stopg6 (stoph 51 913 [0x65072611e328356389,0xf378ca0e5023ea9bec,0xa6fb394322b29901cd,0x2fd3c308be16085acd,0x58c9d3b4a687ee]) (by decide+kernel)
def stopd6_45:=stops 40 [0x241025ce90824a20f5,0xd74a26e5402edb647b,0x6d8f64920232c9482a,0x13e11f00af481524db,0x10324f55c11a1ba920,0x5704646eae08d0d524,0xd2b82323549040933d,0x251b26251724821299,0x704d06c920978e95c1,0x25241181ba482143f1,0xd24101084949041c09,0xf248202289c2e0808d,0x4c1190950b9080aa1,0xc092124107024a4904,0x212124101084a49041,0x22e490208b3a490404,0x40c1250b8202364c0,0x904045129241]
set_option maxHeartbeats 0 in
theorem stopl6_45:stopL6 stopd6_45:=stopg6 (stoph 284 1022 [0xd8c89ce6b74eed6aa,0x9ac12835ee6b770421,0xb6f04210ee16d04213,0xa1e9bab3070b1b4a6f,0x660843b87dfb0cc3ed,0x99bec3d361987db435,0x94739ac773bb735aa9,0x73f6ab5de087b861b3,0xfd948ea773be5836f6,0xe29efbaa30ef2f84e4,0xfd7356609d890ea833,0x2ceabd60ccb3cd59b3,0x5cec19fb0873fa3c21,0x73eb664ceaad8fae73,0x98ce66aad7566f67cd,0xcd5579d47ce73ae6cd,0x4a757a38e7af5b67dc,0xbd7198cadceaabd6ae,0x32212a394ea8cd679e,0xadceb67623eec9dcee,0xee08733d7efdf7043d,0x353535a9866b0cf8b3,0x28e82430f39ca66ed3,0x424]) (by decide+kernel)
def stopd6_46:=stops 40 [0x4d82024a4904045128,0x101484a49040481292,0x8202a894920920e924,0x4920950e9080aa1d24,0x9209d0125248202608,0x2080a0252482740490,0x246011d24820280909,0x4b8202424904480909,0xf95c10b1b211404b92,0x49b2602a4b909d02a4,0xc97ab8208d9b2b8205,0x838dd241070849420a,0x82b25a841c2b27aae0,0xdd082d25eae0838d50,0x25a84169107aae0820,0x74807aae0820d5082d,0xd5c13a1aab82743742,0x4806aae0900dd3100b,0x6dd1f570]
set_option maxHeartbeats 0 in
theorem stopl6_46:stopL6 stopd6_46:=stopg6 (stoph 286 1053 [0xe7eb55aad5081ae7aa,0xd5ad57cfac1a86b9a,0x7af735aad53bb5a33a,0x66dce835ce739ad547,0x3686b9fb835ce7ce77,0x8ef566eece1a94093e,0xc248b08129467399aa,0x66bcd8896c4cb281cc,0xfb99aa8e17558f9ae7,0x609c19f473ccee77ec,0x9474baa2cfad9f833e,0x775461dd333b9dff31,0xcc999dceff98ca3a5d,0xcee10d51c2e867167c,0x65d1c3b843d59f7192,0x21eecc996d3b843da3,0x66186ce1dc33e1cfb8,0xce54709d1db413d8ce,0xd1db453df7821ee186,0x951d61619c7ac76609,0xcd596de0cfa3f78219,0xa0cf9a16f47194a8b0,0x371d3319ca4be74584,0xbbecb309e613a3f70c,0x39433873ef632]) (by decide+kernel)
def stopd6_47:=stops 40 [0x9d09d89d2410e74e9,0x3a1076c9d5c609d486,0x4cc4fa409726c236f9,0x34f1481024ba4cc4ba,0xc4204084b9f2102048,0x84cc1027a840810973,0x51e252f98b5297cc5e,0x11e21020741e210206,0x9aa10204b1e210204,0xc7a841c22224a11204,0x45d84159107a841691,0xe9828caf08f4c57a69,0x808819642415691313,0xf86485195e90c449f4,0x8593e2aed09f481924,0x708dc65b846e12dda0,0x8439f0c93d4c4428cb,0x8dca5b]
set_option maxHeartbeats 0 in
theorem stopl6_47:stopL6 stopd6_47:=stopg6 (stoph 143 1092 [0xdc30d9ce6b74eed6aa,0xe7fcffdc1a941358bf,0x877ad351eda8f5470d,0x7ca57343da09df7ee1,0x6ee666f35aa9bac5f1,0xcddc9d39ca6eeeb0ca,0x9d3f699bb99bb4cddc,0x2bb99aa99b9a9fbbac,0x7b865043bd59a3f423,0xedac1e6e685b41aa68,0x5fdab]) (by decide+kernel)
def stopd6_48:=stops 40 [0x648519ce1023c324e7,0x42cf2f42240c935c20,0x708905ccdd08dce5e8,0x9327d40c7f0812620e,0xac842c9f157644fa40,0xb845032dce8420499e,0x94c9b903d84481266,0x286146558478a19569,0x91ca0bd2ed20a1936,0xa131483a51b61074a1,0x33ac74a0bd3cc20e94,0x42629250836e5080a,0x6e91ef34a10798495b,0xb1ee50659742af289b,0x9250569b61c3289b6e,0xbb3011432ee5085936,0x84a4fa6ef1edbb450c,0x4bd58f9097]
set_option maxHeartbeats 0 in
theorem stopl6_48:stopL6 stopd6_48:=stopg6 (stoph 62 921 [0x6111c33078829ea166,0x78c4481dcbc610c8e3,0xbdf3c8f0c0b6821499,0x5351ff2b83cd5410f6,0x96044a19112408020a,0x844e16c44d02260c88,0xc889e1b]) (by decide+kernel)
def stopd6_49:=stops 40 [0x97888cf309787ccf3,0x8eb09785fcdbbd20bb,0x7de2ac20ebc71841d7,0xf949789bbc1465584,0xd02123d017a5d84d0a,0xda142629076836c20e,0x680bd3cc2685078841,0xac26cd07ce80bd2cc7,0x2629340836f4080a33,0x826f368107984d9a04,0x1c3a09b0cbd05d0abe,0x27e040852df4085936,0x87b04085287b04281f,0x143d8214706f0410d2,0x44850de085041ec107,0x64bd082ce5ea4284f0,0x4ac20f5083ab1ea10d,0x224ac6e8]
set_option maxHeartbeats 0 in
theorem stopl6_49:stopL6 stopd6_49:=stopg6 (stoph 164 1097 [0x832ff1144472c45015,0xf114c462fcb187f114,0x14c356ad88a8383f87,0x2b8115008ac0455011,0x458022a8c88a423162,0xdc45b022d0ee116464,0xac45c1c227809556d7,0x7845d022c0d622b009,0xb094dd65332ff72c8b,0x11646baaad6bd796f7,0x8b63dfb11506b1955a,0x3845a0c11178373758,0xc45f022e01178708b6,0xc22f8e11742ca664e9,0xebd652afb1b7845f0c,0x590e8273437916d37d,0xc413d61184308c022c,0xda210a622308118008,0xc3d9bc35a0c216b472,0x40231862c462e2f5a0,0x117c46]) (by decide+kernel)
def stopd6_50:=stops 40 [0x2413e103f49f6c909f,0x82dc7482de407e93e9,0x8c041ae1073035e40,0x3905d2828be0842c9f,0x10a08f34820608da10,0x89050bb0821a08f308,0x428228990404503e53,0x1c234104341144c820,0x4143e8220287d04045,0x41c08a26520a17412,0x44808a234101141099,0x42021673e5202286d0,0x421ac823e42058823c,0x9310922b1f2110563e,0x19080ab084c420e055,0x236db482ec2240559,0xb08c101b7210176d92,0x3a3044da40480d]
set_option maxHeartbeats 0 in
theorem stopl6_50:stopL6 stopd6_50:=stopg6 (stoph 179 1032 [0xa1e0c6303ddc18da1e,0xb4a4da692f7b5aa51b,0x6941088ca33966aaee,0x9808363296da6869a1,0x604bfc467020e06611,0x18721641cc588ce046,0x841d02348611a0456d,0xc02358610783308d41,0xd20468023684eb2c46,0xcc237008441f09888,0xc210866088de18420,0x6e0235811a81104470,0x47201022388ce42044,0xcc23906102c308e60,0x8e0021109808e6040c,0x5da111bc042d17aa08,0xd388e8021c45b3632c,0xe81ac23b0088ea3ac9,0x4781c23b866e11d808,0x21984791d60f08ea38,0x88f2046f0c2140088f,0xe687b410]) (by decide+kernel)
def stopd6_51:=stops 40 [0xd846120db08083f4db,0x26c1480fd36d202906,0x7029079b0904d820fd,0xdb091a41e60a4083cc,0xbc4bb49209b09203f4,0x2ce3482ed166417721,0x98e905dc80fd26e348,0x9c81059c8105d8e905,0x8404c0422610702608,0x6c20e0421230417a5d,0x79841c094262907023,0x84c5202106d8e0417a,0x811760832cba080b60,0x4d8210b26c38411369,0x799369048c9f50504,0x3cc94cbb0f36f32ed2,0x1c1e6598e0f32ec]
set_option maxHeartbeats 0 in
theorem stopl6_51:stopL6 stopd6_51:=stopg6 (stoph 215 1065 [0x6a87bf1b377e3086a1,0xf5f803d61088e029a1,0xb45c2111c408ca03a,0xbe00fa61f4c311e41c,0xb023d028122079cf5b,0x611e86b6b08e429847,0xf81aac23d8d62398a6,0x43f086111f006bd088,0x4df0485188ce196578,0xecc111f83106311f40,0x812086111fc07f0f,0x2146d0890204530240,0x23f811e40448302410,0xa17161088a83a81842,0xc39bb224281210088,0x56bd62420115873309,0x2430e1218773090e06,0x28e12183308a604880,0xb308f418b96ddad624,0xc2430ee8ecc23d82c5,0x39efbec7a3f090e383,0xef6e5bafb1d887b10f,0xd0a5210b4da534d4b5,0x7c2448a4e328ee77d6,0x30091639848a077d54,0x70918048d0da12]) (by decide+kernel)
def stopd6_52:=stops 40 [0x83e43cc41661e620bb,0x8b0848cb05e97610b2,0x7165098a41c58db083,0xc582f4f3085941e210,0xc5216106d84d858f91,0x13619658ba09b0b084,0x82265e9610b26c384b,0x74224506e8410a0f50,0xbd27c2080bd39d2282,0x841db0f51017a5ba40,0x41db0424a107781092,0x89070841f30e10738,0xea1140639ea3842c9f,0xe354c05e96a10c0d39,0x541ea1070899ea13b0,0x506a844839422a102f,0x6f51ed20e0bd35c224,0x12082936902649b]
set_option maxHeartbeats 0 in
theorem stopl6_52:stopL6 stopd6_52:=stopg6 (stoph 79 1164 [0x8224701cd3a76d0675,0x7bf477e8ea2470e0cd,0x37da19c8f7699bb93a,0xc1b42bcb0f371c432d,0xb45d1e3b4350891e0f,0x17fbc198beb2aa718e,0x2fb12ca718f9bac5fe,0x3ca66e084650be]) (by decide+kernel)
def stopd6_53:=stops 40 [0xc374218997a10754bd,0x5199e9023c419e1126,0x810b27d41c415e9040,0x4f02727a8419d107a8,0x5313105b8420ff07a8,0x5d862620f5083aa20f,0x408fd821250862620f,0x360845426c10146928,0x1220f50847e20f6089,0x848220d78c20b708a,0x3a4cc20d708fcc20e7,0x29972dee3784507107,0xe4873a4da43a526cc1,0xa72e920a39369032c9,0xcb2e8384e9c9e1473,0x60cb2f851c32cba3a9,0x865b7c93c1c21964f2,0x39761c27524da6f05e,0x130a]
set_option maxHeartbeats 0 in
theorem stopl6_53:stopL6 stopd6_53:=stopg6 (stoph 37 942 [0x7b45dc31a131b57835,0x5734272bbd9eee78a4,0xed044d751f13e]) (by decide+kernel)
def stopd6_54:=stops 40 [0x2f870a627c38451c9b,0x246ff27d237e936df6,0xc17a5a330af48e024f,0xaf0c7e0e9862f426e,0x81862f43c426cbd09b,0x13618dd12109b0c7e3,0x857b828fa6026cbd5c,0x2bc456c17a62a3faa9,0x2550c5eccb05eb8388,0xfae9818dd1359818ed,0xe0839c4d6615e4aa3,0xbd253011d2ba613f3,0x54c0475aa98a0ed4ca,0xeb4d3011d73013a3ad,0x264eb983ca57aa9858,0xc54af553061ceb5530,0x1518a95f30]
set_option maxHeartbeats 0 in
theorem stopl6_54:stopL6 stopd6_54:=stopg6 (stoph 53 944 [0x426b6cdfcd0d5753da,0x6ec6a19d5ab9d6d1b5,0x92210f35b83dcc54ed,0x48866c7ce63b33f67e,0xc24888e2]) (by decide+kernel)
def stopd6_55:=stops 40 [0x8f930f0c5eae3818dd,0xc7c820af0c7cd82c1,0x7893e1e22365d85796,0x5c5831b6b880637570,0xf21876c9f5c23618db,0x57078863743c446c31,0x74878960c7c8645b2f,0x18b90f1805e920f104,0x84064a490e041929a8,0x9540c74ae0418d9240,0x280192925d01064a4,0xe2c18d924b81064249,0xe0a90c6cf40a90c7ca,0xd1590c5eae11b0c6ca,0x18dd1690c5eae1c18d,0xa0063757740c6eae10,0xf2601063e430ed93ab,0xc31762da18bb05f831,90]
set_option maxHeartbeats 0 in
theorem stopl6_55:stopL6 stopd6_55:=stopg6 (stoph 132 1006 [0x5dcd0f3372dc171cb5,0xf67ed6ec76b362c3cd,0x7acfd9849211fa3b33,0x124c3478ed6ee12480,0x63f43dc24a0ef478e1,0x211250470b3f67ed0f,0xef763844950cd1dbb8,0x1c31e387b849602490,0xf704224b08f1c207b,0x1f7476863c76f478e1,0xb06f0928067363b6fb,0x30f3d1e3d50ff1fe24,0x9220884970d3]) (by decide+kernel)
def stopd6_56:=stops 40 [0x3e4c160c7c82f018f9,0xc189ff05831f3f8b06,0x26044431f237618bde,0x9d31d831ba604bc31f,0x298264bbe418b7ec18,0x267f063e43ec61c31f,0xe949862f7f0c3863e4,0x4317a5a618bd293fc5,0xb3ab0c5ef82952f4a5,0x5b89aa8696e0942ca,0xc24e16e98a54b72938,0xb7155105b8e1552dd,0xa1ec10a70a1ec10a7,0x3850f63851c1bc21a7,0xe38e3035ce14107b0e,0xf31c2aa08f338c041a,0x320850470f31550420,0x42823851]
set_option maxHeartbeats 0 in
theorem stopl6_56:stopL6 stopd6_56:=stopg6 (stoph 44 1176 [0x8332ceb9c7f97aacd9,0x91e8f4cd73a8ffea3f,0x708dac723dc718c898,0x54df1946086698b5aa,3]) (by decide+kernel)
def stopd6_57:=stops 40 [0xe14708d08682385132,0x1410990e0470a26408,0x10898e0471822608e,0x841e60849441e608e3,0x85882dd2c4416e24a5,0x209c106b91f9c107b3,0xd12c5598b8fee1a3d9,0x2ac344415e38344af0,0x6015fd0344af0d111b,0x62e1a257ae0d123c34,0xa62e1a25ea8786895e,0x825ebce457a8786897,0x82a4bb249811d62421,0x9313e9a016e9ba16e9,0x6e15348bb240a91d6b,0xd642a156ba913f4a01,0x2065822100ebe80881,0x1702]
set_option maxHeartbeats 0 in
theorem stopl6_57:stopL6 stopd6_57:=stopg6 (stoph 63 1183 [0xca38c11cd313887566,0x755a3c7e380644b0d8,0x5b99a3c768f1c330f1,0x71cc21e9737311355d,0xb558782da0b49a7]) (by decide+kernel)
def stopd6_58:=stops 40 [0x2493023b4926044129,0xa0902a44129249811d,0x493604412924088144,0x4822150e924088204a,0x37570db93a48110608,0x924fae0c127492e0c1,0xda0ed93eb8c1c9f5c1,0x6c9f5c6124fae09327,0xee850be2438a1dcc87,0x76dd0b75c509e2900b,0xf4100b75cd89f6d00b,0x4604f921cc0cf5c809,0x333d7021067b0804ff,0xa1f4b814033c9540b,0x90e04512aa850ba248,0x740450fa2408a084a8,0xb8114368114807d]
set_option maxHeartbeats 0 in
theorem stopl6_58:stopL6 stopd6_58:=stopg6 (stoph 185 1186 [0xab3f67f5cfd8f58f1e,0xb559b394cc644a47ee,0xc6a39a67d54cda2e94,0xabea4a4573ce43522e,0x295b0e6d8b5b394cd5,0xa758c21f7efb71b425,0xe07dc0c2560cbb8186,0xbf6122ac66c33a0fbe,0x259a31ce58a51b1b0f,0x3c10b4b3b1842520c6,0xd9a31ce58a31b07d84,0x7f761fbf6d09443f7e,0xb7c62439edfaae6d5b,0x1432eb14a308bf5adf,0x4636de8792cd8a41b1,0x8b3664ccadfb7f39a9,0x1e8031cfa128c6d4b4,0x8433208740]) (by decide+kernel)
def stopd6_59:=stops 40 [0x48c9361c09236d50bb,0x79b6e808f324d8108,0x44065d9ae822edb028,0xbb193045dae6c08db0,0x24091926080dba880,0x80799204804246487,0xc5441176b812036c12,0x4d820b326c1540b336,0xaa083ac702a875b0a8,0x5d8a8d42eea0ee9760,0x5993620f50bba8406,0x260210b243813042ea,0x4c201b7d013036c90,0x4381284a49181c0929,0x8e0500eb1c08564eb2,0xad70210658b4821075,0xac9086823ac9042823,0x2410a08a254490143]
set_option maxHeartbeats 0 in
theorem stopl6_59:stopL6 stopd6_59:=stopg6 (stoph 209 1201 [0xcfd906616954995f62,0xf7fefa36aabeddc555,0x9f7577fd6b3084331c,0x7fe41e1ce33af0e6d1,0xab56117620ccf30be6,0x2e2fd0f53998bbde10,0xc084004203cfa12a06,0xfa2fd6dffbffaaeaa,0xbe538d88419367ac54,0xaafb3714c30cd5fcb2,0xdb925557c822e530e,0xb0cc731717ea45c253,0x82d5ab4c594a30855a,0xc795cd8a41b7b2d59,0x6dbff7fe72518cb36e,0x28c619937aac99b33e,0xffcfffb4508f25e8b2,0x94032887dd2accbaac,0xb2b5679ab4ce73e4c5,0xdb982f7bde4f8cf71,0x27b8c8f9190b86a44f,0x11726a93e3a84]) (by decide+kernel)
def stopd6_60:=stops 40 [0x11470851210d04512a,0x12a850ea2480a1d448,0x2045202544ba022895,0x24d901d64970228851,0x649b740491926d50eb,0x9235d0475926c0a024,0x497360485920440675,0x867ce9240867d0252,0x32608eb2408774eb24,0xc930406592a880eb24,0x90241012325d012048,0x42a208eb24b812042c,0x5502cd0b240841ceb2,0x30a865920416665920,0xb055201d7d01543ac9,0x7582a8e1e75ae0550c,0x7582a83ba758245da8,0x7582a8406758a882a8,0x7582a81666582107a8,0x12151a87592a83ba]
set_option maxHeartbeats 0 in
theorem stopl6_60:stopL6 stopd6_60:=stopg6 (stoph 304 1214 [0x8448b86a55262806d5,0x299bdef784294a0030,0x664490d431084a11b5,0x62906d9dad5086659a,0xd9aa998c486b9ce97d,0x28d8a31b4998a61845,0x9948364cf2c79ae6c5,0x2cc24109443ea48aa5,0x56b558998210cc89a1,0xab566cc1990e61a8e7,0xbb59bdf90ff2194a66,0xcfcd59d6b3609cc773,0x66d65cc216a966ddd5,0x550c210cda1440659a,0xf98736fcfbb3a92fac,0x9e61ecd3320f5433ec,0xdd9a4aa117622a0619,0xbc2ad5d45c2122a06d,0xa062e2fd0f52b4b177,0xeabaab5615cc2ac212,0xb3150308c17661ceb3,0xe59bb329c6c528c995,0x399966328a6186739,0x1905aac212907dc443,0xb2be898ea117e2fd13,0x5c54ab9986a528ebf9,0x5d51918435094e3603,0x9e6b9ab5610bdef7b5,0xca71d4816dc12a07d0,69]) (by decide+kernel)
def stopd6_61:=stops 40 [0x2420f50eb255080ceb,0x97404c10b25502cccb,0x18e80929240984042c,0xa0045a53d01403ac9,0x8e81527cae0500cb24,0x76ae3038dd302b25e9,0xe506e8aca82f490850,0x833d7282760282f570,0x8c74374c0b497ab870,0xc32e017cba00459bab,0x5cbb0e1804f8a3c02e,0x4b903ac25e9176982,0x980972e425e9103ad3,0xe2073e6a45ba6cc5b,0x16a6330e3d4c662f73,0x62f98b7cc3941ea633,0x73a60812df31cd96e,0x40901]
set_option maxHeartbeats 0 in
theorem stopl6_61:stopL6 stopd6_61:=stopg6 (stoph 112 1226 [0x48b84901b72484e115,0x8f184227081380343d,0xc470d88c1ab525b52c,0x80c2680cb09a604ce0,0x65c450d84d40468c4d,0x271022871e39163228,0x601344709c439a1644,0x819123ee90e65d5626,0x626c05626a8af342c8,0x47ef37707889652ab5,0x27108f1f83dc440c86,0x88bbd9ece4e547668e,0x198b8e535]) (by decide+kernel)
def stopd6_62:=stops 40 [0xc954204b70812ca0f1,0x44bda41a257a60d12b,0x8b4a82f6906897a983,0xac6cc1103acc088876,0xad3020ed3ac10da903,0xa5f263ad2f93020b73,0xebe916e982e4bda475,0x89f4c7664fa63b12dc,0xd261316a61317a7674,0x21bd3aca147f300881,0x1d650a3ba62852dd30,0x92075a60548eb05488,0x220952620504758231,0x1294c088144a930818,0x698110ac94a60b9044,0x981104091b64c08824,0x881af9d68f20881d6,0x4c74a5da604418216]
set_option maxHeartbeats 0 in
theorem stopl6_62:stopL6 stopd6_62:=stopg6 (stoph 70 668 [0x9ff2e5bb9ba3c766ee,0xe301e38a9473ff1cff,0xe7225284e301227284,0xc804e302720eec9dce,0x4ec27308e27282ed09,0xa04e80c27381288476,0x25206128c09d22389c,0x13a713a809ce04e60,0x6184ea0253013ac09d,0x9d]) (by decide+kernel)
def stopd6_63:=stops 40 [0xab17a98a17c2ae989f,0x9813e99016ed9316e9,0x4c08a1f49840c11f49,0x9a60558f94c17208f9,0x81b6981203cdb26047,0x27475a61c08eb4c09,0xf53087473a61052ed3,0xcb2075520cb2f936c2,0x8a3d22ec1782074820,0xeb0e10440cb0e1a44f,0xd9d650b48b7054822c,0x825440a0a91d608811,0xac15220512a1030548,0xa41107133adc441103,0x2a442b2521720a9104,0xa4410246d815220918,0xf48a17c0a910608582,0x149813eda916]
set_option maxHeartbeats 0 in
theorem stopl6_63:stopL6 stopd6_63:=stopg6 (stoph 67 1186 [0x9d82ad1e3168b362d1,0xaac27688ed1db871b0,0xc184ee1513b409d819,0xe138c36c03613b8094,0xc80ffbc8f714f91ee6,0xcc4f370693fe7fd389,0x9de13b13c9e27784e,0x462278013c0]) (by decide+kernel)
def stopd6_64:=stops 40 [0x982a450fa1030548fa,0xd1dc0a93036db02a47,0x8cf2d91fced47f2051,0x8144a8820287d1060e,0x563e411028e92a5408,0x67494aa0442b252410,0x22d92ec11da9760885,0x540883042c830406d8,0x11016d3ac11060e90b,0xc902903a45ac1103ac,0x820287590290407585,0xa0dca54088140f94a0,0x8502205034d2a0440,0x40e92080a1d4088147,0x40eb042ce40e9046c2,0x80eb044ae40eb0476a,0x12075822d92075b620,0xc8722bc83040658218,0xfc1825eaa5112b]
set_option maxHeartbeats 0 in
theorem stopl6_64:stopL6 stopd6_64:=stopg6 (stoph 133 1260 [0x976fd72cdbfd9adf66,0xf5cc52d9ab913c4662,0x4f109d389e43314bdf,0xf04a9cfac4f2789e40,0x21ca036248c649e336,0x2123288d9318b3052,0x51250d984f40d089e6,0x4f701089ec1ac1e44f,0xc1b113cc0424525184,0xa068c44f801029489e,0xf9b472da113e046227,0x45a113e4048b6631aa,0xf1cb2e85221a52318e,0x5b42920fa14847f7fd,0x35a511b557368c]) (by decide+kernel)
def stopd6_65:=stops 40 [0x3fa3286493fe0304bd,0x4a2657a3384993ee2a,0xa3f98ecc8ddecc89f5,0xf28a942f860dc13c32,0xca17c5be509e2832a5,0xe701f24f28b942f865,0x4f0428dc97ca3250b,0xa1ca13c5b650be0857,0x3c21a1a65f16e942f8,0xf285e0ef942f9c0699,0x5c251c1bc76e509e1d,0x40251c1bc3ae51c1bc,0x38a1dc60a17860a17c,0x1dc19a50befc50be54,0xdcb547ff050be2821d,0x233a2dd5462de30e2]
set_option maxHeartbeats 0 in
theorem stopl6_65:stopL6 stopd6_65:=stopg6 (stoph 145 1094 [0x87c17efda70f5435e,0x98245a1c4fa1188431,0x84fb0d8840f113e864,0x913ec25216a621c3c5,0xd29af0618842230028,0xc223b40c3c44fc019b,0x521221c4fd11127408,0xfc027f06c420713f47,0x34a63d489fc0219bc4,0xf16ea6b91ab8c4ae4,0xf6fb66f291b7edf884,0x48e2dfa469085318db,0xbe2d10844ff09fa47f,0xbc3140036398940e19,0xa040bb96280814046,0x6697f6140c33]) (by decide+kernel)
def stopd6_66:=stops 40 [0x12de328d96f187649f,0x26718b78c6b65bc627,0x24bc62232de305196e,0x2f4c562f49cc7f8c3b,0x3e5ae3f866d62f7f56,0x843a39db182f4e8db1,0x9819e61813a61813ed,0x9e19ac09ffcc09f543,0xec089ff0c09f6021d1,0x8dd546011da6056cbd,0x103047c02e45798ec0,0x7608b7c9b0432a5d98,0xf045c9438226c21501,0xa4051c1b608edc9b1d,0xa04306e0da1814050f,0x450654fa04a2a50f]
set_option maxHeartbeats 0 in
theorem stopl6_66:stopL6 stopd6_66:=stopg6 (stoph 160 977 [0x1410317f0d43a60c21,0xecc2810a8a0c022828,0x5fc228382fec28182f,0x8a120212fe28402fec,0x86571865718450a039,0x71408705eeddc23180,0xfdc23206628a06193a,0x91dd23142c67b1085e,0x6fa14300a181b1cc6e,0x9c5021dda70f4e1a3e,0xa8dd23ba4628584e,0x158a020bd8a1611e28,0xc976b34b234d88a18,0x1a03dd0aeafc9021ee,0x1e49114344622fd88a,0xc36216c45c5ca47bbb,0xb108450e0109d630f6,0xc6228806c450f11e85,0xa22050f1926d7876f]) (by decide+kernel)
def stopd6_67:=stops 40 [0x1834050fa045be50da,0x5170450fa1970450fa,0x40503e4fa04e03e4da,0xa086e4fa04a3250fa,0x8b6ca1f410a09c1b41,0xa80a1e410a80a1f40,0x8b74a1f450e08a1b41,0x80d336843410699f40,0xc1143e90140d33e813,0x50143c877c1143e077,0xdb9436811ab943a843,0x3a943694750143e811,0x1c1b408b84a3846812,0x708d0eb8228e11ac45,0xa1f480a38368804114,0xa1f433e80a1f48ee80,0x50f23b94050fa5480,0x80a083c9014107d0e4,0x95180450f83008a1f4,0x5f8a1f4a870228]
set_option maxHeartbeats 0 in
theorem stopl6_67:stopL6 stopd6_67:=stopg6 (stoph 336 1298 [0x98e76f96718d4207b1,0x4adfb7e31c706d9c21,0x4ac184624730a42d4e,0x8f8a1f143a850971e8,0x5d096c19dbe39dbf8e,0x37c28838d6dfa845c,0xd7b1b85d63e4b2b871,0xce311cfa98c40901d8,0x46e96cd157ec435570,0xf5cf255ec4338c45d2,0x8bf23574a4330845ed,0xd4bec3576a6421a531,0x1f63c70f8e1d55d296,0x231bc58676f8236235,0xf636fdbf5091c9021c,0x5b45bb6ff636fdbf1a,0x19663ca69b735891be,0xb1717091ce6df6e480,0x4213318dbf18b45edd,0xae7219e7296db191cd,0x5354b4290cda148429,0xfa9ccdaed292a5f6dd,0xe002f0496718dbaac2,0x202f001781e750d405,0xced96610c535b610d5,0x664b8ee60480ac4333,0x7c3044c4773205c4a1,0xb6fc62c4bd05843d8b,0x86acda0b660d6310cd,0x32df191ce5b6fe6dfc,0xa9ed8e69edcfe2db2c,0x1717de879ca0c3ec59,0x42079af735cdbe5221,0x26adbe3981d22b9]) (by decide+kernel)
def stopd6_68:=stops 40 [0x7408334a1f42da50ba,0xfa045043a4a85aca1,0xce80bb2d5045d82f05,0x8f38c3811e71901762,0x1083ce3027479aa8c0,0x76411371876411b718,0x3022713ce30251b3cc,0x4ce3023ce31ad823ce,0x3022233ce3020a33cc,0x5058823ce30ec8234e,0x8824613cc2c41083cd,0x9c5cf31350b1047985,0x2b1e633e82b1f21620,0x273045da0ac20f31c8,0x8f9719045d980558f9,0x9c6cbb16dac5d82fd5,0xc5aeb17608336b1f20,0x8db257405d822d72e,0x3a36c]
set_option maxHeartbeats 0 in
theorem stopl6_68:stopL6 stopd6_68:=stopg6 (stoph 134 1265 [0x22ea6312cd2a975ba9,0x9121922632cdbe2978,0x5321ccc298814c035,0xf32c21e6614d030a66,0x68bb422980085a2ed0,0xa6e05360c29a80a223,0xfecc298843c629c008,0x114e80a7205321c4b2,0x421fc53c1dd0c53b0,0x29f044461093c314f4,0x9c21dd87bb0f816102,0xb3cc9d0e18a80053f0,0x7170fe1ff39f45e799,0x5320cd9cf63c531011,0x98b1ecc9d38a660988,0xcf92dac4fc78a680]) (by decide+kernel)
def stopd6_69:=stops 40 [0x48db18047cb64020f3,0xd246d85b4bb54d8702,0x6d8c0b0406db60421,0x64d8cfb0406d823634,0xb0406daa6080db046c,0xc100836c73040699dc,0x6c9804c0db608041a6,0xdb543813042cc0260,0x9ac0db602da4d82fcc,0x6021d2162d6c09b041,0x6601283e4178606d82,0x11b6601083ac70ad97,0x3856cf9ec089bec38,0x63b0e048c980420e93,0xa4c0ad9726010ad9f2,0x1b26010459d2a8c023,0x2fc758e05e0eb31d81,0x71d16d2ec1722ac70]
set_option maxHeartbeats 0 in
theorem stopl6_69:stopL6 stopd6_69:=stopg6 (stoph 250 1345 [0x6618669d39553e7b39,0x9036320658b37f2b8d,0xffcf0c0b699ba16109,0x4218c7bbff396effce,0xff9cd3db92346d96ec,0xf3940c6117ec599bb,0xb1681d22baf5c62dc7,0x19e5061e6b9cd73bfd,0xe6996d1718156d5dfe,0xeff0cf39edbe8bb2bc,0xe1cfb21ab35739ee6c,0x11f0417a0cf873ea8c,0xee770cfbdfb1709acb,0x219a48b78247aa59e4,0x325f06679f583af767,0xf3d793c5d6b8cf3d8f,0xd7aeb2fcbf5e6e73e5,0x29097433973ef187da,0x41d577b39acf5a74e3,0xd65f74bf2fb73f20fe,0x202ebbb2773b9c884a,0xf8b71f7bf7dd99ebed,0x88f9649c9e73866b4c,0x273578fdcfb8]) (by decide+kernel)
def stopd6_70:=stops 40 [0x16b0420eb0419a20eb,0xb16b7212ec5adc7cbb,0xa0f91c7765d82e420e,0x7b1626fb0e2c6d982c,0x31d8716464c0e3bb3e,0xf931d8b1b260eecb9,0xe420eb2dc8ab1132ca,0x831cdd3037618e7e16,0xd417a226a031cfc31d,0x7c981132f7b2827c6e,0x6e9812f507c9811150,0x61a727fb28274c7650,0xcc0ebc75f61c2226df,0x827cc6c2f7b0e12f36,0xbec2224d8e23d27fb0,0x91e8bfd84bc9b3178a,0x98ec34e6e95d981c6e,0xc761c2228c]
set_option maxHeartbeats 0 in
theorem stopl6_70:stopL6 stopd6_70:=stopg6 (stoph 158 1332 [0xe9f9b89e44fab71ede,0x6bdf0a9e3822a78664,0x37c2a78e63b9dc9c1f,0xee4e0fb413df799bdd,0xc6a78f88ba9d5019dc,0x5307d9ee0a9a3aa653,0xee154437045500d1e,0xc1e15480aa03bee2a9,0x4702a9853468f68bfd,0x2a80e2907af58a9e05,0xa0fb8aa80270aa233c,0xa98a15203785521c2a,0x55012bbac9b1843742,0x9343e4fc2ab0ecf685,0xee9d38aae0eeaf9c3b,0xab038a7bee15601dc,0x8981d2528f4793236d,0x1c2a802907d4a0ea]) (by decide+kernel)
def stopd6_71:=stops 40 [0xc761c25e8c981d78e9,0xe9ba63916a63b08374,0x297263b3919ba60711,0x2bb304e861982b4c39,0x3a63b0889b26050cb9,0x4c5e2a4c5e2e5c9cc1,0x5e180992e4c7612f36,0x84c13a6051cb930196,0x9823d274c761af3743,0xc5bf8505e98eca3e6e,0xf2505b8efca0f52551,0x5a92a8e507afe505e,0x8efc20e7255505ef25,0xaf1c133f8eb0fbe457,0x2679156133c8affdc8,0x8afe4e52578c3f22ac,0x3929095e8c7c]
set_option maxHeartbeats 0 in
theorem stopl6_71:stopL6 stopd6_71:=stopg6 (stoph 118 1361 [0xc5591dddfbd53a7e91,0xf554e57467d515647d,0x2827bee1ffdf95f7fb,0x4e523d1e5d0dbdd365,0x8c526bce7b8267924,0x2a0e1d27c8ab6222ad,0xe0cf40fa0b50c0f501,0x80807d06cfbb29f22a,0x80403e81723ee4e2ae,0x42af0e29efa07d0157,0xcb113e523d1e5c0db,0xd1c677dcb71aca6a3c,0x2d23e937763]) (by decide+kernel)
def stopd6_72:=stops 40 [0x22bf939695ee57c8af,0xe63c8afe4e5e57a91f,0x65ea91f22df929096e,0xf17a133f8c6cf9fc63,0x518264f3d9f841ebb3,0xe19bb041ea19bb0bd5,0xe457f20d92bce6c416,0x5fe3915fc8354af089,0x21392bf6722bf90459,0x95e21cccaf20fe457f,0x887477087352bc418a,0x8874678a3887475865,0x3f10e8ee10a2657870,0x7fd9c8b724110e8cf2,0x7c5123ef82892f4a24,0x1965f120f827fc11f9,0x1c3b09fd8]
set_option maxHeartbeats 0 in
theorem stopl6_72:stopL6 stopd6_72:=stopg6 (stoph 37 1375 [0xe199156f1755754f52,0x752aabaa7a92ee362f,0xcc7322ccf34cda555,0x3bbb12]) (by decide+kernel)
def stopd6_73:=stops 2 [0x19b60459ea513b0bd]
set_option maxHeartbeats 0 in
theorem stopl6_73:stopL6 stopd6_73:=stopg6 (stoph 2 1384 [0x675]) (by decide+kernel)
def stop_d_6:=((((((stopd6_0 ++ stopd6_1) ++ (stopd6_2 ++ stopd6_3)) ++ ((stopd6_4 ++ stopd6_5) ++ (stopd6_6 ++ (stopd6_7 ++ stopd6_8)))) ++ (((stopd6_9 ++ stopd6_10) ++ (stopd6_11 ++ stopd6_12)) ++ ((stopd6_13 ++ stopd6_14) ++ (stopd6_15 ++ (stopd6_16 ++ stopd6_17))))) ++ ((((stopd6_18 ++ stopd6_19) ++ (stopd6_20 ++ stopd6_21)) ++ ((stopd6_22 ++ stopd6_23) ++ (stopd6_24 ++ (stopd6_25 ++ stopd6_26)))) ++ (((stopd6_27 ++ stopd6_28) ++ (stopd6_29 ++ (stopd6_30 ++ stopd6_31))) ++ ((stopd6_32 ++ stopd6_33) ++ (stopd6_34 ++ (stopd6_35 ++ stopd6_36)))))) ++ (((((stopd6_37 ++ stopd6_38) ++ (stopd6_39 ++ stopd6_40)) ++ ((stopd6_41 ++ stopd6_42) ++ (stopd6_43 ++ (stopd6_44 ++ stopd6_45)))) ++ (((stopd6_46 ++ stopd6_47) ++ (stopd6_48 ++ stopd6_49)) ++ ((stopd6_50 ++ stopd6_51) ++ (stopd6_52 ++ (stopd6_53 ++ stopd6_54))))) ++ ((((stopd6_55 ++ stopd6_56) ++ (stopd6_57 ++ stopd6_58)) ++ ((stopd6_59 ++ stopd6_60) ++ (stopd6_61 ++ (stopd6_62 ++ stopd6_63)))) ++ (((stopd6_64 ++ stopd6_65) ++ (stopd6_66 ++ (stopd6_67 ++ stopd6_68))) ++ ((stopd6_69 ++ stopd6_70) ++ (stopd6_71 ++ (stopd6_72 ++ stopd6_73)))))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 stopl6_1) (LevelN_append stopl6_2 stopl6_3)) (LevelN_append (LevelN_append stopl6_4 stopl6_5) (LevelN_append stopl6_6 (LevelN_append stopl6_7 stopl6_8)))) (LevelN_append (LevelN_append (LevelN_append stopl6_9 stopl6_10) (LevelN_append stopl6_11 stopl6_12)) (LevelN_append (LevelN_append stopl6_13 stopl6_14) (LevelN_append stopl6_15 (LevelN_append stopl6_16 stopl6_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_18 stopl6_19) (LevelN_append stopl6_20 stopl6_21)) (LevelN_append (LevelN_append stopl6_22 stopl6_23) (LevelN_append stopl6_24 (LevelN_append stopl6_25 stopl6_26)))) (LevelN_append (LevelN_append (LevelN_append stopl6_27 stopl6_28) (LevelN_append stopl6_29 (LevelN_append stopl6_30 stopl6_31))) (LevelN_append (LevelN_append stopl6_32 stopl6_33) (LevelN_append stopl6_34 (LevelN_append stopl6_35 stopl6_36)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_37 stopl6_38) (LevelN_append stopl6_39 stopl6_40)) (LevelN_append (LevelN_append stopl6_41 stopl6_42) (LevelN_append stopl6_43 (LevelN_append stopl6_44 stopl6_45)))) (LevelN_append (LevelN_append (LevelN_append stopl6_46 stopl6_47) (LevelN_append stopl6_48 stopl6_49)) (LevelN_append (LevelN_append stopl6_50 stopl6_51) (LevelN_append stopl6_52 (LevelN_append stopl6_53 stopl6_54))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_55 stopl6_56) (LevelN_append stopl6_57 stopl6_58)) (LevelN_append (LevelN_append stopl6_59 stopl6_60) (LevelN_append stopl6_61 (LevelN_append stopl6_62 stopl6_63)))) (LevelN_append (LevelN_append (LevelN_append stopl6_64 stopl6_65) (LevelN_append stopl6_66 (LevelN_append stopl6_67 stopl6_68))) (LevelN_append (LevelN_append stopl6_69 stopl6_70) (LevelN_append stopl6_71 (LevelN_append stopl6_72 stopl6_73)))))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:2922=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 436 436 2922 0x1fffffffff 0x2000000000 (ofL [0x2000000001,0x8000000004000,0x10000000,0x40000000020,0x100000000080000,0x200000000,0x800000000400,0x1000000,0x4000000002,0x10000000008000,0x20000000,0x80000000040,0x200000000100000,0x400000000,0x1000000000800,0x2000000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=2922) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x3f3242187f228430fe,0x858fa844061f81210c,0x86083f8742187f421,0x3089f5252c5db9b8ff,0x3a8fa5d88ea3d97636,0x5f88e962ec47411762,0x74417e23a38b711d1c,0xd8fee723f88e882dc4,0x3f8d88be23a3624fb9,0x8e1792fcb0bc976e7a,0x1bf2edcfc7f102f25f,0xfe37e20b71bf2c5d82,0xe8708bf3bd2c5dba08,0x85e971c227e129397e,0x694115634a18bd1a50,0xb8c5f5271fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 514 436 [0x30ee72b9a1f0f6eed7,0x775826ba9ca19ccddc,0xb9babcdc5ccdc92db3,0x3918c71230a5182478,0xd2253a766ea42276a7,0x4652417a0d04e1b4e9,0x425299aa93d86c60b8,0xc865299ae5374d840d,0xcdd68e35ca66092f54,0x568e4b840d4252bac6,0xd4125ea2e5299a6533,0x699bb9aa9295e74c72,0x38e4b294d46516694f,0x9889acdaad52ba964f,0xfb96ce42515a7ca5cd,0x6ea52821ee69aa9b94,0xf9687b94a5b394d328,0xbcfa6f33d86c653dde,0x16fc07fda686a821aa,0xf861361ed75ef41a08,0xe7d7bbe66eaa730844,0x9ce623248f5ee59d52,0x4ccd4f4dc207b94e52,0x2aa2266ad5252cc713,0xa087210a1327293af9,0x528204251465945294,0xd4e4d28a27aa66a18c,0xadd4d274eda2977fb4,0x4cd527471867ca697,0x30c4b69a999247a16d,0xed3261f0faa6a6ed35,0x846504484a0d04e1b,0x938bdccddeaf3436d2,0x8a476ec7ef54e6bc7e,0x2c6086bd67e52b63f5,0x58c608ad6316631a61,0xda3166ee6e94c56c31,0x39f04094f85ddd258a,0xdf8acd84d8526b0cc2,0]) (by decide+kernel)
def stopd7_1:=stops 40 [0xf5d14775291dd4a47f,0x110c976e8e3f843372,0x89f2192c5d822192ac,0x92a11f211d24bd490,0x3e4202847c8485a0f9,0xd08f5083a11fa12116,0x121083d4242107e841,0x46ec208b2f423e117a,0x8b063e66422f42248,0x7eaa8418fd1d0831fb,0xe117b084063f610674,0x7fd2117ef21163e43f,0x7e9a117eba113f0a01,0x4d08bd4d0881fb4a11,0x3a4142207cd28440fd,0x8440b1f20a110]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 469 452 [0xc67c66fc2e8af232c2,0x22bc8dd28c66fc2c8a,0x33379ad5433594a52b,0x294c529624a5862467,0x91289ca7b949451213,0xb18653439c91773d64,0x4f81590fa46189ca72,0xe1b66689ca52530cc9,0x9460b84652417a0d04,0xddda66aa386f3f84ae,0x66aa386fa1ed37f6ff,0x192fda4e9db410d8ca,0xd6ed0c0d4253324a66,0xe9db450d8caeb1b374,0xe382b14a66192fda4,0x2d897da07243681c80,0x81c8140e50ed335531,0x5107201631072c5376,0x940e40eb039a281cc1,0xd364ac7f329816c0b2,0x2ff73ca17f688bb4d8,0x21aae9b3959ff3f8be,0x4598245ad16aa086a8,0x370f620e70a17c598e,0x376669bc634cc44cdd,0x39e2a8bbf7e3c74ed6,0xdd81d00c2f60738130,0x498dc1d11ae52838e0,0x6503a635d81d211a6c,0xd89ca185da5916d359,0x4c987c3ea9a9bb4d4c,0x1194112128341386fb,0x2626a2059313553482,0xf20583a82a3b253da6,0x3aa231178bfb1fb42,0x2075c245e2f1910758,0x22991697523281d51d,0xae281d40922d268631,0x3302b21ff8d0f8c083,0x4940eb0e9376]) (by decide+kernel)
def stopd7_2:=stops 40 [0x3ec142107d8e0508fb,0xe38bf845841f63a116,0x8fd1c5ca5f9738fe5c,0x742507e98845e981d0,0x7f543a11de3a1083bc,0x8be74b1fe17e2f5204,0x843a3bc336117a2f70,0x20bf3651fcd94417f0,0x26117c1130841fc8fe,0xbf483185f9218c2f82,0x28b2fcd9c613e90a30,0x30a2cdec85165fa2,0x52ff20ba97e885d4bf,0xf185f0ba80186f6e17,0x7910b796e885bcbf0a,0xfc60b7863f400c16f3,0x74d1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 411 472 [0x493553469ab24da6a6,0x4d4dda6a68d64aaa31,0x54d1ce6abda8c524d5,0x6ae87198feb3694aeb,0x3ddee129aa8aa93e9b,0x6759225b549b410d5,0x2594a2e5d1461ba66d,0x59b563fc7fda6495dc,0xba922ca78b229c2f2c,0x285e70af3a689ca621,0x92c484a662bc36d123,0xb430ab3ed04494adae,0x8b067d26b0ca089297,0x17b84a24a4e1b2494d,0xcfe6528c4254e63282,0x5264b4a7b3345b6259,0x3205c7b8a24e174d8b,0x6d54272aacc913ea63,0xda6eddd529b9b8ce66,0x877095c6e6f5ee64e9,0xdbcccda4cc292abd53,0xf0e7f737a8e78fa75c,0x3a4cda16a6b9a5252d,0xa086822433086ca24f,0xcf4d8dcdd3a7f7eead,0xbf18b7dd59becdcdda,0x6cf3e9b196f3a6cafa,0x4d8426cdbcb66cd966,0xe985309b2209b09b0b,0xceaf51e512509eca75,0xe113773959c2517b38,0x92cea8a261e10dddee,0x3328732b6751955a18,0x14a31210a13]) (by decide+kernel)
def stopd7_3:=stops 40 [0x62ec10b7976085bcbf,0x74580bf16f105b8b79,0x883b4bf4590bf4580b,0xd72fd106e97fb9117e,0x1110c3f5100186f220,0x7ea27830fd088861ea,0xb1f68810c3ed11018,0x860d597e2ba30bf443,0x20a52fd15a2fd10027,0x4445b84445fa23c5fa,0x2785fa2385ba2385f8,0x2205fa2885f92445fa,0x9125fa2645fa2685fa,0x17688117e8922cbf44,0x88b1768b817e881]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 465 494 [0x2bdcde94d3462cdd56,0x7e3da9a2896e3dbaa1,0x9d38ca09eda2e9efbc,0xcffaa4ae96bcd4e912,0xc4ebeb94acf8fd739b,0xab9e3b78b5d7a8caa8,0xb92207cab9cdebaf1f,0xc967bab1fb3e3f9cde,0xba52f5f5ead5a86592,0x902c897478ba4859b9,0xf1ccb3bcf33fce1ff9,0x87d6be7ab61b69c7f1,0x5aace98530e719af0f,0xb5f5df3d72962faa45,0xc36d9a3e8e6b2c5b6,0x755336ebb772e71ce7,0xc79a7ee0cdbb933c7f,0xc59e48179207dbc6fd,0xc7e73e1cfba31f7edd,0xfae3f5c7ea13efae83,0xe3f5c7eb8fe3f5c7f1,0x26ba679f5f3e73737a,0x737a9bd4dea6f5cf9c,0xe7645ddd997537a9be,0x7b3fdfb345d4aa59f3,0xa769bd52f5d3637376,0xe116d5ee3259a2eb8f,0x7ab6c36d87c19992f5,0xa345a3ca563f56e373,0x9ccdafdddf6735966d,0x345a3eaa129b8d1751,0x8b22626ee325f7861b,0x75c8aa6f9db8c17aed,0xc78b07ca255ce6f8fd,0x2e78ba91e2ebafae4d,0x2d363a59b9bfbf6d2f,0x5cdd8d97efdb1b9b9c,0xd16ae3f56ab67365d7,0xe51947347573066e6e,0x369c7dce68dcd1a02c,0x6cef9fe6e68dcd1b4e,0x9167baa748cdcdead5,0xd21712893a43e9d43c,0xb9ba32ce7df748610d,0xe48b3dc6e6ecf67f71,0x77ef]) (by decide+kernel)
def stopd7_4:=stops 40 [0x44e8bf5488bf4438bf,0xae8fe88574bf4420bf,0x97e88dacbf2b7445f8,0x614e30be1ab1fd10d5,0x18578438c2bc4ac617,0x6f93017e19e309f0c3,0xd80fd003301bd9301,0xbb9d80bd0a7c05f0c,0xf74f1fc4af01764538,0xc3c0578438de10f80a,0x9f809f0c31bc30c7f0,0xec05f80c04f0678be1,0x2c05fb4c05f86c05f9,0x6c05d82c05d82c05fb,0xec05f9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 687 554 [0x4f15c977049c024d15,0xe4129037094404a002,0xaa12a0094c1be4885,0x9c23d4b3d52cf704aa,0x78eddc723909587704,0xee42521dc2f3996cb4,0xdc2571ae1278abdc21,0xe425806f920958302c,0x91096467abdc12c82a,0x2d17085b9e0996fbf0,0x2f8a5dc2550dcf746,0x33825b0da096825254,0x354d1212e0e7e5a436,0x7c5a436de666d04ba0,0x6d04be1244d1212f0e,0x98473d2d21b1841300,0x98c36826209aa6890,0x4d121320e785a437de,0x92fbc13286d04b4135,0x3ee1308097804b813c,0x400941338e099804c8,0x844f78267092a31613,0xda6fafaa09682536ed,0xbe1b5af412e8366d34,0x765943611213106d04,0x504d22862426614e8b,0x2600c6e12d89ff3fc6,0x13386d061328084c60,0x50ee80584e6ddc2690,0x3fdbc4b2826b031213,0x1bf30c3632826c0313,0xa424b84dc1bc13686f,0x30d8ca09c025213784,0x9c83782710de7e5f26,0x7409484e6129085a90,0x9b394d309ef7967282,0xf74a4216a5be1f70bf,0x6fb09b404f61350194,0x5b52df0fb9f17c1388,0x6504ec12909d4252ad,0x3c0efb08413b857b08,0xd8f613d049ac2791c1,0xb09b8143613e2bf613,0x89c0cbb9e97c13906f,0x9f2827d09484f81290,0x77213f0ce53ee5b390,0x3289ee7bb39ee209fc,0x1408e0a0077db7e37c,0xc37214108c731ca4d6,0x6ce2703cf767a770a0,0xbc2f82730df6137828,0x2909f03782750de6cb,0x41df6df80fc6504d61,0x1ec2860935850a3828,0xee0a240510021dc287,0x307705163af70a287b,0x82826b0928cd0fa90a,0x80d9b09c01b37d784d,0x8276155aee8b76584e,0x92f54909f451504ee0,0x41468e9bea65d32e90,0xc29006c28f012828e1,0x5260dd50524029106,0x52e029615414a80a50,0x2140009e032708d80,0x218de7fcff0a340508,0xb851c0285010a0404f,0xa3c050c03909e831b9,0x380e427b0c6e6ed970,0xd18b37053018290014,0x37a429109a0a200724,0xccddc14d00a640caf7,0x16a427e1dc44de6dc7,0xda0a48353414484a42,0x65c29b0df6d174fbf7,0x9709fc7711378dc257,0xa0a4c353ec28a09484,0x40145857920950663d,0xa7405383829]) (by decide+kernel)
def stopd7_5:=stops 40 [0x1180b71180bf1d80b7,0x6e97fbb217f903b4bf,0x7200186f06be42ff20,0xf5099061fb906063f,0x80c3f723c187e84c83,0xd8fd8c2fd234617f90,0xd17f906163ec164187,0x2fc2642df205297f92,0x2ff2442fc9642ff23c,0xbb0590bf1fb1ff210,0xbec858bbc9c0bf059,0xda8c2fc6cc617e16e3,0x7835c3b4afdc1da578,0xf86076863f400c0ed3,0x1fc6cc3b4bf0b70ed2,0x6d43b4bf1b3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 442 670 [0xeab6a7308922eea94a,0x996af2598c48bb8b3e,0xcda92ce2534b8b39cc,0xa50f8f1ea44e8ebda8,0x4e550ea9d3d7df9166,0x764b24518c78f9fef5,0x4578eb5caf1ebf6dff,0x9b61b7f6fc336ce097,0x459e7ad7d7a87b0fb6,0xf75739156a829a61cf,0xc6f994b71f46724b2,0x7a6db34784a2dc6da3,0xf56ccab0fe626cd275,0x92f7e5c0f83ed9f703,0xba3a1d79736c4897dd,0xc3321cfa3a1c7435cf,0xcdd9ecfe37374cfb8d,0xa92babf7fbb4ddbecd,0x1163c7ef31324e2b74,0xe9d397bf2fbd53d739,0xa914aa46cb87c78e5c,0x2e10e4217b96622091,0x1ac3cadcd739ee8c5a,0x7eff7ae49a31662d63,0xc7b1c88c7509110d3d,0xed8fab36799b71fd8f,0xf5eaae36cf38f69771,0x63f1e512aab034e9f1,0xc9d3b3c67e3c227c91,0xb7d942bfbf7c910c4f,0x94b5ca757a8f4894c5,0xb98ab9f8a52d726eea,0x2cf88651c2af716612,0xe7499843644112d2aa,0xf5ed568a24d1190448,0xd1c626adc8421cdf38,0xb459bed89bb8e0bcbd,0x7085ef922ca53dce78,0x1f3ee17966f]) (by decide+kernel)
def stopd7_6:=stops 40 [0xd2ec3b4317e783b4bf,0xe0030de0ed2c5d820e,0x77b880c3b770c0c7ee,0xc617fb870c3bc7d461,0x5b8cf85f89f8c2dc4f,0x5feeb45fee004f0cf8,0x5eee0c5fee085eee3c,0x5fee685fee2057ee0c,0xfe27e3bee1c57ee64,0xe30bb121185f7c1dfe,0xf9b68c2fcba4617e4e,0xd37835c374af161184,0x91fc6060dd3f400c0d,0xa5f800dd2785845f2e,0x306e97e10374bd3c1b,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 690 722 [0x46271fc79f7212a3e7,0x167dc92392ce7bec64,0x74778d5f57eaa2253f,0xd568e248bb4c8ba35c,0xa41224db4d7b5f555e,0x54aa4552a955324c8a,0xd2b39bb4671c1f6a91,0xf9ac12ba55269b9cd2,0x4e694b59a25e17c710,0xd19e7bccd48665d66d,0x8ccbc710ca5e07fabd,0x578fb1a74e128f3e6e,0xfba556d4669226892f,0x19be2f8e31b79bb3ef,0x252e7dd5ecfc59a67d,0xb34913449fe32fe5fc,0x7e917e9082fea9230a,0xae7aad2beafd6da421,0xd55faa649942a842aa,0x759b4aa555855884af,0xe3de79d366abf18fbf,0x9554e9da1fefc89ab1,0x6f57a38cecf5599eb2,0xf226a93cd756f14bc5,0x754a6edaf1e3f102c1,0xc24707e3d5b1eb1e3f,0x1467e58f5191c916cf,0xcc4c328996ac255425,0xd5220e1eb3af122da4,0xe6654b4e44d52aa74e,0x11152d5842aa74e1c3,0x69546174e7f9f7573f,0x30bc9d3982dbf0aa55,0xcddcdd26fc57d29c56,0xb5610822b1cca13462,0x65fe33efcf8a964468,0xd238ac3321cc88bfb6,0x699842a97f2ff9fbab,0x7f3658423a5ab985d5,0x1836f74a62b49acbf9,0x34690df4aadaaa5652,0x2666d54244d13a8be4,0xa5ed7e6eea97b5dbcd,0xd2f90f1a437cdd9cb8,0x195d2ab6973491344e,0x4dbb6113d22cda520b,0x9b369a6d3657d53669,0xf18c365123991e6499,0xe75e956ba9e96d2e90,0x5559421ce3966109bb,0xe14c57168b73737711,0xd7dd526bae7eaf7db7,0x4578c276eda4df8afd,0x6909658ea92309b338,0xb9eabd37d290c6990c,0x14f55846ea6ea10aaa,0xb2b78a52951db3ccc2,0xfb861b5cd1edabcc66,0x72e7798426f529d1]) (by decide+kernel)
def stopd7_7:=stops 40 [0xd2fda06e97e18374bd,0xc0c7e86b80186f320d,0x7187786b90187686b8,0x1ae18bf0d73c5f8e0d,0x63f86b902bc906b95e,0x786b962ec106b97692,0x461bc1aee8af1c1ae5,0x7b9bc0043c61bc0031,0xd69bc0052461bc0060,0x4a30deb40061bc0060,0x200186f1e0030de001,0xdc003031bc1000c370,0xc37801c186f001818,0x20030de780061b8f00,0xb80080c37800c886f1,0x646f340030de004061,0x40061b40800c37800c,0x19c0de0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 1109 806 [0x3f75e6319f94247ac7,0xa74e552ec75cd9fb6,0x29b274e5eebcb9de61,0x21b4bb548fdae77984,0xc35ed56ba5d6bda252,0xc6aa1291b1d7d2e934,0xfbc5d88e6969459c76,0xf92c91364b244cde0c,0x5bc4729a55ef2c36da,0xe4fa3dcdccb2998e55,0xcd227135d8c275739e,0x48b521325139e09909,0x73c32259289cf64275,0x289b90cdb9aec796f3,0x7184225b6cd91b6b29,0xdb089a86a1196c6252,0xc631210d529b69e86d,0xda536edb534d0d2996,0x96ea14a6b4512900e,0x73a52db65136edd429,0x35aea63b1b53338ca2,0x12930ed9448cb750a5,0xd4ab4a65e1944e7b67,0x535a2894946494dbb6,0x2db611354d53db750a,0x9206da9c86daea73a5,0xaa550904b756d56ba9,0xea6ddb0894bc632dd4,0xde02cda5e3296fa55a,0x186c8826c26da1596c,0x4b87492da614c26c21,0x6aa102b48edd36d84a,0xeb842da0868204255,0x784b2ec6978e1f0fd7,0x103ae10b6dfa6d8551,0xbb2f50d5a1ad548834,0x5d504bb84a4c46990e,0xdd5baa3c874997aa36,0x375e9b2959e8b3086e,0x78b6d14319410d527d,0xa329874a30d4718436,0xd302eb39755dbbd514,0xf2f9e5cb172e68becb,0x6f3cbd5132eb2f2f52,0xd4dd5573b4dd4d9bce,0xab6ab59eab3ee7afd9,0x20d140a6ddb0c3e1e1,0x8bf259a83d7ee3f52,0x450b2a5940cfc3c7c3,0xee3e187d7386a1a86b,0x387386ee6cb385f435,0x7604613737085b448f,0x632646500cc51a083d,0x72fbf7e21730bb0590,0x4e5e3eb4bc7d9978fb,0x39b84dea13709b871f,0x765fddeef55debeb9f,0xd526ddb094ab0d571d,0x102db52fc250421bbb,0xb69551842087b410d5,0x816d068e06a821aa0,0x631a697535551941a,0xa38c5a554648e96a1d,0x9bd46919930eaf51de,0xeaaf30d68207a9bd46,0x28d5b1ac621884af1c,0xbb444da5607da74712,0x2899756fa9d25844f4,0x554fa6ebd3752095e3,0x16bdaf0896bea88aa4,0x44e722ce45508534da,0xe95ed2e86822560190,0xa2546da57c7dc387d2,0x93555aa8436d4dbb6d,0x6d1d2e9b97d37880ea,0x4f48215f555a0b6bb3,0xb87546b8e9781f4d84,0x848a7b888eac974d22,0x7a77b5e48baaa42eb3,0x887887ea7141a7141a,0xbb6e2451ac6a455cf1,0xf8d6c18530d43550d6,0x86ad09cb7b0b28867,0x36843b42f0b7a5f435,0x4a435a4da14d3a9105,0xe03edba910532816db,0xc587b6f816530d031a,0xdb698536843b42f4b7,0xc0614d3086a1aa86b5,0x212dd4252d9120a35,0xd4356848171e85f167,0xa634d3085a98530a69,0x3640741ad67a690425,0x4a5a554768d0a1d2ea,0x690d535b61b76eaddb,0xc0b0c42e8207a9b69b,0x58b365d5262c941754,0xc4d48aad4ea1a84a96,0x5ba95486f086adaad2,0xa138597434112bf0c6,9]) (by decide+kernel)
def stopd7_8:=stops 40 [0x378700186f001858da,0x820de0031d1bca800c,0xe26230bf09d185f801,0x187e85a8c2fc39c613,0xc30b1f67880c3f421e,0xec20c0c7a841818fd3,0x538c3f120c27e50c2,0xd08d061ea11a0c3f42,0xc3e420c647a8418c8f,0x430fd083341f21250,0xa106163e4202187c84,0x7e841c30f5083861f,0x3c617a106083d420c1,0xfc224186e8c08b2f42,0x3031fa706063f660c2,0x46160c7d901818fd24,0x116862f48b46063f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 638 525 [0xc504522b492d8dff13,0x225b4a5a55415800a4,0x836f01b300d6c50698,0x883a701c586d06ee2a,0xd500ea457595187500,0x5680eb40758283ab01,0xb80a5405282822a141,0x8d9518656082ee0416,0xebc075c2836d36d2ca,0x80d7055076203b0010,0x2130a618c6837001ae,0x6601e1d90220e9c074,0x41158eb2430ec81107,0xed076837114513d219,0x220ed8104883b51da0,0xda6903da41d984c93,0x1dc8a1890ee03683b7,0xeec049a99107741b4,0xa9226d045808226af2,0xef451077806106e429,0xf00041e03bf01df00,0xda80629b76d21e08a,0x204414d3084361151a,0x96141168aea7fabc3b,0x35e149fd3f91052e02,0x744231a0dcc06be0,0x9bb7883bc041d900ea,0x64e9da6edc1a38879b,0x38770946e6e1a40ee,0x6d302c29282b51c119,0x86c42f3192f7e4de66,0xe100d28142330cc1a4,0xa603760d2c078621e1,0x346b84b63a564066e1,0xb299bed821e203760d,0x8121b3941a700d351e,0x869e02da59adbff046,0xbfc11a8486dbccc10d,0x36825a08faa582e2f8,0xd86a211ed2866b0f10,0xd4c14a53825b1dc30,0x8436d3b85ea0e1b637,0xbf61e286f61021aa00,0x6fb660d54753843bb7,0xdc2f61d361e306f6d6,0x37db74d86ac25e5c21,0x6866beb3e36fedfc25,0xc6733770c361ab847b,0x9719afb2e9d38ca09e,0xf83c70538dea83581d,0x908f660d64079025e5,0xfc7f783ca0cded983c,0x1ac2507962bbac9bd8,0xf306bf7efb99aa835a,0x65d3a719453d8ce660,0xa71bd506b63b2e335f,0xe01ae00bdc177079a0,0xc3d101e806d079e03c,0x21de66aa0d746ba79a,0xc63c1e986f079e383d,0xbc1ea08879e035e052,0xe35d3759ca0f3c7359,0x3601aca505f036506b,0x50bce51177363cc528,0x478be2fa4a0d8423d2,0x72c361a8847b681f84,0x2f919207c8a6b0f107,0x878419a316e0d88364,0x1e180d8c262cb3fe7f,0x6ecc1b200c3c6bc78e,0xd94058e23eb843d50,0x5186ce1bb83660ccf6,0xa30863c7e95901b752,0xf583421b400a4]) (by decide+kernel)
def stopd7_9:=stops 40 [0xfa22a3031fa30354bd,0x1818f99830bd983031,0xa386063f46160c7c82,0xc7e8c0ce8fd543031f,0xfc617af080c3b46080,0xb7830b1f209e0c3e43,0x30bf0a9185d920430e,0x30bb5c309f1900bfe8,0x17f98616f98617e12e,0xa6185f8408c2dc2046,0xc3f01101875d2185f,0x98617a9880c3f42dc8,0x7c822030eda44061fa,0x381da0880c3a411018,0x2ed185f901858f9203,0x36e30bd4951fcbb47f,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 569 874 [0x46a16c59a31ee6fbf6,0xc7de5b371bb355b1c2,0x4071883f107dad5e05,0x1887ae3b1aba833912,0x9a367547d887b0385f,0x1f8feb07ae22d6ee6d,0x1b840d43798fa18f1f,0xcd378c7b9acf0f5833,0x1b9bd7bf7e3c74e9da,0xf60579161ed00f6477,0x376a87b803db02f60,0xa23d18d63b1b94a1e7,0x4ae86a169550f7807b,0x923da191ef3355575b,0x54a4a39187db16d542,0x1f27e3e6b04a6c5b5,0xf93336abd4b59a24c,0x7c9f8d21b68ba52d,0xd7e693336aa1226893,0xd243ee6eacd2cb8a5e,0xca00d21beab79ba921,0x5436b6969226893087,0x823e4fc7cd6095d20f,0x3753d66d55296b3449,0xbabeffa3c608f93f1f,0xf80707be39ac129b9,0x81fe693336aa122689,0x6094dcdd52f2803297,0xb550913449783e11cd,0x26eab9838796bf4999,0x9298ab50b20c652d72,0x4638773147ca10f9ac,0x9861ddb8a06a1a6ed0,0x707c623109ac3e2072,0x80c3e415e0f884717f,0x462fec7a7074e0c5ee,0x7cc03e51188bc5f579,0x4361f38a8be3f8c88,0xeed1281a84645e1beb,0xf28094109b16608410,0xfb531891148d52b221,0x4383e901f40eb349b0,0x3e1126a8f9781f307d,0x7ce383e401221f18ec,0x8ca43e1f58ec3fd3b8,0x1f6860fb030487eb2d,0x84eecb830fb8049706,0x287fb122a84a543f0f,0x5988aa9ed07cc16504,0xe206a53efb5bd9b9bd,0xb2c37d0e48b3efdb4d,0x7daaa52b35cbcb9b9b,0x662955ecb8cd6d2ac3,14]) (by decide+kernel)
def stopd7_10:=stops 40 [0xc2fc606497e30304bd,0x85fba88fe6ea3f9ba8,0xf86d8fe1b630bf0931,0x7ed8617e30a17c1f23,0xb60861f631813e3101,0x7d020f92ec36c11761,0x101f6d810c3ec10c28,0x702187d8218c0db043,0xaa3fba98fe086083ec,0x5f8bb8c2f481c617ae,0x30b1f641230bf12318,0xf0ef185f8c2c20fb1c,0xc2c65f8778fe1de38b,0x617a6070c3f458c7f1,0xef18a0bd1c3141fa60,0xe1820]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 631 767 [0x40a94bd68b5bdfbe87,0x78e376843901dfbe19,0x1c886dbf6f8c7b21f,0x3d4ef1bd87241983c5,0x9d8227667b3c27dc8b,0xe01bc9d3a44f53a436,0xf180726321810cf07,0xafb58bd87281adcd62,0xc1c0872a05f8bf6618,0xf657db823070fd60f1,0x5f57ca1f882ec6568b,0xfc1f90e2586fa1f7ed,0xcccda0e58252935a74,0x496c3971d4b462719b,0x7900e2601692f86966,0x3e7c597a34a5368b30,0xf41ccc1cc00fcc7176,0x7320a5e0d93b377143,0xe118a4de1cb81937b0,0x486282ef4b9bcb91cd,0x92dccc2e2f6da2cc1e,0xd4327ac90fa0073419,0x3810e6c05f119460f,0x1fb06ee0fa447ac1e5,0x5a8f1edd5ec6afabe,0x39825743922ce3c3f7,0xce04a59966bc7f07f0,0x2b1bdfb0fa87759b41,0xc9666a439e09491346,0x12f0b497034b583f50,0x3f90c1f588f583cb07,0xc5a8f9d165b8d9934c,0xfd8e0fb03073e03fa1,0x63cb61b07ec1bbb1e1,0x87f803ed0c1d000fe4,0xc5dacd88c0873c060b,0x7981ac505dc962e598,0xd6ed87f8183ee11eb0,0x83a1192ec7e3f83fd1,0x2cf7463d90ff87479b,0xa24247a3cf1a3c1d10,0x653c49783ff090db78,0x9a4ccda0e8c04a5358,0xde2916d07480232212,0x11cddc1d281000462,0x4021dcdc1d30e29784,0x806383a7192e4e9f8,0xe0ea077463d9101077,0x80ea81377075233dd1,0x7f25c5d90f4003e202,0x4703e0f87561ae1a40,0x41f6c783d901e880f3,0x59080403fd1168b43f,0x8f5ae1e48b2ded723c,0x1d6010182bc97703f9,0x9bdfb4d3286f84071c,0x29085a9a306338bb5c,0x4e0f683683ad1d4bdd,0x70c86080b8a5e10140,0x63f2978b219437cc1d,0x7847b6926b0c143786,0x2880e01fc8ce62941d,0x77621d80c860c30165,0xe4b8cb2c46518d16b7,0x1a10ec4041fe8731e3,0xec8622ca5910200806,0x1e780]) (by decide+kernel)
def stopd7_11:=stops 40 [0xbb8fe9363faa1c30ef,0x30bbfc30bd0fb185e9,0x617a9323fa4b8fe132,0x105185d8be8c2f4334,0xbf0eb105f8c10e8ef,0xf22f105f8758fe1d63,0x7041ee1075c3dc8bc7,0x7b8eb870f749709f09,0xee402ffa5c2fee1c10,0x695c2fd35c2fd75c27,0x1d1dea875c3bcc5c2f,0x1ac147f4e5828feb82,0xd2c147f0a0ac147f04,0xcf160a3f960528a3fa,0x47d025828fe584051f,0xb0b0a3e812c1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 366 1033 [0x2c49785e90dd6b1752,0x2b462cb8b695d25e5f,0xa44b763ed10e6d139e,0xd6dd0ea8a1362daac5,0x250c2aa5a7b42f6d0c,0xb091344e3f9b91f358,0xd7e68c52534999b550,0x21be9532d2949af39e,0x6949cd7d28ff1ffb5d,0x5a489225a519430a91,0xb389284a084ccdaa2,0x9b71f3582534999b54,0xb4999b53cb09134497,0x88f38c7a796db0ea19,0x226ee958796e5ce2cb,0x18b77dfb63df7fd34b,0x303c9114a44940dbcd,0xfcc2e981f7dfcac3ed,0xee718f2e2dc17deffd,0x4b2fba31f7e199e6f9,0x945a5293594a4490df,0x84d84e1beb779696da,0xc5cd8421b082e13581,0xda2d18b45a3168f585,0x8461b489361361386,0x5a2d168c5a2d18911b,0x8b0c26421bcc4207ec,0x6e0cea6cde72d37949,0x5493529bfeff7a96bd,0x24a6ad24e6f4a6a9a9,0x5d29a699a53dc7d529,0x9efdd29189b4]) (by decide+kernel)
def stopd7_12:=stops 40 [0x7e17e2025fac1028f6,0x17e17e29e5f85f9319,0x71586fac52d2fd4ad6,0x2fd61f62e2b09f0bf1,0xeb041ee17eb0b1f608,0xe920bf2f42fc317e17,0xf52d1fd4ac7f0bf885,0xec8bf17117c2fc5c49,0xd820bf2ec105f97e17,0xc417e382fcb70bf2c5,0xf58eae5f85f882dc2f,0x25f8c788097e5deb0b,0xb1f60960809f629e20,0x78feb040441eeb0404,0x7e20258bb242025e97,0x4c65f880882fd50809,0x48a3e9228fe31e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 452 1045 [0x3a70d5a56a5a522189,0xe64a4354da5e5cdcdd,0x5cf37711522e2f9e2e,0xcdf6c736cde948bc5e,0x2f867efd849bc73ee6,0x8bb253d1768be305da,0xa548b8bdb1764a6d8b,0x5eefb29467304a0d5b,0xc494a92bbaa512519d,0x6cc132538b128e7330,0xb2e1794f72b8c6524d,0xea3ee53dd1e8f08426,0x83f07fdf61eeb17c5f,0xc2f9c3bb7e03f49c59,0x3fbafb17de3dc27167,0xb9ba74f5ee17ebefbb,0xeebd5a0a67efdcbcb9,0xdd65e5db368c59abcd,0xf33eec7e3ea12aa52b,0x75ce6535b313579bba,0xb4a29efbabafdfbe0b,0x8cd66e6f2f2fdd69d3,0x71426b2a4aee092f39,0xab9cf8a52ee6af7146,0x2f2e39ad6514a455e2,0x2f2261ccaa94966bdc,0x5c94e4b8898dcddaac,0xbc9232c8f253cd48e6,0x8966c7ec8c6c940d50,0x50dc21af5252b53d60,0xfc9131b9bf359a6ecc,0x5585e44dd174e9ce7d,0xf8c53a72e6ad5131bb,0xb39afa5b86d34da5f2,0xf704bb06f719afa5ef,0xd1d426be97bedbf31f,0xa1427deadcd73d2f6e,0xea4]) (by decide+kernel)
def stopd7_13:=stops 40 [0xd2c5d8231d2ecbcc7d,0xed617897eeb2b0bf31,0xe18bf18fb45fbadac2,0x47f18f645f9788fe31,0x97e9423fda52f2fdd7,0x429e5d8a7862fc20a7,0x1fd4c5617e29e58bb0,0xd60c697e232b0bf531,0x75617e6f23f9bcac2f,0x9f1a9585f84eac2dc2,0x6063dc21bd97e1ceb0,0x845910fd241161fa11,0x1761252c3ec22c647b,0x404b0fb08b341f7296,0x7e116083dc22c2c7d8,0x2c08b2fc23d61]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 385 1074 [0x284fbd5234c07c27c6,0xfb96b67259f763d094,0x1f8f0992191089c7e3,0x896a70cdb391cf9647,0xe4c3e1fc2fe6e6ee62,0xc06309bcf66ee6a5f3,0x4934dbd9131c4910ce,0x7b4366e6ed56179135,0xe9ce2b0cc251c565e1,0x652ac24d3697cbe314,0x9b7bf64f15f4bdf7d5,0xe689222b7db735494c,0x9922e2f92c725dd9e6,0xee59bb8245833c9648,0x348b523324322312d2,0xcf986d93a7589e9377,0xf3dbfb7f0877228c5b,0xf9e94e6b9e7f3da1fd,0xe6ea4b086e5cfe7a92,0xb41e489a1ca1bb59e6,0x43f71ba82d41746e13,0x9eecc626fcf3737ed7,0x76836ee6cdfcf8a74f,0xac528c17b6305da1ce,0x4a58e6ed2e3f537a94,0x6dfdbfb53c7696a52d,0x66ee6576ffdc8ea99e,0xcd1f7b91e7b9a1dbcf,0xfe68fcd1b7f6ffe68f,0x7537374e9f9e1c3d79,0x62f5e7a67e18f1f8fb,0x887e2b62e6e9d3d53b,0x4e9f9e5cf67b8922f1,0x6fef47de8d348bc5f1,2]) (by decide+kernel)
def stopd7_14:=stops 40 [0xc5fa4584f8448b0df,0xfb31617eb0354bf75f,0xc7dac0d10fd24b031,0x82031eeb0b063ec12c,0x585fa998fea66b0bf5,0x93c5877bc5840ef0ff,0x7f78b0b1f609e2c3ec,0x40961d64812c3bdd84,0x16eb2017e152b0bb2,0x585dbb18feb9613eb2,0xefccb0b7ccb0bf097,0x8eb0bf247205fac211,0x40fe4a3205f9238fe4,0x99617eb02dcbe5816e,0x75825840fb04b081de,0xb08703bc12c20]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 347 1080 [0xbed887a043b1517c5f,0x82ed7bc3efd843dcd9,0x8222006e9460bb45f3,0x222082a4b2b9d50bca,0xba5110c14442052d46,0x9e844218fc788820aa,0xad989a316994d1a24e,0x3eddcc222024f9f189,0xe1e3166ee6e937734,0xdbdfb66f61125d4942,0x4888a1ac94a02fba94,0x8842bd492525d48c26,0xcd484174a4446050f8,0x48e24822461379ecdd,0x280beea7a5de4a4612,0x41123083efd87730a5,0x59bb8227a42218af52,0x84de7b377544b4268c,0x68bb52223808920891,0x8c262fe5fd9bbba922,0x1120252223811103c4,0x5ed18b31252705e92e,0x90d17085eec44d88bc,0xf1089605f188894044,0x22686a6781a5222606,0xc5934d25471230da52,0x25922ca493c2248e68,0x13043e2258e1120746,0x83377343ea8b4d3221,0xb0ff6e01b622278113,0x4361f545c3f0f88a01,0x43e2298b8062290114]) (by decide+kernel)
def stopd7_15:=stops 40 [0xc7f153585fac2058fb,0x5f85cac2fd6142f854,0x7dac604fb6585facac,0xe4bb153045d8a98258,0x904b0fb04b0a1f4086,0xdb02587d825958fb0b,0xfb1c0961e60963036,0x7651fc12c107982582,0xc2fc5dd617e40eb0bf,0xe5858f3123585b891a,0x7eb0b083cd616107d8,0x4cac2ed67e2fc3ed61,0xc107bec585ff8585f8,0xc26c517db16083dfc2,0xe4de9c2f25ece1792f,0x17a97f3820cbf00285,39]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 433 1098 [0xfcf4a5c16924f57a1f,0x5cbe5e22a0292f4a79,0x6e3c673f9b9a5f2f70,0x84fe8644d884fe87cf,0xcb08911540c4f79f18,0xe512d8f3f9fd4d992a,0x158313773377536fdb,0xbd95169d388ae12961,0x669bd416d26f4a76fd,0xfeff9be6fb6105c25b,0x86949259296c5f45f7,0x59013be188b039edef,0xc3ef86d8bef87df0c4,0x2fee3c44e0b9f37377,0x1e48a31ef3fb638e5f,0xb63cf4b7735318f7c8,0x44f0d4e3f1fcfe7944,0x2ea7bcf8c79fcf4e9c,0x9e9664a72c22445a11,0x11401c4b62de788b03,0x66e8c79fcf4d3b7edf,0x96116c326422886ee,0x888a4193169963c45c,0xcc2e90b68bdb282e92,0xf743e7f3da2ed8b79e,0x6f7feff114c345fba1,0x512270a31ee4a631b7,0x8f4b1f8f4e3f1e4522,0x48644625a5d8f72531,0xcddcc712708247b822,0xec561743f735244ddc,0x91e94524d2270bb929,0xe17f37377311779291,0x3d9bb9a93a5f261f0f,0x17c7124433c818c26f,0x6f13232ea8988bb98e,0x275f5d92919ae88be2,0xe1a9117808ba062482,0xe11377189aa118008b,0xc0a26ef774aba69a61,0xf6a44610713aed488b,0x4620c]) (by decide+kernel)
def stopd7_16:=stops 40 [0xe2fe706c97e28338bf,0x93851fb3800a37b54,0x8bf381145fce0c28fd,0x2c28fb053851f64622,0xd3840a3dc74e147bce,0xe12717b38f17f38013,0xf9c08ff38317b38317,0x7f39917ed2717e4623,0x7f38b1760a71760a71,0x6f38417e3a716e3a71,0x958a2ec29c517d3841,0x13e18628af08714578,0x83c05e841e02fc33c5,0xbf002b01bc28380bf0,0xea5fd00832fc20c364,0x1061]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 505 1123 [0x264a6b9d3666b3ebd5,0xccd356f763af54b392,0xcdc6739c3e737f8749,0xf4db49e75499d53e66,0xb61eae9a6af9d296cb,0x493e6d4b573e722adb,0xe3fae79e6ee26cd2c9,0x5219926779f325354c,0xaaa8e759f7167c79b2,0xef31977ea5fcbfacbf,0xbbd4bfaaacbff1c72f,0xf4d84aae7aaf4dc143,0xdd4dd68a8aa8275e79,0x9ff99e7aaae737559c,0x7799b579a3ca5774ff,0x4d184e9ffdddf63359,0x7c6d9ffdd9d29eeace,0xe3fe3c7669ff3fef3b,0xa1b49ac8826665671f,0xb9f7578a1b19adb1fd,0xedbbe9d3b3359feebd,0x166af36e75af7ef734,0xf9ebaa94af7569dda3,0x2ef1133579bb9f3095,0xbeeaebf7efbadb3ee2,0xcf8cc25102cee72827,0xbd18913757bf369ada,0xcfbba5509440bd612a,0x75e2cf8b88975ee2e1,0x9212ee728897ac651e,0xb9226a94f6eeda4a7b,0x7001b82c4b43b55d9b,0x2afbf69af7244d5203,0xd7b9a918554911448c,0x1cc00e61627a1e31c,0xaf7d7dfb4d7b9226a9,0x58c4c66907e0fd625,0xab5351cc279b66ccf8,0xd8dcdce27b71b52fcb,0x694dbb611352cc397c,0xa6b3574b534a7af4de,0xd0c4ae6d4be6d4ebeb,0x26a833366d259a6341,0x7b6768fe44d52af556,0xab33e016cf6]) (by decide+kernel)
def stopd7_17:=stops 40 [0x7e1060051bda820cbf,0x3147e8e58a2fd2a451,0x3147d84186147e8408,0x3147b84196147d8208,0x3963f84188147b8e08,0x65f841962ec204197a,0x20dd17ea820cbf1c10,0x8bf265145f041882fc,0xa2f53792b4517e9562,0x2821ea5fd01412fc00,0xfd2bc517e2820051bc,0x228be2bf145f9bf8a2,0x78ce8a2fc924517e11,0x6c9bda8364afa01b25,0x1b25f84486c97c0050,0xe33a1b25f9248fe492,0xb25f840d92fcf06c97,0xc1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 410 1191 [0x18bebc21aa5392e226,0x5ce1f0f9cd318b4f5f,0x9a6ae94b6dfa6da473,0xab9f3e722adbb61eae,0xa356cf399f747f27cf,0x4f2e694cff4a5b36a7,0x79a53c19926739de69,0x8a30488e7d0f89167c,0xf4573908dd894094aa,0x566ab55a1eeab71401,0x36efb58a33d98233c3,0x4ba3122661cfa1c913,0xaac51fc99ed52266ae,0x13155172e1ef99333d,0x9f70894d35757289f,0xb33d2ccdbbf56ee289,0x2534daae19a473289a,0x5c62534daae94d82c6,0xd7feffbe31a957a94d,0xd1610d5b6fdbd34f5f,0x332cfa9ababa699d2e,0x4daae9ababe757396c,0xe0e1d357574ea44aed,0x2fdfb37374966d9766,0xbe5fb7ede39cbcbb5c,0xa4203d5c332ca6694c,0xd56ee48923890913e5,0x5fd7cb36a6b9d2cc5d,0x9e6d88c2af5354a48b,0xb34ae6112d2ea7a4dc,0x494e02fa9692ba69a4,0x249b9ae5a471219a52,0xc899bedb9ab4a6ce46,0xbb99ba973ce787369a,0x324c19d513266f8e4]) (by decide+kernel)
def stopd7_18:=stops 40 [0x92ec106c97670364bf,0x1e0a3be800146f160d,0x778728a2fd2cc517f4,0x451774010a3ae80214,0xa02051cf4040a3bd2d,0xa078bfa168bfa0009e,0xc3947fa0f0afa018bf,0xe8022be8322fe8342f,0xf28a2fa8082be8022a,0x17670628bf233145f8,0x41ea6f6a0f52bce145,0x2fc007a93c4663f801,0x83d4bf3c1ea5fda0f5,0x6f320f52fda07a97e1,0x851dfa9e0a3bf50014,0x6a0428ebd40]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 653 1225 [0x2186725dcb3773635,0x9226ee2910992ec7a9,0xbfef4a72ea8227b118,0x2aac4f48f34a48bb3f,0x24c8aa4ae4552ce455,0x932abeaf2b7a954893,0x66dcddccf9e529224c,0x6a6ab992d2fb9a3ff3,0xa539bd734e75ffbfef,0x4a48b5f4d52b4bee6,0x6d25cd245d49752043,0xaaecddcd4b45d29a8e,0x384b9a489a918ae309,0xa9aa4862488a99a539,0x9209086fea93d24cd,0xbfefadb48552024824,0xfafdf9d2156aab55af,0x92649942ae42a954be,0xd3d7f5ff644dd7e736,0xd9ed9da3f91354a334,0x376ab63e6752262ab3,0x7dafebfd2ccd584237,0x51fe3ff6bb436b3596,0x6b4cc8af356d219afa,0xfef8c6a579f4aa5eca,0x226ebe924d3d7f5ffb,0xd75f69269ebfafde71,0x7fdfafd5bafde630df,0xf6abd7f5fa917bf7df,0xfa5f7ebff7ebf5d7f5,0x842ecd5b42aac2286f,0xf36937a33ebcfabdaf,0xa8c5752aebf5d7faad,0xea45afebf5ecc8a62b,0xbaae31e9142d5b49aa,0xd56ee4892ea7a494f4,0x355d9bb9a9cfdccddc,0xcd215524451354a4a1,0xd12d0b4a6311cf2d23,0xc8335726a644599266,0x97cbd34cbaa2890783,0x425555942389184f0b,0x608a26b17f377df55d,0x496903da10e6d2680f,0x3d8480f6121005015,0x7d42556ab52f97d7a4,0xaa66c9b7bf710a5f59,0x263766cd885e499b27,0xb7b65e79b6dfb7a675,0x49493634a4b34936df,0x5d35250694da2de27a,0x4f4bb57a5354d534a5,0x598c7a94ccba9ac6a9,0x493e36a539be6f3cd2,0x861d4b49b14d7380b,0xb5279a408600430ea4,0x68ba534c951]) (by decide+kernel)
def stopd7_19:=stops 40 [0x2ff5081473ea1028ef,0x2ff5062fc26a2ff51e,0xafd4f0af2c51ff51c,0x8abd408bbd408afd51,0x8afd458bbd5c0afd40,0x21e28ded420af55a,0x22e28de0018a28de,0x286b4de0029228de,0xf000a5146f5a0028de,0x51bc1000a378f00146,0x146f003828de0018,0xe002a21bc4800a379e,0xa379a00146f002028d,0x28da040051bc0190,0xc00b0a36800ae06f02,0x46f0e0028d61c0051b,0x15001]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 1235 1286 [0x24e8d298c4b56a4929,0x9192c91346354848b5,0x83850b11c8a141b850,0xe5aa922e2f94f710a1,0x170a1e050e0c28682c,0xa1250a2238510192c9,0x1ded3efb6f7ec670a1,0x480e63bb5fb8bb8512,0x1319c9148f05a97b8c,0x9373d37b7203986e45,0x6028a821450648b396,0x91ee14380a140e2451,0x60117bf798c7228b86,0x1c8a3226f0994db914,0x2ce529891088fca473,0x430289ee48b2d25992,0xa363350086028d0380,0x43c0a1605091914700,0x7f2f29144827228801,0x7228f0c8a3a33d03fc,0xc051f0100ff09e729e,0x2d23807f8220218010,0x408609327131021836,0xe9044f7230b394a524,0xa739e90a420b242900,0x45db9e93722910091e,0x10459c8a22050c118b,0xc352d7bd292746500f,0x928b69096c52409148,0x40870913db6112db62,0x52498d210b5204b84a,0x29304a425b6a5af7a,0x9b61122940b74a4527,0xa52129b76da9b76d2,0x9a90a52067828914a8,0x4a452b16d232db5232,0x22970b74a452d02960,0x1448a60052f0db651,0x924a4911b52ad29030,0xc5320914c4044b12d2,0xb74a4534029984a7b6,0x4085091212db5229a8,0x8a6e085360d4fec36a,0x4053904429c0b6412d,0xa5daedb14ec5b910a7,0x83629e06ab9c4f6da7,0xd3366d5c53e06d229e,0x86abacb779b02d34d5,0xd4c540044af6eae29f,0x2a084870e9aba6aeae,0x5085b57096c65355d2,0xab8a8805431d574d31,0xb62a30225715145bab,0x10870e9aba69ababdb,0xf87cf432407d7dbf5e,0xf6edb7e9b69acd7970,0xa8e089b6eae9a76fa,0x50152433d9edb71520,0x744e0e5e5c54b16e2a,0x432efafaf5574ba23c,0xa604cbcb8a5e052915,0x4816c54d16d36f9162,0x5002a786db8a9c2dc5,0x402a985715480aa205,0x556098aaa13574c55,0x55902ac015386b8aae,0xc8d3dd7156c110ab40,0xd191c326c610ddeef3,0x39ae2f5f5ee173c8c8,0xae9a6af6f6e9b76d3,0xa02ae82215705dc54e,0x15385be3f8f8a60052,0xb9b8ac0055f16e2af0,0x8ac8056302b1015841,0xeda4654bf97f0fb787,0x26dbaba69dbddedd36,0x5785bdbcbf97e2b282,0x8ad0056702b30b7b71,0xb58a15a8242115a45b,0xc9e97dabe58ad82922,0x22680fe136d29992d2,0xc55c02b68b7574d357,0xadc08856f0578adc2d,0x194ad5c622b8815c00,0xf16fa915c8044f49a9,0xc115ed215bc0abe054,0x857504ae442ba0215c,0xc110aec0adc89324c8,0x915e4352442bc0215d,0x726a644d78448af41a,0x910afa057c0442bd85,0xa01a9e976ba915f85b,0x90842bf82215800a,0x805830916080b02058,0x6d23297fd7fc9918b0,0xb0a2dd5d34d5da9b7,0x1c835e2b70b7156c,0x161810afe0856e0039,0x116280b12058802c38,0xa6aed4e78191830863,0x8058b16e72dc66acb6,0x4ededc55109abab8b1,0xe9b55d34c58d0456ed,0x6ae9cee322c632d870,0xe2c7057edb7cd5169a,0x590044ae9b55c58f0a,0xba6d5715980aa43b6c,0x84cec3228610870e9a,0x7164c2ba45920ae2c8,0x94964e8b22574d3575,0xae52d8b2815c25b3cc,0x2ba69abab8b2c05950,0xab8b2e1aae2c3015cc,0x357576a6ae9aba69db,0x193034a42014e2314d,0x902cc04db2e751a489,0x725a52d25716682459,0x69b69b692cd244a0b2,0x36eda6d8b38122cd8b,0x716780b3a15fa9b76d,0x159c0ac2055602a485,0x6200b0e08574042b80,0x10d4c5a00ae2cf8571,0x22d20168c110b4405a,0x37abab8b4c085a5091,0x6a45b910b5005a7044,0xaae2c48ea7a5daedb1,0x6922064b8d2f2db49,0x889a52d24a5a568b9d,0xac4055702a50996c6f,0x54058a0442b8815a00,0x7c5ad02d602216ac0b,0x4db49429cc6438c9f2,0xdc5ae16f6e97ffb7b7,0xf6e2d88b716c00b5e2,0xeae9dbdb8ac6055816,0xb716a80b42221e36f6,0x8916c846dc8adc1ed,0x14d92e721a486192c3,0xf4bffa52d24a5a41e3,0x7ff7ff4bffbffc4223,0xb6805b301c3c621fa9,0x80c8914622db016d40,0xc1e2d9088b561b1168,0xb70513d2ea7a5da56a,0x216e412b910b700885,0x1103c81ed2b74c932]) (by decide+kernel)
def stopd7_20:=stops 40 [0x358008146f0014e8de,0x2f91fcbe4517e0040a,0xd145f88c8a2fd2dc7f,0xa3f9c48fe71228bf18,0xb84e8a2fc90c517ca6,0x4517e26228b709d145,0x70b5145f8738a27c6a,0xa3ec11e147d843c28f,0x4e28fe3c2051ee78b0,0x904147e840c28f7081,0xf708d051ee105443f4,0xa2ec24a147d846428,0xb080851f61340a3ee5,0xa3dc20e147b842c28f,0xa08b2fc23c517e1040,0xa3f920a27c224146f8,0x26c30]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 534 1466 [0xe4d4c8aa55089abd29,0xe31232ba9abededeaa,0x69d0ddfbbfe9741e56,0x5b0c8dc191d8322c98,0x6af5c45d70169b76d2,0x9fd29fd36f6e44ae9a,0xf10f54bb45e52f996,0xcadcb338db922cd971,0xd29d8d4c1844f48203,0xb4641c3c62943c7938,0x358a7a9fe25b8e2d23,0x36f4a7f4d5fd9848d6,0xb8c4883878c43f521,0xc632ef90836265b627,0xe10ee45966b3d61b20,0x89296876786c387f6a,0xa9f6d5720c631354a4,0x904324ababb405e1ef,0xab9043268c535cabab,0xed37eb3c811b3d9e56,0xc017c648b2cdbbe119,0xa6ed67b52cf5767ab8,0x44f53ee2f55da25a1f,0x66e6f54312400d2928,0xdc6eda0ff9649376d0,0xff9613efd7b9a6fd0f,0x5ee66ed14b189bb55,0x5e3167b55ff161005f,0xaf1897d2f3d9eecb3d,0xc20bb439c576ee6cde,0x551fcba2f6c24de408,0x7e16dc5afc2e313887,0x3997c2cbc19c43a67d,0xfc965def45d43fd974,0xcfc6fe4b266ee4cdf9,0x859843e2b67296be8b,0xd9bdfb3737f65b37bf,0x8366d01b833727e8b4,0x99bfb7f57aa7e4b01b,0xffd57cf7343b55d9bb,0xf56abf92d5fa03706,0xcd5e5e5cdcdd1b1f07,0xf1773375ba9bf92d37,0xd8bd55d73f25924c41,0x8b24d5b2e6e6e8e0fa,0xc43d7c96492eeb62fe,0x3f92c92931864de48b,0x72f82f3c5dcc9178c4,0x7574d3d17f451fa3f5,0x1b41f851d1f772e6f5,0xd9bed9e6b983f9bc86,0xf582ed7bc3efd843dc,0x175860ba7a39bc1f83]) (by decide+kernel)
def stopd7_21:=stops 40 [0x851ef30517e1aa28bf,0x30a887e920c28fd381,0xf72c1851f60830a3ec,0x8a2fc406147b8e0c28,0x8e0a3ece32147b8c2,0x5f9c1028f7385851f6,0xbf4b91fcbec7f2fb14,0x828ef784051de1fe28,0xf0b0a3ec13c147d927,0x484517c39e3fa9b8fe,0xbb240851d64810a3bc,0xf00517fd0516e15228,0xf91a8feb8513f00516,0xf30a2fc25c517649a3,0xa88778408a2df30a2d,0x5d8a2fc80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 453 1252 [0x729aa157024b35aa26,0xd188ba60a2ae814086,0x540ba8238abc05c50d,0xc0175c145d602af817,0xd015800a1c2394ac2e,0x8139835e2ea807a003,0xd602b08174c2524287,0x2b104935d2ea8dcdc5,0x53afc42ec8158c2524,0x1159467b3dc42b208a,0x101c0500159833daa3,0x5111c2b40678ace05,0xad63594a15a830ad2,0xa672a26b26878c5865,0x806240730139b166e6,0x922898e2e8c4650ad,0xadc0b85da09ab8ada,0x9bb985dc02b78176c1,0x5c4649bb9a1f15c064,0x11c48c268c59bb9a91,0xbb63929617500b9006,0xc2177810bba2294b10,0x7209226a46517a5d4a,0xfdb0c217540b920885,0x7735298ae605dd04de,0x8bbc129284c9177c33,0x9408857409e97525d4,0x2e948bc00a1f17580b,0x8a2461355d9bb9a908,0x9a9194528c215d4248,0x1252908a52215d8248,0x44b4bbc9484215dc,0x20fbf610f7353d215e,0x5cb0442b904911448c,0x9a3166ee089e90bae0,0xb980885790712b09,0x284d18b377353d2176,0x5d9bb9a91842bd0589,0x9a918ae28a04a4a135,0x176a45e10d215ec248,0xa915f0125228a8184d,0x94ac2662fe5fd9bb9,0x48c215f42488a24516,0xfc0e24613274ecddcd,0x17840bb83a452910a,0x58006a8f857f1c2f1,0xbc6]) (by decide+kernel)
def stopd7_22:=stops 40 [0x39a5f85d8fe17640bf,0xa3bd30a2fc7347f20,0x22028eb044051f6088,0x7e40b0a3ec80ae0778,0x9145f8608a2fc6dc51,0xfc5cc517e49e28bf0c,0x2ac7f0ab145f8498a2,0x7228bf2828be0d31fc,0x513ed8517f58517e1,0xc2ac11761560851f6c,0xa3ec114147d020d32e,0x851f60ab0a3ec2e410,0x130146d824028fb6c0,0xfb1c0851e63810a3ec,0x671fc1081479821028,0x1038a2fdda47f7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 633 1498 [0x8929ec7f1790592ea9,0xc1889a3fc7f6878c59,0xb847f8fee58d29e82d,0x5e2019c7f8ff60b05,0x205e802f3817980bca,0x6a45ea15cb8ff188bd,0x9178bce27a1e316622,0xa9649178bea8626b16,0xea85a69b4639c8bca2,0x8c4a997922ce522f30,0x17a80bce05e402f18e,0x77343ee50d521f2ce3,0xd055c3622f6017ac33,0xf72862f686c3e9a645,0xee10fc3f48b055c761,0x43e2f80055c0bde05,0x70ff245e91d44be17a,0x3737579e5b65d9ba81,0xbf6f2ce2caca88cd9b,0x9a59164f21c5a5f2fd,0xe9db77e616cdbbe557,0x2cbeffbf398a72cb64,0x55d5d29724718ab94a,0xe48c85f1053ef29259,0xfcdcdf7b55e416d37e,0x3f69bf5757fbfef18a,0xa98c7aaf2f97b7ef6a,0x44b62d576cbd9bb9,0x6abc72da0280484014,0x664aa036a422bf532f,0xbc49e234a5b16abf53,0x6ee6ea536abc62d292,0xc06cafb245f20c514b,0x4f885a6517cc118633,0x2610cef1ababb405e0,0xcd37a9c329379432c9,0xb9dc317176c5aafdb6,0x526f8c5cdf37982368,0xc6c94b8e3e8bdb57b6,0x4c5c5e1169249a4341,0xf5012ffc5f40aedbff,0xe096af7ff7fee38c85,0xeb02ef8e6e617d8355,0xeabfdeaeae2fb84a45,0x6920e3cababc622fc0,0xae96ee6a631eabb7ef,0xc0918ae9a524494b62,0x17b035300b48118008,0xf18ababcbe5e2fc857,0xd02ba5992a68da908a,0xda93b4694b63d5717,0x4be2d29c7b52411260,0xbaba698bf415c5ed0d,0xee0f4b2fc7cddcd18a,0x1b0bec1922fd864c85,0x6990bfa05fc05f0cec,0x5da02f017dc0bde1e1,0xbc1d96492f46758d5d,0x97833a862fc8017800,0x1717f83a2c5fa18fc7,0x8bf015c5d985d4b194,0x8da2e740c5c5db1eab,0x1a2e315df162e2e5d,0xbb62ff05717c00b812,0x2ff8725a724518d,0x5a4e4461463dc94c46,0xcb4a4b2108a44bb170,0xb48f5318f725230a2d,0x247b82248645a4d8b4,0x185d8b377362712708,0xd4b6ee6589]) (by decide+kernel)
def stopd7_23:=stops 40 [0xa2dc48c517e2ee28bf,0xe2c28fb209145b8918,0xe65840a3ec71614798,0x3028bd3028bf2c2051,0x1028e75028bd5028bf,0xe6070a3d4c0e147b8e,0x45f8e5028f51ca051e,0xe13228bbfc28bf0fb1,0x145d8be8a2fc334517,0xf028bf0891028fe105,0x8f70891028f6d828bf,0xf1a3fb608147bf8102,0xef852cbe7c18d1fc79,0xc5f841e12f4784f17,0x2fbb58fe3c218bd1e1,0xf0b22fda0f097e3a2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 447 1446 [0x53524a6230ab126ee6,0x4a30aa9191185d8f72,0x1154942a8c4f43f71,0xa424465252d88c0406,0x88428d5292c842191a,0xa191552923d4f72531,0x76454925dcc7b8fbbe,0x1e31c94b6c5c5d3571,0x38cf7646031ddf58da,0x1fe3f1810371f97a0a,0x280e1f1fe3fa828e3,0xd90518040bfe060603,0xdaa898147030388c45,0x10185d21526c4c68f8,0xf1fa1e316295b1418c,0xd07ca5174874164198,0x60011883e0fd41641,0x458a0d20194bd88c04,0x8a927bdd8d41a00122,0x8281ca29522f10e304,0x48ec4207a828e2311,0x4887c40a38182c4623,0xb8b0c60c03048ae2a3,0x1a82c83b1182476394,0x30fea92c3ee66ee639,0x9426abb37735354a79,0x7c30aa92228925c694,0x356e6ee6ac7fee6404,0x6a462b8c26abb37735,0xb8a20f07f7230aa922,0x549b1994362aa2ac3f,0x52af7f56f753d88c49,0xd1c7289e92c6bf24cd,0x19acbde294a08c1a2e,0xbb8653a3f70cf63070,0x7ee8e30804a423078e,0xec718440ff6c729464,0x10bdc613462cddcdd2,0xd070ee13e177749ee,0x9c3088183c0c1c386,0xc2f63098f6309078f7,0x13661854137b185072,0x8c263da722608c24]) (by decide+kernel)
def stopd7_24:=stops 40 [0xe2fc6cdf17ef82dcbe,0xf8214e97aeda3f8dab,0x717c5fbe76f2fdf142,0x2f9f3ba93ef9dccbf7,0x8bccbf2457c5ebe0c7,0x5f8e2da2fdf17997af,0xa5d8fe38a18bf1c53c,0x497c38ac8bf1c5685f,0x7eeee3f8cebe2fdf04,0x232f8bf7791fed29c9,0xaf8bf77b1fdf12897e,0xf873be27c4c5f17e13,0x9d8fe794ecbf77d3c5,0xf610f3e3f4f3e0c7ea,0xfe3f9e7c58fb0479f1,0x8d1f1eee]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 308 1225 [0xc78fd4b4b3909490af,0x446585929724c4c4dc,0xa6b7682128adae8521,0x4d9b24722713194ccd,0xdfb6c73db6d2c9373d,0xf2f2297cbc2655f57f,0xb365ef489ce7effbe5,0x92af6c7251efcbdfdc,0xdacd04c8caea5a4132,0x3b3663e7244cda682e,0x644cf12d8f98e7231e,0x185810bc8993b5536f,0x6b6e17b4366ec30b86,0xbe314da3d2185c368e,0x1259c9165203d3697c,0xfbeeb29561659b24c7,0xc0686dbdfb279afa5e,0x55efde5b1cac497230,0x5896d66826465648b3,0x90937a4ac964b259aa,0x966226c4b31da566bb,0x6186455363ac4948bb,0x9aa294251649b24592,0x979766f6f12da6609]) (by decide+kernel)
def stopd7_25:=stops 40 [0x7c4fca7c5d847cc8f7,0xfea7a18bf7810c5fa4,0xe0c7788abe0c77a9e8,0xf6f8e063f663e2be63,0x63fbe2c18fb04f831,0xeed1f1c3ddf05797cf,0xa4f8bf4cf8bf7c7191,0x6097ef0a3f827c40eb,0x17e2e6f8bf7871fdf0,0x13ef9017ed9f17efab,0x27d58fb04f8a1f4f98,0xb609f203edb027c7d8,0x7c5e827c20eb04f981,0x7c5fbe505ebe505f98,0x4886f9762121be5dec,0x6f80346f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 430 1558 [0x872dacd04c8ca6f71,0x47be6fa9bebdfb0d4a,0xbfb96b648bb16ec7cd,0x122cd54d6cb32c4d50,0x391065c672ccdcd5ac,0x9861a11e38c32339aa,0x3c7ca5244cd8f94a48,0x88aa8e25b44413232a,0xda3da18685752d4e72,0x649b230d8262cc78fe,0x30d8ce5b444da190f9,0xa410e4b24132da2194,0x4cf12522ee59bb9647,0x2766ee6c58b3c94624,0x9b89649b394e9d224e,0xf918740c38095f57cd,0xb673f7fdf2f9791365,0xe5efee59b2f7b49bd3,0x33649e47a9b63928f7,0xc3c3390896964bb969,0x3100187c6489b25dc8,0x2922ce4b244f27b724,0x282f918840c3c13b65,0xd7bf2f7f72cd97bfb1,0x4b22f9c8c42339182f,0x91648667a4dcd5048f,0x3f252b34523dcd5048,0x3663e729491344a47a,0x639c8c78f598f1da3d,0xde45926491c21cb63e,0x18e4e12250d8c440e1,0x4250c4815b48b4d631,0xc45e6b189870c4a0a4,0x623110191e9462d03b,0x390aa4b6251218903,0xa50c50286271d8f49a,0]) (by decide+kernel)
def stopd7_26:=stops 40 [0x278514d17e51e68bf,0x1be18bf0df3c5f86f8,0x297e97a3f86f94797e,0xc106f97628a3f86f8a,0x1bc21229a5d86f962e,0x4d2c5dbc48fe29a00d,0x1e71092ec254424bb1,0x1093c68fb1090068da,0x910068de1090c68fb,0xa2fca0cd17e50268bf,0x54244bb38f344f8fe9,0x912868fa1e70912ec2,0x250268fb0910068da0,0x218d1f612278d1f612,0xe9a3eca0c244d1f612,0x4bb09138f346d8488f,0x48902ec244e1761024,0x12220bb1c1225d8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 656 1573 [0x2890c4e231aa74e512,0x31408946352ce3c76,0x39018a800e42a8629,0x39018ac0c3be80720,0xa6da5122880e4062c0,0x245a4da18b850c5a3,0x86320318818c050c5e,0x118cc4621e21fa57b6,0x808c62d112288c681b,0xb85e31788e3170c087,0x9431804784a070876b,0xee5358bfb93ec5a311,0x8bfba38c620bc16a3d,0x2e4188ba1e3166226e,0x5e2f18c802e41a2fe8,0x118d80c6a2318f1fb8,0xe123d2884a18cc2b89,0x12ec7aad8a70c6a3b1,0x8c6c3938c218d02bb9,0x8c8a4d71e091584935,0xaa8b4a2d2ed15f5410,0xc33e546824489a03f8,0x66c9129ac247b93e38,0xee2218dc1cdbda6b6e,0xc922f159c8f46231c0,0xb7863b1118e80c7223,0x308499910cb6d15a48,0x63c0df96c610c6e089,0x894561044c250c7a28,0xa224d1e3c4a2431e06,0x6d28b53ec48a2108c7,0xa894b60520029004b,0x4463f1d0f18870e31f,0x5f57c2443c42071900,0xc8239ff3f57e31f7ed,0x8c7c00520029019080,0xc7e25f2f4e9e31697,0x2f68764f2f97fdff79,0xae2526f190002a825f,0xc55c55b409016edf62,0xde4420709cffa05206,0xb591e8c5bb8886430a,0x5bcd16191047a245e2,0x28926d8945a968ada4,0xc1b1191424644225b1,0x8422cda4db645d88c8,0x6e36ea923086430449,0x56d36d311914246471,0x428649143240a8db08,0x864c11192c44250c9,0x219380c9a15f6c4a2d,0x890c9213b144864811,0x8c65e3250891bc7662,0x1fbfef2890c9622512,0xbc64f03260191844a3,0xed8ab8abb6d8ab8949,0x7809119cfc645137cd,0x18a6beb14a66d46232,0x510735b59bac6501c7,0x12998e6b08c5282046,0x6521dc94aee6d7afac,0x2ee4633489408ca638,0x9926f365865419e891,0x72cddc123918adb927,0x111ccf774822dedc97]) (by decide+kernel)
def stopd7_27:=stops 40 [0x3c3fe68bf0950068de,0x12a5f84a9e2fc25401,0xfc254317e10254b708,0x7fcbf095385b84a9c2,0xc8dc7f0952372fc254,0x68de0952c5d84a822e,0x8cd17e2ca68bd1e700,0x28fa2ca3f8f19a2f47,0x22ec20f396e3c63e8b,0x29268de1e72c5d8f38,0x22e68de0018a68de00,0x1ee68de0021e68de00,0xa5346f5a0068de00,0xbc1001a378f00346f0,0x346f003868de0018d1,0x800d1bc0081a379e00,0x100346f006468de6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 966 1591 [0x30d8d7b128945a0618,0xaa6a7f8c5212210864,0xd8945210c8d46232a8,0x95c27f195810caa1aa,0xfc65909fc6580136f1,0xa7f4ff14fe9fc65a09,0x2e0196c078c4387228,0x3300197c0cbc065d03,0x198c0cc42319c46610,0x119900c8878870e451,0x3a0f6c7a51690cca1b,0xcdc32e021998770cb6,0x6b294ac6670ddc510f,0xde6639ac6680da1974,0xd21865e1122669ccc5,0xcd402570cbe13718c,0xcc23bccdda19806b6d,0xcc41bba3119a07710,0x23e8a6b29489a1b8f7,0x15a48f786690da198c,0x56d225d18b77110cc8,0x18b77110cca15d48bc,0xf1e945ffdffce2b09d,0x1a8b5ffd36e3d26c41,0x45b4336888cd8066b1,0xa3c32206c6a122508a,0x2866b1aca5462b3597,0x60891355a3c598a247,0xe2566c6a3231e2dc33,0x67e7231e3f759fb631,0xd9cd630b30df623368,0x7b8cd7d2f727df6def,0x70f7d2b7e63f0808b0,0x1b119c04466f0df633,0x6720135b4284fb8ce2,0x48d301f29f18e022c0,0x152574250a13ee3398,0x47a244a717bccc335b,0x62309e449bcd1619c0,0x988b0ce223db22315b,0x5a51ea5b6d62b09c33,0x233a809119d0550c4c,0x6a7b1edb4b6d8cec2,0x5248b4842d4925204c,0x919dc2425b18919583,0xed8cf2129226a46780,0x819e87536d36eda536,0x35255406706d25233d,0xf82dd0cb631232b8ed,0xa889b433f0a19f450c,0x6a868014db6d48cfe2,0x6a4816d4925204406a,0x9096c68115431232c0,0xc25244d4dbb63410b6,0x24a40850912db691a0,0x550c48cb21a9fcda9,0x8d0a129226a465b1a1,0x8601c3b79fa52db6d4,0x4fc6d0e6c38720e1c6,0x38d10038d0e1a1de5b,0x8384a281d30e1da9f4,0xe1db43448b74db612,0x9a6d0e12868b143450,0xc0868d034608904354,0xc0c922b8e8fb3890d1,0x6fd36d30f87a7e3196,0x28d5078c43eb8d1e1b,0x1a4450d1e06901512,0xb81b58e8fb52f2e349,0x41b45559984a19740c,0xbdbab7543498a4d0cf,0x4a81a500ca1a4054bc,0xd7aa4ea35434b0a0e3,0xd3208698034b88914a,0x6c78e0e3f671c21890,0x5f5d3f18cbc064a15c,0xf1887878d1e136eda7,0xc111a6c34869a11aa0,0x78c7f1f1a000cf6069,0xf034f08f1c69d15434,0x5fcbfa2aa1a8036869,0xb76c250cc0065f012a,0x6a5f84a87d078c5b49,0x10f686a2035081a743,0xf8aa8b4a2d2ed15f54,0xff6bda546824489a03,0x6a6ddbed45a5da5ff5,0x4d8b686a4143518091,0xb1870849b11a944624,0x87d0e41c38d4c1a1f1,0x130e1c6a7141d65b4f,0x4fa1e316871a840d28,0xb4f46d0f8d0c385207,0x878c5a1c6a81541c65,0x74da1c6a2034a8edb6,0x6da41229a645108438,0x9151296c0a40052009,0x23550ec4aa310e1c6a,0x22498c8878b438d562]) (by decide+kernel)
def stopd7_28:=stops 40 [0x378016346d020068da,0xcd47f0020d1bc3801a,0x8bf119345f8c59a2f8,0xf243345f3c58fe4a26,0x9a27c4c4d17e13a68b,0x2fcbf47f2fd3c5f873,0xf1a3f4f06347e9e4c5,0x9e2c68fb0478d1f610,0xa1a3dc29cd17cf1a3f,0x9f9468bb08c8d1ee11,0xf97f8fe5fe18bf4868,0x8ef1150c68ef0c98e5,0xe06347ecc3457cc0c6,0x7f2c18d1f60831a3ec,0x8c8d1eed0e1a3dd324,0xa468bf4c68bf3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 545 1587 [0x40449a610aad26db22,0x46ac16e36ea9230866,0x8db0856d36d311ab42,0x6d0d3c28691143570a,0xc6b0111abc446a50d2,0xcb637a6443588084d4,0x29898c21994042a910,0xe904a1a7c50d24265b,0x8f49b107c7a5127c9f,0x5981ac846a2d7ff4db,0x4a31239126d0d68223,0x518f4a2efddfd5ed8b,0x911ad4554536edc7a,0x8d62231aa4fe9fe312,0x4490d8d0c061de45d8,0x8718770911ad844bdc,0x313db6503a53de7ed8,0x8fbf641c3b7b4a530e,0x3876f7eca25c3438,0xc0247a3d18b49650d1,0xa0e1c67779ff786009,0x516f31bf686890513d,0x163b993a72890d1422,0x7e6f3f6db09aca50d,0x868c0b038d1235f43f,0x89a311a3402e80247b,0x3ddd05d00489114244,0x1e0993b638d1c193b6,0x5121adc0d20193f70d,0x8a240500890d2219ec,0xfb168c42716250d241,0x3842a9bac647b9b14,0x50d260a24250ccc0a7,0x8013c0ded86b81ed86,0xa88b7bf6cc35c888d2,0x7eef3f1ae87b39434,0xa1a586b094339fb43f,0x86671c32880f349fbc,0x39434986cde51ef17f,0x4a31660911a5c476ee,0x363d059c0488bfb824,0xe3848f746234c0059c,0xb0d34221186990c6f1,0x438b0c8b36234d8eee,0x2414883120189118a6,0x3c78f18f746234e006,0x78ecc5121a740d6e19,0x80f418a251c69e1123,0x44899b149434f88b63,0xec7686a01ac247bac2,0x508053c029e193a71a,0x37e3c71a8837b64e3,0xd7806a311289462329,0x48231194c274e51288,13]) (by decide+kernel)
def stopd7_29:=stops 40 [0xcd17c4723f822068eb,0x17c6723f8609a2fc86,0xd6345f8b99a2fc994d,0x30344fa0345fb6345f,0x1f60ab1a3ec114347d,0x346d824068fb6c08d,0x7e60d17a0841a3ac13,0x3fb0d17ea0d17aa0d1,0x7224f8019927c4ec01,0x314dd0800314df00,0x18a70df0018a18dd08,0x314db0018a40df00,0x18a20df1c00314df04,0x7c92c013e70e009b00,0x45cdf4c1004f97b802,0xe18df080045cdd3c00,0x22e18dd0022]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 797 1724 [0x31e9755c4a24d8924a,0xb39b78c8972d58c8d6,0xe39a6710fd18b46258,0xec65f2fdbf6f8c426d,0x2074a7bcfe3d0e136f,0x941b31448e2465b294,0xd8f7376254b89458df,0xd4e798c47fd88c4e45,0x7e303b52303f79fc62,0x250b64e9ca2494a6de,0xff3f57e31366d5f57e,0xeffbe31627952e39f9,0xbe5ff7fde450b97cbf,0x526f26582363a1d93c,0xc55b409016edf62ae2,0x8ce7e05209be6f6c55,0x944936c4a2d4b62103,0xc62d4912d2322112d8,0x896757db128944bb1a,0x1245c4a2518cbe24cb,0x2ce2518fdff7944a25,0x5db6c55c4a0bc6a44b,0x8ce7e54b17176c55c5,0x860d8ab8c4338c420b,0x7b4ad5c48a31226c40,0x247b888896afb1226c,0x3597a3db8b8c65f97d,0x8a24728817aca5462b,0xb47efce24ddfda3c59,0xf12b463dffbf8c8c78,0xb3f3918f1fbacfdb18,0xb9b017c1b1289763d9,0x708f797977bbddb2e5,0xd9b1b3836cbf263979,0xa1985cbcb812e2a125,0x97a8497775686a5e5d,0x8716e925fc48a39c21,0x6e52efd55bdb810e00,0x76cbfe5c6125fc489b,0xb70dbdbcf2e5fb3e3b,0x1480390adbddfa8435,0x61de06d00368013023,0x344b0898a4e3df14c4,0x3fe7f97e8f8b5358b4,0x9fed8429b7cd0e5e5f,0xacbfb7b70314018a1b,0x97976e7f97cffd97aa,0x65cbd65da31cbcbe7f,0xee3f9c2197acbd421a,0x72068ff97685a3fc21,0xa18f1e73b76840e400,0xed38f1fc7c7fe3e3ff,0x974dbaa97fbe1ac5e3,0x5214a3d36ea80da08f,0x135319873328103187,0x6bdf6d3d0f6db66949,0x82582df4259b536da1,0xd529b76d36f99c4350,0xc12f7bdf6c31a84f30,0xbf2d9e6989567b9825,0x82c25b6a4692d835c3,0xa0f548ec25068212dd,0x5236e3e04e0498f87a,0x978fe3e1a84c7da81b,0xbefd467dfb7f6feaac,0xe5bf7bfdfef1228f6,0xb6fc0cf16e12df819a,0xc3db7f64bb7ed48edf,0x89b6ed017c76deaded,0x1c01fc3535402f8ac4,0xd5019c2807f003f8ed,0x1004e0edd94ab25844,0x9a0b3f1f0d442546a2,0x9407300398373fe3e,0x373fa3d1f55d97b7b7,0xdb58fd574df69a91d5,0x1c831f084dc29b7f6f,0x7f840d5571f68ffad0,0x78fb5436e3f1e3dbb4,0x3efd6d1]) (by decide+kernel)
def stopd7_30:=stops 40 [0x1c0045cdf040045cdb,0x3e6de009f0022e20df,0x9864f801c726c013e9,0x21e18df080043cdf00,0x21e40df780043cdf00,0x21e20df040043cdb00,0x7c7dc013e562009f00,0xe6f9e001ee6f9c9802,0xe6f800c1ee6f84001e,0xe6fbc001ee6f80381e,0xe6f82001ee6d80201e,0x4f80101ee6f8e001e,0x4f4013e007e49f2790,0xf9e002926f801c927c,0xf801490c6f84002926,0xf82002926d80149386,0xc01366e2009f2eb004,0xf373004f9468027cac,0x3c006b4d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 783 1756 [0x3a6ce9dbbaacfda081,0x349aa7bdefb76d2257,0xa1c3c41431d3659d35,0x3551ad556929a8946a,0x3ddb4d97a487882701,0xa025c50497eb861286,0xf8c97aab7b7ed37a3a,0x6006b00a4c7c6563f8,0x1f891071fc7e8a040d,0xcbc7dbc1e3fd68c253,0x577f1dfdf0a536f6f7,0x12db783096fad1f4b7,0x1c3a521b70d436ef96,0xa08110231489fc3a52,0xfe31244336f76ed29a,0xd04f629be5844c53d4,0x3fe7fc7c33376f6e08,0xbb6997b754dbeb476f,0x463fc26f6f6e08f04d,0x929b618c6a820998eb,0xe209a04bdef7db4d56,0x21aa0814e3a9aa6241,0xdb289b76ddbb4a73a4,0xea6da6da5af7db4a6d,0xdc2407b003d8b76cb3,0x2ffb01d3497e90f102,0x4df680ae15407d8a09,0x72df94a6dbfe9baaab,0x87b6fc0cf01196fdee,0x72176fc12f16ffb01,0x6a10d42189105b2fca,0xefffd4c5291ef017c0,0xa521ca5848810a22ff,0x900248751fd4645318,0x8e04cbf97ff76c5204,0x1db4cbcbe3f8f96740,0x25e5f1fc7edd536fb2,0x90d2f7bdf6c2998250,0xd50413a09b7f7b7fd,0x813e149ad2536e241a,0xa820690ea6a94db3ce,0x694913536ed8535086,0x4db4db4dbb7d4b6da6,0x24801243ef6ed8e7d,0x3d801ec27f4ff9d29,0xd04a5ef7bedc480c80,0xa1db0c250c7bb69a06,0x69bed3803aa574100d,0x417e52ab56ed36d0f5,0xb70d4a040dc006e00a,0xee061482fc0da006d0,0xd42120062fdc218bf,0xb1dc0d200f605f8621,0xa1007b0e08dc21b407,0x839c81180f6007b0ae,0x80a8401403bab43d06,0x2dd20124224412202,0x8b4df8435410300018,0xfa04907bb4092044d,0x81241c51dbb40921de,0x84626fea1c3d6dc841,0xeb5a4addb30c6a104c,0xbbf1dbcff9feb5518c,0x47445298c4350c43a4,0xb5df8c7fa66f987730,0x4108af5a5ef7bedc6a,0x76c225338b67d88435,0x6c5a56da96c5231efb,0x5042efc74d0072112,0xfa6db55e939432203e,0xe145096009c0a556ad,0x81e939632f0061280c,0x963dda5b09410941a0,0x40942728690bbf1f4,0xf0d227f08491d84a0d,0x888a8427206e48da5d,0xfd61776fa0d06a9a40,0xd202145b842ef8691f,0xadb86b6f412272076f,0x84aa409c8585d47eda,0x920b3c2b9]) (by decide+kernel)
def stopd7_31:=stops 40 [0x3e0062c9e00186b4df,0x31a4f8025127c46401,0xed00746faab400df00,0xc4013e13a009f22717,0x1e00f1e6f8d48027c4,0xdd001424f1e001426f,0x8027cf00386b9e0018,0x16a6f8d09e006f9df,0x843c00df0016a4f9e0,0x1be10f0037421e006b,0xe006d9e0040df24780,0x547801be7801636c11,0xf840015a6f9e0020df,0x415f27c2b45f0815a4,0xae1000637c200c06f0,0x6e840070dd080031,0x8d001be10044374904,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 876 1799 [0xa4826f1e3824802552,0x9634d43a6e5bf08754,0x9b0dbf96d29249343b,0xbb4d3ebb0e1d2909b0,0xa19b36925c3a521d3e,0x20866cdb96336125dc,0x6dd9bebb69b76eca1b,0x375366d25df891040e,0x9bb7b7e9de2441c3a4,0x290ef0e1cdbbe84821,0x36f1ac4ef3bd21bac6,0xd36d8b983366da77f4,0xc2034d25176edb176,0x5309b36554d309b22,0x2d83ba3b6ea3dfa149,0xa084b6420c25b72c69,0x3ef87aa0f6d23b0941,0x1bb9237286d37f1865,0xeece1bb3d9f54418c2,0xf8a32802f889147b46,0x9ee48edfacfadb8467,0x533dd9b9bb3d9e418d,0xc2a99eeda1c8a231dd,0xab402700138768a009,0xa351180270694e48ea,0x8ff4bde10db0d75db6,0x4dbf09043ab61e32df,0xdb86a94dbdb840d5a1,0xe1090f0842019e2a16,0x29249252121e90b3d9,0xdba6dfa4200be136fd,0xd5290dba661ce103d4,0x9b7ab3d29a86dc2cf0,0x3a00ff686dc25d0d52,0x22860740b7b78cc2d0,0x3545db7a863c7b7b7,0x4bb14db685b4103543,0x20f83ed8dbdbb4358c,0xd1c3d25168636f6e10,0xe25587b3c2188431c8,0x24518a536edc5a1aac,0x85b6e45d8842441ac6,0x61c7d41c416000b000,0xfd6ddb1ac5a1aa8c5d,0xbae3af54603e8bcead,0x6d042cf0d06a146887,0xcfe109caad040f69a1,0xdedfb3b7680fa33e7f,0xedb7250603e8a80fa2,0x21e92b7f50873e7aac,0x2cb3c3d9e10d63863c,0x81403a14dbe87e3198,0x1e5181400204b961e,0xc42d20868a049d1814,0xf8684e33ca0573a205,0xc4367b3cb166cb4802,0x37285938367bc8367f,0x3d25450b4cea2451aa,0x2e595561ecf0d6311c,0xfcff6f3fe7f47d3ca3,0x1082a97bfe01cbd567,0x7da6cbe7fcfe8f478,0x6826b14101fbca3af8,0x56aabd375e9b195f9f,0x741fdc7b83f7bbdca5,0x18407f4f8d203f0968,0xdd425067454b086ca1,0xfd97ad56737559cdd4,0xd7d23ed03f07ed9777,0x8ca325f6ab4125dee1,0xbbf3958fd50497af4d,0x8436021a0dab146da6,0x358a4d712eaab54dbb,0x4d8ca345d16752f541,0xdea72828e1555e9baf,0x70d77cc75fa0f1fdce,0x577bb9409b86de8214,0x3fe7f795f98ca53435,0x8f47d55deeedb7af6b,0x8f6d5bd574df6addb4,0x729f41b6ab59fea91e,0xddb51fb55a086c31f0,0xaaf6b3fe7fed13e92a,0xed3ec36d043daadb84,0xf98ed912fb410f6821,0x4dcd851e137d866eb5,0x1308]) (by decide+kernel)
def stopd7_32:=stops 40 [0x35c200646f846800d7,0x4009b092801b610032,0x6c202006f8401a0db9,0xdf0800b1b6101003,0x837c20e006b841c,0x3e11e009f080041ae1,0x637801b48637c00459,0x1aa4f8009b278004d8,0xc0018df1150018df00,0x635c01c0c6fcc004fc,0x18df007031ba00e0,0xe003443749000c6e92,0xc6d820018db004031b,0x31be3800637c0160,0xc0080c6f800ce8df54,0x800579c37802539c37,0x9f0037a4f800af27,0x30a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 1010 852 [0x34a0e9b686a30d8c97,0x4fa6c7480137d09436,0x612f2e6e6e3a48a361,0xd98a34c55206eb6c73,0x71d28065e5d2053084,0xb4d8d2a1a6ea30d8c9,0xcc450d9c02136137d0,0xf6873d152f543990a1,0xcfc504ba462a9869ba,0xd527d363287271da1,0x37186bb086aba11941,0xdd230f541e5c6ec12e,0x3b748ddbb09748e33e,0x1086c696012e918aa8,0x3d5071d2c247612834,0xb8e662824bd53b186c,0xd005049715545568e4,0x972946e3287281da1,0x190e9a2ab6c73703a6,0x3a78aa684d8e9c28c8,0x286cf010cbcbd5342,0x56ea87381491d440ea,0xda155850ea42abdab7,0xe52287531da3207544,0xaa774d0d50e880650,0xe32821366c755143aa,0xe450497a363ab0a792,0xa092e2ab8aad1c971c,0x14a371943950ed1903,0x58143ab8aadc631ce8,0xb2221e875814640c85,0x54a50da035eb1d680e,0x1d7004a3207da1d6c5,0x42875e1da087b43ae8,0x5504760143af8ed0eb,0x20642ac8aaa7f1cec1,0x50ec228a23ad0887a3,0x5d0eb40a88ba11d885,0x28c81f6aa5286d11af,0xd0aad76351aa8ebd73,0xedda31d8c504bb462a,0x629f62ee312944f84a,0x7bbde9b6ea9b1a0d53,0x14d3086c76415444da,0x2abda47a3ea85f4ee3,0xf0852f78436c650ab6,0x8f85bae1b48087effd,0xb284a423a082814e3f,0x4c81d981a63eebf423,0x8ed007670d08db4023,0x135c2109458c769010,0x4a75eee96eb84dcdc2,0xe3e909f7d38fa52492,0xed4023a08081ea71f4,0x8026e13708ed612908,0x948edc076d06e948ed,0x624518a536ed8476f0,0x4031e8631a2811dc04,0x525d8d54622ae0886d,0x1a646b8d34036b1108,0x21aa1d9444dc216c7,0x818e34d81dc46b86d8,0xb455b11c204629b710,0x8ee423126c455d110d,0x3f10c78e1aa1a70048,0xa85ed88ee60a442d88,0xb8ed4287200d88ee82,0x6822af0aacff1dd46,0x395061084a2811c845,0xff1c985b8eec0654a8,0x7fb6dc7f8ffaa1d9c4,0x3950610c78e108eee2,0x1de00d3a27fdbdbca8,0xf1f1de80e5c1243bc8,0xb408e6ed0d442f5eb1,0x71fe10c71dec463543,0x658c8e2af86c71df04,0xf436f6fd8e3be88e18,0x8408efc3b1c7fb420f,0x11c218b43410b63db,0x8d71dac10e583b1c56,0xeb1a536ed84358e3bf,0x2d20868a0476c090f6,0xac7d08db61a11dcc44,0x315845d6308436e01b,0x11c23bc00811a785d6,0x23b4889f7cdc20477d,0xc48a354cf1c680eda1,0x370dbc5427df68421b,0x4550e34069f06e2b10,0xdc0550edc0a3c71de,0x9208f02056303c00d7,0x35c37102f2208ee812,0xb8eb20dc23c10089fc,0x1b904904de3c71e0c6,0x835e2543b788c4882,0xad8ac80373011e140f,0xcbfa6f5e8fcfe97bea,0xadedc21b1d0855265f,0x1bb7b70956f6ed47f6,0x86eef5d7b6825be3ed,0xdfaa4a4a8aa8275e90,0x56fd37d4dba65fa425,0xdb84a1ddc0eea07421,0xaa1e200f0e0d8f0c0d,0x78b1543c50b71e241b,0x5511552536edd0f180,0x3eadedc2449faa1e34,0xa31aa8ebd7dab7b7ea,0x3942b28aa1e3855176,0x5bdb84a22091]) (by decide+kernel)
def stopd7_33:=stops 40 [0x35c01c646fb40070d7,0x70db0400e1be00e32,0x3801c35c01c2c6d820,0x6f003820d7007041be,0x9f002964f3c00296,0xf001033c012c93e1fe,0x6d827800db24f0019e,0x26800df12d17de002c,0x964810033c900646f9,0x13e152009b240801,0x26c009b93c02013fd,0x4fe6004be6004f84b8,0x42219e102009708100,0x16e40de0071a40df00,0xf4c0081be002dc9e00,0x2004fd20040df4c009,0x1002067d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 1020 1697 [0xdf4212ef8436d4c21b,0xcf679b08f1e1206a6c,0x2d36109b4ec66c7860,0x4d9b0977c61b1e4034,0x84343c88a1e1c11b0d,0xd08f262879212fc318,0xc40aa22aa4a6ddba37,0xa8087b4d0d0f281b43,0x2763a1e5c36879603c,0xdd51b3610d50ef0025,0xeda1e24551cbbf5490,0xde404a4e875d3bf699,0xdd6129a4da1e280ca1,0x156f541b7b70956f6f,0x723a1e2c10f302872f,0xbf423cd0aa1e645bd2,0x8aa19afb43c60ed5bd,0x6a82da8b5fda0803f,0x1af0842019c125068e,0xdb14d8743cd88d7621,0x1fc242009c2a83d6b,0x210941a081ea407f09,0x8a23ce86c479c11886,0x475968fb56ea9210c4,0x74d0b4a4d87544da4d,0x6ddbed048d52751aa7,0xe310943cf0aa22aa4a,0x2821ed5bdbf75b6ba1,0x14d075970ea8605a47,0xe09a1e926632941a18,0x382888646a9a1ed0f3,0xf49321b63960c250f,0x4e1522d0c3eda0d04,0x6232cac612879d14d0,0xa571eed5652a351e92,0x63a6ca12603485ca0f,0x2877c03bd01d0c50e5,0x5846c7a106c7a001,0x5c00d3480a4005203d,0xa6108f4608826c7a21,0xfe3b76c7a103d20220,0x21b680a402053084de,0x2d208521b4bc7d2084,0x4355d0a650d84d848,0x20908f4c123d280148,0x10b2a1ac201482405,0x50409424b861087a7,0xa801287ea877d011d1,0xba10843d5021ea4047,0x14824052096bb086a,0x5a3e93b7610b2919c2,0x84248ec25068204a12,0xb842ca0656d36d2ad5,0xf41224b076fd21eac5,0x28863db7ab7b7093f6,0xa087ac1d24a6ddb4ac,0x5ab18418c421aa08f5,0xa224a86958da5938c9,0x69093084100dc1d2a,0xa45fa420bfaa09424a,0x77e011d145040f485f,0xe85612be157c210aa8,0xc217e917e908ec21aa,0xd04094249c690b2619,0x2108491d8f5c1a4da0,0xada6da408309020c24,0x309251a4c3085928c,0x8341a0d05a4940c7af,0x42f0a21884bf84bf86,0x6120418484020c557,0x2843d80485920ce101,0xc22fe12fe10941a081,0x7482602dedd36d210a,0xc610f622dc2164632b,0xc1fb70dbd05a4920ed,0x862db708e8c2deaded,0xaba17856e104885bdb,0x98048412200910086,0x21ec8242c88670add2,0x1287b3011d18504094,0x1e7c552c2b70824402,0x6918cba11943d70381,0x53487b40947a5efaab,0x1ed4048b52039001c8,0x523e3a2ed05b43db0a,0xb4100981543db88c46,0xf0d23dc0a4f62d22bd,0x904843bea93d2bdb48,0x872d1d37d480e41203,0xee44621e21c250efe2,0xf6a05f12288f741b11,0xdd847c658f0edeaa38,0xa40052000de006f03,0xf8e8f211b45f6d36d2,0xe8f0c7bc0105e8e8c5,0x6318f1c8241aaa8bc5,0x220911ef80f7a22188,0x31efc3685e3db08fe1,0xb026da7eff71f0063a,0xfc7f1f045b848fed05,0x8488358ff6f6f908e3,0x81f0874dc48ba1e310,0x531916a610dc623e1,0x51e1948e3a308c3bc6,0x110c5a0]) (by decide+kernel)
def stopd7_34:=stops 40 [0x33c1002065820040db,0x86c9e0040b1b600870,0xf800c127c6dc013e00,0x4faa6800df001924,0xc24c013e2e6009f24f,0x5f00c9d1bea803237,0x627c2e4013e00a13ce,0x226c02027db0027c05,0xb409c1360803836f10,0x8db0b90400db0400a1,0x2036db02006d82015,0x820020db1c0801b608,0x13e2ee009f207004f,0x7002c6d9048027c48c,0xc3801ca9be00b0836c,0x37c006393c3800639b,0x60700]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 1255 1977 [0x1d8b6ab55d24a6ddba,0xd891363d08f84287bd,0x32090fc6436c438815,0xe77d4489b1085d8a28,0xe9c62d22cc243eb99d,0x423e00a1eec462779d,0x603e281f101de10d57,0x3e7799633bcd41847c,0xc70121f0e240706064,0x23e40a8c63118487c7,0x11f2806834108f920,0x8778c370fc3e1287cb,0xbe1f5918c0641c50a0,0xf86287be0daad5243,0xca8c0641c58a0877d5,0x70e38247cc01c231d8,0x7a5b4a4924948c4c20,0x38ec3874a436e1e658,0x5c38f14d25c3a521d3,0x605b5178ea838e1412,0x68dcde5e5db431db68,0x37a3811f3424293eff,0x9b87200253efc4883d,0x4c176e102898cde2e1,0x5411f38462936f3708,0x4dbdb6e44ddbc2443,0xf22e2d0f168db10e44,0x634d256f1884771565,0xd458319452efa618d7,0x17c0ca6ddf18169be,0x67c56367b423e780c4,0xe441366da99c0a243,0x223f67859ed0f12c2d,0xa022111fc543887261,0x870e1a0aa2f816d88f,0xfded47ed768fd1f948,0x7c623e8826c47d11f7,0x7d208fd1fa61ae86d9,0xb61cb8edbc8f70814c,0x84b60520096e261a4,0xebb0e1d290a82c3b8b,0x9c7714a636faeeddb,0x3d1bdb10e58247d311,0x4f96db189c691f5045,0xec387220a72c3b4b09,0xa4224514faed34fa,0x83961402900148768a,0xeda6c21186db5128ea,0x848520bf0941a0b6ba,0x3eb81f5804247023ea,0x8520bf69b1f605b842,0xd85f42888d5f8906af,0x900500af855f0c7a1,0x8fb2024be231cbc398,0xe834d0a20397cbe271,0x8cbddcbc23b97cbdae,0x11f6826dd21bf89104,0xfe5f2f08edbf784354,0x78fefb76fde1cc8286,0xbddbbfbfef687ef768,0xd87652d873a3b6e31f,0x8a1c3096e1f1c4b63e,0x51616db0847dc0d771,0x4110952c0a1014a587,0x8ec7dd0edddb76ec7c,0x6062050802844525b0,0x3ef848fbc136ed86a8,0x6d212d8429b6108cb6,0xa3a9b6edda423df6d3,0xf847436ed8fc01d8f8,0x47e3091f8825b6c291,0x1009001cf068120022,0x804808787d02403b76,0x52161d25f4318a1a30,0xc8023b1f1844250b48,0x9444271dc5298b6d8f,0xfcc229228c439c091f,0x429b61e8ded8c40348,0xd36d3d763ed8776ed8,0x59051961d05840f536,0xa63f3808ec7c711226,0xa8aa8606a820624516,0xd040b6a1d1d507382,0x11768341a6847c815d,0xe821c129b76c2d0148,0x3f501fa40c08fd0121,0x61690423f601fac042,0x701811f70045f8429a,0x2fa143060870870608,0xabe3f6808f9223d0e7,0xdbb1f743b0140042af,0xdbb0e7c01182da6da5,0xfdc02011821b181181,0xa1630230011822018,0xf786bb1f28122e834d,0x891048cbe5e3f78763,0x848fe03b7fe94dbb69,0x4516bb1fbc06a823f8,0x5ff8fc81d8fc03aee2,0x77fe3f3876dbff0e80,0x108fda1da143bff868,0xded763f7808f960896,0x4d47e9b6d8ab5718f,0x47d21fc844882443a1,0x988d362d0218430386,0x624b224da1fd04423f,0x5118f4929b76e31694,0xab5718976210d5047f,0x5870b8c2443a2044d8,0xef222912aa4247d28,0x723d285461083a3149,0xfec29a009c0a50682,0xd040f4a14190748025,0xe9414dbc6576245da0,0x886a861424384c6d20,0x1074c0a23f38472351,0x9b184476fd21fdc442,0x511fac89424916d06,0xc203e90ff0221083a7,0x88ff407f911a6c60f1,0x3136f8b4a310943fd8,0xe44887fd15511ff046,0x68e0e1b483a80ddbc,0xbdf18dbfb914635445,0x893e4f8ffe07fe094,0x18a5ffe212af0841d6,0x62240102004448001,0x36f6e3236f6f7cb890,0x1045290804286c6de,0x8c5b57b482443ad092,0x7ff48447e97ff4f6af,0xbc65db878c43f536e9,0x42310f10e1c8a36ee8,0x4028891447f80d88fe,0x40e320005075c22ffe,0xa0c43b68806110eb01,10]) (by decide+kernel)
def stopd7_35:=stops 40 [0x4e981c00dd30009f,0x37402827c700506f98,0xc00419e01413a38028,0x9f0fb004faa1c00cf1,0xbd93c132009b01f8,0x9b17d004f8668027c,0x7e20df0021d19e20a0,0x2249e0011220de009,0xdff0009ff00041be0,0xfe9963fec004fec002,0xdc464717ef263fbc88,0x2e8bf542325f88c8e2,0xf88c882dc464417e23,0x9ee5f9cb8fe23272e5,0xb8fe99a3fbca8fe232,0x251105bbc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 935 1747 [0xa9ef49032c55551e8f,0x4755920e8263fb756e,0xdfa6db5930e8263f49,0x9f4dbb366ca50f022a,0x19623f7fbf68354554,0x31f90100807111ff80,0x91147c76fd89002221,0xf900c2dedfb1281c80,0x7a8693ed8dbd54620,0x4050b71bc001962dfa,0x551203001962a880b0,0x1a0263f4907dc7e123,0x9b0f10e1d096131f90,0x7f311203c34d901c0d,0x5447811556e3fc86c4,0x4638955102009b518d,0x8900c028f0c80200fe,0x3d07d29b76c36e3ae0,0x91048821a381204424,0xd07c211b7c014a1a18,0x2c1f48c60f83f910c3,0xdb8423ae81d600c0a0,0x81024223fd00c63c70,0xdfef6e3ae027c9f201,0x7c1fec47ff005288f,0xba48a3a3b7ec480311,0x528029405b1b78dbd,0xc008120500407c8130,0x78e11ecc5b8475d03a,0x100528b7681e43a18c,0x43e83e1231e3c6dc6f,0x46218870e7cb080fa4,0x2463c788ff61b11fd0,0x76e123908e3f7fbb48,0xc95ab6db8eb4231484,0x15bf4adedc8bb6f900,0xe904341aa686312054,0x491c1963e309440b0a,0x4dbb75d208ca0d040f,0x685e50d902e2aba49,0x87da056c02b615abe9,0xa11843c106d23632c7,0x14024050096bb086ab,0x43e93b7610b1d19c20,0x4248ec25068204a123,0x934858d8c210403000,0xba409209086fea9250,0x3156f5f7fde3868e95,0xc2b71f487df6e12878,0xb1a1f6add5352ad5b,0xb7b7e9232322c6c741,0x86a9a14941ab7e9b22,0x2c6461288181445da0,0xb7b70941a081e92303,0xd26fd2d7610d5743d2,0x2509171a42c60670ad,0x103206124761283410,0xc0eab206810cb72054,0x1b76f6f8b8c817800b,0xf169243c4105097be3,0x120704481b114a7f4f,0x8e9363898e2adb1209,0x880440d0ec479a03b0,0x23890d240e88a52100,0x94fe9e83e3169341e1,0x887ea53fa53fa426de,0x600f08075f039800f1,0x7f5118878870e4511e,0x1206c5448a23fe06c4,0x7b69141e263f7fefe3,0x6243aa20956ea928f4,0xa6da1c7850129161d5,0x6c6881c1efca51105,0x6db423b10a244c640f,0xf7ed0903e03df7e10a,0x1aa691c09e2fdfa2a3,0x1ff4062d08ec02a244,0x67fbf61c38e120e7df,0x1c820737370e6e6ecf,0x458247bf7fa1fdfb0e,0x23139484cfbf6d57ce,0xbcf586d3d8e5ee9484,0xdf526f9ed49b2898c5,0xe6cb0c0f9a7fadfd9b,0x3e9fdcd3edcb7f099e,0xf796d3c88200bfd7fd,0xcaff6adeda7fbe6c3f,0xff9ee181d98665ac4d,0xcc73ed9bd910423b95,0xfde72c5cf248fbf64d,0x200da7fb9ec3f6c73e,0x847761ffb6c3fee48,0xa776e69f96986fdfb2,0xea7389e9561b6c5a1d,0xcb3771488c48e14129,0x17256e7dfbeade10bd,0x1d0fdee87eb]) (by decide+kernel)
def stopd7_36:=stops 40 [0x4634bf4cf1fde647f,0x2fde6c634bf3011fcc,0x1d68f718d745faa18d,0xfda0a32fc25a107b84,0xb470f7135b45fa4b44,0x2ffa5a2fed1c107b8e,0x2fd35a2fd75a27ed40,0x8ef3168bd79d1fe95a,0x94fcbfb43ca5faa1d6,0xb2fd55a7477a9f8fea,0xbd5047f541745fda17,0xef423fbcf8ff6843a3,0xc597e48644e4fbd18f,0x84ea9a97e7163f84e9,0xe17e10274b70813a5f,0x274]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 375 1803 [0x7774922bee59bb8207,0xde1229896a88921be9,0x2e726fb62d0f5ea461,0xf7ef7fea4924d3e2d1,0xdfed3cdf37db4f2626,0xc26ff9104c9bf4f37c,0x4fa7ca9f8b4629d3d3,0x5193b353e4d1a7c69f,0x8057002b8f7ec809f0,0x843b87d8561bf7ed9,0xbd91337d87d8427bee,0x97f946fff02c801641,0x9fefdb37f6ffdf6ded,0xfb0fb0ac37efdb33d,0xded9bec3ec21587722,0xdfb6efb6f6c9b7bf6,0x9fee4643f6b7f6cbed,0xb7de7da40ed3b84cb6,0xfde72984f7d03a404c,0xd3006982f7ed88221e,0x4dcb69e510de7dd3c0,0x9f74ff74fe9b09bfe4,0xd9669ff6d52f7ed9b3,0xf287722ce4253e4510,0x86c82219cfba7dbfb7,0x379c843b845be9f4f9,0x25253552f2fd01784c,0x9386d986504977bbdc,0xd204e53dd290846272,0xf9e112db6529349296,0xb43a437ea4dd4a1973,0x6e6e6374d50449b944,0xd6cc52824118663737,0x3730ce08ddc33d94]) (by decide+kernel)
def stopd7_37:=stops 40 [0x2fc904e97e13a70b7,0xa8274bf09d1c5f84e9,0x45b84eba2fd504e96e,0xe94897e13a20bf09d7,0x5fa7c84e97e5223f84,0x23f84e9cc97e13a9f6,0x4bf082625ba688fe73,0x77a51fc4c4817e484c,0xa71fcd1c815ea84c4b,0x2057921a92bd34c7f7,0x4f840e727dea47f1a9,0x9c813e4839c9f0e738,0x9f541ce4f8e0e727c3,0xa527c39c413e1cee8,0x3e14b00bfe814a5fa4,0x260a52fd70529]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 453 2084 [0xee376b779ac3298a1b,0xd53737ece1ab40db15,0x72b2da79578ddbb9aa,0x3f376f769edeaf369e,0x7b78e5672cc52ba1fc,0xa9067ccc06d82cadeb,0x1f9ccb65b3cddc7239,0xe4dd9b0fc664b36f36,0xcf757bb2da7cdf2419,0xdb9e0996817c024433,0x29467b53dcf7762d5b,0x1bea51f1b405f0913d,0x36c01b60a775bb999e,0x7eaf06bdc9d9aa4450,0x509966ee09162d593a,0x8a5ee7ba2103f56f28,0x4a09edbdda7f7672b2,0x922bee59bb82072eb0,0x7a3d18b48e50ccf774,0xfb894910fa919cfc24,0xaee08cb0df58a70c66,0x33dc05c802e40ca7ac,0x40db29aca04e514d61,0x4a4812943399bbadf4,0x81b6111fd6294deeb2,0x5299abdd5b7dd66fb4,0xc903f7596557aa70ee,0x73d9ca487ede6cb573,0xedf0ca78cd6b29b9ae,0x6db09ad2577672de0c,0xb77040fd53959cb69f,0xf833ee7b8607ee38b7,0xa3db2e2f8bfc54b486,0xfeff76376e085255b6,0x2d21b5cd5b1ba76e6c,0xda3d1ead594d739f13,0xe46ecf9922f821286e,0x26603784]) (by decide+kernel)
def stopd7_38:=stops 40 [0x14a5ebd58ff48294bf,0xfdeb47f5438294ef30,0xec47f0a510e8ef7af1,0x8bd5433c5f9669e2fd,0x12c7d85a85097e1421,0xf4205097ea863f9e0a,0x284bb201425f840a12,0xe850882fc284b17608,0x385b9e2c18f91a10c5,0x769aa3f9e3858f30b5,0x16a5f9e7b32fcefcb1,0x3da9f634278b1f6342,0xa104558d0842f4684f,0xe782d4b1f678c0cbf1,0x82d4bf2416a5f9818f,0x5d840b52dc205a97ea,0x416a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 471 2087 [0xc0e41a8fbfdea56372,0x996d3edc9cefed8f72,0xff53f10520a1b6c3f2,0x6c11e8f27c9f29afb2,0x107208370afbc30d90,0x9adb9a7d3c601a6225,0x94535e72129f692ca4,0x2f8040e41c05641c81,0x40ed5bf3908b7f7140,0x8478e8b8fb9ee02f80,0x3d3a7687b43ca3120e,0x18f1c21423652494b4,0xec3428b0c207402942,0x8d30fc907408a1f920,0xe92241d84506cc4c8a,0x25a03e848922099683,0xb3d99131c3d2cd01f4,0xffb807d041e0e94337,0x3e801f4107a0a5cff9,0xfa007d0890c19b00,0x310820840041f820f8,0x8791261e40cd821083,0xa000500aa68c888d29,0x5101a538fc7b592240,0xd608cf64a7ac420008,0x94e9d92253b6efb59f,0xe441d82104252878d2,0xfaddc870fa987f43e1,0xec4cc108c2b63f5bb1,0xe3b7ee868c83b0cdd4,0xcdf7dd6ed758e70431,0x27a558dcd6ed33d9fd,0xdff2450c1f5252b592,0x928c498207396a7eff,0x9a3b3659a3b5a3d68e,0xfa566ef10863986545,0xd18843031a612c659a,0x1634c48a2cf15b0c57,0x4488a12244d4b37732,0x6ce7b142869091ea42,0xc58845052090881a3d,0x30eecf022801141c58,0x484804238c95a2dc42,0x4884eeb1ca66eeeb0,0xa461911816e3cbb8a3,0x3439ce3c8451dc]) (by decide+kernel)
def stopd7_39:=stops 40 [0x72fc2d4b176082d4ab,0x78fdb03f84b05f9e0a,0xf683ec21e207e9208,0xf843c20f70878b1f61,0x5197e26678bf08f3c5,0xc2243c6f9e08b2fcf0,0x79d81dc2582dd21e27,0xf1ae10f163cc21ed0,0x3d80fd087829cfd089,0x9478f9b03e84b05e84,0x21011e3e421ed07c84,0xfd0811e78fd0878b1f,0xfd087828cfd1330878,0x25f844878dd087822c,0xe9058fe4882cbf3c24,0xd9f648f163ec91e207,0x48f08]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 538 2117 [0x1c7cc0e3f35cb46091,0x199a9f02938c31a047,0xb84396a72ee6220916,0x3e801f4274ecddd188,0x14a9a0a4c3680fa120,0x92121283109218a5eb,0x60081c9165e31c2a48,0x25196801d1583c2008,0x981884b0c56b14e05,0xe8484e1dc521342409,0x90a00a42784ecc4258,0x821213014852042880,0x42a04e1214c7310921,0x42706e090aa39884d0,0x76215832762e7b3dcc,0x7d4999a9caa41215c2,0x21680429c859042c08,0x9be821214c07824250,0xf17c5f281216c2503a,0x1e800f415ee0bdd1e8,0x7db304242a8085a2f8,0x839ac85c1c31965337,0x310be2a885e010242e,0x3da78121847710c00e,0x3d9c090c403f02938c,0x14f673885c1cd60941,0xc103543388621cd66d,0xcc2930f33659ac85d1,0xa02330c9c86404318b,0x80920c86701219810c,0x9ffbbaddc4348ccc86,0x3010d0010c04318cff,0x6b04350603b4246304,0xdc086d043604ec9c8,0xe40871043806621bc1,0xea00ed043a021cc10,0xc0086021d80403b41,0x21e074ac9d3b10ee01,0xd03b410f6087a043c8,0x4608608bc7d2b274ed,0xed0910c0ed0086064,0x43e84ec9c87c0dd2f4,0x4759b740ed050a13ee,0x86b043506fedfc2148,0x43f86621f8327687b8,0xd201ce69c88009d982,0x66fdfb886d04360efd,0xd0a3e3668cdbee4408,0xae7cc43e021b863f1f,0x1220c7593a72208040,0x4786f9a7662210044e,0x9bf7ee21f410de3bf7,0x84edc4380eefb910a1,0x9e13b110c087100d3,0xd1c439064fdc1221c1,0x214832722241110007,0xcc5f063410e6088a01,0x17f3fb45f222c24c36,0x20410fe3b8875043a0,0x464926e84885044182,0x6862230359b1d24147,0x2529771c649124244,0x99a18e447048147065,0x3047660911e088e11d,0x2448022]) (by decide+kernel)
def stopd7_40:=stops 40 [0x3c4f925c78df3d00bf,0xfe1e240bf3c16e5fae,0xcf102c7da63c5f8788,0x8fb047841f6a811e3e,0x1e52fcf16107daa3c5,0xe2fc4947f5424a5f9e,0xe1873ed504c9e3ecf7,0xcf04497ea8f083dd51,0xe0f17ea8a3faa2882f,0xc5f853e82ee5053977,0xfbdb8fe9029c9f0a70,0x22fda05397e14e15a4,0x829cbb0414e5f853b,0xe5b8e0a72fc29cb176,0x29c416e14e20bf1c14,0x8708578412b2ec]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 436 2127 [0x1224004244688f5e6e,0x8f0109122124192482,0xf756ac379910782040,0x31a48924c4478686bc,0x3249243c30cc4cd1d2,0x8eccd060475aa10a44,0x7b8e07b85e44490781,0xb93912637322248335,0x248924ddc44a0c7e4b,0x2494897044b0225431,0xa44b86f3462cc44c92,0x2f024a1231f4125030,0x44a0224c02be015f0d,0x2a388980c2f225c34a,0xaa26225c3112c19391,0x8c58ad2bb8a5488692,0xdc444c829466b28566,0xe0194c037001b82c37,0x60c21b080ae048060a,0x6e6f2f2e52921b3954,0x1d50c9747c60420094,0xda7fcff4f6eec72a8b,0x83f07eb0d84b6028f0,0x68049bca5765c203f0,0x189ca521b07083ca22,0x68252d97394f74a421,0x20fc1f9c361358aa22,0xf2ec6e6f2f2e512729,0xdb2e6e6e9979747472,0x746c6d18b3269828e0,0xe7a698651b9bd29979,0xed05a946869194cdcf,0x9450db45d2d3631349,0x4ba323189373797972,0xad181d112688a26a86,0x8909444e0226c52534,0x11382a889d14112da0,0xe04ab45c7494d15535,0x6cc53e511381344444,0x39ad9bba5e5ce314d,0xfa2ed04d43b410244f,0xefb39ac8650da45068,0x84f23b88a01df644f8,0x72b6a3c8a10935]) (by decide+kernel)
def stopd7_41:=stops 40 [0x2ec33c213e18610af,0xb2fd26027f4602ee56,0x421c0c7a84985f8409,0x8fb09a031f6482063f,0x4063dc20e0c7b842c1,0xf899862fc23c317e10,0x31be1822cbf0c1465,0x8f50930b748189f089,0xb063cc2680c7992081,0x9f9470bb089031ae10,0x4d4217a102bcbd4870,0xf90928e1f210e323d4,0x1c3e4202387e8439a0,0x43820f50870b1f2101,0xf09f7b91fc224386e8,0x12945d920910ed48]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 567 2150 [0x77d91443bece6baa4a,0x229024d61408ee228c,0xf6735d525701f21a8f,0xa1477114c3bec8a51d,0x86fbdd9707e0fc26b0,0x41bc44f86f04683931,0x88a508f47842d47914,0xa01b87bf6329281a3e,0xb91461bc45006f1b84,0x1f54df6453047a3c24,0xfb27e4fca1b194938d,0x21bcd9708d47113c3d,0x26b137cde45206f114,0x8adbbf00fa007d0328,0xaddc19bcdd9261eba5,0x150325e22229c77345,0x5052514adf6c122a41,0x91540a56036c3162ce,0x999391580245582963,0xf3115c0dd3848ad09f,0xc45382ee6e20915e13,0xc6ec455062e78bb9ad,0x4a4122c01bb113005e,0xd728e4540266372b31,0xe4590084dc89904588,0xbea82122b4045fe08b,0x91523b82d77e1e2819,0x2fb4245984cc61e200,0x915e02122ac0ff1fe,0x9bdd6e6b14d6d64941,0xd6d6386d9bcd619ad9,0x4bcbb5bdfbee22d044,0xbb5bdfb19ada537df7,0xe103d3ba4aefb6f4bc,0xedfda1b79ac6513f27,0xf686dbdd6286ca6b6f,0x4ee2f8be128a6b17c5,0x95d4f9ff3ff6ba5ef3,0x2516a861b49460d900,0xbe979a5e28ce22d415,0xa1a6d3a76f7efa9da6,0xf59b4df6dd36d3b916,0xda09efbccddc30df75,0x1393d5775cbcba74f,0x5c047b3116e28b88b6,0x5b3771e45c8aaf6cc4,0xafdfbee66aa22e8577,0x4e9fb453df79988bb1,0x117802727aaeeb9797,0xbe2fc4ad6329a5e6b7,0x6b17fbbbefb5d03240,0x379ac328e6b58c9282,0x117a3ad13587820565,0xefac90d9ce6619ece5,0xe6fe45f0eeb37db5bb,0x2048c01dd645f8e]) (by decide+kernel)
def stopd7_42:=stops 40 [0xb7081525d920808eb,0xcaf0900b70900bf09d,0x7ab8213e49213e4823,0x1a1ea482343f420909,0x904647a9208c8fd241,0xfd241341f24824a3e4,0x23e49040476920808,0x209c0ed241011d2482,0x49040a93e49042c7c9,0xea4820e3f490411b3e,0x107a920820fd241071,0x413a1ea482743f4904,0xb4904807a920900fd2,0x6769208f2f490408f3,0x860bd241165e920814,0x86e920890dd2460bd0,0x170427492e0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 729 2241 [0x5e38c90ee91865304a,0xdc103538776b1dceed,0xcddd5e38c535b33437,0xf7dd6d2a4a081a9cd6,0x5cfba97dccc738bddd,0x104f7dcbee5752ad7f,0x8e16129e6b595d04ac,0xcb295de1cfbccdcc33,0xefb2cfbed33e09cd66,0x3dee8f47867dc2f93f,0x8beec5d437dc0318ea,0xffbedb3efb69ac9166,0xe56d47bdce6b087b8f,0xf46da60c79fc2514ad,0x80db052a3d574d8cab,0x27bab7b6b0c3752959,0x7086a773bb3343bb58,0xdb5aadedad5295993a,0x10d4ee776649edac70,0xa4e6ffdccddeaf2436,0xb032abc53df754e6ba,0xbaa735cbe9393b780d,0xefb99aa8f035c3356b,0x76f611821b6b5739cf,0x6cd10eecdefdf58ee7,0x7abefdf7331caad1cf,0xec7d7abdd5eab3575d,0xae7a6eeabcd75eeaa4,0x3025424ac687421c86,0x25b559aacdd0254340,0xed6a840254573e7ee3,0x245b7abdd025467eec,0xcdd0254542012a2a77,0x9ece7330cf6b280950,0x1fb55f7ec095004a80,0x37dd539ae5f49c9dbd,0xbdccddf604a8025424,0x25414f7dd539aea93a,0xe9393b7a38c3604a80,0x94b9e39e2fbaa735cb,0xfbc80be505f7330caa,0x39eeabcd75eaf0e7d1,0x6cf9ad5ce7973465d7,0x335a52f971632abd5e,0xea5af474fd9972fbab,0x39b7a3f78c17c90dfd,0x7e2ccc165e6eeab4d6,0x6b325f1c3699f777de,0x16739e97c10df7566,0x558a757bb9e669513b,0xc897bd1e674719ece5,0x7fbedf1730d9ce5a59,0xf539aea935979a5ee9,0xbefb3a5f2437c4fb51,0x9adb3ee2b74bfdf65c,0xe3a5f2437c4fb51f57,0xe7166511e2fb7b217d,0xcbefb385f3437de1cc,0xa33e9cdbd1cb17df65,0x3673586673973e6cfb,0xc1e7f495a20e843a1d,0x2fdc72e4975547a3dc,0x7e5b7dc12fdfb885c6,0xbe9dcd97efb9796e8b,0xdc44b285dc2c08f190,0x4d79fd1e8fcff99fe7,0x26baa3d1e798]) (by decide+kernel)
def stopd7_43:=stops 40 [0x3316e13317e1025cbb,0x109f2971fc204096e1,0x1083621f2104dcbd49,0x5099a21fa1025e21f2,0x7a84081887e84cd10f,0x10bd081025a8408188,0x125443e4214b97a52f,0x7c840510f909a221f2,0xa21ea107443f421688,0x208887a841110fd083,0xdd08b885e847c42f4,0xb844c5b844c5f84491,0x2022075ca205d84a45,0x9f2014657847902bc,0xc218897e1086cbf484,0x83dd504687b840c92f,0x11a0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 582 2237 [0x60308e781a84eeb24a,0xcdc102489039adacdd,0xd6cc92824898660fed,0x501cd6cddc1ff8e314,0x71c669ad232ca08124,0x40922a0e6b66ee02c8,0x1bb93e38cb35b59a50,0x4890085a4fce52cd65,0x1502ff7122809131dc,0xf68a56639ac3c705c9,0xaa5e060d580959ff3f,0x648b04fd6494cdda66,0xacda19cccde6b550cd,0x5410867de2460122e3,0xd02923206735bbadad,0x2363b8a48c8094cc48,0xc2719cccde6b557759,0x9160c329ac48c86245,0x551cd648c862460358,0xae9593a7619cccde6b,0x74bd04542ee304541c,0x48f06247427ee24703,0x4d670a50248f84fdc,0x8246804a3808a82480,0xef3304e6b551cd648d,0x99adac52f1467330ca,0x866b247037f2940d80,0x1d09ca50ce666f35aa,0x19ccc129a06b819ac9,0xbc48f0c7b588f40cda,0xc01ae39ad55d0812a3,0x288d9006b829dd6035,0xdcd035c0cd648f84e1,0x2111ca480019ccd54c,0x543359206092201289,0x23e83789211d1fbccd,0xfc09231d9e24846725,0x517a512423adad2511,0x5478944858ee6e799a,0xbc10d50cd6490017ea,0xf24907376b2c66b087,0x49382498124a1bb8d,0x7c67b39af59612806f,0xca71461b59ccc2fee3,0x12481a1b19c07b0f7e,0x25437bac528a05bff,0x8e3043bf58a5324a66,0x4092520ee77eb12503,0xcd9caca2ef124a0250,0xd0d84a24980c26639c,0x9ca09ac5f17f89270,0x5a5e5cdcdcbdc4948e,0x34adf619bd365d869a,0xbb2d5fedc124a81bb3,0x58092b192b4598a1ff,0xb7b627aff06447b092,0x8b5bd]) (by decide+kernel)
def stopd7_44:=stops 40 [0x437da05197e266d0bf,0xc218896e91a13e1123,0x7b8408f687b840c92d,0x52fc224686b8468146,0x105ccbd0849e5e8426,0x1ee107323dc204997e,0x8647b8464e8f754119,0xf641465f899b22fc20,0x1265ba4644f8448c8d,0xc828cf70811ec8f708,0xc20e947b8448c8d708,0xa27e505197e125083d,0xb082865d842532ed24,0x83ec20e9479841d28f,0x1f28bb092841e61250,0x5dca0a32ec4ce51761,0x44928db94116]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 561 2349 [0x664e9c83f906a9b57f,0xbe82127e109e7ecb32,0x840d0357e064fc219,0xe59f705ee8f4781080,0x582127e127ed093f27,0xedeca0621bcecdefdf,0xd7faffeb55bdfbaf4e,0x2f58d7fb078a1ad53c,0xfdacbfd7ff43acb2f4,0x2cdf36f6c50d73842b,0xfdb7fffff9e6568fb6,0x4210eeb0d81120735c,0xb4ee127e30ee1987df,0x128337a6cc1fb2e9d3,0x799bb867b09adadd4e,0x29f7eea8cfbbdc3ab7,0x7337270d593a764ed6,0xc39dbfff5ffffff68b,0x9fed7faff27b37b4e9,0x5fe9d3b7bf7ffeded8,0x2aff5fdadecb38f2ff,0x983f87f4e9c8354d93,0x424fc21f6d27e14cf9,0x781080084050337d50,0x3581c639f705ee8f4,0xa0c3c60c1093f08be1,0xffe303d0b4fd6a842f,0x357fffffdadfffffed,0xfffb6f6dee3ffec1ab,0x40891ec0890defdb37,0x43bf4d866127e4fd20,0x11bffc2334ee1f7d08,0xfb66f7ed99a04485fe,0xe0843b849f93ff86fd,0xdaf7dc108770fb0fbe,0xebc503d0b09dd6294c,0x4c67b081a9cd7d6f7e,0x8e6b31469299aefefb,0xdb4ef569deadeaf799,0xadaa92a1fd73c79bb9,0x71e7d5eeffffff6619,0x72df9f279c79bb9986,0xfaf5b4a7cd9abdd6af,0xc94e2047128e72ff5f,0xe79bbb379f729f72d9,0x6488fbabefdaca6ebe,0xfcdbbd65705a8fa84d,0xfbd94a29af3cd6e6d3,0x37001b836b973eecc,0x8426b5e5f57beeb54,0x7d9cd66a8f25551e8f,0x3bc1eeb087b89ff]) (by decide+kernel)
def stopd7_45:=stops 40 [0xc74a2ec50c7b49289b,0xe5082ee53a2ed54a2e,0x78bb48a8e4fbdd8427,0xc20ed079841da0fb09,0xbb09a041e6134083e,0x80a32ec4cf417611fa,0x4d8449a0dbd01165de,0x5e84285f04285fa4d0,0xf6c10bf0958bd08172,0x4fc81fc2482fcc7c7,0x101083dc20e047b846,0x8fa48089f089011be,0x2287d040450fb08206,0x1563e4205c823e420,0xd840480fb6c1011f61,0x31f045]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 897 1083 [0x3204aa8a1734554e1b,0x1e0810944ab047a3c7,0x89430108770fb0a4d6,0x252405bd08c9461efb,0x9255c2437dd64a68ee,0x50b9c2abda28ec9581,0x949adb9baec74b0ec2,0x6233867920738ef3dd,0xff396fedfd265bcd9,0x2b238653de5372dfdb,0xdbbd650cd79cb79bf9,0xe6fe32826b6b7f6d3e,0xed5bdb9eee59bb8207,0x35b324ae6fe333ddd0,0xffbad9bb89f93f38c5,0x8ee88670df7ba127e4,0xb092895a0d29b2e411,0x77591a006711003895,0x12bc3b99b24ae82570,0xf18c95f1afdfb25087,0xc4b10ef12c2389601d,0xdb6eb259037592c61b,0x2cc389651c4b00cb75,0x79bdf0fee4b40259c1,0x812d212512c23bbe1b,0x3825b0712d6066b25a,0x1d90ffdcc4b6819c4b,0x7fede4b7825b844967,0xfe25c43789701dcbfd,0xb139ae252ffe259c07,0xa5f8944b10ec5bb14f,0xbe6fb6ebec79bba253,0xc804d75fde512a63df,0xc9421d98dbd6da8f25,0x6b8f707f0feb2bbd98,0xb705944b18e09d98c6,0x31549a6da2540463c4,0x7dbb61359be6fb7897,0x5d10fbed64497408f4,0xc26b22b41cd6440869,0xaaf689641df84ffbd6,0x8f1ccc7143e2862e78,0x2b4710a602512ea11e,0x89681dc8dbc08d26b2,0x2525d877377592de3b,0x924d752c211d3047b9,0x4bb860cdf168474d04,0xe84531492f209780d4,0x469022dc3116e3a125,0x7808c236023c046502,0x4be025ec3360236c04,0xc20497e0125f4648b2,0xe6609ad99bcccde786,0xc9800c5284625fc30c,0xc3d987d08e9c3a1f7e,0x30219b661b6cc36b6c,0x4f6e60930633926081,0x727dd6986c24c2028c,0x86b3798205ee735b37,0x837683ee6b1dcee4c2,0x609da0c63248921261,0x7261c7683ed07efdac,0xa786ed07da0c605eef,0xbb41b37683ed06f023,0x4c482620743da0fb9,0xb1817b930a0e0474c,0x80c45c06b466f8cdfd,0x6bb47768c2311a608b,0x5066bb46d768eed184,0x12f62b2ad5e498b04c,0xc9881ccc46a0626047,0xbe0a08ddf8d9898a1a,0x6b2624711aa09821c4,0x64c18e25f452ff262c,0x49861dc1261423c21f,0xf07e1a0849f93fee68,0xb8a27e4fc2125f8066,0x45f09308220498c039,0x7edeef708498d08f08,0xb49febd6127e127e1f,0x804a66aa6b13f27e10,0xd9b263851c6a081238,0x20498f01294cc72998,0xa223dc926441320398,0x23a9024926b916108e,0x930c11726483311c60,0x8a629265413282a89,0xc31174188ba03024cb,0x31899707024720235,0x3ad808f01193320998,0x933832459266c1334,0x7ef8a3369ac1024ce8,0xe181ea06de666f046f,0xc4cf8c7846267830c,0xa98181ea07d40d89a0,0xb30c9a21d626847423,0x19c934809a31d6d987,0x8c4d306239473049a5,0x4cb866c7e3c24d381,0xc4d4826a0311cc09a1,0x25087359e533049aa0,0x2049ab0735f5bdfb]) (by decide+kernel)
def stopd7_46:=stops 40 [0x905d82905d840520fb,0x47d8404c0db903d84,0x80841f6107023cc20e,0xbb08f045d840420f30,0x8089b089011b60822c,0x2dc209196e1048cbf4,0x4fbdf8fef7a3f84209,0xec3cc7b081e65da4e0,0x20fb0838b1e6107163,0x47962ec2161079842c,0x4d844858db2c1165d8,0xf08a0bd0818e5fa42c,0xe107b85e8fe102f4b,0xf089071be1070839c2,0x38f5083831cf748389,0x20e507b8430]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 892 2476 [0x628eb3e285d06ad6e6,0xeeb248921ab55badac,0xb6a181a86b922c946e,0xde065c1b172d8f1688,0x6a004480224466d6ac,0xbbad5e225d73842100,0xaccd18ce4cc692b5d7,0xd554200d42a735b5bb,0x200890d6ce40b6ee6a,0x350a80d413b85f7011,0x40257d63a10f876ba0,0xe66e66e80d4266180d,0x7eecfd09263ee3e86d,0x9932ce066e19c01a86,0x688bc45d983cc0303f,0xa633946c820d904184,0x501d9922c63162c631,0x9bb2ad5e73b302a001,0xd2bae4abd55cf2730f,0x3ef355bc84b294a8b6,0xfe33e265f7337759d2,0xcc738f3eaae7afffff,0x4b3c79c6793a47c5dc,0x5f69736622eb57b95d,0xc66b3a87de48594a5a,0x6b7cf5aff5ff39f152,0xe5b3929c740fbaa44e,0x4da6ebee79bb82653e,0x4d75e6ce5a9f7ab544,0xc9d83ee591aebd6108,0x7c98b294bcb6d37594,0x2f5843dc6c8ce6b520,0x654be3a5f71103e09f,0x1741ed7783dd610fbf,0xbdef78bd0bd2e2c5de,0xd61e0810955d7ae931,0xb0a52c2518fb90a194,0x8693f3a58b86bac288,0x37775b67dd3985a03b,0x4629ad98a506bd68b7,0x99bc702f28670466f0,0xcd6cddc9f1c6794339,0x59b14f8e35ca0817b8,0xcf8077003b8494735b,0x286d0df742905c5fe0,0x935a403ee4fbece6b5,0x87421f8386c2020e2a,0xfbe820e2791cb84aff,0xbbeef49ad211f2f63e,0xeecfd3bbbf7dcd5f75,0xd73f578f3c9c041c67,0x79d657ffb67c53ffd5,0x9e4bb9aa33933ea8cd,0x7b97faff5752cae7d3,0xacfbabffb9f32e26f5,0x16ee5319939ada52ff,0x5f73cddc453a5fee89,0xaa226d279cbb76dcb7,0x4ee7756ac26b37dbd5,0x3595ec917cb09fbc8d,0xfbcac26b4c86735ab8,0x7bc5e85fb403b8d84f,0x8d184aa9dcef540def,0xe62ed02f424d6998f9,0x924bb93dcddd699f74,0xdd2f5aac99be21e8b1,0x822a40ca2e90a2843d,0xb77ffc5b40d1638853,0xb98f1f3d0d7b8acdb9,0x193e3697b8a5081a86,0x162854912412019c80,0x9006226697ba9fa7e3,0x48051e30f38038e3a0,0x120009008f1cbdc50,0x569489698b054802a4,0x72cc919de36cf88abd,0x3902a5dd9c8873245a,0xc52630a742a230f3c0,0x94a304ac02563a504a,0x7d39f02562ad994861,0xfa9bd5866d990c3294,0x2ff06b5a0c5c5f17e6,0xd87d85bd398be13846,0xf7ba3d1ed172c5ab2f,0x7240bfdc2febd6efc5,0x46754a32ab4a0da9e0,0x8a519d529acb5e2b71,0x17b]) (by decide+kernel)
def stopd7_47:=stops 40 [0x4e7b84505a841ca0f5,0x7a5b841c17a7b841c3,0x89071ae102f4b71c1,0x4c97613f17a103ecbd,0x5daa484faa08f2bc20,0xfd23a27d5247f0820a,0x782f4278107e840892,0x17e13617a136083f42,0x3c415e1023c41df984,0x880a32bc2080a33bc2,0xd93dd20827c224106f,0xd53dc2044883dc2080,0xb041ee13c083d42080,0x4102727b84d820f509,0xc266107b8420f107b8,0x339c20478839f3082d,0x1120835c2080a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 560 457 [0x19003ee297b89f415,0x53e089d0527c05148,0x94a056725b10031d70,0x3ea0a4ed0271412d20,0x7d8478fd20064f2029,0xba02729e3156310032,0xd6276c04625a82408e,0xacc4f8838127dc04d7,0xc12d6094b0527d4714,0xdee95292a464fc0279,0x902f15431d7807a42b,0x595432a871e394a4f,0x4f48293b809c61e0bf,0x75aca2959bb9989f50,0x7d824a19c4b60ef05f,0x13f03bc108cd64fb82,0xcb3594a32826b27b87,0x8f695bc5284a08cd6c,0x95b4d644c0ee386d1e,0x7713f238e314d6cc92,0x2453282049fa0735b3,0xf7bee27e8705e57767,0xac928a6b77ede17c9f,0x1cd6cdddcff1c629af,0x73775a429ca08127ec,0xaca39ac617b93e8f73,0xb41768be4fd80f349f,0x3af824d63dc5dcdc2f,0x24f582973964cdf10e,0xc8eeefb19acbbcc12b,0xfe06c93d83b3959c44,0x3dc4fe86ee8476004,0x327a83313ba1896d01,0x927b411049fe19c96e,0x6318b27fc1163909c5,0xccf71c8b6317d9cf73,0x25b812983bd92f10,0x221959084500825650,0xa68e244c77049fe0de,0x13fe1593dc096f04,0xefd843dc19beaa6f28,0x5c5f17dee8f47b45c3,0x4e38ee28080e7605c,0x18ee17f85fd7ac9de,0x109a917548850c0445,0x5c8d9b88a7045c8c76,0x4a27ac77140a0a041c,0xb075bb8a060dccb35a,0x63b10281c0e64f5027,0x65c8fb8a09050402e4,0x7c1390097004a702e4,0xb9194180a0b0505027,0xa05078e28387141a28,0x286b14080a101ac93,0x94f1c5c8fb99b9ac5,0x4aca12045088e292e2,0xf682262fe5fd9bb9ba,0x9a44f6822eee904564,0x8a111c510ca2194143,0x282c14e284c72cd6b2,0xee84a0c1dc3358ca22,0xaca513dc09141c5090,0xb9]) (by decide+kernel)
def stopd7_48:=stops 40 [0xf08f08b2bc4cc23caf,0x11e5ea6b8fe9023c9,0x8f7c12ec23c94cbb3,0x427c4cd213e10e94bb,0xbc21ce9762ae2f8ab8,0x597c9028c9f08b0a32,0xe1084f841472ec206,0x5f1d384597c9022c9f,0xa1963f0658fe196116,0xcbb3a908b2efc04597,0x1165ba608b2fc51c22,0xdf0e117c38422c9f4c,0x19ba1042c9f08902b4,0x593e11228f9be1123e,0x3e91f149f10b17d208,0x1365fa47c927df1d21,0x5a218bf98]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 723 2245 [0xe62abb8a140deabca,0xfca2ee24940ce01cc0,0xefb89431c129c4870e,0xb27fc707b85fee27fd,0x148f449a316a6728e6,0x8f69621a4a47a901cc,0x67bb3de97fb928543c,0x4e285477548c4d79cf,0xe6ee6e494419ca79c9,0x944b10ce58665bafb9,0x4dd7dcf67bb253a5f8,0x6b66edde718a6b6649,0xb0f7ed65040942c0e,0x18c351f5ee27fdf65,0x2a23bece6b7e5a4aee,0xba4d658bee25c877d9,0xede5f7db7e1705a8f7,0xb24f47b24b424d658b,0x490c013bac929bf15f,0x735b5b5eb680d41e0,0x8886514283b8204a17,0x2e03cd27f728926033,0xb8bfdc48a0244c7714,0xf16929baca000139a0,0x9731df64a90efb39ad,0x14c0a180935952fb8,0xba5e5ce314d6cc9282,0xb49410250c839ad9b,0xba0efb255077d9cd6f,0xe0b51ef709aca17dc4,0x3d94302a81f83f6d04,0x4e38a191efd93f27e1,0x27b02983ca568f4792,0xe63b85fc50d0ce534c,0x8a1b08f47dbb6d4780,0x143a1b9287004f64b2,0xf0298014c026b28787,0x2fa2586ce5143e11e8,0x270d8402983dc6245e,0xa82014c1621a465269,0x98144012129349386e,0x2935952fb717df7d02,0xdc9e00dc9392231cc7,0x6f1778e014c33dd9e9,0xf650e0aa4d3a945108,0xd1f6ed84d66f9bfcdd,0x1d0da286834a288823,0xe1084d65118e4fbeca,0x50f0179ca289023d1,0xde09250511837ca21,0x8bfb8df37c67b28940,0x9eca1f0da286c54a17,0x5128e289037251100,0xf9bea6f386d6534063,0xdf6303944c1af77bde,0x877cc72935942fb616,0xcf5ee4f086e49cb190,0x23e5f3fe7f6bdf39ee,0x7a408404aa8cff9fc2,0xba280fe5e5da8faa4,0x5874d8ca765d0407eb,0xeb28997544ba8e9b25,0xfeeefbed740c902f8b,0x210040f4007a009ac5,0x8f7a3def38776cde10,0x3d1ed172877ecdef74,0x12e1ef48776bdc20ba,0xb2fa6ea03f089025c0,0x24f81b24b804a265d6,0x4f1037544e6026301b,0x3d02cc14042a89ef0,0xb31dd6d02100408405,0x77ee3b9dd656bd6300,0x3b85f27fd3b944e0ee,0x1707e0fda2e7359450,0x705d1e2e90ee514817,0xbb64a2a045af1894d6,0xb9462515026b2c234e,0x5f40dcddb5d9601e]) (by decide+kernel)
def stopd7_49:=stops 40 [0xfa1367031faa9618bf,0xfe1365831f64826c31,0x13640bf09b385faa58,0x65f84d962ec104d976,0xe9a08fe13620bf1c13,0x6a97e58354bb241aa5,0xf115985f86aba2fd50,0x1f622a7031faf9618b,0xbc455f3431f622a583,0xfc4544063bd508a863,0x15105788a822ae0062,0xfd987031fa18c14bf1,0x62fe6160c7d929818,0xf982031deaa6063bd3,0xfe61c2de61c2fcc147,0xf66282f494c2f494c2,0x26442]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 353 2603 [0xb1879cb56d7ca49296,0x36376b155ac81d63e7,0x889cf04cb7df848d90,0x8e7fcff4eba5b3fd39,0x358c36a75d3afae563,0xd6489aa01e800f41a,0x6ec94840d8a36a407a,0x93737489aa086fd608,0xf2494d56b9253620da,0x31f539aa6ad8634a75,0x3089ec5226aa24b1ac,0x22f23d63b73ddd8d84,0xae72cc722d0b73ccc9,0x8bad1666c768d62c2f,0x5993b3363d63c74964,0x2ce3c76b459a3c76b6,0x8d309a333a3ee6c946,0x522eb113c56c31584f,0xd318ec4516297a4d57,0xddd508dcd52d7ab630,0x418c6268c6ddccd1da,0x1229aa091226a59899,0x7bb1b2469ec5318f52,0xc31a6557b99bb35c95,0x7221ab347ad1e3f743,0xc7acffaddcc7e091ea,0x96b9cb34c8b3372d68,0x247fcf2523840f735c,0x3731f9]) (by decide+kernel)
def stopd7_50:=stops 40 [0x9858bb9808ab9808bb,0x5530bf98e8bf4d30bf,0x5e18bf9820af5530af,0x7e8c2862fc4d4317e1,0x831f640e063f491c0c,0x9d8385b9c1018f7385,0x7862f6c062f4e160c7,0xc823818f91350c5e85,0xc5f920f12fce160c7,0x9160c7d922018fd121,0xe4970637c908d863ec,0x317a483c431fab8313,0x1210c5e920f12f43c4,0x3e49020c74920418f9,0x31f2482a431f248b06,0x18fd243831fa4846c,0x121]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 581 2624 [0xbee56357231b3d6b91,0x7b92910148633ddd8,0x31111041460f5c758a,0xc60cfa06cd1842445d,0x64e0725220291464a7,0x9eff968f1dbb96458e,0xf1dc948c3b8dfce59b,0xb7326e4a45158e1016,0xb1f392910177317b45,0xe70ccdb16291814861,0x59a31408148e03d800,0x92198a480d6ac70554,0x55414960a4a19c9114,0xe8055465ac1220aa80,0x366c63220be86e5a0b,0x367fa692d9ff92ee53,0x36644cb99559a3079c,0x3d9ee663766a871e3f,0xcd48e3c77dc6ccd48f,0xb5437d8612930274ec,0x59337d06de67d46c52,0xcdefd8caeb24d6d0db,0x8606297b4cdcd67807,0x6d99b1423172c10c00,0x63c7eb162ca4d1d0d6,0xb173fca4e010d98308,0xe3fe3c7e96a8a973fc,0x6a44ff9fe30d0ea71f,0x4a00a4f13fe7fd9630,0x8c29c8f39c78ce3f71,0x1ecddce30f1ec3fc7f,0xd943e863c7eb149e3,0x3f738a34e5270664fd,0xdfef1e3b314a013b35,0x6294433363f7dec91f,0x81c764924898252906,0x3294c335061e2386c,0x998a51012950373336,0x94a603c5290094aa1b,0x83c502922084a55010,0xf54470bdda04783cc8,0x3658630252b0b20610,0x8294c478e12930731c,0x5c33714a8023fda047,0xdf11b142d8252c0629,0x103638ca5904cb18cf,0x5b11dbb1c21e94a5a0,0xff5b39297047e091ca,0xa245c7265c70604759,0xc7b1863fdb1ca5ec7a,0xc59e423770c8e2ea86,0x2e88ed1dac723b478e,0xf1e52f88f1ca5e0cc5,0x542c6084a600719fe3,0x8e221058c52d86602,0x9843c0d8a30848e2eb,0x4094c623c729880c62,0x8e52d0ce7bba129900,0xca651d67e9d3f638c6,0x36c0c6091db39ee8f1,0x42533808cfca660d0,0xfd8e119b1ca57118f7,0xc3ba3c729a0759fa74,0x58cf672535029a414b,0xa6c11ca5f053]) (by decide+kernel)
def stopd7_51:=stops 40 [0x3749400c7e92e818fd,0x4dc317ab8313a49706,0xfd1c1a21fa583443e4,0xe18bf20b205f880d10,0x8e0418fb205831f616,0x1f60833a3ed5020c7d,0x60c7d8e2c18fb04203,0x2c2031f65833a3ed51,0x62fc306397ea9218bf,0x7ea87063dcc062f4c0,0x7d863f4794317ea931,0x7aabf063f7f062fd50,0xc31f6a826431f7f831,0x7a18bf542031eea861,0x7b866862fc5ec317e1,0x44862fe0082fc40674,0x3c080c7e8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 403 2658 [0x729b4478e9ca6615ee,0x8f1fb8a6e152b67ddf,0xc470c78f58e1291ef3,0x414d02381e623c7299,0x71e384094dc23c729b,0x813c1b01b703e8599,0x3011fed023c292e3c7,0x2eb88e2218081e600f,0xbc33f67f740c7f848e,0x33081e60207980c729,0xfecfd9f86a07988f1d,0x9f8ff29b0478e53501,0xd6a6b359f8ff1fecfd,0xe30b638431e394ad8e,0x33062035bbfb3763dc,0xecd96b77759fa7091e,0x9c94d233dc5358cc78,0x1c4764924899899b3d,0x325dd1d9d71dcc30b,0xe4d8c8991164f9b14e,0x478e518ca720538868,0x192ee2268e84b229cc,0xf964c53a8ee6cd8a74,0x70ca760c539837c898,0x7192ee2264e9ca7204,0xed06aa266376e958a7,0xe031bb7714b728d241,0x6631cb32ea81c30129,0xb20bd055867bb252f7,0xab0b9061ed029e40b,0xa53a829c014f60a7a0,0x3e81fe53e066ee2978,0x53f0ec9102ac015605,0x4899881551937ca7f0,0x19cd1f483db0c78b4a,0x2a04334bba0f19500,0xcd69495080a830541,0xc63fc7ff4a54280f6c,0xa5914ec0a7100cb0b8,0x2c8dca810c53f82263,0x22a08150018df2289c,0x9248998a5e295b2592,0xb6e96e2183a223c74,0x296aacf4a3e48a7e1f,0x9b8460e980f7834489,0x367b3]) (by decide+kernel)
def stopd7_52:=stops 40 [0x1018fdf018bdf018bf,0xf2fc2bd917ea163fec,0x15e58bb0415e5d820a,0x5b857882fc705796e,0xe083dc4d4f04bf0af1,0x76086f4bb4d91fcf04,0xc2ec4d4e323dc6f4b1,0x26ac8bf1352057be79,0xa7191eefa62fbe88fc,0xaf2430a57a6d8fe30,0xc2962ec10c297630a4,0x5f8549c2ec90238758,0x5dae384f9c805b9c80,0xfcc70b7cc70bf09738,0x22070eb4c70b74c70b,0x381925b8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 477 2137 [0x819cf7150e0a861dd5,0xfeb030e0d4187bc0a8,0x281b929dc14e807f8f,0xac4b63fc4360c38c82,0xf53b6efe725448cb4d,0x969b68c59934c6cd31,0x3737a4d218318018c0,0x915445da22664d30ca,0xa34469ed252daea4a8,0x28a1b68ba7a6ca4f0d,0x4f69290977c25359e5,0xdb4d229452806d1a03,0x8a8b5456d19e3ea5a9,0xa4d168ce1b4a94d26a,0x7efb4668c224a574a9,0x593a7604240212231f,0xf5252f7d9c4f4ab0db,0xc7e3c2648e00b28cc1,0x471f8fce7bec64426b,0x450aa09ada9e5f97e2,0x118a57b622d42764e5,0x2736bd631825331cd6,0xe44c9d3b4998986514,0x2f7db7e1274ec45a84,0xb6fc209f15f4a7158c,0x3b37e2be94e2b185ef,0x119ac2448b9b12949d,0x8a5ef1c37da32c6909,0x4e691663945ef14a33,0x522dd61325359104c8,0x540ca4e9ca6b22609d,0x5b99825331c3b8c602,0x28e6b6686fbcc773bb,0x9eca8b1cc79b7bac1,0x947358427b02786ca,0x39ac2314aef0425260,0xae6e66ee6d7ac6304a,0xde6b73304a39ac2314,0xccc328a8c013db7066,0xcda6094cddc902d2bb,0x9f004f8eb14a503dcc,0x4ca1813e18a566940,0x10813e0a]) (by decide+kernel)
def stopd7_53:=stops 40 [0x2dce08647baa38c8f7,0xaa70bf093385ba869c,0xc285f1c285f8aa8fe2,0x2387b9c604fb6385f9,0xaa08e1f608e083dc70,0x7d027d52ec55411762,0x43e811c287d8818238,0x38c0db6c08e1f608e1,0x608e083ec702387982,0x19c2fdf5c7f047041e,0xd8e3858f3123385b89,0xe17670b083cce16107,0x89385f892882fc264,0x6e24a20b71253820f7,0x83dce080d93dc494e1,0x83dce080d53dc224e0,0x70409c9efb0e0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 471 2698 [0x3e3db013e009f00a60,0xeea10db53b27027c01,0x764fed8d9b4e546809,0x4e9dac9d38c0df43ea,0xdf232492463773a836,0x21201090b19d419c0,0x90084828c08486c7b3,0xe2a3c151c3a1f7ec10,0x4490df03295203b931,0x4435453148437b8e92,0x519d3184a93054902a,0x35be319d31840e48b2,0xf42118a95054a0053c,0x3a439be319bc206f81,0xff18ce90db2ad5e4a3,0x51c0a97054b0061836,0x662a586b662a505171,0x71aca951545478eb27,0x49251bb9d11813e0a9,0xd6e08ce88ce06f6192,0x922ca460424021231e,0xd6d629454c82a60743,0x6d7736bd6318a5331c,0x5abad55d084a6094d6,0xf1e54d0e4c78653353,0x5210de63a4912437a0,0x2a7415380a9b15514c,0x406103922c94674061,0x833029e014f16f9c67,0x40de83e87ac54f82a7,0x5abc94673c62f188b8,0x1861bfce339e36b65,0x5303b455082a80030c,0x8f29454f019444dc79,0x3ec7954035a74ecddd,0xe2a8863f1fd8fc7bee,0x819454c8ed63f1eccd,0x11ac09f004f819454f,0x3da39aca324ad7acaa,0x276f35865358257376,0x9f61f274eb29a43282,0xede2a8c013e009f09f,0x4735846b94d027c274,0x22e2b9c32695bdd609,0xbe3bce70cb790f9249,0x8bc46d26a4a5057c02,0x28049415460aa20092,0x5d6ef02be015f1dc09,0x7780da9144415483b,0x154a011405ccd30b21,0x3154e35a72a985]) (by decide+kernel)
def stopd7_54:=stops 40 [0xb2ed3747f20f3820f7,0x1ff10bd14b2c5d8214,0xf6cbb241fe5ebec8fe,0xfe08bb0ff7dd2ec3fd,0x5b87f8e2fc3fcb1761,0xfc416e1fe20bf0ff1c,0xb17608964bb4df1fc3,0xfa6785f92c882dc964,0x8163ac93c2076bca45,0xbca440ef4cf081def0,0xcf0ef24f0b1d61a23f,0xffa3c2fc93c1077921,0x920d12bd73c27de402,0xe1de49e08d9d61a237,0x2e7867927900ef25d1,0x1a23ebc0d12f49]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 408 1947 [0xffbfee8c6a0b582916,0x1ba0b58ec7b86449bd,0x21035ea4e04247a3cb,0xaa949cd6123d109d12,0x8c58650ccb79acf288,0xed244d7521299b9fcf,0x5c86b5ca59ddc8ce66,0x5c829ac267b80b900,0x4a66d14d6123b2999a,0x9005c8e7f8e3378e31,0xa81cb00b90b35f580b,0x11cb714d613372998a,0xec5b9ef36525164a35,0x6e4b3d18e7b99bbb9e,0x18b0ca79c722cc45d6,0x46a9554d524494ad0f,0xf736bd6d6194cc7358,0xdec8ca29af39594513,0x44cc4c52f747394322,0x4d2399084d6395dccc,0x2f155239ad128a2f19,0x10c689adb823242881,0xbe84aac04455582aa8,0xe62aac04e2aa8778e1,0x39ee609cdcdc55606e,0x58427358782056137b,0x55682eb2c36d609c93,0xab00ad5955e088aae0,0xac87156239ac928204,0x81a849c2196b437812,0x570ef155a3bc30da4f,0x23cab004d0f48aaf05,0x46212926b6e08d3286,0xb611c5655a0e2acc73,0x15fc5718b45]) (by decide+kernel)
def stopd7_55:=stops 40 [0xbe3faa1cf0ef30f0bd,0xc2f5e087477bf08fef,0xb121645fb41212ffc3,0x4a917e49317e4825ca,0x17e15240bb240881d6,0x1fab8813e42017fd08,0x2a440fd2498bd24988,0x7a481103a490220769,0x1925f920c12f490db9,0x5f9838fe48c1cbf24,0xfd73427c92e686fb48,0xc247f246125f920932,0x913e4973237e0322fc,0x17e49b17e48a17cb9,0x243811de49813e49]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 552 2741 [0xd18a4aaf764d79e891,0xa31609f08a2b6e45ec,0xd50c6577067135b315,0x14862a34d9924c533c,0x151a4898dd69202900,0x58467e46319bf08d87,0x76c7e98ad862b48c11,0x8f1c06f156226ce6fe,0xd6095f7ce9d3e76226,0x8c309ba410279f467c,0x5d48aacd52608776e0,0x816cfaf3686c206aad,0x31a018d0dc4118e1b2,0x5ce73ee66e2cf8b598,0x12866b4cfa33686c73,0x517f110664119af816,0x91fb9ec7ac7ac63d8f,0x5ab791e9b2cc666a56,0xf0e679a48b43bb4599,0xb2157a5d56d60cde81,0x286e62ba8c5752ab55,0x7594bcccdeeb0cf6d6,0x500b96dcb5bdfbeeaf,0x6036c01b602072b186,0x7210d435662940db0d,0xf6ddcc1ac59a071b16,0x95fca3248921ad7f66,0x81cb875fce04a5220,0xf3e4dbd8435fc2357f,0x92084ffc210cc883ec,0x10ae6d0d73119ff842,0x7d840c12382c7d09e6,0x840042056ac259910,0xc19200c903ff684ffc,0x9d9bdfb0d5a2cc5038,0xba9c21cc06492486ac,0xd7f281189fac4513f5,0x21f619910593f7eebf,0x6441f6502922084ffc,0x1630d7331bdd5ab08e,0xac49ff84ffc206091c,0x26a01350cdcf5a031,0x1350118135009a86b,0xc1035ea6a4552a826a,0x830008818f1ef393fa,0x3b5817a0445f6cdc1a,0xfa2e102f7382e1ce9d,0x8136009b066e7ad058,0x9b008c09b004d835,0xbbcd9aaad5d55d4136,0x23edbdb167ee0d1b7]) (by decide+kernel)
def stopd7_56:=stops 40 [0x805ff4045f920420ef,0x47792a857ae044f82,0x4b8119e481403bc974,0xec936047d920450fa2,0x6ea0f60aa176481203,0x20eb243811d6481303,0x4d82805df4045d9204,0x228759210304752e04,0x24d811d6481143a890,0x2ac902a875920480eb,0x64813032c9542ac154,0x465920500eb25d011d,0xbbe858bb5011ec92e0,0xfd02a4bf5c589b2d00,0x525dae0a927c2a6017,0x15300bbe81]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 1015 2261 [0xc115c42356f7edbdfb,0xee56d02b031e3392b5,0x7a0c49e2d162b807df,0xad804cd18b3030001,0x157f2b842b2b7415b6,0x181a9c0a422b64042,0x3d56d021015bc0256e,0xe10b4ffc27fe17bbdc,0x758212b8804567fe7f,0x1332c361095c619821,0xedbdb7b58ad9bedbdb,0xaffedbdfb6cb27f6d,0x410f5584330db42572,0x95c808ffda1dc3ec2,0xce4ac80411aab12441,0x9813026a0135057286,0x5d20ae80445738662b,0xc10257583892ba8111,0x57702bb415d80ac90,0x5788f644cf95e00aef,0x917b6e095e60af2044,0x5062b9415e808b1ecf,0x7c02bdc15ec0af5056,0x75ba412be815f231e5,0xe363caf2057d8c791,0xcc1ba430257e8095f8,0x62b2c10c6af58a115,0x108ad5f57caf50c576,0x425800222bfc15fc02,0x2c08160219a0308e97,0x82856cc308b0405818,0xbb8a5d0d5e6d85d565,0xd0305fa9c8acac0010,0x5983211aa705ca04af,0x604d8026c0af60d9c9,0x2c1c2b5658302bf82b,0x7382662c242b565840,0x16188f105850e65845,0x33ed9cf14bc33f7316,0xb5657f82bdc15da3db,0xc341c565860222c182,0x67d988df1d9e6c8c22,0xae804115961c08999f,0x2bb8673c52f8cfc308,0x1e583856acb00057c0,0x96115d21a4587808af,0x6e3fb1f8f6238063f9,0x2bbc63d8af10c56082,0x5e3ca1161015a74f8f,0x902bd03377374b1e71,0xba8104565868284c57,0xf9057802b081770c22,0x658682c242baff5fca,0x2382072115d60e1045,0xb2b0c349bc5300091c,0x6d3ff2be804af301ea,0x962b2c3c0422bf4045,0x10c6218c41188e20b1,0x4910c6084103b0863,0x6053818c4962212588,0x20537184612492109,0x45d2962c48313311c6,0x24b14092c4c2488233,0x2004623902c0962a02,0x18c58b8662c582462b,0x96340204b1904458c0,0x72808536192492cdd0,0x6c316361ac564838c4,0x2c78163a3ac58e062c,0x25908e84b2004458f8,0x758b230c5910649124,0x964a088b240d62c6c,0x3a14d4658b062c480c,0x358b1b0c5650eb11cc,0x9482ca0164e3a12c98,0x560b241d6e904b2a05,0xb804b2d059602c8016,0x3ac508b170dd21812c,0xc58e062b2c13311d2,0x2cc0165e02108acb26,0x80812cc82b56598822,0xb35044518b34044599,0x6720259c02cdc166c0,0x2fc5fdfc3211184c09,0x7483f0247507814d06,0xa0b3c059d82ce83773,0x36c2eab2cf82b6b167,0xacac01dc5308623ac7,0xf3025970b814e061e8,0x623b00c608f78bbde2,0x978662c9c0462b3004,0xb18045a0056acb3f05,0x988311e20b411ccb08,0x714c408ee04768ee62,0x3a0b240c58f8622b04,0x2cfc2b5659802ca016,0xc0c22d081c565a1022,0x64a19abc5a18e66298,0x4104565a102262c801,0x630478023bc70c22c6,0x1059482c781158438a,0x8acb4205a0056acb3,0xe081c8458d05845a20,0x2b0c0c3b94c8024798,0x5c022b2ca804b21012,0x4d09688162b2cc8116,0x1822b38c47a018cdf8,0xd2fa7e6484513e4569,0xe976bfa456313f274e,0xffbc109b5fd62b6ee6,0x23d47502f61045730f,0xce5e2b49aca65052a0,0x66d7ff6dedbdfb6d7f,0xfbe87a1bf7edbdfb6,0x8e11c57ec3ec2715fb,0x1dc5330623dc168a39,0x8adbedbdb714cc08f6,0xa4b15b7bf6cddcdd29,0x74bbef]) (by decide+kernel)
def stopd7_57:=stops 40 [0x82ec7054976b82a49b,0x23700bbe82365d8548,0x1fa48c0e3f5708d936,0x21c20ef24a0bd24394,0x402fc5647f1c2b25f9,0x23f8b4882fd70e27c7,0xbf2463a1fab8413e2d,0x3f53847f5dd09fe900,0x5372fd74027c94008b,0x2fcc2c7f30b805fc0,0xf80fc65fc008b2ffc4,0xc41a5d8ed8befcb00b,0x984090697798834b3c,0x72cf304b97610241a5,0x84b96610212e5de609,0x97205d840]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 557 2296 [0x93594ce035e0816fc2,0x9e792076fc57ec3ec2,0xc8c56dc924cb79b2c3,0x49aadb92ee59bb8207,0xa7e6484913910ccf77,0x6bfa456313f274ed2f,0x42095fd62b6ee6e97,0xbda0bd84115f43ffef,0x5078ad26b29a014aa2,0xdcb470de2d18347258,0x2d2416902392c2c777,0xedc846eefb969423c7,0x2047eff1c6347eb1c8,0x980633f2d2c478e52d,0x147247d82d20104096,0x905a30cb4b3f72d341,0x2d240422c3011fa0b4,0xaf74a62b668c7b9e66,0x12103270b8a69047f0,0xb471c158458682d2c,0xf83b8b4c05a500921e,0x5ec3ec3c535023fc11,0x956acb4d0715969a3a,0xb24458702408648b3,0x609001cdc94b4e1cc7,0xba2b8b45b9e29ac120,0xb4d0441f7ec21ee0f4,0xb0120809011dd208ac,0x69a088b0f045710e29,0x10193968a0b4101159,0x24201117ee5a786f12,0x169e382908b4204828,0x1877011e0a6d01243c,0xfd87d878a6d0483824,0x449c268c59bb9a9b8a,0x478e44529129e34910,0x9b8748b5005a182420,0x10f16a03808f004782,0x502424774962b0fbf6,0xd10115c808b8a6e048,0x54e1a5a4924b4862b2,0x44942e7f3e3166ee6a,0x9b81871d25346d4910,0x5d02d4857f2d441337,0x57ff7ef8b530ada965,0xa6ee15c56d7bd7f68b,0x8a6f052b024405692f,0x6f846cad506cad2012,0x59158cf8cdf85d15e4,0x6f1891609c63276658,0xafe3122c06337e1745,0x15c56d656afa32c2c8,0x584f15b0c5673e337e,0x8918048b818c48b866,0x319bf0ae2b6b2b5731,0x29e2b618adbf189180,0xe5025aa8e2d507725,0x3439c91772318212c]) (by decide+kernel)
def stopd7_58:=stops 40 [0x82ec704b97612e40ab,0x98204b7cc1025f84b8,0x934bf3c31ff31e197f,0xb17798117798817f98,0x196f98716f98717f98,0x9e6205be624d2df31e,0x7e61a3fe62c59e6045,0x12c5d840822ec20481,0x84098696e10220b708,0x116610240b7081505a,0xfa6885f840962cc204,0x8443bc8168875d2885,0xe1a240af202221de38,0x5ed22110ef4c4221d,0xa6885ea62110fd0d12,0x2910887e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 542 2902 [0x4470f035ea84c9104a,0x1da7c0f523090bc208,0xb9259926f365ab9e68,0x725dcb377040f918ad,0x7e36222992eee9355b,0x8fc631a3f1b34422b4,0x5249185d15a46218c5,0x82256173f9f18b3777,0x5eea46491454348e24,0xc5566ec507c588fabd,0x7fb8adacad5f46584c,0xb8adbcdcdcdccd0920,0x56cfccb0b2b78da4d5,0x1f48bfb17f64cc9bcd,0xfecddcd4ae4338ad72,0x9bb9a24822461317f2,0x2451609494262fe5fd,0xbcd629430baf1a488a,0xd99758a6b669140d7a,0x15b0c5613e34c258c4,0x26b6e6d84115cc0fef,0xac2668c59bb9a978ad,0x8a522ec069184d4fd4,0x49b98bd52979251f74,0x451e3c6363d9961335,0x42489ee2b6b2b5731a,0x69f93a7efe9d93f33,0xecddcdd2a8ac227691,0x2697ba5d5652913274,0x4e9d9bb9a969148833,0x2ec469184d4fd48c26,0xec7e95e31563748a52,0x4250a13ef5881ec061,0x661945025eaf358a57,0x30963042599175822b,0x1e2b618afa348e318d,0xa461f36c208ae60164,0x99912cdf78ad26b1cd,0x4cd8fc948c8bc191e7,0xf1cb79902d3a72c7c6,0xb18c5d8fb8a51fb268,0x3c9723e6acf25d0c61,0x36935d7abdf692b98b,0x252881619c72258e6d,0xe47e1cd2514d75eaf7,0x470cc6663c78c5]) (by decide+kernel)
def stopd7_59:=stops 40 [0xbd303a21fa2d238bf,0x70888778e5110fd311,0xbf1b3205f8ac882fc,0x20ed2fd307697e36a4,0xf4c16e5f82201da75d,0x8fe082dc81d7482dcb,0xc16e58bb0416e5d9be,0x205f85c902f4eb4817,0xcec4817e75e40b73af,0x14bf3b3204f9d8902d,0xa63c72fe91e297e98f,0x6f4bf3040bda478e5f,0x1101bd3ad30de96e98,0x207798c902fd3522fc,0xc0881d6981103ed302,0xfd3102c7da621c0ef4,0x263192]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 451 2894 [0xcf31cf4a2c1e4b6a15,0x97c65716d618a5ae80,0x5af02d707716b033cd,0xc5b58e639493594bdc,0x63dc52d7c16d433119,0x9c945a32dac115611e,0xa2f17b7a2b1e48b25,0x714ad17859e23f96d8,0x9681796dc23fc72db4,0xcb6d1c5b6009921941,0x225b70ce5bcd87c21d,0x2f17c7f8ff551c5ed,0xfe3f96de39919243e2,0x189cae60696d0bc5f1,0x8ec7a50fc3e128b6f1,0x1dae82d0285ea14225,0x8c16815422608c43e3,0xa029876844d14323cb,0x9f62c70df2c3059404,0x80b287bbdc2525354,0x2daea58a52693d88ca,0xd225d8f6b951a46125,0xf4929087784a4d27a4,0xe238b700d0d9172834,0x720473df758a514096,0xf2dcc71be33bac928b,0x96e60df37da1b62b4d,0xe64e9da6ff758a5140,0x1ec0b7405298bc5ba0,0x70ee52bbac929604a0,0x17f7596516ec38b750,0x84e5ba037cb7205b80,0x837cb7111fcb750037,0x4e9e312dd87dfee5b9,0xf37c0f6007b08b34df,0xb8b7805bb869166c4d,0xde471436335904e297,0xb8b7b05bd02ddc1ce2,0x6516fa0b7c0dc96f03,0xf6ba772df804c96f22,0x7f16fe3b9e44b7b0dc,0x4df22465c0048bcad1,0x9b922878fee8f168b7,0x97191432dbc16dc188,0x1c5bd8e37cb810440c,0xa006502dfc16fc0b7f,0x8305c100f9003a800c,0x287263217a8117000b,0xc3989bb8b8505c2003,0xb890c5c4062e1c170,0x47080650ee2e280194,0x9178bd3f7470328]) (by decide+kernel)
def stopd7_60:=stops 40 [0x34c5fa61cd2fcc647f,0xc8bf4cd0bf4df8bf13,0xfd33f497e99f9cbf4c,0xed3702fd3022ed3022,0xfd30e2dd30e2fd3162,0xfd3082dd3082fd33a2,0x40bd0cb205f260d52,0x2fc384813e28e40bbf,0x22ceba41165bd208b,0x54881de408ecbf044,0x3bc152207582a440fb,0x8ec7fa440b1f748870,0x9702fc1522ec1522fc,0x7eb1fe9082de9162ee,0x7ef1fdfb47f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 548 1980 [0xd88bf9fcf8c59889a9,0xb05517a6a8a245e512,0x71809260c55d037cb8,0x9c620cb0ee6ee01bc1,0xc62c10df4d9a6fb62c,0xc0b7205c68179bec6f,0x3d8b9005c782b14171,0xb45a312e4400de13b1,0x2e487ae3075431be6f,0x2a800da11924925c98,0x4c4ddc5ca82e500194,0xc00ca11cac611cab70,0xbe6ff3ec4f62e5c172,0x864b991dc5cc003281,0x3117340998a45192e6,0x37da3c4a2518940328,0x9249f5c60eb0032824,0x2663c72626ee05c454,0xa4105bb8e82e21888,0xe4b7819e1912cf1732,0x725cd837fb9e29922c,0x73a0a21045ce02e686,0x199eec964b9c19cf71,0x11738066488e445e2f,0x787143c1a1b6ee2e74,0xce2e7c67272866b2e,0xfb8ba019cbca288471,0x528a04ba11c5118686,0xacba21c5128686fbac,0xe11ffb8ba319c9ca19,0xd10fb97421396f40b9,0xf65be82e94378ba405,0xa1f87e6501ec00f61d,0xef7db92e8077173e2a,0xb842d3b819439b397b,0x99237c768ba30773,0x5f1fe3fac89dcee5d2,0x64e9cba6154a63f8bc,0x1c31137206508c5a31,0xb7f006503fe7ff392b,0xf8e4e5d382af0158e0,0x8ba605ba0cba41c5b,0x152ea417503d8183ae,0x92eac175419bb9810a,0x3b8bad05d60e82141b,0x40bb0008502ebc175c,0x66226a7b8df0428021,0x5252c7f489295a1e31,0x98a4f62ec447f189aa,0x2ecc7dfee5d90668c5,0xbb505da024925a07b0,0x3d9889810a153fe7fc,0x85066c79163fb9c79,0x1e5db0042815783bba,0x596e3cbb7008504e9f,0x4938f289db1c7e3ca2,0xef9226e588beff7a92,0xf9cf48e47bd9cf777,0xc36502d88be2642324,0xeeb14a2812f1be6fb3,0x23070e703d4e518207,0x1b94e9c]) (by decide+kernel)
def stopd7_61:=stops 40 [0xc8562f48142f9fc47f,0xc83027c8202fdb102f,0xfa0441d1dea81103b,0x207c822050fa103044,0x1103ec110ac7c85c82,0x8220c0db044101f6d8,0x1d6a81103ac7022075,0x22075822020eb0441d,0x28758818220751028,0x720881d2088143a811,0x5b60440eb0442b1d21,0x815e0883032c110407,0x6a87103bc8282f5fcc,0x7477882902ec264817,0x47f4e31ff6102f4808,0x8fe9ca3f8db882fdfd,0x288]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 760 2957 [0x891e66ec4207a9da1b,0x16b11409762335c846,0x99eb762c5dc0ce599b,0xe2ec8572ccd88c0f52,0xa5dd0ecb3177209e4f,0x8b42d8f42c5ab276e4,0xb58644bb319ae42304,0x8989e4f2eec672ccd8,0x5dd82ee0274ed18944,0xbb49025da0cd4e45b4,0x423548b439c91448b4,0x1ac658c9604bb519ae,0xe725df02ef404c9778,0xeeee59a646acc532d0,0xc66c59a1ce7bb2d62,0x264bbf0f235ce42311,0xb615687392f0417800,0x9b933465e102793f8b,0x9fc916738f2f0c7648,0x668cbbf05de0c7d5b,0x60911818c7a1ce4bc4,0x983cb448976e335c84,0x5e302f143725e206b1,0x5e7b246bdcb04cf4b2,0x2e82f809267bb39640,0x7a1a5dd78fc793c9fd,0xb565e38ef17800a517,0x4bc80d2baaf392f142,0xf876abcff3fd2eabce,0x66e4bc60acbc10da2e,0x5dcb36725d00e3916,0x2c631e1324d8f4163,0xff58247b9ee591058c,0x10812e9c64c97dcb5e,0x339eb167ac5e486649,0xba12eac64916dc9794,0x812ea064c161286334,0xd0ac87d6343eb1a1fa,0x89e1b10fa8345ac523,0x8840fa830c622f6088,0xd87fb10fac344a304,0x7d31863117b444450,0x317983add8b317960e,0xc4bce112f3443f0fb,0x5cbc94634861025e78,0x2b025e80efc0975232,0x7162f9ac4118bc9032,0x284510c1f509812eb0,0x219967c0fa430d0bdc,0x52d2462317a402317a,0x7bc444520b025d68c9,0x16d63447b03e88c311,0xc0c5e98e245f175c0a,0xa03217b0117a81983e,0x1c7025ea862f543c0f,0xeb822113c717560bd6,0x9418d0194097aa3ac5,0xf6862ebc132d9bcf97,0x7cf197a018bcb0cc1,0x830812f600c097aa0e,0xbc9463386dd8d40fa,0x9828c1f70eb1760324,0xc5ec098d188be02222,0xab23691666c5921b09,0x7b232505547623025c,0x4a281c7f2363ee4a51,0x5025eaf72528b39eb1,0x4b92f64167245d6494,0x32bb966291aad236cd,0x679c37e88eefddf08c,0x3916091e1817b94d6d,0xe94842112dfbce6529,0x3758dd9e6ee66e4a5e,0x53e80dbf7d224d9b37,0x85f9cac6c946c9348f,0x7392f680c097]) (by decide+kernel)
def stopd7_62:=stops 40 [0x71fc304417ea8304bf,0x7f39f0c92fd39c7f7f,0x683ca5faa0c92fce7c,0x3c17ea9fe4bf69f8bf,0x3c417e8023fbfd8fed,0x1732fdff47f2cf1fc9,0x82bdffc7f173105faa,0x9d084997e9d23f9a28,0x932bd504997e7423f,0x8bd30c8bf0931057aa,0x7ff9917e3cac8bf30c,0x8645f866b22fc5ed91,0x14704f8428fe3063ff,0xc97c503e4be183285f,0x42942f8a0d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 561 3034 [0xfd8ddaac537c89aa45,0x7b437925febfdaadd5,0x1763dcd4a40e9025e1,0x489c4cbe5fb7edf189,0x6aa87cd9cf623e7048,0x88ac433db334a086b1,0xa7d3ca45c902f729ac,0x932f97b4632f979631,0x7917b2cf9993a7e37d,0xb357fe6f639f1634fa,0x3359b9bcbcbcc369d3,0xee59bb9986478605ee,0x1dee94842113b7ede9,0xf58ddccd027c27b128,0x11f3c3405f091256dd,0x1460914a59ecd530c2,0x9b108d18f42d4f927f,0x3cc9dabd053027ce59,0x7686c09f004f864e9f,0xc9b9481ce063fc7fe3,0xfbe3122ec7b9a92281,0xa1c7d01d48ce7e122d,0xb0d59a2dd9cd3e36c5,0x17359b2f846ee59921,0x93d3c8205ee3359bf7,0xeda78cfb8fa229f6c5,0x91eade9c266a9f3d4,0xb4fdcc9fbb2913d4c3,0xeec94a070d65e5dbdf,0x394f928c0fdfb84ca7,0x697cbe31fbd739f7ef,0x38fa41a9dbf7b7db27,0xf7ed3f733274fdcc9d,0x70d8fa60ef3bc230ca,0x154478605ee535d78a,0x11f50776f680bc3b11,0x5221fa31654c7368e3,0x9b7bddee12294c624,0x14c52eca4531089181,0x8814800a41d8a62109,0xa1291666c46074c531,0x303508c8d635091686,0x6a96b741580ccd4b62,0x669cc610d7a96689aa,0xaa0664d42241580d1,0xfdbfd4d5625b16f3fa,0x350178048866d8f536,0xd887ac62cae0e751c6,0xbc245298c538f405e0,0x1005e159]) (by decide+kernel)
def stopd7_63:=stops 40 [0x8278434a17c5034cbe,0xa2f95142f87142f8a3,0x5f8e0b92fca082f8a3,0xc3bc61fc59c7f0b910,0x5562fc7562fc2c4778,0x2572feb082feb3a2fd,0x62fdb06997e4ae3fb6,0xfcc847f6c6425f98fb,0xfdb3a2fdb0e2ddb0e2,0x7f1811fdb082ddb082,0x27c73027d0082dc67c,0x2fd80827d83a27d530,0xea87023bcc022f4c02,0x106697e0bf17]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 760 3056 [0xd8b55fa0950664d5a9,0x4d5227a095013a4252,0x1cca47a904a8355ea9,0xb10e7b1c5a2d58d5b1,0x296c6dfb7ca2300df0,0x10a6bd0d66f8b4232,0x85c4226a9aa5df40a4,0x38a5db40a40d8f6692,0x184a01482db62d9a6f,0x75d870e9485651867e,0x4c40a41d7605200290,0x873f8f2d96ae6b3229,0xedf4f3d87edca48359,0xc4b7356c3f6e49b9b7,0x653c8817614fa9131,0xd139cb487305d802ec,0x139cb69fe8236198aa,0x50912af4adfb7e2971,0xedc91356f4d3ce59b3,0x848e56a1d0631916ad,0xbb9b96f37673cdc439,0x17e91254d4ab1bb8b9,0x5f68b350230847d50d,0x92fe2f982fe22b84a5,0xac1fc3fd408fac0924,0xf41d73b307f60fe1ff,0x8c102f77bd72459e85,0xe82fe30e02ff52ff53,0xf811f5c01060083035,0x73e7081ffac1fc3f8c,0x244061d1d29c6381a8,0xac08fb00209101af80,0xe7a1385080590c8dd2,0xda8c1b553a7bcf2d5c,0xac08482262796f3257,0x9f57daac40448257da,0xafe59b3564e9f33a7e,0xe5f470f258046b7ade,0xf19cf66ee6a65e94cb,0xfd4cbf9ed4cbc625b2,0x897a49e2758680bc09,0x6ad627b7734bd23ec,0x4a39ac233c36d6eeb,0x4b34fa7ee3d9aadeeb,0xdcd3fd884cf7365864,0x2da793caa9c9b0fc9f,0x598665ac590cf398e7,0x377352419848e7b864,0xda0d37e51213efeabb,0xc9f7d8cd6cd1286247,0x598b96f1c0bdc66b38,0x5bd6f6c4a07297b8e4,0x96cb5735491090fdb1,0xec3f6e5361afe3a2c7,0xe6b9cab6e77feffb79,0xb05dc53eaad5b3c176,0xc7305dc02ee0653d5a,0xccaea905d5abce5aa,0xba5a417ce5b4ff4144,0x848f56fcd7aaf7feff,0x55ab6adf6ede72cd9a,0x6123960c7478da1c24,0xe8c739dcfb284bac8e,0xff733668f57fb9bdfb,0x84b8c71fb621a94bf2,0x93fdcd7bb25cce6f22,0x98e6397cc0e9007486,0xfde6bd01a44be323dd,0xfb93c73465900d22be,0x6e04243563127c67f7,0xd5ab225f232c99a316,0x891cc440be44597b8c,0xf6f9ab668c5980]) (by decide+kernel)
def stopd7_64:=stops 40 [0x47d02f05f8210e8ef,0x65d88182107d0e103,0xc434117610a08bb043,0xca1f480a17608a3836,0xdc9f408a07c9f40860,0x699f410a08a1f408a0,0x8a1f421a08a1f408a0,0x4050ba0451c1b4a3a0,0x3e9502287d0e0450fa,0x208fb045041f408a3a,0x59cbb0b90420fb1c17,0x117718116718117608,0xda0ac5d858822cc2c4,0xd1f6a81563ec702ac7,0x44ae7d82ac20fb0559,0xc0834cfb044ae5db60,0xc08c84fb31f6c08fb6,0x8c84bb6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 997 3103 [0x16cd5e6684b24e9e35,0xf668c5995fece50175,0x449b4d96ae69bdae68,0xd54d969361fb72413e,0xb244aa9ab7b724722c,0x7e501a28c3296f5bc8,0x303529aebd8f28c128,0x6c5a02f0ec445a0322,0x881d2438c47e6002f0,0xc48646bd8a243e8c59,0x48840178545c24529e,0x79b1c7b6206f8037c1,0x9145078fa507cd16ac,0x84037c23f18b49b8f7,0xb6298b42db63035178,0xd02407629884245314,0x6ffe31ac6290914c52,0xe22fc84ce3d6217e43,0x7ddbb1f903b0cf9fe7,0x7f22ffdbb1a84bffb,0xe30f0b7c5fa17ff6fb,0x7e70eeffeffc6bf17f,0x59a31ba5a2c36608ec,0x46b1a8c66c5a1a84a4,0xa192cd4f635181a846,0x6a94d53344d535487e,0x56055b2171eb53a308,0x73d2c9ab52cc0ac00,0x1611358f3ce25b1116,0xfcf055002a82dfb7f3,0x8c6a02f00910cc2479,0xb1488758c59991d403,0x14a7b11be23005e19f,0x2c9ab521005e151709,0xa913b4252d88be815d,0x354a6ad4ab84481281,0xb8254012a1557da5b5,0xb45ab1ab6259a48aba,0x37c362950da21d5238,0xdb14848d6df6c4a3d0,0x45e2100df158c46f1b,0xae49b94e529091289d,0x9aa52108c4e52dcb53,0x1f6c3babb0a6bd0b53,0x12e5a4f171089aa6a9,0x34932e290240012023,0x43188d5a2204806c73,0x10a643485aa186b11f,0x5298b40a41508efc17,0x2daffefff731beb6fc,0xf73245932edf63059c,0xf31afc5ff82362b3b7,0x46c75adfab75d8e6ed,0xbaec09415b7ea08d80,0x9b0d671b5becd5a8d9,0xf2ceb6ff43f0b2406c,0xcb65ab9ac489c779ed,0xf61fb72b50db31d6e3,0xfdb920994cedf6e53c,0x226254691244dcd5b0,0x953c17600bb08ce9f5,0x2ac44e72d22ce9f4fa,0x81f52445139cd69f26,0xe9f046c02362dfb7c9,0x419cb366a1225522a7,0x56f6e489ab78128009,0xfb95c06dc8ebd19c8b,0xe6e5bf391cc66673ac,0xbbb3cddddc9379bb39,0x94b592271e9aa56364,0x21c71eb57630847e80,0x4dc08b83acafabf56,0x23f482492413702fe0,0xf0fe0350a88611ab90,0x50d72459e873e7eb07,0x804dc541371558c103,0x104dc0d800137030f,0xc6687faa4673e047ea,0xf1e924b31c0d439f38,0x8fd631e2fe8056463,0xb2798d648f1e31b1ed,0xba1ae3eb8fe872459e,0x2062018fa82b231eb1,0x8fd8020ac81b0402b,0x71e3180b21d1acc1ac,0xac0350b146c7035c7d,0x1e7f9f08c48b6b132d,0x3f68018400c2023542,0x6ab672bc631acd1842,0xed9b3c6d5c963ca979,0xea44c4f29cca9679ab,0xf345d5aac552cec598,0x611966cd58b71f3e58,0x9cf36a8f25f99a2d80,0xd9bb9a9aa408c00460,0x811839fcf2898c4673,0xf9f2f97867cf2987d4,0x49e27788c45f7118f3,0xa0f985f903f7002302,0x5ac6294cddd60d5ad6,0x36bd631bb999b4cc73,0x77]) (by decide+kernel)
def stopd7_65:=stops 40 [0x479b61c08fb6c80bb,0xc09d1f6a9b023edb0e,0xedb021079b60420fb6,0xec10c0a03edb400823,0xe5d8219f407d821812,0x82407daa0480fb0433,0xec7024079b0404d9dc,0xc0db048041e6090083,0x983a36d502606d8e04,0xf60831cbb04c041b60,0x1c08f93008bb303811,0x3e4702507d98045c98,0xc0841d609417238128,0xa5d82fc5daa1c08eb1,0xd820cd2ec5b47b042d,0x843a3ac5ac7b16b045,0x10449760]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 930 3194 [0xb1fbc0bf22a4f27846,0x1f063d98a51abe3eb3,0xc7b318fa1dbbe7f9f3,0x2cb2392c98fc29f4ed,0xa7c2671e332c68fb9b,0x98fc0c7f0dc98fc339,0xe464004f9c93f244fc,0x20064c7c19cb69e4f4,0x60fb964598665ac593,0xe72640019931f0672c,0x22793c9b927e3f1eb7,0x2fef13c00bf21b1f8f,0xbb37735264081fc052,0x315dbf791352dbffea,0x94636a47f1094e3f1e,0xb363f1f18ababfdff7,0x66b486cac0db33605,0xbac5298a5190602641,0x1a800d438a05571b7,0x6d7ace04c8403359c6,0x90a13a75e5e71f8fee,0x8274eb8bc7b49f9c79,0x98044c6ff18edb9321,0x75b7f990618c81008,0xc861bfcc8500a20051,0x130db1d8fc81d828c0,0x17f8022637fb07f801,0x2606c20089818846ff,0x36106dbfd9ad11b302,0x6438dfe510cb61b2a6,0x1899120c881bfcc850,0xb4b2916e3fb0ff1fdd,0xb32c18db2d9cde6122,0x8f4f4fa7e72643887e,0xe64404f931f02c2f1f,0xc7c1dc722cd4fce3f1,0x3acc2455961238f6e4,0x56f5bcc890b78ccb04,0x458c99141244e43f8c,0x95d06ed0eba1e5b2c6,0x321c6ff6e6de7b0fdb,0xffea5b93230672adb9,0x2342b56c5a8ca0b9cd,0x4f05dc02ee0c8514f3,0xabce5aacc8c0647057,0x29f56cacc8f0905d5,0x8368bb69f082f9c992,0xd5828801441bff7f96,0x99240247ab7e4c910a,0xb56f0518028c33966c,0x475c8fb118b7f62ad5,0xc99120c881dcae6376,0x384123dcd4e4c911d,0x189c7e3e31ea5a043,0xbc6498cc48245a43f9,0xdc64a863250672b80d,0x27295161295992c325,0x8918ce8287d8fe8cfb,0xc23b9b9bbad011b7b,0xb88c8a1afdfb018470,0x64b8eeb226f192a39b,0x3c264c981d22100690,0x3483264672c6498c7e,0xc9a195c06dce3fbba0,0x1f9525c6d171880d20,0x5a85502d40a50bfe2b,0xd19e80d207f3003480,0x64d8ee99479c7e4c7,0xcc8b0100690d97cc9c,0x919e32747660a1f763,0x78777123eee80d20c9,0x22ee380348327c6b32,0xade3c7d6a3c9926339,0xeb5180d2006906498c,0x19ce3f1e13e456f1e3,0x238f69f19b9c7b418a,0xefef023fa008488c00,0x3280111c0e63c7c8c6,0x326464c950722d2099,0x10c7e3ca671f5b8f39,0x7993a31fc30941640d,0x3f02793cca105dd8fc,0x9b8f32302b4e9f1e6,0x66e7cca5672ad59944,0x9cb691c56ddcdc0650,0x7edbafa5048f9b3094,0x6e90456650832342bf,0x8431584a7b79f226ee,0x32e5cfa9e1093174f0,0xc22b6a7a798fe13966,0xfd208ad3991c37ff7f,0x7d84915844e6518ee4,0x29650a62b49ae081f2,0xf99bafa58fc79e6529,0xfdfbeab629ccd8f64c,0xba7c611948088c8f0a,0x32e6e6e2cfa9f48490,0x93c9f8fa7c9edc7964,0x9f3240018200c10115,0x8ca5044700c10d27b6,0x7d8fe329c7194c3bf0,0xbe93e9f2793d26b81c,0x901119440ca804afe2,0xcff695b71e65282232,0x799003bba48cb6973f,0x91ee6a55ab32442bc,0xb487f50113d88449c2,72]) (by decide+kernel)
def stopd7_66:=stops 40 [0x107d82f05d82f020fb,0x51fe00c7f4eb1fc16c,0x7f54d1fc48d534bf80,0xcbb31c0bd8071fd3b4,0x3058bb3038b1f65831,0x507d982c5c981c58f9,0x238b283e4b282ec716,0xc58eb1c5841d659417,0xbbfc58bb0fb2c5daa1,0x43a3ac5f4b17619a58,0x7e0b083ec224b17658,0x858bbd85841f7e0b17,0x2fcc06397a6031cbfd,0xd3bc7f5018e5ea80c7,0x8505e98505f8e1bb2f,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 663 3232 [0x520b09592eecf55b39,0x184732003ef458329,0x3d7efd8cd645de2266,0xd81e4b8b39e6eb0cfb,0x60949c0848f4796366,0x17200b9071ae57487f,0x1048f7352535848f70,0x9a1b6ee6b04494dbce,0x123dcd4f759b4735b5,0xd21fdc252528c57384,0xe97e5f38ddd7d2ac37,0x3481910817b8cd7d6e,0xf67b39294d3597a3c0,0x252511f9c26ee6191e,0xa1932a464887f809e9,0x792fab32ac773378ca,0x89a6b8ac7c9da57b6e,0x32101000656019adbb,0xfe65504e9da44cad05,0xccae0dca7ee6fddb9e,0x6912fcbe6578a92ffd,0x1ea1250c022827dc0,0x98ac7dc9fa08001fe4,0x4001960026befdf3dd,0xec61e4caa09d3f71c0,0x311337759244ddefe9,0x84031166ef7f081c91,0x3b358a3b286d08ff41,0x97e5f32a874398f1d9,0xef9ca74eb22713d8c3,0x3632c4462ddefedcf7,0x63c764f069dac51d94,0x3010884fbb2ceffd0e,0x8404600ff600f20122,0xb22d2ee4e0230331e3,0xcb204113b48e27b206,0xb35b73342280698ce4,0xe2b6e37ce514f7d56c,0x3b4229ec62b8a86128,0xa02041a6b6e4fd569d,0x5d569d3a4d6dccd08,0x1274e4431399640cb3,0x22488224e137732c89,0xca29edbcd9c910ff80,0x8b39e49ac89bba291a,0xfa0924cc100be1608f,0xc61039226ee690408f,0x7c1f8f703b432d6b0,0x66f88720001271fe3f,0x8ec5b8fc1da1d28c8a,0x1611d899683a9fa0b0,0x2c20cb50d8b4390020,0x4c6220388b5503e0f8,0x40700f83f580c80209,0xb611e82ea3b1e94a44,0x300ba86c7a9cb580cc,0x9c3640204794aec480,0x540f83edc7ed35b63f,0xa5a32dc52534ac8051,0xed0099701bbfb67b9,0xc8c2b7b318e4cb9154,0xcb7030482f412319ee,0x830246080611101c44,0xdcfbf997622d1632e,0xcb364bddd2b714a655,0x4048c197a0123065e0,0]) (by decide+kernel)
def stopd7_67:=stops 40 [0x766070889f66069cbf,0x82fcc0e12f3ec70889,0xffd8713e63b0e37cc0,0x604bcbb302225d8dd8,0xe1bb3f7b0be63b13e,0x981a72f4c0e1633f4c,0x981c25e7c981c2227c,0xe3755181c7a98105e,0x981632f4c0dd97a63b,0x497a60444b9302225e,0xeaa305e9812f2e4c40,0x844cbf31d89d301165,0xc7f543941ee21417e3,0x47282e53f55282fc44,0x83d44282f47089a83f,0x15282f444d417aa872]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 860 2545 [0x8b597e5feffdfe3dd9,0x8cba190997c3fffffd,0x681c09d065f8ee68b7,0xfb7f4996f3659a04e8,0x300772dfda04e8ce5b,0x99823bbbfb78cbb113,0xd63b8b998cc21dd9fb,0xab330c67b8c9511c96,0x660832fc378cbc02f,0x2f8bf37d4deafb8cb8,0x1a4f8be66207b062e,0x4f9817fb8cbd02f997,0xc3d997c3d8bff768be,0xf7ba3d1ed1732ac192,0x942ff70bfaf5998605,0xf77b8ca662186ca50,0xb453c8a08909410127,0x97da6b29e8737f986f,0x4198a066b6ee6ffdcd,0x8cc61cdf6c73d84027,0xdfb93b4d653d8e4eb2,0xcc36101040663819ac,0x98a3dfb69aca7c1c2f,0x4f03b85fee331c77d9,0xdf37d4de70df79a4f9,0xff7d84a332035eef7b,0x6a3ca7d053c03907c2,0x10ee5f08f62ff7baf7,0xb99583df7192e0c1b0,0xf8ffaf7330c770bfd7,0x682beef50db40ed0c7,0x8405198d196e3e7199,0xf40ccc91f7c86083b,0x265b2fe5a5281f8407,0x9294336c725e87efdc,0x6b7f6c6a07fb99941b,0x6ffdcd0274372c65d0,0xc739291027419961b9,0x7f32ec274e92266606,0xe66686c53f737eed8f,0x80a702d3877679247e,0x9cf767264c86c42071,0x3829c0cce05b58c94b,0x8ce333c7373d909c50,0x87f30c5f17ccb5142f,0x63d99943d8be66807a,0x17ccae064d03334199,0x4197805f334423d1ed,0xc70bfaf5999c05f32f,0xdfdfee2ff7345f27c,0xe61824e0e5038628a3,0x53c8895f68e82024e1,0x9a43dfb97e5f086fb4,0x1bc182809c5e093471,0x23d1e4f93ed4799a6,0x7b40a53c834784a335,0xd20265bef3ee207ef0,0x87709997c67bcfbe81,0x9d092bec1d37fe9b0,0xfdfbcfbcf409d0f18c,0xb99aa1b92854665f97,0x7467bb253d0ee6ffd3,0xb3804e8335804d7d02,0x9ada9f9c81f013a061,0x30d99ae11e8f27c9f2,0xd80525f02743c97fbc,0x92beb1d04fb99b20c,0x63b93f41040f10c0f5,0xcda0135f7ef1ee894f,0x307477672328e02080,0xe8f719b63b3dc64e8e,0xc7eda99adb9697ba5f,0xe65f97db933705563f,0x53596f00b771c66e8c,0x8a1b337823d1e4f93e,0x7d43a17fa6ce7193c3,0x8ce008f47bcc3337c5,0x3580c3b97c43d8be92,0x7193e0c1e066d06fb3,0x338423d1e2f99603df,0xf94fa0a7c1c720f85f,0xa0f9cd6d27ccce1dc2,0x2e43c23483f924a6a9,0x3886725dc44c4fa063,0xf8ce3045a402ee6d93,0xd7248dd499ca0ce411,0xc217806107c1f689aa,0x8f011302aa09a966ec,0x81dfd8ce611e3b47e2,0x201c900ed02837c01d,0x4a203807c1f27d0197,0x665b007f218300a7c1,0xb4805dcf2c5a48677c,0xe294e47a0bf8695644,0x3a047ec5207339c47e,0x45add9b341f68c4a53,0x1e3e4a14e009381463,0x6588685dd1841fe873,0x99d223c762908478fc,0xc63c768ed1e3c62323,0xc67edcb4bdfe3]) (by decide+kernel)
def stopd7_68:=stops 40 [0xb617e3bc17e38334b7,0x78ef020ef543841ce3,0xfc5f8e0fb2fc76c107,0x7d9dfc87f1c1325d8e,0x8264ef543bf1dea870,0x861ceb5438264eb543,0xbf16fc86f55c8af543,0xb1872ef90ee3b916e3,0xc5fa788fe1f620bf0f,0xf0c3976133f8bb099f,0x2d31fff082dff082ff,0xd504c98d9f6a8c6cbf,0x5f84c882ed5360993e,0x90cd2ed56c107baad8,0x50cd2ec414334bf3c,0x66882fe02c7f1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 511 3298 [0x9babc45e91426b2a4a,0x594a5c44d08bcb789,0x9d40b39084dcdf0364,0x2dea36295ee3e2c911,0xf54c3e6e26f3735ec3,0x6750825f19cc38b252,0x79926f3659f3cf340e,0xc59bb9ba5938af1f8f,0x41f15617559c29c268,0x32e639424645168fa6,0x818605927228059186,0x833b019d61e01fa3a0,0xc7f48cee09ccea0676,0xde09b8f4e9ccec058f,0x133c01044ed24f9c99,0xed044675818452f4a3,0xc01272233bc119dc0c,0x67902233c40456533,0x7067b033d419e80cf3,0xd040c74a67c04e9ccf,0x3a7103010814081db1,0xe8206081500818e949,0x2063a520e4274e4110,0x18aea72abd279f7e8,0x4bcf0c8842f79a4675,0x91d26ab59933a066a5,0xa2bce631c99f43b8cf,0x69898ad26b8c73b08,0xab9946b35c793b4228,0xd65e8f2c6ee6e6ee6e,0x34c3133368816094ac,0x794a33ec7313c9ecd0,0x128a2b66e9986cc4f2,0x233b00c57320f8cfc0,0x94715a7e37ce514f6d,0x19fa3998bc315cc630,0x87024a012506750ecf,0x9961b6ab994675033f,0x5c27a49efbea42526,0x27914e318429806da2,0x80600319f6189e444f,0xc0c4f222793c89e67f,0x103e489f92783000cf,0x7bba4d56dc9772cddc,0xbe0c67e86291334866,0x295e1b33f8024a0980,0x413a778afa5efbeab,0xd56d4ed2993a766682,0x561b22bc57d2b274ed,0xe6340071caea425331,0x58259714a4230e]) (by decide+kernel)
def stopd7_69:=stops 40 [0x3f9e48be97619a20b7,0x882882ec5f4417e9e6,0xf21057ec745ff2105f,0x844887477880d97477,0xbfc087477880d57477,0x1dfb043a3bc4045ba3,0x16e41e21d1de204e5d,0x49220bfd821d1efc84,0x25ff80d92fc674417e,0x604497fe0224bfd81b,0x6a97be0354bf4f51ff,0x5ff81392ffc6c2ffc0,0x1d58fe75620bf20ff0,0x413e28e20bb0cb105f,0xd81165eec08b2fc384,0x47fcdb041ee3aa20bf,0x75]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 396 3329 [0x10584315ac2296bd5e,0x40802040e2be97a08,0x4d718f6bf2c618aca5,0x77373773748818094a,0x85d56d2f72cddc1039,0xe488a522eab4992ee1,0x59b1108c08b33cbb45,0xf3e722a9114980be0c,0x33920807e822aa74f9,0x1a0f99467503f41032,0xd53d49b3ab67cf9d48,0xfe3a946758ceaad731,0xaca66bdd918539d559,0xc891619848b4bb889a,0x84c71efdbcddcdc932,0xf7f888f8b39f7fefea,0x925deffdfc6242910a,0xe04b6355effdf90360,0x1d08f0940530194440,0xb8cd62f17f17623288,0x23dd9f3dd56f05a8f7,0xaa3c0be15aeecf672b,0x99a05f0c50718b62a3,0x4629a6aa2027c013e1,0x8c2575212889961b6d,0x2dcf04cd7b8247b548,0x247b33ee7ba3168ba5,0x7762d5bdb9eee59bb8,0x17099af7048f5e7dcf,0xaf3ee7b8645a031817,0x8330840be0d98e7eff,0x53915fc6dcae756e7b,0xa6314fbfe6fbfce5bd,0x22838336ec58640f04,0x3effdfa4494aa9630,0x1a966c84610903e]) (by decide+kernel)
def stopd7_70:=stops 4 [0x82fe034417e47e20be,0x241104fa848]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 65 3352 [0x4b56fe82d219b35091,0x6721e163ec5ab7b729,0x3dfb6f377772d9848e,0x91b017c33902f8017c,0x6083366a123850fb0,0x1231916aded176adfd,0x32d9848e6721e]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ stopd7_3)) ++ ((stopd7_4 ++ stopd7_5) ++ (stopd7_6 ++ stopd7_7))) ++ (((stopd7_8 ++ stopd7_9) ++ (stopd7_10 ++ stopd7_11)) ++ ((stopd7_12 ++ stopd7_13) ++ (stopd7_14 ++ (stopd7_15 ++ stopd7_16))))) ++ ((((stopd7_17 ++ stopd7_18) ++ (stopd7_19 ++ stopd7_20)) ++ ((stopd7_21 ++ stopd7_22) ++ (stopd7_23 ++ (stopd7_24 ++ stopd7_25)))) ++ (((stopd7_26 ++ stopd7_27) ++ (stopd7_28 ++ stopd7_29)) ++ ((stopd7_30 ++ stopd7_31) ++ (stopd7_32 ++ (stopd7_33 ++ stopd7_34)))))) ++ (((((stopd7_35 ++ stopd7_36) ++ (stopd7_37 ++ stopd7_38)) ++ ((stopd7_39 ++ stopd7_40) ++ (stopd7_41 ++ (stopd7_42 ++ stopd7_43)))) ++ (((stopd7_44 ++ stopd7_45) ++ (stopd7_46 ++ stopd7_47)) ++ ((stopd7_48 ++ stopd7_49) ++ (stopd7_50 ++ (stopd7_51 ++ stopd7_52))))) ++ ((((stopd7_53 ++ stopd7_54) ++ (stopd7_55 ++ stopd7_56)) ++ ((stopd7_57 ++ stopd7_58) ++ (stopd7_59 ++ (stopd7_60 ++ stopd7_61)))) ++ (((stopd7_62 ++ stopd7_63) ++ (stopd7_64 ++ stopd7_65)) ++ ((stopd7_66 ++ stopd7_67) ++ (stopd7_68 ++ (stopd7_69 ++ stopd7_70)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 stopl7_3)) (LevelN_append (LevelN_append stopl7_4 stopl7_5) (LevelN_append stopl7_6 stopl7_7))) (LevelN_append (LevelN_append (LevelN_append stopl7_8 stopl7_9) (LevelN_append stopl7_10 stopl7_11)) (LevelN_append (LevelN_append stopl7_12 stopl7_13) (LevelN_append stopl7_14 (LevelN_append stopl7_15 stopl7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_17 stopl7_18) (LevelN_append stopl7_19 stopl7_20)) (LevelN_append (LevelN_append stopl7_21 stopl7_22) (LevelN_append stopl7_23 (LevelN_append stopl7_24 stopl7_25)))) (LevelN_append (LevelN_append (LevelN_append stopl7_26 stopl7_27) (LevelN_append stopl7_28 stopl7_29)) (LevelN_append (LevelN_append stopl7_30 stopl7_31) (LevelN_append stopl7_32 (LevelN_append stopl7_33 stopl7_34)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_35 stopl7_36) (LevelN_append stopl7_37 stopl7_38)) (LevelN_append (LevelN_append stopl7_39 stopl7_40) (LevelN_append stopl7_41 (LevelN_append stopl7_42 stopl7_43)))) (LevelN_append (LevelN_append (LevelN_append stopl7_44 stopl7_45) (LevelN_append stopl7_46 stopl7_47)) (LevelN_append (LevelN_append stopl7_48 stopl7_49) (LevelN_append stopl7_50 (LevelN_append stopl7_51 stopl7_52))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_53 stopl7_54) (LevelN_append stopl7_55 stopl7_56)) (LevelN_append (LevelN_append stopl7_57 stopl7_58) (LevelN_append stopl7_59 (LevelN_append stopl7_60 stopl7_61)))) (LevelN_append (LevelN_append (LevelN_append stopl7_62 stopl7_63) (LevelN_append stopl7_64 stopl7_65)) (LevelN_append (LevelN_append stopl7_66 stopl7_67) (LevelN_append stopl7_68 (LevelN_append stopl7_69 stopl7_70)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2804=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 436 436 2804 0x1fffffffff 0x2000000000 (ofL [0x2000000001,0x8000000004000,0x10000000,0x40000000020,0x100000000080000,0x200000000,0x800000000400,0x1000000,0x4000000002,0x10000000008000,0x20000000,0x80000000040,0x200000000100000,0x400000000,0x1000000000800,0x2000000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2804) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x8ec22fd4947f8430be,0x437e5f8bc8fe23a3f8,0x4b08bf3bd1fc6fc7f8,0x10c97e66e3f8d28fe3,0x908bd0908bf2191fe1,0x908bd8470bf8418bd0,0x440bd8440bf2508bf7,0xd08bf8458bb0508bb8,0x420bf84e8bf5508bf1,0x2fc5d4617e30a2cbf8,0xfe88617e2de3f8c16f,0x4185fe01fc6602fd10,0x8768fe303b4bfc83fe,0x6e185f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 1767 436 [0x39f027135ea84f6513,0x81af757ad588d538d5,0xb81ab58ba588d0f663,0xa13ef5c8dd28c6990f,0xf68ada08c90df4250,0x274719b412efd6a95d,0x44f977081a84a53355,0x81ed16825dea99a863,0xcd2f2eeeac6cdb31b1,0xe50353755564eb2f2e,0x5a2a2aad74bf1e7aac,0xaeccf0c31d5ef53047,0xcd7b81ab589ad7788d,0x51c0d529af5aa33e34,0x1be84252c6bb94abbd,0xdacd2ba16d35aa998e,0x19d7ddca559d7f69a6,0x8ead2934a119b77da5,0x52b34a31bbf3af4866,0xea9eaaac56294607b4,0xcd7b31c34075e9427d,0x635f70257b315ad598,0x1b381c9167ad519f1a,0x504495edaeb369a98e,0x9a6fac579759b4119e,0xf08206bd4d48aa9975,0x326284ddd56af04689,0x9331b636c11595e109,0xa4569926109d930c2a,0x14276115d662ba8422,0x752f4b3f49d8464c63,0x608ace3546337e1345,0xbcaf6d142bda5915a4,0x3369a8632c4d2421b2,0xf4d6366c2324a0816d,0x966e9decdd2bc89615,0xbdf2d62a4c979aa4b,0xaa9a82304f857bdd3d,0xc459da3168840e5889,0x82e108be48b3d0d72,0xdae87b5d7b69a98e1b,0x93a781295d6786d697,0x775c5d040d425299aa,0x767555ebe8b4d4508d,0xd9827cbb8c3fc74d9b,0x6eaaad569ba9b36cc6,0x55aea0e3cf559ca06a,0x629ae710a1d5091d5b,0xb8c6a846bb946eeb84,0x34cd7881325b315a36,0x655dea8e073e7eb552,0x4d4c50df42128635dc,0xbd9bb4d36cc92ba109,0xf28cd6bce334aa30c6,0x5ab118af08d518d31a,0xca53531c367031228f,0xbeb15edaeb2ca0892b,0x81af53522aa65d669,0x5314365035aab436d2,0x6a6286e317dae84253,0x911857b4a8e05b4cda,0x17170869ad5205d670,0x18969369a82315f24b,0x58b116768c5a2d90af,0xd9820b8422f1228f43,0x2eb342dad0cb68dd1b,0x46f481425a22faca8b,0xcd631b2c634c1bd233,0x381a91546326b18732,0x25b7539a5844d9bf13,0x645b352e9d16d10ba9,0x9ae2734b796d1175d2,0x259b6b73aa265b1c2e,0xcb6af9c59cb7522af4,0xd34b4d56cf452b6631,0xf24592969f171cb905,0x64957d12eafabfa638,0x1a2d1168cbaa6ab67a,0x3ea44f9ce69b26d18d,0xe4f4f687322af4cb18,0x44d6a861314a4d1689,0x8988abda6ed1c2d650,0x48a241ed22cd324c89,0x6d548934da4cdd2ad7,0x44d5e4cc4d4c999b55,0x504484a4d1693a7492,0x66b5566c954611f2c6,0xcd1aa6a101ecd5a05d,0xf99913269b32b2ea34,0x318e5a0fc05f4e21d5,0x92596a69754bac5d17,0xf80b0783fa710f2459,0xe31a485ad2d7174101,0xd535325ccb33265952,0x21b76ca26ad56b353a,0x689af579ac9a630dd4,0xeb2630db7999b556db,0x30ef9f75cd7dd7db53,0x6ded9bed9921baacb6,0xdfb9b6d9360877226f,0xb6898784f777eead55,0xb554d534494bdd9c67,0xfb4b77297af2946755,0x71301d5a5218562b6e,0xf4a7358c2f7db7e75e,0x4d075e9427debefbb3,0xdccdcdc816dd7f659c,0xe728670fae7e7ce33e,0xb34359ae410facd0f3,0x9af0f87f6be7ed7d7a,0x63a9157bb3a6c9b671,0xa135ead18d27cd7eb4,0x9aec99e7d7cf9cdcde,0xd537a9bd7ad78f3e71,0x4dea6f9cdcddaa6e6e,0x3cf9d11777465f7efd,0x9e3823ce552ae7eb76,0xed34dbefafeead517b,0xedb5356f55bdafd5f7,0xe7e625b22d61baa536,0xbbd686755b554d5344,0xdcbcba69d7db775f5e,0x5eaf6bb92dd16eddd7,0x5ef548ec8eb9f8baa5,0xaf7d84bbd5db1ecbbd,0xbefbb3fbafbaa4d75e,0x92338f38f3f767e9de,0x9d3de2f5e617aed879,0x9a2cd97d30b297ad96,0xa3590f3347d6d479f3,0xb3cfdafaf56190fab6,0xbd1d48abdcc9a6d9f8,0x74f56958bd3e43f3f5,0xbd71879f3842d4a5aa,0x1c7569486158ad67b4,0x509f7aa7aa7cfd29c7,0x13db4ab54d2eb96328,0x1c2fb41633da44d7aa,0xaadaaa6a8a26adeaf7,0xf367a77b7348afad77,0x58daf6cf8b56e5f672,0x26baf57bedbf0af38d,0x8b3d3bd5b9ac6398e5,0x6357d5f09471af1e4,0xeee95e7dc9cbee65f1,0x57bd56d552708a25af,0x9154988936f35ed7f7,0x189a9548aa552aa649]) (by decide+kernel)
def stopd8_1:=stops 40 [0xf0dd1fc606e97fb87f,0x80184f06b8fe1ae30b,0xc30bf0a5185fda185f,0x818bf0830bd0830bf3,0x830bf3830bf1818bd1,0x910bf2430bf7830bd7,0x830bf2030bd2030bf1,0x430bb0430bf18c8bf6,0xc30bf1858bb19c0bf0,0x820bf18e8bf5430bf1,0x570bfb870bf0970bf1,0x570bf1d70bfb840bf2,0x828beb820bfb8e8bf5,0x17eb0bf5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1952 689 [0x795f57ea10aaad27c2,0x4c61311542177573f5,0x9314257eaafd7aad32,0x22842a84569926109d,0x488afeee8aea550855,0x52afbf69a6df657f75,0x4690dd529b76c226a5,0x491144d7bba504be23,0xfa49a7d22bd2155b55,0x456ece2b2b4aad276e,0x73f57bec21555ec2a8,0xa6fc57eebeea915f75,0xba617c4c0fb318f10c,0x7d52728a26f36f312f,0xb64d36af7abdd218d,0x593e35fd54892487d2,0xaebdd56f57abd18e7a,0x5e6bc5cb776881b67b,0x2c0def92bdd17c5ef4,0x63ab7358c731cbdfbb,0x105d2917cd48ab9ed1,0x8d34cbb1b53a848806,0x5f72c9c194a32cc65b,0x60b565b42df1764bd2,0x2dc423b76c33dcca16,0xd34eb6eb6eb6eb6ea3,0xe74ea9e7cf9f3e7cf9,0x1fb289f4dd73e74ea9,0xe5bcfb8c5e7597ecb7,0x26f6deca04b961086c,0x86e226c9b7b6658772,0xcd7a8be2d87cd64d32,0x9aead508c6e8ea9a9a,0x86cc9610955086ddb2,0xb43e1faedaeccde662,0xe4175cb290e32e065e,0x1ec3d9b0f081505b22,0x81a9137046d7e84c16,0xe865d8d61bab55ad50,0xe5dfafebfbb8165ee2,0xee508c252923aa39ac,0xaf3b16650d9b2d1e32,0x735b37727df75efb69,0x427bbba9a3a091f0ea,0xe2fd2ff17c650ccb19,0x1f7392fa797dc52ee5,0x71f8de5dea92ee123e,0xeebefde7f79c25dcf9,0xf5f73e9debefbab9db,0x56f57bb260f3f767cc,0xeebc3e1ec724f1d51f,0xbd6d7d7181a9137146,0x728bc05f02ca500f5c,0x96702bcb0f75ca0609,0xeb9c206ad56ab142ca,0xdaee68b365f5866bc3,0x729ea363737381ced9,0x5f62c801949b19723d,0xe323b1cf2e99768bd2,0xb1bb04d7705c76399a,0x479f3f43537637ab1b,0xb296ef77ee19d79c90,0x59aca5ee37866f8d61,0x6c13dddfb8ff1d5353,0x777e6129e968f6d2cd,0x8f8dd1f759a5daef33,0x2f0b0f698651cd64a,0x9aea339b82314d6dc9,0xf1f1d83e68c59a4d61,0x5bcc3e8d78c4b4bb89,0x9f75e6d5e08c11af78,0x86ad8d6316884095e3,0x700d21b38f48e2451e,0xcafeea85f70422607c,0x96b2da45129f70422b,0xbc67122db4f8b4a53e,0x6a4554fbeebdf75262,0xd78ca6bfb8adb535ea,0x139c8b391559934dac,0x89a24a11f1d23e08c9,0xc21857b4bacda8e584,0xf0b6f1403e3a0690d8,0x4d0ea9a98c47dd2dbd,0x697e1d50cd75ea94f6,0xc74be6e58c3720b47f,0x20857f75798a6bfcdb,0x1f1f6309ecaf5fc75d,0x844e52f9a4460fb8ae,0x2faa98bece12351857,0x85bfe39857f51ed794,0x48ab9e310f10e10af9,0x31c81071228f4ef58d,0x753eb55baad56b269b,0xb22879299833d8656b,0xaa1034cb696c2073d4,0xb583b59f16fcbeb559,0x9facdb6d6196ea44c9,0x81a9132651ba9d7bad,0x80f2534867e0ca3131,0x686c9612d840e7d964,0x326c9b583b5a09708b,0xc4c6355baad56b113,0x92dc66a0cfc1a4036b,0xc2ca5bab1c4c207245,0xd56b122e3d6845ac0d,0xb666a6c9b5421296ea,0xc3e66af67666935865,0x99033687c810d171a4,0x8d1fb2fba4568f8bd1,0xd1c36837d520decc72,0xa16d20be08c106fc45,0xc1678bee54592c2fb9,0x252036a756a840972c,0x74abdd239498ea459c,0xa5521bd9aad6a94aaf,0x449903e4347c119226,0x6b212cbacdad85b6db,0x75369c61131bdbf132,0x19ca3e4306910d311f,0x2187dd22e07c638cd3,0x6113d65dcb6d38d25b,0xb17dcf8b8c5d22fb01,0x3396ea455edb405b79,0xae7297b318e5b57b50,0x7c890ca5e294dd1e7e,0x158322e87929d433ac,0xd68fb1d0c8c1e49419,0x9aafabf8971d0d655e,0xf482ed9770beeced9f,0x1f522acc9169b26d18,0x9e4f094399157b1f8c,0xb8615467179171f53c,0xa596daf05a461144d7,0xa6499154988abdeaf7,0x7ba55ee914483da4b9,0xe55626a64556f54a55,0x9201f53e9d3f7244d5,0x2d2445124d8fb82117,0x860fb25518548b6d7f,0x83ebd547469d8f35ce,0x4d366d25f47b016d1e,0xdc21f64e1d5e44b226,0x24a353465ecc639683,0xc9c3c9164a7f0cff1f,0x1e420e4e18c07b843e,0xb8c7ab97acbd85f03c,0xb1c364b99112cd968c,0x697976b365d99a6d8d,0x669b281e9b6b6497ee,0xd9b22ce76636d2f2fd,0xa1b6b0cbbed6081a84,0xc563651865dfc91659,0x736c6c2334db4bbfdc,0xc21330c49b636c70de,0xd6366d9b9eb1bc9978,0x7a9a91559f67facd36,0x35686dac30ef6b040d,0xc3bc245a2c50d940d7,0x1cc5a1f2ccd8b334db,0x695b0fda8fe1fc3f09,0xb2d5c9b6b88fc24731,0xcabf57e321fbe759e5,0xdcd4b7356c3f6e4bb1,0x54fa78c49532f2b65f,0x113e9e6c89b2670308,0x2739690664f278ca79,0x366c21369f09f7f486,0xfee489ce5b4ff7ef66,0x3e13ef4892a7ef2b7e,0xb78cdbdab7957a5f7d,0x9ab7f51f66366c245a,0x98e5b1cc72136f6e48,0x9848e633bcde6de123,0xd4ea9a69aa6a9ea641,0xe96a9a75a6c7d0a912,0x9a539fa5ed3e3aa535,0x7729ca8c75e9427dea,0x34b5f7ecac1996a30b,0xbddca53977edc23af7,0xaf4bcf4d3e7f45fa5b,0x152e709728eb37e722]) (by decide+kernel)
def stopd8_2:=stops 40 [0x2023fac1012fc2fc7f,0xeb0bf31d1fd613197e,0xa797ea5e3f8c78fe31,0x94bfb4b0bf14f1fd60,0x17eb0317e11617eb02,0x17eb2217e49617ef16,0x17609617eb1917eb08,0x16eb0b176b3817e096,0x16eb0417ea9617e396,0xfe70a2fc50bc97eb04,0x7f083145f8ac05fce1,0x141145f8a2f52fc20c,0x145f86c8fe28364bf,0x283d4bfa03fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1955 927 [0xa5af14bdf6d2c4f977,0x7b09758d1e8faf57b8,0x578a562cfb776eecbb,0xe5de3abdea8faf1717,0x4bd3bd7df7672d7d94,0xddeee5cb397b0f3f75,0x157a5e7a69f3ca5eeb,0xa5325b4bae5ecc83a9,0xbf6661d4b56958dcdf,0xa5cfd172975f5ca5ee,0x6b135bbaf7798c735e,0xb035662a46f9aef035,0xfcf2899c0d4b52f5ab,0xd9319f722e7944fcf4,0xcb792d4617bcf62a22,0x4a1fbf7e794a9a6529,0x51fb4b56e973f4b579,0x72b7441b4a0f0856cb,0x48b3d2e631cb7e55ef,0x7ab735cf4b37a5337e,0xf9797f3ee28928509f,0x26942241ed49c2ae72,0x6499154b9e45522a9c,0x89f086241e430a5d2a,0xa842619d5e2f4be5f5,0x109d931422d65e5eab,0x109322942284569926,0x34fa4cd2a8c2f8ac1e,0xab7e1245610aeddf49,0x13e2be94e2be9793a7,0xa7cf4ae2d268bea5a4,0xb2b02d227a0f692529,0xa4a56a5a56878c725c,0xa5b2701f1e94625a5e,0xd26cf76f6cb252979a,0xef74f53fbdf2d2f41f,0x48b25ce5cc63909f01,0xadcd631cc722e948be,0x4174a4b929114bddbe,0xcbecb5f756f3d37e58,0xcf33c844d9bdfb66f3,0xfab79e113825acb797,0xd3e7f3ca5ba9173cbc,0x297bcfcfde7870e9f3,0x73ca5e7f3f3f79e313,0x4175d4c7a98c25ba91,0x32de7bb211366ee64e,0xd3e7a69f3f9ed4e416,0xf7ed99a5e696ee50e1,0xfb5d8fb3ee2ebd5a56,0xf3b4b529465dca5edd,0x7cf4f3f3ea5af875f0,0x37e722ce58ccb9d3aa,0xa5eebddeef509648eb,0x7522a97b3e7a69f3c,0xbb334b24b6975cbdb0,0xd8033c595296d2b1b9,0x94a40b2ebeb94bdd7e,0x752e73737b087610f3,0x1165e2d7aacc56bef1,0xa8f245d0f18b37735a,0xe79135afc059c6bfb5,0xdc657d4b39d4bcf4d3,0x85f75318e71cc8abda,0x29184defdb3f2d929a,0xe16712411354a46115,0x79154aa457b48f3ccc,0xa91148a4499264552e,0xf4aa90856da9af5352,0x1579e4d4c89af08452,0xb25378be5892948b39,0x97d490448c2657d5f6,0xd5ce52f042a91152d2,0xa9a842bca5ae02f517,0xb2a42ea5e7a69f3c8a,0xb98afee5f6c91b5e58,0x5fdb247922e878c59b,0x393e6458b695fdcbe9,0x89f9e9f9e5138c6b9f,0xcc5cc5b2633ee45cf0,0x34ca5196f258e58c4e,0xf65874e9f9e113b12d,0x79f56f3d9e01e52d93,0x62de78c4c673cbcf2d,0xff16513af3d25bc913,0xcbe7a69f3f9f9f9ed4,0x612db53f3eade7ce66,0x7b53e7a78faf203e40,0x48de408d3188cb7cfe,0x7b622de61a7597dcb6,0x92d2d2e7f3ea9cfcfe,0xa706f39a20e5969e95,0x7e7e7bc1bc851841be,0x16498bc7ae2dd178fe,0x7d71fdd1c7f9902c91,0x455c7d4269036a78fe,0x2297a554f48e6983ce,0x22ce4437f3f9f52a84,0x49244844d9bb9224a5,0x8dedf89b49bcf30584,0xb2187338d299203089,0x69696d2f896fa8d3e8,0x4c901dcb75cb4f4b29,0xb225e5a76e5c32d3bc,0x294e5bce4554fdb65c,0x69142a6d0bf0b296af,0x18875957b4b12af185,0x8ba522f1228842870f,0x1e52f7ee59b6359848,0xf2793cbbcbee289e94,0x5184d284483d291854,0xa54c9322a973c8aa45,0x845f41ed2189079149,0x94a45cf4d3e7d63975,0xf32ca400ca0f2f7631,0xd07f7631e48ba1e31c,0x95f1728b2b41e4b8ca,0xc6d2934ad9f6650f12,0x4246b1ac4603da4dd8,0x78ca0f26469eeca329,0x78c4be8b7f86520464,0x878c43e4078c4f4838,0xf36c7f38f7651c4883,0x87a6a94ddd2939b28d,0x4e7689bbddd2ae9a69,0xf5da275f5d8dcddac9,0x32cd3d794e3189aa75,0xfdd583387d5c91f247,0x33afef103af756aabe,0xf5fd7d7881f7af2b06,0x2a95b0f574d357ce94,0x1a4f9d7e7cfde34752,0xefb760777e09d7d791,0xdbbb77dbda4d75cfd5,0x81d78b8babc33af63c,0x77afbeecfeebeea739,0x2964a4e7423cfdd9fa,0x5d35574b534a7af4d5,0x4a427783ab5356a75f,0xabefda73a5ec1f7535,0x668c626a9bbddda26a,0x298b664f5e98bebe1e,0x9e1f0f667b3d8b33cd,0xd879a23190fee5a3cf,0xe9a6ae94c3e1f5cb47,0xf9fb980ea4552b61ea,0x62b361f31a27c87e7c,0xcfd6afc6acc0d5ac4d,0xaf54d5354a5a99c0e7,0xabf5364bc2da2534da,0xa94daaf56db5896876,0x76a6c64b785b26720f,0xb3986b2de73e4227d5,0xdaae9ababe76abd425,0x6db5757096ea44aed4,0x69a6a9aa6a94b48387,0x1ca02d310b489692ba,0xe0f289ab5354a5a1e3,0x3ce76c83eb1189aa41,0x9e5a4d9eeded96ac28,0x18e5bf01e736f1d5eb,0x98e7bb98f2459cf9f3,0x8119167bb7d5b9ac63,0x97f7fde9585f735293,0x44d5e94f4b334a488a,0xaa59c8aa5522aa4e11,0xb52a912649915495c8,0x9f08e25324caafabc8,0xabd5efbfefa842aab4,0xbf7d7aaea10982157b,0x9842764c30aa552fbe,0xd324c61148aab15a64,0x552a954881e94abf8a,0x724483c1e555726a64,0x948c2585cbe5e9865f,0xc2aa488a26a]) (by decide+kernel)
def stopd8_3:=stops 40 [0x4f6a1ff50a2fc3d47f,0xf0a5145fda145f8014,0xf0c28bf0828bf3c28b,0xf2428bf7828bf3828b,0xf6828bf2028bf1510b,0xf0428bb0428bf6428b,0x71c28bf2c28bb15c0b,0xf14e8bf5428bf1c28b,0xf7c68be1028b71028b,0xc1da5f8f08fef8ef4b,0x3a5fbe80f2fca747f7,0x3fbe0d92fc7147f7c6,0xfdf05297f69f17ea72,0x23e2fcf3e2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 2037 1185 [0xeddf4934fa4cd2a8c2,0xd421555ec268ac1e44,0xfacbea935d7abd2f97,0xccb2d3c4b6a427c572,0x336a561694b49a1e31,0x29945a53549cabca26,0x29aa6a9a52ae9aed2d,0x579c4d6354a7a5dabd,0x9aa5b39f3e631cc4f9,0xf7e81e6a455cec2f2c,0xd1fb651fa3f68c731c,0xfdfb475cd48ab9f28f,0x3dfbc75c954b3d2ed5,0x420168267de307c02f,0x491e42fe16428c8b1d,0xb6a724b4d3985df2e,0x4a1668b385ac2da970,0xc0b416ed96612dd6dd,0x3e7ce9a75b75b75b76,0xe7ce9d53ce9d53cf9f,0xda6beead574d491d73,0xdaafd4d9bdfb66abd7,0xd4c19cb796c5c82da1,0xb955ead57ea660b096,0x1d3574d5d5ca5ba912,0xdaaf5574d55ead570e,0xf3dd9089b377326a80,0xabe7eaba69d5357496,0x55757096ea44af52ab,0x74d3eaba22c25b5587,0x31b75e5ebca50e1d35,0x970f87b274ecd380ca,0x1fde8c6d8b805d22f1,0x87c3d097d18fb0f2f6,0x9075226955d34cbae5,0xc52d4b9d9ecf696bde,0x410d8891f14e3e2c46,0x9cb4977664d537bf6c,0xee5bbddfbe78dd17dd,0xa62fd018cbb9343af6,0x7e98f3b4b52a6777bb,0xce9d53574f3abe7f4c,0xc03acdf9c8ab9e73d7,0xb35deef428d2335c27,0x428cb6196e33046c52,0xb97afaec6e6ed62647,0x9afdf70728baa5e72f,0x5aba69ab94a668d350,0xebebf7df1d48ab7720,0x2cbafaee0bf7c7dd72,0xcdcdfe21fc43ce5a92,0xf6cddcc52c3cb0fcf9,0x7bf1d32fb8801d537b,0x134aae9a65bb97bd7f,0xe5f803ef5e5ef803a9,0x96b9ca57cca5ebfaf7,0xebc9af55992d7af43a,0x83e878c59bb9ac570,0x7d91d92f38cb2f0591,0x97ec8fad7afa318d7f,0xa955d34d5c89af6be2,0xcc8abdf6c657d4a44b,0x84defdb37735318e71,0x55a451354a46155291,0x952d4164530b4a53e9,0x5495c8aa5522bda4b9,0x4d4aa4552291264991,0x1553d2aa4215b6a6bd,0x16722aab9353226bc2,0x84cafabecddc913529,0x4560b491144ed2d292,0x6e3e4842a91212da16,0x5c6708f8ec1e74d73d,0x7922e878c59bb98af6,0x5574d35722e95fdfcc,0x4f7f41b5e68b2b02ea,0x57de2ff41f4af66069,0xc635cf9c9b3234595e,0xf55da9b56e33986c52,0x9565bc90e325c79189,0xb4d5d5f3b55f11612d,0x55c65ba9115a994b04,0x9d036295e261c3b6db,0x4c8da1daafd4d9ab91,0xab98634d3a4b792246,0xbdb7522574daaf557a,0xbad2e2169a79cb096c,0xd9368861c3a6ae56a,0x574d55ead576aec675,0x15636c5aae31318af5,0xa4b6408f2460c89e19,0xbea2c25b6986113aab,0xb485aba69ababe76a,0xd55d5ca5b2abd5aae4,0x8c465b57576a6ae9ab,0x2788cff1b246f6a469,0xf54e7575763647610d,0x464590c8b91a5a4aea,0xe0871910324c692229,0x5a31bc6fa9c1bce014,0xb841bf89605386837b,0xdd1700b9c5da2d5f3a,0x14e0b165cb25659312,0xe100a70d4eaaf557e8,0x9553d2380538ce455c,0x4437ababd4aa10aa9e,0x1044d9bb9226a522ce,0x8801b6d94492e34a42,0xdbc1a44da4d57465b4,0xd51a5041a243e10694,0x7a4648d2d239c6760e,0x7834898dedf96c961a,0x76cbce5844ff96f2db,0xfdb688b227c5c72e69,0x838f87194a72de722c,0x164216631c9d43b606,0xed5e5284abfa05c0c9,0x396a5abeaf208605c0,0x574ca5a85e22ca5a97,0xf695f3245943c4a5,0xbd02e05625222f40b8,0xa0edc1a50b1a3434b4,0x78c4b492969078c527,0x10e12af218605c0e95,0xb811228c73e70e1e3,0xa05c0bcdb12c5848f4,0x3ee6a4e017001e99c7,0x434a4a153c9e4f49e4,0xa2534a42103c1e9494,0x88891a529f48c11b48,0xa992645525722a9154,0x542155e7120f207b48,0x89abca5aab935322a9,0x48c2a7d3a749ee3ee4,0xc079146111c349114,0x87728d141f2a329461,0x4640c8d41f43c6393d,0x203fa05b829c792d86,0xabd76175ce59d834d4,0x654f40b7052912ba69,0x783c901816e3a0f744,0x7887b85e12f797f0b0,0x8b94b7389499678b88,0xd11a7a4101ed02dc0b,0xee71a5161a4c3483d,0xc5a46b0c83878c5280,0x8d6358d4603c224b81,0x8980fe816e2af20584,0x70f1887080f248605b,0x2db1405c7a05b88910,0x9359f0ba99c02dc15,0xe526baf57a31c84569,0x5aa2bf3957f15c6398,0x44451257b6b3413245,0x99f09e25a592ee599b,0xdc2177573f57bec8af,0xc2ab48ad2e80a41821,0xf75f752276efa557bb,0x7bd1e8f7bfa5d3b8c2,0x9ae6bdcb6ab54d9c84,0x2d2c904c8423896bf3,0x902d08ad2abc6584f1,0x9758a2311c6a8c6f84,0x5b9ad566b18b53381e,0x7a5926c6a949cb75cd,0xce5b1cbc4b4b25926e,0x99cf9cd6b39ac620f,0x9220992c914483f392,0xa97cbeb13e13c4f4b3,0x7b0f7f4aa109aaab55,0xd9314beb2fad00f600,0x3cba02801849926109,0xf7bc07b003d87bca10,0xb9c8c2e80f61ee709e,0xd5f9c904cd6ab358c4,0x5a13c49421992c9144,0x1c2185626fded26695,0x274f509f09ee4d0248,0xc2e96beff77bfa5d2d,0x72dd0fd2e942104fb8,0xee59bdfb66ce6b9c96,0x56e62103bcb639e6b3,0xcb7729e7232d84cd73,0xb9ae7252ab9c967259,0x682646556de5b6c666,0x30f525b7252865b6d6,0xc46a4b6b167c95499b,0xf2a2832459593a766b,0x1eb0b190fe827221f0,0x232459aacc639d7ab6,0x961612b3d0e75ae827,0x69171d15bdfb6425b6,0xa45515565e3aa2aaab,0x5201290328f3895d04,0x56bd52751aaad67382,0x10129159bce]) (by decide+kernel)
def stopd8_4:=stops 40 [0x78f8bf7c70bf7c18bf,0x7cc8bf68f8bf7c40bf,0x7c58bb04f8bb04f8bf,0xbe68bf7c20bf1cf8bf,0x347f14d345f86f8fe1,0xbb091345f8849a2ec5,0x95345f8488f612268,0x3ce3f8f39a2fc2547f,0x94d17f68d17e00d13c,0x1a2fc21a2fcf1a2fc2,0x1a2fde1a2fce1a2fc3,0x1a2fd91a2fda1a2fc8,0x1a2fcb1a2ec11a2ec1,0xc527c41a2fc7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1920 1439 [0xcfbaf5cd48988aad96,0x735695735598c730fb,0xdb171db5dd17d04905,0x5958dcddad1eff1b52,0x5fa0920d7d72a42340,0x23c7ad5766dd7745f7,0xaa2aa2d56704900248,0x66316d56a8275f5aa2,0xdfb6194d053404a87d,0x495d0534369251d15b,0x5795f9cf5af3959d33,0x396964bb9666d349ac,0xd668265a1402f86104,0x84d9ca42bca52b5796,0x6dcd735ee5b4dcbaa0,0xb241324da209537ab5,0xa1c9b9ae7312821cb4,0xcd7392ce5b396cbc2d,0x5b2e54979089b67259,0x96cca969e735a081e6,0x6ce53099096fb98c5b,0x6b54103d7392ce4b39,0xb2fcb6876dbee6316e,0x17d0e72d972acbee59,0x645926c7394db97ccb,0xda592cb48626d1bda2,0xc639cd69e45c979496,0x39adbc94b75cd7b92c,0x369374b2412d8c8e6,0xda4fc8cba9b46f6962,0xc2a9c22806e8184988,0xda4da245d202f35ace,0xdd0d4eb9ae7a06e8ac,0x7c4ce01ba2a10aa100,0x62a3697d2369044c82,0xe96c6126c3693fc369,0xd2edb09454ba465a42,0x73dabc664b24d89cb7,0xabcf4b396934a0f07e,0x5ce7cd2c8be2f23095,0xd29bd5ab6e48e649b5,0xb72e310845ce5203f2,0x8cdead5b7241335aac,0x6af3d2ce488664b24d,0xde585dca679cd52425,0x7aadb128955b1ab62c,0xb4d75eaf6230aaae24,0xb48215f503bc24f857,0x77b0c3bb49bd5eaf7d,0x615edc5eae7e2d5bba,0x5b1ac621e21ce01de0,0xfed1c03bc448a3d3bd,0x4a24cd8d62d26f348a,0x3c123d2aab891eab6c,0xcad6acc689f1af89ae,0x5ab319a5b0257b0c6b,0xcda444b1847031228f,0xa7cb756955a4ed3223,0x4d26baf55227556708,0xf4936c4a2d257f1584,0x34094092db62512089,0x8d558c202500128021,0x5758d7a1e310e1ebcd,0x561221e21ebcff9fa4,0x955a5d4d9a468b185d,0x10aaae6154e1345756,0x5d6358a4d75eaf57a2,0x837bb76706f78aead1,0xed388eea44d56a8469,0xbec4a2d238eea45518,0x231595b1185d9b6260,0xb191e8c6bdc4555712,0x8407d40c3093e03de2,0xab2e2d5cf9f3878c43,0x3c43f40c311228e768,0x63b7eded1dbf6f68c4,0x88f4a2d2e81862ad8d,0x2780618180f2c7a061,0xe31365b6294bec4a2d,0xb1aab89138ae316903,0x57b456522deac73c79,0xd4b52943878c43c4f9,0x1f11228b4b5e96a562,0x56c6b118562a6d2f41,0x808f80795a410a13ef,0x840310755842b48a53,0xc9a179e0c9f1704b2a,0x8b3059242d6164bcb4,0x96eb6ead4eb3588645,0x6ddb2b76d33b75b750,0x74ea9e722cf9f3a69d,0xa870e5d0f522ce9916,0xd3e87f7ed9bcfc8387,0x6d0eba8c3ca236f3f4,0x7ea640bb6703d43a4b,0x9870e32d840f50f568,0x6f3f2eeaf7379f870e,0xb6d0fc1f9bcfda99ca,0x94d75ea870edead524,0x28b176ca07aebd6ad5,0xa59e2cc50f2dc6d0e1,0x134b66d68770b6b44a,0xbf8da16566825b4060,0x480243fa099087c3ca,0x3cc160990ec3cba183,0x48a3dc1e310faf587c,0xf8ed67e1cebdd04c84,0x16dcdbbdbdae8dbc0e,0xb93165ee6c5b72fba0,0x6866baf71775d2fb8b,0x5eb09412ef5aa04f03,0xeeaf07ce735a66da3a,0xcadbaea935ebf727d1,0x5cc61b344aa59e2cc5,0x36c83d9471f416cd1f,0x8b2b34d2da02c8b25b,0xebf411d1afae562c6f,0xa558f7078c43c3f33e,0x60d786ebf411d158d5,0xebeba62c11d1dd7324,0xc11d008e88f1ebddf9,0xfce517b8bbabdc5dd9,0xdd0cb885f74f2db9b4,0xae1fc1e3119453594b,0xa4bd612814f00a7839,0x79a457f6bbd9cf3094,0x24d1880ae00571d893,0x3d2545ab891eab6c4a,0x9bc109afee89ae3c12,0x4a2540b8c5efbdfec4,0x8cd75eaf6232826b6c,0x936358c4652b2d5a48,0xea1c39343ede30ed9c,0x872b79ff53ef3f20e1,0x40113a87496da1d971,0xf5e6875a5db081c09,0xfa1e316877cca96987,0x3d43876f3f4c207096,0xfb90c3b672de7e41c,0x68766461cade7e9a7d,0x62d0f5ee0f50e1d25b,0x69b02ed840e12df43c,0x8b483874da1e732e5a,0x4a24d1bc227d24db12,0xc202500128125b6c,0x9b15e5ab18404a0025,0x5bac6bd8974621c3d7,0x5b1910f10f5e7fcfca,0x69753669792c614482,0x855384d15c42da538b,0xf9117d5e8842665ab9,0xd6358f55e66d26f132,0x9911c575085508ada9,0x2da5e8b697e2c610de,0x4208ace7cb724b6953,0x6b2c5f252c21372d5e,0x55fabfec4a2d278ad2,0x891462d207c6388b8c,0x78f362d8b57123d56d,0xc462b6c48e449bd58e,0x8c51f47fb128b4aaf6,0x247aadb1228c5a590b,0x56922d56d89048d7b8,0xb9176299c63dc44e4b,0xd7bb4b605d802ec047,0x96ead7b935ef56bdea,0xbdeddbebdc25b08f72,0x96d961a4b7bb8c25be,0x5290e70e7084b738b0,0x2a94d7b6ea12dd]) (by decide+kernel)
def stopd8_5:=stops 40 [0x727c008793e0045c9f,0x6b49f002924f800f,0x27c005293f68013e,0x1c27c00627c20027cf,0x4427c90027de0027c0,0x3227da0027c01027c0,0x7027c10026c10027c0,0x27c70027c01626c0,0x8b1fc00827c03a27d5,0xca7c7f2511fc4647f1,0xfb470bf0968bf18d1f,0xf1d68bfb440bf2568b,0xfb420bfb4e8bf5568b,0x9d1fc90c7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 2318 1628 [0xf7796c0f7007b808f7,0xe4d7bd5af7ab5ef576,0x176325b08f7edbab5e,0x12dd92c25b684692d8,0x55edba84b612ab9eaa,0xaf702d00168023deb5,0xdb7576f7496ead7bd5,0x5bebdfb6ead7b935ee,0xe1a4b7c68fb6ca3dd2,0x6df3db84b78cb096da,0xaa536fdb75096ea94d,0xf56bdc0e30071808f7,0xdd5af726bdda5bab5e,0x496f951a4b611eef2,0x5cf9c25bd6584b605a,0xbd529af6dd425baa53,0xf7ab5ee06200310047,0x2dd5af7ab5ee72dd5a,0xa11f6db5ef12df5ee5,0x96fe1612db823496f,0x7b6ebdb61c391473e7,0x480e50072808f78914,0x4aad2abb2496ead2ab,0x754308411ef6fe5bab,0x12ab55edb284e50d21,0x189d5decf96d2104b6,0x9083089b983489f583,0xbb26bbab5dd423b089,0xc26c26c26c2ec62756,0x7ce1d3ebb4d3ebb0e1,0xba8476f13adb7692d8,0x7df96ead764d7756b,0xd323061137506913ed,0x9a4761283414d3ebb4,0xf5b7f6fdefd087aa0e,0x5f0dcbb7e1b7f6fde,0x6fcb176e8cbb7f6e10,0xd86321f9ce43edfe67,0x3c8e18487bac3490fe,0xadbbb0f59eec3af50c,0x61ae7e873904b387af,0xb70b3c350d42f9dbc6,0xbfadbd6deacf0b3ea1,0xc24bc72eaa99750b6b,0xf2f9def597665cbbd2,0xbd52a2edd65e5def52,0x692efe38fc818cbbc,0x8c65dc2731549777a,0xf55acf79e67b984365,0x9bce6f3d56ab5419f5,0x3acbcbbba9797ceecd,0xaacfb9ebf67537559d,0x7b8fbdc35a2a2aad67,0x87ab2c35d7aa4d77bd,0xbb962cb96ec3d37761,0x978ff32fa1ce412ce1,0x4cbc7ee9613efe62f3,0x19af8fbd2f1f8c5e3f,0x4d78106935fe21fc63,0x8b365af2c2075cbc18,0x9b84dc39c39c35ce6,0xb2fdef55cf9cdc26f5,0xd49755ebea93af7bd7,0xef8bb7766fb77ddd5d,0x20da03e0ad151556a1,0xdbe42e5fdb84bbf544,0x75ff98fbd7cbfaaae5,0xb8436668c275f0a8d2,0x5f9902c896acba805d,0xbd4dd567379cdd6dfb,0x1fc00fe1efd0e7aaad,0x70aa080fe007f0f7a0,0x1fc6c2c07f1dcb0802,0x338d7e728d7c624510,0x46be1f1a46bffc1ffa,0x775d01383b0f48d718,0x57d6ab484b0d6a5161,0x188473a6956a834102,0xa92d571228d5b1ac62,0x80da09036824200a42,0xb1d2b656c21549ee10,0x901a49bc289469082e,0xd016f0ba945f4d9105,0xd4dd48af18479d51f2,0x24c21549d8c2a9548d,0xe4d17e30aa10aa1093,0x4fa4d791542126109e,0x1e967e967e955df493,0xc217e917e9082fea9a,0x410250a311a420bb01,0xaf84abd2aa56586417,0xbd7a03907bd2c257c2,0x9deee9a552bea90af7,0xbacef8bace90ba771e,0x877d515436affb5e64,0x101c8112301c812830,0x5e17700bb40c2be245,0x8436790c215f1c0d21,0x4f9b48c9754c8babc5,0xa358d48ab9e310f10e,0xaed226177899f2dc48,0xe1cf71844e3d1bc4e,0x5cb0a698c7750d5dbb,0xc384e1615c5db86b17,0xdf53ab5d935da7d761,0x56bbb96c3dbd43a671,0xd5aec9aed308eead77,0x27218d226178019f2d,0xc364bb45842267e8c2,0x4761c3850161625b22,0xba96c3e70e9f5da698,0x75769130bc437e5bab,0xddc62800c227230e62,0x6d96177d4c23ba86ae,0x63b245c49296416c58,0xb769a6eddf53ab5dd4,0xdaee24514d36bb089b,0xbae7b6eed9663b65f0,0xc88951db28076cab1b,0x837d420de1790e8df6,0x79dd920e30837c9a30,0x4c8b7a5cc2f117e0b7,0x3abbabb305992c9616,0xdd5a55695cb7522ab5,0x60a7cb756955a437b5,0x41a0812852b0d2105e,0xbfe2610963b3e5b49b,0x89caa308985e83a5b1,0x42e997a4bfe5922030,0xda4fd48aa78b22725c,0x7bc4223f3086ffe668,0xeddffdffdef57ff7ff,0xa3b57c48a36e568dff,0x1cb233957e7895785e,0x1e310e1d14184abe58,0xf60b8e7cf9f391c30e,0xa340bb7be5f42fa976,0xf47eee28fd1fbb8c48,0x599b6248b8c43c43a3,0x5aac738b4aa40fac5a,0xf61203d84840140552,0x5ec3a56c213dc2100,0x8a921b493785308d21,0x602e88d1d4be5e518c,0xbd3172f545d4215465,0x1e64992610aa4eca14,0x84f72681240a103c61,0x69f4aad2ab4aa10930,0x92ad5f4aaf22abbe92,0xe15ba409209086fea,0x79523285338d2105ee,0xf7db84acc5d5bd7dff,0xea7f7bc4aad0add517,0x3f92e3507d5203def5,0x49dc7bb7bb8e7fe5c7,0x9fce81b5dfd5e40b8b,0xc71a7f34c6136f3746,0x3c2f81d07c48a29fc,0x3a583080f9b47370da,0x906321064d8c3c621c,0xe21c39146f9780bda5,0x440b89c2db1445c621,0xba872fb98984627cda,0x2f6496e07eca1e6b1f,0x3edb4b07b136496ea9,0x8774a5bdb7b6489970,0x4a43844faed34c23b0,0x9ac66f7619c3671d87,0x2f2f368fdcbcbd4d9b,0x65c0e5e5d2c19b6e47,0xf612eff7ed9bdb31c7,0x76dbbca3b08776f6c5,0xced60977f5dddf779c,0x775f6552f79faef3e7,0x4feeed2d4adbbed2bc,0x29c3671dd5a5218579,0x63bbf77d3719b7107d,0x843bb7b62b74a71d98,0xf08e3ba84284a7ed1d,0x90467c213773704669,0x4319f38edacfdc7657,0x77b903cf4575084508,0xf847611ef97b66ac7a,0x6d1d96af9e7397211e,0x6ec2467d1c78819c3,0x37b6f6cedaf7c63b32,0x3b6bdf08ec21dd9bdb,0xd90d9c779cf908f7c6,0x1dfb9a9fb7db37bf6c,0xf77f59beca07bed996,0x3569debef39d9bdb5d,0xdda7ecddf7778c3610,0xbf6ccb0d840e7dd72c,0xedbd8467877ee62b37,0xefdb37bf6deda61bcf,0xb373d648777bedf645,0xbab3ecff59bedadefd,0x186c206a773bb357df,0x6b9ae7af7d9bbed9f,0xb372cdefdb7b6686ca,0xe3103e5adefdb33c3b,0xd0179697b0feb9190f,0x55fb61f84c94b9c9f2,0xf8cf73cb65ab9f79cb,0xf6e5bfb7f57eafc643,0xea4924b7356c3f6e69,0x4fdffdff36469d8e34,0x2259153cb4f425b69e,0xa4feeffe7ed3c8bb4f,0x4f27d3c9f4ff6dedb9,0x3edcd727993c9e129e,0xa7ea9a7d30fbbfe19d,0xbdfb66d3e5ecabeead,0x104f3cf396d3fde7d9,0x8200c106f0c924100c,0x153e5a7d316da7d381,0x4fd3ede7fa06082c59,0x8607cd4f3cf3f4ff3f,0xefdb356f445e735ce5,0xb7b724fcb56fea3ecd,0xe7298b4e5f731381fa,0x8bcb51f6ade1327cb2,0x611b239f728fe48965,0x20e8b54a8d35a2a662,0x5b3886eeaeeb45454f,0x3089d2c368984361e,0xc22711d84a6a6689ab,0x1b85f20dd8e3b0f541,0x941d2a337e847d10c2,0x66e6f4d0ea6e6f9cde,0x3907f7fefab43377a0,0x61802c866ced9d8e3b,0x9dac100591df8eead5,0xf1de72a9573f5de7cf,0]) (by decide+kernel)
def stopd8_6:=stops 40 [0x7c6a47f3471fc4c47f,0xe05297e10294bf0e71,0x4bf2014a5f920a52fc,0x52ba2fd505297e3829,0x8fe78284bf0a5105f8,0xe3f9e385b9e0c5e850,0x47f1a11fc684f17e77,0x17e16a3f9e0b52fe04,0x17e10f17a10f16e10f,0x17608f17678817e48f,0x97e78417ea8f17e78b,0xbf0980bf0a71fc2053,0xbd0870bf0818b70818,0x2410bf08f0bf0870]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 1829 762 [0x633c78b052695aacf6,0xf8678b220a2710e94,0x43ebb1a545363a6c63,0x6d3436bb6d34366ed3,0x78e0c3c68669478c05,0xf4763c786949a5a8ec,0xebb2851e4014a129a1,0x1e44349bcdc119a7c2,0x3b6d323a8ec6532366,0x1e480422842194c8ce,0xab07560c58f012ba2b,0x18a0f540cab063c98e,0xd463ebb1a583b09427,0xa31d4636bb6d46366e,0x763ca8ee1e50379b9a,0xa191e58717212a31ac,0xdd909518fbf1d97878,0x3b1a4c3b6adb638ef3,0x8b242d89c82d87ac0e,0x6030f2e1206d8c402d,0xbbf8ec79a0c3cc861e,0xe03ce81e700f361561,0x159877a03bc8586c79,0xfbbf29ace5dfd61e30,0xc535b344363cb8085d,0xf3e0e6b66eebbeef38,0x6161b297ac329f8408,0xfe329aca5661df00ef,0x269a4363cc00867f1c,0x121b6f75921b39ac23,0x941dc44de1e3430efa,0x202156ada138cff587,0xb37db5bbefacd0d8f3,0xac7a11dc3d0067d9fe,0xf7fac31ef8408f443b,0xde1e3830efc121b7be,0x7508da11e543787910,0xac9a690d8f34021a84,0x961b2811e9070f4639,0x1e9464643f8840fc11,0x3e3325c8efe1a5ec3f,0x57eb038f3621fc3f69,0x4cb79b2c3d30cf32bf,0x94a6e47a70d87edcf1,0xc802f70f0207800da7,0xd40eed3c8a9f4f19c3,0x92879c1af5ab56dd63,0x1e9c13c9e329e3389e,0x3d48ee6d3e335e72de,0x72da7da9aca6d3e5dc,0xc181e08369f194535e,0xd1af5ab5653594bdc3,0xf0f541bd4fd3e12879,0xf1e286723d58ce5ab7,0xdedcf772cddc103b56,0x664b91e103731e87ea,0xe3038f3c16f5bdaefc,0xf66e1ea8773dc8fa3,0x2303d60165074a719b,0x794acdd879408f5a06,0xa508c3d70e84698018,0x1ec0334a1023d784a4,0x794acdd67b30c87846,0x3d884924922ca848c8,0x3590f2a487b31c8b06,0x1ec8046090f1a64458,0x7b4094b147ae0c3d98,0x67a523da862b33c204,0x2c18f6e1292f423db0,0x87ae0f18a319328c72,0x318904263165874a11,0x1ee034ab0234d00c26,0x2f4250a13ee3dc8d81,0x7b4719e142314a994,0xdd86f8c3dd0d811a6c,0xe95630f78189ac7023,0x56352c32811a7007b1,0x4fb8f7a2e7c0c4e369,0x8878f7c0924dd09428,0x187b80d08d3a21e311,0x62718f7e187bf050a1,0xf040c61f002c669420,0x82334f85d09c2d3631,0x130426ee1ee030f843,0x182662b2d830812bc2,0x8ad324c213b261843e,0x96174560f084508450,0x68ae7b1b4aec232631,0x28322bc8dd28c66fc2,0x3130f7e07c410f878b,0x34f061ebc44204614e,0x7023df86b0f740a702,0x8b2a32528f8a06334a,0x921f1c330f8c225928,0xe40295993ca79eb15f,0xd62c7227184283f243,0xf1140c2444e5112848,0xf9407c9011bb140c69,0xe5987c70cc3dd02b0,0x391f300f961a316884,0x4a3e40297a11f3465b,0xf1b30f64298e4503c9,0x878f9c0a2730a2b567,0x3c14a7023500879123,0x95e047c91dcc3e801f,0xfa626047d20c3e886e,0xea8ee2b30fa81a9d18,0x207d803eb81f587423,0xf182047db011f680fb,0x740fb82a046a101394,0x784462ac61f280461f,0xf8004d7d61f7c0461f,0xac9d3b30f663a53811,0x50031f8850031f8474,0x91d00318945003165c,0x1f8c242f60918d4420,0xc1233851f0814a3f20,0xc3f304ec9c7e50dd2,0x70a5023f404ec9c7e7,0x63f601fac0fd407e90,0x24931c82463f68824,0xb42351887b42e1e3f7,0xde187c7044dc11a6e1,0x8808c3e880811fc00f,0xc0c61fc87587f10c3f,0xfe80a3eb82d3a31fc,0xd92c2047f6011fd433,0x1fe430ff007f710f87,0x28fb207fa0508c3f88,0xc08d482acc3da02281,0xe21ac3e90081c91371,0x87b50c4d61fec1c08f,0x66063c4e712f0f1ef1,0x35280cbc318984bc31,0xc7587c305d69947902,0xbf187e713023e601f2,0xf463c7fc18f18d4f0d,0x184fbb37e53c33811f,0xb3c7b603d8067b3d42,0x1389d019e9daacf667,0x5403a8063138678b32,0xa9863dc86ec2631a98,0x3e001ef4353f1eec27,0x721318f9a07c504c4,0xe3dc861fa00fbe07d4,0xd08ff6187f20c3dd84,0x9c84c63ff84e3ff04f,0x10f129043c80004922,0x2793cafa0cae00c6a7,0x40801051f201134b4f,0x187d70cd2f75c01900,0xfc07fc0d98db319006,0x1900a13b276201030f,0x652900c0a40306969f,0x403887c3c4811d700,0x7d9040506202414808,0x5c21b4a403064e9d98,0x354013a414a3db822f,0x8ca5cc6397c8657086,0xa51f5475c21e48b341,0xa294806051ffc0ffa1,0x6bbddc21b2d55deefd,0x97063550970612bb77,0xeeddc4ea141820ed04,0x72e0c650fc20651303,0x880c1d364058e9b970,0x70640709bce5101a2a,0x77bb96825dc981d049,0xbbddd93dbbb5765d93,0x402480f1454542cd0a,0xfb77392e0c6ab0f720,0x52025dc450092ee508,0x4068a1f3874d94bb8c,0x4090364088ecb83094,0x81506ea88140409836,0x81815440b82058765c,0xd88843b4725c190320,0xd8f881a1efdddf77b7,0xde206c379b772e865,0x847a3ddfbbf6a3c81c,0x5a11e12ee4c0fb440e,0x7877d9cd63f106d0d,0x126b2287dc40f8efb2,0x108aa6e9a06d479040,0xa84090443b82334a4,0xb1eb901a284eb141ec,0x4a411828408d5c35c8,0x6a9c6412888120903,0x91d090503b88270413,0x2d0416020ac1054082,0xd77bbd4608120b8048,0x1ed2437538c417808,0x120c033104616046af,0x9afac419008c418898,0x6735b3243670241980,0xdf673590460ac52d43,0x39adaddd4ffbec8341,0x520d8042848e0641a8,0x819c2906e3baef7748,0x8d6023819cae97a6e3,0x1c8f7ec8381d2f6381,0xe20f01076083a0df64,0xa4118297a7720f47be,0x1907e026be9483e010,0x99bb8a34a439947238,0x1c649ad98a6b210037,0x2420839ad9bbaaa1f,0x8300412061f4474361,0x7d90861a1dc8420538,0xd908a3bec8441cccff,0xc77108c38bdccd77f7,0x13788491dc4240e211,0x1f4f0fb8bb8bb89f6f,0x963bac24c63212823d,0x1263190]) (by decide+kernel)
def stopd8_7:=stops 40 [0x910bd0910bf2410bd,0x8d0b708d0bf0840bf,0x928bf08c8b708c8bf,0xc22a397f287b0928bb,0xc2022ec2022fc2682e,0xc20e2fc2162ec2702f,0xc23a2fd5042fc20e2d,0x408f2fc2082dc2082f,0x331fc4cc217e11e3f8,0x165f8518fe1028cbf1,0x417c22427c22c7f081,0xd51fc26c7f09b0c5fa,0x7e3f88a8fe22a18bf0,0x130317e6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 2506 985 [0xb884c0b284ec155e9b,0xdcec63588cec74878f,0x140109e3d909c084d1,0x98214837d90a23dfb2,0x8ee215810aa0854042,0xdf642c8f642c0f642b,0x80d2864120e9dc85a0,0x21747710b8085b041,0x105ee21801485f042f,0x218c7773b190c4086,0x9c710cc388651dc432,0xe4330e2f713e434021,0x8432a1f773b190d211,0xc86b19d8c86a013590,0x10d8199b779ca099d8,0x10de0acc437021b433,0xce48cb2866b21c077,0x6eede07c71866b2108,0x69fa1b04090e20e6b6,0x88740cc43986621c83,0xf008770c43b021d415,0x710f6087a1c43c8290,0xc086c332a1e7632108,0x65634942768aab6043,0x1b3606366ee5631ac8,0x10fa3031f710f81b03,0x28121fc6063ee21f83,0x20c11043b888104400,0x910a1bc4420eee5632,0xe783194732b1910c35,0x4482f711100887033d,0xb47ddbb8fb8bb8bdc4,0xefb59ac7d2092866bc,0xdc4458e67bfdf64450,0x51e44686f11183bccd,0x3546ddc00da8f22383,0x13b81b2ddecc4478a6,0x46b309ac834c81105,0x224014a3024268e95a,0xbeef08122447737023,0x902f4377b5df77a46b,0x54112833d091260a44,0xd6081225c048961922,0x66c74dddf77a463507,0xb0235a0979718a81b1,0x4622604c0909c198b,0xddf77f59b77b462264,0xee77226c7b2268040,0xe0d622745531c09138,0x5dfd6f6d6227c35889,0xdd4d3184091403b98e,0x135906990240d89de0,0x13c14a41c028408d6a,0xb5df77846bbeef3812,0x228c114408a10cd77,0xc648a604528cf42452,0xbbdbf182048a801229,0x1b34c67188a9011aef,0xd84bcb8c560d8b3812,0xe048500cc41c05811a,0xf645500977f5aefbbe,0x1b38122b01dcee4558,0xbb37bf6703df6cc33e,0xbd9bdfb661877ee6ec,0x60877ee6bbeef6b04b,0xb915e3de48ae045686,0x87dcfa8d82048b00d3,0x4058aa13c055421b34,0x1edc3207876dc3db86,0x774218d6e3421f6b6e,0x1a0e20e47330fca063,0xf21f0310a23b883904,0x977b37b6609a10d1e8,0x5024590f7dc458860,0x45b022d477116808b3,0x471170388b71ddd086,0x421917611e45d0e22e,0xb43db86cf342191783,0xde313c46de3ab5db31,0xdede318b06de316746,0x41a06d0c6c71d8d701,0x8bd111d9114188430c,0x4118008bf045f0e84,0xa18d9889e0328e3b23,0xfca6b6cb8ef407790d,0x9ad9925118402177ee,0x30735b3775df779462,0xfa18f431dcbbc2048c,0xee7d875d3b9188025d,0xc80c1542790aad1a63,0x897ed4bcb903e3a5e5,0x80fbc07d31dc88635c,0xf107438831041281f9,0x43e8e214877107429f,0xc28c825013221a3d1e,0x638ee2318118a08311,0x8711923bb910c8c804,0x3423c8cc1c4658e232,0x8d9e64432338644323,0x623403119e2eed4c69,0x25986440986bbeef6,0x8c469066234474235d,0x5010a61883b0c41d83,0xa0eeb15ac469848121,0x8fdfb235811aa3ac46,0xbbeef6b11ae02109b3,0xdded66dded6bbeef66,0xd9046c0181bbeef66e,0x4091b60246d0c91648,0x8dc14cc690fb9f61b0,0xa84f31556237811ba0,0x81f68a9661f1710282,0x6237c33776818d7636,0x20f07330fce1ac4700,0x5504220ee20f068c3e,0x64458e21f8310ac08,0xcc4710662384330cda,0x11c81988e31cec8b10,0x6dbbc8e7047302394,0x1d408e90d623a004da,0x1ddda06476023ac771,0x1de3591dc38b8b88ed,0x3494f368191e036819,0x623c811e219b681ed0,0x1dd623d077588f3056,0xae0273324a19ac8f5,0xe6b66e6b5df77bc09,0x23dc14f97784091ec,0xeba77da0777dde47c,0x2a84f4155a3487dcfb,0x6a5e5d661f4bcb902a,0xf03ea0ee4631af04bf,0xd1c419020980fd007d,0x710b03b883d14ff883,0x413009918cee7721fc,0x711f408f904190e1c6,0xfd1ddc8c647e023ec7,0x647f83b91fc38b8b88,0xdf61bcc8c64800c8c,0x144f51452920228a69,0x6de31af412ca322058,0x70d292040ac43382f3,0xede3220010b6021482,0x9142362194adedb6f1,0x18a2398917c08b3192,0x2061a523e411d215f9,0x2705eede377e524101,0xb78c906048282f7148,0x4840dbc64838c9167b,0x74688fb9f51d04dbc6,0x8909145ad887b10f19,0xdbc6129641f7102e2a,0x7b10c75b1ddbc635f0,0x31216090a1cc5ed88,0x8e21707774a4868243,0xb10d8a136f1ebd6440,0x7dc45a022b415890e1,0xf711d408d804630d88,0x243c776f191f43621,0xbf2418120a09110488,0x9121af597177776f1b,0xe244c1ce2c4a39b78c,0xc8a204490d7ac9141d,0x9bb89fc4fee22fc753,0x2f5aa3bbfbdf7122a3,0x4de2458773bfe77ede,0xdf47dc5dc5dd880dbc,0xca29ad5b75922e35eb,0x92301b9b77b78ade28,0x250cd648c8eedbc652,0x8c01d4f91460a73595,0x29acade2f773fc9fb8,0xb1542410e56dd648d0,0x48f0e2474712381891,0xc4cd9ee6f7ed891f0c,0x7190da09201be8fb25,0x554d01be83ebbf2976,0x5f825906440c0a13d8,0xf02f10500a3ea877e3,0xbf77e4410217414a41,0xa8caff22902ff224c3,0x847c8c711cc48c1045,0x41482816a0c8fb0475,0x2423aeff8bc4830241,0xc924808923044910c9,0x9c0477e493077e4928,0x25439892904940aa24,0xfd892d0c496024ac71,0x38b989290c49705feb,0x28da06437024c0125e,0xd075d77fb80c906048,0xa97faffc65d1a03ee7,0x77e129631f710322,0xee5febfc75c1d77e36,0x831c42f0ee20f86ca3,0x22d8115c023bfd7ac8,0x88ec046c823202ffee,0x12623baefc8fc0bffb,0xdf926635eb224c8717,0xdc433809c3f48a9471,0x44d0eeb218c04ecc87,0xbbfbdf711623988aa0,0x5ee2324747b88b71d9,0x21bc41486e6eedc07c,0x2680e6b2ee24c47124,0x8c324d86bd649a86f1,0x5509133c7dcf98e826,0xb78f6f18b342a84f71,0xde3aadbc7b78c9371d,0xa38c6c11a38f6f1d56,0x771052387d61d18e7b,0xc44202e27c93804ff3,0xc4420e219010923b8b,0x4e4346398e7bac88c1,0x8ca649d04f2dc9f3b2,0x8b9ee8e323f4372476,0x19e2458765b25d890f,0xf7f1926a3bba38c922,0x4501ce1fa844a79a38,0xb88ca1df645c018772,0x20a85dfdf649d8f7ef,0x24d0771090388470de,0x927811e8fdfc6de2ee,0x7ed47927a026b56d47,0xa870fae3beda7c2e7,0x8f644a008af2818ce2,0x9926109d93142f6452,0x45649f0a8af541b456,0x7b78adeccc632889d8,0x37021b477127e1b9b7,0xaf471f76e23dc47dc4,0xeb21940ce1fac34a19,0x2e47115e08ab044d8e,0x4158ee232c76b23ee2,0x1dc4de24c8712461bc,0x2e56dd64a08d7ac940,0x77d24d3e9334b351b4,0xa2b2f4b691ed23e93b,0x76b23d6463ae809f09,0x2234349bc4158e1f60,0x6464530d64644a8eab,0xbdddb491592482e2bd,0xbdbec91d1dc4a10aab,0x8871c4a18f7eeefb,0xf47bbf77e135977111,0xfb39ac7ec092894408,0x583b88cc1df645d0e,0x3d1e4a006f126a0271,0x5dc7ddbf8da8f25142,0x900947145c9a64a30a,0x96ed3c64a50e252412,0x6ec94c194f934c94b1,0x9351db98c94e04a687,0xf7253c24dfc7a38c,0x5509133c7dcf98e895,0x63610e0061284f81,0x6f1058387d91df7de,0x6398e4223c8851c433,0xbb3d3b91fc1b923b84,0x6ccf1f73e63a49c00f,0x1aa812a2284f915508,0x83f20385512a411e8f,0xbefb40fc1f9040381f,0x82d03f681f800fb43,0xa98eeede320fc71066,0xe21a477107e08351c4,0x4e3d913808961c4430,0x8bb04580187722b011,0x4fc8c31c4fc9f91780,0xbc11b408ce0466827e,0xaa06ede323fc7bee23,0x483820cc105c082d04,0xbbf24cc124a3b89120,0xa08e24f07126c026be,0xf9c2307f000c9451c4,0x7f507e4fc9fe52c1,0x5500fc6ab0f707e27d,0x16807e2cf07b92ac09,0x1e7c13f27e3af007e3,0xc83504170dc063ed8,0x8710425021043ddbb8,0x3f22a013f225c111c0,0x8db0f7255c13f7b9,0x1920009f91ec09f91e,0x2340917048407bb770,0x25643dc9580f724981,0x4b10420a3775dacdd7,0xd7d7eb775d60495a09,0xc60095b02d002ae03,0x75c4fb0dd72812570,0xe8495e04ae80811b10,0x66e9bb30cd708c4af8,0x922d084ebebddd3dd7,0x6bb31cc3c64b004924,0xc6c51878ca6b885c1e,0xa589610c410808c135,0x9630c6ec6e1024b104,0x2925947424b20374a4,0x9c3589ac730f192cc1,0x6f03918d9b151c4625,0x2444fc110f9c046324,0x48b8c4b40b811b1804,0xba464b5825a867ac4b,0x312d80637146491324,0xb440c81840e46325b0,0x35c6301ae4b6818c40,0xc708d1d896e1d08d8e,0x92e006312de1607561,0x482a0525c812e238c1,0xcdc11a27c238125cc1,0x9ac6102578426084dd,0xd930c225d01334d636,0x45225d424569926109,0x4c632c257f15eae308,0x9a2bdb07b60c89d846,0xad08c5b22b19f19bf0,0x12d81882f0411028c4,0x2d0031c67024b606b1,0x18c80b4635c9761ae,0x864bc06625dc742364,0xa4bc888125e0046d5,0x92f8097b04160292f4,0x1c0]) (by decide+kernel)
def stopd8_8:=stops 40 [0x7a70316e70317f307f,0x7a48317a48317e7031,0x7608317640317e1a21,0x7ea8317e38317e5831,0xc2bce17e20317e19d1,0x8de8fe78270bf0af1f,0x8131fc4d47f135385f,0xc385f8c28fe30a70bf,0x385f9c885f92385fb,0xc645b9c645fb4385b9,0xce05f82385d82385f9,0xa385f8e385b9c2c5d9,0x2965f9c105b9c105fa,0x52c7f78]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 2114 497 [0xf400910c7c062a2356,0x889445a111889fa221,0x8c66231169064b24be,0x8046ea5e31b2425e3c,0x312fe097e0c4178208,0xc9820cc4c08226003,0x9898104c00662bf2c6,0x93cb462d1081c93061,0xd9c930a09840cc9e59,0x43261c173d0930c32,0x409891963879226203,0xba978c98b192620131,0x45530fa00ad312f1b5,0x97a125f87737146258,0x498d0528c526306beb,0x4560c584ff08126381,0x823054811b28144fe1,0x4c8848126403131e18,0xa09930cdd093243b8a,0x8c04aeb12fe3630fb,0x8d9603da38c7358462,0x2932a0a7024ca00fc0,0xbd625744ff9fec3f20,0x849770c4b706290460,0xe14997090a4cb0085e,0xfc5a51d2b274ec600c,0x6366030073fc63413,0x3213b272660374bd30,0x491374c0194284fb93,0x904cd0626001137146,0xb93361831711c2047f,0x82405023668d70b2c6,0x62670046263c310600,0x99e031899d07024ce0,0xcc4b98290540acc0c,0xc23c7608126800499f,0xca98c83004120eb12b,0x2098104bc08f1c9680,0x45861024d182688134,0x64713fc470fa4322c3,0x58871c2cc11e393480,0x2c364586dd58863670,0x61b478e4d302694332,0x8b0e3c726a03134e11,0x6ac478e4d50e849a90,0x10c9ad058f1ca4d602,0xb10c9ae0119fb5bab,0x2466307d608b10c9af,0x1dc0ac43662c4626c0,0x1c3ea0718983051942,0x222046cf01091c5001,0x126cc478e4d90eb136,0x2c408987f004da0638,0xf5c2a51d0e489b8a31,0x9621ac432670136a35,0x601409482c04bd02f5,0x4ce06264074236800c,0x8c335771b589b60702,0xd625d017597a1c4625,0x460c803c0930a09841,0x82ee314042ee30fac1,0x880aee318d42ee3169,0x302694358998170236,0xc026dc0c66607b024d,0x19819c0937409b904d,0xc4b20257c74dd316c7,0x7906408260c88c7b90,0x25e413112de09690d7,0x6d719819c48064c30,0x60c8406320deadd66,0x1b8b4e0dc50206e1f6,0x52118da43effdf18d8,0x3220832041301ee437,0x34e099d0c4cc826501,0xec0c48464db026c431,0x211937c09bd04de026,0x8c725292ca08931671,0x4641382464149bf19,0x442bd3447922cb0236,0x98140c14a4e00d7286,0xb13840a4e086348636,0x6409aa052904e0a562,0x36e0ac6ec690cd2193,0xbd3486730da526ec1,0x93e9e52a4892529386,0x86912e2096a1dd4f27,0x625a831314098904bd,0x9388097a044c444150,0x4e280c8c57a740d841,0x14e918da835c4a51ae,0x620a83138c1a3c72f7,0x8ce91939209c804e38,0xc4de026e0632f19674,0x9b193960dd8dd89ca0,0xcc0738c9cc05270c15,0x20809cd05e9d232949,0x5273c34a4e70d7d729,0x48da5662b59b19599a,0xd3d3e52a4893d33867,0x864c402225ac7753e9,0x299e31b5406482bd33,0xed96678ccf1c78e5ee,0x274034a4de826e45b2,0x3274412e60f919f236,0xd921b24320b01132ce,0x3318e4a5259811282,0x5d4112e432efddf905,0xc74e819316324be022,0x809d30c4e90d7d7120,0xb589d604160275413a,0xa06529d43273031b9b,0x6028200fb4064a2bd3,0x5264810500a748c6d,0xba0748ce91936609ab,0x793a00a4e602937c09,0x21b20d85577af695bd,0xb5d2ac36d5bc7da294,0x5bc6da297befab78f,0x7af697b46ca509436c,0xad5dbbec9ebfafbbd7,0x71454542d40a19d794,0xaf089877af38b78c9d,0x4809d797afebf51613,0x4ebc6d90b78c675e2d,0x32c098c041b0a2f4d8,0x8293b00d97ab78c251,0x78c9db06ea89da04ec,0x9de04ee8aa277017ab,0x8566efb4c61b38b78c,0xfb4af0d840e4a4ef81,0x9d3b14232c3bf73769,0xe5293c21a526949e00,0x411842b34a9b4a4f93,0x37c7dae94e1b386f8d,0x735f4bdf7d37c636d0,0x9f7278c3724f10cf4a,0xda3e20dc0caeeb2850,0xa8236f1c293be0ed19,0x6ee279014671525775,0xbdd2d3fef7dc4f28e,0x3af869f0866b5e87c3,0x8d041b8e2f1da33b46,0x9889e60d26f132e09,0xa4f383b465eab4f061,0xa115a649842764c508,0x7c560f084bb0c8a508,0x929232227a00424c21,0x76315842bb77d24d3e,0x8c2f7db7e113d2022b,0x18f11ca09f15f4a715,0xdc5894dd652b782173,0xaf435e87cd2f77bf6d,0x95dd2f713d40a535,0x28bd89649eb1c5c2d4,0xa08c6db0a08c250a0a,0x63964c7c5cb18f9bba,0x47713d81bc4c70e2f4,0x295b93ca7cd9eeb27b,0xe63938a08c2141f92e,0xd50464f786e49ee118,0xe00651c504792f714b,0x771465947358466f10,0x194de6b04d6ccb35b3,0x3d83b889bcc13dab03,0x47ac63ee2ee2ee2f71,0x9f01cd619c4c78495d,0xf17ba9ff7d93e23bec,0xe83bac9f31c4f90ee2,0x7288400de5e86d4793,0xc13ec1989f50ccda7e,0x947184a29aca56627d,0x284e6b7758251cd631,0x686d931f71772783ee,0x88f27b43789e60de6,0xaca5ee27e413f01a1b,0xe8735866b264014a19,0x6085094fdac30bde27,0x62d50a7f4fde31c284,0xf811b705dfbbe31c03,0xe9034fe9fa4627ec54,0xdcc528c9ea99961a74,0xc64a3149d809a633ef,0x41450606c27df25279,0xa76294620e015a11b7,0xf8337424fe8293f813,0xc0e9b09f727fc6c627,0x8127a8149e40528c41,0x85dfbbe31c8362d587,0x22c1d084a7e1f811b7,0x8a001d620ec13b2088,0x8c329f8c62b714021,0xc5010ebda82072459,0x236f86a7f4fd98a03,0xb53b58a04091883b0b,0xfa7ed62814042115d1,0x7434fe9fb3369fb353,0x8b8a822d1c50382818,0x20332fe320f0713b42,0xe21c118a0a1c504828,0xb4715d193dc38b8b89,0x1ec50682830141629b,0x8c6e00ae8c250a0e2b,0x133019883c1c31baae,0xe03024fd0ee27c077,0xf0115d1b69fe3d98a,0xa1205088ee284063ca,0x52f58a131dd638ae8c,0x414281995d1aba3494,0xac230ca29aca566285,0xa309f29fb78e304a39,0xed8aeddf08b8043bab,0x2c31eec27bbc83d1c4,0x1864f78e2e2e278c73,0x2ef84a1420527ed1c4,0xf470f7613f50618dc2,0x7359332099404c8820,0x194300a171dc50b04e,0xb0a32949dc010a7106,0x768e148a157619c2,0x7103907dae9693a70e,0x85e4e9c7601d39063,0x80281815ba539aca56,0x8652f7ee50b04fdc50,0x5a793c9e528e1c835e,0xf78a92bbac8090139a,0xdefb8a191cddc4fe02,0xd019ad7a1f179a5a7f,0x50d8aa121010040a50,0x5e8652f737bf6cddcc,0xe631cbbf293ba088bd,0x51424517abd0f244d2,0x9020f8178abd0c6e30,0x5088293fa157194a4c,0x381abd0da5e694a170,0x2a8a1f050f0287414,0x230c5110ee62884144,0xb4ac512055c6ab8d8a,0x389de0da08bc7757a1,0xf0055c6ab8f9df907c,0xc61c08ed04d65c5dc4,0xc6e40bd0c252ae355,0x4d6ab8d5718ec23abd,0xc055c7dc5090281c2,0x75bad7842ed1c5e865,0x522cc11af281091e8f,0xf08d135b72408dca02,0x9444bccdd6a06cc31a,0xc635e57f1622860e28,0xc6bea9671af6638940,0xe37304a0631af15ac0,0x23168b24d6dc118235,0xe2451e84a270d8944c,0x38940]) (by decide+kernel)
def stopd8_9:=stops 40 [0x7f8fe1fef0bf7910bd,0x102fc9647f784b25f8,0x3c2bc93c2fde102bde,0x162ec13c2ec93c2f49,0x3a2fd53c2fc73c2fde,0x510af1211fde082fde,0x4d0bf2440bd2440bf2,0x408af2408bf24c8bf2,0x5c0af2408ab2408bb2,0x4976482a4bf2458bb2,0x7e4846cbb0a91ec905,0xfe4ba17e48417e4871,0x25c4fc01fc9402ffa0,0x5c2f9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1798 2600 [0xaa319bf3e135ed79c2,0xc19ccac8ad23045611,0xe015c71c6b9acade58,0xc9c7703ee18a6b099e,0x507e0180b9005c8660,0x68a850c1c5d5aa1434,0xe18dd0340684303407,0x9b57b8bccd77e6ee66,0xc05c86602e43304d65,0x2e433017200b90eeac,0xd40b91dd564ea05c80,0x26c7740d019fbb3940,0x94f00d000318e2e2e0,0xe28cb28e6b58c06801,0xad2934ade6b34d6d6e,0x7acd2a656b34b77696,0xed1c03a8016a1a5269,0xa58c0ea1dae9593a76,0xe9526b629463740ea1,0x15e9427dea9fbaac56,0x206bd50992194700ea,0x792354a6b6e08c5128,0x7b5e5784a68739eecd,0x930781af578230e6cd,0x3186850e141f8808c1,0x139b8237c229f3e075,0xcd699933379b9206a,0x6722a80ae086354863,0x7e41e3040d4e2ba91,0xb3f40eb230842143c1,0x206a455eb562366731,0x1b1f2f82324f85d0d4,0xa210352a91102fb8e1,0x9296c4d657f3e2b8c5,0xa20083f30518328031,0xb6b1e2f60760184210,0xf19a5f02bfebfecc5c,0x15c1c0e48b23180570,0x440e986e80ae1827c0,0xca47703f01889217c,0xc0e70108511041fa02,0x5f51c3669740e71af8,0x7be44be2c5f1c4363a,0x5f34b73ee6e6380738,0xc91380738c9167a122,0xe72d9c813633961992,0xdc94b9c9b2ce17c52,0x3b9b79b2d5cf33415d,0xcc26e6ad05743724b3,0xea138e31f1789e4fa7,0x21cc0570512262699a,0x2b819d5194315e72d,0xd3d3ef0862bce5989a,0x61912ad4d6720f8bc9,0x66ce406319c816a339,0x15e0dc9772d6ce6bd9,0xe727cb4058cc9348b4,0x4897dcd05783726cb2,0x83348af6930421cca6,0x778428906915a5d014,0x57c0613b77d2d906f,0x75318fa6e210a28121,0xcde10aa8ad196c3814,0xa02901846ea6eb4ad5,0xab51820bab5737f4b,0xac23424318c53e1269,0xdad5eaa437d15a4608,0x5b78ba1f4ca3986faa,0xdfefbaf7dd498a2b3a,0xbfed57556adad522ab,0x4494b2abee3ece9224,0xc7213e1755b3ecf95e,0xc92657f3e2ba95631c,0x3b90d30b3427d9b3ec,0x4685070a8fad566af4,0xeb1175aa44dedacdc8,0x84667d9f18ccf840e7,0xab354ae88ca10b3ecf,0xa44deca324898206a1,0x704cc17d0e7eb1175a,0xa1b1c3830877c1a616,0xfb3ed667d9f6b37211,0x9aa57186567d9f08cc,0x9c6a855608410350d5,0x5aad6ce4816411a1c1,0x542108ac06104defdd,0x1359acfb58233eccfb,0x2ba916722af42d67c2,0x83f605d67e23040d4e,0x18fe0787184210a2a0,0x7d9f48d588c60b08d1,0x8467da4d667d9f666,0x2a9c2e86a103522a94,0x771ae3689c7c118e7c,0x8ad7fc8e16494be93,0xaa115d4aa4d67ead56,0x45762ba842a9542154,0x2ae72660ca8131c023,0xc08d0108516041fb8,0x8cc7228c237408d1cc,0x525affb22c9919c636,0x8b384023467ced5081,0x151ba0468a84023454,0x76318c53e126f0808d,0x2633fd15b4608ac234,0xd575267d9f0234011a,0x33d871d8faa1194f85,0x558adef8c2aa5f71d8,0x36456c22bacc575085,0x9ff7edbdb04f7d6efc,0x6f7edbd840b59fe935,0x7aaea455e85acfb426,0x1b4803e08cd3e1040d,0x7b608ae096309bb8f1,0xcf8c20234011a19bdb,0x22bacc575085548ada,0xf01aed9832b04c44ec,0xc77d50dd842145c107,0xee21644c558da571b1,0xd19f38eea455e85388,0xadd933ecf811a008d1,0x800e441f556329f0ba,0xb15bdf18560bee3d46,0x70ad8457598aea10aa,0x81c923eeced1d0ebcd,0x6f6d9cb4b297c7d0e4,0x227ccb24488b2625fb,0x66515d4aa552257e51,0x844fb55d462ba8c229,0xfb6690c7d9e5046d90,0xc70baaea5524cc89bd,0x696b2f9001c9a39387,0x16e659225059372f39,0x3686308ad26cd1f289,0xa3af344277ed575eab,0x8e4e1f7011e1011b48,0xb1542da598be404726,0x22c5911d2c9a17edbd,0x11c2a30bb324e444cb,0xde15eab0cde2b02380,0xe0810658081f90100,0xa300616a5269493a7,0xc3e81bc3bd181bc021,0x93e527da5c4069d3e9,0xb22de5842cd4308562,0xb18562a6d2f40de15c,0x1427dce169c89616ec,0x6914a700de00f2b482,0xf0047840c7d2eab085,0xc26f7ed9a4b1f57808,0x8e175581bc00de0798,0xd2d25f208393c7280f,0x464b224059372cab96,0xb3cc8889655fc88b16,0xfa42890a8402385562,0x3018c5409315650879,0x740da4d5ed7f6ab586,0xfa07008e05225f481e,0xabfd7f0e0c1065a081,0x51a028c820fe807f20,0x1f408e1e28c08e0108,0x90ec51e303aff5ff56,0x96630cc71a8c39c473,0x5fe997d02385f2c8bb,0xebf91342e1975fe697,0xe81f48897d0238242,0xf5883efb69f08e011c,0x57c0bee42c68d0e4f1,0xb2f730bf748b2bc5ac,0x8e96480b58ad3964f8,0x10ab348acc1647fe10,0x832e040fd876b15be6,0x820fec11ff9ff87080,0x9555abf306f708428d,0x3b1078c0cffcfff561,0x98c342c68d0e4f1cde,0x8b7bb40ab17cb22ee5,0x2685c32cffe6167ff4,0x896f756adee90b3ff2,0xd56f77bab56f7ecc88,0]) (by decide+kernel)
def stopd8_10:=stops 40 [0x7885d906c42ec4dc7f,0x442df3442fc25c7b09,0xe10310bfcc3be61ff3,0xc204770811fc206216,0xc8442f48442bc8442f,0xc7442fcb442ec1442e,0x7205f900ed2fc4442f,0x5f903c52fc2dc7f0b,0xe98817e406f4bf3c72,0xfd2205f9008b2fd30f,0xbf20c8bf6840bfa43,0xab0440bb0440af044,0x8bb21c0af21c0bf044,0x1c40bf205]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1957 1309 [0xd22b4baaff59369046,0x6e0f84cc500dc0d0aa,0xc4390a08c1086f500,0x4afb2be10210aa89b0,0xf59611c037074ba118,0x57a3a455e02aec749d,0x730319bf09a2b2af81,0xb2c2c8ad2304569188,0x823a456002afc7493e,0x30ae04a540d22b0815,0x5691822b48c43a018d,0x36bb667b864cf15b0c,0xc71d8dec1d842a9240,0x8229501313ea1886c0,0x2818ed388ecac40561,0x8eb04238ecac604456,0x158e0a1157e1ac55d,0x332c218aca563822b2,0xaf043a818c43b021d4,0x18cb0ba2b48c45180,0xac8044560008c55e,0xc43b018cdf84d15810,0x9ee193645691822b48,0xc891f1a40320fe1fd9,0x2b2c1115940ac90459,0x1e40dee00790308f3,0x3ec19886e0436818dd,0xec19aee43686627dc1,0x7f0fe3025660226293,0xb307f0fecc1fc3fb30,0xce01fc88acd0c1fc3f,0x201d22b40159e0a04a,0x452b3c1c01e4126009,0xe3267803c80792403a,0xa408ad1041fc3fb33d,0xa03c81be000f202115,0x4c11313ee1886e011b,0x115a8183fb07f0812b,0x88ad01d095aa03f9,0x2af4758211c01e4126,0xd201e4158e08ac10d6,0x86658491595900ac71,0xf0087703180af043b,0xe03196174569188a31,0xe41590088ac20118ab,0x188780319bf09a2b01,0x33dc326c8ad2304569,0x410a56b02934a49d3b,0x4001be4010006154a,0x280ca0ac52ddca31ba,0x26695988790521bc04,0x3016400b2030256b82,0x15b018a56602c8042b,0x795a4d294095b21391,0x56d02b49a53804000,0x590667b864cf0080,0x2000422b6c11480b2,0x410de02374080037d0,0x95ba0898a56e0621e,0x64088ade0c5602c804,0x2b681117a12b7c01,0x66bdf39451e8ee3804,0x1115a60acc04456186,0x73586514d656e82b5c,0x464845025708e2b80,0xae20431862b666f37,0x5ca19ba12b901115c6,0x8252c62b1054629141,0xde04ae71c573009ec8,0x124f811bec04aa4908,0x404cacf8452582ba01,0xb15d608851c57502ba,0x2bf8ae3168b6c2eab6,0xa80acd1d22a4c75961,0x234348ade056c0e915,0xad2310fc0634c2d810,0x184113c56c3158c608,0x59c3a402b858454000,0x1595be0ad91d22b541,0xfe39b610457300610d,0x8acae21d2ee26c4310,0x158a324d57e59c842c,0xa00acf04455582bb01,0x5da399610c56529115,0x8801dcc577862bb81,0xec4571822e26c81102,0xf0071595e03a4afb2b,0xe59c8422a9c15e208a,0xc01240088ac61926a3,0x9b3d218acada052224,0x22657d5f6622147679,0x8304410ee904565780,0xf00d22b90117136608,0xcc715e40264bb4308a,0xea9a578447c983ee2b,0xd657a8e2bd014f7410,0xea9a5dc57b0ce4e50c,0xe0515ee0a1be95f410,0x22bcafed340980da2b,0x300250a4c291e1f63d,0x3b48e8e317ac7dae81,0x8af91188ca1bf40130,0xe9ded1e9042be821b6,0x8b42938495f428a96a,0x48fa579c02600c2bda,0x47065795fba8c215f4,0x2600c2bc574010af,0xd450fee3a6c215e37f,0x2310f10fd026004a26,0x48a3d3bcafc0d895f6,0x2bcaf6d35ef9c02604,0xbfc758afe0cc57e8aa,0x7716040b010cc58002,0x8180857fd7fda11e54,0x160839acf7def9c365,0x3191eeb24a2812c147,0x7192c1865af7d9bbed,0xefb362d16886ca04b0,0x18eecb3362cc90ee11,0xb80960132584019403,0x40b090b0d844793da3,0x58ce4e50cd652f7161,0x57b8178bcaf41dc58,0xbe5820297414aa0a5c,0xe2c28161238b0606f9,0x2581618094e04a68,0xa037828dc14760a586,0x85260458687a87920f,0x1d8e626ee01bc0dfe0,0x5a312ba415cc0a5c05,0x4416200b0f058708b4,0xf406f0c4413258902c,0xf7a46f70c5f918f261,0x2f46c62f37cdf67462,0xc5e58a02c4c0bc5280,0x6b00bc5e29382c540b,0x380001bc0bc63a02f1,0xd1837cdf1d947406f0,0x4bd02220110e07fa03,0x58b061fe813f209f80,0x1b802e8162e1897a04,0x57502b8014ba0a5505,0x320df37cb1801006f0,0x837cdf62c681be6f96,0x963a0b1c06f9bec58d,0x406f058f837cb1e06f,0x1640094e0031825347,0x16460b2204e202c84,0x308130e3a03782c9,0x1bc3164a08b22044e2,0x261545795eda2f73c0,0x9cbdf7bedc964e3b8b,0x8f22307700de38b281,0x94594847a3d7fd7fda,0x7129c094d033243301,0xce4e50cd659582ca8,0x7c08ff1fcaf51dc596,0x52f001bc1618006f05,0x78b0709d3960a0a560,0xf016560b2a1c586029,0xa091e1f4096051c028,0x2c07010f40f2219165,0x4b0c9177318b377301,0x5738297814783bba0,0x6600b2f059708c4aeb,0x60a4d2e7259902cc41,0x1fded1c7fc94652966,0xf16b474b1fd3a76707,0x3810025847f18ec47,0x1a566940ad0d2f4096,0x35034a430ac5681ec,0x1e90274e3b303804b0,0x14ac0a380d291120a5,0x281ec0a50804b02b84,0x13966c13966a0b340d,0x12c0b381d284fb966e,0x3392ce4673d6081ce0,0x963032d6ebdfeb1674,0x8c42364e32c0e5025c,0x67ac1ce4633dfe87b9,0x8c6081cb3c1dd62cec,0xc646423040ed0f7318,0xef846cb59a1ca04b92,0x1863dfeb048e5acf7d,0xcd064b1c196b0c7be3,0xc8967a2312bfb12812,0x8228c59f0662bf8333,0xee4b400c59f808c52f,0x47bed162d04042d5ff,0x60b4219e85efbdf6b0,0xb58a5f010db439c968,0x2c38658a3df08c11ef,0xbdf58cf38ce04b2e19,0x30779de29488a3436e,0x7d99efbdf19f3e0470,0x7d8ae94f83e6817bef,0xe667bef7f5fe599a45,0x23b87163a0b0f04f10,0x8d8e2ffb58b3505978,0x28896881b17987dd90,0x5ae04429502464645a,0xffc3f0f8c780a1f87c,0xe18b460cdd5ff1c102,0x2295c13773733168,0x969218b4801024cc53,0x5a58c9694022ffb5ef,0xfe5a70c969a08b4c04,0xe0af910fc3e57b078b,0xfcb4f0c0468298014a,0xc058802c2c33df7bfa,0xfe4036eaff96600b2,0x20b5010fb33ca37b07,0x52b10fa30362d4816a,0x619babfe38285ff87c,0xfa0c4458662d50316a,0x45ff2d58316aa02049,0x9280571ddd5ff2d5c0,0x32826b6c4a24bfebfe,0x59450259b0e2c78772,0x199a1ce48b3908cd2,0xc6220947197fe2316b,0x79067025988e2c4470,0x81de778a5809171846,0xf5ff09f1efa4f811c1,0x457e0ae94f6308775f,0xe1c58f82c4813c639a,0x7051d0e2cdc166408f,0x8c7dd8f8e8e01d6005,0x707784214b4122c327,0x89b61c3fd8e81d6070,0xcf4ee457106914743b,0x4a3324122700eb1922,0x29739018c6720610ce,0x6dc94b9c96420b2019,0xc8cb161033d122df3c,0xb4b05325718ce5bc5a,0xdc96b41be78db926e4,0xf3c7]) (by decide+kernel)
def stopd8_11:=stops 40 [0x2020bf20e8bf5440bf,0xfc3047f1b71fc86c7f,0x2fd5342fc3247f8151,0x31fc93c7f2651fda08,0xcc8bf0931fcd147f17,0xc8bf64e8bf54c8bf1,0x87f0b91fca0fc507f1,0x8bf602fa01fdb0ff5,0x20bf04e8bf5408bf1c,0x17408a17620608ba04,0xec1562ec2e4117608a,0xec13026c1202edb022,0x15022ec7022]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 2118 2500 [0xf1de2f57a9e4f2794a,0x169808b42172baaca4,0xad07be51222d6c1311,0x65149c3b862bce5a45,0x514d79c96b8189af7d,0x66b2f16443a9f4e9c6,0xae8e9169a08b430b28,0x81a8339018c672d565,0x6725938e1912e72d9c,0x1682cc1b920992d783,0x5ce4b2405918199209,0x7b8645a0b306e4b380,0xba3b92d383725720ce,0x60d0824b5f01c23116,0x8024924916bc26627d,0xe1867132b44d925b2d,0x62b26a36489d783edb,0xec3a525089c4761d29,0x83420c47183431d638,0xc0d763084a14b85159,0xd631476f025308662f,0x12ce83589ac56b24bb,0x69bb58e04b611dc538,0xac30059177a8c5b106,0x8c1a207812d8c3589,0xa33716c01452f06e5,0x20cc5c81ae87f7feff,0x52d9014200b23604a6,0x73704669f08e04b650,0xeda4fa8ecb66010986,0x1e4109e108a5184f38,0x6ce23ddbc5af19e8ac,0xb1674325b482da0331,0xf51f22da81447c23b6,0xe8fb5db3068a22cd1d,0xbae46ec244530112a3,0x564ac6998d91f47ce3,0x47c63bcb14c6189fb0,0x29423b47d1f58ed1f,0x9f4f4914e3bc94a5b5,0xae069894c132dac13e,0x27d3e9e5b20edffdff,0xb4f2db03260362a643,0xe8f96da0a5b5022295,0xe129e4f27d3da509bf,0xe52b72d2effeff93c9,0x4fce5b25b70081fbbf,0x3845bda5cf51feade,0x311a3f9c96ca0b610b,0xb9697ab784cb51f295,0x496de038462973947d,0x4922d884cc4fac1a40,0x2623686fcb65b80492,0x964ec938d9a27c18c2,0xa7089f5da69a4761d2,0x183480c4518e3b0e94,0x81adc610942988a4e3,0x589ac129fb7e324c3a,0x11dc9c253fc812cf03,0x3ac62dc831358e04b7,0x86cf16c82714c833d,0x1d035b0c05f002f8e,0x96e61ac4d62b37406,0xb00c000601919251e4,0xdd4272dd027080300e,0x2619cdc119a7c23812,0xf9c76de7ea3b2dd804,0xac673e522ddc04219c,0xa66229c244349116e8,0xb781147e8fc5b11188,0x8e3bad46efb147e8fc,0x86627fc27646c6920d,0x4862cf06598b7a05bc,0xafca3b6abf48ef2c53,0xb0d57e49d22bf18efa,0xfa3b2df465396f80b7,0x7ee5b1e7c227ca7081,0xcb16fe325bf0381fbf,0xb9ea708affa548c796,0x4f49125b9efdf39295,0x953e9e4f6d3cb741dd,0xc27f69e5be02dec276,0xd3129c265c00eeff9,0x47c6c4fe04887bff5a,0x793c9f4f2b69e5c086,0xff295b92e4a4f2784a,0x62e08269955fa74fdd,0xda56d3fde7d98a5c18,0x89fba9f49104030413,0x8fef598c27dc8a9f0,0xb78c47f3d4f4f844e9,0xea325b88081d1f47fa,0xe86e4b7719cc62dc96,0xf66c97080207eade5b,0xed5bdb927e5ab7f51,0xc97b92b724fe84807d,0x6feb0698125c288846,0x588a6c125c30895290,0x6496eb21bb2e1c24b6,0xa9f409405130d34353,0xaf21a98a6e1a9881e1,0xe3bac4612d81281a98,0x91dc4898a020c7a8d9,0x8e3b89144227d769a6,0xefa04a0662e2417101,0x65c682e3017160b8a0,0xd971c1d8128009409a,0x8a6f0c501863d06c71,0xd81280094091d967a1,0x105c802e3c04025075,0xa606268c71d97240b9,0x184250a70284100cc1,0x7657f038c798f206b0,0x56b1e036b0467d634c,0xee2e4c1c0a6d6eb3e,0x8b950cd57dac7025ca,0x5eb172e0b961d67711,0x45c08c01841758b980,0x7c5b30af8a7215f104,0x3981abc62fc5ff0235,0x400c2123167c1631e4,0x340b990100611d6018,0xc25ec7025ce02e6c17,0xc53a12f10480497869,0xe7c4be5e5cf02e744b,0x72f16d04be5e29b02,0x1c77570c05000280e0,0x2e80331408198f11b3,0x700c5d102e84331e03,0xe71db49ed1d967e18a,0x5d186b0427f5d93c9,0xba705d302e9413cba4,0xd93c9e45d28e93faec,0x21a52ea015bf7b4af1,0x34a31d8ce7dacd2975,0xb3069e3ef638efbcf9,0x3fbc5b51d2f3fcfb5d,0xe7ce3bab466fcdfefe,0x968018a710c56e979f,0x8ef9fe7ca3b6f3e51d,0x8eeb21a4765d500850,0xb104c04b61a80b6cdf,0x6f7e1db16d85b14ec5,0xc53906281431da308d,0xec14600a3008ecb410,0xbad05d602eac028c3a,0x44b8f118d5ed8975c0,0x3398c7392e6417262e,0xec1e5b2c5d80c975e,0xc3feabf09929cc140c,0x52e725d202e8c65a5e,0x7e5d5887f0fda4ff72,0x1cabf57ed87ed57fd8,0xdc917408b0afc6473,0x29e109b92ec43408b,0xe9f4f2e68753e21172,0xcbb2044c5a102e2793,0x7ca9e4f27969e4f6d3,0xfa7975837ff7fc22be,0xb4f693e9f4f693e9e4,0x72d22ec4755b49e109,0x3c9e4c45d98084715e,0x218af396d3e139fe91,0xe6c753e908b9114f84,0xe5a182ee7f9fa7e9f2,0x10115b53d3e5d286d3,0x4ff3f8f2eb4018200c,0x62be7f9fa7e9f6f3f,0x223ed92ed404891768,0xedc91356f188f8c5bd,0x1e44b9211883e31ead,0x3ac798c7392e701728,0x9c174c0264a7405038,0xbdaeffb92ea817392e,0x47c64731c975c16f5,0x2286725da0ce7a045,0x98a0b0c740d9a37846,0x8c765a802d101150e0,0xdb098378c7698c7637,0xdc0884638ecbb70445,0x4441609693306a6125,0xf532ee84453e092ee4,0xe3baa86ecbbb0efa37,0x83837f583540d1bd98,0xdb868de29f868de20b,0xaa46efa37efa368de2,0x10098a0c0c738d9e3b,0x532ef024765a888915,0xbbd0c71dc48a231db,0x82f00177e1a37b177c,0xdf463781280bc205e0,0xe61b1c765e20765e18,0x50c544829f03141a18,0x1280bc5091d96a40b4,0x5e402f1c178c063b68,0x60d4c3144638ecbc90,0x540c21285401420c06,0x5a982d182c63947703,0xa0a0d638469199f88c,0x534fac04680234758,0xd63812f2c7717940e,0x2f342c62f3033410e,0xd1d62f40179e3ac5e7,0x36075febfeb011a008,0x10e02a0804380832,0xc6104386f8304380b7,0x50168e1631c83881a9,0x319a03082f442462d,0x25ea82f5017a60bd2,0xa011db306aa008c0c7,0xd60046015080118041,0xbd800460023017ae0b,0x5b90046002300a7c0,0x7530dd811837b18118,0x433141c198e31b31c7,0xc5ed82f68331c232f6,0x5aa82d20315140a7d0,0x2797b81dbb2f702c76,0xbdf05ef02f742476d,0xe31d765f102f8417c0,0xf27917c008bdf1afcb,0xc83b7fe20b0c7bc764,0x3cbe705f30662f9417,0x9febb2f703b6628286,0x5f97d20b1e45f40e7f,0x1d76cc1ab0bff638ef,0xc5ffe3d8bc50ecbbc,0x7ffbd0effc5ba18f15,0x21b58bd1071dd4a377,0x90c545829f8363d98e,0x8ecbdc051d96ac0b4,0x17d631e5f5038ef9f,0x691d97da0bec18f2fa,0x660d5c01201ba3baa8,0x2a2002400836023b,0x2406f2302400b76009,0x2a043141e18dc18460,0x11d96ae0b4a0c5478,0xbef05f706828c0bea,0x43580410202fc417e0,0x3bd19c978c225db06c,0x841c18f222fc84488,0xc0880860d215180a8a,0x33d022c5483022c010,0xd017e61b392f481794,0xe0317ee0bf605fa82f,0x9b63c793c4325fc82f,0xa08164a1018fdccda1,0x1fc3fe81160b4b1922,0x4655fabf87f0ff5fe6,0xabf2fac63f25ef02f7,0xfe865a45f700804586,0x48bfb047008b004502,0xe383847008b05fd0cb,0x7207c5e98ea78cf845,0x84c45a606937b33e,0xf40a797be29fd565fe,0x4565ff022ff41349e5,0x604501845fd822fbc0,0x6fc5]) (by decide+kernel)
def stopd8_12:=stops 40 [0xc7ac7f0420bb04e8bb,0x7f1231fc5dc7f2071f,0x2ec4702fc7702fc824,0x2ecb3a2ed5162ec716,0x7e18e3f8e0c72fcb08,0x81f4c0e2f4c0fe6071,0xd1ca0bd503f8e505f9,0xfc73a2dc70d397ea07,0xbd50e2fc7082bc7082,0xbf1e51fd50e2dd50e2,0xfaafc5f87d8fea83ec,0xd504c976a8264bffc3,0xa9d15ea861cbb0991e,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1997 3071 [0x6045822ce44cd2ab42,0xb4bea7f21392ce1345,0xacb41b49bd240fb1fc,0x8adbcfe3e9f425e3fa,0x42428ca457508444b0,0xaded5c5c79ced9ac7a,0xa4b7ade8fa3faff2b7,0x40a0e0114008b199e5,0x4f4b8cf2db10d6410,0x42a40151c1083c041d,0x8022810c980885bc04,0x65896ecbcf408a0390,0xd47260f1a1e3631ff4,0x81703c930632cbe837,0x2cd179485a52f3d022,0x33c952c201141a8f99,0xd208cb008a0499b4b,0xa941a452189f5835b,0x94d4118e10cf96da1,0xd70758e3be9044e23b,0x8420031835b0c5d60,0xcd2e811c8804210a96,0x8108f7dac56b6243b8,0xac4d63818914423dfc,0x9808421011835d031a,0x15ad5d811c8c04210a,0x33483f0257b31c015c,0x2638189144200ae2a,0x3410846042201221af,0x854a1122ac622a7015,0x8f181b1c7639207630,0x62a38b33e837d46d8b,0x90447fbf1dc489b3b3,0x8ec623e58f5dc7a516,0xb52914a3221af8267,0x9c7639287610854f03,0x244cd2e343e959aad2,0x1e5690c28457fdf8ee,0x421755842b48a538ec,0x894491fce408b0d894,0x24de6cb573cd23d56d,0x21095fb72315b724b3,0x1eab6c4a2404506c4a,0xc26ab6e4bb966ee09,0x45809f15ff5594c977,0x84621b002081877ee0,0x842409c8ab1220ef,0x3930036004215440aa,0x9f3e7ce3de8cf40d80,0x2e0f1d1e3c34f1a0f3,0x69740d81922cc0234f,0x9e5a5523806c047eb9,0x2c89e45309e700d803,0x2e8f87fe053e175598,0xf1845984575085519d,0x955a11d2f9f22f8ad1,0x115cce7da2b57e4556,0xba84249ae601f27d84,0x9ac7a42430c9c47d22,0xf3cb4b3e463ce7ad87,0x81142e23e700d50afe,0x212820d841040e3a8f,0x4042154c0aa4084260,0x31ffc740d503938035,0xc1638307328f271e50,0xb9b4af3cf40d51922c,0x65110828672700d504,0x810a3b1ed5e108a443,0x10a0244a5095797b1e,0xf0cb52e72d5b11ca40,0xad0214462528c894b8,0x6886cc1358b25a56c4,0x7c7b57f49a3d47ed1,0x33a0e55e70085032af,0xabc57e012af2d5f578,0x621c255e395002140c,0x889144b340f271943c,0xb6c5b171887897a042,0xe010a224410085064,0x14a99d1621b3888416,0x4f8e56083650551564,0x465ee96a5ab4b98c72,0x49fca7c362479185c8,0xb57f58e639f25afb2f,0xf49fa95973694f96f0,0x922c97b82140711c52,0xf1f841828213f527eb,0x45e9bc7f8fc3681d8f,0x3661d8ff1fd6a85541,0x49f1cb013fdac7f8fc,0x528f4c3bb2f8ed03df,0x8f8216711ce43f307c,0x7d2b1f28a3ef2c7cf3,0xf7756f7ecb51fb29c2,0xc861a7597e5f6e97e5,0xbf14bd3ba42fdf7412,0x749f5cfb8ad3a0ca5b,0xd51e0318e2e2e026c7,0xb2e3f294245e13f57b,0xc246b1a9455a030a48,0x6b997da5e93e396827,0xb6e63979ac731ae461,0x4a0328225f4a13eea8,0x2d421733194a709fa9,0x27ea4fe5511b383c9c,0x63f2e3f97e5f0e1c1c,0xc5bd18feb8fea51554,0x9f1cb813f8fc64d18f,0x5facbf9ca610e5f2f4,0xb97db972fcf2c951d6,0xa5a0c65f7865e93ec8,0xc0fde1e1c3e93f3996,0xa9104140e13f527eaa,0xf0c89f27cf9798c5b9,0x4648b3d280e2007119,0x7cb10da44420d1d019,0x6503978156c14a8cb0,0x29e2ca7cb697318e40,0xda61e7a5cf465cf87d,0x8b2b77f6e80ca32ad0,0x4b52f406515695a974,0x1d6bbd46ab341f6b1,0x40c20d626b0100008,0x5803e518c1b50607da,0x83e327007c5be0515,0x5eb67e3d2877023980,0xb97902798dacd40dac,0x18d4e04f32d4200ca1,0xa527c9f48597318e6b,0x465601b583cb4ba18c,0x2a82ca0f94a123d019,0x7310032809115700c,0x5e4615b3dfda5e80ca,0xca2bd284fbb92db9ae,0xfb74065070b5294e00,0xcada28f501846a83e0,0xbf840da0366b86cbb0,0x8b7e0a2ab807caddff,0x7320032807c64f00f,0xeff64b62b77f6e80ca,0x3ccb5080328765f7f6,0x953091cc4207380328,0x64bca72ce47bf7099e,0x4a5eabfe97451e5b2c,0x5a9c26e7bf7ce4a56e,0x610b9cc63959f09378,0x509148acab1584c9c5,0x17123d031c1104cd73,0xba88f2d9e733325e53,0xee6e16532b30db11e4,0x8696a45e818e1a4f8b,0xc701335cd4247a063,0x4420e1d031c14b32b4,0x63828ab03a54910dac,0xb9cc639e818e073300,0x89f7e818e1a5d4c650,0x665ccc9965e2ec2585,0xff1914183ea587c52b,0x32e6252d3c9e5a9154,0xa5984592722c059154,0x28aea4526955f9448a,0x602083c4c579cb6645,0x1d238524e9c388041b,0xc7691d03f80e6800fe,0x3f8548aab0a3d384e9,0xa509f7aa722ce70bd0,0x93e11c03f86e630b9f,0xc4cb325a62fb398c72,0xbb3b8ac267aaead229,0x1b6869374aa2ba9548,0xb4207b48ad2ecbd9a4,0xda8442126c4c2eab7b,0x12aa21d10002a5f2f1,0xf39c72f3f074ad5cde,0xad5cde30ba02801852,0x1f1789e4fa7cc2082e,0x1542309ac0ba053afd,0xcea406982262609ace,0xf031aac4d628aead2a,0x4210aba08427011836,0x6b15ac0680d811cd40,0x5a411b571cc095ecd2,0xc08e64440beb502ee0,0xc5ea987d4f2793ca51,0xc5613aa21a4aeab619,0xa556976752f64552a9,0x6e6956ba41b68e18ae,0xde1591979bda7c9fb,0xee915fcc4018018c70,0x3701dc1088a3805d06,0xa010855e042140086c,0x31df7d02e80e6c00b,0xd26f54e3aa47ae0f88,0xef1fb4107d02e8351e,0xef54bf645d0b2f87ec,0x1740732cc8af32a5f4,0x3c9f4fa7d7a9f308e0,0x49f4f27b69ed991371,0x13e9e4f09bfed27913,0xbce5a444beab693d61,0xf10083abd4f69f0862,0xd3faadb3084c33aa81,0x916115b49e5089f4fa,0x76cc1b8826f8aea308,0x370ec210abe084290d,0xc89a5b1b6be3638ec7,0x3322305f429c4768c8,0xeab7644f22c84f38ec,0x6633aa91f100a0a7c2,0x47c61122c22b7cc216,0xda0a7c22793fa17e2b,0xd15f4a715f4bc9d38e,0x48aca]) (by decide+kernel)
def stopd8_13:=stops 25 [0xc5ec7f5420b75420bf,0xf5d17e19a3f866ba2f,0xd17e792e8bb17d1fc5,0x7e20a3d882ba2ec415,0x7e21d16e21d15e21d1,0x1123f844882fc406c9,0xf81ffc082fc406a97e,0xfb07fd820bf101165f,0x107882fc409c97]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1198 2410 [0x3c9e4fa798ea3babd2,0x273072c83585d56d2d,0x8a398e4c6e0446348e,0xb822a3e512231d0164,0x3b0ee091eab2a45662,0x64f2783c88c5701326,0xde1a453a31c84f85d5,0x906e61a4dd279f1598,0x3424da456977ef66,0x3c22a42084c11403,0x5f7fdefe0c21464303,0xde5e8180025139c28b,0xc2e9bf18452e087,0x18ee3d913379611c03,0xb315014a63c831e011,0xf274f4ff5594ab0862,0x741dc10a0a22bc57d2,0xb220dcc71118f42a83,0x88c0ad0108560045e9,0x9e38a5efb69740ad11,0x8056847a3da5dc5293,0x177e295b93f69f37b0,0x2b415fdd26e29589cf,0xfe0bb3052e0c7b29c0,0x8a80bd3b98383d9117,0x4700ad063e031ec111,0x81069379a4056819,0x3eb0822b6959888c7d,0xa71594a715f4bc9d3d,0x60dd40c631f8313588,0x818c0610842b082284,0xe4095ecd26b15ad77d,0x222f58c1d1702d2662,0xa1a463b868470263f8,0xf0922b08577cf9118f,0x8ac273e715f4bde7db,0xbf7b118f0021245659,0x4fac208ada509cff49,0x9fed3e9d3d3f4fa74f,0xe43c22ac57d28c5613,0xf0922b085ef3ecd231,0xbe94e2be9793a7a7db,0xaed9837604c91596a2,0xc77178dd8421588115,0x88ecb5c044c56a45b1,0x8238ecc800445e853,0x8fe08c7b0108c5d064,0x8ada53200649a8f911,0xfa74f4f99043babd20,0x27407156175594a454,0x80b98e4b5d0445280e,0x530781272230081176,0x85319019060a558afa,0x83218190a088c8405f,0xa7322819120c880643,0x42a3a08c869191613,0x1d29274e1c4820ddc1,0x9dfa1f41191178c119,0x3cfbf41191d2b8234e,0x463e03846338323011,0xeab294264c8d1dd9f8,0xd8b4a62b49ae31cec2,0x33922099323c64c8e0,0x7d118f41fd04140976,0xe48264c91193240644,0xe4a1f110bec5a08286,0xf41e23e88c7a46420e,0xd8904899262264908,0x10dec4421819cb4088,0x64740881d8f49a0f19,0x406c456602b1819108,0xb12880432e318b4604,0x8b241e23e889190a3,0x1eeded16886f81264a,0x1100603cb1e9741ed,0x1e0b48380f086824e,0x880301ff18c8847701,0x9061e310e101f160c0,0x11228943609d2140b5,0x6260188c43c43f4088,0x2201147a0440307c3,0x4c81dc024406319ca4,0xe0262c672519028c40,0xb393258192a0247a07,0x8c8b40fc0dc8e7dcb5,0x4064c8603325108845,0x3258192a326490aa32,0x64b803b8192e1097d9,0x581dc64c8f7ecc980c,0x608c9a1d024c18aa0c,0x988ac62b3810b0106f,0x789d3104b9e5f67204,0x7c1c4e8822e2e6316e,0x10740931922c80f800,0x57190e38c580610030,0xe9b2a0df0717193602,0xc0930128564142150,0xf684b018c774093115,0x13aa09d4138be5847d,0x9821dcb270de294477,0x55b02e65846dc9fb4f,0x5e2e2e02d4717808e0,0xecb841ecb6e0700930,0xb98423df7180a0bb51,0x6ce5201263b8c551d3,0x498c99382310783db1,0xc64c9d19ca3e8fb720,0x80318925e7259202c8,0x425f0c8993c0063190,0x30dcf04c99400c9f19,0x8e32200ccf70c8b406,0x498324c7bff7e648,0xe3264b866c81260c97,0x180be005f063280193,0xc0c56062c831d418ec,0x85a08ca10410c0e81d,0x8c5b903b8452315a00,0xa2204ecb96599440b9,0x81dc3245901f000f80,0x11027583f2e69700be,0xc0c590611030186725,0x46189ac6468322418e,0xdf8aca3df885616319,0x28187dfe363f7fd58f,0x358bd601e400f23a06,0xe091a61750206a06b1,0xa83158758c231118b5,0x62d47d201dc0c82063,0x4ca51932904620f07b,0x392e9c174c1b932986,0xbd6f77eefdab796fa3,0xa8fb64c98012265385,0x2fb16adedcd3f2d5bf,0x48e4c8a01239288c3e,0xa8ff56f6a3ed932640,0x7318ac0fd5bdb9a7e5,0xe122516e4a240f4b8e,0x64c8b0d8f731ead]) (by decide+kernel)
def stop_d_8:=(((stopd8_0 ++ (stopd8_1 ++ stopd8_2)) ++ ((stopd8_3 ++ stopd8_4) ++ (stopd8_5 ++ stopd8_6))) ++ ((stopd8_7 ++ (stopd8_8 ++ stopd8_9)) ++ ((stopd8_10 ++ stopd8_11) ++ (stopd8_12 ++ stopd8_13))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append stopl8_0 (LevelN_append stopl8_1 stopl8_2)) (LevelN_append (LevelN_append stopl8_3 stopl8_4) (LevelN_append stopl8_5 stopl8_6))) (LevelN_append (LevelN_append stopl8_7 (LevelN_append stopl8_8 stopl8_9)) (LevelN_append (LevelN_append stopl8_10 stopl8_11) (LevelN_append stopl8_12 stopl8_13))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:545=stop_d_8.length:=by decide+kernel
def stop_d_9:=stops 28 [0xf583fdc1fc60ff087f,0x7f002f9a1fdf0fe287,0xfe107f3c3f8528ff68,0xfe487f783f9c1fc30,0x10fec87f683f901fe2,0xc70fe587be03f821ec,0x207f743faa1f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nl:=545) (nx:=stop_x_8) (stoph 1906 436 [0xecedba9bb6e9dfa9df,0x32475ced5ced5ced5c,0xd9c237c3bf99f4ef9c,0x9d59364c2073b676ce,0x77ce1ae3cf9fa1aa6c,0xceeebd4ddd7a77cd16,0x9c49479f3e7cf9f3e7,0x3bf54947d0efac2cef,0xd73e7cf9f3e74d3a84,0xea9d53ce9d53af5341,0xbb77d4ce27c3cf9fb6,0xbb4d376ec226edda69,0xf96ddbb4d376ed34dd,0x69a691dd5aad56ab74,0x7ea77ce3bcf9c227d7,0x9bb2e7645973cd2ca7,0xa1d7396b9cad4ddd7a,0xd3abc3bf79bc3be712,0xa65ea643cf9cb9cb54,0x397397b6ea9d53ce5a,0xcba9df3859df389d8f,0x775ea6eeb9e6175cf9,0x3be717a1e7cf9f3b53,0x877eabd0da1df585a4,0xac28eb9f3e7ce9a750,0xcfdb754ea9e74ea9d7,0x30753bf5238c88f3e7,0x5765d4dde72de5e722,0xb50da9d493179ca217,0xa69d4e1df9cee1df38,0x754ebd5c87522cf9f3,0x791d48abdb754c8b3a,0x19672806477cc16471,0x9a7aff5fd537659c82,0x3cef0b2cf6cb2abbce,0x77dd619c3be71a61b5,0xefd5a61943be90b18,0xb5e3a9167cf9d34ea1,0x55edbaa6459d3aa75e,0x75b756b42338db0ea4,0x4efdbadbadbadba84b,0x5843bf44b4877c9f1f,0x4f3e7cf9f3a69d532a,0x4daeeb9f3a754f3a75,0x38c226598d364d3abb,0x76d4969c52d3ca5a64,0xa8477aff5f8c7650bb,0x7e91dd5aeead7756bb,0xf48eead56ab559d84d,0x8ef3e709affaef5feb,0xaeea11df75fd5db536,0xdcd1847756bbab5dd5,0xc981844cc41a6d508e,0x76edba2d3ac5a7d8b4,0x56ab55b5febf48ed29,0x8e3bcf9c26bf88eead,0xf687c3f3c3e1e7d0d,0x8795a511ca23663347,0x80e1f0cb87df2cbfcb,0xed9f31d5bae80d716e,0x5ced058ea576dd9486,0xb36ae7eb1c76075ced,0x15a5e1840d5aad3996,0x2d4bd0d65f1b4be3ab,0x8eee800d0119c78475,0x7bbeef32077737066e,0xf77cf7723c7772c877,0x2eefc8bbbddcef1d6e,0xcbeca03825ca03bbd6,0x79ceb3bcce9777ddea,0xf3e7ce19c4231cf3e,0xf9ddd6efcf77e7192d,0xcfafeb77ddeeeb77dd,0xd1962fb338eb77d6ef,0x3e7ecda3cf9f3952e1,0x4ee3acec3acea3cf9f,0x68de16d9fbae9a0d9e,0x9cb505bb6ed2a376d0,0x8e46a3ae76ae769e46,0xb1b321834347ae988d,0xeb9803d738c6d4d8e9,0xbcb8d47ae420f5ca01,0xad2d71708b08dd8d47,0xa21b0c8f079db3b573,0x35a8c6d518ead510da,0xd7a5e329c90879f3f4,0xfdd968e1ba2dd979fb,0xae72c463a2595dd7b4,0x23ebd4619c98875ce5,0xe5ebe9fd3f43c7d7a4,0x79323ebcb5194d51f5,0xfde5f662190839887d,0x12e1175cb2e12e9fd3,0xccc3cf9c99650b2a5c,0xd3fad3fce5cf4fea5e,0x8e4e23ce5ce5ecda3a,0x366bdafced7b5eaf0d,0xc41b326034c46d7aac,0xb5e728daf4246d620e,0x838ec6d795236bcc51,0x28ddb4743ab763b192,0xf9d796d9f416cedbb6,0x6d60b08c72421ce23c,0x30813cd339cdab9cb9,0x678dacf1d5ace1b59c,0x92ca339258f3e7e86b,0x46064cfb3e978c93f1,0x32538649954611e832,0xf9203ed0232907408d,0x780bc25ef2c821b3ec,0xc9f38ce73405b32da1,0xebda10619cfc31ceb9,0xde767ea459f3b3f567,0x7f567d9f764cfb3f9d,0xcac9655ce455ed203d,0xca172f8cbb4b0f3b72,0x5191ca6075a5c7508a,0x94c83505b549324c98,0xb5c83b907aff5fd59d,0x9ec9659f392032abba,0xc98e4da3a90688b2cf,0x93b195dc3bb86ccb10,0x368cc61cda30848b8c,0x8baa5b1023208611bb,0x11840d73a22c9996d0,0xe86b790c8aad788daf,0x4af5f475393a0ea455,0xefbbad5c3545ab2f3f,0x79fa975cf5cbabbaf5,0x34339580e811bf2e01,0x32bd721ae632bd991b,0x32bd4c195ef7defac8,0x95e770caf428657a50,0xdf3107dac066b8eb01,0xcc5924328c65b0defb,0x96c8b665bf2e0174cb,0xeaf7ebdac07f9902c8,0xae4757bf9defe7cef7,0x997e1a6c72bd1e7cfd,0x75febf18eeaed376ed,0xb67d8d345c654d4699,0xbf18eead528ece41db,0xb116562806508db5fe,0xeead769a477f9b412d,0xd7e71debfd7eb1dd5a,0xda9b47752d4a11debf,0xbb4c23bab5dd5aeeae,0x26c48d3638eead7756,0x69a4234d3f1a6b20c2,0xa81b1c76770eddb414,0xb6925b692f516c538c,0x4d7fd77aff5fac765c,0xbb6663069b1c779f38,0xf08eeaeeaecefbb4dd,0x9869a8834d691bbeeb,0x528ecf31dbb6850d34,0xd8a91b3beebf08eead,0x9d2cf16d3cba05b702,0xb49710da9d5aeeab1d,0x5fbb77aff5fb5dd5db,0x779f39476dd7ed7613,0x6f7637b2c31bdc019c,0x8dea78c6f5d06eeb9c,0xc3ba8637a2a31bd311,0x4199e3779ddf6ea19f,0x64bb45e82fd96490cb,0xabbedd834e5a82dd97,0x75cf9c25dc36ebfabb,0xbab5dd49a9b5d9cbcc,0xad7756bbbd86d7756b,0x11844da61931c76d4e,0x38ed0b1bb084ae0c98,0x459642c98861b17e36,0xdd48aa135fcc76c4b6,0x6e90fb6efa1ccd7e71,0xd357469b0434da71a,0x941a183b76d241a6a0,0x590e327c6600cdc1f6,0x3f6941b22e41794bea,0xb543abdd519ca6079f,0x6065abd5fabf688757,0xb0e32d5f57e7abeaf6,0x757a8a32ac23588757,0xedf2344477c8eaf4a4,0x3b8653d86afd5fa083,0x33346529465cf9f3e7,0x716410c94194ac1998,0xabf765ee0237e5d52f,0xc0b57e557eafddd55f,0x9abf205abf325a52ca,0xc0879f021d4bdc087d,0x679a66b996b9ce60a3,0x6c864dd0c9e519cc20,0xa8c25bc64ca8c89e4f,0x6900f021a64c30c932,0x46828c9e4f44c7dc08,0x222464d8cb319a633c,0x79cc21919c32cf18b2,0x7964f74593e117dc18,0x4fceeea60b2791232d,0x70a1ebfa93c9eec89e,0x1118e75ce539d6779f,0x34659e2632ee1a30cf,0x719549324c9b2193cc,0x7f5e7dd9672e0659d0,0x34596aef3f3fcfebfd,0x8ce6383c58779963a3,0x973fcfb8c3273864fc,0x834cc78e0c21306322,0x195181f3fcfa4c3ee3,0xec96444e0ca630ce6,0xc8b7c596497cf97b8e,0x8d165ee3834e5f3e44,0x3da21d4e63e3ae7bcc,0xb9ce61d739bc3ae7e8,0x20cb9660b775ea3eee,0x339940f2b1a62d3979,0xe8fba6307bb6307c0c,0xd90183db61b6e307a3,0xc1ead0c1ebb0c1ec78,0x8fa663ee5035007940,0x9e433cc6890d251a3e,0x97195232ec65e0cd31,0xa3f7cbee503cc5fe2c,0xb82d1f7e5cb2d1fac5,0xb4c5a72fb940da168f,0xe6503bcf33dccb9660,0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide+kernel)
def stop_x_9:=toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:28=stop_d_9.length:=rfl
def stop_d_10:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=28) (nx:=stop_x_9) (stoph 45 436 [0x4efebfd7f53bf53bf5,0x8cefd4efd4efd4efd,0xe7cfaff5fd7a710ea7,0xf5fd75fd7a760eb9f3,0xe7cfd3c875d7f5d7f9,0x70f61]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18031155800863604770
def wit : Circuit := ⟨[⟨.or,[4,1]⟩,⟨.and,[4,2]⟩,⟨.and,[0,5]⟩,⟨.and,[7,3]⟩,⟨.or,[3,1]⟩,⟨.and,[8,6]⟩,⟨.not,[7]⟩,⟨.and,[12,11]⟩,⟨.not,[10]⟩,⟨.or,[14,9]⟩,⟨.or,[6,0]⟩,⟨.and,[15,16]⟩,⟨.or,[17,13]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 35) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130306__k13

theorem PEqualNP.Outside.V_meta_130306__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18031155800863604770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18031155800863604770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130306__k13.upper, PEqualNP.Outside.V_meta_130306__k13.lower⟩
