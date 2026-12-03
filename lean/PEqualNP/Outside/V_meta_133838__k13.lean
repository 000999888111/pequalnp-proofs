import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133838__k13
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
def g_bank:=gB [0xcc00cc00cc00cc00aa00aa00aa00aa0088888888888888885050000050500000fcfcccccfcfcccccff00ff000000000000000000ff00ff00f0f00000f0f00000,0xaa00aa00aa00aadcdcccccdcdcccccaf00ff00af00ff003333333300000000f0000000f00000002222222222222222ffffffffaaaaaaaa0f00ff000f00ff00,0xcc00cc00cc00ccff00ff00f0000000fc00cc00fc00cc0022aa22aa22aa22aa3300330033003300a8a88888a8a888885454444454544444afaaffaaafaaffaa,0x3030000030300000cc00cc00ff00ff00fffffffff0f00000ff00ff00aa00aa00a0a00000a0a000000f00ff00ff00ff0000000000f0f00000ffaaffaaaaaaaaaa,0xfafaaaaafafaaaaa3333333322222222fff0ff00f0f0000055005500550055005555555500000000a0aa00aaa0aa00aaccccccccffccffccaaaaaaaaffaaffaa,0x7070000070700000ffffffffccccccccffccffccccccccccf0f00000000000004444444444444444f8f88888f8f88888f0f0000000f000000f0fffff00000000,0xc0ccccc0c0cccccdc00cc00dc00cc00f0f00000a0a00000eeeeeeeeeeeeeeeeff00ff00cc00cc00aa00aa00ff00ff008c8ccccc8c8ccccc7700770077007700,0xfcfcccccccccccccfcfccccc00fc00cc0f00ff005f00ff00ffaaffaaffaaffaa33223322222222225555555550500000ff88ff88888888880a0aaaaa0a0aaaaa,0xcccccccc00000000ab00bb00ab00bb00f3f33333f0f0000088888888ff88ff88ffccffccffccffccfcfcccccf0f000008c88cc888c88cc88aa22aa22aa22aa22,0xfa00aa00fa00aa00f0fc00ccf0fc00ccffffffffa0aa00aafaf0aa00faf0aa00ccccccccfcfccccc54fc44cc54fc44ccdd00dd00dd00dd0000000000aaaaaaaa,0xf00000f0f000003333333330300000afafffffaaaaaaaa50f0000050f00000f3003300f00000000f000f000f000f00f000f000f000f000cf00ff00cf00ff00,0xdc50cc00dc50cc00faaaaaaafaaaaaaa7070707070707070aaaaaaaa0000000000aa00aaaaaaaaaaddddddddcccccccc5555555544444444ffffffffa8a88888,0x8f00ff008f00ff00ffffaaaaffffaaaac0c0c0c0c0c0c0c000f000f000f000f0aa88aa88aa88aa88cccccccc88888888fcccccccfccccccccc88cc8888888888,0x7777777700000000fafaaaaaaaaaaaaadc54cc44dc54cc4455ff55ff50f0000055ff55ff00000000ff00ff00880088002300330023003300fcfccccca8a88888,0xfcf0cc00fcf0cc00cc00cc00dd00dd000f0affaa0f0affaacc88cc88cc88cc88ff44ff4444444444bb00bb00bb00bb0022222222ff22ff22f3f3333300000000,0xaaaaaaaa00aa00aac0c00000c0c0000000000000cccccccc33223322332233227777000077770000ffffffffa0a0000088aa88aa88aa88aaf0f00000fff0ff00,0x50fa00aa50fa00aa33bb33bb00aa00aadcfcccccdcfcccccfc00cc00cc00cc008f88ff888f88ff8888008800ff00ff00ddccddccddccddccee00ee00ee00ee00,0xaa00aa00af00ff0000fc00cc00fc00cc00dc00cc00dc00ccff50ff00ff50ff00ff00ff00a000000050dc00cc50dc00ccff33ff33aa22aa2233ff33ff22aa22aa,0xff55ff5500000000ffffffff00aa00aa00000000ffaaffaab0b00000b0b00000f2f22222f2f222220300330003003300ffffffff88888888fcfcccccf0fc00cc,0x5054004450540044ff33ff3300000000ffccffcc00000000cfccffcccfccffcc30f0000030f000003232222232322222f0f00000505000005000000050000000,0xfff0fff0fff0fff0ffffffffff00ff0000ff00ff00000000fff0ff00fff0ff000c0cccccff0cffccffa0ff00a0a0000088888888aaaaaaaa30300000f0f00000,0xcccc0000ccccffffccccffffcccc0000aaaa0000aaaaff005500ff005500ffff2222ffff2222a0a0a0a0a0a0a0a00a0a0a0a0a0a0a0a2a2a2a2a2a2a2a2a,0x23aa33aa23aa33aa72fa22aa72fa22aa0070000070700000dc50cc00ff50ff0077007700700000000000f0f00000f0f0cccc0000cccc00000000ff000000ff00,0xfcf0cc00cc00cc0030fc00cc30fc00ccaa00aa00f00000000f00ff0000000000fca8cc88fca8cc88a0aa00aa00aa00aa77777777707000007272222272722222,0xc0ccccc0f0cffcc0f00ff00f0000000f0ff00ffa0aa00aa0c00cc00ff00ff005400440054004400efccffccefccffcc0f00ff00cc00cc00fcfcccccccfccccc,0xbb33bb33aa00aa0055ff55ff44cc44ccff55ff55aa00aa0055ff55ff00aa00aa55aa55aa55aa55aaf8008800f8008800dddddddd888888886666666666666666,0xffccffcceecceeccff33ff33ff22ff22ffccffccaa88aa8855555555aaaaaaaaff55ff55cc44cc44cc88cc88ffaaffaaff00ff000f00ff00faf0aa00aa00aa00,0xfc00cc00f0000000a0a80088a0a80088af8cffccaf8cffccf0000000ff00ff0055dd55dd00cc00ccdd55dd55cc00cc00dd00dd00cc00cc003300330022002200,0xff50ff0050500000fff0ff00000000007373333300000000afa0ff00afa0ff005a5aaaaa5a5aaaaaeeaaeeaaffaaffaabb00bb00aa00aa00aa00aa00bb00bb00,0xffffffffaa00aa00eecceecceecceecc22002200220022001100110011001100222222223322332255445544444444442322332223223322babaaaaababaaaaa,0xeeaaeeaaeeaaeeaaff00ff0055005500cccccccceeeeeeee55005500ff00ff00eeeeeeeecccccccccceecceecceecceeffaaffaa00000000ffaa0000ffaa0000,0x30303030f0f0f0f022222222aaaaaaaaeeeeeeeeaaaaaaaabbaabbaabbaabbaaffffffff00cc00ccaaeeaaeeaaeeaaee00000000ffccffcc5544554455445544,0x5f5fffff00000000bbbbbbbbaaaaaaaaff00ff0033003300aaaaaaaa22222222aaaaaaaaeeeeeeeeaaaaaaaa8888888833330000ffff000033003300ff00ff00,0xccffccffccccccccaa00aa00aaaaaaaaaaffaaffaaaaaaaacccccccc00cc00cc33333333330033005555555555005500aaaaaaaaaa00aa0000cc00cccccccccc,0xff00aa00ff00aa003333222233332222cccc8888cccc888888cc88cc88cc88cc5050505050505050afaaafaaafaaafaa0ccc0ccc0ccc0cccff22ff22ff22ff22,0xff000f00ff000f003030f0f03030f0f02222aaaa2222aaaacf00cf00cf00cf00ffffaa00ffffaa00dddd0000dddd0000aaa0aaa0aaa0aaa00aaa0aaa0aaa0aaa,0xf00ff0008008800fff0ff00f8f088000700770077007700ff70ff0070700000ff000000ff00000033330000333300003030303030303030aaaa0000aaaa0000,0xfff0ff0050f0000051f3113350f00000f8f88888fff8ff88f0800000808000008f88ff88ff88ff88f800880088008800f8f8888800f8008870f0000000f00000,0xfc00cc54fc44cc0300330057007700fc00cc00a8008800f0fc00cca0ec00ccfcf0cc00eca0cc00fc54cc44cc44cc4454fc44cc44cc44cc54dc44cc54dc44cc,0x55dd55dd50d00000faf2aa22aa22aa2223af33ff22aa22aadd55dd55dc50cc0032fa22aa22aa22aafcf0cc0000f00000dd55dd55d0500000f2fa22aa22aa22aa,0xcfccffcc00cc00cc33333333202200227377337700000000fcf8cc88fcf8cc883333333320200000af23ff33aa22aa2255dd55dd50dc00ccfa32aa22aa22aa22,0xf2222222f2222222f2002200f2002200df00ff00df00ff00ef00ff00ef00ff00fe00ee00fe00ee00f8f8888888888888f8888888f88888885454444450540044,0x30ba00aa30ba00aafc54cc44fc54cc44aa00aa00faf0aa00ba30aa00ba30aa00fa50aa00fa50aa00f5ff55fff0f000004f44ff444f44ff444f00ff004f00ff00,0xf00ff000a00aa00fff0ff00faf0aa00fff0ff00aaa0aa00f3f33333a2a22222fa00aa00f0000000dcccccccdcccccccff55ff55f0500000f0fa00aa00aa00aa,0xff33ff33f0300000f0fc00cc00cc00ccfa32aa22fa32aa2233ff33ff30f0000032fa22aa32fa22aa0f00ff00afaaffaafcfccccc545444440f00ff00af00ff00,0xb3b33333a0a0000030f0000000f000000f00ff00cf00ff00fcccccccf00000005454444450500000dcdccccc50500000a8aa88aaa8aa88aaabaabbaaabaabbaa,0xaf00ff0000000000ff50ff0000000000cd00dd00cd00dd00a0a00000ffa0ff005c5ccccc5c5ccccca0000000ff00ff00f3333333f00000007373333350500000,0xffffffff00fc00cc00000000fc00cc00ff54ff44ff54ff4457577777000000003c3ccccc3c3ccccc50ff00ff50500000005000005050000050ff00ff00000000,0xfa00aa00aa00aa005f55ff5500000000f333333300000000ba00aa00ba00aa00ff0cffcc0c0cccccff00ff000c00cc00fcfcccccfffcffccfcfcccccfc00cc00,0xaa00aa00fa00aa00cc00cc00c0000000aa00aa00a0000000cc00cc00cf00ff000f0ffffff0f00000c0cc00cc00cc00cc0c00cc00cc00cc000a00aa00aa00aa00,0x30300000f03000005550550050500000f050000050500000f0a00000a0a00000cf00ff00cc00cc00af00ff00aa00aa002323333322222222cc00cc00fc00cc00,0xf4f44444f4f44444d0d00000d0d000000202222202022222202000002020000010100000101000000e0eeeee0e0eeeeefefeeeeefefeeeeee0e00000e0e00000,0x50500000f0f00000fafaaaaaf0f00000a0f00000a0f000000500550005005500f5f05500f5f05500f0fa00aaf0fa00aa0a00aa000a00aa00a0000000a0000000,0xc0f00000c0f00000f3f03300f3f0330030000000300000000f0cffcc0f0cffcca0a00000f0f00000f5f55555f0f00000f0f00000fafaaaaa0f0fffff0a0aaaaa,0xfa00aa00fa00aa5f00ff005f00ff00ececccccececccccc0c00000f0f00000f0f0000030300000f0f00000fcfccccc0f0fffff0c0cccccf0f00000c0c00000,0xf3003300f3003300a2a22222a2a22222aeaeeeeeaeaeeeee3f00ff003f00ff002a2aaaaa2a2aaaaaeaeaaaaaeaeaaaaaf5005500f5005500ceceeeeececeeeee,0x33303300333033005550550055505500aaa0aa00aaa0aa000ccccccc0ccccccc0aaaaaaa0aaaaaaaff30ff00ff30ff008a8aaaaa8a8aaaaaffffffff0c0ccccc,0xf0fffff0f00ff00cfcfffffcccccccca0a00000aaaaaaaaaaaaaaaa0a0aaaaaaaaaaaaafafaaaaaaaaaaaaaa0a000000a0aaaaaaaaaaaaa00000000fff0ff00,0xff330000ff33000033330000ff33000030303030f030f030f0ff00fff0f00000]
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
def s0s:=Packed.states g_in2 g_bank 9
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [31]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 3:=lowSearch s0_B s0_l_2 (by decide+kernel)

def s1_T:Nat:=0x2c2c2c2c2c2c2c2c
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[2,3,5],[0,1,4,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[4,8,32]
def s1_QM:List Nat:=[1,2,16,64,0x80]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 31 32 0x421 0x7fff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 9
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

def s2_T:Nat:=0xacacacacacacacac
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[2,3,5,7],[0,1,4,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[4,8,32,0x80]
def s2_QM:List Nat:=[1,2,16,64]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 15 16 0x1111 0xffff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 9
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [63]
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 3:=lowSearch s2_B s2_l_2 (by decide+kernel)

def s3_T:Nat:=0xab80ab80ab80ab8
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[8,16,32,0x80,0x200,0x800]
def s3_QM:List Nat:=[1,2,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 3 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (1,2)))
def s3s:=Packed.states g_in4 g_bank 9
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 2 [0x649590e63b9]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=[]) (s3h 0 6 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
def s3_d_4:=s3s 3 [0xc90a79f21db]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 5 6 [0x1762]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
def s3_d_5:=s3s 1 [0x7f]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 3 6 [50]) s3_cfg s3_l_4 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 6:=lowSearch s3_B s3_l_5 (by decide+kernel)

def s4_T:Nat:=0x2e2e2e2e2e2e2e2e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[1,2,3,5],[0,4,6,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,32]
def s4_QM:List Nat:=[1,16,64,0x80]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 15 16 0x1111 0xffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 9
def s4h:=Packed.hints s4_code
def s4_d_2:=s4s 1 [63]
theorem s4_l_2:LevelN true s4_T 2 s4_d_2:=levelStep_fast (nx:=[]) (s4h 0 3 [0]) s4_cfg (LevelN_nil true s4_T 1) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 3:=lowSearch s4_B s4_l_2 (by decide+kernel)

def s5_T:Nat:=0x2ac82ac82ac82ac8
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_1:SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s5_B s1_B s1_L (by decide+kernel)
theorem s5_s_2:SliceProp true s5_R s5_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s5_B s4_B s4_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s5_s_0
 · exact s5_s_1
 · exact s5_s_2
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000]
def s5_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 3 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (1,2)))
def s5s:=Packed.states g_in4 g_bank 9
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 2 [0x1719996a8b5]
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=[]) (s5h 0 6 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl (by decide+kernel)
def s5_x_3:=toC256 s5_d_3
def s5_d_4:=s5s 3 [0x5c071f32d7]
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nx:=s5_x_3) (s5h 4 6 [98]) s5_cfg s5_l_3 rfl (by decide+kernel)
def s5_x_4:=toC256 s5_d_4
def s5_d_5:=s5s 1 [0x7f]
theorem s5_l_5:LevelN true s5_T 5 s5_d_5:=levelStep_fast (nx:=s5_x_4) (s5h 4 6 [0x863]) s5_cfg s5_l_4 rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 6:=lowSearch s5_B s5_l_5 (by decide+kernel)

def s6_T:Nat:=0x1a1a1a1a1a1a1a1a
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,3,4],[0,2,5,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,8,16]
def s6_QM:List Nat:=[1,4,32,64,0x80]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 31 32 0x421 0x7fff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 9
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [63]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=[]) (s6h 0 4 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 4:=lowSearch s6_B s6_l_3 (by decide+kernel)

def s7_T:Nat:=0x2da02da02da02da
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,3,11)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x33003300330033,3,[0,2],false):=mkSlice (w:=0) s7_B s0_B s0_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s7_B s6_B s6_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s7_B s2_B s2_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x33003300330033,3,[0,2],false),(0x3333333333333333,4,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[1,3,4,6,7,9],[0,2,5,8,10,11,12,13,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,8,16,64,0x80,0x200]
def s7_QM:List Nat:=[1,4,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 3 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s7s:=Packed.states g_in4 g_bank 9
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 2 [0x15359884a2b]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 6 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
def s7_x_3:=toC256 s7_d_3
def s7_d_4:=s7s 3 [0x2a61553e51b]
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nx:=s7_x_3) (s7h 5 6 [0x319]) s7_cfg s7_l_3 rfl (by decide+kernel)
def s7_x_4:=toC256 s7_d_4
def s7_d_5:=s7s 1 [0x7f]
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nx:=s7_x_4) (s7h 4 6 [55]) s7_cfg s7_l_4 rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 6:=lowSearch s7_B s7_l_5 (by decide+kernel)

def s8_T:Nat:=0xbcbcbcbcbcbcbcbc
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s8_B s0_B s0_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[2,3,4,5,7],[0,1,6])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[4,8,16,32,0x80]
def s8_QM:List Nat:=[1,2,64]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 7 8 0x1249 0x7fff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in3 g_bank 9
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [63]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 4 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 4:=lowSearch s8_B s8_l_3 (by decide+kernel)

def s9_T:Nat:=0x2828282828282828
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s9_B s0_B s0_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[3,5],[0,1,2,4,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,32]
def s9_QM:List Nat:=[1,2,4,16,64,0x80]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 63 64 65 0xfff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 9
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [63]
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 4:=lowSearch s9_B s9_l_3 (by decide+kernel)

def s10_T:Nat:=0xace0ace0ace0ace0
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s10_B s0_B s0_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_3:SliceProp true s10_R s10_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s10_B s8_B s8_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
 · exact s10_s_3
def s10_C:=uC [0x60080080004]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[32,64,0x80,0x400,0x800,0x2000,0x8000]
def s10_QM:List Nat:=[1,2,4,8,16,0x100,0x200,0x1000,0x4000]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 4 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s10s:=Packed.states g_in4 g_bank 9
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 2 [0x1129d88db]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 7 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
def s10_x_3:=toC256 s10_d_3
def s10_d_4:=s10s 3 [0xa50519f89dd]
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nx:=s10_x_3) (s10h 1 7 [0]) s10_cfg s10_l_3 rfl (by decide+kernel)
def s10_x_4:=toC256 s10_d_4
def s10_d_5:=s10s 1 [0x7f]
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nx:=s10_x_4) (s10h 3 7 [0xbe]) s10_cfg s10_l_4 rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 6:=lowSearch s10_B s10_l_5 (by decide+kernel)

def s11_T:Nat:=0x1aba1aba1aba1aba
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s11_B s6_B s6_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,8,16,32,0x80,0x200,0x800,0x1000]
def s11_QM:List Nat:=[1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 0xff 0x100 0x101010101010101 0xffffffffffffffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 9
def s11h:=Packed.hints s11_code
def s11_d_4:=s11s 1 [0x7f]
theorem s11_l_4:LevelN true s11_T 4 s11_d_4:=levelStep_fast (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 5:=lowSearch s11_B s11_l_4 (by decide+kernel)

def s12_T:Nat:=0xac00ac00ac00ac0
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s12_B s1_B s1_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[64,0x80,0x200,0x800]
def s12_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 0xfff 0x1000 0x1001001001 0xffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 9
def s12h:=Packed.hints s12_code
def s12_d_4:=s12s 1 [0x7f]
theorem s12_l_4:LevelN true s12_T 4 s12_d_4:=levelStep_fast (nx:=[]) (s12h 0 4 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 5:=lowSearch s12_B s12_l_4 (by decide+kernel)

def s13_T:Nat:=0x3e3e3e3e3e3e3e3e
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s13_B s0_B s0_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[1,2,3,4,5],[0,6,7])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,4,8,16,32]
def s13_QM:List Nat:=[1,64,0x80]
def s13_C16:=toC16 s13_t.cuts
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 7 8 0x1249 0x7fff s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in3 g_bank 9
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [63]
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nx:=[]) (s13h 0 4 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl (by decide+kernel)
theorem s13_L:LowN true s13_R s13_T 4:=lowSearch s13_B s13_l_3 (by decide+kernel)

def s14_T:Nat:=0xefa0efa0efa0efa
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s14_B s13_B s13_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800]
def s14_QM:List Nat:=[1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in4 g_bank 9
def s14h:=Packed.hints s14_code
def s14_d_4:=s14s 1 [0x7f]
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nx:=[]) (s14h 0 4 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 5:=lowSearch s14_B s14_l_4 (by decide+kernel)

def s15_T:Nat:=0x2cc02cc02cc02cc
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s15_B s1_B s1_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[4,8,64,0x80,0x200]
def s15_QM:List Nat:=[1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 0x7ff 0x800 0x100200400801 0x7fffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 9
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 1 [0x7f]
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 5:=lowSearch s15_B s15_l_4 (by decide+kernel)

def s16_T:Nat:=0x6e6e6e6e6e6e6e6e
def s16_R:List Nat:=[0,1,2]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s16_B s0_B s0_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[1,2,3,5,6],[0,4,7])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,4,8,32,64]
def s16_QM:List Nat:=[1,16,0x80]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 7 8 0x1249 0x7fff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in3 g_bank 9
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [63]
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 4:=lowSearch s16_B s16_l_3 (by decide+kernel)

def s17_T:Nat:=0x2ccda8802ccda88
def s17_R:List Nat:=[0,1,2,3,4]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,2,18)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x330000003300,3,[0,2],false):=mkSlice (w:=8) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0x4040404040404040,3,[3,4],false):=mkSlice (w:=6) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_2:SliceProp true s17_R s17_T (0x4444444444444444,4,[2,4,3],false):=mkSlice (w:=2) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_3:SliceProp true s17_R s17_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s17_B s6_B s6_L (by decide+kernel)
theorem s17_s_4:SliceProp true s17_R s17_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s17_B s16_B s16_L (by decide+kernel)
theorem s17_s_5:SliceProp true s17_R s17_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],false):=mkSlice (w:=6) s17_B s13_B s13_L (by decide+kernel)
theorem s17_s_6:SliceProp true s17_R s17_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_7:SliceProp true s17_R s17_T (0x3300330033003300,4,[0,4,2],false):=mkSlice (w:=8) s17_B s6_B s6_L (by decide+kernel)
theorem s17_s_8:SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false):=mkSlice (w:=1) s17_B s11_B s11_L (by decide+kernel)
theorem s17_s_9:SliceProp true s17_R s17_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s17_B s7_B s7_L (by decide+kernel)
theorem s17_s_10:SliceProp true s17_R s17_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s17_B s15_B s15_L (by decide+kernel)
theorem s17_s_11:SliceProp true s17_R s17_T (0x5050505050505050,4,[1,3,4],false):=mkSlice (w:=4) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_12:SliceProp true s17_R s17_T (0xff000000ff00,4,[1,0,2],false):=mkSlice (w:=8) s17_B s8_B s8_L (by decide+kernel)
theorem s17_s_13:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false):=mkSlice (w:=4) s17_B s3_B s3_L (by decide+kernel)
theorem s17_s_14:SliceProp true s17_R s17_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s17_B s12_B s12_L (by decide+kernel)
theorem s17_s_15:SliceProp true s17_R s17_T (0xffff0000ffff,6,[1,3,0,2],false):=mkSlice (w:=0) s17_B s10_B s10_L (by decide+kernel)
theorem s17_s_16:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false):=mkSlice (w:=0) s17_B s5_B s5_L (by decide+kernel)
theorem s17_s_17:SliceProp true s17_R s17_T (0xcccccccccccccccc,5,[0,2,4,3],false):=mkSlice (w:=2) s17_B s14_B s14_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x330000003300,3,[0,2],false),(0x4040404040404040,3,[3,4],false),(0x4444444444444444,4,[2,4,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x3300330033003300,4,[0,4,2],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0x5050505050505050,4,[1,3,4],false),(0xff000000ff00,4,[1,0,2],false),(0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xffff0000ffff,6,[1,3,0,2],false),(0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false),(0xcccccccccccccccc,5,[0,2,4,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact s17_s_10
 · exact s17_s_11
 · exact s17_s_12
 · exact s17_s_13
 · exact s17_s_14
 · exact s17_s_15
 · exact s17_s_16
 · exact s17_s_17
def s17_C:=uC [0x10321e0442088481001e0380680c0160280480800e018028040060080080014]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[3,7,9,11,12,14,15,18,19,22,23,25],[0,1,2,4,5,6,8,10,13,16,17,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[8,0x80,0x200,0x800,0x1000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000]
def s17_QM:List Nat:=[1,2,4,16,32,64,0x100,0x400,0x2000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s17_C16:=toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 20 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65542,6) else (65540,6)) else (65544,5)) else (bif bt v 4 then (12,5) else (9,5))) else (bif bt v 3 then (65541,4) else (65539,4))) else (bif bt v 2 then (bif bt v 3 then (65538,4) else (7,4)) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s17s:=Packed.states g_in5 g_bank 9
def s17h:=Packed.hints s17_code
def s17_d_6:=s17s 13 [0x2b222f1f99a52ade2d11588a42063b334627a51adccd28bd55c7c93080bf]
theorem s17_l_6:LevelN true s17_T 6 s17_d_6:=levelStep_fast (nx:=[]) (s17h 39 23 [0xb453268852d0acc9a23320e0855d0e64d1474]) s17_cfg (LevelN_nil true s17_T 5) rfl (by decide+kernel)
def s17_x_6:=toC256 s17_d_6
def s17_d_7:=s17s 15 [0xb09f94a0a33757c2ba1301c15b066890060ac0a0d0053f]
theorem s17_l_7:LevelN true s17_T 7 s17_d_7:=levelStep_fast (nx:=s17_x_6) (s17h 145 23 [0xb4c18ac48b93fc413fcc43f0e95e2d4b4388c9a28688c073317cb93ec2a4ab22d9780ad52f19704f9909441413197262330699044b1aca1ed071310a231131983b1ac]) s17_cfg s17_l_6 rfl (by decide+kernel)
def s17_x_7:=toC256 s17_d_7
def s17_d_8:=s17s 1 [0xff]
theorem s17_l_8:LevelN true s17_T 8 s17_d_8:=levelStep_fast (nx:=s17_x_7) (s17h 29 23 [0xec623914fc71327d59b92adedef]) s17_cfg s17_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L:LowN true s17_R s17_T 9:=lowSearch s17_B s17_l_8 (by decide+kernel)

def s18_T:Nat:=0x6a6a6a6a6a6a6a6a
def s18_R:List Nat:=[0,1,2]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s18_B s0_B s0_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[1,3,5,6],[0,2,4,7])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,32,64]
def s18_QM:List Nat:=[1,4,16,0x80]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 15 16 0x1111 0xffff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in3 g_bank 9
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [63]
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 4:=lowSearch s18_B s18_l_3 (by decide+kernel)

def s19_T:Nat:=0x1ab01ab01ab01ab0
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0x3333333333333333,4,[2,0,3],false):=mkSlice (w:=0) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s19_B s6_B s6_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0x3333333333333333,4,[2,0,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[4,5,7,9,11,12],[0,1,2,3,6,8,10,13,14,15])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[16,32,0x80,0x200,0x800,0x1000]
def s19_QM:List Nat:=[1,2,4,8,64,0x100,0x400,0x2000,0x4000,0x8000]
def s19_C16:=toC16 s19_t.cuts
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 3 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (0,1))
def s19s:=Packed.states g_in4 g_bank 9
def s19h:=Packed.hints s19_code
def s19_d_5:=s19s 1 [0x7f]
theorem s19_l_5:LevelN true s19_T 5 s19_d_5:=levelStep_fast (nx:=[]) (s19h 3 6 [36]) s19_cfg (LevelN_nil true s19_T 4) rfl (by decide+kernel)
theorem s19_L:LowN true s19_R s19_T 6:=lowSearch s19_B s19_l_5 (by decide+kernel)

def s20_T:Nat:=0xab00ab00ab00ab0
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s20_B s9_B s9_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[16,32,0x80,0x200,0x800]
def s20_QM:List Nat:=[1,2,4,8,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (65537,2)) else (0,1))
def s20s:=Packed.states g_in4 g_bank 9
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 3 [0x529928f1988c5d]
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nx:=[]) (s20h 0 5 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl (by decide+kernel)
def s20_x_3:=toC256 s20_d_3
def s20_d_4:=s20s 4 [0x14a0c90a7828df]
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nx:=s20_x_3) (s20h 10 5 [0x3111]) s20_cfg s20_l_3 rfl (by decide+kernel)
def s20_x_4:=toC256 s20_d_4
def s20_d_5:=s20s 1 [0x7f]
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nx:=s20_x_4) (s20h 4 5 [0xfc]) s20_cfg s20_l_4 rfl (by decide+kernel)
theorem s20_L:LowN true s20_R s20_T 6:=lowSearch s20_B s20_l_5 (by decide+kernel)

def s21_T:Nat:=0x288028802880288
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s21_B s9_B s9_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[8,0x80,0x200]
def s21_QM:List Nat:=[1,2,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 0x1fff 0x2000 0x4002001 0x7fffffffff s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in4 g_bank 9
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 1 [0x7f]
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl (by decide+kernel)
theorem s21_L:LowN true s21_R s21_T 5:=lowSearch s21_B s21_l_4 (by decide+kernel)

def s22_T:Nat:=0x2ac02ac02ac02ac0
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],false):=mkSlice (w:=1) s22_B s18_B s18_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[64,0x80,0x200,0x800,0x2000]
def s22_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 0x7ff 0x800 0x100200400801 0x7fffffffffffff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 9
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [0x7f]
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 5:=lowSearch s22_B s22_l_4 (by decide+kernel)

def s23_T:Nat:=0x2ccda0002ccda00
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,8,9),(1,13,15),(2,8,12),(3,1,9),(4,2,18)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x8080808080808080,3,[3,4],false):=mkSlice (w:=7) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xff000000ff00,4,[1,0,2],false):=mkSlice (w:=8) s23_B s8_B s8_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0x4444444444444444,4,[2,4,3],false):=mkSlice (w:=2) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0x3300330033003300,4,[0,4,2],false):=mkSlice (w:=8) s23_B s6_B s6_L (by decide+kernel)
theorem s23_s_4:SliceProp true s23_R s23_T (0x333300003333,4,[3,0,2],false):=mkSlice (w:=0) s23_B s9_B s9_L (by decide+kernel)
theorem s23_s_5:SliceProp true s23_R s23_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_6:SliceProp true s23_R s23_T (0xc0c0c0c0c0c0c0c,4,[0,4,3],false):=mkSlice (w:=2) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_7:SliceProp true s23_R s23_T (0x5050505050505050,4,[1,3,4],false):=mkSlice (w:=4) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_8:SliceProp true s23_R s23_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s23_B s12_B s12_L (by decide+kernel)
theorem s23_s_9:SliceProp true s23_R s23_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_10:SliceProp true s23_R s23_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s23_B s6_B s6_L (by decide+kernel)
theorem s23_s_11:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s23_B s7_B s7_L (by decide+kernel)
theorem s23_s_12:SliceProp true s23_R s23_T (0xa0a0a0a0a0a0a0a,4,[3,1,4],false):=mkSlice (w:=1) s23_B s18_B s18_L (by decide+kernel)
theorem s23_s_13:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false):=mkSlice (w:=4) s23_B s20_B s20_L (by decide+kernel)
theorem s23_s_14:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s23_B s19_B s19_L (by decide+kernel)
theorem s23_s_15:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,5,[0,1,4,3],false):=mkSlice (w:=0) s23_B s22_B s22_L (by decide+kernel)
theorem s23_s_16:SliceProp true s23_R s23_T (0x3333333333333333,5,[3,0,4,2],false):=mkSlice (w:=0) s23_B s21_B s21_L (by decide+kernel)
theorem s23_s_17:SliceProp true s23_R s23_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s23_B s15_B s15_L (by decide+kernel)
theorem s23_s_18:SliceProp true s23_R s23_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s23_B s9_B s9_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x8080808080808080,3,[3,4],false),(0xff000000ff00,4,[1,0,2],false),(0x4444444444444444,4,[2,4,3],false),(0x3300330033003300,4,[0,4,2],false),(0x333300003333,4,[3,0,2],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xc0c0c0c0c0c0c0c,4,[0,4,3],false),(0x5050505050505050,4,[1,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xa0a00000a0a0000,3,[1,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xa0a0a0a0a0a0a0a,4,[3,1,4],false),(0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,4,3],false),(0x3333333333333333,5,[3,0,4,2],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
 · exact s23_s_3
 · exact s23_s_4
 · exact s23_s_5
 · exact s23_s_6
 · exact s23_s_7
 · exact s23_s_8
 · exact s23_s_9
 · exact s23_s_10
 · exact s23_s_11
 · exact s23_s_12
 · exact s23_s_13
 · exact s23_s_14
 · exact s23_s_15
 · exact s23_s_16
 · exact s23_s_17
 · exact s23_s_18
def s23_C:=uC [0x822160480881001e0380680c0160280480800e018028040060080080014]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[9,11,12,14,15,18,19,22,23,25],[0,1,2,3,4,5,6,7,8,10,13,16,17,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[0x200,0x800,0x1000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000]
def s23_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x100,0x400,0x2000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s23_C16:=toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 20 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (18,7) else (15,7)) else (65542,6)) else (bif bt v 5 then (65541,6) else (65540,6))) else (bif bt v 4 then (bif bt v 5 then (17,6) else (16,6)) else (bif bt v 5 then (14,6) else (13,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (10,6)) else (bif bt v 5 then (8,6) else (7,6))) else (bif bt v 4 then (bif bt v 5 then (6,6) else (4,6)) else (65544,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65539,5) else (65538,5)) else (bif bt v 4 then (65537,5) else (9,5))) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s23s:=Packed.states g_in5 g_bank 9
def s23h:=Packed.hints s23_code
def s23_d_6:=s23s 14 [0x11f9ff03d8f4de3b3d8e4fd513d5647eb2a46e313d58ca2ee350ab8f9267e5db7]
theorem s23_l_6:LevelN true s23_T 6 s23_d_6:=levelStep_fast (nx:=[]) (s23h 95 23 [0x1a161c28afe14559e8485a10ec05b83b9f814cb36ee899198b4ee3c8ba40fd0934ac8942bcc13c85a1]) s23_cfg (LevelN_nil true s23_T 5) rfl (by decide+kernel)
def s23_x_6:=toC256 s23_d_6
def s23_d_7:=s23s 23 [0x1611238594003f2943ee5189142be15d0b184c07090c19615b1209fc80fe8c0aa828053f]
set_option maxHeartbeats 0 in
theorem s23_l_7:LevelN true s23_T 7 s23_d_7:=levelStep_fast (nx:=s23_x_6) (s23h 311 23 [0xb8f7d509407e85e86a137e919c48dc689d735cbc1671ee77e0532e13d6452277ead3b0b4ac26080b20a441422b132bfe178910f3e35fd79509bd3427858508209e440d0f757699d4dc8bb89a85b289a16ca20c483c689f72ada73f48bbf669d4ddb8270834dc82cf898393651587f469039616a897812b154bea79985a343517,0x2034392b2091042b17130cbfd3b2cc0]) s23_cfg s23_l_6 rfl (by decide+kernel)
def s23_x_7:=toC256 s23_d_7
def s23_d_8:=s23s 1 [0xff]
theorem s23_l_8:LevelN true s23_T 8 s23_d_8:=levelStep_fast (nx:=s23_x_7) (s23h 22 23 [0x5418ca8c63870c64e3171ef5]) s23_cfg s23_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L:LowN true s23_R s23_T 9:=lowSearch s23_B s23_l_8 (by decide+kernel)

def stop_T:Nat:=0x23a8338870a80088
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,17,21),(3,3,11),(4,5,21),(5,8,40)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0x1000100010001000,3,[4,5],false):=mkSlice (w:=12) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0xc0c00000,3,[0,3],false):=mkSlice (w:=22) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0xa0a0a0a00000000,3,[1,3],false):=mkSlice (w:=33) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xa0a00000a0a0000,4,[5,1,3],false):=mkSlice (w:=17) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0x5500000055000000,4,[2,1,5],false):=mkSlice (w:=24) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xc0c00000c0c00000,4,[0,5,3],false):=mkSlice (w:=22) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0xc0c0c0c0,4,[4,0,3],false):=mkSlice (w:=6) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0xa0a0a0a000000000,4,[4,1,3],false):=mkSlice (w:=37) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0xf0f0f0f00000000,4,[0,3,1],false):=mkSlice (w:=32) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0xf0f00000,4,[0,3,1],false):=mkSlice (w:=20) stop_B s16_B s16_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0x1100000011000000,3,[2,5],false):=mkSlice (w:=24) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0xf0f0f0f000000000,6,[0,4,3,1],false):=mkSlice (w:=36) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0xf000f000f000f000,6,[4,0,5,1],false):=mkSlice (w:=12) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0x3030303030303030,6,[0,3,4,5],false):=mkSlice (w:=4) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xf0f0f0f0,6,[4,0,1,3],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xf0000000f0000000,3,[1,5,0],true):=mkSlice (w:=28) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0xffff000000000000,6,[0,2,3,1],false):=mkSlice (w:=48) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0x3030303000000000,3,[0,3,4],false):=mkSlice (w:=36) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xffff0000,6,[2,0,1,3],false):=mkSlice (w:=16) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0xaaaa000000000000,4,[2,1,3],false):=mkSlice (w:=49) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0x3300000033000000,4,[0,2,5],false):=mkSlice (w:=24) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0xff000000ff000000,6,[2,0,5,1],false):=mkSlice (w:=24) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0xa0a0a0a0,3,[4,1,3],false):=mkSlice (w:=5) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0x1111000011110000,4,[3,2,5],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0x3333000033330000,6,[0,3,2,5],false):=mkSlice (w:=16) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f000000000,4,[0,3,1],false):=mkSlice (w:=36) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xf0f000000000000,4,[0,3,1],false):=mkSlice (w:=48) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[4,0,5,3,1],false):=mkSlice (w:=4) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[2,0,5,3,1],false):=mkSlice (w:=16) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xf00ff00ff00ff00f,9,[4,0,5,2,1],false):=mkSliceEq (w:=0) (vi:=2) (vj:=3) (ng:=false) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0xf0f00000000,4,[0,3,1],false):=mkSlice (w:=32) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xa0a00000a0a0,4,[5,1,3],false):=mkSlice (w:=5) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0x3333000000000000,3,[0,3,2],false):=mkSlice (w:=48) stop_B s2_B s2_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x1000100010001000,3,[4,5],false),(0xc0c00000,3,[0,3],false),(0xa0a0a0a00000000,3,[1,3],false),(0xa0a00000a0a0000,4,[5,1,3],false),(0x5500000055000000,4,[2,1,5],false),(0xc0c00000c0c00000,4,[0,5,3],false),(0xc0c0c0c0,4,[4,0,3],false),(0xa0a0a0a000000000,4,[4,1,3],false),(0xf0f0f0f00000000,4,[0,3,1],false),(0xf0f00000,4,[0,3,1],false),(0x1100000011000000,3,[2,5],false),(0xf0f0f0f000000000,6,[0,4,3,1],false),(0xf000f000f000f000,6,[4,0,5,1],false),(0x3030303030303030,6,[0,3,4,5],false),(0xf0f0f0f0,6,[4,0,1,3],false),(0xf0000000f0000000,3,[1,5,0],true),(0xffff000000000000,6,[0,2,3,1],false),(0x3030303000000000,3,[0,3,4],false),(0xffff0000,6,[2,0,1,3],false),(0xaaaa000000000000,4,[2,1,3],false),(0x3300000033000000,4,[0,2,5],false),(0xff000000ff000000,6,[2,0,5,1],false),(0xa0a0a0a0,3,[4,1,3],false),(0x1111000011110000,4,[3,2,5],false),(0x3333000033330000,6,[0,3,2,5],false),(0xf0f000000000,4,[0,3,1],false),(0xf0f000000000000,4,[0,3,1],false),(0xf0f0f0f0f0f0f0f0,9,[4,0,5,3,1],false),(0xffff0000ffff0000,9,[2,0,5,3,1],false),(0xf00ff00ff00ff00f,9,[4,0,5,2,1],false),(0xf0f00000000,4,[0,3,1],false),(0xa0a00000a0a0,4,[5,1,3],false),(0x3333000000000000,3,[0,3,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:=uC [0x8388e0c211c19108241831646c0f0c411c20523842a3008740e0c011d18b23840a46c8388d90311b09318841a30e46c0d8c211b188236316434628858c490b10221830c4380d08010c0323104346148588210e18421c1044300c01702c05440c868140260480881001e0380680c0160280480800e01802804006008008003a,0x4144742084090601d20223610246c2008d84191b18018343a30646c8048d8c28c520b08223630041487462c8050d8cb90121b19420143632e10486c25460d0d8410c421b01018541612e30686c2588050d84a100a1b04042a10486c6502050d841100a1b03e0223168348188e0c391c1f]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[3,7,19,21,23,28,29,30,35,39,40,41,44,45,51,53,55,56,57,61],[0,1,2,4,5,6,8,9,10,11,12,13,14,15,16,17,18,20,22,24,25,26,27,31,32,33,34,36,37,38,42,43,46,47,48,49,50,52,54,58,59,60,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[8,0x80,0x80000,0x200000,0x800000,0x10000000,0x20000000,0x40000000,0x800000000,0x8000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x2000000000000000]
def stop_QM:List Nat:=[1,2,4,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 89 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (301,11) else (297,11)) else (bif bt v 10 then (287,11) else (269,11))) else (bif bt v 9 then (bif bt v 10 then (266,11) else (265,11)) else (bif bt v 10 then (263,11) else (260,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (255,11) else (254,11)) else (bif bt v 10 then (252,11) else (251,11))) else (bif bt v 9 then (bif bt v 10 then (237,11) else (229,11)) else (bif bt v 10 then (228,11) else (222,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (216,11) else (192,11)) else (bif bt v 10 then (186,11) else (148,11))) else (bif bt v 9 then (bif bt v 10 then (134,11) else (109,11)) else (bif bt v 10 then (108,11) else (107,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (103,11) else (95,11)) else (bif bt v 10 then (92,11) else (65,11))) else (bif bt v 9 then (bif bt v 10 then (38,11) else (27,11)) else (264,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (53,10) else (51,10)) else (bif bt v 9 then (37,10) else (36,10))) else (bif bt v 8 then (bif bt v 9 then (35,10) else (34,10)) else (bif bt v 9 then (33,10) else (32,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (26,10) else (25,10)) else (bif bt v 9 then (23,10) else (11,10))) else (bif bt v 8 then (bif bt v 9 then (9,10) else (8,10)) else (bif bt v 9 then (5,10) else (4,10)))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (31,9) else (30,9)) else (bif bt v 8 then (29,9) else (22,9))) else (bif bt v 7 then (bif bt v 8 then (21,9) else (19,9)) else (bif bt v 8 then (13,9) else (6,9)))) else (bif bt v 6 then (bif bt v 7 then (24,8) else (10,8)) else (bif bt v 7 then (7,8) else (3,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (20,7) else (18,7)) else (bif bt v 6 then (16,7) else (15,7))) else (bif bt v 5 then (65544,6) else (65540,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (17,6) else (14,6)) else (65543,5)) else (bif bt v 4 then (65542,5) else (65541,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65539,5) else (65538,5)) else (65537,4)) else (bif bt v 3 then (65536,4) else (2,4)))) else (bif bt v 1 then (1,2) else (0,2)))
def stops:=Packed.states g_in6 g_bank 9
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 18 [0x4a60c1534c134186d868f843f8388024e01a05bd9456343e8a120cb6883e28b800a1ca7d482ef0c3fa68a6880507ca2b095447e4216b3e0a805a451f28ace34c32a33cfc3]
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nx:=[]) (stoph 3 92 [0xefdc]) stop_cfg (LevelN_nil true stop_T 3) rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 89 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 32 [0xc83a14c2388aa1488fca244b3918aaa10e513809c23b04320070d0a4e510cb8a29ca665c1295a86841f0ab00c38894eaa6f05083f28a0b28b127b24d35585c97c0d4d674affb035392c55d50074364c745a618060449c51924cb84626a9a9a4bcb44319ed3]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 40 92 [0x2b494da476069040d2141a76018a574a7e2d1472]) (by decide+kernel)
def stopd5_1:=stops 32 [0x94a9560106764f08ca70c0436582e3175687d8a026342bca2cd16343842f401f41560c58e18d943247435c95449aa00e4c27c539454a92f84497008592a7c53584ca8538c68f2ea2bac186b9f80f0a00a3f08cb644b0b5ab94b2c5e574ae848a6a72a92b845400fa06b052832e6d3]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 31 93 [0x14378b9f201827b803048e48d299f834ee03e9775]) (by decide+kernel)
def stopd5_2:=stops 32 [0x17b62f9b23038462f2c5e27a6ab37a4da95dc2a68f35a5731e987045b048a7007c117a905dc307d4f185fd2e68f34a5744e830b8ef4d1e674ae688e603222ca7a9956834a920ca0fd46650d7006db23879b44321e20f8aa70db4d30086b17710d5]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 29 97 [0x1010c06a035a3ba900cee239fbe799e4d2]) (by decide+kernel)
def stopd5_3:=stops 32 [0x7c00aa6b1a1f46532009c0d0328842c38f8830c6da23ea8cea0011f05c42faa0050610a1c2fd94cab6aa4bb5358d1fa286ab39a5768d1ff35337543559c4022bb263a55344a1b4401b69a6dc19c38a1d456d10caabd9977c3ac0190f97]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 37 102 [0x9b834887df9f8e2f451699e00fbdcffbcfdccf3b99e03508]) (by decide+kernel)
def stopd5_4:=stops 32 [0x63868f8a6bcb2522e00f822e920bbc34d1d694aec1a977c3e653460d82ff13023f13a152834a052b9c45594d62c7204ad6a73fa57205a3479f515d8104d210e693a4f18bcf693ca2bfe1ce26bf8252e027742bd220a8734047e0740b7a557e001c09393]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 28 106 [0x128e4de830646d26e2b9f41182937]) (by decide+kernel)
def stopd5_5:=stops 32 [0x7c2092e08ca8640419f0a211c551d6913c55446a91cb1a1dc23f01382c4d10091384a60a150060883e8895ec94a2ec02003f0a8260ea9638644caaa80347948ae0013838634d8a60185047e070c80d1f0abb013808e268d9c69c46401c3ea186d8ca6712083e2880d868fc7]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 48 107 [0x31846d3b3b457f034816eafc525ff4ec4bf25017f74885f80bf1c5]) (by decide+kernel)
def stopd5_6:=stops 21 [0x121a4411f0ad263d02ee3b3498447d85d63460ef1a31ac212ca3c1245c9b01469f8234883800d011f86a20a89b62e21f22a11a0145b88d1252041c833f28d262542e1150061d381c323ed7]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 20 92 [0xba4dc8a085a57b4]) (by decide+kernel)
def stop_d_5:=((stopd5_0++(stopd5_1++stopd5_2))++((stopd5_3++stopd5_4)++(stopd5_5++stopd5_6)))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA stopl5_0 (LA stopl5_1 stopl5_2)) (LA (LA stopl5_3 stopl5_4) (LA stopl5_5 stopl5_6)))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 89 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 32 [0x7d5a82115e029c827193898871b1875122d8f074c00a107ea35132029255a60193412a88af3154c90a307e26c8a532ca37c43105435509190517a0c64c74cb0d5c300c07ca6091e5c2219eab86bcd3]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 157 92 [0xa0c0a0c67a340181bfa278e2dd3bf485a4bfa36912f4ba0fbc253be34885a47bd5a5d289a441434ae8b7709e06974a051c0b128e589614279fa5d2209467e0d25694fca1616728]) (by decide+kernel)
def stopd6_1:=stops 32 [0x206713765401c64c74c20a0c5994de9134192394413811c5433a89a10daaec00e3a88610c0038c069c28f94d714570cd851f54420052f78820019e95de5c12ae11176555748356a0262eca804542cd7]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 169 112 [0x7d1062d19f82f471c830cce3f32353ee390b02412999f799a2a3494cf881582f3cf08720a03731c81f4318b452068a2d14ba0c5bd86043533c8161ccc8522690b48ba52b4018e29b4acf368cfcda4394fc7211cb42df68a10b4]) (by decide+kernel)
def stopd6_2:=stops 32 [0x24e398a648c143f098460e18936a74ca52e0115e00dcc2713802811f8aba224130bc26a70053552255775c925c20a047e0fc92b956d54976a6b1ab95ab4c5746aab9a1a357fc29a9d2a95d00a6aa83a5730c5353a4c55c3001409393]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 204 123 [0x391ef91a40d008590a57e5e1be27b3402166568042c928e0ee0424c0d2369439e35690348020e6020a4f7b0e8bde4d20a3dfd21f4c21b8410e159f70823c47e5e131efcfdbd00808dc3bf4ba7786e3902c1dee7e47be89b38222d3020640080920ace5f820b4e3c07f987cf792ff4872e946d159a50e44d2]) (by decide+kernel)
def stopd6_3:=stops 32 [0x22c6319f467519b4ae3263536655765d11dd1aee2f528c65708cb9ce951a2b88acb2a1002974a4822a14ae72b03c228d26099738d29f2ae70b0181389aa00c165061050f8a6938262f4eaaf4d9239804d2601e308528d3]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 73 114 [0x1011124043cf621694450d177e95afe3b042d246fb481a444d22a6923491a2c40d2e9134]) (by decide+kernel)
def stopd6_4:=stops 32 [0xd96aefc768cfc318e9a16572009c1dd900c75534418ae10b38397a316a80aa5064c741935df030c447eaaf0312acae706353a9d10f2ae10031720818a94aee90b189a60013172c464c744ca55c00c30c9397]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 156 137 [0x1bc03699ebe3bd605dfafd0a54bfd1df13481a5d3b10e4a280387148b7841410eef0b2808eee0d221c2367cf17441800d472814a1cba295d25088ba48d2089a5028412f608]) (by decide+kernel)
def stopd6_5:=stops 32 [0x1a74af30f329a5e2184b43003e174075a2a864ad8baee0115fc06107c363ad2ab4a55c41801d2d8f8516013b1f27300638ae404c2f01554af72538bb018e2ae125c20270794d5d832a8464e2ed1b0976556d5df8eb195dd046971856a801b2d7]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 152 145 [0xe94442577a69042d246804e4c04e4b788722695bccfba404d4ab4824690e41bf0256409b9800999618502ef026e409a92dfe974117781333d2ba411b48721ca0472ef1bf50d7f0f903eede37e3782037e04c4940239770262456f0b4]) (by decide+kernel)
def stopd6_6:=stops 32 [0x9286ab5baaed4a129c5d84859508018b864c52bd6a94cab6aa4bb5758d1cad6afd0f355acd2bb468ff8f32b120157a01992aba23cd56ad008aef9818d57138fe89c3ce21e21954e329b27171060f1faaa1a35c016678fd5]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 192 157 [0x2705ee0d2841b9f2690e5cf8448d2ba463f18e60b7e9dc1a507705b8e5dc7283b82dc7a0c2378da5be11d261aff6056a5f1cb7e08ec1dc8887207b1037269008db99e4326902322e8a0e6982a67dbd42e9d8a052ef0030ef6fac3940d2]) (by decide+kernel)
def stopd6_7:=stops 32 [0x70019a88218b4ae4a2355aed2b94380cc3450a96b9248caa11899dac6b663533b52b84526629065370cd46182445803e17704bc93c517d45ae0282e3e97244ea2bcc5cd4d1346ad1a995e834b920cd0e98b4c0222d7]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 195 166 [0x1d04778476e974a9a53be121ac4317e882144460bfd34650b371489a5d3bc10348722769134824184ef11c2f44190e285209fa500e5e7752960883bac14a03285a44440d0625204bb82d0290e319d97b80cc62d144ba40977]) (by decide+kernel)
def stopd6_8:=stops 32 [0x34e1c7ca763a2831931d32c3570cd4c42865558ccd198bb6e8da95774018be625f732305a8262ed9a572d47353b152c34ae113352e02c14064cd0afd95eb1b1635ee195e52895a6026a62fe8abb80140f97]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 128 183 [0x3b4573894a818bde215c6b7753b4e28b3a19a88c86a539dd4141190d60b7eed2714ab7e2e37da44d0477845d2891591dc2497d204131c95a400e8ba42b0f07e3588581a3be]) (by decide+kernel)
def stopd6_9:=stops 32 [0xfc39a9afe437595c8027074e5a9a06550859c1cc33537e4c13a98400e26c98e9841858728bea69bfa2191369be061c90faa21002974dc822b8004a5cef2c8aef41800e3f533bc422bbb1c1c20fd4dd17e2135c00e4d4fd3]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 179 208 [0x1482031397d6468352f94a05e77bf0885e8a130c87216061a34f7e2d21156fdc896ee388376852639dc15b8345089cfbab345e8a277168dc71b90c1a370833d62213cf2331fda412ddc14cf2133b88c2023301ab4ec3bf0887022908ccf942cf51c]) (by decide+kernel)
def stopd6_10:=stops 32 [0x37a9549d2ae9e88617a0c64c74cb040b2ba76218bba6edab98e218ab49c3c5c5e10e713780985e935784aa7687389e64970809c1ed329d004e2edcb0ab6ae4bb537e3ac1ccb249d195ec025977e3801cd0fd7]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 138 222 [0xd694401d92075c807549d80e99003a27da287f00e798039a44ff37807c86f0200734f7e834427fefd22869034a1a574123f84fafc7748084fbf4418b488cfbf71b9134ef749470f72538880e390fe01c520070c8b429303f8582c535fa0]) (by decide+kernel)
def stopd6_11:=stops 32 [0x58885108016aa575048a4e2f0960009a4c31665300919443084c7c534941317b4d2d14aa19699e621954ab6aeb1a395ad4fa2e659e95da347375732cd4aef47042e3f53748a886596012bbeaa7e6b93adea0027ed5]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 146 237 [0x66919e0d2efb49627d60df682503d8e41034ec6d040545b8e7704231b7e903d241f7216f2f4881ee17481e8a3d7c94a35f23b8cbe2d2888ba4439f67f81a2cff9e0a0d2b7c67d348]) (by decide+kernel)
def stopd6_12:=stops 32 [0xd571c57b9511741051ea198a4c80618bdc683461970a5be95c8b04c5ca74aec98b9665bac10c715e32ba8621aab8696da57cd618b8d180859b177052d90095c122edfa5ae35c8504c5dbf00d7]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 155 242 [0x22ba413c4d21cae911344fe038a068452c1a5d284a11c1dc5a41dc79f81a372296e831e6df7cc2057e4d3b87720efd206832fc469441eeb73e0dde169008c86b14f2848d20105fa26919e0d20]) (by decide+kernel)
def stopd6_13:=stops 32 [0x236cd8d4d12d138098bec45708e268db9b04386988c9c4d301b155c30855334b5ce6265304c5df0e109f613504a5c05d6827df22bce04a5c313e95ee94176011b1f8abc08cba8a012bb640d96a902724805ced7]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 165 115 [0x2222e8081c8e5d21cba291b4a75382040a68701019121753b3f8dfc806efc04027bf80684c081482032080497f833f88808c75382e9d80d093bfd0dfc25afe38dfc0a0900fd908bfdd2bf917f3b2f4ba5d289a450b485a5d296913495a4144d236fb48cf1c]) (by decide+kernel)
def stopd6_14:=stops 32 [0x2a5ae19131e0648aaaa9aba410aaaf8704c7cb8400c7c8e8332f165dec34d8c2b57406aa10038b8634aaf768851704c7c98461065308e39621a4c01a5036255372c428b826040070f93]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 175 117 [0x82042e6110dff0d6791401fb2ed2255fead010c927f820b316f822dfd2010f9043a449f1b80ff96f03f08a269021920217240834eff01fe0bfe22e9441f853fc10692afe4082c834b78ff281a40814d748bfab4ae91b48da5cf8e4678e41cf83487287233c7220103953b74]) (by decide+kernel)
def stopd6_15:=stops 32 [0x7ca826aa100315208e8b355be58f952c5954302715540182c6aa58866954889954b10cc5ef734c05ea8ae57b2518b96ee3010e2b79b1cf0800f85e50d7105bb5573cabc46aae6806023e60e100c026040c20f97]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 142 268 [0x452d22569022926d204811398c75db4a011298c75f48ba5748821695d22216945aac1420684fc0dc111905e7e1a5d01119011090508116e3b17416c8720ba371c0fea69137da4679b450692b4]) (by decide+kernel)
def stopd6_16:=stops 32 [0x1818262ff13014af7f8661f2e09abbe1c2317bf4ca8030e7c2c4e895c80262efaa812b826042cc5cbd1ae18a155304c08c548d65f6caa18138aa3ac540182c506235d5422262e46a152250300234fd7]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 209 277 [0x6f1050e0be1429c0d2888045bc4400db813ebe90a4e30ba4298422fb7229704faca1cc6e4b45d3df8b48118a42d0a640ffe8bcd21c8536690b4820780744f2c582e911b49b85050e00e21cba444ac1201182de2797d1b85113c43ae11b3c709b59b4a089c580c716220]) (by decide+kernel)
def stopd6_17:=stops 32 [0x271534daa81e89064134c020887c552bd928b28b02003e179455e2355c2cb30618260217a00f85d625720098ba04aa10b3e3e0bbe1c128a15047458be12abbc04cba8eabe0e85ca1dcd4d8941c25998291f037c0009397]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 132 275 [0x3b05d22e90e5d2ff83485a5d24692b407c16ffa63cfdd05b9bf1c85a533488139f20164397481a40d26690443944d208a0691b481a4023d377169d8c08dc9229b79d0bf7494]) (by decide+kernel)
def stopd6_18:=stops 32 [0x596198ba1d317c55989b175534c4595ff0262e84a61e0115e930f120c37006808fc5e9104574e54bbe54135508cc358f9526d55413511ca9364185c130231574d8fd120daa8440a5c03a6d3]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 176 281 [0x25920095cb7a204ae404b25bc095c825530762fa42d222df20d704ef227fe389843ff85a404d2fa3be0ec0d35f7738c7e0934943906be1fe221c049662690439025135d22669024f2cd2012692204967a02493d2812392091a5d25282dfd012291c8048a412192812090690a174aa6974]) (by decide+kernel)
def stopd6_19:=stops 32 [0x1b242c63c1314a130eb8262140632d63aaccad860e1a0994b129830bbe30ecd3b04305c4ed306292824062532d0262fd953c9d32555f2354f214c7d18ea96636cc652b84e8a5c023ed7]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 199 284 [0x20984882fd034ba0b78204be63689fc12f9889b4c20694b425d6766f5ffea5a025d343918e745d20808359342057638ba4097484412c1a4183885a4ad220ec44d21c883b1134ba510efba08f46f74807b84145dc6e4437823683dc3b37afff47ff5047a0cde]) (by decide+kernel)
def stopd6_20:=stops 3 [0x1c04ec7c3b6040332f0497]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 17 231 [0x4f04ba49fff458ba42d2]) (by decide+kernel)
def stop_d_6:=((((stopd6_0++stopd6_1)++(stopd6_2++(stopd6_3++stopd6_4)))++((stopd6_5++stopd6_6)++(stopd6_7++(stopd6_8++stopd6_9))))++(((stopd6_10++stopd6_11)++(stopd6_12++(stopd6_13++stopd6_14)))++((stopd6_15++(stopd6_16++stopd6_17))++(stopd6_18++(stopd6_19++stopd6_20)))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 (LA stopl6_3 stopl6_4))) (LA (LA stopl6_5 stopl6_6) (LA stopl6_7 (LA stopl6_8 stopl6_9)))) (LA (LA (LA stopl6_10 stopl6_11) (LA stopl6_12 (LA stopl6_13 stopl6_14))) (LA (LA stopl6_15 (LA stopl6_16 stopl6_17)) (LA stopl6_18 (LA stopl6_19 stopl6_20)))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 89 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 32 [0x2cd5c33537ea8864e6aed852d501791aa80115c133b0061a9bc4f698e9801518fabb261fc9006af313d9230c760340a3ea6c88f600df45d0506a87e918042e091e7c21ee97c0604ae091edc2176bbde57]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 395 92 [0x705252b8208da6138230a29fe8a779c41f8f7cbf03e721bab9023f7ac3974f7f45e94bcee0a2c7bd7a7bfa45d2ba45d007d142bde38afc25f9741aec7214144f1964c7045a50a8fc8813fa42fc1445e8b003ed4b5e2bf9fc7ac28cdd7085182beaf833f23c1a38d5f59e79b1bb0880181bf2898cfe3c37c5a10c949e068b0b5e,0x4d2460a38ce63886638b0a32f4f7aa982cf388a393f45121b0e0743184ca7f57ae8a28089999d9a96f09cc614133c9c5a29b44331c213e8a42d0496cf21c52872253533c88339c829f92955e089c585e1d70233106a32]) (by decide+kernel)
def stopd7_1:=stops 32 [0x42bc93476d2b82604d0c5f374cd53334cc51d944046b80d050f8a7099dc01408f9eb4448247f097b80297d224fed7217e105023e5fc83fbe5c13577cb8465063263a6583001440fd7]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 376 159 [0xaf8086ff44fe950cf7f43134732a4c6336d39194e36538a30713e91d8e2e9f45e8bd14887087bc94ceceec9d9febf154c528bde2d29b1c50973e9d81088936e402c5a47bee92840c660426024449e3fee2d225e90e4b281e0f0c51e90345223c12204dbf70887c58f3dfd2501087f3d7e21c525f872860ea606e62d184c51c50,0x30508ba44a8d216820a09ce644d20544df3a9a5d206915c47d215f837c9790034fee430114f57e3c37ca513fb90c723cc62d25e09e0831c8257e0df09473b9a7f48257c704186391ee323df4ff4a0717bc9190]) (by decide+kernel)
def stopd7_2:=stops 32 [0x1f2e11841ab88636acd55294cfc025704978039515e114576097e7187f7cb826ae118b966afb9819a98828ccf533b449c806728ae099d8030d4de27b23d89983969805ae48c31d80ac50fd3]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 277 107 [0xc90019524064c84005f4831d90b48700c8920690173217468061c911b4031e60680634f4031640c49030e40f05e06148171228995c700c2916820d233c022261c8513236909a6060c93bf02ee6289a09d8dc05fc85c00be92e89e017d36fc0f02f644f2b8df402f645a01792ad20b8b402ee620b7fd2001be62696fcaf79b45,0x20033e400d29033a7a08b4a6c700d19469019b24390e01a120067cf48b799e259dd20033a40cd91c03327a450341e9110967019734f89e019722d2e91019520d208713c0c99097f403227a018b2406]) (by decide+kernel)
def stopd7_3:=stops 32 [0xe99618418598f9819821938631e0c2a59a1a3a264633411001860fabb3e1fee00187d5d9d0fe006463eaecd87f24016b8c98bdb321ffc00187d1d970de6bb1df5ae3242c700eea5708bf39c3f80ac08f97]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 345 203 [0x81c725bc2016115e00e29a06916f0038648881a4108b038248225606fcc574817787f0376682013b1b0803725de08337408c081b720d00da91de01b5208fc1a01b33051401b3212f769efcba7bf100d791c035a7a5001af246fa2ee01ad20301ab206ac88206a4842303bc0d3908221c842e0d293c034a7a1bc00d191c942fd2,0x1c04027bfb7f03f640fcfe37afe5fc28f00d4987e037645e0f76e407d481f3243bc0f03e24d7e1fba407bc8bc0f6984197f5f03d643b047f106077881e92079c85100b03ca40f19368078481bf21444ae1c889a01df2513bc0ee9cfe4076481d73d80ea903a648038e47a457e916f003a2400e792e807349427f8fe0]) (by decide+kernel)
def stopd7_4:=stops 32 [0x9006af30bdc83cd1d2f44b517795574ad1e3008bb475a03357106f001b1f2abc297fc00307d5da51fdf4cf935c01d28a700633dc8091fc02fac0633d702fc20265ec13ebe5c13577cb8465030018c8fd7]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 365 257 [0xbc4f1b31f0447c30d70f82095fa00f9fe9102953e279782a5a45e2b82ca23228f0689e7fe8378e18e13fa089e3bd7f82cbcb7c15e1fc7cff1692f24f1c91844099982e9cff052527ff488da295d94ff3532777a82a7f050407fb7f21f05ea0aef06821ba086e3bc447cdb5b7468ef8153ccaccc7e1eeb0fe223fdf1f8bd14896,0xc5a7bfaeca050ec46f2bbd12605c23b1422f0d8e2842d21c118225db8bf7d228a0bdd2e9020d616863e90662e14884415b8827be2095c1a00e23199f2864acb7c2843220c3594]) (by decide+kernel)
def stopd7_5:=stops 32 [0x1a90fde9200f3a2bb008a7a098f9708c20c0d219a5a6929a3a26289061881a2831931d32c31f3033577ea8864e6aed8f355d14400c1e3eae8687fb801ab966797d69c3f808c78fd7]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 398 214 [0x4d24444380954c2796fbff1c04a2401259844046249f049e5b837be2457e94023d3078824d2024b2de1f20124905e091c824522099e090cdbc5a0241202332380734c436f20039e4a087cb79047acb917410423d6397fedf0047a61b883374084023b3dc011d91c47e0d011c90046e60a28011c91c37f410046e411f9b488716,0x26f227cbc9a4473e09c48826f2363809b48b486c88726694b4ba0826b22571c13b1b0820945c118b89a026d20826b25bc22d715e01349a011b0486b915b4103c133904062b5624dedf82ffbff2221aee3d280413292871ff604c6604c240f204be41104ba7a447c2425dc416e1ffc48b7c0f04b24811c04ae4697c41d7c1a02,0x4e6404efa41708da]) (by decide+kernel)
def stopd7_6:=stops 32 [0x3514d495e831720c5259b94483003e57089d8054ced46b57b0131573b47f089d8031529b827e00c317784fd3189006af3172f68986ac3f90e624016b8e98bda223f92508fa5c8262fa7a69a55c9002e4f97]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 347 313 [0xa362f46d3f330062315fc77587041a442be0b0238dd8c8ce295f80fa440a0d15e03a7d5b162b84035798cee36a2b27ab127caedd10d6fe5f890fb5829485d78e771c1e8277d247e7118b421f706eee90a0a4442bf7411c58f2efd007d1519582760d247e7118288fb8377144110c85e8a12fba5dc163c3b83495a4112842d142,0xda4298c6d4894c2d38e4c8a50b4c4e4fa7700a82868c14723be8a1745013b4682284765d03d4163b223d7a0be115c29305a5780f]) (by decide+kernel)
def stopd7_7:=stops 32 [0x138731423de95c131d4662faba6aa012be647f70cb808cb8fabb6e1fc00e8c7d5db51fc02af73220127e00b555db31fcb51c8f6118b90606245899a6a695e3122c5ded200f5a576c51af709fc95a47ee12b920800f97]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 296 351 [0x4760d2669003e8831c5041913488885a00c141a446d187d0060d143ff2843d88fa513484112e7fe82889417a00c9a2900c4714440a0a6d3b2193481a2834887147087d271c5228da46d15ce6c062f1110e278b2191dc4f5618fa28c1a07e170fe063230414150bcdb81497a58dda51e1f8242043e913e2a70c12536c7b587288,0x74509e0a268b3cee66a5d206915fa407ffa4e3e94a18e2ba]) (by decide+kernel)
def stopd7_8:=stops 32 [0x13aaba7a8fba2e40a3eaabbe689da2faca08710c7c48018e8af08733b78091fc22f768733bcc2fc20265f68bdbe5c13577cb8465063263a6586106166ae1873534dd0ef1001c20fd7]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 445 381 [0x50cc14717b0537d147334e164c6144a15ed7d17a139c510e42b988e40ac0910771ca7e8466290303d2504044f31eeb383d25047148151114c65f51c919199b452949582f45e91de1c60ade127c179e3019475b79c580f27a76e0a8304d9ce1388351e0e094ebcfd21385955e29484e16b42443abcf40228099f83063bd3f4a70,0x5a17252505e85c23b1422f15c29e72e913482211f043cbb61742e11d8030685fa45d220942e910fa53f491a40a5d2021f4ef2fe863e96bfa28c9a30fa2bfa38c818d93491f43133b325738193f75251064c3efc3a353ee2827e8581504efb90cacc143131]) (by decide+kernel)
def stopd7_9:=stops 32 [0x1623d401414688510023c41f2bc06090f808052bbfe09375041fd200fda2bc2376f9704d5c23172cd5f730335310999afa24a9aea6b6879a3f24a0c64c74cb0c10c9c0171f09d57]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 385 445 [0x6184fca0fb5cb53b21c8123bf6917047cd161141410195c2e8305e8afac1a4083246905d496058c22c585811b3b2690c0ac87165bb19b089a417e97421d737015222082738a11a258e45104149c8d207bf48546522506eea409748108cc5b82ebe4082a44438a278c65f08ee4e48ee8240c7a6794e2d22058281a505c3dcc9c5,0x19a30c7167690b0284762c242baea0a0b0420032ab840a84678438a400c8897dd80c5ee910032d78bd8d70a0690b4ba40d048ae02366843]) (by decide+kernel)
def stopd7_10:=stops 32 [0x36108dac6b806dc0f956013f04c64c5cb30431b1866d284590055dc5789fd4320106aaee187f087db17d9d365482d209481d33257b8118bec69b0957b802c1f0b844fc0166abb823fc0a35c011e08f97]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 332 477 [0x1307b67b007b27a08e085d84c4401eb91179020ddc4b2e01ea9148172d4b2ee40f4cf3e0f4c837711c07a26eee974efa083cf33711409e03cf2022d2079a4891a436417868d26176931079649a4cd044d736c9a51349903c724410d8e44d2e80f2c83c92400f1c834078e48c15903c521034078a47045a43617451883c12bd1b,0x82f134866160d20b83e9212f1c59160d39f881247d6b2ac61304bb07be601841f5926c1f4982f96280ad66583db3d1b1c86fa503d937407ce4a02fd62ceb86c101f291ab900f54c03d12380f8cc0d045a1602362d21c07c24da5d01ef93b041ee989458dd025c0b4ac6]) (by decide+kernel)
def stopd7_11:=stops 32 [0x4c08018b9042c95c03aa23823734dc52b8260452f3b6f63c9c4fa8026a87c8192b8010b5677045704c7cb8400c7800830b2032d700eace6c95de3683d8e8f56ca5c06dad7]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 278 502 [0x73ba46d006063261949f170464321c45f418b78090e5ac7149d1a44d221a0e369040d3b0291ab8a5e91029749cae452fa413f17c5c5be0bc0d21c3583486d627c14aee9c6e1640d20429b1c5e9052ce39130c5a40a6d2e85e169440baac261822884fc72885871688a1857b821c86e58586c71421c8ec289f0178ddd890235cb,0x694b482e2d21684a70b42]) (by decide+kernel)
def stopd7_12:=stops 32 [0x781913577819d57819232b8260462e18fd6a7bca6ee9ba914b6ae098f9708c20c524031f2006e6360c218e8d311910d5dd3f4f1085aefa6dd77e9803820fd7]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 582 526 [0x55c8279d3f583f9828338298fac274b151f5881a436f9e05ad3c030332b2dfd1c614998984a3916f1ca76d63852642ce2f412ba9fab5a04667a90ee2c8cee8a174117a413fba678e78cba28a39387cad315ac316b6396a0b4a64b2c11d05911312b18c5a8b298cf05b0eb9cae63888f1609fcd9848ac50ed5c678306b8528148,0x2d9b29900ae1c27e7091e0c4b7d3c50bbadb659399d9c882c27e7c3f3453144d74c9a2c5bc50ba364109dd140eccba537214f5841e9834508945a42d214c8160f118599fa3209f95e1c8cf08141209f8e4419c2c29283e68996eb04556932c50a705d5667b58bba0be38fc6204b12b98989e7d20541a168b21b8a38d32e18643,0x2c149b2d725821bfcf5e8310d2cba40a81a4b86e2e2be188a6392b8520f1209fd5c89c9c270825998b149c33339374d6284e63ad6a08580cb4c6f16387e2caccc4caec61b018ae6d140acfa376b1685f44fc22b83491a285037da0c404b168b168cb7b72b2b32d382e0927]) (by decide+kernel)
def stopd7_13:=stops 32 [0x410b3e43a2859c2be67068e8a577cb826ae118b966aefb735338538145f7f4df537b4aef9704c535ab8452e191d63654018c91d21046c596b867cb4de060088fd5]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 511 147 [0x916064247fe20774af417c09c662b831f2138488be37b3fa8137c8031d2012c482a7be1709ba426d9009b24409ae489581edfa0bf1403a920c6cd1438130cf4095e425090135909aa6030e57a0902dc1a04ad342d209a64ae4013448133cf4ba504cd2132ccb9e10ccd04c92131c84c52130c83172204c12dc674c24e908ea54,0x2018b2a204fb213e4813dc8f417c788813b04276920064a4025a9009ea42e82f953663813ccf48f7fa457889b38b813ac84e92135c832320133c84bf212cc8047922934098e4027892274ebdfba57e813bc84ed204eb213a4c04e730348881136820a9c904e5302dc08de4031257a407f48f7fa4576e131484bb2128cdd2023b,0x2168140c84d321134820887209a66820ba0854f9ab48af0050f3d20a1a48206824e9824364142c85092020d23b468141c90e4761414bb409fe420bdfa00a064024c9028098027f90aec23e98031a6bb604fd2155e289b1bb1c881a5d22682457007464827796e137cc04d9203ab20c9c83409a242649e812dc84a53047b3040f,0x51b20d2e81464c051720f481a7bf0145485132051124d]) (by decide+kernel)
def stopd7_14:=stops 32 [0x1ba95df2e09ab8420c5d3955df55daefd58841abbeabb5dfaa808357e451cd45f8f4e3538b4ae098f9708d5df8e4145b8963a30cb338742f4ab8260400c5d923a7cd7]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 443 654 [0x96a0928ac463910d32e04586e348b098584284423e087976c2e85c23b2b4eda40d2e9748154c9861789f02f38cd93eade8fe5903513010bb44b468aeac1070b45ba45361441782882282142768a0251eff450490d67dae2ba3e2b23df205b9040d205224c585fb0249b3cb846388351c17124058446309f3618e38c9a095c508,0x102a761d6b4617040c8cac49385310bb78b0690702d4730f0678cb4fb4f0d764f034ec45d0c638bd2bb2206905c31963f18a44bcb4516444e28169829399260d14d5e4995d8c3610282f488cc965783168a4d2c645d145e91214b2936538b7f69b12b281728b381ebe644a2b0b8a8fd5e2ded3ac9b5c0fdac14b7c0dc526]) (by decide+kernel)
def stopd7_15:=stops 32 [0x108b2d30b763052ef8708098b95e9292d216e8c12bd004c5db94e7539b42ad2b8465064c5da3425d3994e5d1625774118b95a9d13954ae098eac317689f880726d7]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 479 162 [0xfa6e415fcc014f305292015ec882371bf9003953360984c07ec814d215f4f4880af6407266067e4270904be40a590af27a4113486c200abe4a35f819e920ad27a50577215d4857324055f30573210883c92038f3033b20ce4c7ffd7c0fa903e64650b855f3d85015c4c15bc815b4c15ac856924159c833720259207c4c0a2d20,0x6cec2c6904ae0082cc38dc41a69069d9147617281bc0d2c91d882c5924691d85d3b01cc981a49042c4902c391abc099c815330463f11fe0d1b16905752361708c7f0207244364161483472026520814c00544934882c192029490b85292d85772391104fc0f80e5cc0d1483433423f08581214748138cc02e72d8098cc0804f7,0xaa42d4900b2e49a0491276169c84dc1f85a5230048d20168cf4860b4242cf90b3a420b3642cc9bb0b2e404de57f8e4048f301024847603015725dba0809f0b22462e40d44dd8058f208c5c27ff4a0682ca922049b0b2661c82e0d21cec2c8921b0a4e405826061bc0834848921d858f208d834f20afc9134090e6eee9034123c,0x13406a642c7906]) (by decide+kernel)
def stopd7_16:=stops 32 [0x214043aa860e19fbc61d94d82182ceed30404808b4093fec3df4290fa43a90da57a4c3c590cb2130ff64004c5e921e29090ff4809cfa42e90aa42695caf64a0800f97]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 294 585 [0xb92216dc85b53d1b089fec189d5f702d9909ee63a4c9c5c41408c02d965c216c493616b4c0d21c3fe16bc8278b65d6164c85ad305952156c8d9d8559c6bf13cb2281b269034103cec9f58b657466962d21b0802c99ad321b04ec813e5b36b8da56d2269740a5a631f8a7eb521b318e052921644852b216ac9088adbeff0b4254,0x5ad2afe9092c5a32ab13c0b524da05a5216f4c9e09e167c8e416f4f40b3a437a76b169ef0b36429f00b324880de2d02cb91682164c84bc1069cf8dd446b00b1e49a27858d3d0b911454b4ba44d21c0ac642af9e9ce7af934b00b7642ca90b626ec10ac261bc4dac827b92ba05]) (by decide+kernel)
def stopd7_17:=stops 3 [0x3a547fa34ddd704bf]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 21 727 [0x16e490af25e05b926ff46d4721b1c]) (by decide+kernel)
def stop_d_7:=((((stopd7_0++stopd7_1)++(stopd7_2++stopd7_3))++((stopd7_4++stopd7_5)++(stopd7_6++(stopd7_7++stopd7_8))))++(((stopd7_9++stopd7_10)++(stopd7_11++stopd7_12))++((stopd7_13++stopd7_14)++(stopd7_15++(stopd7_16++stopd7_17)))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 stopl7_3)) (LA (LA stopl7_4 stopl7_5) (LA stopl7_6 (LA stopl7_7 stopl7_8)))) (LA (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 stopl7_12)) (LA (LA stopl7_13 stopl7_14) (LA stopl7_15 (LA stopl7_16 stopl7_17)))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 89 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 32 [0x4bf844fc02ae6108f44c8397b24bfd628bd9261db1fc12044fc06855dd90808ffa0a27b7bf04bfbdf845fc02ae61132f719092ffa052f66f848c7e7b97f01fcbb77]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 489 92 [0x89a71f1afaee9d44c2ebd241c5ef1ca6c124c5a289e60b3cf3ce2c8ec6a58e5fcf3c7e0ce7fd8466d95985e9face349d717a2cc38a930f1b2b82fbee89e0a11e7be51f7f4813c65b31c87207a28e4a2f50504f1c7cefb832998e0bc6c146704a54e17b9c6c715f2938d209abf053faf1260a078dddd1e0a6fd3c382422bf9d71,0x132b8dd1b1ef87d0b9e359c54dd32932bcea325ea2795c6fa28345082e0b1e0d14160815f89345106730511411b28f05e803378b44f0118b454f5085f746c7b41f42ea3279c0421d49843010caea660a0d161113d1f8e2c57b1f4964c578cfc60497dafe71b13e735ff4818667d23b1e8af846f944bee8bd17a289fafd871efe,0x8760c18ec85a438a27810c5a45261709c50581943b1e0c9cb18a21833]) (by decide+kernel)
def stopd8_1:=stops 32 [0x120f2de9784b47ef29fd2b0f18fde117c01afe0c2fefecf93f9d23dbdf825fdefc22fe015730971232125ffc2de6ba3be7f8c90b7bba3f8247bf08bf80acab9ca3f9404bf]
set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 442 177 [0x9031e10dcf3cf3cf43c1cf83e1bbf0b919cf44664d929f612cb77f3cf38349f0cae17058861b8811f83451de0a2d160a23782c0d1de2d14109651c504f84515148811f89e0a43be3c163c2e0a10c725f430bf44f13cc6392f1c513c72df8e5362d1496787c58ba07ce2f3533b1b3185e73f4eb8b028227953e63e8252f2944f5,0xa2d660a171cd78285c715e0a00cba4cfb60808f5e5c2e8243becf971c9c69f4f8b4115b17b067e8efc67f1986e3818d7e8a3059acbac98b288d98fc4a0a20848ac0447cae12f5e7fa42782b3e5fa4020d141a288c4278cf95dc7d20978a3513d431f461840834978e295d89e436182c78e28a4101fe0f0577]) (by decide+kernel)
def stopd8_2:=stops 32 [0x89f8055e31229fbda1eb0e07f085f9200abbfb987f3147b309fa645c8439121c9fc127e0157245ca7ef4879c7f048f7e117f006bc8308818fe015730971232123cff]
set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 552 200 [0xc10605b1ee2756efe044a411190442410f9178da67fcae170043a421b4f061ae0cbc4f1687ffa02192085ceff5fe02033dfc3f9ff5fcbf807ccc0834820b23fc10390f03e27b00f796c77c10292b81ed213ab2e0080cc410f40fb7c66c69f0804027b877f168dfc700fd98288de15fc1a4081bfa18c40bf801f5238b5d81be04,0xdf7e8afc7f4178d8024b2050acec01249068091c8024524090cf4103cec6c845840904837fe3c9a27dff1e9020f90239210f88235217047a411d92b82333d8d802392008dc89af0046a482e6f004667a022f31e4d13c4f045a4011898f1b1ca011598f086c885a2780822f208b4822b30fc0229340874a7f4044e4200f992eef,0x279209dc8275209cc809c4826f3026720984fff2b8257303ff04a241249048e4136904d66edb04724bf88d54e97e09a482672af6c20de007d490c04ca4131905f88d82612093c824530b4a17e097cf481012e9ffeafae0d0412c9004ae55e57108d78ab9de9c02552361d943ff81a08e140b3be80944c093c81e0d2049a7a091,0x10522425e4760a44c028f31040a3480a1cc43e20a1485c145905124ae0a0cb6760a1c8b4046e4415f178014298f005067a47f0bc7f04f655e0964b72f801409204fe59a0847f04013c9578269240974b642209f491f74ec2e09ec8]) (by decide+kernel)
def stopd8_3:=stops 32 [0x3f63fbdf825fc227e0132ae7987e47f00b9574f43ee3fe9cbe4087d4fef984ec3f21c02aef8831c7f7bf04bfbdf845fc00e55d407bc7f049f8055ee27eb907464c80b57f]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 495 329 [0xe8dd74897dd05413bee436182d3e3938e20c17b05362cf3cf38a1753b1b1225ce60dcce70bb580c475c141ccc1046e3c714722b820320a0dfc67d2c1f493d650844c6836183f04e75a991ab31f13a17030bce5791f6374e0a313c17a4364222bba083450521b368c3e8a399e6a7642a2d31f2682217cb3d78440ce0b28b4a204,0x17232b1ba367757a79e2e033c96233ad60a5d203caec46e3c71410de0c17e833ce022c9d69ce1e243ec31b70efcf5c86632ecfa95c735e1752b8e2bc877d9fae34229c2d5f8f050411b8f1c516820032e82cfb7d046171cd78ad8bdc0fca3bf63f09bac6b94f98232e4317a28b4105e83d046e3c1c6392f51a8da863e8c3013b,0x286bc8ae023e832f0454ec59d60232167591db34219349c525108b9138ffc583c3a]) (by decide+kernel)
def stopd8_4:=stops 32 [0x822928591f26e40c87ea084e093880364ae093f006157781431068fe113f007daaf05882440e330fe10bfb801572cc40a3f824fc011eabc065f804feff9ddfd7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 821 402 [0xdc5d211c0183418507c61821f122185e7ae2321b6d905c17a28345e8e6617733001abe5683519b6ad13c9ccc846a3e909e05e79c57a23e4ff62382208cc7366d942b3556255d45820106ff026f501168a6d15e0032618afa7e064d1b598f58a84a30bb8d671ec583d568351d7520840875f5fd1482e1af520845d7d7e8a39af0,0xe070a92c59c9c52131e8bd0bf59a6b1c7239c5e84ad4a58acbd15b527fb5e85c4ed58b5ad45e22ab52b8b22d44640d1145a8cb24cc107a40789faf2056e7859972940d20895c532cb35e7f39d6a2887ad1f50575c86179c6c8663ec83305d7f66d11f0f82f027af3b128855ebc50d5c9facbb82a0bd223b8f04fd78b041020ac,0xf878bd4ec6d42e332b108627af3cf3b59d29e09eb9f6991ab9e737d6702cf55a20be1f8cd4d54d2d5a78b16c5adabba36764e05d4d358c62d3cc52752564f3d71845909c2c3f4fd162ba538bec71c98dd1b1ed7a17140d62faba18896ad4ae2fab353153d4ba3676602c52f3842835e57467ce6a06fcaf3c3fc3dd6035ed73b8,0xae17f7f267766892e75456b9ae6916293cfd16e9230dcc461f20fd425b09cc98bcabdd1b3b2702ea48acae388b313157f5acb7ac9c5214855a883e6cac4f347c3d6458bd8ada85c6e973d79e72e8d9dff98a5d679cf7c9ce93089f5c036996a50c2dd6642cea5cff431693ae79d5259bf9e7e1f8d4cc65314b5cbdaeb8a4f8a0,0x13cb3c6b08cc94c0d659c9b699e0b3fd6246b2eaf2e64ef4f8cf94d7e58ddaee8d9dcef9199299702c16a579e748573ceaeac15b17b0476563bf08a25723d1629751fcc2eb3c0311bbf746cee74d739be6112b2617188ba1939a49a5993eb167]) (by decide+kernel)
def stopd8_5:=stops 32 [0x21f10e886c7f8652121fe900127f081fe20085c42a2131fe114b485ba302fdebc2024fed02dc301fd4b55de5c1229aabbcb844a08c91d100b0d7]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 631 125 [0x240dd987d1f5093e42e3657093a424d909327b024b9092a60a06da606064164908764203988010b9037245e0fa84932173b2b84912123c848d2dc170916409127b823f9084243912b830120b1c843921014c04852120c82af2deff036e6142409823f90e3317847d2171b81a1905fe4162918ae11ec8bfc0da9023c908ee7b85,0x50984af212b4847120451212ec84b92031b202cf212dc84b52043d21094840f20fa4822d25c0df9096642589ec1ed9076a41d29072240bb902b6409795095e42569046c24b90912620227909564254906ae41a4981816692b84a7240a4482792022b25c3f84a52128cf60f64838f36fc50942424a9ba76060a41659881399043,0xc82d3210fc84292105483eb208bc97038641ee9076e41d39072640bc902be409895b33095e4256909b2426b909aa4269909a2426796c82579095a425098240902399a06de419c9818e981689084e4209901589aff85c0e0902ba454ec266909964ae132484c721314b7509836130cc3bf171826092bb7d208224097e4b84bd21,0xe64113c2589110278909de404276909d6409d2435e008c4a7fe9d804af30d0278ebfd7b612b4abc07c416b9e81394f63945c00e39e89e2af222009ce5b35e13948236129c82d5209f483d02529e911dc7834123c6c25193b378138c825722038a441b02e40fc7603df3e261f6a63be138495c26f909ba426d92e11d4845320c7,0x642417091b069427881652047c8abc8027b96c26898f4689e133c9051101cf304f9246f03a2408e909ce427b94f009924104ec16e91b207a011720131c8b457804e721314c0dc492f6c7a479d88246f039a408a910098241a04bf22d04025e91c378e04b728d016c909ca425a905b6427a9009d240425990889791d8cdc47f09,0x137c83409ba4735e38136c8b411c09aa7a413f48afa7c27d9268d84d3236af1ef1f105be7bcaf0]) (by decide+kernel)
def stop_d_8:=((stopd8_0++(stopd8_1++stopd8_2))++(stopd8_3++(stopd8_4++stopd8_5)))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA stopl8_3 (LA stopl8_4 stopl8_5)))
def stop_x_8:=toC256 stop_d_8
def stop_d_9:=stops 27 [0x14b3fbbf0414d3fbbf087f0057300fb17011e1305c087038460488240b91201e1e00c158141a00a7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nx:=stop_x_8) (stoph 818 92 [0x294f5f9727a7059f3bf3a747e13c798c2eb4a4daf648991a6a5798119a95c2f0a34e0a084279078d0cec6f0cc942e469d789c54415d4e4cc9fa4f63eb1e0a2fcae3746f1fec6935e85d48331d4c5f95fa2a7ae3e0ade6f2608302d8bfb1bcd7a1759d4c105fad986f814af2327a70529c9ca3c545ec56d60cc150ba8be61d9d7,0xe23d2949c41c209b598bf1fb53d7a85caebd8d8ce438a07abd42e5756cec2f38292ce57557cf39db64337f8d24dbcc64ce721c503f5ea172baf63747a8ce0b967d66392a7cbc0f20861973d3e820c0b71fd8bf24fb4cf4ce93057ea570b8291384e08a5c3d7b15b67caea6c99715b17b30cd4159f33cc7532e28cb38d713c67e,0x85ebced85e705579ddd11f19ddfb66f873b134f2af3f4942a962a1750b058ebe32ce7af138a882934b299623045cae0a79cbf04f94c3ee8de3fda3e4d2eb8532c2eaafd71cc17a570a4d2cc83d7b15b509c5b3e27798522ebce5c56c5ec141b1f19f823d65ebc1e9c7c297527a7052bf42e7636542fa110b9866268fc9f39ebc,0x84eaf0dc5eff5ffa307b0fbf18f39c44d55e7997ff39fb3816452c905936b2897385e1b207af3b34ff03e30a6575a64e94f5f8e65fdce7ec8659cfd679e79e777e791f0e3f989a19a49ac9b39cf3b39dbf813953a33a9337fa673cfca7de6412c8a5a828943830fa633273e76e79262769a3e44aebebd42e373f64fd2083c57a,0x2d304720f3c57af2bace5c7f904fa74f9c732f94cb912b37d64bac9c5950b2b96af0ee5eff5ff3ced96ff5fe046640926ce73b98cc98d29e99c1721964cad3cab5abcecaeb3b66fac73c617252b]) stop_cfg stop_l_8 rfl (by decide+kernel)
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 22 92 [0x279e70509e7279c9e75f39e76739e7]) stop_cfg stop_l_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 2569360248513495176
def wit : Circuit := ⟨[⟨.and,[2,4]⟩,⟨.or,[1,6]⟩,⟨.or,[6,5]⟩,⟨.and,[0,1]⟩,⟨.and,[7,5]⟩,⟨.not,[10]⟩,⟨.and,[9,3]⟩,⟨.and,[3,11]⟩,⟨.and,[7,0]⟩,⟨.and,[8,13]⟩,⟨.or,[15,14]⟩,⟨.not,[12]⟩,⟨.and,[17,16]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 28) (p1 := 60) (p2 := 61) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133838__k13

theorem PEqualNP.Outside.V_meta_133838__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2569360248513495176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2569360248513495176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133838__k13.upper, PEqualNP.Outside.V_meta_133838__k13.lower⟩
