import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128666__k13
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
def w0:=0xcccccccccccccccc
def w1:=0xf0f0f0f0f0f0f0f0
def w2:=0xaaaaaaaaaaaaaaaa
def w3:=0xffff0000ffff0000
def w4:=0xff00ff00ff00ff00
def w5:=0xffffffff00000000
def w6:=0xfffff0f0fffff0f0
def w7:=0xa0a0a0a0a0a0a0a
def w8:=0xff000000ff00
def w9:=0xffffffffffff0000
def w10:=0xffffaaaaffffaaaa
def w11:=0xf000f000f000f00
def w12:=0x5500550055005500
def w13:=0xfff0fff0fff0fff0
def w14:=0xaaaa0000aaaa
def w15:=0xfcfcfcfcfcfcfcfc
def w16:=0xfafafafafafafafa
def w17:=0xaaaaa0a0aaaaa0a0
def w18:=0x2222222222222222
def w19:=0xaa00aa00aa00aa00
def w20:=0xffff00000000
def w21:=0xc0c0c0c0c0c0c0c
def w22:=0xffffccccffffcccc
def w23:=0xffffa0a0ffffa0a0
def w24:=0xa0a0a0a0a0a0a0a0
def w25:=0x3030303030303030
def w26:=0x5555505055555050
def w27:=0xfffff0f0ffff0000
def w28:=0xffff3030ffff3030
def w29:=0xa0a00000a0a
def w30:=0xffffffffaaaaaaaa
def w31:=0xf0f0f0f00000000
def w32:=0xffffaa00ffffaa00
def w33:=0xcccc0000cccc
def w34:=0x3300330033003300
def w35:=0x8888888888888888
def w36:=0xc0c0c0c0c0c0c0c0
def w37:=0x550000005500
def w38:=0xfff00000fff0
def w39:=0x5555555500000000
def w40:=0xcececececececece
def w41:=0xffff0a0affff0a0a
def w42:=0xffff5500ffff5500
def w43:=0x5050505050505050
def w44:=0xf0f0fafaf0f0fafa
def w45:=0xffffff00ffffff00
def w46:=0xff00ff00
def w47:=0xaaaaffaaaaaaffaa
def w48:=0xf5f0f5f0f5f0f5f0
def w49:=0xff005500ff005500
def w50:=0xf0f0f0f0f0f0000
def w51:=0xf0fff0ff00000000
def w52:=0xffccffccffccffcc
def w53:=0xfffffafafffffafa
def w54:=0x5f0000005f00
def w55:=0xf0f0f0f0a0a0a0a
def w56:=0x55ff55ff00000000
def w57:=0xf0f00000f0f0
def w58:=0xf0f0a0a0f0f0a0a
def w59:=0x3330333033303330
def w60:=0xaaaaaaaa00000000
def w61:=0xeeeeeeeeeeeeeeee
def w62:=0xcfcccfcccfcccfcc
def w63:=0xf2f2f2f2f2f2f2f2
def w64:=0xaaaaaaaa
def w65:=0xf0000000f00
def w66:=0xaa00aa00aa00aa
def w67:=0x55005f0055005f00
def w68:=0xa0aaa0aaa0aaa0aa
def w69:=0xfff0f5f0fff0f5f0
def w70:=0xfffffffff0f0f0f0
def w71:=0xcfcc0000cfcc
def w72:=0x8a8a8a8a8a8a8a8a
def w73:=0xfaf0faf0faf0faf0
def w74:=0xff00ff0000000000
def w75:=0xffff0f00ffff0f00
def w76:=0xaa00aa00ff00ff00
def w77:=0xafaaafaaafaaafaa
def w78:=0xfffffcfcfffffcfc
def w79:=0xffffffff0f000f00
def w80:=0xffffffffaa00aa00
def w81:=0xf000000ff00
def w82:=0xf0f0c0c0f0f0c0c
def w83:=0x5f005f005f005f00
def w84:=0xffff0c0cffff0c0c
def w85:=0xfffff0ffffff0000
def w86:=0xffff0000aaaa
def w87:=0x88aa88aa88aa88aa
def w88:=0xaa00aa00aa00ff00
def w89:=0xcc00cc00cc00cc00
def w90:=0xf000f000f000f000
def w91:=0xff00ffaaff00ffaa
def w92:=0xf0f00000000
def w93:=0x5f5f00000000
def w94:=0xaa000000aa00
def w95:=0x5555555555550000
def w96:=0xf0f0f0f000000000
def w97:=0xf0f0fff0f0f0fff0
def w98:=0xffffffff0000ff00
def w99:=0xffffffffffffa0a0
def w100:=0xffcc0000ffcc
def w101:=0x2a2a2a2a2a2a2a2a
def w102:=0xf500f500f500f500
def w103:=0xf5f5f5f5f0f0f0f0
def w104:=0xffffa0f0ffffa0f0
def w105:=0xa0a0000aaaa
def w106:=0xf0c0f0c0f0c0f0c
def w107:=0x4444444444444444
def w108:=0x55ff55ff55ff0000
def w109:=0x5a5a5a5a5a5a5a5a
def w110:=0xffff55ffffff0000
def w111:=0xffffffffaaaaa0a0
def w112:=0x202020202020202
def w113:=0xa000a000a000a00
def w114:=0x55555f5f00000000
def w115:=0x888a888a888a888a
def w116:=0xc4c4c4c4c4c4c4c4
def w117:=0xf3f0f3f0f3f0f3f0
def w118:=0xf8f8f8f8f8f8f8f8
def w119:=0xff00ff0055005500
def w120:=0xffff5050ffff5050
def w121:=0xffff5555ffff0000
def w122:=0xffffaaaaffff0000
def w123:=0xfffff0ff00000000
def w124:=0xf0f00000a0a
def w125:=0xfafa0000fafa
def w126:=0xcc00cc00cc00cc
def w127:=0x55555555aaaaaaaa
def w128:=0xa0f0a0f0a0f0a0f0
def w129:=0xcccceeeecccceeee
def w130:=0xf0f05050f0f05050
def w131:=0xf0fff0fff0ff0000
def w132:=0xfffff5f0fffff5f0
def w133:=0x80a080a080a080a
def w134:=0xaaaa00aaaaaa00aa
def w135:=0xaaaaa0aaaaaaa0aa
def w136:=0xaaaaafaaaaaaafaa
def w137:=0xbbaabbaabbaabbaa
def w138:=0xf0f0f0f0fafafafa
def w139:=0xff00aa00ff00aa00
def w140:=0xff0aff0aff0aff0a
def w141:=0xfff00000fff00000
def w142:=0xffff0000ffffaaaa
def w143:=0xffff2222ffff2222
def w144:=0xffff55ff00000000
def w145:=0xfffff000fffff000
def w146:=0xfffffafaffffaaaa
def w147:=0xffffffa0ffffffa0
def w148:=0xffffffffffffaaaa
def w149:=0xfffffffffffff0f0
def w150:=0xff00
def w151:=0xf0f0f0f0
def w152:=0x55ff00000000
def w153:=0xaa000000ff00
def w154:=0xaaa0aaa0aaa0aaa
def w155:=0xf000f0a0f000f0a
def w156:=0x5f5f5a5a5f5f5a5a
def w157:=0x7700770077007700
def w158:=0xaaaa0a0aaaaa0a0a
def w159:=0xaaaaaaaaaaaa0000
def w160:=0xcccc0000cccc0000
def w161:=0xccff0000ccff0000
def w162:=0xf0f0f0f0a0a0a0a0
def w163:=0xf0f0f5f0f0f0f5f0
def w164:=0xf0f0faf0f0f0faf0
def w165:=0xfaaafaaafaaafaaa
def w166:=0xfafafafaf0f0f0f0
def w167:=0xfcf0fcf0fcf0fcf0
def w168:=0xff00f000ff00f000
def w169:=0xffffc0c0ffffc0c0
def w170:=0xfffff0f000000000
def w171:=0xfffff0f0aaaaa0a0
def w172:=0xffffffff00000f00
def w173:=0xfffff0f0
def w174:=0xc0c00000c0c
def w175:=0xf00ff00ff00
def w176:=0x222200002222
def w177:=0xff00aaaaffaa
def w178:=0xffff0000aa00
def w179:=0x500050005000500
def w180:=0xa0a0f0a0a0a0f0a
def w181:=0xa0a0f0f0a0a0a0a
def w182:=0xa0a5f0a0a0a5f0a
def w183:=0xa0afafa0a0afafa
def w184:=0xf000f00ff00ff00
def w185:=0xf00afaa0f00afaa
def w186:=0xf0f0f0f0f0f0a0a
def w187:=0x55555a5a55555a5a
def w188:=0x5f5f5f5f00000000
def w189:=0x5f5f5f5f5f5f0000
def w190:=0xa0a0aaa0a0a0aaa0
def w191:=0xa2a2a2a2a2a2a2a2
def w192:=0xaaaa2222aaaa2222
def w193:=0xaaaa8888aaaa8888
def w194:=0xaaaaa0a0aaaaaaaa
def w195:=0xaaaaafafaaaaaaaa
def w196:=0xaaaaffffaaaaaaaa
def w197:=0xcccc4444cccc4444
def w198:=0xddccddccddccddcc
def w199:=0xecececececececec
def w200:=0xfa00fa00fa00fa00
def w201:=0xfafafafaaaaaaaaa
def w202:=0xffccff00ffccff00
def w203:=0xfff05550fff05550
def w204:=0xffff00ff00000000
def w205:=0xffff3300ffff3300
def w206:=0xffff5f00ffff5f00
def w207:=0xffffaaaa00000000
def w208:=0xffffffff0000aaaa
def w209:=0xffffffffa0a0a0a0
def w210:=0xffffaaaa
def w211:=0xa0aaaaaaaaa
def w212:=0x555500000000
def w213:=0xcece0000cece
def w214:=0xf5f00000f5f0
def w215:=0xffff00000f00
def w216:=0xa000a000a000a
def w217:=0xf000f000f000f0
def w218:=0x808080808080808
def w219:=0xa0a0a0a0a0a0000
def w220:=0xa0a0a0aaaaaaaaa
def w221:=0xa0acece0a0acece
def w222:=0x30f030f030f030f0
def w223:=0x3333000033330000
def w224:=0x3333303033333030
def w225:=0x3b0a3b0a3b0a3b0a
def w226:=0x4c4c4c4c4c4c4c4c
def w227:=0x5555555555555050
def w228:=0x55ff000055ff0000
def w229:=0x7770777077707770
def w230:=0xaa00aa0055005500
def w231:=0xaaaaaaaa0a0a0a0a
def w232:=0xaaaaaaaaaaaaa0a0
def w233:=0xaaaaaaaafafafafa
def w234:=0xaaffa0f0aaffa0f0
def w235:=0xaf00af00af00af00
def w236:=0xafafafafaaaaaaaa
def w237:=0xdcdcdcdcdcdcdcdc
def w238:=0xf0f0a0a0f0f0a0a0
def w239:=0xf0f0c0c0f0f0c0c0
def w240:=0xf0f0f0f0f0f00000
def w241:=0xf0f0fffff0f0f0f0
def w242:=0xf5f5f5f5f5f50000
def w243:=0xf5f5f5f5f5f5f0f0
def w244:=0xf7f0f7f0f7f0f7f0
def w245:=0xfcccfcccfcccfccc
def w246:=0xff88ff88ff88ff88
def w247:=0xffff0000fffff0f0
def w248:=0xffff0808ffff0808
def w249:=0xffff55ff00005500
def w250:=0xffff8888ffff8888
def w251:=0xffffa0aaffffa0aa
def w252:=0xfffffafaaaaaaaaa
def w253:=0xffffffff0000aa00
def w254:=0xffffffff0a0a0a0a
def w255:=0xffffffffffffaa00
def w256:=0xaaaa
def w257:=0xa0a0a0a
def w258:=0xfafafafa
def w259:=0x303000003030
def w260:=0x505000005050
def w261:=0x55550000aaaa
def w262:=0x5a5a00005a5a
def w263:=0x8a8a00008a8a
def w264:=0xa0a00000a0a0
def w265:=0xaa00aaaaaaaa
def w266:=0xaaaa00000000
def w267:=0xafaf0000aaaa
def w268:=0xf0ff00000000
def w269:=0xf7f00000f7f0
def w270:=0xfcfc0000fcfc
def w271:=0xff0000000000
def w272:=0xff0000005500
def w273:=0xa0a0a000a0a0a
def w274:=0xff55ff00000000
def w275:=0x505050500000000
def w276:=0x505050505050000
def w277:=0xa0a0a0a00000000
def w278:=0xa0a0a0a0a0aaaaa
def w279:=0xa0a0a0a0a0aff0a
def w280:=0xa0aaa0a0a0aaa0a
def w281:=0xace0ace0ace0ace
def w282:=0xf0005000f000500
def w283:=0xf000f000f00ff00
def w284:=0xf00ffff0f000f00
def w285:=0xf0f05000f0f0500
def w286:=0xf0f0a000f0f0a00
def w287:=0xf0f0a0a0f0f0000
def w288:=0x1100110011001100
def w289:=0x2a222a222a222a22
def w290:=0x3302330233023302
def w291:=0x33cc33cc33cc33cc
def w292:=0x3b3a3b3a3b3a3b3a
def w293:=0x5050555050505550
def w294:=0x50f050f050f050f0
def w295:=0x55005f0055005500
def w296:=0x5500ff0055005500
def w297:=0x5544554455445544
def w298:=0x5555000055550000
def w299:=0x5555505055550000
def w300:=0x55555050fffff0f0
def w301:=0x5555555500005500
def w302:=0x5555555550505050
def w303:=0x5555aaaa5555aaaa
def w304:=0x5555ff550000ff00
def w305:=0x5f0f5f0f5f0f0000
def w306:=0x5f5f5f005f5f5f00
def w307:=0x7070707070707070
def w308:=0x8f888f888f888f88
def w309:=0xa0a0a0a0aaaaaaaa
def w310:=0xa0a0afa0a0a0afa0
def w311:=0xa0a0ffa0a0a0ffa0
def w312:=0xaa00af00aa00af00
def w313:=0xaa00ffffaa00aa00
def w314:=0xaa0aaa0aaa0aaa0a
def w315:=0xaa22aa22aa22aa22
def w316:=0xaa88aa88aa88aa88
def w317:=0xaaaa0000aaaa0000
def w318:=0xaaaa0000aaaaaaaa
def w319:=0xaaaa55aaaaaa55aa
def w320:=0xaaaaa0a0aaaa0000
def w321:=0xaaaaa0a0fffff0f0
def w322:=0xaaaaaaaa0000aa00
def w323:=0xaaaaaaaaa0a0a0a0
def w324:=0xaaaaaaaaaaaa00aa
def w325:=0xaaaaaaaaaaaaffaa
def w326:=0xaaaafafaaaaafafa
def w327:=0xc0c0eaeac0c0eaea
def w328:=0xc0ccc0ccc0ccc0cc
def w329:=0xccc0ccc0ccc0ccc0
def w330:=0xcccc0c0ccccc0c0c
def w331:=0xccccc0c0ccccc0c0
def w332:=0xcccccececccccece
def w333:=0xcf00cf00cf00cf00
def w334:=0xd0d0d0d0d0d0d0d0
def w335:=0xdd00dd00dd00dd00
def w336:=0xeaeaeaeaeaeaeaea
def w337:=0xee00ee00ee00ee00
def w338:=0xeecceecceecceecc
def w339:=0xeeeececeeeeecece
def w340:=0xf0f000f0f0f000f0
def w341:=0xf0f0f0f0f0f0fff0
def w342:=0xf0f0f5f5f0f0f0f0
def w343:=0xf0ffa0aaf0ffa0aa
def w344:=0xf5f0fff0f5f0fff0
def w345:=0xf5f5c4c4f5f5c4c4
def w346:=0xf5f5f5f500000000
def w347:=0xfafaf0f0fafafafa
def w348:=0xfafaf0fafafaf0fa
def w349:=0xfafafafa00000000
def w350:=0xfafafafafafa0000
def w351:=0xfafafafafafaf0f0
def w352:=0xff000000ff000000
def w353:=0xff000f00ff000f00
def w354:=0xff007500ff007500
def w355:=0xff00aa00ff00ff00
def w356:=0xff00f500ff00f500
def w357:=0xff00ff0000005500
def w358:=0xffa0ffa0ffa0ffa0
def w359:=0xffaaffa0ffaaffa0
def w360:=0xffaaffaaffaaffaa
def w361:=0xffcc0000ffcc0000
def w362:=0xfff0fffafff0fffa
def w363:=0xffff000affff000a
def w364:=0xffff0f0fffff0000
def w365:=0xffff555500000000
def w366:=0xffff5555ffffaaaa
def w367:=0xffffaaaaffffa0a0
def w368:=0xffffaaffaaaaaaaa
def w369:=0xffffafaaffffafaa
def w370:=0xffffc4c4ffffc4c4
def w371:=0xffffceceffffcece
def w372:=0xfffff5f5fffff0f0
def w373:=0xfffffaf0fffffaf0
def w374:=0xfffffafafffff0f0
def w375:=0xfffffffffafafafa
def w376:=0xffffffffff00aa00
def w377:=0xffffffffffff0f00
def w378:=0xa0affffaaaa
def w379:=0xaaa00000aaa
def w380:=0xf0ffffff0f0
def w381:=0x5555ffffaaaa
def w382:=0x5f0f00000000
def w383:=0x888800008888
def w384:=0xa0aa0000a0aa
def w385:=0xa0f00000a0f0
def w386:=0xaa00ff00ff00
def w387:=0xaa0a0000aa0a
def w388:=0xaaaa00000a0a
def w389:=0xaaaa0000fafa
def w390:=0xaaaaf0f0fafa
def w391:=0xafaa0000afaa
def w392:=0xcf000000cf00
def w393:=0xf0000000f000
def w394:=0xf2f20000f2f2
def w395:=0xfaaa0000faaa
def w396:=0xfaf00000faf0
def w397:=0xfafa0000aaaa
def w398:=0xff0f00000000
def w399:=0xfffc0000fffc
def w400:=0xffff0000a0a0
def w401:=0xffff0000f0f0
def w402:=0xaa0aaa00aa0aaa
def w403:=0xaaa0aa00aaa0aa
def w404:=0xcc000000cc0000
def w405:=0xff000000ff0000
def w406:=0x202323202023232
def w407:=0x300030003000300
def w408:=0x5050505fafafafa
def w409:=0x808c8c80808c8c8
def w410:=0x8aa08aa08aa08aa
def w411:=0xa000a000a00ff00
def w412:=0xa000a00ff00ff00
def w413:=0xa020a020a020a02
def w414:=0xa0a2a2a0a0a2a2a
def w415:=0xa0aaaaa0a0a0a0a
def w416:=0xc0c0e0e0c0c0e0e
def w417:=0xc0caeae0c0caeae
def w418:=0xccc0ccc0ccc0ccc
def w419:=0xf002f220f002f22
def w420:=0xf005f000f005f00
def w421:=0xf080f080f080f08
def w422:=0xf0a0f0a0f0a0f0a
def w423:=0xf0f05050f0f0000
def w424:=0xf0f0a0affffaaaa
def w425:=0xf0f0f0f00000a0a
def w426:=0xf0f0f0f00000f00
def w427:=0xf0f0f0f0000ff00
def w428:=0xf0f0f0f0a0a0000
def w429:=0xf0f3c3c0f0f3c3c
def w430:=0xf0f5a5a0f0f5a5a
def w431:=0xf0f5f0a0f0f5f0a
def w432:=0xf0f5f5f00000000
def w433:=0xf0fff0f00000000
def w434:=0xfff0aaa0fff0aaa
def w435:=0x2200220022002200
def w436:=0x22222a2a22222a2a
def w437:=0x2222f2f22222f2f2
def w438:=0x2a2a2f2a2a2a2f2a
def w439:=0x3030323230303232
def w440:=0x3030baba3030baba
def w441:=0x3232323232323232
def w442:=0x3300ff003300ff00
def w443:=0x3333222233332222
def w444:=0x3c3c3c3c3c3c3c3c
def w445:=0x3f003f003f003f00
def w446:=0x3f003f2a3f003f2a
def w447:=0x3f0c3f0c3f0c3f0c
def w448:=0x50ff50ff50ff0000
def w449:=0x5454545454545454
def w450:=0x55005f005500ff00
def w451:=0x55005f0a55005f0a
def w452:=0x5500f5f05500f5f0
def w453:=0x5555005055550050
def w454:=0x5555050055550500
def w455:=0x5555050555550000
def w456:=0x5555500055555000
def w457:=0x55555f5f55550000
def w458:=0x55ff50f055ff50f0
def w459:=0x5f005f0055005500
def w460:=0x5f0a5f0a5f0a5f0a
def w461:=0x5f5f4c4c5f5f4c4c
def w462:=0x7500750075007500
def w463:=0x8822882288228822
def w464:=0xa0a0f0f0a0a0a0a0
def w465:=0xa0a0ffffa0a0a0a0
def w466:=0xa8a8a8a8a8a8a8a8
def w467:=0xa8aaa8aaa8aaa8aa
def w468:=0xaa005500aa005500
def w469:=0xaa00af00aa00ff00
def w470:=0xaa00faf0aa00faf0
def w471:=0xaa00ff00aa00ff00
def w472:=0xaaaa0a00aaaa0a00
def w473:=0xaaaa0a0aaaaa0000
def w474:=0xaaaa0aaaaaaa0aaa
def w475:=0xaaaa8a8aaaaa8a8a
def w476:=0xaaaaa000aaaaa000
def w477:=0xaaaafaaaaaaafaaa
def w478:=0xaaaaffa0aaaaffa0
def w479:=0xaafaaafaaafaaafa
def w480:=0xb0b0b0b0b0b0b0b0
def w481:=0xbabababababababa
def w482:=0xc4cec4cec4cec4ce
def w483:=0xcc00cccccc00cccc
def w484:=0xcc0ccc0ccc0ccc0c
def w485:=0xcccccc00cccccc00
def w486:=0xccccfcfcccccfcfc
def w487:=0xccceccceccceccce
def w488:=0xccfcccfcccfcccfc
def w489:=0xce0ace0ace0ace0a
def w490:=0xcecccecccecccecc
def w491:=0xcf00cf8acf00cf8a
def w492:=0xcfcf8a8acfcf8a8a
def w493:=0xd500d500d500d500
def w494:=0xe0e0e0e0e0e0e0e0
def w495:=0xeeaaeeaaeeaaeeaa
def w496:=0xeeeeececeeeeecec
def w497:=0xf000faaaf000faaa
def w498:=0xf0f00000f0f0f0f0
def w499:=0xf0f05a5af0f05a5a
def w500:=0xf0f0f0f0f0f0a0a0
def w501:=0xf0f0f0f0f0f0fafa
def w502:=0xf0f0f2f2f0f0f2f2
def w503:=0xf0f0fafa0000aaaa
def w504:=0xf0f0fcfcf0f0fcfc
def w505:=0xf0f0fff00000ff00
def w506:=0xf0fcf0fcf0fcf0fc
def w507:=0xf300f300f300f300
def w508:=0xf3c0f3c0f3c0f3c0
def w509:=0xf5c4f5c4f5c4f5c4
def w510:=0xf5f5f5f50a0a0a0a
def w511:=0xf5fff5ff00000000
def w512:=0xf5fff5fff5ff0000
def w513:=0xf700f700f700f700
def w514:=0xf702f702f702f702
def w515:=0xfa00fa00fa00ff00
def w516:=0xfa00fa00ff00ff00
def w517:=0xfafaaaaafafafafa
def w518:=0xfafaaafafafaaafa
def w519:=0xfafaf2f2fafaf2f2
def w520:=0xfafaf8f8fafaf8f8
def w521:=0xfafafafa0a0a0a0a
def w522:=0xfafafafafafaaaaa
def w523:=0xfafffaff00000000
def w524:=0xfafffafffaff0000
def w525:=0xfcfcfefefcfcfefe
def w526:=0xfdccfdccfdccfdcc
def w527:=0xff005f00ff005f00
def w528:=0xff005f0aff005f0a
def w529:=0xff00a000ff00a000
def w530:=0xff00ff00f500f500
def w531:=0xff00ff00ff005500
def w532:=0xff00ff0aff00ff0a
def w533:=0xff00ff8aff00ff8a
def w534:=0xff00ffccff00ffcc
def w535:=0xff00fff0ff00fff0
def w536:=0xff08ff08ff08ff08
def w537:=0xff0cff0cff0cff0c
def w538:=0xff2aff2aff2aff2a
def w539:=0xff307530ff307530
def w540:=0xff30ff30ff30ff30
def w541:=0xff8aff8aff8aff8a
def w542:=0xffaaafaaffaaafaa
def w543:=0xffaafaaaffaafaaa
def w544:=0xffc0d5c0ffc0d5c0
def w545:=0xffc0ffc0ffc0ffc0
def w546:=0xfff0ddd0fff0ddd0
def w547:=0xfff0faf0fff0faf0
def w548:=0xfffcfffcfffcfffc
def w549:=0xffff00f0ffff00f0
def w550:=0xffff0500ffff0500
def w551:=0xffff0a00ffff0a00
def w552:=0xffff0a0affffaaaa
def w553:=0xffff0aaaffff0aaa
def w554:=0xffff4c4cffff4c4c
def w555:=0xffff50f0ffff50f0
def w556:=0xffff55550000aaaa
def w557:=0xffff5555ffff5050
def w558:=0xffff5a5affff5a5a
def w559:=0xffff5f00ffff5500
def w560:=0xffff5f0affff5f0a
def w561:=0xffff5f5f00000000
def w562:=0xffff5f5fffff0000
def w563:=0xffffa0a0ffffaaaa
def w564:=0xffffaaaa0f0f0a0a
def w565:=0xffffaaaaffff0a0a
def w566:=0xffffaaaafffffafa
def w567:=0xffffaafaffffaafa
def w568:=0xffffaf00ffffaf00
def w569:=0xffffececffffecec
def w570:=0xfffff0f055555050
def w571:=0xfffff0f0fffffafa
def w572:=0xfffff0fff0f0f0f0
def w573:=0xfffff2f2fffff2f2
def w574:=0xfffff500fffff500
def w575:=0xfffff5a0fffff5a0
def w576:=0xfffff5f5aaaaa0a0
def w577:=0xfffff5f5f0f0f0f0
def w578:=0xfffff8f8fffff8f8
def w579:=0xfffffa00fffffa00
def w580:=0xfffffaaafffffaaa
def w581:=0xffffff30ffffff30
def w582:=0xffffffff0000a0a0
def w583:=0xffffffff05000500
def w584:=0xffffffff0a000a00
def w585:=0xfffffffff0f000f0
def w586:=0xfffffffff0f0a0a0
def w587:=0xffffffffffff00f0
def w588:=0xffffffffffffa0f0

def s0_T : Nat := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1:=[[w61,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2:=[[w18,w0,w1],[w107,w2,w1],[w2,w61,w1],[w0,w61,w1],[w61,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [0x10432]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 13599952493558414524
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,128]
def s1_QM : List Nat := [1,2,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w226,w1],[w307,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w107,w0,w1],[w43,w0,w1],[w35,w0,w1],[w24,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x1302]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w0,w494],[w237,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w18,w0,w1],[w43,w0,w1],[w24,w0,w1],[w0,w61,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x1203]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_d_2:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 13744632839234567870
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,128]
def s4_QM : List Nat := [1,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 6 2 4 1365 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1:=[[w107,w16],[w43,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w107,w2,w1],[w43,w2,w0],[w2,w0,w16],[w2,w61,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [0x1010]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w2,w0,w1]]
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
def s5_d_2:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 10995706271387654296
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,128]
def s6_QM : List Nat := [1,2,4,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1:=[[w441,w2],[w449,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2:=[[w25,w2,w0],[w43,w2,w0],[w2,w0,w16],[w2,w0,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [786]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1880844493789993498
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16]
def s7_QM : List Nat := [1,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1:=[[w2,w480],[w336,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2:=[[w25,w2,w1],[w107,w2,w1],[w2,w36,w1],[w2,w61,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [531]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12680078233500692472
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(3,0,1)]),(1,[(3,0,2)]),(0,[(0,0,1),(3,3,2)]),(0,[(0,0,2),(3,3,1)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,8192,32768]
def s8_QM : List Nat := [1,2,4,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 12 12 31 11 5 32 1162219258676257 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,16,12,13,14,15,17,18,19,20,2,3,4,5,6],[7,8,9,10,11,21,22,23]]
def s8_d_3:=[[w294,w2,w0,w4],[w83,w2,w0,w1],[w68,w0,w1,w4],[w314,w0,w1,w4],[w2,w0,w90,w13],[w2,w0,w1,w358],[w2,w0,w73,w4],[w479,w0,w1,w4],[w77,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x8b9b]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 9 = s8_d_3.length := rfl
def s8_d_4:=[[w66,w2,w0,w1,w4],[w217,w2,w0,w1,w4],[w7,w2,w0,w1,w4],[w11,w2,w0,w1,w4],[w43,w2,w0,w1,w4],[w12,w2,w0,w1,w4],[w24,w2,w0,w1,w4],[w19,w2,w0,w1,w4],[w2,w0,w90,w1,w4],[w2,w0,w1,w16,w4],[w2,w0,w1,w4,w360],[w2,w0,w1,w4,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 9) (nx := s8_x_3) (decHints s8_P 42 [0x2b01015a10016910,0x10b47017b3b016b,0x1105b104b2011b38,32]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 12 = s8_d_4.length := rfl
def s8_d_5:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 12) (nx := s8_x_4) (decHints s8_P 24 [0x73bb925ab8011e0,0x64cba0e012e010]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 215050163612025596
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,64,128,512]
def s9_QM : List Nat := [1,2,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x8e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 9851774511022115000
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,128,2048,32768]
def s10_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 166072770328658510
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,64,512]
def s11_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_3:=[[w126,w2,w0,w1],[w7,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 4 [0x2130]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 11229897025478237144
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3689348814741910323,3,[3,2,0],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,4,[3,0,1],true),(18374966859414961920,4,[2,1,0],true),(6148914691236517205,3,[2,3,1],false),(3689348814741910323,3,[3,2,0],false),(1085102592571150095,3,[0,3,1],false),(71777214294589695,3,[1,2,0],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,0,2)]),(1,[(0,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,6,7,8,9,11,12,15],[0,1,2,5,10,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,64,128,256,512,2048,4096,32768]
def s12_QM : List Nat := [1,2,4,32,1024,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 8 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4,5,8,9,11,12,13,14,10,15,16,17],[18,19,20,28,6,7,21,22,23,24,25,26,27,29,30]]
def s12_d_3:=[[w18,w137,w1,w4],[w107,w237,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4:=[[w18,w34,w2,w1,w4],[w18,w2,w89,w1,w4],[w222,w2,w0,w4],[w34,w35,w2,w1,w4],[w107,w43,w0,w1,w4],[w107,w24,w0,w1,w4],[w43,w35,w0,w1,w4],[w83,w2,w0,w1],[w307,w2,w0,w4],[w157,w2,w0,w1],[w128,w2,w0,w4],[w2,w481,w0,w1,w4],[w2,w137,w0,w1,w4],[w2,w0,w333,w1],[w2,w0,w237,w1,w4],[w2,w0,w198,w1,w4],[w2,w0,w336,w1,w4],[w2,w0,w199,w1,w4],[w2,w0,w495,w1,w4],[w2,w0,w338,w1,w4],[w2,w0,w61,w1,w4],[w2,w0,w1,w165,w4],[w2,w0,w1,w245,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 28 [0x4422450701334461,0x10074549b165ab]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 23 = s12_d_4.length := rfl
def s12_d_5:=[[w18,w2,w0,w1,w4],[w25,w2,w0,w1,w4],[w34,w2,w0,w1,w4],[w107,w2,w0,w1,w4],[w43,w2,w0,w1,w4],[w12,w2,w0,w1,w4],[w35,w2,w0,w1,w4],[w24,w2,w0,w1,w4],[w19,w2,w0,w1,w4],[w2,w36,w0,w1,w4],[w2,w89,w0,w1,w4],[w2,w0,w61,w1,w4],[w2,w0,w90,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 23) (nx := s12_x_4) (decHints s12_P 245 [0xe2511240028b0e2,0xe1440300246b2673,0x57b241e0340bb540,0xe135168134004112,0x51134003228b3150,0x40234cb3009a3232,0x3110441e0290b511,0x2125b450e05435db,0x20e02230e25151e1,0xe2324b520e1223b4,0x220232fb200830b0,0x14020e0a22b520e1,0x221e124002321c21,0x30e05113030032eb,0x430e0331173320c2,0x20e32325131e131b,0x40422c2511540042,0x12e0151433c3]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 13 = s12_d_5.length := rfl
def s12_d_6:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 13) (nx := s12_x_5) (decHints s12_P 24 [0xa113b9002b866b0b,0x107b1b115b7004b]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 12298392341016521388
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s13_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 1080317444951510782
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s14_QM : List Nat := [1,256,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 48414434739880108
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,128]
def s15_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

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
def s16_d_3:=[[w2,w0,w1,w4]]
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
def s17_d_3:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 10087091182199671804
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,3,[2,1,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(0,[(1,0,1)]),(1,[]),(1,[(1,0,1)]),(3,[]),(1,[(3,0,2)]),(1,[(1,0,1),(3,0,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,64,128,256,512,2048,32768]
def s18_QM : List Nat := [1,2,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 8 8 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3,4,8,9,5,10,6,7]]
def s18_d_3:=[[w34,w2,w15,w4],[w2,w89,w15,w4],[w2,w0,w167,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 3 [674]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 3 = s18_d_3.length := rfl
def s18_d_4:=[[w34,w2,w0,w1,w4],[w2,w89,w0,w1,w4],[w2,w0,w15,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 3) (nx := s18_x_3) (decHints s18_P 20 [0x24241e2618305903,0x56114]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 17 [0x760e181136e032e0,0x1e157]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 11076772301649779128
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (3689348814741910323,3,[2,3,0],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[3,1,0],true),(3689348814741910323,3,[2,3,0],false),(71777214294589695,3,[0,2,1],false)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(0,[(1,1,2)]),(1,[(1,0,1)]),(0,[(1,1,2),(3,0,3)]),(1,[(1,1,0),(0,2,3)]),(0,[(1,0,2)]),(1,[(3,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,16,32,128,256,2048,4096,32768]
def s19_QM : List Nat := [1,2,4,64,512,1024,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 10 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3,4,5,6,7,10,11,12,13,8,9,14,15],[16]]
def s19_d_3:=[[w297,w0,w1,w4],[w297,w0,w1,w52],[w316,w0,w1,w4],[w316,w0,w1,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 4 [0x7766]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 4 = s19_d_3.length := rfl
def s19_d_4:=[[w66,w2,w0,w1,w4],[w18,w2,w0,w1,w4],[w34,w2,w0,w1],[w2,w0,w61,w1,w4],[w2,w0,w1,w4,w360],[w2,w0,w1,w4,w52],[w2,w0,w1,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 4) (nx := s19_x_3) (decHints s19_P 22 [0x34528a1b1122122b,0x4520e190b0]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 7 = s19_d_4.length := rfl
def s19_d_5:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 7) (nx := s19_x_4) (decHints s19_P 26 [0x300283b21e0190b1,0xe0300a215b4b10e0,0]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 623758066183571624
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,2048]
def s20_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 777445748555516618
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,64,128,512,2048]
def s21_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12608582498477846266
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,15],[0,2,8,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,32768]
def s22_QM : List Nat := [1,4,256,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x7e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12320910682756000508
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 198724365850903234
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,6,7,9],[0,2,3,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,64,128,512]
def s24_QM : List Nat := [1,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 4095 4 12 4096 68736258049 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x5e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 9870352142957185274
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s25_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 12461650318627745008
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s26_QM : List Nat := [1,2,4,8,256,512,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x5e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 10083713430938749936
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(18374966859414961920,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,3,0)]),(1,[(0,0,2),(3,3,1)]),(0,[(3,0,1)]),(1,[(0,0,1)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,256,512,2048,32768]
def s27_QM : List Nat := [1,2,4,8,1024,4096,8192,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 10 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3,4,5,6,7,10,11,12,13,8,9,14,15],[16]]
def s27_d_3:=[[w222,w2,w89,w4],[w222,w2,w0,w4],[w2,w89,w167,w4],[w2,w0,w167,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 4 [0x6677]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 4 = s27_d_3.length := rfl
def s27_d_4:=[[w21,w2,w0,w1,w4],[w11,w2,w0,w1,w4],[w34,w2,w1,w4],[w2,w36,w0,w1,w4],[w2,w89,w0,w1,w4],[w2,w89,w1,w4],[w2,w0,w90,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 4) (nx := s27_x_3) (decHints s27_P 21 [0xb54302b0e20e11b,0x118a225419]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 7 = s27_d_4.length := rfl
def s27_d_5:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 7) (nx := s27_x_4) (decHints s27_P 20 [0xb3b1810b36e032e0,0x9225ba1214]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 12310777428973234904
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,64,128,512,2048,8192,32768]
def s28_QM : List Nat := [1,2,4,32,256,1024,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x5e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 282605188830462956
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2),(1,0,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,32,64,128,256,512]
def s29_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s29_d_3:=[[w2,w1,w245,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [6]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
def s29_d_4:=[[w217,w2,w0,w1,w4],[w11,w2,w0,w1,w4],[w2,w0,w90,w1,w4],[w2,w0,w1,w4,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 12 [0x201340250220]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 4 = s29_d_4.length := rfl
def s29_d_5:=[[w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 4) (nx := s29_x_4) (decHints s29_P 17 [0x7e10e020025e0100,0x7398]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 12226056553340054952
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (18374966859414961920,6,[4,2,1,0],true) := mkSlice (w := 8) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18446462603027742720,5,[3,1,2,0],true) := mkSlice (w := 16) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (6148914691236517205,4,[3,4,1,2],false) := mkSlice (w := 0) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (71777214294589695,4,[0,4,2,1],false) := mkSlice (w := 0) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (3689292520605548544,4,[3,2,0],true) := mkSlice (w := 16) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (1085086035472220160,4,[3,1,0],true) := mkSlice (w := 16) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (280375465148160,4,[2,1,0],true) := mkSlice (w := 8) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (18374686483949813760,4,[1,2,0],true) := mkSlice (w := 24) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (361700864190383365,3,[3,4,1],false) := mkSlice (w := 0) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false),(18374966859414961920,6,[4,2,1,0],true),(3689348814741910323,6,[0,2,4,3],false),(281470681808895,5,[0,1,3,2],false),(18446462603027742720,5,[3,1,2,0],true),(6148914691236517205,4,[3,4,1,2],false),(71777214294589695,4,[0,4,2,1],false),(56294136361779,4,[0,2,3],false),(3689292520605548544,4,[3,2,0],true),(1085086035472220160,4,[3,1,0],true),(280375465148160,4,[2,1,0],true),(18374686483949813760,4,[1,2,0],true),(361700864190383365,3,[3,4,1],false),(14355442858917939,3,[0,4,2],false),(4222189076152335,3,[0,4,1],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(1,[]),(2,[]),(6,[]),(7,[]),(5,[]),(9,[]),(8,[]),(10,[]),(0,[]),(12,[]),(14,[]),(11,[]),(13,[]),(0,[(1,0,1)]),(1,[(1,2,3)]),(0,[(3,0,2)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,1,2)]),(0,[(3,0,3)]),(0,[(3,1,2),(1,4,0)]),(1,[(3,2,3)]),(0,[(3,0,3),(3,4,2)]),(0,[(3,1,2),(3,4,3)]),(0,[(0,0,3)]),(0,[(0,2,3)]),(0,[(3,1,3)]),(1,[(2,2,3)]),(2,[(1,0,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(3,0,2),(1,4,1)]),(0,[(0,0,2),(3,4,3)]),(0,[(2,0,1),(3,1,3)]),(1,[(0,2,3)]),(10,[(3,1,2)]),(2,[(2,0,3)]),(8,[(3,0,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,5,7,8,10,11,13,15,16,17,19,21,23,24,27,29,31],[0,1,2,4,6,9,12,14,18,20,22,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,32,128,256,1024,2048,8192,32768,65536,131072,524288,2097152,8388608,16777216,134217728,536870912,2147483648]
def s30_QM : List Nat := [1,2,4,16,64,512,4096,16384,262144,1048576,4194304,33554432,67108864,268435456,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 39 39 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,4,2,7,5,3,9,8,6,12,11,13,14,15,10],[16,17,22,18,19,20,39,21,42,43,23,24,25,40,44,45],[46,47,26,27,28,30,31,32,34,41,54,33,48,49,50,51],[55,56,60,63,29,35,36,37,38,52,53,57,58,59,61,62],[64,65,66,67,68,69,70,71,72,73]]
def s30_d_4:=[[w303,w468,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 1 = s30_d_4.length := rfl
def s30_d_5:=[[w12,w228,w2,w0,w1],[w12,w2,w0,w161,w1],[w303,w2,w0,w1,w4],[w87,w2,w0,w161,w1,w4],[w87,w2,w0,w1,w4,w205],[w2,w137,w0,w161,w1,w4],[w2,w137,w0,w1,w4,w205],[w2,w198,w61,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 1) (nx := s30_x_4) (decHints s30_P 34 [0x720b0b70b20b9227,0x4bb74470ea2a2722,0x70e27445]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 8 = s30_d_5.length := rfl
def s30_d_6:=[[w14,w298,w2,w0,w1,w4],[w8,w19,w2,w0,w1,w3],[w288,w2,w0,w61,w1,w4,w3],[w288,w2,w0,w1,w4,w3],[w435,w2,w0,w1,w4,w3],[w18,w223,w2,w1,w4,w3],[w18,w12,w2,w0,w1,w4,w3],[w18,w2,w0,w335,w1,w4,w3],[w18,w2,w61,w1,w4,w3],[w34,w12,w2,w0,w1,w3],[w34,w87,w2,w0,w1,w4,w3],[w34,w2,w137,w0,w1,w4,w3],[w34,w2,w0,w161,w1,w4],[w34,w2,w0,w1,w4,w205],[w443,w2,w1,w4,w3],[w12,w19,w2,w0,w1,w3],[w12,w2,w0,w61,w1,w4,w3],[w12,w2,w0,w1,w352,w3],[w228,w19,w2,w0,w1,w4],[w228,w2,w0,w1,w4],[w87,w2,w0,w1,w4,w3],[w19,w2,w0,w61,w1,w4,w3],[w19,w2,w0,w1,w4,w32],[w471,w2,w0,w1,w3],[w317,w2,w0,w1,w4,w10],[w2,w137,w0,w1,w4,w3],[w2,w0,w161,w1,w4],[w2,w0,w335,w1,w4,w3],[w2,w0,w198,w1,w4,w3],[w2,w0,w337,w61,w1,w4,w3],[w2,w0,w337,w1,w4,w3],[w2,w0,w338,w1,w4,w3],[w2,w0,w1,w49,w3],[w2,w0,w1,w4,w205],[w2,w0,w1,w4,w32]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 8) (nx := s30_x_5) (decHints s30_P 786 [0x11771141500ec01,0x720202044540e041,0x2202a22b1e32722,0x25835cac7a71baa0,0x202242a22b27b25b,0xb292aa20ea0020e1,0x20e12022420b22,0x182fb0b0b20e0b29,0x5855118dcdc6650e,0xc8558dcdc5866585,0xb6690b01e692332a,0xe2626261e0b550b0,0x226332c71e2a3390,0xdbeb227b1ea282a6,0x3c26323c4c90e263,0x2722a2a215252db2,0x24c227255a25225a,0x21b050e242a282eb,0x558828a82a25228a,0x1e1b1e41e11e83e4,0x331e142e13e41e1,0x20b22b3321b20b33,0x323665c1e0bbb71e,0xe211220e122a0e32,0x37a2a71b21baa290,0x522b2922770b1273,0xb0e29bb220b20b2,0x91e56e00d7e0270b,0xd55bb297720b90b,0x220d20e7225520e5,0x6693396490b96336,0xd3e0b29929cd0110,0xb2822b292589ddda,0xe0b0e29070e2420,0x5252727221b0b0b2,0x1e50e070070c2772,0xe50c551e0a0c0ca,0x40511e00c2e0500,0x4144115400ec1007,0xb7b4633622acac22,0xe53e7b0110633647,0xc20e72a1c1ca1e01,0x25520e51c551e02,0x6361c20e726e01c0,0x2a222baa232b3923,0x5cfb2aa2a0110224,0x2b222bcc2236362b,0x110233242bcc4bd,0x636325b3cccc2bfb,0x2a222baa232b325b,0x9925baa2a0110224,0x222bbc222b5b6363,0x5b0110233242bbc4,0x4989892b5bbcbc2b,0x28823e41e1297249,0x1e142e1420e421e1,0x451e127721e45885,0x20e421e125824454,0x494989891e142e14,0xe128823e41e12972,0x1e142e1420e421]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 35 = s30_d_6.length := rfl
def s30_d_7:=[[w14,w2,w0,w1,w4,w3],[w8,w2,w0,w1,w4,w3],[w18,w2,w0,w1,w4,w3],[w34,w2,w0,w1,w4,w3],[w223,w2,w0,w1,w4,w3],[w12,w2,w0,w1,w4,w3],[w298,w2,w0,w1,w4,w3],[w19,w2,w0,w1,w4,w3],[w317,w2,w0,w1,w4,w3],[w2,w0,w61,w1,w4,w3],[w2,w0,w1,w352,w4,w3],[w2,w0,w1,w4,w3,w10],[w2,w0,w1,w4,w3,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 35) (nx := s30_x_6) (decHints s30_P 820 [0x140e160e180e10e0,0xc0f1b1e1331e140e,0x1b979494959850e1,0x854454450bb01100,0x400e103e4011085,0x180e170e170e1011,0xe10e040e140e160e,0x101e32c31e458850,0xe1082e344544501,0x1100400e1042e380,0x98b0b4966c1e6030,0xf5c393fbeb940b8b,0x66c0e60519180570,0x854c9fb90b90b90e,0xb8b0b3c9e68b6659,0x58b588b858b8b0b8,0x2ddb250f3deb2588,0x4aab2aba420e320f,0xd512d0f1ed802363,0xe3aababa1e660f04,0x630e6ab6658851d2,0x8ab85ab2e31e62e3,0x80e080e0381e3ab5,0x30e040e080e0100,0xc9c463c1e60e080e,0x69c660e08001e749,0x9c74774062e04e,0x80f2b620e3084e08,0x4a6b26ba4262bdb2,0xd2b071211b023fc3,0xe3fc3a6b6ba2b4c5,0x6b2b6b6ba71b1b72,0xb2e371b1b71d2e3a,0x1e36d36b7a6b1b76,0xcb0e060e050e0100,0x40f71e0331e040e0,0x1e74cbcb41e50e0,0x5004e5cb550bb2e,0x2e0cb00cb747740e,0xb2b0f2b620e30e07,0x40b9b29b0b4262be,0x2e0f130f1b023fc3,0x92b97d910f000f71,0xb791b9fc3e30b90b,0xb71e30b9b2b9b9b0,0xb9b1b79b2e371b1,0x50e010032c1e39b7,0xe040e07c0e060e0,0x490b91e50e070e03,0xe57c552e08d07979,0x7c007c747741e04,0x7d1e3b2e66c1e64e,0x666c6658855d5b5b,0x90f42e3b43b8e63b,0x805dbec35b35ba0f,0xb583b853e3b05181,0xe048c8c42e58853,0x51e06d2e3001b01b,0xe3006050e00e58c5,0x2e300401b3e05001,0xe031e012e01b008c,0xd01b771b1e458852,0x5854454452e01108,0x182e16161800e108,0x2e141400e103e4fd,0x132e11b11b00e104,0x101b771b1e41e60e,0x4e646652e151500e,0xe103e42e011060,0x15100e15052e1515,0xe132e]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 13 = s30_d_7.length := rfl
def s30_d_8:=[[w2,w0,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 13) (nx := s30_x_7) (decHints s30_P 38 [0x3c335c1e4b6ec1d6,0x4b64b4b64cbb3d6c,0x34beb64d6db3364b,0x32c32d5e4b34b]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 198948666223021762
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,6,[4,3,2,1],true) := mkSlice (w := 1) s31_B s27_B s27_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,6,[4,3,2,1],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,6,7,9,10,11,14,15,17,22,23,25],[0,2,3,4,5,8,12,13,16,18,19,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,64,128,512,1024,2048,16384,32768,131072,4194304,8388608,33554432]
def s31_QM : List Nat := [1,4,8,16,32,256,4096,8192,65536,262144,524288,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6:=[[w2,w0,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x20fe0]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 788135088934094
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[4,2,3,1],true) := mkSlice (w := 1) s32_B s23_B s23_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[4,2,3,1],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,6,7,10,11,14,15,17],[0,4,5,8,9,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,64,128,1024,2048,16384,32768,131072]
def s32_QM : List Nat := [1,16,32,256,512,4096,8192,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4:=[[w2,w0,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [224]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 9852749812195917760
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,6,[2,3,1,4],false) := mkSlice (w := 0) s33_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s33_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (71777214294589695,5,[0,2,4,1],false) := mkSlice (w := 0) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (23925738098196565,4,[2,4,1],false) := mkSlice (w := 0) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s33_B s5_B s5_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,6,[2,3,1,4],false),(17361641481138401520,6,[0,1,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(71777214294589695,5,[0,2,4,1],false),(14757395258967641292,4,[0,2,3,4],false),(23925738098196565,4,[2,4,1],false),(67555025218437360,4,[0,1,4],false),(1085086035472220160,3,[3,1,0],true),(868082074056920076,3,[0,3,4],false),(57421771435671756,3,[0,2,4],false),(17361376567555522560,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(1,[]),(8,[]),(0,[]),(2,[]),(3,[]),(6,[]),(7,[]),(10,[]),(2,[(0,1,3),(1,4,2)]),(0,[(0,2,3)]),(2,[(0,1,3)]),(1,[(0,1,3),(1,4,2)]),(1,[(0,1,3)]),(0,[(0,2,3),(1,4,1)]),(3,[(0,0,3),(1,4,2)]),(9,[]),(11,[]),(2,[(3,2,3)]),(3,[(0,0,3)]),(3,[(3,2,3)]),(2,[(0,1,3),(3,4,2)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(1,[(1,1,2)]),(1,[(3,1,3)]),(2,[(2,1,2)]),(2,[(3,1,3)]),(3,[(1,0,2)]),(3,[(1,2,3)]),(3,[(2,0,2)]),(3,[(2,0,3)]),(3,[(3,0,3)]),(1,[(1,1,2),(0,1,3)]),(3,[(0,0,3),(3,4,2)]),(3,[(3,2,3),(3,4,0)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,27,31],[0,1,2,3,4,5,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s33_QM : List Nat := [1,2,4,8,16,32,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 37 37 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,3,1,2,4,6,7,5,8,9,38,10,37,11,12,13],[14,15,16,18,19,20,42,17,21,22,39,40,41,43,44,48],[23,24,25,26,27,28,29,30,31,32,33,34,35,36,45,46],[47]]
def s33_d_4:=[[w2,w0,w1,w361,w45],[w2,w0,w1,w202,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 2 = s33_d_4.length := rfl
def s33_d_5:=[[w404,w2,w0,w1,w4,w3],[w126,w2,w160,w1,w4,w3],[w442,w2,w160,w0,w1,w3],[w2,w483,w0,w1,w4,w3],[w2,w160,w0,w1,w202,w3],[w2,w160,w1,w4,w52,w3],[w2,w485,w0,w1,w4,w3],[w2,w0,w1,w4,w534,w3],[w2,w0,w1,w4,w361,w3],[w2,w0,w1,w4,w202,w3],[w2,w0,w1,w202,w3],[w2,w0,w1,w52,w3,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 2) (nx := s33_x_4) (decHints s33_P 62 [0xdebeb81d6a612a13,0x260b20b4b7b6b312,0x354318b1a135410d,0x7b6b130b4b541ba1,0xb4b4b0b7b6b7b6b,0xa1b860b4b]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 12 = s33_d_5.length := rfl
def s33_d_6:=[[w33,w2,w0,w1,w4,w3],[w126,w2,w0,w1,w4,w3],[w405,w2,w0,w1,w4,w3],[w223,w2,w0,w1,w4,w3],[w2,w160,w0,w1,w4,w3],[w2,w0,w1,w4,w52,w3],[w2,w0,w1,w4,w3,w22],[w2,w0,w1,w4,w3,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 12) (nx := s33_x_5) (decHints s33_P 304 [0x137112b144115511,0xe1ec5c00213c2133,0x45540e18b10018b0,0x111b001338371922,0x9a200289dc691e69,0x10c001b45549c822,0x6db60e21719b0e38,0x22129b82289bdb,0x7100331e0440055,0xac10fc6c002b0209,0xb4cb8c9910e090e0,0xab2bab2b5ab54542,0xd1c2713b0e35b0e1,0x3b13b0022fb1b5d4,0x5b3b5b0110abb15b,0x650500404006063b,0x7c280bb1e020e0bc,0xc02cb83030070122,0x404110e0103d24,0x701e191e010e0505,0x11cc601900230300,0x2c24c8151511414,0xe237113130e12201,0x221210]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 8 = s33_d_6.length := rfl
def s33_d_7:=[[w2,w0,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 8) (nx := s33_x_6) (decHints s33_P 37 [0x352e424421e352e4,0xc1b2c1c2abb21e37,0x23c2371e3270e320,251]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 782585991186370
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (281470681808895,6,[1,2,3,0],false) := mkSlice (w := 0) s34_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (12297829382473034410,6,[4,3,2,1],true) := mkSlice (w := 1) s34_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s34_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (18374966859414961920,5,[4,0,2,1],true) := mkSlice (w := 8) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (1085102592571150095,5,[0,3,1,4],false) := mkSlice (w := 0) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s34_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (47851476196393130,4,[4,2,1],true) := mkSlice (w := 1) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (12249977906276641280,4,[4,2,1],true) := mkSlice (w := 9) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (1095216660735,4,[1,2,0],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (280375465148160,4,[0,2,1],true) := mkSlice (w := 8) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (93823560602965,3,[1,3,2],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (16557098929935,3,[3,0,1],false) := mkSlice (w := 0) s34_B s5_B s5_L (by decide +kernel)
def s34_Z : List SliceD := [(281470681808895,6,[1,2,3,0],false),(12297829382473034410,6,[4,3,2,1],true),(71777214294589695,5,[0,1,2,4],false),(18374966859414961920,5,[4,0,2,1],true),(1085102592571150095,5,[0,3,1,4],false),(6148914691236517205,4,[1,3,2,4],false),(47851476196393130,4,[4,2,1],true),(12249977906276641280,4,[4,2,1],true),(1095216660735,4,[1,2,0],false),(280375465148160,4,[0,2,1],true),(217020518514230019,3,[0,3,4],false),(93823560602965,3,[1,3,2],false),(16557098929935,3,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(3,[]),(6,[]),(5,[]),(10,[]),(1,[]),(7,[]),(0,[]),(8,[]),(11,[]),(9,[]),(12,[]),(4,[(2,0,2)]),(9,[(2,0,1)]),(0,[(3,1,3)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(1,0,3)]),(8,[(3,1,2)]),(4,[(2,1,3)]),(1,[(3,2,3)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(1,[(1,0,2)]),(1,[(1,2,3)]),(1,[(3,0,3)]),(0,[(1,1,3)]),(6,[(3,0,1)]),(6,[(3,0,2)]),(7,[(1,0,1)]),(1,[(3,0,2)]),(1,[(3,3,2),(1,4,0)]),(0,[(1,0,3)]),(7,[(3,1,2)]),(9,[(0,0,2)]),(0,[(2,0,3)]),(7,[(3,0,1)]),(1,[(1,2,3),(0,2,3)]),(1,[(2,0,2)]),(6,[(0,0,1)]),(7,[(0,1,2)]),(7,[(1,0,2)]),(7,[(1,1,2)]),(1,[(2,3,2),(1,4,0)]),(1,[(0,0,3)]),(1,[(2,0,3)]),(7,[(3,0,2)]),(8,[(3,0,2)]),(9,[(1,0,1)]),(9,[(3,0,2)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,6,7,8,9,10,14,15,17],[0,2,3,5,11,12,16,19,21,22,23,24,25,26,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,64,128,256,512,1024,16384,32768,131072]
def s34_QM : List Nat := [1,4,8,32,2048,4096,65536,524288,2097152,4194304,8388608,16777216,33554432,67108864,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 51 51 32767 9 15 32768 (ofL [35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,3,5,1,2,4,7,10,9,11,8,12,13,14,6,16],[19,18,17,15,21,20,23,22,24,25,26,53,54,29,51,59],[60,30,52,57,64,87,27,32,56,58,61,65,83,118,161,63],[68,70,74,76,80,82,98,124,154,55,69,77,78,79,94,95],[97,105,108,109,111,114,115,126,127,133,155,33,62,71,73,75],[91,96,99,101,104,112,113,117,121,128,134,140,147,151,153,156],[158,162,247,28,31,34,67,72,81,84,85,89,90,92,106,107],[110,116,119,120,125,131,132,135,138,142,146,148,149,160,163,182],[184,201,228,242,266,279,35,66,86,88,93,100,102,103,122,123],[129,130,141,143,144,150,152,157,159,164,166,168,169,174,180,191],[200,212,213,222,224,231,251,252,265,275,278,282,295,306,384,136],[137,139,165,167,170,171,173,175,178,183,185,186,187,189,190,198],[204,205,207,209,210,211,214,215,217,218,219,223,230,232,235,236],[238,241,243,248,249,267,269,270,276,280,283,284,286,287,290,294],[304,305,307,308,309,310,311,312,416,435,36,37,38,145,176,177],[179,181,188,192,193,194,196,197,199,206,208,216,220,221,226,227],[229,233,234,237,239,240,245,246,253,254,255]]
def s34_d_2:=[[w18,w69,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_2 : LevelN true s34_T 2 s34_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 1) rfl rfl (by decide +kernel)
def s34_x_2 := toC16 s34_d_2
theorem s34_n_2 : 1 = s34_d_2.length := rfl
def s34_d_3:=[[w71,w7,w21,w11],[w71,w7,w21,w4],[w71,w7,w0,w13],[w71,w21,w2,w13],[w214,w273,w0,w1],[w269,w133,w0,w1],[w38,w133,w0,w1],[w38,w7,w59,w15],[w38,w7,w0,w62],[w18,w25,w69,w3],[w18,w1,w49,w28],[w18,w1,w354,w28],[w292,w15,w13,w3],[w2,w0,w69,w28],[w0,w63,w69,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 1) (nx := s34_x_2) (decHints s34_P 4 [0x11e3c1]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 15 = s34_d_3.length := rfl
def s34_d_4:=[[w263,w18,w1,w4,w28],[w14,w18,w1,w4,w28],[w33,w18,w2,w13,w6],[w213,w7,w0,w4,w6],[w71,w7,w11,w0,w1],[w71,w7,w0,w1,w4],[w71,w21,w11,w2,w1],[w71,w21,w2,w1,w4],[w71,w11,w2,w1,w15],[w71,w2,w0,w1,w13],[w71,w2,w1,w15,w4],[w214,w2,w0,w1,w69],[w269,w2,w0,w1,w244],[w100,w7,w11,w0,w1],[w100,w101,w0,w1,w4],[w100,w72,w0,w1,w4],[w38,w113,w7,w0,w1],[w38,w7,w11,w0],[w38,w7,w34,w0,w1],[w38,w7,w59,w0,w1],[w38,w7,w0,w15,w4],[w38,w7,w0,w15,w13],[w38,w21,w59,w2,w1],[w38,w11,w2,w0,w15],[w38,w59,w115,w0,w1],[w38,w59,w2,w1,w15],[w38,w115,w0,w1],[w38,w87,w0,w1],[w38,w2,w0,w62,w1],[w38,w2,w0,w1,w117],[w273,w0,w1,w69,w3],[w66,w35,w1,w4,w28],[w66,w36,w118,w4,w3],[w406,w7,w183,w4,w3],[w409,w7,w183,w4,w3],[w133,w0,w1,w244,w3],[w133,w0,w1,w13,w3],[w7,w221,w0,w4,w6],[w7,w21,w11,w40,w3],[w7,w21,w11,w62,w3],[w7,w21,w11,w3,w22],[w7,w21,w62,w4,w3],[w7,w282,w0,w44,w3],[w7,w11,w106,w0,w3],[w7,w11,w82,w0,w3],[w7,w11,w0,w1,w363],[w7,w11,w0,w44,w3],[w7,w11,w0,w63,w3],[w7,w11,w0,w3,w84],[w7,w11,w0,w41,w6],[w7,w155,w0,w1,w3],[w7,w185,w0,w1,w3],[w7,w106,w0,w102,w3],[w7,w59,w15,w13,w3],[w7,w0,w62,w13,w3],[w7,w0,w1,w48,w141],[w7,w0,w1,w203,w3],[w7,w0,w1,w69,w3],[w7,w0,w44,w13,w3],[w7,w0,w44,w362,w3],[w7,w0,w63,w13,w3],[w7,w0,w15,w141,w13],[w7,w0,w4,w84,w6],[w7,w0,w13,w3,w78],[w7,w0,w13,w41,w6],[w7,w40,w15,w13,w3],[w7,w15,w13,w3,w22],[w21,w2,w62,w13,w3],[w11,w115,w0,w1,w3],[w155,w2,w0,w130,w3],[w155,w2,w0,w44,w3],[w419,w2,w0,w1,w3],[w106,w72,w0,w4,w3],[w82,w2,w0,w4,w28],[w429,w2,w0,w4,w3],[w18,w25,w1,w49,w3],[w18,w19,w1,w4,w28],[w18,w36,w1,w49,w3],[w18,w327,w1,w4,w3],[w18,w0,w1,w203,w3],[w18,w0,w1,w69,w3],[w25,w2,w0,w69,w3],[w290,w116,w1,w4,w3],[w291,w463,w0,w1,w3],[w225,w0,w1,w13,w3],[w292,w0,w1,w13,w3],[w446,w2,w0,w1,w3],[w229,w115,w0,w1,w3],[w229,w2,w0,w3,w6],[w87,w0,w1,w4,w28],[w308,w2,w1,w3,w22],[w2,w0,w491,w1,w3],[w2,w0,w130,w69,w3],[w2,w0,w1,w49,w28],[w2,w0,w1,w354,w28],[w2,w0,w1,w533,w28],[w2,w0,w1,w91,w28],[w2,w0,w1,w539,w3],[w2,w0,w1,w544,w3],[w2,w0,w1,w546,w3],[w2,w0,w44,w69,w3],[w2,w0,w117,w4,w28],[w2,w0,w15,w69,w3],[w2,w0,w13,w41,w6],[w2,w0,w13,w84,w6],[w2,w0,w13,w143,w6],[w2,w118,w4,w3,w169],[w482,w0,w1,w4,w3],[w0,w40,w1,w49,w3],[w0,w40,w1,w356,w3],[w0,w40,w4,w41,w6],[w0,w1,w63,w49,w3],[w0,w1,w514,w4,w3],[w0,w1,w4,w140,w248]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 15) (nx := s34_x_3) (decHints s34_P 76 [0xc1c0c7c3c0cfc11f,0xdced82f1c0c1c7c3,0xbec5b8c5b8c5b4c6,0x82fb4fb4fec5bec5,0xc1ed18c4c8c82f8c,0xc0ec4d7c3c1b28cd,0xd115cfc11c1164c0,0xcfc14d115c9c15c0,0xd12119c11f9]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_4 : 114 = s34_d_4.length := by decide +kernel
def s34_d_5_0:=[[w29,w7,w11,w0,w1,w3],[w29,w7,w0,w1,w13,w3],[w29,w11,w2,w0,w1,w3],[w29,w2,w0,w1,w13,w3],[w29,w2,w0,w13,w3,w6],[w29,w0,w40,w1,w4,w3],[w174,w7,w0,w4,w3,w6],[w174,w2,w0,w13,w3,w6],[w176,w11,w2,w0,w1,w3],[w176,w2,w0,w1,w13,w3],[w259,w82,w2,w0,w4,w3],[w263,w2,w0,w1,w4,w28],[w14,w7,w11,w0,w1,w3],[w14,w7,w0,w1,w13,w3],[w14,w11,w18,w0,w1,w3],[w14,w155,w2,w0,w1,w3],[w14,w185,w2,w0,w1,w3],[w14,w18,w25,w1,w4,w3],[w14,w18,w36,w1,w4,w3],[w14,w18,w0,w1,w13,w3],[w14,w2,w0,w1,w4,w28],[w14,w2,w0,w1,w203,w3],[w14,w2,w0,w1,w69,w3],[w14,w0,w40,w1,w4,w3],[w14,w0,w1,w63,w4,w3],[w33,w8,w7,w0,w1,w4],[w33,w8,w21,w2,w1,w4],[w33,w8,w2,w1,w15,w4],[w33,w7,w2,w0,w4,w6],[w33,w7,w0,w4,w6],[w33,w11,w18,w2,w1,w3],[w33,w18,w2,w1,w4,w22],[w33,w18,w2,w1,w4,w6],[w33,w18,w2,w1,w13,w3],[w33,w2,w0,w13,w6],[w33,w2,w1,w63,w4,w3],[w33,w2,w15,w4,w6],[w213,w7,w0,w1,w4,w3],[w213,w2,w0,w1,w4,w3],[w392,w2,w0,w1,w4,w28],[w71,w11,w2,w0,w62,w1],[w71,w11,w2,w0,w1],[w71,w2,w0,w62,w1,w4],[w71,w2,w0,w1,w4],[w57,w8,w7,w0,w4],[w57,w8,w2,w0,w15,w4],[w57,w7,w0,w40,w4,w3],[w57,w18,w2,w0,w13,w3],[w57,w2,w0,w40,w4,w3],[w394,w2,w0,w1,w4,w3],[w270,w8,w2,w0,w1,w4],[w8,w7,w0,w1,w4,w41],[w8,w101,w0,w1,w4,w3],[w8,w72,w0,w1,w4,w3],[w8,w2,w330,w0,w1,w4],[w8,w2,w0,w1,w4,w84],[w8,w2,w0,w1,w4,w28],[w100,w7,w0,w1,w4],[w100,w21,w2,w0,w1,w4],[w100,w11,w2,w0,w1],[w100,w25,w2,w0,w1,w4],[w100,w2,w36,w0,w1,w4],[w100,w2,w0,w1,w15,w4],[w38,w7,w0,w1,w4],[w38,w7,w0,w1,w13],[w38,w21,w2,w0,w1,w4],[w38,w21,w2,w0,w1,w13],[w38,w11,w2,w0,w1],[w38,w34,w2,w0,w1],[w38,w59,w2,w0,w1],[w38,w2,w0,w1,w15,w4],[w38,w2,w0,w1,w15,w13],[w399,w2,w0,w1,w15,w4],[w216,w7,w11,w0,w1,w3],[w216,w116,w0,w1,w4,w3],[w66,w25,w35,w1,w4,w3],[w66,w35,w36,w1,w4,w3],[w66,w2,w0,w1,w4,w28],[w66,w116,w0,w1,w4,w3],[w66,w0,w1,w118,w4,w3],[w112,w7,w11,w0,w1,w3],[w112,w7,w0,w1,w13,w3],[w112,w11,w2,w0,w1,w3],[w112,w2,w0,w1,w13,w3],[w112,w0,w1,w102,w4,w3],[w218,w0,w1,w4,w140,w3],[w133,w0,w1,w117,w4,w3],[w133,w0,w1,w4,w3],[w410,w21,w0,w1,w4,w3],[w113,w7,w0,w1,w13,w3],[w113,w0,w40,w1,w4,w3],[w413,w0,w1,w4,w3],[w7,w221,w0,w1,w4,w3],[w7,w183,w0,w4,w3],[w7,w281,w0,w1,w4,w3],[w7,w21,w11,w2,w0,w3],[w7,w21,w11,w0,w4,w3],[w7,w21,w11,w0,w3],[w7,w21,w0,w4,w3,w6],[w7,w21,w40,w1,w4,w3],[w7,w21,w1,w4,w3,w22],[w7,w11,w422,w0,w1,w3],[w7,w11,w18,w0,w1,w3],[w7,w11,w2,w0,w3,w6],[w7,w11,w0,w40,w1,w3],[w7,w11,w0,w62,w1,w3],[w7,w11,w0,w1,w140,w3],[w7,w11,w0,w1,w52,w3],[w7,w11,w0,w1,w3,w41],[w7,w11,w0,w1,w3,w22],[w7,w11,w0,w13,w3],[w7,w11,w0,w3,w6],[w7,w106,w0,w1,w4,w3],[w7,w106,w0,w4,w3],[w7,w82,w0,w1,w4,w3],[w7,w18,w0,w1,w13,w3],[w7,w34,w0,w1,w140,w3],[w7,w34,w0,w1,w13,w3],[w7,w290,w0,w1,w4,w3],[w7,w59,w0,w1,w4,w3],[w7,w59,w0,w1,w13,w3],[w7,w225,w0,w1,w4,w3],[w7,w157,w0,w1,w3],[w7,w2,w0,w15,w13,w3],[w7,w2,w0,w13,w3,w6],[w7,w116,w0,w4,w3,w6],[w7,w0,w332,w1,w4,w3],[w7,w0,w129,w1,w4,w3],[w7,w0,w487,w1,w4,w3],[w7,w0,w489,w1,w4,w3],[w7,w0,w490,w1,w4,w3],[w7,w0,w40,w1,w4,w3],[w7,w0,w40,w1,w13,w3],[w7,w0,w40,w4,w3,w6],[w7,w0,w62,w1,w4,w3],[w7,w0,w1,w44,w4,w3],[w7,w0,w1,w63,w4,w3],[w7,w0,w1,w117,w4,w3],[w7,w0,w1,w102,w52,w3],[w7,w0,w1,w102,w13,w3],[w7,w0,w1,w509,w4,w3],[w7,w0,w1,w48,w13,w3],[w7,w0,w1,w345,w4,w3],[w7,w0,w1,w513,w3],[w7,w0,w1,w526,w4,w3],[w7,w0,w1,w49,w3],[w7,w0,w1,w356,w3],[w7,w0,w1,w4,w3,w84],[w7,w0,w1,w4,w3,w370],[w7,w0,w1,w4,w3,w371],[w7,w0,w1,w4,w3,w78],[w7,w0,w1,w4,w363],[w7,w0,w1,w4,w248],[w7,w0,w1,w4,w41,w22],[w7,w0,w1,w4,w41,w6],[w7,w0,w1,w532,w3],[w7,w0,w1,w91,w3],[w7,w0,w1,w536,w3],[w7,w0,w1,w246,w3],[w7,w0,w1,w141,w13],[w7,w0,w1,w13,w3,w41],[w7,w0,w1,w13,w3,w22],[w7,w0,w44,w4,w3],[w7,w0,w63,w4,w3],[w7,w0,w118,w4,w3],[w7,w0,w167,w4,w3],[w7,w0,w15,w4,w13,w3],[w7,w0,w15,w4,w3,w6],[w7,w0,w15,w13,w3],[w7,w0,w4,w3,w6,w78],[w7,w0,w4,w41,w6],[w7,w0,w13,w3,w6],[w7,w40,w1,w15,w4,w3],[w7,w1,w15,w4,w3,w22],[w414,w0,w1,w4,w3,w22],[w221,w2,w0,w1,w4,w3],[w281,w0,w1,w4,w3],[w21,w11,w2,w0,w13,w3],[w21,w11,w2,w62,w1,w3],[w21,w11,w2,w1,w3,w22],[w21,w25,w2,w4,w52,w3],[w21,w59,w2,w1,w4,w3],[w21,w59,w2,w1,w13,w3],[w21,w87,w0,w1,w4,w3],[w21,w2,w0,w1,w49,w3],[w21,w2,w0,w1,w91,w3],[w21,w2,w0,w1,w141,w13],[w21,w2,w0,w13,w3,w6],[w21,w2,w40,w1,w4,w3],[w21,w2,w62,w1,w4,w3],[w21,w2,w1,w13,w3,w22],[w21,w2,w15,w4,w3,w22],[w21,w1,w16,w4,w3,w22],[w416,w2,w0,w1,w4,w3],[w417,w2,w0,w1,w4,w3],[w282,w2,w0,w1,w44,w3],[w11,w106,w2,w0,w1,w3],[w11,w82,w2,w0,w1,w3],[w11,w18,w2,w1,w3,w22],[w11,w289,w0,w1,w3],[w11,w59,w2,w0,w1,w3],[w11,w35,w2,w1,w3,w22],[w11,w191,w2,w0,w1,w3],[w11,w315,w0,w1,w3],[w11,w192,w2,w0,w1,w3],[w11,w193,w2,w0,w1,w3],[w11,w2,w0,w129,w1,w3],[w11,w2,w0,w40,w1,w3],[w11,w2,w0,w1,w44,w3],[w11,w2,w0,w1,w63,w3],[w11,w2,w0,w1,w3,w41],[w11,w2,w0,w1,w3,w84],[w11,w2,w0,w1,w3,w143],[w11,w2,w0,w1,w3,w250],[w11,w2,w0,w1,w3,w78],[w11,w2,w0,w15,w13,w3],[w11,w2,w0,w15,w3,w6],[w11,w2,w62,w1,w15,w3],[w11,w2,w1,w15,w3,w22],[w11,w0,w1,w16,w3,w22],[w155,w2,w0,w1,w3],[w185,w2,w0,w1,w3],[w421,w2,w0,w1,w3],[w106,w25,w2,w0,w4,w3],[w106,w2,w0,w15,w4,w3],[w82,w25,w2,w0,w4,w3],[w82,w2,w0,w1,w13,w3],[w82,w2,w0,w15,w4,w3],[w82,w2,w0,w4,w3,w78],[w82,w2,w15,w4,w3,w22],[w82,w0,w1,w16,w4,w3],[w18,w25,w19,w1,w4,w3],[w18,w25,w2,w63,w4,w3],[w18,w25,w2,w4,w3,w6],[w18,w224,w2,w1,w4,w3],[w18,w157,w0,w1,w3],[w18,w19,w36,w1,w4,w3],[w18,w2,w331,w1,w4,w3],[w18,w2,w0,w1,w4,w28],[w18,w2,w0,w13,w3,w6],[w18,w2,w1,w4,w3,w28],[w18,w2,w1,w4,w3,w169],[w18,w2,w1,w4,w28],[w18,w2,w1,w13,w3,w22],[w18,w0,w1,w44,w4,w3],[w18,w0,w1,w49,w3],[w436,w0,w1,w4,w3],[w437,w2,w0,w1,w4,w3],[w289,w0,w1,w4,w3],[w101,w34,w0,w1,w4,w3],[w101,w0,w493,w1,w4,w3],[w101,w0,w1,w4,w538,w3],[w101,w0,w1,w4,w52,w3],[w101,w0,w1,w4,w3,w22],[w101,w0,w1,w4,w3,w45],[w25,w35,w2,w4,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_0 : LevelN true s34_T 5 s34_d_5_0 := levelStep_fast (nl := 114) (nx := s34_x_4) (decHints s34_P 870 [0x6c70f680f50f181f,0xb1f24fdd896c3434,0x93fa5f4335f0bf0f,0xf115f03c2bff3fcd,0x1f312143f680f050,0x1f55f7c1c0f383fd,0x47c095f12f65f21e,0x2f2d5f16485f22f6,0xe2e4f72799a2b616,0xc771b0b222b72000,0xb2290c20090e20c0,0x2972002271b1b890,0x4ced0e2c5c881ca2,0x5cecfcdc0e2c8a8c,0x5b2b820dfab5b2b8,0x7547340095b2b1e7,0xc0e62b2b044aab2b,0xd684c4f6899c6449,0x6b2f660b62b2b840,0xb5d6ab66fd6ab21f,0xbc2f6b2f0e60b2b2,0xab9d4845d6ab6d6a,0x644820f660e8931f,0x686689ab7d5dab0e,0x989fd0e689d4410f,0x89d4400f641f661e,0x47d21f31f8d6d0e6,0xb61f1847d8dc2f8,0xd11ad11d1ad152f1,0x4f1b1b90f1bbd311,0x511ac0e1e5f34f13,0xfb2f1610e71ac551,0xe4f2270e272552,0x820df711e2ff2f77,0x30f203f1123f2611,0xf251f213f271f002,0x16151f03f1b27b1,0xf60f1003f111b0bd,0xb30f01ed0b30f013,0x640f051f0105f9c0,0xe62212b00160f0e1,0xb5b110b05f5d2b0,0x61130f60e01e20b6,0xb2b222b2b230f25f,0x3f51b90f040f2b62,0x7f01cbe0f1fd1acc,0x1152116d91f10ac4,0x1122118dd1122712,0x623f1c73d0163f0,0x1650f80f060fdc7,0x5f00e1bd90f11b1b,0xe152733f1e107172,0x51e15d5f9b027121,0x551e1524f77170f5,0xa0f0b1f71f77170f,0x5e5f25527761f665,0x650005fb0f572722,0x257781f6117781f6,0x66270e2711270e27,0x63e0ba1f33f60b0b,0xfc1f01b0f0bf60b,0x5511f4f53f550e0a,0x72200551e79b1b00,0x1225b121211270e2,0x20021263f1e221f1,0xa1f2a0f122c1f91f,0x220b1e72b73d2c2f,0xba0f22610bb0f00,0xc1f63f0e010b2b0b,0xd2d3422b1e211200,0xb5131f051f8c13f2,0xdec23f1b0b28f0f0,0xf30f41f4f422f02,0x3f102030df0e2114,0xf341029224475f37,0x7d32471f010bd050,0x481f644004c000e2,0x445f29224415f14,0xe11b1d0f12020cd4,0x20df627221211521,0x17ccc0c842f20e19,0xb3cccccd0f1e1b22,0x511562f0e12211b1,0x21a3f7711c0fe1f5,0x711521b70100e275,0xd7cb25cb122]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_1:=[[w25,w87,w0,w1,w4,w3],[w25,w2,w0,w1,w49,w3],[w25,w2,w0,w1,w91,w3],[w25,w2,w0,w63,w4,w3],[w25,w2,w0,w117,w4,w3],[w25,w2,w0,w4,w3,w84],[w439,w2,w0,w1,w4,w3],[w440,w2,w0,w1,w4,w3],[w34,w72,w0,w1,w4,w3],[w34,w2,w36,w15,w4,w3],[w34,w2,w0,w1,w4,w28],[w59,w115,w0,w1,w4,w3],[w59,w115,w0,w1,w13,w3],[w59,w2,w1,w15,w4,w3],[w59,w2,w1,w15,w13,w3],[w224,w35,w2,w1,w4,w3],[w291,w2,w0,w1,w3],[w225,w0,w1,w4,w3],[w444,w2,w0,w4,w3],[w447,w2,w0,w1,w4,w3],[w226,w2,w1,w4,w3,w22],[w461,w2,w0,w1,w4,w3],[w462,w72,w0,w1,w4,w3],[w229,w2,w0,w1,w3],[w35,w2,w0,w13,w3,w6],[w35,w2,w1,w4,w3,w28],[w35,w2,w1,w4,w3,w169],[w35,w2,w1,w4,w28],[w35,w2,w1,w13,w3,w22],[w115,w0,w1,w4,w3],[w115,w0,w1,w13,w3],[w87,w36,w0,w1,w4,w3],[w87,w0,w1,w15,w4,w3],[w87,w0,w1,w13,w3],[w72,w0,w40,w1,w4,w3],[w72,w0,w1,w4,w541,w3],[w72,w0,w1,w4,w52,w3],[w72,w0,w1,w4,w3,w22],[w72,w0,w1,w4,w3,w45],[w72,w0,w4,w3,w6],[w308,w2,w0,w1,w3],[w191,w2,w0,w1,w13,w3],[w467,w0,w1,w15,w4,w3],[w19,w2,w0,w1,w4,w28],[w19,w0,w40,w1,w4,w3],[w19,w0,w1,w63,w4,w3],[w158,w0,w339,w1,w4,w3],[w192,w2,w0,w1,w13,w3],[w193,w2,w0,w1,w13,w3],[w475,w0,w1,w4,w3,w22],[w2,w36,w0,w1,w49,w3],[w2,w36,w0,w1,w91,w3],[w2,w36,w118,w4,w3],[w2,w36,w15,w4,w3,w22],[w2,w327,w0,w1,w4,w3],[w2,w197,w0,w1,w49,w3],[w2,w197,w0,w1,w91,w3],[w2,w0,w332,w1,w4,w3],[w2,w0,w129,w1,w49,w3],[w2,w0,w129,w1,w91,w3],[w2,w0,w129,w1,w13,w3],[w2,w0,w40,w1,w13,w3],[w2,w0,w40,w4,w3,w6],[w2,w0,w62,w1,w13,w3],[w2,w0,w199,w4,w3,w6],[w2,w0,w339,w1,w4,w3],[w2,w0,w496,w1,w4,w3],[w2,w0,w130,w1,w49,w3],[w2,w0,w130,w1,w91,w3],[w2,w0,w239,w4,w3,w78],[w2,w0,w1,w502,w4,w3],[w2,w0,w1,w44,w49,w3],[w2,w0,w1,w44,w91,w3],[w2,w0,w1,w44,w13,w3],[w2,w0,w1,w44,w362,w3],[w2,w0,w1,w63,w13,w3],[w2,w0,w1,w508,w4,w3],[w2,w0,w1,w117,w13,w3],[w2,w0,w1,w345,w4,w3],[w2,w0,w1,w244,w3],[w2,w0,w1,w519,w4,w3],[w2,w0,w1,w520,w4,w3],[w2,w0,w1,w15,w49,w3],[w2,w0,w1,w15,w91,w3],[w2,w0,w1,w15,w141,w13],[w2,w0,w1,w525,w4,w3],[w2,w0,w1,w4,w52,w28],[w2,w0,w1,w4,w3,w554],[w2,w0,w1,w4,w3,w370],[w2,w0,w1,w4,w3,w371],[w2,w0,w1,w4,w3,w569],[w2,w0,w1,w4,w3,w573],[w2,w0,w1,w4,w3,w578],[w2,w0,w1,w4,w248],[w2,w0,w1,w4,w41,w22],[w2,w0,w1,w4,w41,w6],[w2,w0,w1,w4,w84,w6],[w2,w0,w1,w4,w143,w22],[w2,w0,w1,w4,w143,w6],[w2,w0,w1,w4,w28,w22],[w2,w0,w1,w4,w28,w78],[w2,w0,w1,w4,w28,w45],[w2,w0,w1,w4,w28,w581],[w2,w0,w1,w203,w3],[w2,w0,w1,w69,w3],[w2,w0,w1,w13,w3,w41],[w2,w0,w1,w13,w3,w84],[w2,w0,w1,w13,w3,w143],[w2,w0,w1,w13,w3,w250],[w2,w0,w1,w13,w3,w78],[w2,w0,w63,w15,w4,w3],[w2,w0,w117,w15,w4,w3],[w2,w0,w118,w4,w3,w6],[w2,w0,w15,w4,w3,w84],[w2,w0,w15,w4,w3,w169],[w2,w0,w15,w13,w3,w6],[w2,w0,w13,w3,w6,w78],[w2,w40,w1,w15,w4,w3],[w2,w62,w1,w15,w4,w3],[w2,w199,w1,w4,w3,w22],[w2,w239,w15,w4,w3,w22],[w2,w1,w63,w4,w3,w22],[w2,w1,w118,w4,w3,w22],[w2,w1,w15,w13,w3,w22],[w116,w0,w1,w4,w140,w3],[w0,w40,w1,w102,w4,w3],[w0,w40,w1,w4,w3,w41],[w0,w1,w16,w4,w3,w84],[w0,w1,w16,w4,w3,w78],[w0,w1,w16,w13,w3,w22],[w0,w16,w15,w4,w3,w6],[w0,w16,w13,w3,w6],[w1,w16,w15,w4,w3,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_1 : LevelN true s34_T 5 s34_d_5_1 := levelStep_fast (nl := 114) (nx := s34_x_4) (decHints s34_P 358 [0x5f304f51802f3651,0x2fe3f451b3fc0f89,0x603400340b5f3581,0x1610b5f02fcc1bf5,0x2f1f128d91f0041f,0x5b5b1c3f1128212,0x7f9267f1e233d3f6,0x2adcc3e21b2c5f26,0xc1767773f6551192,0x6b4fb4f673fd3f6a,0x1ac1365100fb4f0e,0x45f010f80e688331,0x275f21440022c4f7,0xe1f51a2f126d0f1b,0x1bf1e257f451314f,0x455f00e2c5f1e21d,0x42d60fa0011e513,0x185f36510220f5c8,0xf15340593f83f145,0x4080f34d1f153422,0x11b090f3d1f653f3,0x12121a09d3ac1051,0x51054d8283322d4f,0x717088a1f32f5110,0x757225c20df52521,0x42f700f0fb1f0dd,0x9643f665f60cd0cd,0xf0e1a3f166993366,0x833b3f32fd2f1170,0xf0f0dd00bf11f0e,0x4e2592200a0f242f,0xf10c1f292770fc00,0x226c6c0e23d0e2e0,0xe0116c0b6c0b6c0b,1]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5 : List (List Nat) := (s34_d_5_0 ++ s34_d_5_1)
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := (LevelN_append s34_l_5_0 s34_l_5_1)
def s34_x_5 := toC16 s34_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_5 : 389 = s34_d_5.length := by decide +kernel
def s34_d_6_0:=[[w29,w7,w0,w1,w4,w3],[w29,w2,w0,w1,w4,w3],[w29,w2,w0,w1,w4,w3,w6],[w174,w2,w0,w1,w4,w3],[w174,w2,w0,w1,w4,w3,w6],[w176,w2,w0,w1,w4,w3],[w176,w2,w0,w1,w4,w3,w22],[w259,w2,w0,w1,w4,w3,w22],[w383,w2,w0,w1,w4,w3],[w14,w7,w0,w1,w4,w3],[w14,w21,w2,w0,w1,w4,w3],[w14,w11,w2,w0,w1,w3],[w14,w18,w0,w1,w4,w3],[w14,w25,w2,w0,w1,w4,w3],[w14,w2,w36,w0,w1,w4,w3],[w14,w2,w197,w0,w1,w4,w3],[w14,w2,w0,w129,w1,w4,w3],[w14,w2,w0,w130,w1,w4,w3],[w14,w2,w0,w1,w44,w4,w3],[w14,w2,w0,w1,w15,w4,w3],[w14,w2,w0,w1,w49,w3],[w14,w2,w0,w1,w91,w3],[w14,w2,w0,w1,w13,w3],[w33,w8,w2,w0,w1,w4],[w33,w7,w2,w0,w1,w4,w3],[w33,w7,w0,w1,w4,w3],[w33,w21,w2,w1,w4,w3],[w33,w11,w2,w0,w1,w3],[w33,w18,w2,w0,w1,w4,w3],[w33,w18,w2,w1,w4,w3],[w33,w35,w2,w1,w4,w3],[w33,w192,w2,w0,w1,w4,w3],[w33,w2,w0,w1,w4,w22],[w33,w2,w0,w1,w4,w6],[w33,w2,w0,w1,w13,w3],[w33,w2,w1,w15,w4,w3],[w33,w0,w1,w16,w4,w3],[w57,w8,w2,w0,w1,w4],[w57,w7,w2,w0,w4,w3],[w57,w7,w0,w4,w3],[w57,w18,w2,w0,w1,w4,w3],[w57,w2,w0,w15,w4,w3],[w57,w2,w0,w13,w3],[w270,w2,w0,w1,w4,w3],[w8,w7,w0,w1,w4,w3],[w8,w21,w2,w0,w1,w4,w3],[w8,w25,w2,w0,w1,w4,w3],[w8,w2,w36,w0,w1,w4,w3],[w8,w2,w0,w1,w15,w4,w3],[w100,w2,w0,w1,w4],[w38,w2,w0,w1,w4],[w38,w2,w0,w1,w13],[w216,w7,w0,w1,w4,w3],[w66,w7,w0,w1,w4,w3],[w66,w21,w2,w0,w1,w4,w3],[w66,w25,w2,w0,w1,w4,w3],[w66,w35,w0,w1,w4,w3],[w66,w2,w36,w0,w1,w4,w3],[w66,w2,w0,w1,w15,w4,w3],[w126,w7,w0,w1,w4,w3],[w126,w11,w2,w0,w1,w3],[w126,w34,w2,w0,w1,w3],[w112,w7,w0,w1,w4,w3],[w112,w2,w0,w1,w15,w4,w3],[w112,w2,w0,w1,w4,w3],[w407,w2,w0,w1,w15,w4,w3],[w218,w7,w0,w1,w4,w3],[w218,w2,w0,w1,w4,w3],[w113,w7,w0,w1,w4,w3],[w7,w21,w2,w0,w1,w4,w3],[w7,w21,w0,w1,w4,w3],[w7,w11,w2,w0,w1,w3],[w7,w11,w0,w1,w4,w3],[w7,w11,w0,w1,w3],[w7,w18,w0,w1,w4,w3],[w7,w34,w0,w1,w4,w3],[w7,w35,w0,w1,w4,w3],[w7,w19,w0,w1,w4,w3],[w7,w2,w116,w0,w1,w4,w3],[w7,w2,w0,w40,w1,w4,w3],[w7,w2,w0,w1,w15,w4,w3],[w7,w2,w0,w1,w4,w3,w22],[w7,w2,w0,w1,w4,w3,w6],[w7,w2,w0,w1,w13,w3],[w7,w2,w0,w4,w3,w6],[w7,w116,w0,w1,w4,w3],[w7,w89,w0,w1,w4,w3],[w7,w0,w40,w1,w4,w3],[w7,w0,w1,w102,w4,w3],[w7,w0,w1,w15,w4,w3],[w7,w0,w1,w4,w140,w3],[w7,w0,w1,w4,w52,w3],[w7,w0,w1,w4,w13,w3],[w7,w0,w1,w4,w3],[w7,w0,w1,w4,w3,w41],[w7,w0,w1,w4,w3,w22],[w7,w0,w1,w4,w3,w6],[w7,w0,w1,w4,w3,w45],[w7,w0,w1,w13,w3],[w7,w0,w4,w3,w6],[w154,w0,w1,w4,w3],[w21,w11,w2,w0,w1,w4,w3],[w21,w11,w2,w0,w1,w3],[w21,w18,w2,w0,w1,w4,w3],[w21,w25,w2,w0,w4,w3],[w21,w34,w2,w0,w1,w4,w3],[w21,w191,w2,w0,w1,w4,w3],[w21,w19,w2,w0,w1,w4,w3],[w21,w2,w0,w1,w507,w4,w3],[w21,w2,w0,w1,w4,w537,w3],[w21,w2,w0,w1,w4,w52,w3],[w21,w2,w0,w1,w4,w13,w3],[w21,w2,w0,w1,w4,w3],[w21,w2,w0,w1,w4,w3,w84],[w21,w2,w0,w1,w4,w3,w22],[w21,w2,w0,w1,w4,w3,w6],[w21,w2,w0,w1,w4,w3,w45],[w21,w2,w0,w1,w13,w3],[w21,w2,w0,w15,w4,w3],[w21,w2,w1,w4,w3,w22],[w21,w0,w1,w16,w4,w3],[w418,w2,w0,w1,w4,w3],[w11,w18,w2,w0,w1,w3],[w11,w35,w2,w0,w1,w3],[w11,w2,w328,w0,w1,w3],[w11,w2,w0,w62,w1,w3],[w11,w2,w0,w1,w15,w4,w3],[w11,w2,w0,w1,w15,w3],[w11,w2,w0,w1,w52,w3],[w11,w2,w0,w1,w13,w3],[w11,w2,w0,w1,w3],[w11,w2,w0,w1,w3,w22],[w11,w2,w0,w1,w3,w6],[w11,w2,w0,w13,w3],[w11,w0,w1,w16,w3],[w106,w2,w0,w1,w4,w3],[w82,w2,w0,w1,w4,w3],[w82,w2,w0,w1,w4,w3,w22],[w18,w25,w2,w0,w1,w4,w3],[w18,w25,w2,w1,w4,w3],[w18,w35,w0,w1,w4,w3],[w18,w19,w0,w1,w4,w3],[w18,w2,w36,w0,w1,w4,w3],[w18,w2,w36,w1,w4,w3],[w18,w2,w0,w334,w1,w4,w3],[w18,w2,w0,w1,w63,w4,w3],[w18,w2,w0,w1,w15,w4,w3],[w18,w2,w0,w1,w4,w3,w22],[w18,w2,w0,w1,w4,w3,w6],[w18,w2,w0,w1,w13,w3],[w18,w2,w1,w4,w3,w22],[w101,w2,w0,w1,w4,w3],[w101,w0,w1,w4,w3],[w25,w34,w2,w0,w1,w4,w3],[w25,w35,w2,w1,w4,w3],[w25,w19,w2,w0,w1,w4,w3],[w25,w2,w0,w1,w4,w52,w3],[w25,w2,w0,w1,w4,w3,w22],[w25,w2,w0,w1,w4,w3,w45],[w25,w2,w0,w4,w3,w6],[w34,w2,w36,w0,w1,w4,w3],[w34,w2,w0,w1,w15,w4,w3],[w34,w2,w0,w1,w13,w3],[w59,w2,w0,w1,w4,w3],[w59,w2,w0,w1,w13,w3],[w224,w2,w0,w1,w4,w3],[w445,w2,w0,w1,w3],[w226,w2,w0,w1,w4,w3],[w83,w2,w0,w1,w3],[w157,w35,w2,w0,w1,w3],[w157,w2,w0,w1,w3],[w35,w2,w36,w1,w4,w3],[w35,w2,w0,w1,w4,w3,w22],[w35,w2,w0,w1,w4,w3,w6],[w35,w2,w0,w1,w246,w3],[w35,w2,w0,w1,w13,w3],[w35,w2,w1,w4,w3,w22],[w87,w0,w1,w4,w3],[w72,w2,w0,w1,w4,w3],[w72,w0,w1,w4,w3],[w24,w2,w0,w1,w4,w3,w22],[w24,w2,w0,w4,w3,w6],[w191,w2,w0,w1,w4,w3],[w466,w2,w0,w1,w4,w3],[w19,w2,w36,w0,w1,w4,w3],[w19,w2,w0,w1,w15,w4,w3],[w314,w0,w1,w4,w3],[w315,w0,w1,w4,w3],[w158,w2,w0,w1,w4,w3],[w158,w0,w1,w4,w3],[w192,w2,w0,w1,w4,w3],[w193,w2,w0,w1,w4,w3],[w193,w2,w0,w1,w4,w3,w22],[w17,w2,w0,w1,w4,w3],[w2,w36,w0,w1,w4,w52,w3],[w2,w36,w0,w1,w4,w3,w22],[w2,w36,w0,w1,w4,w3,w45],[w2,w36,w0,w15,w4,w3],[w2,w328,w0,w1,w4,w3],[w2,w116,w0,w1,w4,w3],[w2,w89,w0,w1,w52,w3],[w2,w89,w0,w1,w13,w3],[w2,w484,w0,w1,w4,w3],[w2,w329,w0,w1,w4,w3],[w2,w329,w0,w1,w13,w3],[w2,w330,w0,w1,w4,w3],[w2,w197,w0,w1,w4,w3],[w2,w331,w0,w1,w4,w3],[w2,w0,w129,w1,w4,w3],[w2,w0,w486,w1,w4,w3],[w2,w0,w488,w1,w4,w3],[w2,w0,w40,w1,w4,w3],[w2,w0,w333,w1,w3],[w2,w0,w62,w1,w4,w3],[w2,w0,w199,w1,w4,w3],[w2,w0,w239,w1,w4,w3,w22],[w2,w0,w1,w44,w4,w3],[w2,w0,w1,w504,w4,w3],[w2,w0,w1,w506,w4,w3],[w2,w0,w1,w63,w4,w3],[w2,w0,w1,w117,w4,w3],[w2,w0,w1,w118,w4,w3],[w2,w0,w1,w245,w4,w3],[w2,w0,w1,w167,w4,w3],[w2,w0,w1,w15,w4,w52,w3],[w2,w0,w1,w15,w4,w13,w3],[w2,w0,w1,w15,w4,w548,w3],[w2,w0,w1,w15,w4,w3],[w2,w0,w1,w15,w4,w3,w22],[w2,w0,w1,w15,w4,w3,w6],[w2,w0,w1,w15,w4,w3,w78],[w2,w0,w1,w15,w4,w3,w45],[w2,w0,w1,w15,w13,w3],[w2,w0,w1,w353,w3],[w2,w0,w1,w49,w3],[w2,w0,w1,w4,w3,w41],[w2,w0,w1,w4,w3,w84],[w2,w0,w1,w4,w3,w143],[w2,w0,w1,w4,w3,w28],[w2,w0,w1,w4,w3,w250],[w2,w0,w1,w4,w3,w23],[w2,w0,w1,w4,w3,w169],[w2,w0,w1,w4,w3,w22,w78],[w2,w0,w1,w4,w3,w6,w78],[w2,w0,w1,w4,w3,w78],[w2,w0,w1,w4,w28],[w2,w0,w1,w91,w3],[w2,w0,w1,w535,w3],[w2,w0,w1,w540,w3],[w2,w0,w1,w246,w3],[w2,w0,w1,w358,w3],[w2,w0,w1,w545,w3],[w2,w0,w1,w141,w13],[w2,w0,w1,w13,w3],[w2,w0,w1,w13,w3,w22],[w2,w0,w1,w13,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6_0 : LevelN true s34_T 6 s34_d_6_0 := levelStep_fast (nl := 389) (nx := s34_x_5) (decHints s34_P 5946 [0x176f08f5254bf0e5,0x5dc75cbf155ebf65,0x5773c7c71e52bdb5,0xe453bc525c61df0e,0x552b5db5db753350,0x71291df89bc0c1c7,0x34431e25115ed0b5,0xc4b391df4b3e27b2,0x1df001f0e5ec0b28,0x6b753350e4530597,0x1491df8901f4c5c5,0xdf894b461df6b6b5,0x52020e5fc04b691,0xfb5252753350e453,0x25d7f0e50e055225,0x8f65105576f08f50,0x561157d11bbf1557,0xf25bcf5774d9ca1e,0x11df1b2f35139f49,0x24c101df21833110,0xd162e100c301df0,0x7f22e5a550e184d1,0x1f1e1821df155151,0xd77115dfda1e5654,0xaf9af05a31df00d6,0x61df05da21f16518,0xd51561df661df059,0x1dfb61df5501f16f,0x61dfe61df21e51a6,0x1df771df50bc515d,0x71df0550b1655167,0x81df516515a71dfb,0x551581df681df258,0xdf5a61df5d61df51,0x50e1415671df5a71,0xf0e5131f0e151151,0xb71df5b61df5e61d,0x6565611311771df5,0x61df268c4f661155,0x46601cc71df025cf,0x6d611a91df6c2f0e,0x96699116118669c6,0x988449ababaa80e4,0xf988d0e2caa8988,0x23cf5898898900f1,0xf520ffb727251155,0xb212610220225285,0xe271e22b0e2fb728,0x20e028d8b229d8b0,0xa1e2922727b20220,0xf112328300f7b3e2,0x88282882022022fc,0x21501f2284e2d2f2,0x11b1b1212701fad2,0xfbaa797d4f227ad1,0x771dd2fe2f77fb77,0x2110e211220e122c,0xfb22a2e2990e2727,0xa1e2722512c71e27,0x881e2a2291e2ad20,0x221d200220022022,0x1e2922ac229d220f,0x11288a0e2f2f920b,0x29442022022261df,0x28281e291e2e2f29,0xb0e202029922f2f9,0x2922ac4b2e270e24,0x1202202210f4ba1e,0xffb0e26b21261fb1,0xc1e2fb20b1e2f20d,0xa60f0eab80e492cb,0xababaa889988449a,0x9ab61f9840fab82f,0x73e0110070889898,0x2792f2aa79771f00,0x5f0082f2e75b72b7,0x72b72750f28b9e09,0x728b25b22b21e75b,0x21df0740f2b2b8b7,0x1b770161b1b5150a,0x724b0e02022e0bd,0x9e061f4ba22924b0,0x981e92bd0bf29008,0x581e988292929289,0x2344302202002511,0x1512b181f4b5e24b,0xe160e1012b0212b,0x12b8d2b12b2b15f7,0x370e140f2bab2b2b,0x39000fa33f34239,0x390aba43f3491f1,0x10f2393aba3425f1,0x88991e681fa3461f,0x1e4670f5e61e41e9,0xf6e490f80fb1fa1f,0xe692e4883e91e653,0xfd1fab1e4646a0f5,0x62d2e473f2e4ab63,0x46b0f5e64947e91e,0xe4abc1f35fab1e46,0x255bf51142d483f2,0x755ac0df755650e1,0xd6571550e193f58b,0x1515130e0357677c,0x5f51515110150e10,0x4167716573153115,0xe1f3451041015141,0x151151135313c0f8,0xd0f5733153565f1e,0x1041016167711c0f,0xbf2515141434d0f5,0x22011e3f5224cf2,0x22b1220e1722b262,0xcf14411443422b0e,0x143328484042033e,0x344114341df34282,0x528213240e348423,0x1561b8f18f544f0e,0x7c3f5eb520e57575,0xf77a3fb3f771b1b5,0xe51b2511a1df8a1d,0x25a57534439b5bb0,0x1f771b1b57eb55eb,0x1dfd51dfeb77e0ff,0x2520e52342a1df9a,0x5abf155fbf651c8f,0xe5258b755bc0df75,0xe5270e2722547f20,0xf7553350e4532520,0x259b5252aa55091d,0x661216bf1510e272,0xe1511575f7170e1,0x29cf151510e7102f,0xf153b5f3f09b5115,0xf21261020e09b2a5,0xf0e0222f00207248,0x2003413014f04f12,0x1df8012e0f201df,0x10132f1202e180c5,0xddf3f014d10b0010,0x11cdc5f101153b10,0xf0715b10e0121f7f,0xb003d1001252f112,0x21cdb5f10b15b105,0xcd5f0b0102a3ff0f,0x5b103d02142f10b3,0xb224f2004f1e00b1,0x5505050e062f000,0x18f5011571e120e5,0xb757515610055b8f,0x17732ff5f77111b1,0xd3f15441df1ca0df,0x1017bf061187f0e1,0x5b106f1211715b0e,0x115525055050510e,0x651055c8f2501156,0x7227575b7f15588f,0x51df0450401270e2,0x661021611445115f,0x1677166160e10011,0x5255cb55101055bb,0x51528a1dfbb10105,0x91df7726f1515eb1,0x77181df5c81df5a1,0x1515a291df15156b,0xe0ddc7f15150db0,0x6443012f1f071df2,0x2f5f6281cc91df8,0x6f69c60b1e600601,0x71df00660c7f1002,0xdb71a11aa77a7971,0x1db12e75b72b7db7,0x25244f0020f70b17,0x5593ffa1df2cb25,0x1e272dbf21261012,0x21021e1536f123bf,0x12715b0e100110cf,0xbbb0e252525b120e,0xdc1b1df0b1df75fb,0x66103b10a5f09f55,0xff0fe7f7e4f56f71,0x611c3f0b1df50f54,0x28f123c0df1150e1,0xe15b5b138f103b01,0x150eb209f71715b0,0xf020296f0e020025,0x212610e8f00f8fd8,0x511fa1df47f7264f,0x26287f62b2b0e151,0x2b2b3b010c5f616f,0x528f61162b676755,0x62b2b0e121246f56,0xbe5f634f0606052f,0x2b668b762b6222b2,0x1138f6602f01670f,0x26206f2620d8f3b5,0xe02b103d11e097f,0xf2b668b7662b60b,0x515610102544f56a,0x728b212611e0757,0x1b1df61610e08b5e,0x8f0e757572b92f77,0x8fd5fa8f7256f275,0x3b0701710772cf76,0x6b6b7755616115f7,0x96f9bf556f58b58f,0x66f0e72722b2b22f,0x177f064f08b8b24f,0x5150b68f0db22616,0x64f0e2014fe8f03b,0x2f5b0086f2b000b2,0x7110061617072e06,0xb65b2625b65b5656,0xe61715b0602b2b5,0x2f0602b3fe7f211,0xb7ca8f0b8bf66,0x66f2a7f2620e0f8f,0xb0e086f003d000b2,0x754f76b0f2b698f0,0x772cf775b72b73bf,0xb2b5b3b0b71db78b,0x1cf0b79d0e8b75b2,0x5b2b0b72b2b70b8c,0xe11e33e01e10e00b,0xe37e082821e31e01,0xf12f2acf34433442,0xdcf1123472f3074,0xf25cf82601df2020,0x2004f0f3f0e074,0x41df021b15cb219f,0x6f1e020e02caf005,0x517cf9b43641df2a,0xa2f2a2f5132631b2,0xdf4334267f9b2340,0x3344380f7ba6ff71,0x63f7b74f29f20344,0x27b2344302005115,0xa1df0027b0020e0a,0x4b284f0b07b2a224,0x2214fa24b2a391df,0xdf11284423459f0b,0xdf237f4430200c51,0x6cf20e020e082d91,0xf8cf059f74f0269f,0x84f0024a1df2e0c1,0xb0baa994b84f772,0x220019f69f22f79f,0xdf212619b1120200,0x79f9b200200b22b1,0x21e33e01e1009b02,0x130028331e011a28,0xf401df00e1263e13,0x1e1284c701df80e0,0xd2f99f1b1b0d132f,0x223e1313b51df213,0x182801df202200e1,0x323232c6f0e21121,0x21e1af0df22e120e,0x3128228282042033,0x4e138271df32321e,0x885cfc01df3342f,0x823f851f1e8072f4,0x4394f0434329a1df,0x2343094f2c01df34,0xf0e020e01e0f1200,0x182d6f20a9f202b9,0x44152f1384343233,0x4488472f04088331,0x3271df31313453f8,0x4103d01101083832,0xb6f442074f94f014,0x5e342d8448848080,0x1e13e01e11e3030,0x38390e81e082821e,0x1df24fc9f99fc6f8,0x828219fb9f14c100,0x89082289f0d6f00e,0x10b62f0dd0083438,0xb2d6f0e20a9f10c,0x330e05e3008080e0,0x1e41e11e41e10e38,0x5e10101e13e41e8,0x1000b2c9f23e11e,0xf44033051151e11e,0xf0e6a99a00e40072,0x2211dfe6f64e5f34,0x51159472f1e4994,0x27b034434ba4f0aa,0x2d9ff6f77f911df0,0xf0a0e7b89f511df2,0xaaf05102fca4fe9,0x1b11b27121df1651,0xb111e1bf9f2211b1,0x321df1b11b1b10e1,0xbbbb07f1e1b521df,0x110111b0af1b1b5d,0x71af155152115652,0xe10e450e2711225,0xe1621e14455061df,0x616771107f2af160,0x1b9b221b162519b1,0x2af1b1b11b11b10e,0x11b1b11b1bfdcbcb,0x51509b0e1b421df1,0xf5150552161b11b5,0x5051001a1df11bf9,0x6b71515a491df1b1,0x1df5a591df70ad15,0x1df1d0af5170b5e8,0xf011223afd11df02,0x1df864460f1fe71d,0xe6f5f6211285ce9,0x11e2f4af661b1b6d,0x97ca1df7766bd3af,0x6b776b1a11aa77a7,0xb1b99f4af6b110e7,0x31e0211500ad7111,0x51e025cb5a575344,0x25cb5007575cb5cb,0x5d21df5e21df53e0,0x1df2f21df21e0757,0xf6af77e0725af2c2,0xf34b31df13040725,0xe20baf7afbb8d31d,0x41df212210e20e10,0xbb3e21b0e2e41dfc,0x4513060227f22c0f,0x751df107f8e51df3,0xa6f8981df304034,0x51df6b90f0b211df,0xa04b0a691df894b8,0x91df34951df1d9f0,0xa51df70e08040a8,0x27f0b0aa2e09904b,0xf251dfcb001e20af,0x31df34c21df1f71d,0x4002a1df351dfebc,0x133613343c31df03,0x3430337f043451df,0x833421406f0e1838,0x1df0e16573f80e48,0x43033044051df5e3,0x497f0e6a99a320e0,0xb6f1e4229f041df6,0xf6f31df161669499,0x98420337f044151d,0xf141df64a7f0e689,0x90e4994b6f0e426c,0x30aa04b0b511583f,0x241df220e00ba344,0xe0b20b21e0bd11df,0x3e03e11e33e05e30,0x1151e082821e01e1,0xa2a81df234433e05,0x2741df2a2f1e055,0x3e01e11e33e05e30,0x4511e082821e01e1,0x2525111af15121e1,0xe327225115118575,0x11af1e14e3281df9,0x828282e22e1b7f2e,0x61df22121211b282,0x2d0fcb2212211e27,0x890e2d41df112212,0x58903a1df276bfaf,0xdf2227f70b5f81df,0x25251155b41df241,0x2565215217575311,0x2202201161e2710e,0xf91df2a41df620e4,0xdf60e26622122182,0x77662b41df112f41,0xaf7aa779977da1df,0x6ff41df1176b76bf,0x331d3f5e1221122c,0x51df251df1e10e31,0xf331e81e37af7cf3,0xe38331e80e3451d,0x7534431e015bb100,0xbb5bb51e025bb5a5,0x25551df507007575,0x5941df5651df53e0,0x1df2751df21e0757,0x1df5e072851df2b3,0xb791f951df70e0a5,0xdf089741dfaa1df8,0x1df8b70841df0d81,0x2110b0a0e0990037,0x43059b0011055002,0x579b559b25a57534,0x55dcfc51df771b1b,0x3350e45305201001,0xe27225eb5252a575,0xf510920df0360270,0x5123632b20df342a,0xe065651e43e02565,0x40e095e072921e41,0xe42e3f566525111e,0x929923e41e265651,0x1e47292ecf2e47,0x134431e025471df5,0x52b51e02592f5157,0x25161df50075755b,0x1e075755b52b53e0,0xb77e0728b25b22b2,0x381df02110e572b2,0x55fb251571344305,0xa155fcf261df57fb,0x71344305481df015,0x1df5756b56b56b15,0x1e56b71a7001df36,0x1344305a025571df,0x1df10b0b5750b100,0x6ba1f0b641df34f2,0xf1861df7b897b5af,0x2021bf008040346a,0xe05a1df00541df20,0x2e12861dfc31df20,0x4403321e1b21df2,0x32322a282000e320,0x2525102021032283,0x44301105555fcb0e,0x21311e2a2b81df23,0x80e38341df433243,0x3204321311344242,0x5442833248383430,0xa29234435e062151,0x2262151500294400,0x292320e043033044,0x26216122420e422a,0x4228292420320442,0x2e0151544294220e,0x20a27b234432e02,0x521560f7b1e027b0,0xdfd20df0e25251a2,0x1123443022055230,0x1df2512150e2fafa,0xa2201e2021df2192,0x2a0023320e423022,0xdf1510e50e20b1e,0xdf001f01f55d7fe2,0x112344304f0df881,0x1515101dff61dfa,0x24b234431e024b3e,0x29443e015156200a,0x50900a29234431e0,0xbb21010551df0252,0x557dbbbbf51df44f,0x344301109cf8a1df,0xf071dfa03fc81dfa,0x31e171f171df201d,0x821e01e31e13e01e,0x7f4e11e01e33e082,0x233acf9a1df0e31f,0xa803230030440883,0x3271dfa30f8f4f8a,0xb20df3e01510e538,0xf234431e02aa1df2,0x6b0371df00a2d81d,0xb89ba1df7ba1e0df,0x517f720df0871df7,0xb50bc0576f08f5bc,0xb0b130df720df00,0xdf55931df2881df2,0x1df3bcbc301dfc71,0x22011033ccf0e4d7,0x24b1e20200e21515,0x5121522024b03443,0x429240303221e3f2,0xa2920020e402923e,0x9b05b8f18f59b522,0x41f9b9b061df0250,0x11b01baaf1a1df1b,0xf55d4fca1df19b10,0x3401dfa2fa2fe71d,0xf11a05fe81dfa344,0xdf311d3f57f3e17b,0xf0e3234040baf2a1,0x330e037f3880e337,0x5c8f25252238a88a,0x1df2265feb025020,0xda1df20101212276,0xe42323a1df22552,0x10011a2f81df2332,0x21e33e028331e01e,0x4221e10cf20e1a28,0x23280e321e32040,0x4043e6f0a282330e,0x41df2d8fb1f4b30,0xd1f4b3443344394f,0x45f4b342e6f041df,0x24b0e0200151500,0xfa24b2344304b002,0xb022f6f0284f861d,0xb2200e8f5b1dfa04,0x24b0e20a9f6a1df0,0x844234a22f6f0b2a,0x1f1f12f8f026f00,0xea1df141df20e020,0x44206a1df94f0202,0x135f781df82daf23,0xe31e01e11e33e01e,0x11e35e030e082821,0xe31bbf2e1821df1e,0x9f581df561df1e13,0x91df331e81e38af3,0x2f792f1e31e80e3b,0x7101070757572b79,0xdf72c81df27191df,0x107291df501dfc91,0xb1df55434382f710,0xf15157bc20df48f2,0x1dfa0a022caf4a1d,0xb07b391df601dfd9,0xb22434333f7b7b04,0x127491df1510e57f,0x91df701dfe91df12,0x3432c770e81df075,0xb00321dfc41df554,0xf20015150b21fcc0,0x7e00b24b20b2691d,0x43430b43f891df0b,0x510e576b76b76b00,0x1dff91dfa1a1221,0x5434370f81df0228,0x81df0e21510e5005,0x41df0043435e072d,0xa1df151500421dfd,0x3435e0a2a0e20e05,0x22a4f871df0b004,0x227b7a1df0b0b1cf,0xb0b22151564feaf,0x24343a4f7bd6fdaf,0xdf121dfcce41df0e,0x1fcce51df3e02521,0x23e00b11fcc0bcce,0x91df2d31df2981df,0x3f991df0b7e00b27,0x4178f561515150b1,0x681df661df15151e,0x2e489981e49af49f,0x26621e48998f01df,0x21e41e01e61e43e0,0x3e026623e47e0829,0x92921e41e01e61e4,0x1515151e40e095e0,0x1e215151e4188f56,0x11df2e47929923e4,0x43e015151e472921,0x72921e41e015151e,0xe026621e40e095e0,0x2921e41e01e61e43,0x2e698f5e63e47e09,0x8cf781df0b62e469,0x481e981e481e980b,0x61e43e0161249448,0x30082921e41e0161,0xaff41df3e40e0900,0xc1361df66f4b1df4,0x82829969fea1df15,0xe9511df0daf0992e,0xf6b1df06c0224940,0xdf011c10b086f0c7,0xb2daf0e2059f6a1,0x4340e98082e080]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_1:=[[w2,w0,w15,w4,w3,w6],[w2,w0,w13,w3,w6],[w2,w1,w15,w4,w3,w22],[w0,w1,w16,w15,w4,w3],[w0,w1,w16,w4,w3,w22],[w0,w1,w16,w4,w3,w6],[w0,w1,w16,w13,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6_1 : LevelN true s34_T 6 s34_d_6_1 := levelStep_fast (nl := 389) (nx := s34_x_5) (decHints s34_P 215 [0x20b2ac4b24b20077,0xf00a2aa2a2a2990b,0x981e96c3af6cb41d,0xe981e90bed6c0b89,0xbec7a1df0b8f2f0,0xdf0e08380e981e98,0x1df84f7b7796f7b1,0xba1df04b4bb9fea,0x22a00a0a2a299e9f,0x27b1df00eb2020e0,0xb1205b1df0020eb0,0x1df0b2eaf212611e,0xdfa20df6b6b79f7b,0xf6b8b0e0b20b2a20,0x11df0eaf0c9f4b1d,0x1df22616116b16b9,0xb2eaf0e2dbdb05b,0x2e06b1df6c08bdb0,0x11db10bdb0b0b00b,0x62626611623e0616,0x1006000b24b1df2,0x61616160e06b1df0,0x3e61]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6 : List (List Nat) := (s34_d_6_0 ++ s34_d_6_1)
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := (LevelN_append s34_l_6_0 s34_l_6_1)
def s34_x_6 := toC16 s34_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_6 : 263 = s34_d_6.length := by decide +kernel
def s34_d_7:=[[w14,w2,w0,w1,w4,w3],[w33,w2,w0,w1,w4,w3],[w57,w2,w0,w1,w4,w3],[w8,w2,w0,w1,w4,w3],[w66,w2,w0,w1,w4,w3],[w126,w2,w0,w1,w4,w3],[w217,w2,w0,w1,w4,w3],[w7,w2,w0,w1,w4,w3],[w7,w0,w1,w4,w3],[w21,w2,w0,w1,w4,w3],[w11,w2,w0,w1,w4,w3],[w11,w2,w0,w1,w3],[w18,w2,w0,w1,w4,w3],[w25,w2,w0,w1,w4,w3],[w34,w2,w0,w1,w4,w3],[w35,w2,w0,w1,w4,w3],[w24,w2,w0,w1,w4,w3],[w19,w2,w0,w1,w4,w3],[w2,w36,w0,w1,w4,w3],[w2,w89,w0,w1,w4,w3],[w2,w0,w90,w1,w4,w3],[w2,w0,w1,w15,w4,w3],[w2,w0,w1,w4,w52,w3],[w2,w0,w1,w4,w13,w3],[w2,w0,w1,w4,w3,w22],[w2,w0,w1,w4,w3,w6],[w2,w0,w1,w4,w3,w45],[w2,w0,w1,w13,w3],[w0,w1,w16,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 263) (nx := s34_x_6) (decHints s34_P 1877 [0x5301dfb2f4c53ba5,0x9ffd05101dfc4fdc,0xdf4c2f63105d7c5a,0x1d11df321f145921,0xc53b1514d53b150e,0x3b1e1a51913b0e15,0x11ea16619cfc6d0d,0x61611ea11f1631f6,0xaa269fad121fb4c2,0x932021c2c01df202,0xffbd2f2a1da38424,0x28d41facfb229d20,0xf2d4f221ea8998,0x20ea1daa28929922,0xa2e2fa210f82f2f9,0xcf1e03b11e0a7d3e,0xf0e0401df0e0acf9,0x1e0a21df44e0001d,0x251f92f2a000af3,0xea8998013f003f2e,0x2a282920e023f001,0x4f2ea7e0f4f90e0a,0xe390e310e310e3ae,0xe142e300e3930390,0xfbd1e1311e3140f5,0xea0e393350f61f71,0xe4f1ea0e3933a7d1,0x10e410e40e3a3e3a,0x10e413e400e41404,0x34433191f5e143f1,0x60f80f70f191e131,0x30e438998344333f,0x3b12e41344389981,0xb9f4040e359f61e4,0x1612a0e493e400e4,0x16163443153f6612,0x29923a1f344331e2,0x43829290f30e4389,0x8cf61e03b11e043,0x2e0dcf0e0501df0e,0x1612a0e090e05af4,0x431e0161634433e0,0xe090033e0829234,0x1df65f2d50e04343,0xe1af0df55fb0f560,0xc51af7a531454631,0xb193f53b1d0f5a77,0xe1f10103b3b11003,0x3b18b53b191f13b1,0x61083fa3f03b15c5,0xf1f60741fb3f716,0x703f0c3fe0f035f1,0x47fb1fd3fc1f6161,0x67f25f75f73f0e3b,0xd1f02f08b3c2bf8b,0xf8bc0f53fe3f57f0,0x5f014f85f08b8df3,0x8b13f0a5f12f0cd4,0x19b2d28b40f04f8b,0xf16f20e06cfc5f12,0xa23d5f42424f32f6,0xd9b2a7b1c22afe5f,0xf0d1f83fa7f9b02d,0xbfc9b7b9b60f9b52,0x23d20f0f016f2007,0x7b00f297f77f242f,0xf032fb5f006f62f0,0x37b61f87f7b7b0f5,0x3801df0e310e310e,0x380e30e043399f0e,0xe3045f0e101e1a0e,0xb5f4bf01e1331310,0x1e83390f35bf0e30,0x8030054f336f300,0xbf3131380e380e38,0x835af54f36fc7f33,0xff7f101b7f126f83,0xfd7f0111f180cd35,0xe7f0810f44f8032,0xfbbf050e13b46f58,0x463103c0dfb0f5c9,0x7dc5021df7a53145,0xf53b153b1e146f5a,0x3b153b0e18bf1193,0xfddcbfabf9bf14d5,0xf48f711661138f28,0xf1656f6179d20f64,0xe06161751fdbf7b7,0xf0019f5cf1e03b11,0xf31e0b21df44e0f6,0x21df121df1e0701d,0xf28fbb68f2aa1e08,0xbb33fbbebf3e0238,0x20f0f2e00b9cbb0b,0xe00b2fbf258f278f,0xb50f88f0b0e098f5,0x3374f11e33b11e30,0x3e300e3f01df3034,0x31331c0f7e1a0e38,0x8f42f66fa8f1e10e,0x76f331e83a1f2e35,0x46f50e38331e80e3,0x2d5011df2050e13b,0xc21df41e0df63102,0x3af7a52cf31cf145,0x51146f53b11a74c5,0x43f13b0e1d0f53b1,0x168f0e286f215151,0xd2f24cf09f211261,0x296f226f123cf617,0xf0e095f3b0061617,0x21df44e0e8f0e0d6,0x321df0e0f8f31e0d,0x1e12e0101515a0e0,0x2a6f212611e01515,0x3361610e029f5e07,0xe3630360e360e34,0x18bf1e160e363e30,0x9f1e12e3131e1f2e,0x1e81e3ebf52f49f3,0xe36331e80e3633,0xdf0ac0df03b010e,0xabf9bfcb86f200bc,0xbcb70fcb39f3e02,0xf44e034f000b0dcb,0xdf0e0d8f31e0e21d,0xf22e089f0a0e0421,0x7e00b2ccf2a8f2bc,0x31310e30bbd72f0b,0x331e11e3157f7e13,0x3e300e3211df3034,0x22e3b6f31e2a0e38,0x382820e3c6f33828,0xf0103b010e01e11e,0xdf0e01e11e35e022,0x21e33e0ca0df0111,0xe080e06bf32e0828,0xbfeb21e35e0300a0,0x2002fa3faafeb02c,0x9f12b0fa0f1eb7cf,0x4b6deb4beb80feb4,0xe6f22e016f2089f0,0xbd4f29afa4f266f2,0xf9fd9f016f34f24,0x3f07afe9f0d7f4bf,0x63f424511df324b2,0xb30f217f911dfa23,0x16164b71f07f4ba4,0x64630e431e3f6616,0x3de6fbcf161612e4,0xe982e3443b6f378f,0xe4045bf30e4381,0x934430e4899808f4,0x164405f91e4aa0e4,0x31e463085f661016,0xfd9f0161612e4646,0xf476f31e4c6f3062,0x3008998b8f2e4ec,0x9900e354f336f30,0xaa1e49344930e089,0xb4cf09f4481f91e4,0xaf6ba6f6b64f48f6,0x1ea89986bf3fb3fb,0x16bdc8c16b84f79f,0xf97f77f9afa4fccf,0x82ea1d1ea81e98fb,0x94f1ea44f896af9,0x8f7bf0ec17f521df,0x1daa493849381ea1,0xdb29f0dbdbfdb96f,0xa5f12fc3fe0fcaf,0xdb4f0df0b1ea8998,0xf7afe9f010b7c0c1,0xe2f1ea899898f0f5,0xed17f4af201df0ba,0x8af927f900cf0b1c,0x386ea00a00e7f890,0x61616160e0493849,0x4161630e463104f6,0x8f87f07f72f12e46,0x82e4841ea830e438,0x400e4041ea830e43,0x63cf0e32e433a338,0x4ff1f931df60656f,0xf9f0631f69644601,0x6af9c8f44fcf006f,0x7f054f6bf36f9f2f,0x4f21df99f4f08af2,0xb3b0a7faaf0415f9,0xbafbc16613b3b113,0x1df603b95f3bbcac,0xe1bc0caf0f7f1093,0x616113b13b1]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 29 = s34_d_7.length := rfl
def s34_d_8:=[[w2,w0,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 29) (nx := s34_x_7) (decHints s34_P 44 [0xf3bb2f3b4d3bc4f,0xa3bed3b5d3b4cec2,0xd9c5cc2ffd3b3c3b,0xfa7c41fa0ddc31f6,0xda11ffc8c10f7d21,0xa1c00faa0c8]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def s35_T : Nat := 166336653119386190
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (281470681808895,7,[2,3,0,1],false) := mkSlice (w := 0) s35_B s12_B s12_L (by decide +kernel)
def s35_Z : List SliceD := [(281470681808895,7,[2,3,0,1],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,6,9,12,13,14,15,17,18,19,22,25],[0,4,5,7,8,10,11,16,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,4,8,64,512,4096,8192,16384,32768,131072,262144,524288,4194304,33554432]
def s35_QM : List Nat := [1,16,32,128,256,1024,2048,65536,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_7:=[[w2,w0,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x1afe0]) s35_cfg (LevelN_nil true s35_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 8 := lowSearch s35_B s35_l_7 (by decide +kernel)

def s36_T : Nat := 48040600786349228
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s36_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s36_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s36_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (1085102592571150095,4,[1,0,4,3],false) := mkSlice (w := 0) s36_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s36_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s36_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s36_B s3_B s3_L (by decide +kernel)
def s36_Z : List SliceD := [(12297829382473034410,4,[1,2,4,3],false),(3689348814741910323,4,[0,2,4,3],false),(14757395258967641292,4,[4,3,2,0],true),(1085102592571150095,4,[1,0,4,3],false),(71777214294589695,4,[0,1,2,4],false),(18374966859414961920,4,[0,1,2,4],false),(1095216660735,3,[0,1,2],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,3,5,7,10,11,13,15,17,19,21,23],[0,1,4,6,8,9,12,14,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,8,32,128,1024,2048,8192,32768,131072,524288,2097152,8388608]
def s36_QM : List Nat := [1,2,16,64,256,512,4096,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 7 7 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s36_d_5:=[[w2,w0,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 10 [0x5436121200]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def stop_T : Nat := 3038281783115937056
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[0,2,4,3,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,9,[3,0,4,5,2],false) := mkSlice (w := 2) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,8,[3,5,0,2,1],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,8,[1,2,5,4,0],true) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,7,[3,0,4,2,1],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (56294136361779,7,[0,2,3,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71777214294589695,6,[0,5,4,1,2],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3674993371882992384,6,[5,4,2,0],true) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18374966855136706560,6,[1,2,4,0],true) := mkSlice (w := 40) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (217020518514230019,6,[0,4,5,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (868082074056920076,6,[0,4,5,3],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4278255360,6,[1,2,4,0],true) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14699973487531969536,6,[2,5,4,0],true) := mkSlice (w := 10) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361641481138401520,5,[3,0,4,5,1],false) := mkSlice (w := 4) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (280375465148160,5,[1,5,0,2],true) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3435973836,5,[3,0,4,2],false) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14757395255531667456,5,[2,3,4,0],true) := mkSlice (w := 34) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (281470681743360,5,[1,3,2,0],true) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (225176545447116,5,[3,5,0,2],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1229782938247303441,4,[3,5,2,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4919131752989213764,4,[3,5,2,4],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (47851476196393130,4,[4,5,2,1],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (57421771435671756,4,[0,5,4,2],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,4,5,0],true) := mkSlice (w := 12) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (187647121205930,4,[5,2,3,1],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (264913582878960,4,[3,0,5,1],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1095216660735,4,[5,0,2,1],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (12297829379609722880,4,[1,2,3,4],true) := mkSlice (w := 33) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4042322160,4,[3,0,4,1],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (16711935,4,[0,4,2,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (71777214277877760,4,[2,1,4,0],true) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (65535,4,[3,2,0,1],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (50529027,4,[0,4,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (217020518463700992,4,[3,4,0],true) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (56075093029632,4,[5,0,2],true) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (202116108,4,[0,4,3],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (868082073854803968,4,[3,4,0],true) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (855651072,4,[4,2,0],true) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3422604288,4,[2,0,4],true) := mkSlice (w := 10) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (3674993371027341312,4,[2,4,0],true) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (14699973484109365248,4,[2,0,4],true) := mkSlice (w := 42) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (56294136348672,4,[3,2,0],true) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (280375465082880,4,[1,0,2],true) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (2852170240,3,[4,2,1],false) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (844437815230467,3,[0,5,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (18764712120593,3,[3,5,2],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (3311419785987,3,[5,3,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (11141290,3,[4,2,1],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (3377751260921868,3,[0,5,4],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (75058848482372,3,[3,5,2],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (13245679143948,3,[5,3,0],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (730144440490,3,[5,2,1],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (219043332147,3,[0,5,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (263882790727680,3,[1,5,0],true) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (12249977903424471040,3,[4,2,1],false) := mkSlice (w := 41) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (4026593280,3,[1,4,0],true) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (187647121162240,3,[1,3,2],true) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (13107,3,[2,3,0],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (61680,3,[3,0,1],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[0,2,4,3,5],false),(14757395258967641292,9,[3,0,4,5,2],false),(281470681808895,8,[3,5,0,2,1],false),(18374966859414961920,8,[1,2,5,4,0],true),(4294967295,7,[3,0,4,2,1],false),(56294136361779,7,[0,2,3,5],false),(71777214294589695,6,[0,5,4,1,2],false),(3674993371882992384,6,[5,4,2,0],true),(18374966855136706560,6,[1,2,4,0],true),(217020518514230019,6,[0,4,5,3],false),(868082074056920076,6,[0,4,5,3],false),(4278255360,6,[1,2,4,0],true),(14699973487531969536,6,[2,5,4,0],true),(17361641481138401520,5,[3,0,4,5,1],false),(280375465148160,5,[1,5,0,2],true),(3435973836,5,[3,0,4,2],false),(14757395255531667456,5,[2,3,4,0],true),(281470681743360,5,[1,3,2,0],true),(225176545447116,5,[3,5,0,2],false),(1229782938247303441,4,[3,5,2,4],false),(4919131752989213764,4,[3,5,2,4],false),(47851476196393130,4,[4,5,2,1],false),(57421771435671756,4,[0,5,4,2],false),(17294086455919964160,4,[1,4,5,0],true),(187647121205930,4,[5,2,3,1],false),(264913582878960,4,[3,0,5,1],false),(1095216660735,4,[5,0,2,1],false),(12297829379609722880,4,[1,2,3,4],true),(4042322160,4,[3,0,4,1],false),(16711935,4,[0,4,2,1],false),(71777214277877760,4,[2,1,4,0],true),(65535,4,[3,2,0,1],false),(50529027,4,[0,4,3],false),(217020518463700992,4,[3,4,0],true),(56075093029632,4,[5,0,2],true),(202116108,4,[0,4,3],false),(868082073854803968,4,[3,4,0],true),(855651072,4,[4,2,0],true),(3422604288,4,[2,0,4],true),(3674993371027341312,4,[2,4,0],true),(14699973484109365248,4,[2,0,4],true),(56294136348672,4,[3,2,0],true),(280375465082880,4,[1,0,2],true),(2852170240,3,[4,2,1],false),(844437815230467,3,[0,5,4],false),(18764712120593,3,[3,5,2],false),(3311419785987,3,[5,3,0],false),(11141290,3,[4,2,1],false),(3377751260921868,3,[0,5,4],false),(75058848482372,3,[3,5,2],false),(13245679143948,3,[5,3,0],false),(730144440490,3,[5,2,1],false),(219043332147,3,[0,5,2],false),(263882790727680,3,[1,5,0],true),(12249977903424471040,3,[4,2,1],false),(4026593280,3,[1,4,0],true),(187647121162240,3,[1,3,2],true),(13107,3,[2,3,0],false),(61680,3,[3,0,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_56
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_57
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_58
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(8,[]),(9,[]),(17,[]),(4,[]),(11,[]),(14,[]),(13,[]),(25,[]),(21,[]),(19,[]),(24,[]),(45,[]),(2,[]),(32,[]),(33,[]),(5,[]),(23,[]),(44,[]),(28,[]),(3,[]),(26,[]),(43,[]),(46,[]),(27,[]),(10,[]),(15,[]),(0,[]),(34,[]),(42,[]),(1,[]),(31,[]),(16,[]),(51,[]),(12,[]),(29,[]),(41,[]),(7,[]),(58,[]),(30,[]),(47,[]),(53,[]),(22,[]),(18,[]),(36,[]),(20,[]),(49,[]),(9,[(3,1,3)]),(55,[]),(35,[]),(48,[]),(56,[]),(2,[(2,2,3)]),(5,[(1,0,1)]),(9,[(1,0,1)]),(38,[]),(9,[(1,1,3)]),(2,[(0,2,3)]),(40,[]),(37,[]),(50,[]),(39,[]),(2,[(0,0,2)]),(2,[(2,0,2)]),(8,[(1,1,2)]),(10,[(3,1,3)]),(3,[(0,1,4)]),(9,[(2,0,1)]),(52,[]),(5,[(3,0,2)]),(3,[(3,1,4)]),(5,[(2,0,1)]),(2,[(3,2,3)]),(4,[(2,1,3)]),(3,[(0,4,1),(1,5,3)]),(54,[]),(33,[(2,0,1)]),(4,[(2,1,2)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(3,[(3,3,4)]),(5,[(3,1,2)]),(32,[(3,1,2)]),(3,[(1,1,3)]),(5,[(0,0,2)]),(5,[(3,0,3)]),(3,[(1,1,4)]),(3,[(1,3,4)]),(3,[(1,1,3),(1,3,4)]),(2,[(0,1,2)]),(2,[(0,0,3)]),(5,[(0,0,1)]),(5,[(3,0,1)]),(10,[(1,0,1)]),(2,[(2,0,2),(0,2,3)]),(1,[(1,1,2)]),(3,[(2,1,4)]),(3,[(1,1,3),(0,4,5)]),(5,[(3,0,3),(3,4,2)]),(8,[(0,1,3)]),(1,[(2,0,2)]),(5,[(0,0,3)]),(5,[(0,1,2)]),(11,[(3,2,3)]),(32,[(1,1,2)]),(36,[(2,0,1)]),(33,[(1,0,1)]),(2,[(0,2,3),(3,5,0)]),(1,[(3,2,3)]),(5,[(0,1,3)]),(9,[(1,0,3)]),(5,[(3,1,2),(3,4,3)]),(1,[(1,2,3)]),(1,[(2,1,2)]),(5,[(3,1,3)]),(10,[(1,1,3)]),(8,[(0,3,1),(1,4,2)]),(11,[(0,3,1),(1,4,2)]),(11,[(3,1,3)]),(11,[(0,1,3)]),(2,[(0,2,0),(3,5,1)]),(57,[]),(3,[(2,1,3)]),(8,[(3,1,3)]),(5,[(0,0,2),(3,4,3)]),(5,[(3,1,2),(1,4,0)]),(5,[(0,2,3)]),(10,[(1,0,3)]),(5,[(3,0,2),(0,0,1)]),(5,[(3,0,2),(1,4,1)]),(10,[(2,0,1)]),(35,[(3,1,2)]),(2,[(0,2,3),(3,5,1)]),(5,[(3,0,1),(0,0,2)]),(1,[(2,1,2),(1,5,4)]),(3,[(1,1,3),(0,1,4)]),(5,[(0,0,1),(3,4,2)]),(5,[(3,0,1),(3,0,2)]),(32,[(3,0,2)]),(0,[(1,0,1),(2,0,1)]),(1,[(1,2,3),(3,1,5)]),(1,[(1,2,4),(2,0,2)]),(5,[(0,0,3),(1,4,1)]),(1,[(1,2,3),(3,1,5),(3,6,0)]),(1,[(3,2,3),(1,5,1),(2,6,4)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(12,[(3,2,3)]),(33,[(0,0,2)]),(0,[(3,1,3),(1,5,0)]),(0,[(3,1,3),(1,5,4)]),(0,[(3,1,3),(3,5,0)]),(0,[(3,1,3),(3,5,4)]),(1,[(2,0,2),(1,5,1)]),(1,[(2,1,4),(2,0,1)]),(1,[(3,4,0),(1,5,1)]),(1,[(3,4,0),(1,5,3)]),(1,[(3,4,0),(3,5,1)]),(1,[(3,4,0),(3,5,3)]),(2,[(0,3,1),(3,5,0)]),(5,[(2,0,1),(3,0,1)]),(5,[(3,1,3),(0,0,1)]),(1,[(1,2,4),(2,0,2),(2,1,4)]),(1,[(3,1,0),(1,4,2),(0,1,6)]),(3,[(1,4,3),(1,1,3),(0,4,6)]),(0,[(1,0,4)]),(0,[(3,0,3)]),(11,[(0,2,3)]),(11,[(2,1,2)]),(0,[(0,0,3),(1,5,4)]),(0,[(0,0,3),(3,5,4)]),(0,[(2,0,1),(3,0,3)]),(0,[(2,0,1),(3,5,3)]),(0,[(3,0,3),(1,5,1)]),(1,[(0,1,0),(1,5,3)]),(1,[(0,1,0),(3,5,3)]),(1,[(1,1,2),(3,4,5)]),(1,[(1,1,4),(1,5,2)]),(1,[(1,1,4),(2,1,4)]),(1,[(1,2,3),(0,1,5)]),(1,[(1,2,4),(1,1,2)]),(1,[(1,2,4),(2,0,1)]),(1,[(1,2,4),(2,1,4)]),(1,[(1,4,2),(0,1,5)]),(1,[(1,4,2),(3,1,5)]),(1,[(2,0,2),(1,5,4)]),(1,[(2,0,2),(2,1,4)]),(1,[(2,0,2),(3,5,1)]),(1,[(2,1,4),(2,5,2)]),(1,[(2,1,4),(3,5,0)]),(1,[(3,1,0),(1,5,2)]),(1,[(3,1,0),(1,5,4)]),(1,[(3,2,3),(1,5,1)]),(1,[(3,2,3),(2,1,4)]),(1,[(3,2,3),(3,5,1)]),(5,[(0,1,3),(1,0,4)]),(5,[(0,1,3),(2,2,4)]),(5,[(3,1,3),(1,4,0)]),(8,[(1,1,2),(0,1,3)]),(1,[(1,2,3),(1,2,4),(2,0,1)]),(1,[(1,2,3),(1,2,4),(2,1,4)]),(1,[(1,4,2),(0,1,5),(3,6,0)]),(1,[(3,2,3),(3,5,1),(3,6,0)]),(0,[(3,0,4)]),(0,[(3,1,3)]),(1,[(1,1,4)]),(1,[(1,2,4)]),(1,[(2,0,1)]),(1,[(2,0,4)]),(1,[(2,1,4)]),(36,[(0,0,2)]),(0,[(0,0,3),(1,5,1)]),(0,[(1,0,1),(0,5,3)]),(0,[(1,0,1),(3,5,3)]),(0,[(1,0,4),(3,1,5)]),(0,[(2,0,1),(0,5,3)]),(0,[(2,0,1),(3,1,4)]),(0,[(3,0,4),(3,5,3)]),(1,[(0,1,0),(1,5,4)]),(1,[(1,0,2),(1,1,4)]),(1,[(1,0,2),(2,1,4)]),(1,[(1,1,2),(0,0,5)]),(1,[(1,1,2),(2,1,2)]),(1,[(1,1,3),(3,4,5)]),(1,[(1,1,4),(0,5,0)]),(1,[(1,1,4),(2,5,2)]),(1,[(1,1,4),(3,5,0)]),(1,[(1,2,3),(1,1,4)]),(1,[(1,2,3),(1,2,4)]),(1,[(1,2,3),(2,0,1)]),(1,[(1,2,3),(2,0,4)]),(1,[(1,2,3),(2,1,4)]),(1,[(1,2,4),(0,0,1)]),(1,[(1,4,2),(0,0,5)]),(1,[(2,0,2),(1,1,4)]),(1,[(2,1,2),(3,5,0)]),(1,[(2,1,4),(0,5,0)]),(1,[(2,1,4),(1,5,2)]),(1,[(2,1,4),(2,3,4)]),(1,[(3,2,3),(1,1,4)]),(1,[(3,2,3),(2,0,1)]),(1,[(3,2,3),(2,0,4)]),(1,[(3,4,0),(1,5,2)]),(5,[(0,0,1),(3,4,3)]),(1,[(0,1,0),(1,5,2),(1,4,2)]),(1,[(1,1,3),(3,4,5),(2,0,2)]),(1,[(1,1,3),(3,4,5),(3,2,3)]),(1,[(1,2,3),(1,2,4),(0,0,1)]),(1,[(1,4,2),(2,0,2),(1,6,4)]),(1,[(3,4,0),(1,2,3),(3,5,6)]),(1,[(3,4,0),(1,5,3),(3,2,6)]),(1,[(3,4,0),(3,2,3),(1,6,5)]),(1,[(3,4,0),(3,5,3),(1,6,2)]),(0,[(0,0,3)]),(0,[(0,0,4)]),(0,[(0,3,4)]),(0,[(1,1,4)]),(0,[(2,0,4)]),(0,[(2,3,4)]),(0,[(3,1,4)]),(1,[(0,0,1)]),(1,[(0,0,3)]),(1,[(0,1,3)]),(1,[(1,0,2)]),(1,[(1,1,3)]),(1,[(1,3,4)]),(1,[(2,0,3)]),(1,[(2,1,3)]),(1,[(2,3,4)]),(1,[(3,1,3)]),(8,[(1,1,3)]),(22,[(1,1,2)]),(33,[(0,1,2)]),(33,[(3,0,2)]),(35,[(0,0,1)]),(48,[(0,0,2)]),(0,[(0,3,4),(3,0,3)]),(0,[(1,0,4),(0,0,4)]),(0,[(2,0,4),(3,0,4)]),(0,[(2,0,4),(3,5,3)]),(0,[(2,3,4),(0,0,3)]),(0,[(3,0,3),(0,0,3)]),(0,[(3,1,3),(3,0,3)]),(1,[(0,0,3),(2,0,1)]),(1,[(0,1,0),(1,5,2)]),(1,[(0,1,0),(2,5,2)]),(1,[(0,1,3),(1,5,2)]),(1,[(1,1,2),(1,1,4)]),(1,[(1,1,2),(1,4,5)]),(1,[(1,1,2),(2,0,5)]),(1,[(1,1,3),(0,1,3)]),(1,[(1,1,3),(2,0,2)]),(1,[(1,1,3),(3,2,3)]),(1,[(1,1,3),(3,2,5)]),(1,[(1,1,4),(0,0,1)]),(1,[(1,1,4),(2,0,1)]),(1,[(1,2,3),(0,0,1)]),(1,[(1,2,3),(0,1,3)]),(1,[(1,2,3),(3,1,3)]),(1,[(1,2,3),(3,2,3)]),(1,[(1,2,3),(3,4,5)]),(1,[(1,3,4),(2,0,2)]),(1,[(1,4,2),(1,1,5)]),(1,[(1,4,2),(2,0,5)]),(1,[(1,4,2),(2,1,5)]),(1,[(2,0,1),(0,0,1)]),(1,[(2,0,2),(0,0,1)]),(1,[(2,0,2),(0,0,3)]),(1,[(2,0,2),(0,1,3)]),(1,[(2,0,2),(0,5,1)]),(1,[(2,0,2),(0,5,3)]),(1,[(2,0,2),(1,5,3)]),(1,[(2,0,2),(2,0,1)]),(1,[(2,0,2),(2,0,4)]),(1,[(2,0,2),(2,3,4)]),(1,[(2,0,2),(2,5,1)]),(1,[(2,0,2),(2,5,3)]),(1,[(2,0,2),(2,5,4)]),(1,[(2,0,2),(3,1,3)]),(1,[(2,0,2),(3,5,3)]),(1,[(2,0,3),(0,0,1)]),(1,[(2,0,3),(2,0,2)]),(1,[(2,0,4),(2,0,1)]),(1,[(2,1,2),(1,1,4)]),(1,[(2,1,2),(2,3,4)]),(1,[(2,1,3),(1,5,2)]),(1,[(2,1,3),(2,0,2)]),(1,[(2,1,3),(3,1,3)]),(1,[(2,1,3),(3,2,3)]),(1,[(2,1,3),(3,5,0)]),(1,[(3,1,3),(1,5,2)]),(1,[(3,1,3),(3,5,0)]),(1,[(3,2,3),(0,0,1)]),(3,[(2,4,3),(0,5,1)]),(5,[(0,0,3),(3,4,1)]),(0,[(0,0,3),(3,5,3),(3,5,4)]),(0,[(0,0,4),(1,0,4),(3,5,6)]),(0,[(3,0,3),(3,1,3),(3,6,4)]),(1,[(0,1,0),(1,2,3),(3,5,6)]),(1,[(0,1,0),(1,4,2),(3,1,6)]),(1,[(0,1,0),(1,5,2),(2,0,2)]),(1,[(0,1,0),(1,5,3),(2,0,2)]),(1,[(0,1,0),(1,5,3),(3,2,6)]),(1,[(0,1,0),(3,2,3),(1,6,5)]),(1,[(0,1,0),(3,5,0),(3,5,3)]),(1,[(0,1,0),(3,5,3),(1,6,2)]),(1,[(0,1,0),(3,5,3),(2,0,2)]),(1,[(0,1,3),(1,1,3),(3,5,6)]),(1,[(0,1,3),(1,5,2),(2,0,2)]),(1,[(1,1,2),(1,1,3),(3,4,6)]),(1,[(1,1,2),(1,5,3),(3,4,6)]),(1,[(1,1,3),(2,0,2),(3,2,5)]),(1,[(1,4,2),(2,0,2),(1,6,1)]),(1,[(1,4,2),(2,0,5),(1,2,3)]),(1,[(2,0,2),(0,5,1),(1,6,3)]),(1,[(2,0,2),(0,5,1),(3,6,3)]),(1,[(2,0,2),(1,5,1),(2,6,4)]),(1,[(2,0,2),(2,5,4),(1,6,3)]),(1,[(2,0,2),(2,5,4),(3,6,3)]),(1,[(2,1,2),(1,1,3),(3,4,6)]),(1,[(2,1,3),(2,0,2),(1,5,6)]),(1,[(2,1,3),(3,5,0),(2,6,2)]),(1,[(2,1,3),(3,5,0),(3,2,3)]),(1,[(3,1,0),(1,4,2),(3,1,6)]),(1,[(3,1,0),(1,5,2),(2,0,2)]),(1,[(3,1,0),(1,5,4),(1,2,3)]),(1,[(3,1,0),(1,5,4),(1,4,2)]),(1,[(3,1,0),(1,5,4),(1,6,2)]),(1,[(3,1,0),(1,5,4),(3,2,3)]),(1,[(3,1,0),(3,4,0),(3,6,3)]),(1,[(3,1,3),(2,0,2),(1,6,5)]),(1,[(3,1,3),(3,5,0),(1,2,3)]),(1,[(3,1,3),(3,5,0),(2,6,2)]),(1,[(3,4,0),(1,5,2),(2,0,2)]),(1,[(3,4,0),(1,5,3),(2,0,2)]),(1,[(3,4,0),(3,5,3),(2,0,2)]),(9,[(2,0,3)]),(27,[(0,0,1)]),(0,[(0,0,4),(1,5,1)]),(0,[(1,0,1),(0,0,3)]),(0,[(1,0,1),(3,0,3)]),(0,[(1,0,1),(3,1,3)]),(0,[(1,1,4),(1,0,1)]),(1,[(1,1,2),(0,0,3)]),(1,[(1,1,2),(1,5,3)]),(1,[(1,1,2),(2,0,1)]),(1,[(1,1,2),(2,0,4)]),(1,[(1,1,2),(2,1,4)]),(1,[(1,1,2),(2,3,4)]),(1,[(1,1,2),(3,1,3)]),(1,[(1,1,2),(3,5,3)]),(1,[(1,1,3),(1,1,2)]),(1,[(1,1,3),(2,1,2)]),(1,[(1,2,3),(0,4,5)]),(1,[(1,3,4),(1,1,2)]),(1,[(1,3,4),(2,1,2)]),(1,[(2,0,3),(1,1,2)]),(1,[(2,0,3),(2,1,2)]),(1,[(2,1,2),(0,0,3)]),(1,[(2,1,2),(1,5,3)]),(1,[(2,1,2),(2,0,1)]),(1,[(2,1,2),(2,0,4)]),(1,[(2,1,2),(2,1,4)]),(1,[(2,1,2),(3,1,3)]),(1,[(2,1,2),(3,5,3)]),(1,[(2,1,2),(3,5,4)]),(1,[(2,1,4),(0,0,1)]),(3,[(1,4,3),(0,1,5)]),(0,[(1,0,1),(3,1,3),(1,6,4)]),(0,[(3,0,3),(3,1,3),(3,6,0)]),(0,[(3,1,3),(1,5,0),(1,5,4)]),(0,[(3,1,3),(1,5,0),(3,5,4)]),(0,[(3,1,3),(3,5,0),(1,5,4)]),(0,[(3,1,3),(3,5,0),(3,5,4)]),(1,[(0,1,0),(1,5,2),(2,0,3)]),(1,[(0,1,0),(2,5,2),(1,6,4)]),(1,[(1,1,2),(1,1,3),(3,2,6)]),(1,[(1,1,2),(1,4,2),(0,1,6)]),(1,[(1,1,2),(1,4,2),(3,4,5)]),(1,[(1,1,2),(2,1,2),(1,6,4)]),(1,[(1,1,2),(3,1,3),(1,6,2)]),(1,[(1,1,2),(3,1,3),(3,6,0)]),(1,[(1,1,2),(3,4,0),(1,6,3)]),(1,[(1,1,2),(3,4,0),(1,6,5)]),(1,[(1,1,2),(3,4,0),(3,6,3)]),(1,[(1,1,2),(3,5,3),(3,6,0)]),(1,[(1,1,4),(1,1,2),(2,5,2)]),(1,[(1,2,3),(2,0,4),(2,0,1)]),(1,[(1,2,3),(2,1,4),(2,0,1)]),(1,[(1,2,3),(3,1,5),(3,4,5)]),(1,[(1,2,4),(1,1,2),(2,1,4)]),(1,[(1,2,4),(2,1,4),(2,0,1)]),(1,[(1,4,2),(0,0,5),(1,2,3)]),(1,[(1,4,2),(0,1,5),(2,0,2)]),(1,[(1,4,2),(1,1,5),(1,2,3)]),(1,[(1,4,2),(1,1,5),(2,0,2)]),(1,[(1,4,2),(2,0,2),(3,6,1)]),(1,[(1,4,2),(2,0,5),(1,6,1)]),(1,[(1,4,2),(2,1,5),(1,2,3)]),(1,[(1,4,2),(2,1,5),(2,0,2)]),(1,[(2,0,2),(0,5,1),(1,5,3)]),(1,[(2,0,2),(0,5,1),(1,6,4)]),(1,[(2,0,2),(1,5,3),(3,1,6)]),(1,[(2,0,2),(2,5,1),(3,5,3)]),(1,[(2,0,2),(2,5,3),(1,6,1)]),(1,[(2,0,2),(2,5,3),(1,6,4)]),(1,[(2,0,2),(2,5,4),(1,6,1)]),(1,[(2,0,2),(3,5,3),(1,1,6)]),(1,[(2,1,2),(2,1,4),(2,3,4)]),(1,[(2,1,2),(3,1,3),(3,6,0)]),(1,[(2,1,2),(3,4,0),(1,5,6)]),(1,[(2,1,2),(3,4,0),(1,6,3)]),(1,[(2,1,2),(3,4,0),(3,6,3)]),(1,[(2,1,2),(3,5,3),(2,0,6)]),(1,[(2,1,4),(3,1,0),(1,6,2)]),(1,[(3,1,0),(1,5,2),(0,0,3)]),(1,[(3,1,0),(1,5,2),(1,1,2)]),(1,[(3,1,0),(1,5,2),(3,4,0)]),(1,[(3,1,0),(3,4,0),(1,6,2)]),(1,[(3,1,3),(1,2,3),(3,4,6)]),(1,[(3,1,3),(1,5,2),(3,4,6)]),(1,[(3,1,3),(2,0,2),(1,6,3)]),(1,[(3,2,3),(2,0,4),(2,0,1)]),(1,[(3,2,3),(2,1,4),(2,0,1)]),(1,[(3,4,0),(1,5,1),(1,2,3)]),(1,[(3,4,0),(1,5,1),(1,5,3)]),(1,[(3,4,0),(1,5,1),(2,0,2)]),(1,[(3,4,0),(1,5,1),(2,6,2)]),(1,[(3,4,0),(1,5,1),(3,2,3)]),(1,[(3,4,0),(1,5,1),(3,5,3)]),(1,[(3,4,0),(3,5,1),(1,5,3)]),(1,[(3,4,0),(3,5,1),(3,5,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,10,12,13,14,19,25,27,29,32,33,34,35,37,42,49,51,53,59],[2,3,4,9,15,26,28,31,36,38,43,44,46,47,48,52,55,58,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,1024,4096,8192,16384,524288,33554432,134217728,536870912,4294967296,8589934592,17179869184,34359738368,137438953472,4398046511104,562949953421312,2251799813685248,9007199254740992,576460752303423488]
def stop_QM : List Nat := [4,8,16,512,32768,67108864,268435456,2147483648,68719476736,274877906944,8796093022208,17592186044416,70368744177664,140737488355328,281474976710656,4503599627370496,36028797018963968,288230376151711744,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 472 472 524287 19 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,4398054899728]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,3,0,12,2,8,9,14,7,15,6,5,10,18,11,4],[23,22,38,16,25,33,17,19,29,21,13,28,47,36,41,44],[46,26,53,34,40,32,24,56,50,35,52,51,54,67,45,31],[48,43,49,42,57,81,74,62,64,65,63,39,69,85,60,66],[70,71,73,76,20,68,72,98,82,84,37,80,111,79,83,86],[77,78,87,88,89,58,93,94,117,110,55,95,97,90,96,125],[100,105,101,103,116,99,104,107,30,75,108,112,113,120,124,475],[477,92,118,129,479,518,519,106,114,115,476,484,485,509,520,123],[472,473,474,503,507,510,511,512,522,607,637,638,91,126,128,478],[480,482,483,487,491,492,493,504,506,508,515,669,777,27,119,122],[127,133,134,481,486,489,490,494,505,514,521,573,587,653,746,756],[842,843,844,854,102,130,131,132,137,161,488,495,499,500,501,513],[516,523,536,547,571,572,575,576,591,594,615,626,631,636,639,660],[663,664,665,676,700,702,717,735,739,740,741,745,135,136,517,525],[529,538,542,555,558,564,567,569,570,574,585,602,603,606,608,616],[618,622,628,629,633,634,635,643,644,645,646,649,656,662,666,673],[696,697,705,707,718,734,742,744,751,754,846]]
def stop_d_4:=[[w8,w438,w2,w6,w5],[w50,w72,w88,w2,w3],[w50,w72,w76,w2,w3],[w25,w2,w1,w42,w85],[w108,w2,w334,w4,w6],[w2,w492,w1,w4,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 6 = stop_d_4.length := rfl
def stop_d_5:=[[w46,w17,w0,w1,w32,w5],[w81,w50,w2,w0,w6],[w37,w152,w2,w0,w1,w6],[w37,w26,w0,w97,w6,w5],[w37,w17,w0,w97,w6,w5],[w261,w8,w2,w0,w1],[w262,w156,w2,w0,w4,w5],[w8,w7,w2,w0,w171,w5],[w8,w279,w2,w0,w6,w5],[w8,w180,w18,w2,w6,w5],[w8,w182,w2,w0,w6,w5],[w8,w26,w190,w0,w6,w5],[w8,w127,w2,w0,w1,w6],[w8,w187,w2,w0,w1,w5],[w8,w156,w2,w0,w6,w5],[w177,w39,w2,w0,w1,w6],[w7,w18,w12,w4,w6,w9],[w182,w2,w0,w4,w6,w5],[w50,w25,w88,w2,w3],[w50,w25,w76,w2,w3],[w50,w67,w2,w0,w6,w9],[w50,w88,w2,w0,w6],[w50,w2,w0,w4,w6,w146],[w18,w108,w2,w1,w4,w6],[w18,w2,w48,w4,w6,w9],[w25,w12,w2,w1,w131,w3],[w25,w12,w2,w1,w3,w85],[w25,w127,w230,w2,w1,w3],[w25,w2,w1,w51,w3,w42],[w25,w2,w1,w4,w10,w85],[w25,w2,w1,w3,w249,w5],[w12,w108,w2,w0,w1,w6],[w12,w305,w2,w0,w4,w6],[w12,w189,w2,w0,w4,w6],[w12,w17,w0,w1,w51,w3],[w12,w17,w0,w1,w3,w123],[w12,w2,w0,w1,w131,w6],[w12,w2,w0,w1,w110,w6],[w12,w2,w0,w1,w6,w85],[w295,w2,w0,w1,w6,w9],[w67,w2,w0,w344,w6,w9],[w127,w230,w2,w36,w1,w3],[w187,w2,w0,w1,w4,w9],[w56,w2,w47,w0,w1,w6],[w156,w2,w0,w4,w6,w9],[w310,w2,w0,w4,w6,w9],[w319,w2,w0,w1,w6,w5],[w2,w47,w0,w1,w144,w6],[w2,w0,w1,w4,w366,w6],[w2,w0,w1,w42,w85],[w2,w0,w1,w249,w6,w5],[w2,w198,w48,w4,w6,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 89 [0x5b2b2b5b4d2bdbdd,0xbdb3d7f335b5b30f,0x54f30f5b5c33b3b6,0x1f7b7ba1f7b0c2e3,0xf77cb0e7ba1f64fa,0xb4d4d2b5b37b7b74,0xb7b2d0df970df2b2,0xf43f43f0cf3f15b7,0x6b36b34c74c33c53,0x971df330f3f1fa0f,0xbabab0e371e3e2f,0xc0c43fa0f0b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 52 = stop_d_5.length := rfl
def stop_d_6_0:=[[w150,w8,w7,w2,w0,w6,w5],[w64,w8,w39,w2,w0,w1,w6],[w64,w2,w0,w1,w4,w121,w6],[w46,w19,w17,w0,w1,w3,w5],[w46,w2,w0,w1,w32,w6,w5],[w29,w8,w26,w2,w0,w1,w5],[w29,w26,w2,w0,w1,w4,w9],[w29,w26,w0,w1,w4,w10,w5],[w29,w26,w0,w1,w4,w9],[w105,w81,w2,w0,w1,w3,w5],[w105,w81,w2,w0,w1,w27,w5],[w105,w8,w2,w0,w1,w27,w5],[w105,w7,w2,w0,w4,w27,w5],[w105,w2,w0,w1,w4,w27,w9],[w105,w2,w0,w1,w4,w6,w9],[w211,w8,w2,w0,w1,w6,w5],[w211,w2,w0,w1,w4,w6,w9],[w378,w2,w0,w1,w4,w6,w5],[w65,w12,w17,w0,w1,w3,w5],[w65,w12,w2,w0,w1,w6,w9],[w65,w24,w2,w0,w4,w6,w9],[w65,w2,w0,w1,w145,w9],[w81,w14,w2,w0,w1,w27,w5],[w81,w7,w2,w0,w27,w5],[w81,w2,w0,w1,w3,w27,w98],[w81,w2,w0,w1,w3,w85],[w81,w2,w0,w1,w27,w98],[w81,w2,w0,w1,w27,w9],[w81,w2,w0,w1,w6,w9],[w175,w2,w0,w1,w3,w149],[w175,w2,w0,w1,w10,w6,w5],[w175,w2,w0,w1,w6,w9],[w92,w8,w17,w2,w0,w1,w5],[w92,w8,w2,w0,w1,w6,w30],[w92,w17,w2,w0,w1,w4,w9],[w92,w17,w0,w1,w4,w10,w5],[w124,w8,w55,w2,w0,w5],[w124,w8,w2,w0,w1,w5],[w124,w55,w2,w0,w4,w10,w5],[w124,w186,w2,w0,w4,w10,w5],[w124,w2,w0,w1,w4,w10,w5],[w380,w2,w0,w1,w4,w3],[w37,w152,w2,w0,w1,w3],[w37,w8,w7,w2,w0,w6,w5],[w37,w8,w26,w0,w1,w6,w5],[w37,w8,w17,w0,w1,w6,w5],[w37,w7,w2,w0,w4,w6,w5],[w37,w58,w2,w0,w4,w6,w5],[w37,w26,w0,w1,w4,w6,w5],[w37,w134,w2,w0,w1,w6,w5],[w37,w17,w0,w1,w4,w6,w5],[w37,w2,w0,w1,w204,w6,w5],[w37,w2,w0,w1,w32,w6,w5],[w37,w2,w0,w97,w6,w5],[w261,w2,w0,w1,w4,w3],[w381,w2,w0,w1,w4,w3],[w152,w8,w2,w0,w1,w32],[w152,w2,w0,w1,w4,w32,w6],[w262,w109,w2,w0,w4,w3,w5],[w54,w93,w2,w0,w1,w4,w23],[w54,w93,w2,w0,w1,w3],[w54,w93,w2,w0,w1,w23],[w54,w20,w2,w0,w1,w4,w23],[w54,w20,w2,w0,w1,w23],[w54,w306,w2,w0,w1,w5],[w54,w2,w47,w0,w1,w23,w5],[w54,w2,w0,w1,w4,w23,w9],[w54,w2,w0,w1,w4,w23,w99],[w54,w2,w0,w1,w3,w99],[w54,w2,w0,w1,w206,w23,w5],[w54,w2,w0,w1,w23,w9],[w54,w2,w0,w1,w23,w99],[w54,w2,w0,w1,w10,w6,w5],[w382,w12,w2,w0,w1,w4,w104],[w93,w8,w2,w0,w1,w4,w23],[w93,w8,w2,w0,w1,w23],[w93,w12,w2,w0,w1,w4,w23],[w93,w2,w0,w1,w4,w10,w6],[w93,w2,w0,w1,w23,w45],[w93,w2,w0,w1,w23,w147],[w94,w8,w26,w0,w1,w6,w5],[w94,w8,w17,w0,w1,w6,w5],[w94,w2,w47,w0,w1,w6,w5],[w94,w2,w0,w1,w6,w5,w98],[w153,w2,w0,w1,w3,w110],[w153,w2,w0,w1,w3,w70],[w153,w2,w0,w1,w6,w5],[w265,w8,w2,w0,w1,w6,w5],[w387,w8,w2,w0,w1,w6,w5],[w14,w7,w2,w0,w4,w27,w5],[w267,w8,w2,w0,w1,w5],[w268,w8,w2,w0,w1,w75],[w272,w2,w0,w1,w6,w5],[w8,w398,w2,w0,w1,w6],[w8,w86,w7,w2,w0,w1,w5],[w8,w86,w31,w2,w0,w1],[w8,w86,w60,w2,w0,w1],[w8,w7,w12,w2,w0,w6,w5],[w8,w7,w26,w2,w0,w6,w5],[w8,w7,w26,w0,w6,w5],[w8,w7,w17,w0,w6,w5],[w8,w7,w2,w0,w1,w42,w5],[w8,w7,w2,w0,w120,w5],[w8,w7,w2,w0,w27,w5],[w8,w7,w2,w0,w6,w5,w30],[w8,w279,w2,w0,w1,w3,w5],[w8,w180,w2,w0,w6,w5],[w8,w182,w2,w0,w1,w3,w5],[w8,w280,w2,w0,w6,w5],[w8,w285,w2,w0,w1,w5],[w8,w286,w2,w0,w1,w5],[w8,w287,w2,w0,w1,w5],[w8,w427,w2,w0,w1,w3],[w8,w55,w2,w0,w6,w5],[w8,w12,w26,w0,w1,w6,w5],[w8,w12,w17,w0,w1,w6,w5],[w8,w26,w19,w0,w1,w6,w5],[w8,w26,w2,w0,w97,w6,w5],[w8,w300,w2,w0,w1,w5],[w8,w39,w2,w0,w1,w6,w98],[w8,w301,w2,w0,w1,w6,w5],[w8,w227,w2,w0,w1,w6,w5],[w8,w127,w2,w0,w1,w3],[w8,w114,w2,w0,w1,w6],[w8,w56,w2,w0,w1,w6],[w8,w109,w2,w0,w3,w5],[w8,w24,w2,w47,w0,w6,w5],[w8,w24,w2,w0,w6,w53,w5],[w8,w190,w2,w0,w6,w5],[w8,w68,w2,w0,w1,w6,w5],[w8,w19,w17,w0,w1,w6,w5],[w8,w17,w2,w0,w1,w53,w5],[w8,w17,w2,w0,w97,w6,w5],[w8,w194,w2,w0,w1,w6,w5],[w8,w135,w2,w0,w1,w6,w5],[w8,w60,w2,w0,w1,w6,w30],[w8,w322,w2,w0,w1,w6,w5],[w8,w324,w2,w0,w1,w6,w5],[w8,w232,w2,w0,w1,w6,w5],[w8,w2,w325,w0,w1,w6,w5],[w8,w2,w136,w0,w1,w6,w5],[w8,w2,w195,w0,w1,w6,w5],[w8,w2,w47,w0,w1,w23,w5],[w8,w2,w77,w0,w1,w6,w5],[w8,w2,w0,w1,w51,w6],[w8,w2,w0,w1,w4,w23,w99],[w8,w2,w0,w1,w75,w377],[w8,w2,w0,w1,w42,w132,w5],[w8,w2,w0,w1,w144,w6],[w8,w2,w0,w1,w23,w99],[w8,w2,w0,w1,w32,w255],[w8,w2,w0,w1,w122,w30],[w8,w2,w0,w1,w367,w5],[w8,w2,w0,w1,w567,w6,w5],[w8,w2,w0,w1,w368,w6,w5],[w8,w2,w0,w1,w171,w5],[w8,w2,w0,w1,w27,w98],[w8,w2,w0,w1,w6,w123],[w8,w2,w0,w1,w6,w252,w5],[w8,w2,w0,w1,w6,w172],[w8,w2,w0,w1,w6,w253],[w8,w2,w0,w1,w6,w79],[w8,w2,w0,w1,w6,w80],[w8,w2,w0,w1,w6,w111],[w8,w2,w0,w1,w6,w587],[w8,w2,w0,w1,w132,w5],[w8,w2,w0,w1,w373,w5],[w8,w2,w0,w1,w374,w5],[w8,w2,w0,w341,w6,w5],[w8,w2,w0,w163,w6,w5],[w8,w2,w0,w164,w6,w5],[w8,w2,w0,w48,w6,w5],[w8,w2,w0,w103,w6,w5],[w177,w39,w2,w0,w1,w3],[w177,w2,w0,w1,w6,w5],[w20,w12,w2,w0,w1,w4,w23],[w20,w12,w2,w0,w1,w4,w104],[w20,w109,w2,w0,w4,w3],[w20,w2,w0,w1,w23,w147],[w215,w2,w0,w1,w4,w75],[w178,w2,w0,w1,w73,w4,w3],[w178,w2,w0,w1,w4,w32],[w86,w7,w31,w2,w0,w4,w3],[w86,w2,w0,w1,w4,w41,w5],[w86,w2,w0,w1,w4,w122],[w274,w2,w0,w1,w4,w10,w6],[w408,w2,w0,w1,w4,w3],[w411,w2,w0,w1,w3,w9],[w219,w2,w0,w4,w6,w9],[w7,w12,w2,w0,w1,w51,w3],[w7,w12,w2,w0,w4,w6,w9],[w7,w26,w2,w0,w4,w6,w9],[w7,w26,w0,w4,w10,w6,w5],[w7,w26,w0,w4,w6,w9],[w7,w17,w0,w4,w6,w9],[w7,w2,w0,w4,w3,w171,w5],[w7,w2,w0,w4,w120,w9],[w7,w2,w0,w4,w27,w9],[w278,w2,w0,w4,w6,w9],[w182,w2,w0,w1,w4,w3,w5],[w11,w12,w17,w0,w1,w3,w5],[w11,w12,w2,w0,w1,w6,w9],[w283,w2,w0,w1,w131,w3],[w58,w26,w0,w4,w10,w6,w5],[w58,w2,w0,w4,w27,w5],[w58,w2,w0,w4,w6,w5,w148],[w31,w88,w2,w0,w1,w3],[w428,w17,w2,w0,w4,w3,w111],[w55,w17,w2,w0,w4,w3,w5],[w55,w2,w0,w4,w10,w6,w5],[w50,w26,w2,w0,w4,w6,w9],[w50,w95,w2,w0,w4,w6],[w50,w88,w2,w0,w1,w3],[w50,w76,w2,w0,w1,w3],[w50,w17,w2,w0,w4,w6,w9],[w50,w2,w0,w4,w27,w6],[w186,w2,w0,w4,w10,w6,w5],[w430,w2,w0,w4,w3,w5],[w431,w2,w0,w1,w4,w3,w5],[w448,w2,w0,w1,w4,w3],[w12,w67,w17,w0,w1,w3,w5],[w12,w453,w0,w1,w4,w104,w5],[w12,w26,w0,w1,w4,w6,w9],[w12,w114,w17,w0,w1,w4,w3],[w12,w56,w2,w0,w1,w3,w6],[w12,w108,w2,w0,w1,w3],[w12,w305,w2,w0,w1,w4,w3],[w12,w189,w2,w0,w1,w4,w3],[w12,w24,w2,w0,w4,w6,w9],[w12,w128,w2,w0,w4,w6,w9],[w12,w19,w2,w0,w1,w6,w9],[w12,w17,w0,w1,w74,w3,w5],[w12,w17,w0,w1,w4,w3,w111],[w12,w17,w0,w1,w4,w23,w5],[w12,w17,w0,w1,w4,w104,w5],[w12,w17,w0,w1,w4,w6,w9],[w12,w2,w0,w1,w51,w3,w6],[w12,w2,w0,w1,w131,w3],[w12,w2,w0,w1,w4,w23,w9],[w12,w2,w0,w1,w4,w23,w99],[w12,w2,w0,w1,w4,w104,w9],[w12,w2,w0,w1,w4,w104,w588],[w12,w2,w0,w1,w3,w110],[w12,w2,w0,w1,w3,w6,w123],[w12,w2,w0,w1,w3,w85],[w12,w2,w0,w1,w75,w6,w5],[w12,w2,w0,w1,w32,w6,w5],[w12,w2,w0,w48,w4,w6,w9],[w295,w2,w0,w1,w3,w6,w5],[w67,w114,w2,w0,w1,w3],[w67,w2,w0,w1,w4,w6,w9],[w67,w2,w0,w1,w3,w111],[w67,w2,w0,w1,w23,w5],[w67,w2,w0,w1,w10,w6,w5],[w67,w2,w0,w1,w6,w5,w9],[w67,w2,w0,w1,w6,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 52) (nx := stop_x_5) (decHints stop_P 2214 [0x4f85f2ba1c5555f,0x54f54f03cb34f5d3,0xf5b5e6f3514fa0f,0x5b5bab2e55b50e33,0xf9c9c550a0df5335,0x4f6b1e35b1155ba7,0xfab5b30fa4fa5b9,0xc7934c3aff01dfa,0xbab5b551ea70e57b,0x9c0b55bebeb55eba,0x7b7b2b2b7b9c6b6b,0xebab2e0b7b7b9c9c,0x2b7b7beb0eab2e0b,0x2b0b0bdb7beb7b2b,0x2b9c2b1e0b2b2b9c,0xb30f5b3e0b5e2b9c,0xb5b2b2b0e5bab7b5,0xb0b5bdb0b0b5b5be,0xab7b5b30f5b7b3c0,0xb2b1e5b4c0df0e5b,0xb64f4d0e5bebeb2,0xd70b0b5b5b0b5b5b,0x4c0df77bb7bb2e77,0x4c0df77cb77d777d,0xd4b4bcb7cb7cb0e7,0x75b5b2c12ce7f510,0x7f3de7f51ec0b76c,0xe580f55db551100e,0xb511550062f0e2c0,0x52c52c580f62f2cd,0x7112c44c2c992c75,0x3eb3ebeb6b11884c,0x74f5c3e36b36b3eb,0xf55adc2ba35c65f3,0x4a0dff3fa55d7f43,0x7f2b5cdc2ba6f35f,0xdf311df35f3aa3fd,0x74f32b330cd4f4a0,0xb2ba0e2bed2b2baa,0x3ff3fa3dc2b2bdb5,0xbcbcdc2baa10fa34,0xf1db115c33b3b16b,0x6b115c3661166b53,0x30b0b3eb36b36beb,0x3136b1e35c30b0b3,0xcd1f34c349b374f3,0x35b3e3ec3ec3ec3e,0xf35c3d1f35c35b3,0xf34c35b1e35b3e38,0xb5e300f3d1f35cd1,0xbeb2b2b0e35b1e35,0xc5c3d1f0e2bab1e2,0x2f62f34c92f62f34,0xf35b3e300f300f9,0x35c00f300f5b35b0,0x5cec00f2b28d2bbd,0x5b35b335b3e392f3,0xe392f35cec0e380f,0x80f5b35b5c0e35b3,0xb74c0e3dc2b380f3,0xb330b380f35c0b0,0x1e34c35b1e35b2e3,0x35b3d1f1e3b2f35c,0x3b2f35cec0e35c0e,0x1f35c0e35b3d1f1e,0xf3ca3f355a66f55d,0xebab0cd4f7b7b3b3,0x2b7b7beb0eab2e0b,0x2b0b0b4d7beb7b2b,0x2e2bdc0e2b0b0b2b,0x2bdbdb0b0b2b2bdb,0x7b2bdc0e2b0b0b2b,0xb2b7b0e2bc0f2b2b,0x2b17b7b2b2b3b3b2,0x61100a7f432b2b53,0xececebec80f80f1e,0xb5abab0b0beb55db,0xe2b0b0bb30df0e5a,0xb32c2b0e3dc2b001,0xb5bdb00aa11dc2b2,0x5b7b5b30f5b005bd,0xf5aa3e5b0c5b5b7b,0x1dbdb9c62f032ca1,0xc2c002c32c9c0e31,0x3f30e16680f2c0e9,0x1af5c36630d33005,0xb35c5b96fdc35c2b,0x535b5b555b5330f5,0x53350e33e5330e53,0x663363dc2b8d55b5,0x7b7b2b2b7b9c7b6b,0x362fd0f2c57b9c9c,0x5351ea55f2593f5c,0xc25586f0c118b30e,0x1e35b0e33ea65f38,0xb3b3e5115c35b3ed,0xa52b55333e511553,0xb2b0b0b551e33e5a,0xc2b9c2b11002b2bd,0x30e53500aa10e2b9,0xf55a5562f2c1e18b,0x6f5311df35f55ad7,0xba2bdc43fa2b66f6,0x115b7b0b0b5b75f2,0xb3e41df5b0e30d5b,0x58b6daa2c2bdb2b5,0x2c562f358b6d0c2b,0x36653f19c110066b,0x7b0b0b5b7b104f5c,0x5b0e330f5b5b7b5b,0x2b7b330e5b33f0df,0xe3dc2b000e2bf5f,0xb6337b2b2b333f2b,0xc65fa3b3b6635c3,0xea5c396f7c3c5c3,0x38b33aa2baa30ea3,0xb2b5c375f2e33b0e,0x350d14f35a3536d8,0x7bdb13dc2bf3f2ba,0xd0f5b136d8b2ba33,0x4f0d35a36d8b2b35,0x536d8b353315b530,0x6d8bdb2b35562f15,0xf42fa36d8b52c52b,0x5c0df1136d8b55d0,0xb3c42fa36d8b55c3,0x2bdc2b002b7b2b52,0x50a1f03e511f52b5,0x5db000e50eab00eb,0x3f53b8d2bac1fdb5,0xc2b0b0b2b7b0e2bb,0x7b2b2b333f2b0e3d,0xe35b31133033033,0x3eb80f380f5b115c,0xb0e35c36b3113300,0xb3b006b36b6b36b6,0x31e130d115c310b3,0x5335c331330053f1,0xc2b52b6d8b0ca315,0x5bdb55b52b6d8b0,0xf5b30f5bdb105b5b,0xb3e12e5b2c5b5b93,0xe0b2b2bdb2b5b15,0x5110e2b9c2b9c2b1,0x7b0b0b2b52b3c0b1,0x511f52b52bdc2b2b,0xb51516d8b3c0df3e,0x52c52b52bdc2b002,0xe3dc2b002b2b111e,0xb511dc2b2b32c2b0,0x52c52b52bdc2b002,0xe3dc2b002b2b111e,0xb3e1dc2b2b32c2b0,0x5b0d3330f5b005bd,0xea75e10e5b32c5b3,0x5b30f5b05ba0a5b1,0xe11e5b0c0e5b3c3c,0x4e52b55dc2b003,0xd0d003c7e536b2b,0x3e5e80df537b0d53,0x11e58b5353dc2baa,0x58b530e53dc2baa1,0x2b2b7baa2b3c111e,0xa111e58b5355aadc,0x1e58b530e53dc2ba,0x8b5353b7fd0faa11,0x6611661e066111e5,0xf13362f0c185f5c3,0x113c0c3c30c0c385,0x3b35c3b73774c34c,0x35b3d1f0e303301e,0xab001ecbd1f35c0e,0x31e5ebdb55ebdbab,0x1e35c2e300eb6bac,0x2b35c33b3b29c4c9,0xbeb0b0b558866553,0xb7b2b2b7b7bababe,0x930e5354deb4d7be,0x2b8d36f551e39511,0xff7f34c0c6c0dfdc,0xc5b330f5b34c5b58,0xe53535b5b555b535,0x4c1955b553352e36,0xe70e3b333b3493f,0x3556b97b7b4c997b,0x935b34c1e395111e,0x7d5f6ba6f249b4c3,0xb00ebaba0f74ce5f,0x7799004499ab9ebe,0xe6bcbcb44330f5b,0x2b1d5c957bcb6b7b,0xb6b4d000e2b6b0e,0xc91e2b6b2b6b2b0b,0xdf70760ac7900f0a,0x15b94c5b19733011,0x20f39933993730e9,0x5bb5fdd0e4d94d11,0x4d2b6b6b7b94c95b,0xf6b0e4d002b2b4d,0xd0df970df4d4d7b0,0xf7ba1f0e7b490df2,0xb0b4d4db5f4d7bb6,0xcb74b4b000e7cb70,0x95f1e7cb77d74d4d,0xd1a5fdb4c93317cb,0xf4c95151445545b4,0xb5b4c590e55b5bc6,0x4c31155b64f5b3c5,0x49b3b3b63b6635c9,0xe9eb6b6b94b4b992,0x55ad1fbd0bbebeb1,0xf2bd1f0bf1fabd7f,0x3eb1e08d1b361b24,0xc384f5c2e30b0b0e,0x3cd6f34cc5f00f74,0x5f0c74c5d6f0c34c,0x5bdd1fbd00384f1c,0xd2ba0f6d5f2b35fa,0xeeb00f1eeb00a4f8,0x1f1dfa0fa1f0eab0,0xc34c34c0b0bebe5f,0xf0e3eb0b0b74c74,0xb0b324f5c4e3eb0,0xa4f8d2ba0f694f2b,0xfebebf6f3eeb0b0b,0xfeb6bf1f0eabeb00,0xba4febf1f2f1dfa0,0x31ba0f5b30f0b0be,0x8d1b32b0c783f68f,0xb331bec331becb4f,0xf7a76d5b1b1b31b1,0xb5b2e1b331b00fa0,0x31b2b3300f5b00f1,0x1bdc1e31b2b0e1b3,0xbc4f5b30f2bec2af,0xf5b35bab3330f5b5,0x5ba5f5b330e5b32a,236]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w67,w2,w0,w344,w3,w6,w5],[w450,w2,w0,w1,w27,w5],[w451,w2,w0,w1,w4,w3,w5],[w26,w19,w0,w1,w4,w6,w9],[w26,w0,w1,w139,w4,w6,w5],[w26,w0,w1,w4,w32,w6,w5],[w39,w17,w0,w1,w4,w10,w5],[w39,w2,w0,w1,w4,w142,w6],[w227,w0,w1,w4,w10,w6,w5],[w127,w230,w2,w0,w1,w3],[w127,w2,w0,w1,w4,w3,w6],[w187,w2,w0,w1,w4,w3,w5],[w187,w0,w1,w4,w3,w5],[w114,w2,w0,w1,w4,w3,w111],[w114,w2,w0,w1,w4,w10,w6],[w457,w2,w0,w1,w4,w6],[w304,w2,w0,w1,w6,w5],[w56,w2,w47,w0,w1,w3],[w56,w2,w0,w1,w4,w32,w6],[w56,w2,w0,w1,w4,w10,w6],[w56,w2,w0,w1,w3,w42],[w108,w19,w2,w0,w1,w4,w6],[w108,w88,w2,w0,w1,w3],[w108,w2,w0,w1,w4,w6],[w109,w2,w0,w4,w3,w558,w5],[w109,w2,w0,w4,w3,w9],[w109,w2,w0,w3,w45,w5],[w156,w2,w0,w4,w3,w6,w5],[w156,w2,w0,w4,w3,w5],[w189,w2,w0,w4,w6],[w24,w2,w47,w0,w4,w6,w5],[w24,w2,w0,w4,w6,w53,w9],[w310,w2,w0,w4,w3,w6,w5],[w311,w2,w0,w6,w5],[w68,w2,w0,w1,w4,w6,w9],[w19,w17,w0,w1,w4,w6,w9],[w19,w2,w47,w0,w1,w6,w5],[w19,w2,w0,w1,w4,w110,w6],[w88,w2,w0,w1,w6,w5],[w88,w2,w0,w1,w6,w9],[w76,w17,w2,w0,w1,w3,w5],[w76,w2,w0,w1,w10,w6,w5],[w76,w2,w0,w1,w6,w9],[w312,w2,w0,w1,w4,w6,w9],[w469,w2,w0,w1,w27,w5],[w319,w2,w0,w1,w3,w5],[w17,w2,w0,w1,w51,w4,w3],[w17,w2,w0,w1,w4,w3,w123],[w17,w2,w0,w1,w4,w3,w172],[w17,w2,w0,w1,w4,w3,w79],[w17,w2,w0,w1,w4,w53,w9],[w17,w0,w1,w16,w4,w10,w5],[w17,w0,w1,w139,w4,w6,w5],[w17,w0,w1,w4,w32,w6,w5],[w17,w0,w1,w4,w32,w5],[w194,w2,w0,w1,w4,w6,w9],[w194,w0,w1,w4,w10,w6,w5],[w321,w2,w0,w1,w4,w10,w5],[w135,w2,w0,w1,w4,w6,w9],[w135,w0,w1,w4,w10,w6,w5],[w232,w0,w1,w4,w10,w6,w5],[w2,w136,w0,w1,w4,w6,w9],[w2,w195,w0,w1,w4,w6,w9],[w2,w478,w0,w1,w6,w5],[w2,w47,w0,w1,w51,w3],[w2,w47,w0,w1,w4,w23,w5],[w2,w47,w0,w1,w3,w144],[w2,w47,w0,w1,w3,w123],[w2,w234,w0,w1,w4,w10,w5],[w2,w77,w0,w1,w4,w6,w9],[w2,w0,w499,w4,w3,w5],[w2,w0,w1,w164,w3,w42,w5],[w2,w0,w1,w343,w4,w6,w5],[w2,w0,w1,w51,w4,w10,w6],[w2,w0,w1,w51,w3,w42],[w2,w0,w1,w131,w4,w6],[w2,w0,w1,w510,w4,w3],[w2,w0,w1,w512,w4,w3],[w2,w0,w1,w515,w3,w9],[w2,w0,w1,w73,w3,w42,w5],[w2,w0,w1,w524,w4,w3],[w2,w0,w1,w528,w4,w3,w5],[w2,w0,w1,w355,w10,w6,w5],[w2,w0,w1,w357,w10,w6,w5],[w2,w0,w1,w119,w10,w6,w5],[w2,w0,w1,w4,w3,w556],[w2,w0,w1,w4,w3,w366],[w2,w0,w1,w4,w3,w560,w5],[w2,w0,w1,w4,w3,w576,w5],[w2,w0,w1,w4,w142,w121],[w2,w0,w1,w4,w41,w42,w5],[w2,w0,w1,w4,w75,w85],[w2,w0,w1,w4,w42,w23,w5],[w2,w0,w1,w4,w42,w104,w5],[w2,w0,w1,w4,w110,w32],[w2,w0,w1,w4,w110,w10],[w2,w0,w1,w4,w110,w6],[w2,w0,w1,w4,w23,w575,w5],[w2,w0,w1,w4,w251,w6,w5],[w2,w0,w1,w4,w251,w9],[w2,w0,w1,w4,w104,w132,w5],[w2,w0,w1,w4,w32,w6,w80],[w2,w0,w1,w4,w32,w6,w255],[w2,w0,w1,w4,w207,w6,w148],[w2,w0,w1,w4,w122,w6,w30],[w2,w0,w1,w4,w10,w171,w5],[w2,w0,w1,w4,w10,w6,w123],[w2,w0,w1,w4,w10,w6,w172],[w2,w0,w1,w4,w10,w6,w79],[w2,w0,w1,w4,w10,w6,w80],[w2,w0,w1,w4,w10,w6,w111],[w2,w0,w1,w4,w10,w6,w376],[w2,w0,w1,w4,w10,w6,w99],[w2,w0,w1,w4,w10,w85],[w2,w0,w1,w4,w10,w132,w5],[w2,w0,w1,w4,w10,w372,w5],[w2,w0,w1,w4,w369,w6,w5],[w2,w0,w1,w4,w27,w146,w9],[w2,w0,w1,w4,w6,w85],[w2,w0,w1,w4,w6,w252,w9],[w2,w0,w1,w4,w6,w146,w9],[w2,w0,w1,w359,w23,w5],[w2,w0,w1,w3,w42,w144],[w2,w0,w1,w3,w249,w5],[w2,w0,w1,w3,w559,w5],[w2,w0,w1,w42,w32,w5],[w2,w0,w1,w23,w45,w99],[w2,w0,w1,w23,w147,w9],[w2,w0,w1,w23,w147,w99],[w2,w0,w163,w4,w10,w6,w5],[w2,w0,w342,w4,w10,w6,w5],[w2,w0,w44,w4,w23,w5],[w2,w0,w48,w4,w10,w6,w5],[w2,w0,w48,w4,w6,w9],[w2,w0,w103,w4,w10,w6,w5],[w2,w0,w103,w4,w6,w9],[w2,w0,w242,w4,w6,w9],[w2,w0,w243,w4,w6,w9],[w136,w0,w1,w4,w10,w6,w5],[w195,w0,w1,w4,w10,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 52) (nx := stop_x_5) (decHints stop_P 1103 [0x2b0b0bc4f232b30f,0x5b5b3e2b7b2b9c0e,0x66f1b66f66f5249b,0xb004c2c334f4a0df,0xf0e6ab1e6bc6bbc6,0x4f6c1b334f18f48,0xfe6f14f330f5b49b,0xc1b1bac1e5885b30,0xb5b7b5b7b1b7d376,0xb33f0df5b0e330f5,0xbd0fb7f0caa330e5,0x300aa7b0c7b1e0c7,0x5f5c3006630e6223,0x1b2b7d322b31b13f,0x5c3006633eb00f33,0xb7b2b2b00384f122,0xb6b6bebeb00ebeb6,0x308f33f7b7beb0e7,0xe7b333f7b384fdd3,0xb35c72e3b34c0e30,0xc3443b3b666b33b3,0x645f3b35c58f96f5,0xe9339933b3b63b6,0xdf334c3393774e93,0x3935b37b3d6f36c0,0x5b7b7b5b4c939939,0x4c37b58f7c30ca6f,0x30c300fea3af2b44,0xdb3db35b33c33ed3,0xc30c3ed5b35b0c3,0x3ba736d7db5bdb5b,0x124f3f5f81f35a35,0xbdc0e2b36b6bcb7b,0x7b0e2bc0f2b2b7b2,0x7b7b2b2b3b3b2b2b,0x90df2d0dfc0f7bdd,0xb1e7bc0f7ba0f7b4,0xf4d7b7b4d3b3b2b2,0x76c7206b7b7b4db5,0xd777dc0f211df4b0,0x3bcb0e7c0f77cb77,0xba0f7b14b4bcb73b,0xe2b6b2b6b0e2b0b0,0xa66aa6b5b2b2b3b2,0xbdb6c70eaa3f5c3a,0xdb720b6c7d5f7204,0xc7cb0920ac994f4b,0xc335e6fabcb0720a,0xd0e1b52e1b3d1b35,0x3354f4a0df0e31b3,0x33575b1b4fa136d7,0xc31b3355a5ba36d7,0x755742fa36d751b4,0xf5baa5c0df1136d,0xe5b30c5b31ea333,0x6b0e6db0e622aa,0x2239b46bdbdb0e3c,0x5c36b60b0b6630e6,0xb66db0e6220e3b3f,0x6bdbdb0e3c6b60b0,0xe3b1b1b42fa36d75,0xb72b4c11f49b35c1,0xf28fa0f0066aba,0x22eb00febebf6feb,0x1b994e59e5f3c4c9,0xe51e31e5cbbb881b,0x53b3b554b4beb4d1,0xe53b3b3cb50b0b1e,0x9377dc0f2554b4b1,0xb113d1e1b4c1e34c,0xf6b35c33b3b11abd,0x6b16b6b116b6b134,0x15c33b3b02009b42,0xeab223b3b0e1cb1,0xe56ceb3c0e56beb,0xb0b50b50b57b0b0b,0x5b3b223bd4b4beb7,0xcb335c0e36b2e322,0x6b2e34b4b33eb6b3,0x33ab6b3cb335c0e3,0xcb24f5d337d74b4b,0x3cb7cb77333f736b,0x2b9b4bd4b4b7b7b3,0x335c2e342b1b9b33,0xbab92f3392f92faa,0x1b5b2b3b9b4bd4b4,0x1f2c0e3133933123,0xc2c92c4c2c72b7d1,0xc931b4c31b4c3774,0x551e6b0e34c71e34,0x6c6b6b38f11f6b4d,0xb6b0b6b0b556c6b,0x49b42f444b4bab6b,0xf3c577d7ab7b16c7,0xc571e511f576b5a4,0xb4b7b7b0b0b57556,0x3c0df516d73c0df4,0xbbd0e1b1c6f516d7,0xb664e31b3d1b5b1,0x6beb00f33225c30b,0xbad4f6f1df0c666b,0x3225c0e3221ea2b2,0xb392f4e35c33b3b3,0xc3f5b115c35c2e35,0x92f0e3b2f300f0e3,0x3c3f5baa5c2e35b3,0x392f0e30b330b92f,0xf5b35b5c35c2e35b,0x7d3dc3b2f392f3c3,0xdf83f4e31b3b0e1b,0xd111e59530e530f1,0x953534c74c357b54,0xe34c94b4b57111e5,0xc955114d4d337b93,0xf5959111e5953534,0x5c0df42]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 396 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w256,w2,w0,w1,w4,w3,w365],[w150,w8,w7,w2,w0,w1,w3,w5],[w150,w8,w31,w2,w0,w1,w3],[w150,w8,w2,w0,w1,w6,w5],[w257,w2,w0,w1,w346,w4,w3],[w64,w8,w39,w2,w0,w1,w3],[w64,w8,w2,w0,w1,w6,w5],[w64,w39,w2,w0,w1,w4,w3,w6],[w64,w2,w0,w1,w4,w3,w121],[w64,w2,w0,w1,w4,w10,w6,w5],[w258,w275,w2,w0,w1,w4,w3],[w46,w8,w7,w2,w0,w1,w3,w5],[w46,w8,w2,w0,w1,w6,w5],[w46,w7,w19,w2,w0,w1,w3,w5],[w46,w68,w2,w0,w1,w3,w5],[w46,w19,w2,w0,w1,w3,w6,w5],[w46,w17,w2,w0,w1,w4,w3,w5],[w46,w2,w0,w1,w73,w3,w5],[w46,w2,w0,w1,w4,w3,w41,w5],[w46,w2,w0,w1,w4,w10,w6,w5],[w46,w2,w0,w1,w3,w75,w5],[w46,w2,w0,w1,w3,w32,w5],[w210,w212,w2,w0,w1,w4,w3],[w210,w2,w0,w1,w4,w10,w6,w5],[w173,w92,w2,w0,w1,w4,w3],[w173,w8,w2,w0,w1,w6,w5],[w173,w2,w0,w1,w4,w10,w6,w5],[w29,w8,w2,w0,w1,w6,w5],[w29,w12,w2,w0,w1,w4,w3,w5],[w29,w26,w2,w0,w1,w4,w3,w5],[w29,w26,w0,w1,w4,w3,w5],[w29,w17,w0,w1,w4,w3,w5],[w29,w2,w0,w130,w4,w3,w5],[w29,w2,w0,w1,w49,w4,w3,w5],[w29,w2,w0,w1,w4,w3,w5,w208],[w29,w2,w0,w1,w4,w3,w5,w30],[w29,w2,w0,w1,w4,w41,w5],[w29,w2,w0,w1,w4,w23,w5],[w29,w2,w0,w1,w4,w10,w6,w5],[w29,w2,w0,w1,w4,w10,w5],[w29,w2,w0,w1,w4,w6,w9],[w29,w2,w0,w44,w4,w3,w5],[w105,w2,w0,w1,w4,w3,w27,w5],[w105,w2,w0,w1,w4,w3,w5],[w105,w2,w0,w1,w4,w27,w5],[w211,w2,w0,w1,w4,w3,w6,w5],[w379,w2,w0,w1,w4,w3,w5],[w65,w8,w2,w0,w1,w6,w5],[w65,w12,w2,w0,w1,w3,w6,w5],[w65,w24,w2,w0,w4,w3,w6,w5],[w65,w17,w2,w0,w1,w4,w3,w5],[w65,w2,w47,w0,w1,w3,w5],[w65,w2,w0,w1,w4,w10,w6,w5],[w65,w2,w0,w1,w4,w6,w9],[w65,w2,w0,w1,w3,w145,w5],[w65,w2,w0,w1,w3,w5,w98],[w81,w2,w0,w1,w3,w27,w5],[w81,w2,w0,w1,w3,w5],[w81,w2,w0,w1,w27,w5],[w175,w2,w0,w1,w3,w6,w5],[w92,w8,w2,w0,w1,w6,w5],[w92,w17,w2,w0,w1,w4,w3,w5],[w92,w2,w0,w1,w4,w3,w6,w30],[w92,w2,w0,w1,w4,w10,w6,w5],[w92,w2,w0,w1,w4,w6,w9],[w124,w55,w2,w0,w4,w3,w5],[w124,w2,w0,w1,w4,w3,w5],[w260,w58,w2,w0,w4,w3,w5],[w37,w8,w7,w2,w0,w1,w3,w5],[w37,w8,w2,w0,w1,w6,w5],[w37,w7,w2,w0,w1,w4,w3,w5],[w37,w58,w2,w0,w1,w4,w3,w5],[w37,w134,w2,w0,w1,w3,w5],[w37,w2,w0,w1,w97,w3,w5],[w37,w2,w0,w1,w4,w10,w6,w5],[w37,w2,w0,w1,w4,w6,w5],[w37,w2,w0,w1,w3,w204,w5],[w37,w2,w0,w1,w3,w32,w5],[w212,w2,w0,w1,w4,w10,w6,w5],[w152,w2,w0,w1,w4,w3,w32],[w54,w2,w0,w1,w4,w3,w23,w5],[w54,w2,w0,w1,w4,w23,w5],[w54,w2,w0,w1,w3,w23,w5],[w54,w2,w0,w1,w3,w5],[w54,w2,w0,w1,w23,w5],[w93,w2,w0,w1,w4,w3,w23],[w93,w2,w0,w1,w4,w23],[w264,w2,w0,w44,w4,w3,w5],[w384,w2,w0,w1,w4,w3,w5],[w385,w2,w0,w1,w4,w3,w42,w5],[w94,w8,w2,w0,w1,w6,w5],[w94,w2,w47,w0,w1,w3,w5],[w94,w2,w0,w1,w3,w42,w5],[w94,w2,w0,w1,w3,w5,w98],[w153,w2,w0,w1,w3,w121,w5],[w153,w2,w0,w1,w3,w5],[w265,w8,w2,w0,w1,w3,w5],[w386,w14,w2,w0,w1,w3,w5],[w266,w2,w0,w1,w4,w3,w208],[w388,w2,w0,w1,w4,w3,w5],[w14,w7,w31,w2,w0,w4,w3,w5],[w14,w7,w2,w0,w96,w4,w3,w5],[w14,w184,w2,w0,w1,w3,w5],[w14,w31,w24,w2,w0,w4,w3,w5],[w14,w31,w2,w0,w1,w4,w3,w208],[w14,w31,w2,w0,w1,w4,w3,w30],[w14,w425,w2,w0,w1,w4,w3,w5],[w14,w55,w2,w0,w1,w4,w3,w5],[w14,w55,w2,w0,w4,w3,w5],[w14,w56,w2,w0,w1,w4,w3],[w14,w83,w2,w0,w1,w3,w5],[w14,w188,w2,w0,w1,w4,w3],[w14,w76,w2,w0,w1,w3,w5],[w14,w2,w0,w162,w4,w3,w5],[w14,w2,w0,w1,w501,w4,w3,w5],[w14,w2,w0,w1,w138,w4,w3,w5],[w14,w2,w0,w1,w164,w4,w3,w5],[w14,w2,w0,w1,w51,w4,w3],[w14,w2,w0,w1,w48,w4,w3,w5],[w14,w2,w0,w1,w103,w4,w3,w5],[w14,w2,w0,w1,w73,w4,w3,w5],[w14,w2,w0,w1,w527,w3,w5],[w14,w2,w0,w1,w119,w3,w5],[w14,w2,w0,w1,w531,w3,w5],[w14,w2,w0,w1,w4,w69,w3,w5],[w14,w2,w0,w1,w4,w3,w144],[w14,w2,w0,w1,w4,w3,w561],[w14,w2,w0,w1,w4,w3,w577,w5],[w14,w2,w0,w1,w4,w3,w582],[w14,w2,w0,w1,w4,w3,w253],[w14,w2,w0,w1,w4,w3,w79],[w14,w2,w0,w1,w4,w3,w209],[w14,w2,w0,w1,w4,w3,w80],[w14,w2,w0,w1,w4,w142,w5],[w14,w2,w0,w1,w4,w41,w5],[w14,w2,w0,w1,w4,w23,w5],[w14,w2,w0,w1,w4,w32,w5],[w14,w2,w0,w1,w4,w122,w5],[w14,w2,w0,w1,w4,w27,w5],[w389,w2,w0,w1,w4,w3,w5],[w390,w2,w0,w1,w4,w3,w5],[w391,w2,w0,w1,w4,w3,w5],[w267,w2,w0,w1,w4,w3,w5],[w57,w7,w12,w2,w0,w4,w3,w5],[w57,w2,w0,w48,w4,w3,w5],[w268,w2,w0,w1,w4,w3,w75],[w214,w2,w0,w1,w4,w3,w5],[w395,w2,w0,w1,w4,w3,w5],[w396,w2,w0,w1,w4,w3,w5],[w397,w2,w0,w1,w4,w3,w5],[w125,w7,w2,w0,w4,w3,w5],[w125,w24,w2,w0,w4,w3,w5],[w125,w2,w0,w1,w4,w10,w5],[w125,w2,w0,w1,w4,w6,w5],[w125,w2,w0,w1,w4,w53,w5],[w271,w8,w2,w0,w1,w6,w5],[w272,w2,w0,w1,w3,w5],[w8,w86,w2,w0,w1,w5],[w8,w7,w31,w2,w0,w3,w5],[w8,w7,w43,w2,w0,w3,w5],[w8,w7,w12,w2,w0,w1,w3,w5],[w8,w7,w2,w0,w96,w3,w5],[w8,w7,w2,w0,w1,w3,w5,w30],[w8,w7,w2,w0,w1,w6,w5],[w8,w7,w2,w0,w16,w3,w5],[w8,w7,w2,w0,w4,w6,w5],[w8,w7,w2,w0,w6,w5],[w8,w220,w2,w0,w1,w3,w5],[w8,w180,w2,w0,w1,w3,w5],[w8,w280,w2,w0,w1,w3,w5],[w8,w154,w2,w0,w1,w3,w5],[w8,w11,w2,w0,w1,w6,w5],[w8,w31,w24,w2,w0,w3,w5],[w8,w31,w2,w0,w1,w3,w30],[w8,w31,w2,w0,w1,w6,w5],[w8,w426,w2,w0,w1,w3,w5],[w8,w55,w2,w0,w1,w3,w5],[w8,w55,w2,w0,w3,w5],[w8,w433,w2,w0,w1,w3],[w8,w293,w2,w0,w1,w3,w5],[w8,w12,w2,w0,w1,w6,w5],[w8,w26,w2,w0,w1,w4,w6,w5],[w8,w26,w2,w0,w1,w6,w5],[w8,w39,w2,w0,w1,w3,w98],[w8,w39,w2,w0,w1,w3,w70],[w8,w39,w2,w0,w1,w6,w5],[w8,w301,w2,w0,w1,w3,w5],[w8,w302,w2,w0,w1,w3,w5],[w8,w56,w2,w0,w1,w3],[w8,w188,w2,w0,w1,w3],[w8,w24,w2,w47,w0,w1,w3,w5],[w8,w24,w2,w0,w16,w3,w5],[w8,w24,w2,w0,w4,w6,w5],[w8,w24,w2,w0,w6,w5],[w8,w309,w2,w0,w1,w3,w5],[w8,w190,w2,w0,w1,w3,w5],[w8,w68,w2,w0,w1,w3,w5],[w8,w19,w2,w0,w1,w6,w5],[w8,w134,w2,w0,w1,w6,w5],[w8,w474,w2,w0,w1,w3,w5],[w8,w17,w2,w0,w1,w4,w6,w5],[w8,w17,w2,w0,w1,w6,w5],[w8,w135,w2,w0,w1,w3,w5],[w8,w60,w2,w0,w1,w3,w30],[w8,w60,w2,w0,w1,w6,w5],[w8,w322,w2,w0,w1,w3,w5],[w8,w231,w2,w0,w1,w3,w5],[w8,w323,w2,w0,w1,w3,w5],[w8,w324,w2,w0,w1,w3,w5],[w8,w2,w325,w0,w1,w3,w5],[w8,w2,w233,w0,w1,w3,w5],[w8,w2,w136,w0,w1,w3,w5],[w8,w2,w477,w0,w1,w3,w5],[w8,w2,w47,w0,w1,w6,w5],[w8,w2,w77,w0,w1,w3,w5],[w8,w2,w236,w0,w1,w3,w5],[w8,w2,w0,w340,w6,w5],[w8,w2,w0,w96,w1,w3,w98],[w8,w2,w0,w162,w3,w5],[w8,w2,w0,w1,w341,w3,w5],[w8,w2,w0,w1,w138,w3,w5],[w8,w2,w0,w1,w163,w3,w5],[w8,w2,w0,w1,w164,w3,w5],[w8,w2,w0,w1,w97,w6,w5],[w8,w2,w0,w1,w51,w3],[w8,w2,w0,w1,w48,w3,w5],[w8,w2,w0,w1,w103,w3,w5],[w8,w2,w0,w1,w165,w3,w5],[w8,w2,w0,w1,w73,w3,w5],[w8,w2,w0,w1,w518,w3,w5],[w8,w2,w0,w1,w348,w3,w5],[w8,w2,w0,w1,w201,w3,w5],[w8,w2,w0,w1,w166,w3,w5],[w8,w2,w0,w1,w16,w6,w5],[w8,w2,w0,w1,w168,w6,w5],[w8,w2,w0,w1,w74,w6,w5],[w8,w2,w0,w1,w4,w120,w5],[w8,w2,w0,w1,w4,w23,w5],[w8,w2,w0,w1,w3,w144],[w8,w2,w0,w1,w3,w368,w5],[w8,w2,w0,w1,w3,w123],[w8,w2,w0,w1,w3,w572,w5],[w8,w2,w0,w1,w3,w172],[w8,w2,w0,w1,w3,w253],[w8,w2,w0,w1,w3,w79],[w8,w2,w0,w1,w3,w209],[w8,w2,w0,w1,w3,w80],[w8,w2,w0,w1,w3,w585],[w8,w2,w0,w1,w247,w5],[w8,w2,w0,w1,w549,w6,w5],[w8,w2,w0,w1,w204,w6,w5],[w8,w2,w0,w1,w75,w5],[w8,w2,w0,w1,w120,w5],[w8,w2,w0,w1,w42,w5],[w8,w2,w0,w1,w23,w5],[w8,w2,w0,w1,w32,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 8447 [0xe10b0b11cb1b11b1,0x1b001b1bd23df3b2,0x142df2113b3b113d,0x54f2b8da25d1c552,0x9c842df0b00b09c,0x2b0b0ba0b0b102b0,0x2b0e0b002b2b99db,0x2b9c2b9c2b11002b,0x2df1362df12b110e,0x82df5118b12b116,0xb5b110b5111c2b11,0x2bdb2ba99db2b110,0xbdc2b1a1102bdb0a,0xdc0e2b2c2b2b54f2,0xe81b83c12b1e12b,0xe0b8423df70e81b,0x1e57788001b1b858,0xb0e8f0b0e0ebf60,0xb1e00b0b0107b30,0xa0e164f5c366110b,0x2c17b1aaf2b11fbf,0xb115b1512b1518b1,0x4f113362f2c00dbd,0x62f2c80f32c2c316,0xf0cbc9f5d2e2df11,0xb314b164f6c1b374,0x1133df1e10b0b117,0x63b3b11e23df3b0e,0x3b0b0e174f5c3001,0x4c37bc23df81f4b1,0xe86855292df8911b,0x88668580e00e8970,0xa25d1c50b20b20e5,0x5d12b1a19c5d2b8c,0x112b1518b12b15d1,0xba100aa115b110b5,0xe2b2c2b2b5d2bdc2,0x20bbb1bb1e12b5d0,0x6bdc7cb2b8c025d7,0x9c22ab0e26220b62,0x64b4bab600667622,0x2b111df111dfcb0e,0x7abab6b9ca2f6b2b,0xa0f643f72cbf3f2b,0x70b20b20b0dd8c2b,0xe26b43f4b07206c,0xcb2b6b2bbb226b,0xb220e2b772b72b2b,0xb4bbbbb4b2bcbbbb,0xc11020b20b2cb7b4,0x5b2230f2ab72b4c2,0xababa0e20beb22eb,0xcb2b2b777b7babeb,0x4bebeb227bdb00cb,0xbeb22eb23b4bebeb,0xf006beb6b6ba0e20,0x2beb77eb7e91dfa0,0x26bdbcbcbebf3f2b,0x14b4bebeb4bebeb2,0xb11cb314b1f02df6,0x15c36612e63e10b0,0xe34c93b23df81f1,0x1bb14b11cb48f811,0x84c7180011970e81,0xb17b17b12b1a0e18,0xdb115b12b1518b15,0x7b5b30f5bdb1005b,0x51e12e5b2c0e5b7b,0xaa572c4c2c411511,0xb8b55ed6d555b52b,0x53c57b110e57c558,0x3f0e537b1df60f3c,0x2df57b3e560f5355,0xf1b3d022b8cc1fad,0xf5b581b3d5b30fd9,0x5b845f53f393f330,0x3385b5b5862e8e9f,0x55fcb0e5880a0df8,0xe1b58bb2e821b855,0xb1e1b1e5881b1b52,0x2b1be13df3b0e1b9,0xc1f1e3b0e1b93b1b,0x1b9aca2923df2b8d,0xd1b033df04b76c70,0xe1b252e81b882d3,0x1b9b1b1b41b1b885,0xd1bb53df2d1b441b,0x1b71b91b31b2b1bb,0xf5b2e31b3d1b551e,0xa7f393f1b43b8bb1,0x1b431b3b3e1b3d1b,0x555b531b3d1b551b,0xcaa57c5597554c6d,0x6b1df60f7b110e53,0x60f5355f545f0e53,0xf1b81b857b57b3e5,0x1b8cb58bb821e876,0xf5b1b66b1e58850e,0x1f14f86f82f75f82,0x88041b1b41b1b35,0xe1b4b004b31b2002,0x49b9b45b5b1e33d2,0x6b2b0b0b2b4cbcb4,0xf2da7f2d4b114b6b,0x5b2d2d5b6b6b5b04,0xf82f65f82f2d2d5b,0xb188011d51f14f51,0x1bf7f85f6c1b36b1,0x441b1b9b1b1b41b,0x4b662002001b881b,0xe3bb1b661b1b4b00,0x552bf5462df52b51,0x5502ea8b8b55ed2b,0xe2b3c8bf7b5119f1,0xb2b7b1c5aa55aa50,0xaa1e5ad52b52bdc2,0xb30fbc2df0b9fa5b,0xd2ba0f6b6f5b22b5,0x79cc49b8f2df95f8,0x3d886ba5f2baba0c,0x8d2b703df803df1b,0x2a262b6fcbdb2b2a,0x13df6b0e2a2a230e,0xb1ea2b0c2ea6622b,0xf263df0ea3c3c0cd,0x3df77fa8bb1f313d,0xdcad243df343dfa3,0x3df5513df52b2bad,0x50ea97554c6d5521,0xdfcf7b519155aa5b,0x595f3c5a5f161dfa,0x5530f3c55ad50cab,0x557baa55161df5ad,0x52a240e250e7b5aa,0x56656ab5b220a2cc,0xa0e5bbebbbbb55b5,0xc2ebbb55b5f7b522,0xb0b0e2a2a290e29,0xca7b0c6a669c0ca2,0xe0b222ea0e2ba7b0,0x5b30f5b0b0f1df02,0x6f65b5bc6f9c5b7b,0x2b5b2b5b2b5b5b68,0x2b5b2b2b0b5b2b5b,0x1e0b5beb2b5b2b5b,0xf0b5b2e0b18f0b5b,0x3e20bbe21e0bf90d,0x67b62b6ed8d61c2b,0x2b1c2b1e0b6ab6eb,0x1e0beb2b5b2b1c0e,0x1ceb2b1c5b2b0b2b,0xbf90df2e0b1c0b0b,0xb5e2b9c2b9c2b0e0,0x1c2b0e0b2f1df2e0,0x7b7b1c2b2bed1c9c,0xb5b65f9c5b2b08f,0x5b2b1c0e2b1c2b1e,0x5b2b0b2b1e0b5b2b,0xb1c0b0b1c5b2b1c,0xb2b5b2b0e0b18f2e,0x77d77bb0b20b21c5,0x76cb65b5b6f1dfcb,0x2e76ccb7e74c0df7,0x7784f75b1e7cb7cb,0xa54b4b7738f7bb4b,0x5d52df5562df52ba,0xb52e18b8b55ed6d5,0xfd0f3c7b0b0bdb55,0xc7bd6f5c5f5d0fb7,0xe5110e52c55d3f52,0xb76c71b3dbc1510,0xc5fe7f94f84b17ec,0xd6f76c72c0919d5f,0x1f013df363df15b9,0x974cd3f94f9918bb,0xc755f03df5613df5,0x5113caa50e197554,0x7b96b55d5f574c79,0x6c575575755d3f57,0x97b0b50bec557511,0x2df8680e1514b4b5,0x860089788ac9888a,0x1812c90e89810011,0xe5f1bb0e1a4f4c91,0xb9841b4b4b811911,0x11820021144889,0x882c891c4f894c91,0x361191124f1bb1e1,0x4cb63b0e6551b2df,0x42df3b3b63b66334,0xfdc2b8da207f35c3,0xed2b2b8baa2b2bf5,0x2df52b2b8b8b2b2b,0x4f52b2b1c2b2b518,0x2b7b112b1c5b2b5f,0xb4af2ba2b2bf6faa,0x2b68f2ba2b81faa2,0xb2b58f3aff5f2bdc,0x92dfaadc0e2b10f2,0xfa3fdca22b8d49bf,0x3faa22b8d35c2b2d,0xdba0e2a2503dfa2b,0xc3aa0e61ea66a0e2,0xe2ed2b2a20eaf6f5,0xa3dc2b2dba2a22b0,0xa2b22aa10fa32b2b,0x8bb1f1ea2b3ea4af,0xb10f1d57f1d953df,0xa2b81f2bb3f2bdc2,0x2b2b42b2b9b2b2ba,0x2b11442b2b42b2b4,0xfd4f81f2ba3f2bdc,0xbdc2e2b10f2b2b34,0x281f2b2b81faa2b2,0x2202353dfa2a0e2a,0xabb1df0c663a6b6b,0x1ea2b2ba00fa68f3,0xa2553df3b0e2a0e2,0xeb335c3a2e3b26b0,0x3b2236b3bc02df33,0x8bb1f1e6f6b0e33b,0x1a23df81f1da53df,0x6b36b77d20f1d67f,0xe3036b633df36beb,0x1e37335c330b30b3,0x3eb0e37cb335afeb,0x6f3eb0b30b3012df,0x38d2b0cc49b330be,0x12df6af3bd232bbd,0xb2b913df1bec00f6,0xb0e42b2b9b2b2b41,0x2b7997cc2b3342b2,0x2b32b30e2b3bd3dc,0xbbdbd2b33e2bdc2b,0xfb12dfbd2bbd2b32,0xdcc3d12df35c312d,0xc3e35b36364e303b,0x65b332b5b3ed1e31,0xdfd0f337af80f2e3,0xc33c12df00f33712,0xc31e2ccde2412dfe,0x63636363636ed361,0xf2e31c2b32b1c363,0xb1c32b1c5b3ec300,0x3c2f00f3ec2b00f2,0xb332b912df3c2fec,0xbdbd1e2b1c32bed2,0x31c3d0f2b80f2bcc,0x80f2e32b31c33ed3,0xc31c2b32b1c3d0f3,0xc5b35c35c3ed0e31,0xf31c2b1c2b1c32b1,0x512dfd0f3f12df80,0x73e378e303793737,0x1f3377337736c1e3,0x88f3222df622df3d,0xb412df3ec0b30b33,0x98e730e733770e30,0x3d1f3737337d3373,0x373773772e3422df,0x337731e77d0e3737,0x2df312df722dfd1f,0xe13df3b0e1b55351,0xbb53df3b1bab0e1b,0x4552e3b2e1b0d0d1,0xb241b0e01b441b1b,0xb4b004b66221b001,0x33abd41df333d2e1,0x3b482fdb8533df2a,0x2b2b8baa2b2b5b2b,0xb2b5282df52b2b8b,0x5b2b505f52b2b1c2,0xb2b1872df12b2b1c,0xea2ba22dfac62df7,0x22df33dc2b2b8af2,0xb2b3e0f2b3822df9,0x32503dfa2a2aadc2,0x2a13df6b0e2a223c,0xa22df5c3db4ea662,0x3b22f13df32a20ea,0x3df0d0e20a2553df,0xb225c36a663b3b25,0xa227b92a23bdb3b3,0xc353dfa20b0b0e2,0x8af8b1df0c6a669c,0xb02e0b221ea2b2ba,0xb63b63b663b3b0ba,0xb3b2b8d3b7b7b3b0,0xb3b2b7b3b3b7b0d0,0xf0b3b1e0b3b1e0b7,0x2b3e20bbe20e0bc0,0xb62b6471df8d6c0f,0xf2b1e0b63b63b67,0x2b8d3b471df0e2bc,0xaf7b3b0b2b1e0b3b,0x22df0b0bc0f3b2b9,0xe0a20e0bc0f2e0bd,0xa02b552e30b0b230,0xba3aa220b00620a,0xdf5c30b0b60b331e,0xb3b0b20b20baaf22,0x3b6c3b73b3babab3,0xbdb3b4b663bcb3b7,0xc1dfc0f3b660e3b4,0x13b3b51f0d0da0f5,0xb001b1b0d0d2e1b1,0xb11b1bd23df11b11,0xb9b1b1b43e13d1b4,0x2441b881b0e41b1,0x1b10e1b100111b20,0xc1df17983b1e1cb,0xb0b2132dfa7f43b,0xcbcb449b9b4ebeb2,0x6eb3eab4b004b664,0xb2d2d5b5b2d2deb6,0x4b1b1b1793b3baba,0x43b82d1b4d1b4b1b,0x843b82c1b6d3b84b,0x761df2c1b6d3b887,0x63bac3b711873b8,0xb2c761df10011660,0x1b01bdb03e1613b3,0x21b0e01b271bcb4e,0x3662e1b33ab0d662,0x1b1b21bab2333d1b,0x1b6641bab441b1b4,0x660e1b331bab71b9,0x1b4b1b94b333d1b3,0x1b41bcb441b1b41b,0xb331b3d31b2b0b0b,0x3b2002333d1b32e1,0x3bcb3b73b6c3b73b,0xabab3b3b4b004b66,0x1c1dfc0f3b660e3b,0x113b3b51f0d0da0f,0x600642d3b449b3b4,0x2c11613b3b100116,0xb0e12d112dabdb2d,0xdcb044b81b81b11d,0x1b703b4b81b6d1b3,0x1b3d2bb408a81b6d,0x4b788776c6c7556d,0x2ab0e0ab24b00fab,0xdf11f56651eab662,0x8a43b82eab51f4c1,0x6d1b18143b86d1ba,0x1b1b6d1b2bb3b08a,0xbab241bab441b1b4,0x660e1b71b91b6621,0xab2e1b111e33d1b3,0xb1b100116200291b,0xe11bdb3d1b1e1611,0x16200291bab2e1b3,0x3d1b11611b1b1001,0x1b6d1ba8043b81e1,0x1b0e0b1b271bcb4e,0x2e1b4b1bdb4b6622,0xb33ab0d333d1b366,0xb41bcb441b1b41b1,0xb1b94b31b2b0b0b1,0x3b81e33d1b32e1b4,0x41b1b4116d1b1804,0x1b441b1b0d0d1b4,0xb11b1b100111b2b0,0xab2e1b3e13d1b111,0xb1b100116200291b,0xcac73e13d1b11611,0x297ab8ab8ab77a,0xc1161abab1001162,0x441b1b45e13c1df2,0x1b441b1b0d0d1b,0x1b11b1b100111b2b,0xbab2e1b7e13d1b11,0x1b1b100116200291,0x1b0d7e13d1b1e161,0xe1610e1b00120160,0x881b553e13d1b1b0,0xb51651b1b251681b,0x1b441b1b41b1b3d1,0xbd1b41b1bb53df2d,0xb91b2411b3642b1b,0x31b3d1b3160e1b71,0x6221b1b21babaa2e,0x1b3d1ba162e1b221,0x1b1b11336b6b3b33,0x4b21164bec1b1bcb,0xe1b1160e1b4b1b1b,0xb449b9b4113b33d0,0x6b642b0b0b2b4cbc,0x7f2d4b114b443b2d,0x2d5b665b132df2da,0xc6f82f2d2d5b5b2d,0x100151f61f51f82f,0x162002488449b3b4,0x5b7b2c163b3b1001,0xe1db0e17b11cb1,0x2002488449b3b410,0xecb10e3b10010110,0x1220e1cb0e1cb110,0x6620024aa449b3b4,0xf42f663b3b4b004b,0x4b4b12e3b42f3d1d,0x6620024114493b41,0xb699661e3b4b004b,0xb3b993b232df3b63,0x52b65dc49b2be1f3,0xe4dc2b52b88220e,0xbeb0e7b1e5115445,0xb0eab05db333df57,0x6c5eb3c0e5ab6b5e,0xdf5eb550b50b3e57,0x4550b570b50b5332,0x2002422442b544aa,0xe52bdc2b4b004b88,0x49b3b412211e5880,0x4b004b6620024884,0x3c5b5b3c3c663b3b,0x2b54a44a2e3bbbab,0xb004b88200242244,0x588552b3c53dc2b4,0x9b3b41441552b7b5,0xb004b66200248844,0xd5b5b2d2d661e3b4,0x43b3babab3b3b2d0,0x3b3b1e53b557881e,0x553b7664433b2e56,0xe3b663b3b333b2e3,0xe6215861b3b15561,0x6880e6aa1df7c551,0x45845bb45849b544,0xc860e82da7f7c112,0x8680e62853e87c87,0x2b8bdb2bdb2b114e,0x2b2b8b8b2b2bdb2b,0x50502bdb2b2b5db5,0x1a00aa2bdbaa05b0,0x5f2b2b7b2bdc2ba1,0xb2b112b2b7b0e2b2,0x62c31e20de27bdb2,0xe01e163636961df3,0xe1961df2b32b2c31,0x16e00e1aaf111e01,0xb6db6db6db2e63e0,0x10124f9e1db2e0d,0xf6f51df2c62c2c1e,0x832df06632df680,0xe02c0f51df2e2c1e,0x50e059c7b5bbbaf6,0x7b4e5655000e59c5,0x2df633b6557b0e9c,0xeaf3b0e655336355,0xf5a23b3b667b0e6,0xcafdc07f35c2b8c4,0x2b2b7b9c6b6b7b7b,0x7b7b669c9c001e7b,0xa1f7b7b557b7bb8f,0x8f5c362fd0f00b2c,0x2ba5632df551c9cc,0xd552b53c53c553ca,0x11e51558b8b55ed6,0xe51c51c53ed1c7b1,0x2a0df55c5560f530,0x1e5655657b57b1e5,0xbbba0e57b2e50e62,0xbbb994455a3f3cab,0xb5bb58b8bbbbb8b2,0xf3bb32a0df60fa1b,0xebb5c3bb3bbbbca,0xa3c5bb5dbb7bbb55,0x5c3c33f5f3c3a53c,0x7b54f3c7b3c553c3,0x352a0df38b51c1c3,0xb5fb0e5158b8b60f,0x32a0df3360f37b57,0xc8f398fdaf55a8f3,0x2a0df5c5560f37b3,0xa2a257b57b7b35c3,0x3105501e31e0b39c,0x2b3ed1e30b000b13,0x2a20b331c5c30b0b,0x3558c0c5532252ea,0xc0b000b1aa1aa8b,0x242dfa0e565461df,0x1e34ea2a2aa5dbaa,0xe30b000b1aa12552,0x42dfa1c5c32b3ed1,0x5063632232e21ea4,0x63660b000b136105,0xa533ecec3bb3c336,0x4aa40e2b3c142b44,0x52df5f8f59904004,0x1aa8b8b55ed2b559,0x7b519bf10e5050a0,0x5ad52b52bdc2b4bf,0x2b2b6b6b9c1caa1e,0xb9c80f9c9c661c9c,0x2e9c0e02e1c552b2,0xb02b000bdb9c80f,0xc00b11002c30e0b3,0xf0080f2c00b0e9c2,0xbaf011e01c02b180,0xf52b2b00db5a2ba5,0x8b55ed6d5580f580,0x1ced1c2b0e51e18b,0x11e5d3f52c7b80f5,0xaa0b20b25515151,0x3558c0c5535650a0,0xc050e2001e1008b,0x1550c50cec059c9c,0x556a2a211e050e15,0x8c8c5530b0b500db,0x124f151e1008b355,0x2c65580f62f2c1e0,0x1515f0df52c552c5,0x656db512e01e1faf,0x80f5654e0db6db2e,0x1e12c2c55f0df2c5,0xdf2c62c2c1e01e5f,0x6e01e11e01e165f0,0xb001fe0b9ea1e0b1,0xb2b2bed0e0c2b0e0,0xe2b0c2b1ea2b7b7,0x4ea2a20ea1c3ea1c,0x132268b3668c2b66,0x60b000b11aa01fa6,0xba2b0ea0e2baa556,0xd2b2b8baa001ea12,0xbf52b2b8b8b2b2be,0xf4f52b2b1c2b2b5c,0xc2b2b7b112b5b2b5,0xa42df17fcaf2b2bd,0x4aadc0e2b10f2b2b,0xa2b2ba8bdc6b34fa,0xfa42dfc42dfbb2ba,0x2dfa2ba2b6b63f63,0x5b6b5bd42df58f82,0x8b5b5bed5b5b8b55,0x1c2b5b1fb55b2b8b,0x55b30f5b7b110e5b,0x5b553f55b98f5daf,0xb0d3b3b3e5b63f5b,0xb006db6620b20b25,0x600b112b0e0b0e00,0x1d8f03dc1df2c00e,0x2df0b2b0b0b10ec0,0x12b0e0b00db0e0d2,0x37b2c030d2c00b1,0xf7ba2b1000b17b0e,0xdbdba9af7b2bcc,0xbed6d7b8b117bd8f,0x5dbf57b2b8b8b7b7,0x7b7b5b555b1c2b7b,0x4f17b7bd0fb7fd0f,0xf1e7b2c20f7b2c16,0x620ba0b21e7b11d0,0xc663e06aa60ea60b,0x1e12b5568b3668c0,0xb1df0c0011660220,0x1e0a2a2101052dfa,0xb0b68b3668c8c66,0xf2c0055661e01e13,0xf2e20b22101d0fd0,0xb23f9e0b0e0ae20a,0x36a51df3633f30e0,0x2b32b33f36363636,0xb452df7b2e3a51df,0x332b9c31e0b23f32,0xf01fe0b1e2b32b2b,0xb33ed331c30e0bc7,0x1c2b32b1c2e32b37,0xdf2a1c32b1c5b2e3,0xa662df990df0c342,0xb663652df5c39cdb,0x33b3552df60e3553,0x2ba3b3b69c3b4e63,0x944332b6f2dfa2ba,0x38b2b8b8b2bbbbb9,0x3dc0e2bab2b2b32b,0xdc2b2b32b32b31af,0x2b80f2b5b2b1af2b,0x2b9f2df1ca2b3d0f,0x2b332b652df3a31c,0xf2b5b2b1af2b32b,0x8b1c3fc1c3d0f2b8,0xb0f1c5b8b31c338b,0xd331c31c1c31c1c3,0x380f35b3752df33e,0x5c3ed5b35b1c3d0f,0x3a2d0f5b80f5b5c3,0xe38b331e0ba232a,0x30b1331600338c,0x30b0b30b55330e0b,0xa320ea20b3380f5c,0xe38b33aa2b1ea30e,0xaa71fa31622338c0,0x5330b0b30e030b11,0xea852dfa2b2b3aa5,0xe29c32261e26221,0x61600368c3668b36,0xf5c355660b000b13,0x2bfb2ba2b0e3952d,0xea2bcf2dfa12b,0x2b8b2b2b8baa2bdd,0xb5b2b505f50e2b55,0x52df7b2b1abf12b2,0x3c42df0bf33dc2b4,0xf4eadc2b2b3e0f2b,0x8ba0ca2badb2eaf6,0x1a5ba5a2b0ea50ea,0xc0c0e34b1df0cdb1,0x2234e2aa3c0c3c30,0xb1361a55a6363,0xc3363663661c360b,0x8b5bd4f2ba0e33c3,0xb5ddb2baa2b12bdc,0xf1b1df15f17f0bfb,0x5b2b713df5ba2b12,0xc52df3af922dfa1c,0xb8b8b5b555b12f5b,0x11351c2b38bed0e5,0xf7b5b1bbf11e5b2b,0xa8f535330f5b352d,0x5b315f5b35b551bf,0x62e2622c5f5b330e,0x3668b360e29c30e2,0xb000b13616aa368c,0xe32bf5c33655660,0x10b0b0d30b1e00b6,0xb66e8f00b11f62df,0x11e01e4f005c300,0xdbdba2ba2b832df,0xb552b8b7b6d8b110,0xdf5b7b539f57b5b2,0xf33b7fd0f7b7be42,0xe7b372f7b37b11e4,0xe31e0aa0b20b2110,0x1e171f1312b552,0x5c360e01133060e2,0x1e31e0a2a21013bf,0xb0e31e01e10b550b,0x2a210e017b7b3002,0xb338c0e38b331e0a,0x1e1072df13160b0,0xf5c330e05533032e,0x3632204e210e01d0,0x11661e01e165536,0x60e2101162df5c30,0x200e2022db9263e2,0xc8c668b360011662,0xf2c1e01e16552b68,0x9c01362df02bcb1d,0x2b660060e0a2a210,0xb68c8c668b36006,0x2b7b2c1e01e10b55,0x223b4e2107b017b0,0xc8c668b363b65566,0xb000b13b616aa368,0x3b462dfeb1df42f0,0xb6223b223c44e20e,0x600f63b662b661c2,0x61a55a68c8c668b3,0xe3b0e3c0b000b13b,0xc1ea0c1eaa22dfa0,0xf0ca2badba3c0ea3,0x8b8ba3c652df061d,0xf5aa1c2baaed0caa,0xca11dba5a5ba242d,0x3b2e2aa3c0c3c1e0,0x8c8c668b36556622,0xb000b13b6160036,0x20e3bf8f2d1df42f,0xb0b5650e61e0ba2a,0x603668c8c668b360,0x1232df3b66116600,0xb3b3b0e80f0b000b,0xc2b8ea40ea42ea0,0xba442df1ea2bed0e,0x8b1ea1edb5b3c3c5,0xc2bed5b2b5b0c2ba,0xb5b3ea22faa0c2b0,0x20b20b2db2bdb5bd,0xb69c2b00b002b2b,0xbf10b0e00e2b9c2b,0x5012b842df00b117,0x6db2b62b62b2e610,0x2c62c2bdb5e02b1c,0xb1e01e161c62b6ed,0x11e01e11c0e2b2c2,0x212e01c2e00e11c1,0x55655352bdc2b04e,0x2b558b53db1df52b,0x11082df15228c5,0xa2a212e01e10b151,0xb060b50b539c2c00,0x8c58c558b53557,0xb54e212e01e10015,0x530e52ba5a365dc2,0x2df55228c52b558b,0x155f4f55152b5518,0xb55e23c550b000b1,0x2b556a5a53dc2b27,0xc52b558b539b1df5,0x12b0e5282df55228,0x50b000b115505f55,0xa53ea1c5a2ba2ba5,0x2b2b552bdc2b2b2e,0xdf52b550c52b2baa,0x5eda2baa8ba8b8f0,0xa50aa52b52b0ea0e,0xe2813df22a112b11,0xf8d611f2b02e20ba,0x651e0b6552b6771d,0x71df2b5511f2b5ab,0xb0b52b8d51e0b7,0xf0b0b11f554bf550,0x65dc2b54e20e0b11,0xb558b530e52b0503,0x52b55cbf55228c52,0x50b000b155f4f551,0x5b7fd0f0b0ba2a25,0x58c558b535505036,0xb0b55dbf550b0b8c,0x420b50b000b15510,0xf62262b663b3e2bb,0xc68c668b633c3c00,0xb13b613bbb50508,0x7b53e26b3b3b0b00,0xb5355605053dc2b2,0xf55155228c52b558,0x4aa550b000b15505,0xed0c0e60ea2a26a4,0xc668b631c0caa62b,0xb1aa1a1c52528c60,0xea2a2aa60ea0b000,0x3550c53625251e61,0xaa50ea8c50c558b5,0xa266aa0b000b1aa1,0xed1c0e60b60b0ba2,0xb631c1c1e0b662b6,0x50602b0b8c68c668,0x13b610b1c3b1c650,0x2a23c50b3b0b000b,0xd6050530d0d0b0ba,0x8b5355e80df530b0,0xb1e50b0b8c58c55,0xb115539f5510b,0x3c5a5a2b3c50b50b,0x1c0e52b0e51ced1c,0xd56d558b58b557c5,0xa5117b12e5fc1e5e,0xbb2bdc2baa15a2ba,0xb97fbb2b2bbbbb2b,0x50ebb2b8bbb8bbbb,0xa2bdbbb112b1ea1a,0xa11a000e1fb9a2ba,0x2bdbdb2b7b2bdc2b,0xb2b2b8b2b2b25f0e,0xe2b7b2b2b8b2b8bd,0xbbbbb115db0e2b50,0x66bbbbaa5b050502,0x6e6904004664462b,0x62b2b662b2b62b2b,0xc69c63b060ab061a,0xb2b41b2b913df1b9,0x2bcc043342b2b442,0xb3bd3dc2b7997040,0xe2bdc2b2b32b30e2,0xbd2b302b0bd031a1,0x22222df962dfbd2b,0xe20b220bae2a13df,0x3636361df3633f30,0x32b33f31e0b63636,0xb31e0b1e3361df2b,0x3e0b23f32bc62df7,0x2020b0baa0e0b23f,0x63fb1df0c1e0b660,0x52ba09f8c60c668b,0x20ba01f6a0a0a056,0x20bae2b13df0e200,0xdf8d611f2b0e20b2,0xb5ab656552b6661,0x661df2b5511f2b1e,0x58bf551e0b52b8d5,0xa0e0b11f3e0b11f5,0xb0b02020b0baa00f,0xbdb6553b7f0c0ba0,0xa58c50c558b53550,0xb0baa0a00b51e0b,0x2c2b1e20ce205022,0xe16552b6561df2c6,0x61df2b552c2b1e01,0xe119f111e01e15,0xf362c31e20be216e,0x31e01e163636261d,0x1e1261df2b32b2c,0x16e00e1872df111e,0xdf2c62c2b1e20be2,0xb1e01e16552b6671,0x1e1671df2b552c2,0xb316e00e19bf111e,0xe01e2b32b2b332bd,0x12b31c33ed332c34,0x11c2b32b2c31e01e,0x18e00e11c113e01e,0x51df362c31e20be2,0xb2c31e01e1636365,0x13e01e1551df2b32,0xa42ea18e00e1abf1,0xc2b4e0a1c1ea40e,0xe12b3c3c2b2bed0e,0xe11c0e2b0c2b1e01,0xb16e00e11c111e01,0xdb8e05e2bdb2bdb2,0x7b7b2b2bed0e2c2b,0xe2b2c2b1e01e12b,0x1fb111e02b03e11c,0xea4412e01c2e00e,0x30f5b1c5a0a01ea5,0xa032df172dfa3c5b,0x5b5b0c0e5b3c3c5b,0x2b5b0c5b2ba8b5ba,0xea1a12b0ea8c5b5b,0x2dfdba129f1aa2b0,0x11aa68fa0b000b53,0x7bd0fb7f0c1a1a00,0xc7bdbaf22df09fa,0x5a7b0ca8b0ca7b1e,0xba5ba5a2b2b11a2b,0xd6ad2b06fe2db7b2,0xab656552b6571df8,0xf2b55ad2b6db6ec5,0x2bdb2b52b8d5571d,0xb552b52b0550aaec,0xb2e6332dfec55bfd,0xb60ab62b62b62b62,0xd1c61c2b9c69c603,0x63b6eaf1c61c2b6e,0xe2b1c2b69c69c63b,0xb1c2b3b2b5b3b1c0,0x2b13b2bfb5b3b9c2,0xe29c3b0d3b9c2b1c,0xc61df8d610f2b06f,0x6ec63baa607f62b6,0x61df0e2b10f2b6db,0xc2bdb2b3b2b8d3bc,0xf3b2bf4fb62df3be,0xdb3bec2bdb2b542d,0x2b332b662df3ec3b,0xc2bcc0bd31e2b32b,0x1c3d0f2b80f2b031,0xf2e32b31c33ed33,0x31c2b32b1c3d0f38,0x5b35c35c3ed0e31c,0xf31c2b1c2b132bfb,0xe288fd0f3d62df80,0x36451df36e0f306f,0xbe0f36363aa63636,0xb0e3eb3451df2b32,0x32b05f6b36b3db3e,0x6b36b2bdb2b642df,0x12df6b36bf]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w8,w2,w0,w1,w122,w5],[w8,w2,w0,w1,w145,w5],[w8,w2,w0,w1,w170,w6,w5],[w8,w2,w0,w1,w27,w5],[w8,w2,w0,w1,w6,w53,w5],[w8,w2,w0,w1,w6,w5,w98],[w8,w2,w0,w1,w6,w5,w30],[w8,w2,w0,w1,w6,w5,w70],[w8,w2,w0,w1,w6,w5,w149],[w8,w2,w0,w97,w6,w5],[w177,w2,w0,w1,w3,w5],[w20,w179,w2,w0,w1,w4,w3],[w20,w113,w2,w0,w1,w4,w3],[w20,w7,w43,w2,w0,w4,w3],[w20,w7,w12,w2,w0,w1,w4,w3],[w20,w7,w2,w196,w0,w1,w4,w3],[w20,w7,w2,w0,w1,w4,w3,w30],[w20,w7,w2,w0,w1,w4,w9],[w20,w7,w2,w0,w16,w4,w3],[w20,w181,w2,w0,w1,w4,w3],[w20,w181,w2,w0,w4,w3],[w20,w415,w2,w0,w1,w4,w3],[w20,w154,w2,w0,w1,w4,w3],[w20,w11,w12,w2,w0,w1,w3],[w20,w55,w2,w0,w1,w4,w3],[w20,w55,w2,w0,w4,w3],[w20,w12,w24,w2,w0,w1,w4,w3],[w20,w12,w128,w2,w0,w1,w4,w3],[w20,w12,w19,w2,w0,w1,w3],[w20,w12,w2,w0,w1,w48,w4,w3],[w20,w296,w2,w0,w1,w3],[w20,w83,w2,w0,w1,w4,w3],[w20,w83,w2,w0,w1,w3],[w20,w24,w2,w0,w16,w4,w3],[w20,w464,w2,w0,w4,w3],[w20,w68,w2,w0,w1,w4,w3],[w20,w231,w2,w0,w1,w4,w3],[w20,w2,w233,w0,w1,w4,w3],[w20,w2,w235,w0,w1,w4,w3],[w20,w2,w77,w0,w1,w4,w3],[w20,w2,w0,w162,w4,w3],[w20,w2,w0,w1,w138,w4,w3],[w20,w2,w0,w1,w102,w4,w3],[w20,w2,w0,w1,w48,w4,w3],[w20,w2,w0,w1,w200,w4,w3],[w20,w2,w0,w1,w165,w4,w3],[w20,w2,w0,w1,w73,w4,w3],[w20,w2,w0,w1,w517,w4,w3],[w20,w2,w0,w1,w347,w4,w3],[w20,w2,w0,w1,w16,w4,w9],[w20,w2,w0,w1,w119,w3],[w20,w2,w0,w1,w4,w23],[w215,w11,w2,w0,w1,w4,w3],[w215,w2,w0,w1,w4,w3],[w400,w2,w0,w1,w4,w3],[w178,w19,w2,w0,w1,w4,w3],[w178,w2,w0,w1,w4,w3],[w86,w7,w2,w0,w1,w4,w3,w5],[w86,w31,w2,w0,w1,w4,w3],[w86,w60,w2,w0,w1,w4,w3],[w86,w2,w0,w1,w4,w10,w5],[w402,w2,w0,w1,w4,w3,w5],[w403,w2,w0,w1,w4,w3,w5],[w274,w2,w0,w1,w4,w3,w10],[w179,w2,w0,w1,w4,w3,w9],[w276,w2,w0,w1,w4,w3,w5],[w276,w2,w0,w1,w4,w3,w9],[w113,w2,w0,w1,w4,w3,w9],[w412,w7,w2,w0,w1,w3,w5],[w277,w2,w0,w1,w4,w3,w254],[w219,w2,w0,w1,w4,w3,w5],[w219,w2,w0,w1,w4,w3,w9],[w7,w183,w2,w0,w4,w3,w5],[w7,w11,w12,w2,w0,w1,w3,w5],[w7,w31,w2,w0,w4,w3,w254],[w7,w31,w2,w0,w4,w3,w30],[w7,w31,w2,w0,w4,w3,w9],[w7,w55,w2,w0,w4,w3,w5],[w7,w50,w2,w0,w4,w3,w5],[w7,w50,w2,w0,w4,w3,w9],[w7,w43,w2,w0,w4,w3,w9],[w7,w43,w2,w0,w3,w45,w5],[w7,w12,w2,w0,w1,w74,w3,w5],[w7,w12,w2,w0,w1,w4,w3,w9],[w7,w12,w2,w0,w4,w3,w6,w5],[w7,w26,w2,w0,w1,w4,w3,w5],[w7,w26,w2,w0,w4,w3,w6,w5],[w7,w26,w2,w0,w4,w3,w5],[w7,w26,w0,w1,w4,w3,w5],[w7,w26,w0,w4,w3,w6,w5],[w7,w56,w2,w0,w1,w4,w3],[w7,w109,w2,w0,w4,w3,w5],[w7,w460,w2,w0,w1,w4,w3,w5],[w7,w68,w0,w1,w4,w3,w5],[w7,w76,w2,w0,w1,w3,w5],[w7,w17,w0,w1,w4,w3,w5],[w7,w17,w0,w4,w3,w6,w5],[w7,w2,w326,w0,w4,w3,w5],[w7,w2,w196,w0,w1,w4,w3,w5],[w7,w2,w77,w0,w1,w4,w3,w5],[w7,w2,w236,w0,w4,w3,w5],[w7,w2,w0,w96,w4,w3,w9],[w7,w2,w0,w240,w4,w3,w9],[w7,w2,w0,w1,w51,w4,w3],[w7,w2,w0,w1,w511,w4,w3],[w7,w2,w0,w1,w49,w4,w3,w5],[w7,w2,w0,w1,w119,w3,w5],[w7,w2,w0,w1,w530,w3,w5],[w7,w2,w0,w1,w4,w3,w42,w5],[w7,w2,w0,w1,w4,w3,w584],[w7,w2,w0,w1,w4,w3,w79],[w7,w2,w0,w1,w4,w3,w80],[w7,w2,w0,w1,w4,w10,w6,w5],[w7,w2,w0,w1,w4,w6,w9],[w7,w2,w0,w138,w4,w3,w5],[w7,w2,w0,w44,w4,w3,w5],[w7,w2,w0,w73,w4,w3,w5],[w7,w2,w0,w521,w4,w3,w5],[w7,w2,w0,w201,w4,w3,w5],[w7,w2,w0,w166,w4,w3,w5],[w7,w2,w0,w16,w4,w3,w9],[w7,w2,w0,w16,w3,w45,w5],[w7,w2,w0,w4,w3,w364,w5],[w7,w2,w0,w4,w3,w120,w5],[w7,w2,w0,w4,w3,w27,w5],[w7,w2,w0,w4,w3,w6,w5,w30],[w7,w2,w0,w4,w3,w53,w5],[w7,w2,w0,w4,w41,w6,w5],[w7,w2,w0,w4,w10,w6,w5],[w7,w2,w0,w4,w27,w5],[w7,w2,w0,w4,w6,w5,w9],[w7,w2,w0,w4,w6,w9],[w7,w77,w0,w1,w4,w3,w5],[w278,w2,w0,w1,w4,w3,w9],[w220,w2,w0,w1,w4,w3,w9],[w180,w2,w0,w1,w4,w3,w5],[w181,w2,w0,w1,w4,w3,w5],[w181,w2,w0,w4,w3,w5],[w154,w2,w0,w1,w4,w3,w9],[w11,w284,w2,w0,w1,w4,w3],[w11,w12,w2,w0,w1,w3,w6,w5],[w11,w12,w2,w0,w1,w3,w9],[w11,w17,w2,w0,w1,w4,w3,w5],[w11,w2,w47,w0,w1,w3,w5],[w11,w2,w0,w1,w131,w4,w3],[w11,w2,w0,w1,w4,w3,w85],[w11,w2,w0,w1,w4,w10,w6,w5],[w11,w2,w0,w1,w4,w6,w9],[w11,w2,w0,w1,w3,w42,w5],[w283,w2,w0,w1,w3,w9],[w184,w2,w0,w1,w3,w10,w5],[w184,w2,w0,w1,w3,w9],[w420,w2,w0,w1,w3,w10,w5],[w185,w2,w0,w1,w4,w3,w5],[w284,w2,w0,w1,w4,w3],[w285,w2,w0,w1,w4,w3,w5],[w423,w2,w0,w1,w4,w3,w5],[w286,w2,w0,w1,w4,w3,w5],[w287,w2,w0,w1,w4,w3,w5],[w58,w31,w2,w0,w4,w3,w5],[w58,w43,w2,w0,w4,w3,w5],[w58,w12,w2,w0,w1,w4,w3,w5],[w58,w2,w0,w96,w4,w3,w5],[w58,w2,w0,w1,w4,w3,w5,w30],[w58,w2,w0,w1,w4,w3,w5,w148],[w58,w2,w0,w1,w4,w10,w6,w5],[w58,w2,w0,w16,w4,w3,w5],[w58,w2,w0,w4,w3,w53,w5],[w58,w2,w0,w4,w10,w6,w5],[w424,w2,w0,w1,w4,w3,w5],[w31,w95,w2,w0,w1,w4,w3],[w31,w17,w2,w0,w1,w4,w3,w5],[w31,w2,w0,w1,w4,w10,w6,w5],[w55,w2,w0,w1,w4,w3,w10,w5],[w55,w2,w0,w16,w4,w3,w5],[w55,w2,w0,w4,w3,w10,w5],[w55,w2,w0,w4,w3,w6,w5],[w50,w39,w2,w0,w1,w4,w3],[w50,w95,w2,w0,w1,w4,w3],[w50,w2,w0,w4,w6,w9],[w186,w2,w0,w1,w4,w3,w10,w5],[w186,w2,w0,w4,w3,w10,w5],[w432,w2,w0,w1,w4,w3,w10],[w434,w2,w0,w1,w4,w3,w5],[w43,w2,w0,w48,w4,w3,w5],[w293,w2,w0,w1,w4,w3,w5],[w12,w26,w0,w1,w4,w3,w6,w5],[w12,w26,w0,w1,w4,w3,w5],[w12,w56,w2,w0,w1,w3],[w12,w24,w2,w0,w1,w4,w3,w9],[w12,w24,w2,w0,w4,w3,w6,w5],[w12,w68,w2,w0,w1,w3,w5],[w12,w128,w2,w0,w1,w4,w3,w9],[w12,w128,w2,w0,w4,w3,w6,w5],[w12,w19,w2,w0,w1,w3,w6,w5],[w12,w19,w2,w0,w1,w3,w9],[w12,w134,w2,w0,w1,w3,w5],[w12,w158,w2,w0,w1,w4,w3,w5],[w12,w17,w2,w0,w1,w4,w3,w5],[w12,w17,w0,w1,w4,w3,w6,w5],[w12,w17,w0,w1,w4,w3,w5],[w12,w2,w234,w0,w1,w4,w3,w5],[w12,w2,w0,w1,w97,w3,w5],[w12,w2,w0,w1,w51,w3],[w12,w2,w0,w1,w48,w4,w3,w9],[w12,w2,w0,w1,w73,w3,w5],[w12,w2,w0,w1,w74,w3,w6,w5],[w12,w2,w0,w1,w4,w3,w41,w5],[w12,w2,w0,w1,w4,w3,w23,w5],[w12,w2,w0,w1,w4,w3,w104,w5],[w12,w2,w0,w1,w4,w3,w132,w5],[w12,w2,w0,w1,w4,w23,w5],[w12,w2,w0,w1,w4,w104,w5],[w12,w2,w0,w1,w4,w10,w6,w5],[w12,w2,w0,w1,w4,w6,w9],[w12,w2,w0,w1,w3,w75,w5],[w12,w2,w0,w1,w3,w32,w5],[w12,w2,w0,w48,w4,w3,w6,w5],[w67,w17,w2,w0,w1,w4,w3,w5],[w67,w17,w2,w0,w1,w3,w5],[w67,w2,w0,w1,w4,w3,w6,w5],[w67,w2,w0,w1,w3,w6,w5],[w67,w2,w0,w1,w3,w5],[w452,w2,w0,w1,w4,w3,w5],[w296,w2,w0,w1,w3,w5],[w454,w2,w0,w1,w4,w3,w5],[w455,w2,w0,w1,w4,w3,w5],[w456,w2,w0,w1,w4,w3,w5],[w299,w2,w0,w1,w4,w3,w5],[w299,w2,w0,w1,w4,w27,w5],[w26,w24,w2,w0,w4,w3,w5],[w26,w19,w0,w1,w4,w3,w6,w5],[w26,w19,w0,w1,w4,w3,w5],[w26,w2,w0,w1,w4,w10,w6,w5],[w26,w2,w0,w1,w4,w6,w5,w9],[w26,w2,w0,w1,w4,w6,w9],[w26,w0,w1,w16,w4,w3,w5],[w26,w0,w1,w4,w3,w53,w5],[w26,w0,w1,w4,w10,w6,w5],[w300,w2,w0,w1,w4,w3,w5],[w39,w17,w2,w0,w1,w4,w3,w5],[w39,w159,w2,w0,w1,w4,w3],[w39,w2,w0,w1,w138,w4,w3],[w39,w2,w0,w1,w4,w3,w142],[w39,w2,w0,w1,w4,w10,w6,w5],[w39,w2,w0,w1,w4,w6,w9],[w95,w88,w2,w0,w1,w3,w5],[w95,w88,w2,w0,w1,w3,w9],[w95,w60,w2,w0,w1,w4,w3],[w95,w159,w2,w0,w1,w4,w3],[w95,w2,w0,w1,w4,w6,w5],[w95,w2,w0,w1,w4,w6,w9],[w227,w2,w0,w1,w4,w3,w6,w5],[w127,w2,w0,w1,w4,w3],[w114,w17,w2,w0,w1,w4,w3],[w114,w17,w2,w0,w1,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 7999 [0xdbec3ecdb33ecdb3,0xb00b0b00b0bdbec,0x3c51df3372f30b11,0x2df10b11339c37b3,0x5c37b72f30b0b1f6,0xb30b110b1e3c51df,0x110b742df37b39f7,0xfe20b0b191f10b0b,0xb62b6ed8d61c2b06,0x2b6db6ec6bb6eb6b,0xbbeb2b1c2bbbbb1c,0xbbec2bdb2bebebbb,0xbbb2bbb2b1aafbbb,0x5ba2b5bdbbbebbbe,0xb3c0b0ba1c5b2bdd,0x72df5b7b5b30f5b7,0xdf5b5b7b5b5b85f6,0xe5b8b5b8b5b5bd60,0x110e511551e152b4,0xb0b5e2bdb2bdb2b5,0xb17bf10b01e0b00,0x2b2bed1c9c1c2b0b,0xf9c5b2bb8f7b7b1c,0x2b1c2b0b110b5b75,0xb0b5b2b5b2b1c0e,0xb0e1fb5b2b0b2b11,0xb161f10e0b11c10,0xf7ca5a2b3c53c50b,0xe51bf5752df3b1d,0xb0e57c557c57c55b,0xfc1e5ed56d558b58,0xa9a8af5117b7b0e5,0x1a0e1a07ba0a7b1e,0xbfd8f13c80f62f0c,0xc3c1e0c052df113,0x12b12b110c118b3c,0xdbdb115115b13c51,0xf62f2ca112bdb100,0x2c17b0e1e4fc8f80,0x18b12c62f2c80f1e,0xb80f0e1ed12c118b,0xbd6f1faf15111c12,0x1124f1511372df15,0xd2ca112b12b00db5,0xcd0f11d0f7b151ce,0x2c118b18b1e52c52,0x11515150e1511ed1,0xa112b1db00db5115,0xf7b10d5580f62f2c,0x2c52c152df11262d,0x1ed12c118b18b1e5,0xe150e1521f15151,0x1c2ea0c2ea4af1ea,0xf0df0e0c2badb5ea,0x52df1ea852dfa2b8,0xa8ba1edbd42df55c,0xdf0c550c2b2ea8b,0xeafba0c2b0c2b8f,0x7e09ea5db5db1ea1,0xb36b33861df330c3,0x30c0c3ebf2e01e16,0xf111e01e1861df0c,0x4b1514b16e00e1fb,0x6c553b550ecb14b5,0xb1551eb0e573556c,0x4b54b1514b1e53b3,0x6c3553550ecb3cb1,0x1e31551eb0e57355,0x3b33b73773b371e5,0x6f5e3b55333b30cf,0xfc1df35c030cf1f3,0x575c37d76c76b14b,0x575c34c776c6b14b,0x570f5750e714b14b,0xb7cb1e76c7cb0e75,0x7cb74c79009ec00c,0xb55cb573cb5cb92e,0x59e14e50e3b01e53,0x1173556c75534b4b,0x3b5577d71e1eb005,0x757090df57552c57,0xdf2c5753b509fe15,0x1e1db56b52c75090,0x6b3b090df2c3b2c7,0x1db76b71e13b6b3b,0x34b70e36c0e306fe,0x31e1eb0034b4b355,0x3714b14b1e17372e,0x1eb00505504e3737,0xb3373eb370e3133,0xb3737eb7002e0beb,0xebeb003ebeb33ebe,0xbeb7ebeb7d4ceb00,0xa0ff1f0eabebeb7e,0x34b4b5007e1ec1df,0x71e13e073556c755,0xf57552c573b5574c,0xe0ce101e11e06f0d,0xc756f0df95753b54,0xdfac3b2c71e11e02,0xe11e01e11e03b6f0,0xc34c3c0bdb011e01,0xbdba782dfeb0f1f0,0xb0f1f0c3b3b74c50,0xb30e0beba882dfe,0x36b33001e3b4e02e,0x83f071df5c332e3b,0xfe130ebf1f0c753b,0xdb3ebdbdb31e0b03,0xc30e1011dbebdbeb,0x16b36b33ac0df332,0x1ac0df2c32c2c31e,0x300594e714b14b5e,0x37003b73776c7eb3,0xeb3ab3ab71ebeb13,0xe73ebeb32e737377,0xab393e7377337731,0xfeb32e7377d733eb,0x337d33733c2febc2,0x772e3773772e3737,0x53b73b737330d373,0x8e3b0e30cf3b0e35,0x3b3b71e17ce171e1,0x7d73b770e1711ae7,0x1e71e13b6b3b6b3b,0xab9c39c14b14b7e1,0x336c0e37335539c,0x33133177300333b0,0x5e1335c3eb0e355,0xe11e04b554b1e31e,0x1144e10730070e31,0xb003b73b3b3e0714,0x554b3b6c73b3b733,0xb14b10771e11e04b,0x3b092e714b74b1e,0x700337733b3b6b75,0xbeb3e71ebeb13b3b,0xb553b0e6b14b14be,0xb3b733b3beb553b3,0xb0073b0033b6c6c3,0xb4d1df42f13b3b13,0x73b776e017be13b3,0x1e11e03b73b73b7d,0x71172e01e11e03e7,0x7005e171011e00e1,0x753553b4b54b536b,0xec101e13e06c5755,0xebeccbcb14b14bec,0xc33c3c330303abab,0xbeb12e505033eb36,0x4b14b50ecbebeb1e,0x33b5071df83f5cb1,0x6c557530e5a0f050,0x1500eb0e5eb556c5,0xb14b14b6b6b55155,0xb03b06b6beb6beb6,0xbebeb36b33c3c0e3,0xbeb1ebeb12e50506,0xe3b714b14b0e73be,0x73b3773beb0e3b70,0x75050776c3b73b3b,0x3b3b13b3b1500eb7,0xecb14b14bcb5cbcb,0xb6b3b050536b6b50,0xb556c56c55753556,0x411551551500eb5e,0x73b3b1172e171411,0xb73b3b73b377113b,0x13b00eb54b54b6c3,0x4b54b536b77e174e,0xb116c5755753553b,0x14b7550e73e1500e,0xb8e7cb776b75514b,0x9009cb006bcb76cc,0xa61df332c34e0be1,0x92c31e11e0936b33,0x1e01e13e0a61df93,0xe733773011e01e1,0x3373037790736e73,0x82df3d1f3737337d,0x3737373773772e37,0xfd1f337731e77d0e,0x53712df612dfa82d,0xcbcb14b0bcb10b1,0xdfac55ab5ab500cb,0xf55105002c955af0,0x5eb0abab1155b82d,0x94e0be151e05eb05,0x95599af0dfacac2c,0xf0df9552c91e11e0,0x1e01e11e01e11e0a,0x337d33734e09e101,0x7737731e11e0737,0x11e01e11e01e11e,0xeb014b0bdb10b13,0x310393c82df2e31e,0x330e01e3113327f3,0xf332c34e09e1305c,0x1e11e093ab33651d,0xe11e0651df9392c3,0x1718011e01e11e01,0x4c031f82df9ac584,0x190e19632dfe82df,0x2c3990e31e0444b,0xe82df94c9119191e,0x30e1baf10e09916b,0x30d331e04b1e02df,0x3163b3b111cf1300,0xf1e16832df10e05c,0xc1611661121006c4,0x1666b113660a1df2,0x88041b642201066,0x664b004b01b601e2,0x1b64223323bb1b22,0xb01b602e26240044,0x33d1b2262664b004,0x33df36b66b3329c2,0x1e632e634b64b337,0x92df6c63667635c3,0x620b60b263366331,0x55ac6c553b5630b2,0xe0551551eb0e593,0xb4e53b3b823dfbc5,0x828844889b98468c,0x84b14b4b12280e0,0x3b2e50e80e64b80e,0x50e01e59355ac955,0xb9514b4b1623dfeb,0x55ac3553595e50e3,0xe0551551eb0e593,0x7b1e51e3523df4d5,0xb20b2cb5eb7b0e5,0xc7cb1e7bb7b7b7cb,0x4bebcb7bcb661e76,0x7cb2e76677d74b77,0x1b0e81b877b70f2e,0x1b423df988500889,0x1b81e587884b4b1b,0x20028844889b1b84,0xb4b80e084b14b4b1,0x5ac35533e50e81e1,0x14b4b1eb000e5935,0x492e549f1e51e395,0x45955ab5449b451e,0x40f021e53b457584,0xdc9b592df1b42b8c,0xe878110070e87800,0x59bb55794c998851,0x6b2e90e794c77005,0x9c6b99774c96b1e9,0x7550e05e82df996b,0x4c99570f5e53b2e5,0x8870e87597b556b9,0x8185160089788ac9,0x54c944851e868700,0xe8ac987880e081e,0x851e86880e0885bb,0x59bb55cb94c94884,0xf0e5ac959550e00e,0xf5e53b550e00e500,0x597b557b94c99570,0x55333b31f2df3b39,0x3b90e3bc92df1e3b,0xb0e33b3ecf3b372e,0x3b33b3b6b2e3b556,0x2b8c40f3b3b666b3,0xa1fa2f6b1bdc1b02,0xf2cfca1df34c030c,0xa1dfa3f549ba0c1a,0xb5b30f1d2cfcaf6f,0xdf5c38330f5b8449,0x30f5b4549b65b3f2,0x359fdaf5c383569f,0x76446688336347f6,0xb63b3b2e60a0df36,0x5b5b8562e85b83b3,0x886880a0df834384,0x5b55b5b3e85b82e5,0x5bb55880a0df8383,0x5579fcb5858698f,0x670e1b6c2e1b01b7,0x1b31b221b0e01b26,0xe1b7660e1b331e73,0x1e49b41b2e41e370,0x91b3b1b31b61b6b6,0x1b4773349b1e471b,0x41b1b6e1f56f21e3,0x21e840e2456f449b,0x81b1b46841b1b288,0x255cbbb558cb50e,0xb661e76c7cb0e720,0x7cb4b004b3bcb7b3,0x2e76677d775d7b7b,0x821b477b70f2e7cb,0x841b1b8858bb2e84,0x50e81b1b50e1b41b,0x352e33e8441e58cb,0x585a8f5bb5588338,0xe452e48cb553cfcb,0x76c72e5758545561,0xf2b6b5849b47d14b,0x49b4856fe1fe1f56,0x1e67668894c76767,0x97b773b3b63b443b,0xe93b3b4c9ecec9bc,0xb97b7b559906f7b0,0x7b9bc99ac97b1e7b,0x3b3b4c9007b7b00f,0x7b7b559906f7b0e9,0x77886c78878777b9,0x582280e082087088,0x592dfbb86887d758,0x1b81e57758788788,0x74b8871b886c1b88,0x58582280e0b824b8,0x87881b1b86881b1b,0x8e1f22b8d1e57758,0x90e1bac2e1bdca22,0xb000b11b31200266,0x1b5d9661b4c1e1b0,0xb81e399331b4c91b,0x28891b88ac1b881,0x881b1b9008185120,0xc390df1e58951e86,0x8f23df1a233dfa20,0xb881b8507f6c1dfa,0x5120028891b88ac1,0x1e86881b1b900818,0x788ac988781e5895,0x9900818512002889,0x1b1e58951e86884c,0x120026690e1bac2e,0xb4c1e1b9001b11b3,0x93391b91b91b9661,0x1f1b15b8bb1f1e39,0x95575449b5c31b3b,0xe513caa0e597554c,0x30e5959534c99111,0x9558c0df595560f5,0x881b85959590e595,0x1b1b8008bb820440,0xe54450e81b1b8448,0x8440e876f1b81b81,0x81b1b8cb8858bb82,0x81e58750e851b844,0x8cb2880e2442881b,0x50e81b1b84481b1b,0x4cb0e455cbbb5587,0x4bc4777bcbcb6b2e,0xcbbbb7b7b87cbbc4,0xb464400e49b44cbb,0x3b873b6646766449,0x71b0e81b83b3b0e6,0x84b580b0b24b444b,0x81b1b84481b1b4b8,0x3b01e53b2e58750e,0x53b5cb1e5bc2e50e,0xbb30e50e3bbb501e,0xc93e570e56556b55,0xe58897b557b9564,0x33b3430e455470f7,0xf3b63b668663b43b,0xe3bc92df93b44ea,0xbc7bcb7bcb49b447,0x6b132df6b7b9b47b,0x9c73f7b6b7b1e466,0x47b3c7b7b6bb8f7b,0x770f77b906f97b74,0x9c8f9b44c719857b,0x11e8688b92df6b59,0x38875580e50e80e6,0x850e3885860f30e8,0x338b3e35944bb51e,0x355ea1df1e3fb19d,0x3944a3f35c0e369f,0x9ccb6bcb0e49b2e4,0xb1e479977bcb7bcb,0x76b04f6b7b1e6b49,0xf9c73f6b7b9e4799,0x9770f7973f976b08,0x979cb0e770f7906f,0xb4c99cb99cb59511,0x93cb97b9cb393cbc,0x957cb97bcb99cb93,0x5993557449470f75,0x58b960f358c0df39,0x49f5fb0e5153c53c,0xf3360f3063df7b59,0x3cf32cf33c338c0d,0x3c37b39379f59f55,0x8c0df4c5560f34c3,0x7b997b3c553c9393,0xe82b870f59506f7b,0xe50e84456fe1f221,0x331eb00305503e32,0x9393734c1e390051,0x34b4b72e3e92df39,0x13310b000b05501e,0x30b0b734c1e39005,0x42244b4b30b39939,0x2002aa44889b9b84,0x61df0c4b004b1aa1,0xb41ea8cb1ea88684,0x21144889b78444b4,0x68877d71002e1200,0x786090df87882c87,0x90df2c878689e18,0x62c75e168bb82c78,0xbb65e12e6090df2c,0x505503e306fe167,0x370e390031331eb0,0xb0b70e3993993eb,0xf0df7d55ab5ab54b,0x5510b50b0b2c755b,0xbabab0070bcbcb1,0xf451e0b5eb0b55eb,0xb22b49b4c2df20b9,0xcf8c2ba0f60a2df5,0xeb33ebeb3739eb94,0xdf0eb00ebeb003eb,0x7ebeb4c4ceb005c2,0xf0eab00ebeb7ebeb,0xeb4cfba1dfa0fa1,0x1b3d881b26b200b0,0xb04209b4603df16f,0x30e2a0e2620a2df0,0x622813df6b1e2aa2,0xc3c0c1e0449b2ea6,0xdf4c55ab5ab50ea3,0xe5052e011f9559f0,0x500eb055eb0abab1,0xb5500b0beb0550e0,0x755cf0df6c55ab5a,0x3df0e50b50b0b11f,0xd050db0511f0e533,0xb0e5abeb0babab04,0x57b550e0b557deb0,0xf0b0beb0b0b50e0b,0x43df023df77f8bb1,0xf542b49bad123df4,0x54c955af2df5d13d,0x51911e5a175aa975,0x4cf3c594c9323df9,0xea5a0e59955ad59,0x30e2320b0b990e59,0x82f2e2cceb22eba2,0xa0f0066abab223df,0xbeb2244eb9b9c1df,0x7997abebabeb00e,0xbf90dfeb0bebeb1e,0x74c0e972a2df2e0e,0x71e0ebababeb7997,0x971e040979790e79,0xb266b07092e09979,0x1d1d1e6eb2e60b20,0x1d5b6b9b69b46464,0xab6ab6b1dcb464ab,0xb1e05e0b4b004b6b,0x70b2e00bf90df1e0,0xababeb799774c0e9,0x979790e7971e0eb,0xb092e09979971e04,0x1e631e6262636604,0x431d9b63464645c3,0x412216360e363346,0xb622002400449b3b,0xf42f3b3b4b004b23,0x1002fe11e3b2c1d,0x577bf0df2cab2c71,0xf7552c71e11e0b75,0x11e0b1e11e0bbf0d,0x844889b9b841868e,0x84b4224280e0828,0x50e850e3b4b4b80e,0x186155542df5bb0e,0xe0828844889b784,0x80e084b44b4b4228,0xdf878853b80e3b4b,0xb1181e5785887cc1,0xe0828844889b3841,0x4b80e084b4224280,0x58cb50e80e38334b,0x855cbbb642df5bb5,0x28844889b3841b11,0x80e084b44b4b4200,0xdf5bb0e50e81e34b,0xb0e84480e0855742,0x6bcb8850e868008b,0x7f6355bbbb55cb0e,0x6cb663b668833444,0x8c2840f23b3b63b6,0xb2b1ecb4435c022b,0xf7b0ecb666b6b002,0xbbbb7b6b88cbcb89,0xc3700804b76ccb7b,0x5c370319ac81d6b5,0x48bb1f81d6b5a2df,0x88431d3b1f5c31b1,0xb53e80e624884884,0xe80e621e8681e58c,0x38b3e38cb5580e50,0xe33a2df35533fb13,0x1d3b3f35c32a1df1,0x804334411435a2df,0x4b41b33443200208,0xe92e31d5c2e34b00,0xe020f39933993930,0x496b496b006b91,0x96b94b4b6a2df06b,0xb1914d01e94d6b6b,0x4b04ec049b41b3d1,0x9bd3f998bb1fe7f8,0x2c34b68c4f136d94,0x8719a2dfac7d51df,0x62408040e8488486,0x8006ac898898780e,0x1e5808070f781581,0x69868a4f12cd51df,0xc6ac669670e16116,0x41000e161060611a,0x10101e18144880e,0x888a2df19a2df4c9,0xf1bb11ac89889876,0xe1911810806fa,0x71b790e1b739791,0xf07003e7004b4b1e,0x1e7cb74c774dda2d,0xe94d07cb00bc1df,0x1e020f3993399373,0x794d794d006b0e9,0x94c974dca2df04d0,0xda1df1e94d4d7b,0x9f54d099ba2df4d9,0x58b0e950e9599594,0x94c4e9fb550e1959,0xf55ea2dfdddbdbdd,0xe9ba2df91919aa2d,0xdb553c91194c9553,0x911fa2df0e911dd9,0xf2c44b68c4f136d5,0x68910b2dfac9e51d,0x9868b4f12ce51df8,0x6ac669690e161166,0x1000e161060611ac,0x45c7e34b94b0e36b,0x34cb431d9b334343,0x642112330b2b0b1e,0xb21b622002088043,0x63bb6bbb3664b004,0x22b683f2b0e68833,0xb2b2b4466cb663b2,0x669b2b64aa3b3b63,0x4b4aa420024220e4,0xea2b2baa88664b00,0xd7fd7fc1f8834f82,0x2df66ba42dfb61df,0xb0e6880e6080606b,0xf0b0b6002e68c663,0x63b66b6b6b61dfd7,0x202e20b223b3b6b6,0x9e0b000e2ce2df9e,0xf41df1b0e0bac2df,0x61b68d851df1b8d6,0xf41df1b61b61b61b,0x1b31b851df2b1b2b,0xf0c34c3c32b5cf33,0xb2df0a6c2dfeb0a1,0x6a0c2b349bbb99fb,0x23226250f6299f2b,0xb1b600661b60e29c,0x1b0e6991df1b60b0,0x74c5333d1b61b1b6,0xc2dfeb0a1f0c3b3b,0x8db2dfebab2df0a8,0x22b6a0c222b2b49b,0xcf26b9cf2b4db2df,0xb2e0a9f8c1b361b5,0x3b3b3e2f331e01e3,0xc30030e3b6cf0300,0xa201fa200b3ba9f5,0xb00a66a0e2db2a22,0xe1faa3d1baa660b0,0xc2b1b3dbbdc0249b,0x3a0df35f0b02b208,0x35f6a88d4f8c1f1b,0x6f12f17f3a0df35f,0x35f3a0dfbbbb8cfb,0xc35fc1fc1f1b1b88,0xdf0e012f8c3a0df8,0xc2df0bc1f7cf4b2,0xb3a0df35f0b7b2df,0x1fc1f0a2df12f1b1,0x8c1fc1f12ffb2dfc,0xc2b0c1f2b2b5b30f,0xd2b2a22b0b02b208,0xb2db2aa0e22b0e2e,0x1b2b2ba1b2bdc2b2,0xb0b00aa22aaf0fa,0x3df2e20bbe2022aa,0xd8d6151df2b0e222,0x92df62b68d171df8,0xdf2b6ab6eb1e0b65,0x1e0b171df0e2b151,0x2b000b0beb2b8d2b,0x2df0b0beb2b4c2df,0x3b83fd61df0e0bcc,0x30fc2dfeba1f0c75,0xb26b2723df3e2bb2,0xb2b001b1b2b6b2b2,0x6b222b1bf0f2b1b2,0xdf2b16be2f0b0b2b,0xd20dd8c2ba0f6fb2,0xdf25233df35c0b0d,0x433df349b0252f23,0x2bc1fc1f32bb232b,0x2df6c2df202bbd8c,0xb533df2b49b0b078,0x8c2bac1f5b2825b2,0x882df8c2df202bbd,0x5b2b583ff61df0b0,0xbd2b202b8c2b0c1f,0x2b0e42b2b9b2b2b4,0x32b933df31b1b42b,0x2b1b2bdc2b2b7997,0xd1fd1fc1f7cf2b1b,0x2b2bdc2b1b1b2b2b,0x2df7c2dfbd2b2bbd,0xb2b9b2b2b4bd2b42,0x3df0e2b42b2b0e42,0xdc2b2b79975b2bc3,0x2df2c2df2bbd0e2b,0x2bdc4e2bd1fd1f5b,0xf9c2dfbd2b2bbd2b,0x1dc53df8bb1f122d,0xf81fc13df57f2b1,0xd7c0df7aa2b2bdc1,0xfc2df79710f6d4c6,0x9f97db2df5d53df5,0xf7b117b5b555bcda,0x99f10f7c0df10f10,0x2df8cfaddaa9f2cf,0xc10f10f0cdddd6b,0xdf10fdd10f7c0df,0x95f0eddaa4cfdd7c,0x3f30f2a20b0bdddd,0x22cceb22eb5b2e2e,0xa0f1b1b8d0eab2db,0xebb9f1b1bac1df,0xb0bebeb0bebeb22,0xa0e2553df3b0e2a2,0x1b1b30e3b26b220,0xf31beb31b5c33b30,0x30b3b3b2236b3b9c,0xb5483fe61df0b0b3,0xfc2df22b20c6222,0x12f28d2b1b3dc1f8,0x4b2df1bec00f2b1b,0xb3d4b2df1b01b12f,0xdf0e1b2af1e1b331,0x1b1b61b5b1b1b9c0,0xf1b1b61b1b4d2df3,0x2dfec1b1b3d2df00,0xe1b31b1b5b1b1b1d,0x2022b14a49b335b0,0x2f22b2b8d2ba0f5b,0xdf5b30f2d2df5b21,0x21c5b2b5b2b5b8d2,0x2df3330f5b5b212f,0x2af5b361b61b5b5d,0x1b5b2af5b1b0e5b3,0xe32b32b9c0df5b5b,0xd2df6d2df5b2b2b0,0xcde2ec5b00f0e5b7,0xc0df1b62af1b4e2c,0x1b61b61b61b61b69,0xf2b1b2b2af1b61b6,0xb00f1b31b31b9c0d,0x2b00f2b32b5b3ec1,0x4c2fec3c2f00f3ec,0x2002422442b54400,0x2bdc2b4b004b2582,0xb62c1b4e20de24e5,0x5e161b61b6ac0df1,0x1ac0df2b1b2b2c1b,0xe4559b9b546504fe,0x21250e0524458850,0x5664b4b50e054b12,0x8850e4559b9546ae,0x4b4b12250e052445,0x8e50e64b50e054b1,0xe160e4669b5b6466,0x4b1221260e062460,0x6b65b5b3b0e64b00,0x5b64663b3b63b66b,0x62460e160e4669b,0x64b160e4612260e,0x6b5b5b3b6e64b60e,0xb0e63b6b5b3b5b5b,0x6b9b5b6b46b6b3b3,0x46b161fcb6b0e46b,0x3df2b6b0e0b6b2b4,0xb6b1916b4b5b6b40,0xb5b6b0e5b6e6b4b4,0xb6b6b5b6b6b5b3b5,0x36376441e61366b5,0x63b3b2e6333b360e,0x66f88dd2df1b3b3b,0x2dfc42df351df66f,0xb0b001e68c0e6bd,0x51df66f0e66b6688,0x8bb1f6bab66b66b3,0x9f5b30f5b1b413fb,0x4c5b30f63f93f5b6,0x3fcbcb45b7117717,0xc5b5b7556b6b63f6,0x5b1fb55b7975b5b4,0x10e5b303dfaa5b97,0xf559f55b30f5b7b1,0xf55b6b2dfbd2df79,0xe5b63f5b5b55f545,0xab5baa2df5b3b3b3,0x8246844684666b5b,0x28668662e51e863e,0x11e5b558586553e8,0x30f0e5b63f1e5bfb,0x2df3b3b3a2df0e5b,0x74068093f5b34fcd,0x4b14412002411447,0xf73bc5d33bc74b00,0x5b5d5b5b3373e41d,0xb3d033df75be42df,0x7606c7003df12f1,0xb3b2e0acf211df4b,0x1bcb1b1b000e3b01,0x1b3b001b1b4b4b00,0x7b703e7003b07b1b,0x1b774b4b1b1b6b77,0x7b09cb1e091b77,0x1133df13b3b03b3b,0x13b3b11e23df13b1,0xc9f11b115c34b11b,0xb1f0e010e0101cb1,0x3df81f1de53df8b,0xfacf113df67ffb11,0xe74c0e711974c20,0xa779775f53df5779,0xcb557203df5d7add,0xf775d5dcb74c797,0xe04b4b9711cb0e72,0xf2b66f80df8d662,0x2e03b63b62b67b6c,0xe063b1e6063b0e06,0x6b03b7b06b7b7b0,0x80dfa1f3b3b2e03b,0xb3bc0fd30df3b3bf,0x3b3b0e02e3b7b3b7,0x4d7b7b0e02e3b6b0,0x663e03b4d03b7b0,0x3b003bc33004b4b6,0x3b7b7b33b600663b,0xe3b03b3b2e060,0xb3b001e3b003bc33,0x97b113b03b7b7b33,0x2b7b7b2b4497b40e,0x7b1fb195b5bef2df,0x91917bdddd7b94c9,0xe911997b0e920f9,0x7994c97b7117b97b,0x7b9795163df57b79,0xbff2dfdd7badda7b,0xdd7b94c997b5b555,0xb0e920f991917bdd,0x7b9ba2df1e911997,0x4b86714849b97b99,0xc92c880e2df84c1b,0xbc6b1b1e09152dfa,0x1e2df2e07bc6b71b,0x1e02dfbce23df6b1,0x6b51df1b6051df1b,0x1b11b611e061b61b,0xe0b51df71b7051df,0x72e2df11e011b311,0x3d01bf9f0e8f1e01,0xb6c0e1b71e1b331b,0xe0b1b1b71bcb1b1,0xb731b1b1d2dfec1b,0xdf1b1bcb1b1b31b1,0xd0335b0e1b31b7b2,0xf9f4b7ec0b6c71b3,27]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w114,w2,w0,w1,w4,w3,w6],[w304,w2,w0,w1,w3,w5],[w458,w2,w0,w1,w4,w3,w5],[w56,w19,w2,w0,w1,w4,w3,w6],[w56,w2,w0,w1,w73,w4,w3],[w56,w2,w0,w1,w16,w4,w3],[w56,w2,w0,w1,w4,w3,w32],[w56,w2,w0,w1,w4,w3,w10],[w56,w2,w0,w1,w4,w3,w6],[w108,w19,w2,w0,w1,w4,w3],[w108,w2,w0,w1,w4,w3],[w109,w2,w0,w16,w4,w3,w5],[w109,w2,w0,w4,w3,w5],[w459,w2,w0,w1,w3,w5],[w83,w68,w2,w0,w1,w3,w5],[w83,w2,w0,w1,w4,w3,w9],[w83,w2,w0,w1,w3,w206,w5],[w83,w2,w0,w1,w3,w10,w5],[w83,w2,w0,w1,w3,w9],[w306,w2,w0,w1,w3,w5],[w188,w2,w0,w1,w4,w3,w10],[w189,w2,w0,w1,w4,w3],[w24,w2,w47,w0,w1,w4,w3,w5],[w24,w2,w0,w1,w4,w3,w42,w5],[w24,w2,w0,w44,w4,w3,w5],[w24,w2,w0,w73,w4,w3,w5],[w24,w2,w0,w16,w4,w3,w9],[w24,w2,w0,w16,w3,w45,w5],[w24,w2,w0,w4,w3,w6,w53,w5],[w24,w2,w0,w4,w3,w53,w5],[w24,w2,w0,w4,w10,w6,w5],[w24,w2,w0,w4,w6,w9],[w190,w2,w0,w1,w4,w3,w5],[w311,w2,w0,w1,w3,w5],[w465,w2,w0,w1,w4,w3],[w68,w2,w0,w1,w51,w4,w3],[w68,w2,w0,w1,w4,w3,w6,w5],[w68,w2,w0,w1,w4,w3,w79],[w68,w2,w0,w1,w4,w3,w9],[w68,w0,w1,w16,w4,w3,w5],[w128,w2,w0,w1,w4,w3,w42,w5],[w19,w313,w2,w0,w1,w4,w3],[w19,w17,w0,w1,w4,w3,w6,w5],[w19,w17,w0,w1,w4,w3,w5],[w19,w2,w47,w0,w1,w3,w5],[w19,w2,w0,w1,w4,w3,w555,w5],[w19,w2,w0,w1,w4,w3,w110],[w19,w2,w0,w1,w4,w3,w6,w80],[w19,w2,w0,w1,w4,w23,w5],[w19,w2,w0,w1,w4,w32,w6,w5],[w19,w2,w0,w1,w4,w10,w6,w5],[w19,w2,w0,w1,w4,w6,w9],[w19,w2,w0,w1,w3,w42,w5],[w88,w2,w0,w1,w3,w5],[w88,w2,w0,w1,w3,w9],[w76,w2,w0,w1,w16,w3,w5],[w76,w2,w0,w1,w3,w10,w5],[w76,w2,w0,w1,w3,w6,w5],[w76,w2,w0,w1,w3,w70],[w76,w2,w0,w1,w3,w9],[w312,w2,w0,w1,w4,w3,w6,w5],[w470,w2,w0,w1,w4,w3,w5],[w313,w2,w0,w1,w4,w3],[w472,w2,w0,w1,w4,w3,w5],[w473,w2,w0,w1,w4,w3,w5],[w476,w2,w0,w1,w4,w3,w5],[w320,w2,w0,w1,w4,w3,w5],[w320,w2,w0,w1,w4,w27,w5],[w17,w2,w0,w1,w16,w4,w3,w5],[w17,w2,w0,w1,w74,w4,w3,w5],[w17,w2,w0,w1,w4,w3,w53,w5],[w17,w2,w0,w1,w4,w3,w5,w111],[w17,w2,w0,w1,w4,w3,w5,w30],[w17,w2,w0,w1,w4,w3,w5,w70],[w17,w2,w0,w1,w4,w3,w5,w149],[w17,w2,w0,w1,w4,w3,w111],[w17,w2,w0,w1,w4,w23,w5],[w17,w2,w0,w1,w4,w10,w6,w5],[w17,w2,w0,w1,w4,w10,w5],[w17,w2,w0,w1,w4,w6,w5,w9],[w17,w2,w0,w1,w4,w6,w9],[w17,w2,w0,w1,w359,w3,w5],[w17,w0,w1,w16,w4,w3,w5],[w17,w0,w1,w4,w3,w53,w5],[w17,w0,w1,w4,w10,w6,w5],[w194,w2,w0,w1,w4,w3,w6,w5],[w321,w2,w0,w1,w4,w3,w5],[w135,w2,w0,w1,w4,w3,w6,w5],[w135,w2,w0,w1,w4,w3,w5],[w60,w2,w0,w1,w4,w3,w6,w30],[w60,w2,w0,w1,w4,w10,w6,w5],[w60,w2,w0,w1,w4,w6,w9],[w159,w2,w0,w1,w4,w6,w9],[w232,w2,w0,w1,w4,w3,w6,w5],[w2,w136,w0,w1,w4,w3,w6,w5],[w2,w136,w0,w1,w4,w3,w5],[w2,w195,w0,w1,w4,w3,w6,w5],[w2,w47,w0,w1,w4,w6,w5],[w2,w234,w0,w1,w4,w3,w5],[w2,w235,w0,w1,w4,w3,w9],[w2,w77,w0,w1,w51,w4,w3],[w2,w77,w0,w1,w4,w3,w6,w5],[w2,w77,w0,w1,w4,w3,w79],[w2,w77,w0,w1,w4,w3,w9],[w2,w0,w497,w1,w4,w3,w5],[w2,w0,w238,w4,w3,w53,w5],[w2,w0,w238,w4,w10,w6,w5],[w2,w0,w162,w4,w3,w10,w5],[w2,w0,w240,w4,w6,w9],[w2,w0,w500,w4,w3,w10,w5],[w2,w0,w1,w163,w4,w3,w10,w5],[w2,w0,w1,w163,w4,w3,w5],[w2,w0,w1,w342,w4,w3,w10,w5],[w2,w0,w1,w164,w4,w3,w5],[w2,w0,w1,w503,w4,w3,w5],[w2,w0,w1,w44,w4,w10,w5],[w2,w0,w1,w505,w3,w5],[w2,w0,w1,w241,w4,w9],[w2,w0,w1,w343,w4,w3,w5],[w2,w0,w1,w51,w16,w4,w3],[w2,w0,w1,w51,w4,w3,w75],[w2,w0,w1,w51,w4,w3,w10],[w2,w0,w1,w51,w4,w3,w6],[w2,w0,w1,w131,w4,w3],[w2,w0,w1,w102,w4,w3,w9],[w2,w0,w1,w48,w4,w3,w42,w5],[w2,w0,w1,w48,w4,w3,w10,w5],[w2,w0,w1,w48,w4,w3,w9],[w2,w0,w1,w103,w4,w3,w10,w5],[w2,w0,w1,w103,w4,w3,w9],[w2,w0,w1,w242,w4,w3,w5],[w2,w0,w1,w242,w4,w3,w9],[w2,w0,w1,w243,w4,w3,w5],[w2,w0,w1,w243,w4,w3,w9],[w2,w0,w1,w200,w4,w3,w9],[w2,w0,w1,w516,w16,w3,w5],[w2,w0,w1,w165,w4,w3,w9],[w2,w0,w1,w73,w4,w3,w80],[w2,w0,w1,w73,w4,w3,w9],[w2,w0,w1,w347,w4,w3,w5],[w2,w0,w1,w348,w4,w3,w5],[w2,w0,w1,w349,w4,w3,w375],[w2,w0,w1,w201,w4,w3,w9],[w2,w0,w1,w166,w4,w3,w30],[w2,w0,w1,w166,w4,w3,w9],[w2,w0,w1,w350,w4,w3,w5],[w2,w0,w1,w350,w4,w3,w9],[w2,w0,w1,w522,w4,w3,w9],[w2,w0,w1,w351,w4,w3,w5],[w2,w0,w1,w351,w4,w3,w9],[w2,w0,w1,w16,w523,w4,w3],[w2,w0,w1,w16,w119,w3,w5],[w2,w0,w1,w16,w4,w3,w583],[w2,w0,w1,w16,w4,w3,w79],[w2,w0,w1,w16,w4,w3,w80],[w2,w0,w1,w16,w4,w10,w6,w5],[w2,w0,w1,w16,w4,w6,w9],[w2,w0,w1,w529,w4,w23,w5],[w2,w0,w1,w139,w4,w10,w6,w5],[w2,w0,w1,w139,w4,w6,w5],[w2,w0,w1,w355,w3,w10,w5],[w2,w0,w1,w168,w4,w10,w6,w5],[w2,w0,w1,w168,w4,w6,w9],[w2,w0,w1,w74,w4,w10,w6,w5],[w2,w0,w1,w74,w3,w42,w5],[w2,w0,w1,w357,w3,w10,w5],[w2,w0,w1,w119,w3,w10,w5],[w2,w0,w1,w119,w3,w6,w5],[w2,w0,w1,w4,w542,w3,w5],[w2,w0,w1,w4,w543,w3,w5],[w2,w0,w1,w4,w69,w3,w5],[w2,w0,w1,w4,w547,w3,w5],[w2,w0,w1,w4,w3,w550,w5],[w2,w0,w1,w4,w3,w551,w5],[w2,w0,w1,w4,w3,w41,w5,w30],[w2,w0,w1,w4,w3,w552,w5],[w2,w0,w1,w4,w3,w553,w5],[w2,w0,w1,w4,w3,w75,w79],[w2,w0,w1,w4,w3,w75,w377],[w2,w0,w1,w4,w3,w42,w132,w5],[w2,w0,w1,w4,w3,w121,w70],[w2,w0,w1,w4,w3,w557,w5],[w2,w0,w1,w4,w3,w110],[w2,w0,w1,w4,w3,w206,w5],[w2,w0,w1,w4,w3,w562],[w2,w0,w1,w4,w3,w23,w99],[w2,w0,w1,w4,w3,w563,w5],[w2,w0,w1,w4,w3,w251,w5],[w2,w0,w1,w4,w3,w32,w80],[w2,w0,w1,w4,w3,w32,w255],[w2,w0,w1,w4,w3,w207,w148],[w2,w0,w1,w4,w3,w564,w5],[w2,w0,w1,w4,w3,w122,w30],[w2,w0,w1,w4,w3,w565,w5],[w2,w0,w1,w4,w3,w367,w5],[w2,w0,w1,w4,w3,w10,w79],[w2,w0,w1,w4,w3,w10,w209],[w2,w0,w1,w4,w3,w10,w80],[w2,w0,w1,w4,w3,w10,w586],[w2,w0,w1,w4,w3,w10,w376],[w2,w0,w1,w4,w3,w566,w5],[w2,w0,w1,w4,w3,w568,w5],[w2,w0,w1,w4,w3,w369,w5],[w2,w0,w1,w4,w3,w170,w149],[w2,w0,w1,w4,w3,w570,w5],[w2,w0,w1,w4,w3,w171,w5],[w2,w0,w1,w4,w3,w27,w146,w5],[w2,w0,w1,w4,w3,w6,w123],[w2,w0,w1,w4,w3,w6,w252,w5],[w2,w0,w1,w4,w3,w6,w172],[w2,w0,w1,w4,w3,w6,w79],[w2,w0,w1,w4,w3,w6,w80],[w2,w0,w1,w4,w3,w6,w111],[w2,w0,w1,w4,w3,w571,w5],[w2,w0,w1,w4,w3,w85],[w2,w0,w1,w4,w3,w574,w5],[w2,w0,w1,w4,w3,w132,w5],[w2,w0,w1,w4,w3,w372,w5],[w2,w0,w1,w4,w3,w579,w5],[w2,w0,w1,w4,w3,w580,w5],[w2,w0,w1,w4,w3,w373,w5],[w2,w0,w1,w4,w3,w146,w5],[w2,w0,w1,w4,w3,w374,w5],[w2,w0,w1,w4,w142,w6,w5],[w2,w0,w1,w4,w247,w10,w5],[w2,w0,w1,w4,w41,w6,w5],[w2,w0,w1,w4,w75,w6,w5],[w2,w0,w1,w4,w120,w10,w5],[w2,w0,w1,w4,w120,w9],[w2,w0,w1,w4,w42,w10,w5],[w2,w0,w1,w4,w121,w10,w5],[w2,w0,w1,w4,w121,w6,w5],[w2,w0,w1,w4,w23,w10,w6,w5],[w2,w0,w1,w4,w23,w10,w5],[w2,w0,w1,w4,w23,w9],[w2,w0,w1,w4,w23,w99],[w2,w0,w1,w4,w32,w6,w5],[w2,w0,w1,w4,w207,w10,w6,w5],[w2,w0,w1,w4,w122,w6,w5],[w2,w0,w1,w4,w10,w145,w5],[w2,w0,w1,w4,w10,w170,w6,w5],[w2,w0,w1,w4,w10,w27,w5],[w2,w0,w1,w4,w10,w6,w53,w5],[w2,w0,w1,w4,w10,w6,w5,w30],[w2,w0,w1,w4,w10,w6,w5,w70],[w2,w0,w1,w4,w10,w6,w5,w148],[w2,w0,w1,w4,w10,w6,w5,w149],[w2,w0,w1,w4,w145,w9],[w2,w0,w1,w4,w170,w6,w9],[w2,w0,w1,w4,w27,w6,w9],[w2,w0,w1,w4,w27,w146,w5],[w2,w0,w1,w4,w27,w9],[w2,w0,w1,w4,w6,w53,w9],[w2,w0,w1,w3,w206,w5],[w2,w0,w1,w3,w23,w147,w5],[w2,w0,w1,w23,w45,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 9241 [0x7d774b74b77992e7,0x36b1bcb1b5bbcf33,0xb0e71b0e733f0df7,0x5b5b0e37376ccb71,0xbcb0b5b352df5b5d,0xb00b00b0b9ea770,0xf6271df0c60c0c2e,0xe0c1e0b1ea67b6d0,0xfaa1e0b1ea271df2,0x800e0ba3e0b0eacc,0x2002211246b5b406,0x336b6b4b004b2442,0x6b5b5b2b6b2b5b5b,0xb27b37f5cfdf2df1,0xcb2b8d1b361b6b2c,0xbcb7b2cb04b04b2b,0x2b26b60601b1b6b2,0xc2b2b1b2b72b1b2b,0x4b26b32bcb35e26,0x73e670e67ab6704b,0x261b6c6766761b7,0x36b26b66b6ab6320,0xb34b0304b33633df,0xc360601b1b20e304,0x337feb331b3731b5,0xb3e2032e23237cb3,0xb04b33733df36b66,0x761b5c31e632e604,0x36633be2df6c6366,0xe761b0262060263,0x774b74b77833df7b,0x7bbe2df5cf5d337d,0xb0e7333f7361b61b,0xe37376ccb71b0e71,0x2452df7b2b7b2b0,0x3000b0beb3e07702,0x5e36cf036b36b2e,0xe0303de2df5c330e,0x7b6b7b6b36b00f31,0xb6b4b4d3ee2df2e0,0xb33251df3333f334,0x33f2e36cf2e06b36,0x1e31e0251df5c37b,0x23f37bdcf7b31e0,0x461e49b1e4023f1e,0x6763b63b1e69b65e,0xe49b3e43b3b63b69,0xdf0f2df3b66b6b60,0x649b1e479973b212,0xe461b61b61b61b1e,0x63b552df6ecf6b69,0xcf73b1f2df93b769,0x691b4e2453dfde20,0x1b61b61b61b64c1b,0x31b991b991b1e0b6,0x93e0b39931e0b31b,0x29c231e262620e0b,0x1b6449b1b664460e,0xb1e61b61b61b61b4,0xc9eb33005333d1b1,0xbeb1337003b9399a,0x9eb3ab3ab990091e,0xebeb32e979793939,0xf5c2232ab2771e93,0x2e25b2cc2cc322e3,0xbababb2f2c3f2323,0x4eb49b4cccc61b61,0x67997ebeb22eb4cc,0x5c31e631e6262636,0x346431d9b6346464,0x33ebab36360e361b,0xc2feb379979394c9,0x34c33931e93c2feb,0x9737939392e37393,0x79979379939392e3,0x3f5c33ebab30e799,0xc35bebccebcc3ebe,0x2feb3278febccebc,0x33e3f33cc3b2feba,0xcc3ab3ab2e35b3ab,0x35c35c2e3cc5b35b,0xcccc5b3cc5bc2f5b,0xf3c2fa2f336fcc5b,0x34b94b0e36bc2fb2,0x34345c1e31b31b0e,0xb1e34cb431d9b334,0xe9339931b1b0b2b0,0x74b9931e97997930,0x3739334c339334b7,0x73792e3bb2df3a2f,0xf99397971e393939,0xfa2f393975f2dfc7,0x90df0cf92df30ec7,0x9b46bbca913df2a9,0xf2a390df0c6f2df3,0xf82fdba4bb4a433d,0x6f1e1b8832b40fc1,0xf3b1bab0e1b3b1b7,0x1e1b0d0d0e1bb53d,0x2e3b73b63b0e1b44,0xb221b1b2661b1b88,0xb0e1b441e1b6b0e1,0x355332b6b3377332,0x333b0e31f2df3b0e,0xb0e35571e3b95e3b,0x3b336b0e33b3ecf3,0xb663b6b3b3b6b33e,0x45c363f2df57c3b3,0x887f2df2d752df9b,0xe63347f633b360e3,0x1e3673b3b63b63b3,0x5b4e33b3bfc3e38b,0xfc9339442b35c0e3,0xe93993939338b993,0xf2df0e930e93b0f1,0xf36c0df334c33935,0x393935b37f2df399,0x5b93934c93993939,0xe74e95ba5f6c0df,0x22449b0e1b441baa,0x40ea1b421b0e0a24,0x1b4b4b1b0e01b4b4,0x2ea2b1baa1ba881b,0xc33ea0a001fea2b,0xb31ea2b33c33ed33,0xea1c2b32b0c3db3d,0xf2dfa1caa0c30c31,0x13eadb2bdb2b1ea9,0x37d33731101005fe,0x1e1db3db37730d73,0x1e71e17373773773,0x766c6c66776229e1,0x1e202624b004b600,0x26200f688665ab65,0x6b6b7d1dfd91df0e,0xf449b420eab29c22,0x3d1b3860a1b1a33d,0x697622af2df952df,0x12e26260076acac6,0x6288660b000b1ab6,0xf6d1dfc91df6cb22,0x9c2abececa2f22a2,0x3ac0e393355abab2,0xf33199300333b003,0x5334d0031133b33d,0xf3af2df5c3eb0e35,0x69c3aba2f33a2fa2,0xbb55223e86686446,0x33df2a390df0c556,0x23b4282fdba484a5,0xb2e30b0b4b0b0b5b,0xeb0b13310b36b36,0xa30b5c330e0b1e30,0xbf3d1b3688d03df,0xf1b880801b0bf2df,0x6e1be03df31bc1,0x3d1b0b1b1b0b0e1b,0x1fa2a23343f12f33,0x20af6b1e2a26b327,0xf2df5c31e01ea662,0xa796b2826b6b0eac,0x37b2e30b0be2f2b6,0x33df0e3ac2df0b37,0x4d030db0323f0e36,0x5c3ab1e30e0b1e30,0xb0beb0b30b3df2df,0x1b76b26b21d33df0,0xb41b1bdd2b8d1b36,0x1b2b1b41b2b441b1,0x771b1b991b1b31b3,0xd1f1b30e1b2b2e1b,0xf332bbd0e31b2b1b,0x31b37fd33df2219c,0xbe2df543dfadd22b,0x776d6d7aa1b2bdc3,0x7b5b555bfda9f755,0xfdcf7bde2df191dd,0xd33e0f7f0dfe0fe0,0xbd2dfbf2dfa9faad,0xf0df3e0fe0f3dddd,0xb1eddaa7f0dfe0f7,0x3b22723df32a20b0,0xf0d2e20a0e2553df,0x25c300663b3bce2d,0xb6e20bbe2003b3b2,0x62b6f80df8d6c0f2,0xf2b1e063b63b67b,0x2b8d3bf80df0e2bc,0xf2df7b3b1e02b03b,0x6a2df2e0c0f3b2be,0xeba1feb1e0c0f2e0,0x3be2feb7bebd30df,0xdf2e03bc0feb0beb,0xa1f3bc0fd30dfee2,0x7b3b490df3bf80df,0xbc0fd30df1e02e3b,0xa1f3bf80dfa1f7b7,0xb3b1e02b03bd30df,0x2e0c0f3b7bff2df7,0xb20b20c0f0ca2df,0x66760e71e673e63b,0x63b63b7760e76c67,0xb20b260e3b4b004b,0xa1dfc0f1e63b2e60,0xfbc6b6c66c667675,0xb6bbccb6673b103d,0x7b2b4b004b3b3b63,0x75d0b20b29af7b2b,0x3df7b103dfcb77d7,0xcb7e7c0f776cb600,0xb1e70e3b73b0e76c,0xe0cb4b77203df77,0x22df9e0b1e04b4b7,0x2e77d1e70b2e00bd,0x707e71e0bc0dbcdb,0x1e073e04b01e73e0,0xf70b2e00bc0f9e0b,0x3b73b371df6c3bc0,0xe7c0f71e02e3b7b,0xe0703b76c3b371df,0xc0f3b7203df7b3b1,0x21cc04b0da2df2e0,0x22b8d2ba0f716b20,0x42b540440303df6b,0x4b258220024224,0xb3e52b6b536b2b4b,0xc3101000fe1552b6,0xb6b36b33751df332,0xdf2c32c2c31e11e0,0xe11e0b1e11e0b751,0x524884451b41b57,0xb50e054b1221250e,0x3e51b1b551b1b4b4,0x84451b41b0e5eb7b,0x54b14b4b1200248,0x51b1b551b1b4b50e,0x44eb0e1b440e1b3e,0x1b1221b0e01b2411,0x4b1b0e01b4b160e2,0x35b1b61b361b1b4b,0x411441b1b41b1b1e,0xe41b1221b0e01b2,0x4b4b1b0e01b4b11b,0xe1b31b7a0df0e1b,0x445b5b42d5b1e35b,0x2b5b0e0b5b2b41cb,0x1915b4b6b6b9d2df,0xf7b5b30f5b4b4b5b,0xb5b5b6b7a0df7a0d,0x5b5b4d7a0df5e5b6,0xf5b7946bb2d49b4,0xc73d1b1b5b03df83,0xfb2df4b072020026,0xf1d6bb6b1f7c1b3d,0x1b35830f5bcbbcd9,0xf0ac9a03df1bf3d,0x5b3d1b4bf9f01b90,0xdfcb4b07606c7e7f,0xb48a2df5b3d1b011,0x1b7001b4b0400f09,0x1b6b70700f0ac73d,0xac0e1b91e1be7f3d,0x1b0e01b1b9111b1b,0xb1b931b13d2df00f,0xb5b1b1b4bf9f1b11,0xb0e1b31b0c2df1b1,0xb1e37a2df5b3d1b5,0xb5b449b0e1b440e1,0x2b1b1bbdbd1b1b41,0x1b991b1b31b4d2df,0xcf1b1b5b1b1b771b,0xb2e31b5b0e1b31b7,0xf55d2df81f13b1f8,0x1b3330f5bbcf643d,0xfb2e1b3d1b30f35b,0x3df3e1bfc30e1b1,0xf1b31b1b4a0df1bb,0xdb174c731b3d1bac,0x5fcb7b171176d2df,0xe5b975b555bd5f1,0xa5b5b7113597374c,0xb7d2df2d2df5badd,0xb7e2df7b5b1911e5,0xbf2df3cf535330f5,0xf5b35b55a03df8cf,0xea2df5b330e5b315,0xc0e1b0c1e1bd5f5b,0xa212f1b6baa1b1b8,0xb0ba1b1b153df31b,0xbb1b1b0b0b1b0e01,0x5b0e1b31b12f1b1b,0x85b445b5b1e33d1b,0xbb3e8cb5b55b5bbb,0x55b5bbb5b5b2e588,0x855b88cb5be9f85b,0x35b5b55858bb551e,0x5f5b31e5b555b5b3,0x1df1e5b30f5b5b31,0xdfd4fc03df1e31a,0x49b494f5b1b35b4a,0x776011b190d2dfa1,0x2df6c1b388013df8,0x74478001bf03dfd5,0x412002411449b7cb,0x7d74b4b700cb4b14,0x5b3e75b113df5d5d,0xf5ba49b475b75d5b,0x313df860a1b1a33d,0x2213df2bf3d1b388,0x24aa449b1b664462,0x64b004b11b612e26,0x233d1b1b62262886,0xdf4bbc043df3329c,0x31b19e4f6c1b32e2,0xaa77552e71191b4c,0x5d334c797cb5575d,0x1cb77372f737b95d,0x9737997114b4b971,0x55bddaa7b749f535,0x9dddd334c997b5b5,0x117b99372f937b11,0x64b81b17849b41e9,0xac1b388413df84c1,0xb488263df89262df,0xf42f6a01b177fa49,0x13df462df5b1df42,0x64463b6228866225,0xb611e24aa449b9b6,0x5b1df42f4b004b13,0x88363df873b3b23b,0xc0df6101b19149b4,0x2b613df562df6c75,0xf3c6f2df061df0ca,0xaa4a44a9b3eacf2d,0xc3c1e0c11a5b1afb,0xdb3c0ea3ca3c0ca0,0xc13df30f5b0801ba,0x11249b0e5b445b5b,0xe45b0e25b005b22,0x4b4b5b0e05b4b22b,0xb00e5b2b5b2b5e5b,0x339933b3bab9503,0xe0991ebeb13b3b70,0x99771e93b2df9eb0,0xb68866227799ebeb,0x66c6c667760e2626,0xe202624b004b6007,0x5d1dfb91df5ab650,0x26b6bab26b6b226b,0x2f6a03177fa49b48,0x2d13dff8f56fe1f4,0xc669766cb2288662,0x1ab611e260076aca,0x1d1dfa91df0b000b,0xb55abbc2abbc6b22,0xb3b933b3beb553b3,0xb0093b0033bac6c3,0x42f3b00bc13b3b13,0x6b1e3bd13df0d1df,0x9b43b46621213b3b,0x20020880bb5bbbbb,0xbbbbb4b004b23b62,0x36366336680e61e3,0x3b63b331b2df633b,0x8b335b4e3673b3b6,0xb3b1e35c33443433,0x16116639442b0e33,0x9b69b464641d2c0e,0x116b11d46411d66b,0x971000e161610606,0xd7e92df0e9774c0e,0x95b7b7b5bdddbdbd,0x9979797797797911,0x9979979411474c97,0x195b7bdb5b0e90e1,0x2c0e161166711991,0xd66b9b69b464641d,0x606116b11d46411,0xc2b6d31000e16161,0x8a04157f68953dfd,0x40e82ba4a468dc2b,0x2b581e29b82b4848,0x254b004b45841e28,0xf68a53df6c76d355,0x4a81bdc2b8104167,0x4f91df82b882bb4a,0xb8581e29b82b4848,0x254b004b45841e22,0xb3b41411e3b552bb,0x5b5b9b43b42d2d3,0x22d0e0dabab808,0xb004b443b3b63b42,0xe1b1e3babab3b3b4,0xb1e3b3a1df7c5510,0xed0e0c2b10e3b1b1,0xe0b5ea2b7b7b2b2b,0xb5ea1c0e2b0c2b1,0xb04e0b0ea1c3ea1e,0x4c1e70e0ba5e0b00,0x71e11e0b1e175577,0xb2e11e0b3e177557,0x2126602fe11e0b14,0x49b63464645c3661,0x626b6b3023df040,0x34b004b21b60e260,0x66860e80e63369c6,0x80886c878878788,0xb558585200255677,0xc523c0e5ab6520ea,0x7b27b05058852576,0x54b0504b55333df5,0x2e62e2052e25204b,0x7678a1df11f0e565,0x87ab123df6c66c66,0x6b943dfab6b66b86,0x60266b6b4b64b6b,0xdfbb877d76ab0262,0x88603df5123df4c2,0x788787578811f876,0x5fcf50e71e8586c8,0x2024bf5bb5570805,0x9f0df4cab11f9850,0xe04d00fab4d95599,0x11f95abab55c2df2,0x4d900f99f0df955,0x23df555e0594c51e,0xd52a2df2e011f553,0xb011f1e054b4d4b4,0x6c33c3c330303aba,0xfeb3c0e505033eb3,0xeb1ebeb15500f00,0xf0ceceb7b0eeb4d0,0x48a2ba2a83b2390d,0x8c53dfdc2b6d3521,0x61df83f8a03157f6,0x530e5a0f05033b5d,0xf0e5eb55ac56c559,0x51500eb57b55d53d,0xc76d3cb1e5004d15,0x8103167f68e53df6,0x59535505033b54c7,0xf53df554b4bac575,0x715510b000b5755,0x4044c94b4b50b50,0xd980803394949933,0x1224d0e04d255994,0x4d4b50e094b14b4b,0x303034c94d94d94d,0x4d95050339393993,0xe04deb5599063df,0x514b4b1392dfeb4d,0x684c994d4d94d4d5,0x89b8948484880404,0x4b158120028950e,0x5033b54c91e54b0,0xdf1e5ac595595355,0x1551500eb5955163,0xb03b0abab91e5009,0xcebeb36c33c3c0e3,0xeb155eb3c0e50503,0xbbcebeb4d00eb1eb,0x70e860e80e66bebe,0xb20b2886c878878,0x3b554b784b8580e5,0x3b3993beb0e3b73b,0x505077ac3b93b3b9,0x13b3b1500eb3b0e9,0x2b6b2b2b71e3b009,0xb6b6b26b60601b1b,0x2b2b1b2b92b1b2b2,0x1e26b2b1e26b2bac,0xb26b0b000b12b6b1,0x3e2fe2fc82df6b26,0x95355e2f3c3b0505,0xeb0e5eb55ac56c55,0x7b0e5004d1551500,0x4b44b81b6b7cb57b,0x119b874848488714,0x80e62e1002e12002,0x484880c81b6a4242,0xa120021ea9b89b48,0xe6aa60ea4b004b1a,0xf875570f2e870e80,0xe3b580b0b55292d,0xb4b4b3b3b73b4c9,0x93b3b93b3993b90b,0x93b50503b044ac3b,0x13b3b10b000b993b,0x4b4b0b0b3b0b5009,0x71b4b4b001b1bbc7,0x34b4b9771b71b71b,0xd90d0b977bc00973,0x53bc93b05053bc70,0xac575595355e80df,0x10b000b571e54b4b,0xc94b4b50b5007155,0x94993b3b4040bc9b,0x2002559980800e94,0xd4b50e094b14b4b1,0xbc9bc94d94d94d4,0xe9393990e3b03b,0x4b1eb00eb5599505,0xb94d4d94d4d5514b,0x3b91e3b73b4c90e3,0x4ac3b93b3b93b399,0xb993b93b50503b04,0xb500913b3b13b00e,0x81bbc973b6b93b3,0x88e80df81bcb9404,0x285889b8948484,0xc91e54b004b15812,0xdf53bc93b05053b,0x3e5ac595595355e8,0xe50091551500eb59,0x87870e860e80e691,0xb24b784b886c878,0x4c90e61e5858520b,0xc6966961b993e696,0xab6120020e61b66a,0xe66b96ab0b000b1,0xac89889890e860e8,0x9158120080220e8,0xf89860e80e61e580,0x8ac898898788891d,0x120080228898560e,0x4c90e61e58009158,0x966961b99691e696,0x6120029961b99ac6,0xfab966b0b000b1ab,0x9bb1f8b7cb03dfb1,0xe594c941bfb0e43,0x955957557c590e57,0xaa3c5955fc1e54c5,0xb31b3359511911e5,0x342b40e34342b331,0x733991e31c2b332b,0x43df33dc2b3e32b7,0xdc2b32b81f192df7,0xfc03df2b81f1fb33,0xc1e2b3e0f2b3cd2d,0x1912b5b0e2baa44d,0xf1e63b0e62b81f2b,0xc66c667679a1dfc0,0xb6673ba23dfbc6b6,0x660b20b263b6bbcc,0x7f4b6b64b3b3b63b,0x30f5b2b42b97fdc9,0x5bab5b3c3c5b3c5b,0xe5b75b75b5b97f0e,0x5baa551a570b1df4,0xa55a7b115baa553c,0xbdb4c8bdb25fec5b,0xf006632abab72bd,0xfdb2db23227c1dfa,0xb22a0e20eb22eb82,0x30e161166eb000ee,0x3dfac6366963665c,0x16102021136631b2,0x5c32e1611661000e,0x23dfac6366961b66,0xe16102021136631c,0xb1c23df334c91000,0x199db932c9361b61,0x19dbac4c91b0e91b,0x10202aaf12b2e191,0xf1e2661000e19119,0x49b69b46464e1fe1,0x6023b1e23be1f040,0x2663b3b4b004b03b,0x9b46464bb2bbbb1e,0x23b1e280802bb9b6,0xb3b3b4b004b03b60,0x4840e82b0801bdc2,0x580255e29b82b48,0xbb836b2b554b004b,0xb82b484848860802,0x2bb251e22b81e29,0x63b3b554b004b058,0x88549b42b1e51615,0x552e2052e2528484,0x520e34b4b50e054b,0x48854345511b151b,0x27b0e2052e252848,0x34b4b50e054b550e,0x504bf82df551d5c,0x45c314141b1b3370,0x3848431d9b334343,0xb004b331b1b02023,0xb34643c312121e64,0x361b02026384843b,0x652dbabab4b004b3,0x52257ac52db0e5ab,0x52e2525db0101882,0xdfcb0e50e2db0e20,0xab4b0b50e050bb82,0xdb0e5abbc5ebdbab,0x5db01012e59ac5eb,0xb05905055bf5eb0e,0xdb5b82dfdb0e5ebd,0x83b390df0cac1f4b,0x7d742b2b2a5b62df,0x4170e137713001bc,0xf7b0e0b0e14b4d47,0x1171e14b10b1d22d,0x74770101163b3b17,0x16102021184843b4,0x951df3333f31000e,0x3ac2df2e0b73ab33,0xd3db323f33733df3,0xe0b951df73733f34,0x7b31e0b6c36c2e31,0x4d77b723f37833df,0xc22df2e0b23f1e0b,0x523ab2abab0e4b0b,0x9b4235c2cccc01b0,0xb22040425bcc2eb4,0x230e20eb1e230e2e,0x4bebeb22b2f2c3f,0xb739334c33934b0,0xb9737939392e31e,0x79931e0b9392e31e,0xe0bc7f1e0b979793,0x3e3931314e30e4b2,0x1713379393ac1e39,0x3962df87f392f399,0xdf300f03033d62df,0xb334b73770e30c12,0x43490e314b14b1b1,0x2331414399b3343,0xb339931b1b023203,0x12123e64b4b30034,0x9b63464641b1b5c3,0x66bd36a4a43a33df,0x9c361b69c0262602,0xe34b004b33b33df,0xb5c36b310101b1b2,0x3df6b3eb331b3931,0xe2326b6b396b33d3,0x6b0e30e26b0e2032,0xe34b0b30e030b27f,0xe39335c36b310103,0x96b33e33df6b3eb1,0x3036bf3eb336b6b3,0x7f6b0e3eb6b03eb0,0x35c31600664b6b32,0x1e13bc1f33df113,0x1033f02df131e10,0x21e184843434cb31,0x3b3b1001e1010020,0xe1b15c314b001b1,0xb1e13bc1043df11,0xcf1e14b100f62df1,0x1b133e02df13111,0x4841cb34347b3101,0x1000e11b10202118,0x1b1733110101b133,0x18484179b3343434,0x1b10202072df1db1,0x61166130e01171e1,0xc669676a1df2c0e1,0xe186871443dfac6a,0x1331000e16102021,0x33434345c30e11b1,0x31e134bc411d119b,0x1661000e11b102b0,0x6366961b5c32e161,0xe136631543df11ac,0x1331000e16102021,0xb33434345c30e131,0x31e134bc411d119,0x611661000e13102b,0x1ac63669635c32e1,0x21e136631743df1,0xcb11661000e16102,0x41cb9b69b46464cb,0x6161020211cb1848,0x6023b6b6b1000e1,0xb46b4eb426bcccc5,0xb20404ebcc6b20ee,0xb0e26b0e20eb2e2e,0x4b4beb0e0eb4bebe,0x64647a1df42f5566,0xb04043b77f9b69b4,0x4b3b3b63b020263,0xe17887bc4c74b0,0x38f7bb771bb0e180,0xb948f171e19710b1,0x94949964b84b336,0x2e1404002020e101,0x43dfb92df94c9100,0x4992c994b84b1b11,0x100e199b5b94949,0x372df1db1190e101,0x940db1025b205b02,0x65b15b0e03e14104,0xf2d66b9c6b7b49b4,0x77d76b3b1b6bd43d,0xdf5243dfbc2dfbb8,0x7578811f87688703,0xb551e8586c878878,0x585770b20b28bf5b,0xf65b4b784b55fcf7,0x72df849b46c73c0d,0xbbc8081f43df11d6,0x3df1343df894c94,0x898919882c896888,0x9f1bb2e1811ac898,0x1000e19118102021,0x8816f1443df894c9,0x898898719882c896,0x9bf1bb4e181198ac,0x91000e1911810202,0x61b61b1543df334c,0xb0e91b19932c9311,0x12b4e191e1ac4c91,0xe1911910202abf,0xc1b1643df334c910,0x91b19932c935b1bb,0x4e191e1ac5b91b0e,0x11910db05bbbf1db,0xb84b836b91000e19,0x9b894848488cb164,0xe19118102021e1,0x7cf0df6c6c11f710,0xab5cc2df2e0b7557,0xfab4d11f5ab943df,0xcf0df75511f74d00,0x6c76c576c6c51e0b,0x1f55fcf551e0b6c7,0x3e0b11f3e0b57571,0x2abab0e4b0b1f1df,0x432bbbb01b01b663,0x8025ebbbeb4bb4bb,0xbb1e20bb2e2bb280,0xf83f4b004bebeb22,0x808081b557ff61d,0x9b89b484840e8a0f,0x850202f4f5bb5588,0xb567f7d74b004b55,0x89b8748484880801,0xb004b55850202558,0xbbbb606023b6b6b4,0xebbbeb4bb4bb4bb2,0x20bb2e2bb2808025,0xb004bebeb0e2bb0e,0x46464bb6bbbb1e64,0x263b80806bb9b69b,0x4b004b3b3b63b020,0x6080806bbb836b6b,0x5889b89b484840e8,0x5cbbb020205f5bb5,0x1d1d5e64b004b558,0x1d5b6b9b69b46464,0x63b6bbc68080603b,0x4b3b3b63b660202,0x37bc608083bc74b0,0xb874848488e80df8,0x20239f5bb550e859,0x334c94b004b55850,0x32c93c9f11b1b1fb,0x2b2e14144c911919,0xbc001e140040aaf1,0xc111d2c0e11b11bc,0x41fb15b9bbc9bbcb,0xb0010db12b2b1d14,0xb1fb83b1f1d00111,0x8859b8860f830e81,0x1148245bb50e8454,0x77fb9fbb8cce3fcc,0x859bccbb88ad80c5,0x82825454aa84a41e,0xe65191542242cbbb,0x69b661d1d1e63b11,0x642140e64641fb9b,0x93b973b4c93b9796,0xe3bab3bab3bc92df,0x79790e7973b93b92,0xb979797973b793b9,0xab3b979713b7fb93,0xb73b94b3b1e93bab,0x1df10faa66a11e64,0x3b3b57f66b66368c,0xe622126b6622626,0x4a1df20f66116611,0x6bbccb63b67f3366,0x63b3b64b2110e63b,0x76691cb77d74b64b,0x477cb2e720f7774f,0xb2b7b2b77113b43b,0x7b44b444b75d9af7,0x5b4b4b7cb4b71fb1,0x5c39b4b1f8b35b31,0x43df022df81f3413,0x31b3341b1d522df8,0x3343434335c1e31b,0x2bbd1e341d41fb9b,0xc33937390e31b1b3,0x6c2df392f3739334,0x93939737939392e3,0x3979793934c0e393,0x92f3997997137fb9,0x31e937af6af753df,0x34c33934b773994b,0xe37c2df392f37393,0x9393939737939392,0x397979939934c0e3,0xf92f399799713799,0x93f12dfb12df853d,0xf334f0dfe0f0e71e,0xfd03df1b1fb9cf81,0xfe0f3dd2df1be03d,0xeb9b9beb4f0df3e0,0x2baa34344f0dfe0f,0x3f81f22c02df2bcd,0xaf191e33df42242f,0x337d7f33df317d35,0xf737043df1b1b1fb,0x34cb1b771b0e7372,0x444bcbec2b2b1134,0x664b4b71fb17b44b,0x665b61d1d66eb6aa,0xfb4461debeb9b69b,0xf5b96262266ab221,0x1d6f1df81f4cd60d,0x1b5b1b111e6b7a6f,0xb9b46b46b41d1d6b,0xcb4cb46b45b6b9b6,0xb2b6b1d1fb89f6b,0xb4436b6b9c6b0b2b,0xb61f4b114b42d1b6,0x1d3b1f8bb1f7c5b6,0xdf1db1f8b4c2c1b4,0xcc4f143df0e179a2,0xc7b77144b1f8b9b2,0xd5a2df9b1f8b4c92,0xf1d1f33df90b2df1,0x4c2c0e2df413dfc4,0x90e71721fb1f8b2c,0xbebaaeb799774c0e,0x90e7971e9ebababe,0x797eb9799797aa77,0x971aafb9799a9a79,0x9ab5febddaeb9979,0xb74c74b7794b9a9a,0xdf0e7f7ff43df7c,0xa7971e157cb6e7d6,0x11cb5ba84f75ddd7,0xdf5b7b94c94b4b55,0x5b7b7b5b5b96f053,0xe97979799d60df99,0x93e1997444c5b970,0xddd5ba5bfa2df955,0x90b7b0b5ba28f5bd,0xb4b4b51910e5117b,0x6b41d1d1e6b5b2e6,0x1d5b6b9b6b9b46b4,0x89f6bcb4cb46b43b,0xb2b0b2b9c6b6b1d,0xb6bd43df6b2d6b6b,0xe9774c0e974b114,0xfd43df5b1e0b706f,0xb90e79791195b14,0x1e0b94114797971e,0xe0b9919170e1fb97,0xb0b10b10b0b18f1,0x7f2df2b1df7c0e4b,0xc57c55b0e5a03df5,0x56d559570e57c557,0xa3c5ab57bfc1e54c,0x3cc35117b57b55a5,0xab2e35b3ab33e3f3,0xb35bcc3ab3ab3eb3,0xc35c3eb35c2e3cc5,0xbeb5bcceb35b5b35,0x2fc3f30e2cc5bcc5,0xfebc3febc2fb2f3c,0xe35b3bd3a3a4e3b2,0x5b5b35c38c1e30c3,0xf331cbd0e3a6ba33,0x82dfb2f33753dfc3,0xb0b30e030b2bd3a,0x35b3cc33e3f33cc3,0x3c3f3bdbd3bdbd2e,0xcc3cc5b35bcc3b2f,0xbd5c35ccc3e3f0e3,0xcc5b35b5b35c35c3,0xecc3cc5bcc5bcc5b,0xf387fc3f321cbd30,0x1ebd622dfb2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:=[[w2,w0,w1,w23,w147,w5],[w2,w0,w48,w16,w4,w3,w5],[w2,w0,w48,w4,w3,w6,w5],[w2,w0,w103,w16,w4,w3,w5],[w2,w0,w103,w4,w3,w6,w5],[w77,w0,w1,w16,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 212 [0x35b3cc33e3f33cc3,0x3c3f3bdbd3bdbd2e,0xcc3cc5b35bcc3b2f,0xbd5c35ccc3e3f0e3,0xcc5b35b5b35c35c3,0x1cbdcc5bcc5bcc5b,0xfb2f3853dfc3f3bd,0x868484661ebd722d,0x2828422420e82b0e,0xe61df83f1e58cb58,0x448486885c53df44,0x55122121811e82b8,0x3dfcb58522cbf5bb,0xe868484668cb55d5,0x4b84b85844b244b2,0x685e53df447d71e5,0x14b1810e85784484,0x7585dbf5bb5514b1,0x840e64b4b55f53df,0x1e52824e8422424]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 774 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w256,w14,w2,w0,w1,w4,w3,w5],[w150,w8,w2,w0,w1,w3,w5],[w257,w7,w2,w0,w1,w4,w3,w5],[w64,w14,w2,w0,w1,w4,w3,w5],[w64,w8,w2,w0,w1,w3,w5],[w64,w20,w2,w0,w1,w4,w3],[w64,w7,w2,w0,w1,w4,w3,w5],[w64,w39,w2,w0,w1,w4,w3],[w64,w2,w0,w1,w16,w4,w3,w5],[w64,w2,w0,w1,w4,w3,w10,w5],[w64,w2,w0,w1,w4,w3,w6,w5],[w151,w14,w2,w0,w1,w4,w3,w5],[w151,w8,w2,w0,w1,w3,w5],[w151,w20,w2,w0,w1,w4,w3],[w151,w2,w0,w1,w4,w3,w10,w5],[w258,w2,w0,w1,w16,w4,w3,w5],[w46,w14,w2,w0,w1,w4,w3,w5],[w46,w8,w2,w0,w1,w3,w5],[w46,w7,w2,w0,w1,w4,w3,w5],[w46,w11,w2,w0,w1,w3,w5],[w46,w19,w2,w0,w1,w3,w5],[w46,w2,w0,w1,w16,w4,w3,w5],[w46,w2,w0,w1,w4,w3,w10,w5],[w46,w2,w0,w1,w4,w3,w6,w5],[w210,w2,w0,w1,w4,w3,w10,w5],[w173,w2,w0,w1,w4,w3,w6,w5],[w29,w14,w2,w0,w1,w4,w3,w5],[w29,w7,w2,w0,w1,w4,w3,w5],[w29,w2,w0,w1,w4,w3,w6,w5],[w29,w2,w0,w1,w4,w3,w5],[w65,w8,w2,w0,w1,w3,w5],[w65,w2,w0,w1,w4,w3,w6,w5],[w65,w2,w0,w1,w4,w3,w5],[w92,w2,w0,w1,w4,w3,w6,w5],[w260,w2,w0,w1,w4,w3,w10,w5],[w37,w8,w2,w0,w1,w3,w5],[w37,w2,w0,w1,w4,w3,w10,w5],[w37,w2,w0,w1,w4,w3,w5],[w212,w2,w0,w1,w4,w3,w10,w5],[w264,w14,w2,w0,w1,w4,w3,w5],[w94,w14,w2,w0,w1,w4,w3,w5],[w94,w8,w2,w0,w1,w3,w5],[w94,w2,w0,w1,w4,w3,w5],[w266,w14,w2,w0,w1,w4,w3,w5],[w14,w7,w2,w0,w1,w4,w3,w5],[w14,w11,w2,w0,w1,w4,w3,w5],[w14,w31,w2,w0,w1,w4,w3,w5],[w14,w43,w2,w0,w1,w4,w3,w5],[w14,w12,w2,w0,w1,w4,w3,w5],[w14,w39,w2,w0,w1,w4,w3,w5],[w14,w24,w2,w0,w1,w4,w3,w5],[w14,w19,w2,w0,w1,w4,w3,w5],[w14,w60,w2,w0,w1,w4,w3,w5],[w14,w2,w0,w90,w1,w4,w3,w5],[w14,w2,w0,w130,w1,w4,w3,w5],[w14,w2,w0,w96,w1,w4,w3,w5],[w14,w2,w0,w1,w44,w4,w3,w5],[w14,w2,w0,w1,w16,w4,w3,w5],[w14,w2,w0,w1,w49,w4,w3,w5],[w14,w2,w0,w1,w74,w4,w3,w5],[w14,w2,w0,w1,w4,w3,w365,w5],[w14,w2,w0,w1,w4,w3,w5,w208],[w14,w2,w0,w1,w4,w3,w5,w30],[w14,w2,w0,w1,w4,w3,w5,w70],[w14,w2,w0,w1,w4,w10,w5],[w393,w8,w2,w0,w1,w3,w5],[w57,w7,w2,w0,w4,w3,w5],[w57,w12,w2,w0,w1,w4,w3,w5],[w57,w19,w2,w0,w1,w4,w3,w5],[w125,w2,w0,w1,w16,w4,w3,w5],[w125,w2,w0,w1,w4,w3,w5],[w271,w8,w2,w0,w1,w3,w5],[w8,w7,w2,w0,w1,w4,w3,w5],[w8,w7,w2,w0,w1,w3,w5],[w8,w11,w2,w0,w1,w3,w5],[w8,w31,w2,w0,w1,w3,w5],[w8,w43,w2,w0,w1,w4,w3,w5],[w8,w43,w2,w0,w1,w3,w5],[w8,w12,w2,w0,w1,w3,w5],[w8,w39,w2,w0,w1,w3,w5],[w8,w24,w2,w0,w1,w4,w3,w5],[w8,w24,w2,w0,w1,w3,w5],[w8,w19,w2,w0,w1,w3,w5],[w8,w134,w2,w0,w1,w3,w5],[w8,w60,w2,w0,w1,w3,w5],[w8,w2,w47,w0,w1,w3,w5],[w8,w2,w0,w90,w1,w3,w5],[w8,w2,w0,w340,w1,w3,w5],[w8,w2,w0,w96,w1,w3,w5],[w8,w2,w0,w1,w97,w3,w5],[w8,w2,w0,w1,w16,w4,w3,w5],[w8,w2,w0,w1,w16,w3,w5],[w8,w2,w0,w1,w74,w3,w5],[w8,w2,w0,w1,w4,w6,w5],[w8,w2,w0,w1,w3,w204,w5],[w8,w2,w0,w1,w3,w5,w98],[w8,w2,w0,w1,w3,w5,w30],[w8,w2,w0,w1,w3,w5,w70],[w8,w2,w0,w1,w6,w5],[w20,w7,w2,w0,w1,w4,w3],[w20,w7,w2,w0,w1,w4,w3,w5],[w20,w11,w2,w0,w1,w4,w3],[w20,w43,w2,w0,w1,w4,w3],[w20,w12,w2,w0,w1,w4,w3],[w20,w24,w2,w0,w1,w4,w3],[w20,w19,w2,w0,w1,w4,w3],[w20,w318,w2,w0,w1,w4,w3],[w20,w2,w196,w0,w1,w4,w3],[w20,w2,w0,w90,w1,w4,w3],[w20,w2,w0,w498,w1,w4,w3],[w20,w2,w0,w1,w241,w4,w3],[w20,w2,w0,w1,w16,w4,w3],[w20,w2,w0,w1,w16,w4,w3,w5],[w20,w2,w0,w1,w4,w3,w30],[w20,w2,w0,w1,w4,w3,w70],[w20,w2,w0,w1,w4,w9],[w86,w2,w0,w1,w4,w3,w5],[w401,w2,w0,w1,w4,w3,w5],[w179,w2,w0,w1,w16,w4,w3,w5],[w179,w2,w0,w1,w4,w3,w5],[w275,w2,w0,w1,w16,w4,w3,w5],[w113,w7,w2,w0,w1,w4,w3,w5],[w113,w2,w0,w1,w4,w3,w5],[w277,w7,w2,w0,w1,w4,w3,w5],[w7,w11,w2,w0,w1,w4,w3,w5],[w7,w31,w2,w0,w1,w4,w3,w5],[w7,w31,w2,w0,w4,w3,w5],[w7,w43,w2,w0,w4,w3,w5],[w7,w12,w2,w0,w1,w4,w3,w5],[w7,w39,w2,w0,w1,w4,w3,w5],[w7,w19,w2,w0,w1,w4,w3,w5],[w7,w60,w2,w0,w1,w4,w3,w5],[w7,w2,w0,w96,w4,w3,w5],[w7,w2,w0,w1,w102,w4,w3,w5],[w7,w2,w0,w1,w346,w4,w3,w5],[w7,w2,w0,w1,w16,w4,w3,w5],[w7,w2,w0,w1,w74,w4,w3,w5],[w7,w2,w0,w1,w4,w3,w41,w5],[w7,w2,w0,w1,w4,w3,w10,w5],[w7,w2,w0,w1,w4,w3,w6,w5],[w7,w2,w0,w1,w4,w3,w5,w254],[w7,w2,w0,w1,w4,w3,w5,w30],[w7,w2,w0,w1,w4,w3,w5,w70],[w7,w2,w0,w1,w4,w3,w5,w9],[w7,w2,w0,w1,w4,w3,w9],[w7,w2,w0,w1,w3,w45,w5],[w7,w2,w0,w16,w4,w3,w5],[w7,w2,w0,w4,w3,w6,w5],[w220,w2,w0,w1,w4,w3,w5],[w154,w2,w0,w1,w4,w3,w5],[w11,w12,w2,w0,w1,w3,w5],[w11,w68,w2,w0,w1,w4,w3,w5],[w11,w2,w77,w0,w1,w4,w3,w5],[w11,w2,w0,w1,w51,w4,w3],[w11,w2,w0,w1,w16,w4,w3,w5],[w11,w2,w0,w1,w4,w3,w75,w5],[w11,w2,w0,w1,w4,w3,w10,w5],[w11,w2,w0,w1,w4,w3,w6,w5],[w11,w2,w0,w1,w4,w3,w79],[w11,w2,w0,w1,w4,w3,w9],[w184,w2,w0,w1,w3,w5],[w58,w2,w0,w1,w4,w3,w10,w5],[w58,w2,w0,w1,w4,w3,w5],[w31,w24,w2,w0,w4,w3,w5],[w31,w2,w0,w1,w16,w4,w3,w5],[w31,w2,w0,w1,w4,w3,w10,w5],[w31,w2,w0,w1,w4,w3,w6,w5],[w31,w2,w0,w1,w4,w3,w30],[w31,w2,w0,w1,w4,w3,w9],[w55,w2,w0,w1,w4,w3,w5],[w55,w2,w0,w4,w3,w5],[w50,w2,w0,w1,w4,w3,w5],[w50,w2,w0,w1,w4,w3,w9],[w43,w12,w2,w0,w1,w4,w3,w5],[w43,w19,w2,w0,w1,w4,w3,w5],[w43,w2,w0,w1,w4,w3,w10,w5],[w43,w2,w0,w1,w4,w3,w9],[w43,w2,w0,w1,w3,w45,w5],[w294,w19,w2,w0,w1,w4,w3,w5],[w12,w24,w2,w0,w1,w4,w3,w5],[w12,w128,w2,w0,w1,w4,w3,w5],[w12,w19,w2,w0,w1,w3,w5],[w12,w2,w0,w1,w48,w4,w3,w5],[w12,w2,w0,w1,w16,w4,w3,w5],[w12,w2,w0,w1,w74,w3,w5],[w12,w2,w0,w1,w4,w3,w42,w5],[w12,w2,w0,w1,w4,w3,w10,w5],[w12,w2,w0,w1,w4,w3,w6,w5],[w12,w2,w0,w1,w4,w3,w9],[w26,w2,w0,w1,w4,w3,w6,w5],[w26,w2,w0,w1,w4,w3,w5],[w39,w2,w0,w1,w16,w4,w3,w5],[w39,w2,w0,w1,w4,w3,w10,w5],[w39,w2,w0,w1,w4,w3,w6,w5],[w39,w2,w0,w1,w4,w3,w70],[w39,w2,w0,w1,w4,w3,w9],[w302,w2,w0,w1,w4,w3,w5],[w95,w2,w0,w1,w4,w3,w5],[w95,w2,w0,w1,w4,w3,w9],[w56,w19,w2,w0,w1,w4,w3],[w56,w2,w0,w1,w4,w3],[w83,w2,w0,w1,w4,w3,w5],[w83,w2,w0,w1,w3,w5],[w188,w2,w0,w1,w4,w3],[w24,w19,w2,w0,w1,w4,w3,w5],[w24,w2,w0,w1,w4,w3,w10,w5],[w24,w2,w0,w1,w4,w3,w9],[w24,w2,w0,w1,w3,w45,w5],[w24,w2,w0,w16,w4,w3,w5],[w24,w2,w0,w4,w3,w6,w5],[w309,w2,w0,w1,w4,w3,w5],[w68,w2,w0,w1,w4,w3,w5],[w19,w2,w0,w1,w73,w4,w3,w5],[w19,w2,w0,w1,w16,w4,w3,w5],[w19,w2,w0,w1,w4,w3,w32,w5],[w19,w2,w0,w1,w4,w3,w10,w5],[w19,w2,w0,w1,w4,w3,w6,w5],[w19,w2,w0,w1,w4,w3,w80],[w19,w2,w0,w1,w4,w3,w9],[w76,w2,w0,w1,w3,w5],[w318,w2,w0,w1,w4,w3,w5],[w134,w2,w0,w1,w4,w3,w5],[w158,w2,w0,w1,w4,w3,w5],[w17,w2,w0,w1,w4,w3,w6,w5],[w17,w2,w0,w1,w4,w3,w5],[w60,w2,w0,w1,w16,w4,w3,w5],[w60,w2,w0,w1,w4,w3,w10,w5],[w60,w2,w0,w1,w4,w3,w6,w5],[w60,w2,w0,w1,w4,w3,w30],[w60,w2,w0,w1,w4,w3,w9],[w231,w2,w0,w1,w4,w3,w5],[w323,w2,w0,w1,w4,w3,w5],[w159,w2,w0,w1,w4,w3,w5],[w159,w2,w0,w1,w4,w3,w9],[w2,w233,w0,w1,w4,w3,w5],[w2,w326,w0,w1,w4,w3,w5],[w2,w47,w0,w1,w4,w3,w5],[w2,w196,w0,w1,w4,w3,w5],[w2,w235,w0,w1,w4,w3,w5],[w2,w77,w0,w1,w4,w3,w5],[w2,w236,w0,w1,w4,w3,w5],[w2,w0,w90,w1,w4,w3,w10,w5],[w2,w0,w90,w1,w4,w3,w9],[w2,w0,w238,w1,w4,w3,w10,w5],[w2,w0,w96,w1,w4,w3,w10,w5],[w2,w0,w96,w1,w4,w3,w9],[w2,w0,w162,w4,w3,w5],[w2,w0,w240,w1,w4,w3,w9],[w2,w0,w1,w138,w4,w3,w5],[w2,w0,w1,w44,w4,w3,w5],[w2,w0,w1,w97,w4,w3,w5],[w2,w0,w1,w241,w4,w3,w5],[w2,w0,w1,w51,w4,w3],[w2,w0,w1,w102,w4,w3,w5],[w2,w0,w1,w48,w4,w3,w5],[w2,w0,w1,w103,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 774) (nx := stop_x_7) (decHints stop_P 21158 [0xb11b191f1b14b1b1,0x1fa112d1a42df11,0xd52df11352dfdb11,0x1b91b0d2e1b1e1,0xb54f11b000e11bdb,0x13d1b1b0e11b11b1,0x2df0e29a2df3e21e,0xf0e28b0e28c0e28a,0x220b1221c0e23b2d,0xe2db2292e2db2e20,0x1df2c62c2b03e202,0x1e01e1664f62b6c3,0x1e1c31df0e2b2c2b,0xe00e143f111e02b0,0x71b84b8812e074f2,0x857f8844889b1b84,0x8343dfbb8850fbb8,0x88ac1b881b898585,0x881851bb000e891b,0x81b881b1bf3f7800,0x101e58950e81b1b,0x1b14b1b10104b1b1,0xa112d117f11b11b1,0x2df0e1e8fdb1101f,0xd2e1b1e1fb0e1d5,0xe00e11bdb001b71b,0x1e11b11b1b4b11b0,0xfa00201e13d1b11b,0xb007bf21e02e2d,0xb2df0e08b0e08c0e,0xe010e010e01c0e04,0xedb3dbdb33dbdb30,0x33641df332c34e01,0x3053f2e01e19c39c,0x1e1641df2c32c2c,0x16e00e145f111e,0xe070e06c0e04b001,0xb2e070e0103df0,0xe10e010e0a03df2e,0xdf332c34e08e14b2,0x31e11e0736b33841,0x1e11e0841df7372c,0x4b080011e01e11e0,0xb41b1b4b84b04044,0x441b857f81b441b1,0x44f1b1b50fbb1b1b,0xe1b91b51b35243df,0xf001b91b90e1bac2,0x1b0e01b4b11b3100,0xd70e1b4c1e1b4b4b,0x1e3993391b71e1b5,0x2e04b005d3df4b00,0x3e00b4e0ac3df007,0xb2e07e4b3e0bc3df,0xdf1b14b4b55f4b14,0xb61b6741df1b6611,0x11df1b11b611e061,0xb311e0741df71b76,0x3f1e01793f11e011,0x60e7488449947705,0xb5f64df69941fbb9,0xb71b4c96b9966596,0x1b9976676b6b0e71,0x6b1b1bac6b91b0e9,0x4b004b10d6b16b00,0x6b13131316b99c6b,0x74df61171fa116b1,0x1b11331191f32e1e,0x31b3931b5c3162e1,0x311376b3186fac3,0x4b160e01e11b106b,0x31fa114184419471,0xb4df0e1f74dfdb11,0xda4df81010fb0e17,0x4c9114a4df5b1010,0x116b1b6b1b186f33,0xe91b19932c93193f,0xdb2e1711ac4c91b0,0x1911710db0db45f1,0x462df3b10101000e,0x11b13b198f1b1010,0x5e1db1a12d11b12c,0xdcb0dcb0d449b9b4,0x10011bc2b002b440,0x15b2d2c11bc10d2c,0xa02011db1e12d0e,0xdf0e0aa2df0e020e,0xb008b0e08c0e06a2,0xfb11e00d2df11e00,0x5e2bdb2bdb2b0e0,0x2b2bed0e2c2bdb5e,0x2c2b1e01e12b7b7b,0x11e02b01e11c0e2b,0x13e01c2e00e11c1,0x2df0e0df2df0e010,0xe04b0070e070e0cf,0xe1442e143e10e018,0x2e77d1e76e014b1,0xe01e11e03e71e11e,0x2c13161011e01e11,0xb4df0e161a16b131,0xa4df61010fb0e18,0xbcbc11794df31010,0xc4bc41d2c0e1bc11,0xb411d15b9bbc9b4b,0x2b02b0e11d11cb4c,0x4491000e1bc1db10,0xbb64b77488449947,0xcb796b98859cb569,0xccb970e9799660e7,0xb1cb006b88cb0e9a,0xb6b65f78008717bc,0x20b3b1212cb9bb97,0x2c11b13b10b1b121,0x5e1db12d182f11b1,0x22ab75dab776c6c7,0xeab100116200db0,0xbabd81df2c1161db,0xa1e182f1abdb10cd,0xe20b5e24b2e20e1,0xb0e20b0e20b0e20b,0x11e20b11e20b0e20,0xdb2272e2db2e2022,0xf8c62c2b04e202e2,0x1e1675f62b6141d,0x1141df0e2b2c2b1e,0xe104f111e00b01e,0x5d0b28212e00b2e0,0xb95d1b0b80b2920b,0x7449873f89449941,0xac94c0e799595d57,0x200cb022cb669799,0x4c94b004b15db6f1,0x1e977995d14f7667,0xb9775f5d73f2e95d,0xe20b3e241e25d97b,0x202e20b2247e20b2,0x5f2202274e296f2e,0x696764c969707e2a,0x790e7971e06ab6eb,0x3e097971e00b0979,0xb4e24b1e20b3e00b,0x2e202202e20bbe20,0x7e2b5f2e2a6f227,0x41df8c6811df2b4b,0x6ab6eb614f62b60,0x1df0e2b811df2b3e,0x1e00b0eb2b8c2b04,0xe00b2e0eb2b85f2b,0x62488446941e60b2,0x660b60b2820b80b2,0x993e670e696566b5,0x960e976ac6966967,0x1ab6120060226996,0x16b971e66b4b004b,0x616b16b1316b1616,0xb612120b612121e1,0xdf2c0e16111e6110,0xac66c669676b6c81,0x15d667195f66b16b,0x1a1106020262116b,0x945d15d11000e161,0x90e1fb1171418441,0xb5b12120b812121,0x95fdb85f5d94c911,0x77992c9965d6f7f1,0x9919ac4c970e9719,0x204f12b1191e1711,0x1711a1102cb20cb0,0x1614b1bb0e01e191,0x1fa116b16b131313,0x14b32e1d74df6117,0x9335c361e1311331,0x11396b3108fac1e3,0x6f16001e13106b03,0x141844194cb1cb1c,0xb7114414fb11cb1a,0xb12f1dfcb94c9114,0x710e92c995bcbcb5,0xe170e19accb970e9,0xb05b1f1df1db1181,0x8001e191171bb10c,0xd1b1b41b1b0f1df1,0x1b8b0e1b13f0e1b9,0x1b2bf31babaa1b3b,0xb48f83e1b5551f11,0xbd6f1bbb1bc5f2d1,0x1bcb1bd5f1bb4f31,0x81e33d1b51b1b51b,0x9b1b84733df1b818,0x8bb8bb867f884488,0xb0df1b881b878985,0xbb8bb0e860f1b88c,0xcb8cb8fc58e5f588,0x50e851b81b881b1b,0x89b9b845b81e58cb,0xdf58bbaa87c88448,0xdf60f71187c889b4,0x884f81b5a4f83031,0x8860f836f1df838f,0xf83d8860f81b560f,0x8f5bb551e858cb0d,0x5c4fcb585bb88bb1,0x489d84f1b8cb8cb5,0x1b9b89b9bcb0df1b,0xbb287c48f84460f,0xcb4b8fce5f52bb08,0x1b1b60f1b4bcb080,0xb1b2d881b1bcb0df,0xfc51bb4f3528f1bb,0x8860f1bcb1b94f1b,0x53d1bbb1bcb0df3d,0xb8bbcb1b3d1b51b3,0xcbb58cb8cb85858b,0xb5bb5dbbcb5fc3cf,0xba2df3e2fccb5fc7,0x52f8c1e22a2df0e2,0xdfad22a228b8b1e2,0xb1e2ac2df01e23d2,0xed2e268f228c2df0,0xf02df22ad221c6e2,0x6d31df8d6ad2b0e2,0x6db6ecaab6a6552b,0xcad31df2b55ad2b,0xb3f5aec2bdb2ba2b,0xaaddba52b52bada5,0xf24df8634df8addb,0xbb80ea44889b9b84,0x4df1880aaab4df58,0x21dfad7a4df7819a,0x5c02df34fbb8f6ff,0xfbb88ad80c688d4f,0xf88d88ad82b5dc30,0xbb550ea8a0e8f21d,0xbbb31f8aa282b3f5,0xcb8cb554afcb585c,0x34df0e2734df0e28,0xa22441e29b9b1e20,0xb4b1e2001e2ad2e2,0x2b6f21df8d6ad2b4,0xaab6a0e231f22688,0xdf2b88ad2b6db6cb,0xa2b0ca0e2ed22f21,0x8a21c1e2cb2bdb2b,0xf2e2ad2282b82ba5,0x8adcbaaddba0e231,0x9b784d24df8834df,0x1958bbaa80e14488,0xf5712df877d77801,0x877612df6b88512d,0x6c87887875788d3f,0x2df5bb55880e1818,0x7585bb70b80bbb41,0x1df1814b4b85578f,0x36602f6d667c660f,0xbb4df3b66aa6368b,0xe63b2e66b1167c66,0xd9b69b464641d1d1,0xbb12df61d64643b1,0x269673b3b63b2e63,0x8b1e252f8c1e2a2e,0x21c0e25b2df0e28b,0xb0e200e25d2dffd2,0x210f2e2022df3e20,0xdf2e2fd2e2122df2,0xb31df8d610f2b422,0xca3b6a6c12df62b6,0xdf0e2b10f2b6db6e,0xc2bdb2ba2b0cab31,0x2bfda2bd12dffdae,0xfddbafddbaec2bdb,0x68b36602f6d660ea,0x4df3b0e61d6644df,0xa6a2e66b1160aadb,0xf62b36121df10f0e,0xf66b121df68d6610,0xbf12df662b3b222d,0x3b6b671f6aa26263,0xe2a2266b66b3b3b6,0x4df0e2441e29b9b1,0x200e2fd2e240e274,0x21df8d610f2b4b0e,0x271f1e267af62b61,0x10f2b66b66ba3b6a,0x210f1e2121df0e2b,0x226b2bbc2ba2b0ca,0xda2b88ffda0e271f,0x5e2fd226b2bbc2bf,0xe1fd6bafdbca71f,0x4df68b36602f6d66,0xdf66a71fa661d684,0x36011eb4df3b6874,0x1df20f660e1610e6,0xdf336c66c6676768,0x3b6bbccb6673b622,0x3b3b63b660b60b66,0xc1b1bc6f1614b4b6,0xb1b3b2e1bfc1b1bf,0xb152dfab1ba01fa1,0x1852df11b1be4f31,0xb41b1b652df51f1b,0xb1bf22df2d1b41b1,0x1b2b1bd41df1b441,0x3d1b32e1b71b91b3,0x2df2e1b0ea0aa1e3,0x3bf31b3b1b2d1bc4,0x51f1b1952df11b1b,0xb1bab2e1baa552df,0x1b66221ba01fa1b2,0x1ba66a1e1bab1bdb,0xe2a2e233ab0d333d,0x6b2df0e28b0e28c0,0xe27d2dfcd221c0e2,0xc2df0b1e2bc2df01,0xf22cdbe2332df226,0x1df36e0f30e2532d,0x36363a36a6363653,0x33a531df2b32be0f,0xb232dfcdaec3db3a,0xddbaec2bdb2bcda2,0xe29b0e2a22cddbac,0xe240e2944df0e240,0xb4b4b1e2001e2cd2,0x61b6d11df1b6e0f1,0xa1b6a0e201f2261b,0xb1b2be0f1b61b61b,0x1ba1b3a1e2d11df2,0xba2bcda1e2ec1bdb,0x1f2e2cd22ec2bdb2,0x11cddbacddba0e20,0x8b0e1b0d0e1b0e10,0xd0d1b1b0d0d1b1b,0x1b162df31babaa1b,0xb1b71bcb2e1b113b,0xb1daf11b31bec0b0,0xb11b1b11b1b4b4b1,0x41bfc81b1e33d0e1,0x41b1b455181441b4,0xbb1b441b867f81b4,0x71b91b31b143df1b,0xb1b8b0e1b13f2e1b,0x1b2bf31b1abaa1b3,0x1e1b51f111bfb11b,0x1b1b52d0e1b291df,0x1e3a8f07f333d1b5,0xb1b173dfab3b221b,0xb9b4aa223b032dfa,0xab244ab8ab8ab449,0xb0b000b6622ab0e0,0x13f6dab1b1b3b3b1,0xb1ababaa8b1babab,0xfab10bf1abab1aba,0xda66a1eabd42df51,0x2daabab01f191dfa,0xeab01fabab9c9ca,0x3b991b993b4b4b1b,0x488449b9b4114b4b,0xc8f4b6b6bec00ec,0xb3b3b1b4b4b51f0e,0x51f6d13f6d51f1b1,0x21f1abaaab118b1b,0x441dfd3f2d2d151f,0x42df16b6b1a8fb8f,0x9c9c441dfd3f51f1,0xf51f21f21f12d12d,0x3b7c3b3b51f21f82,0xb642d3b449b3b43b,0x1b0e3b93b70e66b3,0xb8b1b3b3b13f6d3b,0xb13b3b1abaa3b1b1,0xd1b3b1b3b3b0d113,0xa1e3b2d2d3b663b2,0x8f3b2b3b8c3b2b2e,0xb662001b0221b3b2,0x13f6d3b1baa0b000,0xbe42df3b8b1b3b3b,0x13b13b3b11b1b2d3,0xa1ba1b10f0e3b0d1,0xdf10f3b0da66a01f,0x3b3bab01f1b1b091,0x6c3b72e13b3b0dab,0xb0e60063bcb3b73b,0x1b114b001b04b4b1,0xb8b1b3b3b13f6d3b,0x1fa3b3b2d3bd8f3,0x13b3b1842dfab3ba,0x16613bab3b3b1b1b,0x1b391df20f11b11b,0xbabab3b3b51f0d1b,0xb1bfb1b1b441b3b3,0x41b1b41b1b441fc1,0x441b1b0f3df2d1b4,0xb91b31b2b1b40f1b,0xb13f0e1b8b1e1b71,0x1ba01fa1b1b3b1b1,0x1be4f31b1642dfab,0x1b11bf11b1bfb11b,0x1b2d0e1b742df51f,0xe3b8f2d333d1b32e,0xa22100a001b221b1,0xe01b22b1bab2e1ba,0xbaa0b000b66221b0,0x3b1b2d1b052df2e1,0x1bfb11b1b3bf31b1,0xdf51f1b1c52df11b,0xba66a1baa2e1b542,0xb33ab0d333d1bab1,0xb2e1001001b4b4b1,0x1bec001b71bcb2e1,0x114b4b1b0e01b4b3,0xabaa1b0d1b0d2e1b,0xfb11b1b162df31b1,0x11b1b10d0e1b3b1b,0x4aa1e33d1b1b111b,0x4dfbb3b221b49b9b,0xab4223ba3fbb1b04,0x66200244abbbabbb,0x1b3b1babab0b000b,0x2dab1b6d1ba66a3b,0xbab1ababaa5b5b2d,0xcabaa2d51f11ab1a,0x9b3b43b3b1eab9c9,0xd1b3b441b7c3b3b4,0xb70e3bab3b2bc5f2,0xb1b3b1b3b10e3b93,0xd2d3b1b6d1b1e3b1,0x3b1b1b591df2d3d3,0xd113b13b3b1abaa,0x1e3b0d0d3b3babab,0x2d3b441b49b9b411,0xe43bf5f2d1ba44df,0x6b6b2b002b4cbcb0,0xb3b1ba7f2d4b004b,0x1b16b6b107f2d3b1,0x115b5b2d2d6d1b6d,0xeafab2da01fa2dab,0x12d2d262df61f2d1,0xd112d9c9c51f2dfb,0x61f51f82f61f61f2,0xd1b3b7c3b7c5551f,0xe3b48f81bf22df2,0xb44df0e3bbb3bab4,0x3b0e1b0e3b0d3bcb,0xf3d3d7c53b3b53b1,0xd1b3b8b3b1b76f76,0x3babab1b1b13f3b6,0xb3b13baaab0d0d3b,0xb3b4552e3b110d13,0x3b6b0f3b3b488449,0xf7c1e3b93b70e6bb,0x650e3b1b2d1b341d,0xb8b3b1b341df7c56,0xab1b1b13f3b6d1b3,0x3b110d13b3b13baa,0x3b2b3b8d3b2baa2e,0xa1ba221b0aa3bd6f,0x10e3bdb3bec6601f,0x10fa66a1b1b3b1ba,0xb1b3b1b6d1bbe0df,0xb01f3b2d452df3b1,0xd113b13b3b11b1ba,0x7113b3b0dab3b3b0,0xb221b7cbcb776c6c,0xe0db0e23b001b003,0xbab4b004b6622ab0,0x661abdb3b1b3b1ba,0xb0edb1be81df25f1,0xbdbab0c0cab8bdb1,0x1dbdb0e151fdbabd,0x11dbdba11adbdbaa,0xab3bcb3b73b6c3b7,0xb4b1b0110e3b0b0b,0xb3b13b3b54f11b14,0xf20f1b1b3b1b0e13,0x1b1b3b1b6d1b491d,0x51f0d3b2d752df3b,0xaf3bab01f3ba0e3b,0x1b0e3b13b1ababac,0x5f3b93bac3b9111b,0xf11b13b3b00db3bd,0x13b3b4b13b1001da,0xf2c3b111b11b113b,0x8f12c111b11bf81d,0xbdb0e1242df112dc,0xb73b6c3b77e1a11d,0xb11b1660063b94f3,0x3b3b20f13b100104,0xdf2c13b0e11b1161,0x12c118b11b11b881,0x1faf12d142df113f,0xb0e1442df1342df1,0x449b9b47e1a11dbd,0xdb00db440d80d80d,0x11b4b10d0e00e1bc,0x10d2c713b0010017,0xf2c3b111b0d0e1bc,0x3f12c118b11bb81d,0xb1db0e151f0e12d1,0xe1bfbfb1b5e1a11d,0x63bb4f1bb44df3b2,0x3b1b0fbfb3b61b3b,0xed0df1b68b1b3b1b,0x61bfbfb3e61b61b6,0xdf8b1b8b8b1b61b,0xf3668b1b61b8b6ed,0xb6b68b1b8b1bed0d,0xe66bbcbc6b366366,0x2df3e263636b66b2,0x28c0e2f92df0e2ca,0xd2df22f22a228b0e,0x2246e20b0e200e29,0xd61c2b1e2cc3e21c,0xcaab6a63c62b6ed8,0xa1c0e2b1c2b6db6e,0x5baec2bdb2ba2b5b,0xaec2bdb2b1ca2b1c,0x3df4422fdba22fdb,0xe4fcae4933df4402,0x53c52e49b3e470f2,0xb1e4759510e5153c,0x3935335f8f33c349,0x975fc3cfc3c59e47,0x2b5224fc75fc9579,0x662b22542b47b3df,0xe02b2aa1e2bd93df,0xa0b000bfd2b222b0,0xb0e42b2b9b2b2b4a,0xd12b2b442b54bf52,0x2bdc2b2b711712bf,0x80dfa46fa2bf8f2b,0xe2b10f2b2ba80dfa,0x46f2b2bfda2b2ba3,0x4514df2b5224fdfd,0x2b1b1b661b22542b,0xbcd2b2002aa1b2b,0x455442b2b4aa0b00,0x1912b712bcd12b2b,0x6f332bdc2b2b772b,0x38a0df8a0df2baa4,0xcda2b2ba2b3e0f2b,0x5443bcdcd2b46f2b,0xbb56155488449b54,0x3b0e50e3b5957885,0xf57c557c57c0e565,0xab5ab886bf551e0d,0x7b57b7c5809f5855,0x7c1543b45fb3b2e5,0x57c545459b7c9b54,0xf5250ab052ab45fc,0x4b507b054b7b7c09,0xd3b1e0df7c3b7c7c,0xbab3b6bf55f62df2,0x53b072df3b53bab3,0x557c7c3b0d3b7b7c,0x5ab3c3cab1e0df7c,0x5ab7b0d0d7b57c7c,0x7b7c55172df0e53c,0xab57cab7cab557b5,0x7c7b57c7b57bab3c,0xbdb1e2db0e2db3e2,0xe2db0e28b8b1e2d,0xe2db220b220022db,0x8d625f2b1e20220a,0xdb6167b62b6631df,0xe2b25f2b0b000b1,0xb0b12b0c1631df,0x12b372dfdb10b2b0,0xdb010b0b0db00bdb,0xa23c2a3ca2820b10,0x9b9b41b7af3c1ba8,0xb7997bbbb5548844,0xb8b3c0e8c3c8b2b2,0x23c005003c225668,0x60f0b000b13c3c12,0xf33c32b662bab0df,0x3c5c33c33c3c872d,0xcbb3cf4f3cbb53c5,0x7b5bb50f3cbb59c9,0xa3c253c3c7b75f3c,0xc33c12df3c3a523c,0xc50f3c3c553c35c3,0x51c1c37b64f3c7bf,0x8c552f8cab0df38b,0x157c29f58b8b60f3,0x507b0b515fc5fc5,0x3ab0df3360f30b7b,0x351c19f1c29f51c3,0xc5560f37b3abf353,0x7b35c35335ab0df5,0xfc5fc505ffcbbf55,0xb5672df57b59bf7b,0xf4e242e2fc7b5fc7,0x2247e29b2e2763d,0xdf0e2ea2df3e2022,0x8b1e252f8c1e2c92,0x23d2dfad1e20228b,0xb1e2cc2df01e211e,0x931df8c6ad2b5cf0,0xb000baab6a6552b6,0xca931df2b55ad2b0,0x5cbf5a0b000ba2b0,0xb0ad00b0b000bada,0xb0b20ba0b20bad0,0xdbecdbecdbecdbec,0xf000b0b0e0db55ec,0xf0e0bfa2df1e0b74,0xb1e0b52f8c1e0b3c,0xb0b21f0b110e08b8,0x1f9cd3f2c0e0b110,0xf55dbf1c2ca31dff,0xb121f9c19c672d,0xc55d3f2c0b0b0ebf,0xb12c2c1a31df1,0xb0b21f15fbf510b,0x20b1021f0101c0e0,0xb41e644a262a6a24,0x6966b0e6462b4462,0xb68b8b668c2b1e67,0xb612260060062262,0xb000ba1664c2dfa,0xb2b62b2b1e62b2e6,0xab662b2b62b2b662,0xabab9c69c63b632f,0x2b62b2e6a626a626,0x9c6cc32fab2b62b6,0xc1c2b8b67c1c69c6,0xb8b8b1c2b8c652f8,0xdfb0f1c3b161c1c2,0xb6fb11c3b1c64d2,0x1c61c2b0b9c0609c,0xc19f1c1c61c2b6ed,0xc2b69c69c63b63b1,0xb3b2b5b3b1c0e2b1,0xb2b1c5b3b9c2b1c2,0xf0d3b9c2b1c2b1c3,0xe2fb2e2b0f9c3bb0,0xdf22f0f2e2c93df9,0x20220b2e202e22a3,0xe28b8b1e252f8c1e,0xdffd1e21c0e26cf0,0xb0e200e211e25d2,0xc831df8c8c610f2b,0xa3b6a6872df62b68,0xb10f2b0b0b000b0b,0xba2b0ca831df0e2,0xda2bc82dffda0b00,0xd0b0fd00b0b000bf,0xb9d3df0ba0b20bf,0x6db2e60b0bbaf0b2,0xdf00b0e0db6db6db,0xc1e0b0e00b0b0f82,0xe0b8b8b1e0b52f8,0xf0b111c0e0bab2df,0xf2c0e0b110b0b20,0xb6d0f6e31dff1f62,0x3f0e00b0b13b6167,0xdff1f2c7b20f2c05,0xf000b0b12c2c1e31,0xf17b192df7b10b20,0xf010b0b01cf00b20,0x2b2a2ba2420b1020,0x41b2bee3df1b44a2,0xc2b3342b2b442b2b,0xb8b8b2b3c2b7997c,0x2b223668b8c0e2,0xc2df9d2b1222b003,0x2b0e02b0ba12b2b5,0xf362b2b6dc2b0b0b,0xd3e2b32b30e2b340,0xf9d2b39c0e2b69f9,0xd40f2b40f2b32b40,0xb9f3df1ca2b239d9,0x32b2cf3a38af1c22,0xc40f9d1e2b32b2b3,0xfc1c3d0f2b80f2bc,0xf8c1c38c38b8b1c3,0x1c3131c1c2b8b352,0xfb11c31c36d2df9d,0xc1c03b9f01c1c0b3,0x3ed331c3592df0b1,0xe31c2b1c31c59f1c,0x2b32b1c3d0f380f2,0xd1c5b35c35c2e31c,0xc1c2b1c31c2b79f9,0x9d39d9d3dbf1c2b1,0x2404df5e2fb2e29d,0x28c0e202e20220be,0x21c0e299f0e28b0e,0x1e211e27d2dfcd1e,0xe0f349f0b1e29cf0,0xa36a63636231df36,0xf2b32be0f30b000b,0xda0b000ba33a231d,0xb0b000bcda2b06fc,0xaa220eacd0b0cd00,0xea2a2a2a2022df22,0xc0ea0e2adb2aa21,0x1c0eaa9f0ea8b0ea,0xa0a0a0ba1a00ea1a,0x3636bb0df360c30b,0xc30c0c363633ea6,0xaa0c30c31eabb0df,0xb3ea1edb0eae92df,0xcdb30b0b20ba0b20,0xdbecdbec3ecdb33e,0xe0b0e00b000b0e0,0xc2df0e0b8b0e0b8c,0x91f0b0b111c0e0b0,0xbfb10b10b0b8d2df,0x33431df3372f30e0,0x3a2df013319c37b,0xf5c37b72f30b0b0e,0xb10b000b1331431d,0xb000b91f17b89f7,0x332df220b1091f01,0x2aa2aa2a0c22ea22,0xe2aa2adb21ea68f,0x2cf6990df0c60c0c,0xbaa6db6db3ea63c6,0x1c0ea52f0c1ea8b8,0xea0a10ea082df0ea,0x2e0c0ba0a0a0ba10,0xdfaa1e0c1ea990df,0x6e23ea1edb0eada2,0x203e21c5e2fb2e24,0xf0e26ed8c61c2b1e,0xc62b22282df2bb2d,0xe20b000baab6a63,0xc0e2b1c2b228b28c,0x220b000ba2b5ba1,0xb11e29d2df22f1e2,0xb1c5ba0b0e200e2f,0xf00e0b000b0b1ca2,0x2a42a2a222f0b022,0xea1c22aa220ea4a,0xea2bed0e0c2ba2a2,0x2baa182dfadb2df0,0xea1edb1ea2b3c3c,0xc0e2b0c2baa8ba0c,0xa0e20c2b0c2b1ea1,0xbafb1aa0a90f0ea1,0xf0baa0afc2df0aa0,0xea0b2dfa1caaa82d,0xdb2b3eadb2bdb2b1,0xba0b20b1e2bdb2b,0xb0b5af0b20bc44df,0x1b2df00b0e01e2b0,0xbed1c9c1c2b0b0b0,0xb39f0bfb2df0e0b2,0x2b9bf7b7b1c2b0b0,0xc1e0b000b161f9c1,0xe2b1c2b0b0b8b0b8,0xb000b0b12b5b11c0,0xf61f0b0b110e00b2,0xbfb10b10b0bbd2d,0x1c01c12b1c5b10e,0x20b1061f010b0b0e,0xa0c2aa2a122df2aa,0xadb2aa25ea221c22,0x52b2b9b0df0e0c2b,0x82df2eab92dfa2b5,0x2b550c2b1edb1eab,0xc2ea8ba8ba9b0df,0x20c2b0c2b1ea52fa,0xa1e2dfa7b2dfaa0e,0xea00aa1a52b52b1e,0xea0ba0a0a0bafb11,0x2624884469b41e63,0x96bb655a6a282a8a,0x8b3c3c5e62b0e676,0x63c3c68c68c668b6,0x5226bbbb53c5663c,0xb1ab6122500600,0x69c65641fab650b0,0x563c63c2e6abab7b,0x41faba625a5263c5,0xf7c67c1c7b69c67c,0x29f51c59f1c6ae0d,0x67b53b651c1c61c6,0xae0df1c557c1c69c,0x7c8b58c58b7c8b1c,0x51c7c552fae0df8c,0x5529ffc57b1c0d7b,0x51557b57b7c557cf,0x7b050b7b157c57c,0xb227c7b57c7b50b5,0x1e200e204e20de2d,0x2b6331df8c625f2b,0xdb61220200e267b6,0x1df0e2b25f2b1e01,0xc12202020200e233,0x200e21e00b012b0,0x2e0db12b8cfdb122,0x3e02201e2001e20b,0xa88f2b934dfa2b0b,0xabbaa42ba0e8ba8b,0xabb0a42bfbfba4a,0xdf1e8ba92b9a2b04,0x4fbbbb69f2b8bd80,0x31fa31fa06f2b2bf,0xbbbb0a2dfc82df2b,0xf5e8b5ddbdb5d27f,0x5e8ba8ba8b8bd80d,0x1fa1cbb1e8bd80df,0xbb2b0eacbfbb1ca3,0x31f0a2c2dfbbbb2b,0x8cf2b31f0ab3fbb0,0xb5d31fa04f2b31fa,0x2a422df2aa2bbdbb,0x2200223e0a2a2a2a,0xbd0f0cf31df1e0c0,0x2df0e0b1aa19c7b7,0xdb00e0b832df0b7c,0xa1f31df2e0c0b0b0,0xe0b8b0b0c0e0b1a,0xba1a2d2dfa10b00,0x1e0b1c0b9c2df0e,0xa011e0a0b110bdb0,0xaa2a532df1e20b10,0xaf02df2aa2aa2a92,0xc00b0e0220220e0,0x3c9c80f0c731df1e,0xdf0f82df2e01e19c,0xf2e0c292df2e05a2,0xc2e08b2e01e1731d,0xb2df00e1dd2df110,0xe0782df2e01c2e01,0xdb2e60e212e01012,0x20db5e0db6db6db6,0x1df2c62c2ca020e0,0xf01e16abf680f632,0xdf2e2c00b3e03a2d,0xb08b2e02c01e1321,0x1acf1152f08c2e08,0xb2df01c0ebf2e00e,0x2e00cf0882df2e02,0xe08bf012e0fb0101,0xe0db1e0db556edb0,0x21df1e2ca020e022,0xf2e01e11c551c2cd,0x392df2e07a2df01c,0x1e1d21df2c552c2c,0x2f08c2e08b08b2e0,0xb3e01c00e1c9f115,0xdf0e012e01013e00,0x2dfd12dfda2df232,0x2df7b2df1c1e8be9,0x1f1c0b2df1cb3f1e,0x2df90f1d2dfb3f03,0xb2d2df43fdd2df37,0xf79f1c8bd80df1e8,0x2df4cf1c05fbbf7c,0xacf89fe82df18fcd,0x80df5e8b192df45f,0xfb1e8bd80df2e8bd,0xd2dffbf1cc9f1c0e,0x412df1f1df0e2dfa,0xe2df3154b71cb4b5,0x760f371c0df73377,0xb5d73c7770f5570f,0xc0df375773fc0af7,0x8b760f36c5f2f6c1,0xc0503ce9f57c37f5,0x15fc5fc515203df3,0xf57331c0df3360f3,0x35bcf33c37f9f737,0xc31c0df75560f353,0xfc0e575753355c33,0x4b5fc3cfc3c55fc5,0xb1814b74b1cb14b8,0x779b7741b7a33df1,0x7bb7470f87844744,0xe76c7cb0e755975d,0x1cb7b1ec00cb7cb1,0xb4b700500cb4b4b5,0xe73ccf377cb77d74,0x57570f0e7cb73730,0xb575d3c77b7b70f7,0xdf10b4b0b750af77,0x4b0b4b0b273df363,0xb0b00b0ce0b10b,0x9f5ff2dfabe9f50e,0xf0df7d75bf2dfabd,0x8b7ad76c5f2f6c1,0xaad5ad51a0b70b0e,0x5771f0df7dabad71,0xabadcf0b00b00b75,0xb1f0df755ad7aab,0x70ba70ca7d0b00b0,0xb0b00ba55a00b0e0,0x13b4b7174b3b0ad0,0x7c73b901fe73b3b7,0x78b1e73bf2f1e73b,0xef2df703b0773b0e,0x7713b73bb0f3b13b,0xf9f773b773b7d73b,0x3b7e72e3b6b3b6b7,0xb3b3b773b1e73b77,0xb4b0b3bb0fabb0f6,0xb00de0b10b4b0b10,0xf0dff1f73b3e00b0,0x710f0c6c3bf2f6c0,0xb303df5f2df73b8b,0xb47f0b73f2dfd9f3,0xf0c1afd3bfd3b1a0,0xf0f0dff1ff1f3b10,0xb3bbcf3becf3bf1,0xca3b3ba00b0e047f,0xf0dff1f0cf1f10f0,0xc0ca0b0b0010f0b0,0xfdadcf0b00b00ba0,0x4b30fd0b0b00bafd,0x134b74b7af3df717,0xc739ae730e733773,0x73f2f773738b773f,0x2df77030b00e731e,0x3df9d73138f2df7f,0x37d3373fb17373b0,0x336f30e7379f2df7,0x37373773772e3ecf,0xe9d33779d731e71e,0xdf104df10b4b0b31,0xb10b4b0b4b0b614,0x3733e00b0b00b0ce,0x603df6b73736c36c,0x1a0b47f0b76be9f3,0xf1f3e0f31acd3cd3,0x6b36b33f1fc41df3,0x3a33a47f0b0e00b0,0xbc41df5c35ce0f,0xcda0b000ba33a0b0,0x6e10cd0b0b00bacd,0xe16c2e14b01fe14b,0xe170e1803df0e172,0x16f2df0b11010b01,0x32c0df332c31102e,0x72c33e11e0b736b3,0xb1e11e0b2c0df73,0xb7e14b5e14b9e11e,0xb2c714b2e14b2e14,0x2df3b73b0c0df6c3,0xe18b75e11e0b3b7e,0x1af2df71e1f2f6c1,0xb0e1ce2dfbe2df1e,0x72c71e102e101010,0xb1e11e0b0c0df0e,0xb10b4b8e0b7e11e,0xe00b002e0b10b4b,0xdf7503df1e77d1e7,0xbaba0b000b3e7ee2,0x7a0b0b0070bbe7aa,0x22f71a0b70b0e0a7,0x77a70b0e00b01a77,0x42e1022f0b0b00ba,0x14b1e14b6e1442e1,0x703df0e177d1e71e,0xb0e70d7711de2df1,0xb3e71e17176e11e0,0xb10100e14b3e11e0,0x4bde11e0b1102e10,0x4df4e14b5e14b6e1,0x17750d5777d1e7d4,0x55771e11e0b72e17,0xbf2f172e18b17177,0x4e11e0b14b2e11e0,0x3b77e102e101010b,0xd570d770d776b3b,0x71cb4b5154b70d75,0xb7c77c16f7b6b76b,0x9f2df73bfe0df7d3,0x3b6b773b73b37f57,0x7557c753b3b53b6b,0x756c58b7c77fe0df,0x76b7f2ffe0df6c7d,0x75737ffc5577d5ab,0x506b05403df6b2e5,0x6b5157c57c515d9f,0xb7746b66757cab7c,0x4b44780d870e4779,0x61cb14b84b1814b7,0x7cb776b7559767bb,0x76ccb5e73b6b3b1e,0xb1cb006b5757cb2e,0xcb0054b4b717bc,0x576b6b77b6b4b4b5,0x4b2e14b17516f77b,0x3b2c7017e014b7e1,0xbccf3b73b421df6c,0xe72c704b01e11e03,0xb0701e11e0421df0,0x1e11e0f2f06c2e08,0xf2df2e0003df070,0xe017e011e01f2df0,0xe040e145e14b2e12,0x1e0755777d1e7017,0x77550e72e0701e1,0xf072e08b0701e11e,0x12e04b01e11e0f2,0x14b14b14b12e017e,0xb4bd44df14b114b1,0x1df0e8b704b2e014,0xb75e070af16f77b2,0xb102fe0b21df0e78,0x19b0e140e14b0e1f,0x2e020416af0e1414,0x3b2c94e04b011e02,0x13df3b93b521dfac,0xe1413df111e03b1,0xf0e92c91e0313df0,0x5e02c01e11e0521d,0xf13e0213df2e01e1,0x40e170e1711ce08b,0x414b0e1414170e1,0x74e04b011e022e02,0x1e11e0755777d1e,0x1e11e077550e72e,0xe015e0700e17115e,0x89b9b84dd4df681c,0x8680889d4df88448,0xdf788074df988585,0x82b0e860e80e6e64,0x82e0df88d885d0df,0xcb858541f688220e,0xb1e232f221e58cb8,0x3e250f22441e29b9,0xe2001e210e2484df,0xf8d65d0df2b4b4b1,0xb651e26882b62e0d,0x85d0df2b66b6cb53,0x2b8d51e22e0df2b8,0x85851e2cb2bbc2b5,0xc54e241f2282b82b,0x4968d9fcb5813dfb,0x8bd4df8844889b78,0xf54df68841f68808,0xe860e80e6785858,0xb670f886c8788787,0x7884b4b8858580b0,0x33df1b80881e565f,0x77f8844889b1b845,0x8543df9885858bb8,0xdf1b881b8043df78,0xb0e87d0df1b88ce0,0x8cb85858228850fb,0xe81b1b86881b1bcb,0xf2255cbbb558cb50,0x22441e29b9b1e240,0x210e2584df3e241f,0xdf1b4b4b1e2001e,0x6881b6ce0df1b67d,0x61b51b650e250f22,0xdf2b887d0df1b61b,0xf1b51b351e2ce0,0x8ec2b85851e2cb1b,0x50f2e250f22ec82b,0x9fcb5b13df7b50e2,0x889b1b8491b8088e,0x8bb8bb8f43df8844,0x886c1b881b878585,0x5858bb0b0b0e871b,0xb1b4b4b88d13df78,0x8750e81b1b81b881,0x42280080082281e5,0xe082481e49b480e,0xf880b000ba85a228,0x3df1b88c53dfb33d,0x580e481e49b48453,0x3df788643df98858,0x123dfbb44849b4f3,0x55995584484482e4,0x4b4b80080084b4b8,0xb008481e49b480e4,0x4b4b80e084b1851b,0xe49b48491b889988,0x9b0e458589898481,0x48d0df44794480e4,0x484848484ee0df1e,0x3df885597554480e,0xf9b1e470f8080052,0xbbec88d0df48ee0d,0x223df985858ecbb8,0x8c33df99870f7080,0x870f4870f749970f,0x4570f8253df58989,0xee0df9b6b8d0df1e,0x5a8f6b56bbbbb6b4,0x4bb470f79323df97,0x3fbb57474549b49b,0xf9970f75672df9c7,0x470f75423df95773,0x9b2e44e3df4333df,0x3b1b31b61b6b60e4,0x9e4b80df4471b91b,0x9b1e470f5e4353df,0x61b61b61b61b1e64,0xb19f6923df6b69e4,0x73b823df93b76963,0x2b40f40f433dff9f,0xba0df0e8ca90df0e,0x1b0221b66f0f2b,0xb000ba28f7a3dfa2,0xf0e9ba90df4bbbb0,0xf51b1b4880e4ba0d,0xa0df799757af443d,0xba90dfdca90dfdcb,0xd5dbb1bbb1b2b662,0xf1b1ba90dfba0df5,0xbf8fc23df123df50,0xa23df872df50f6b6,0xe7979bcfb23df50f,0x16000e61e76c7cb0,0x1b04b4b1b1cb7b,0x44644779b774974b,0x7750fbb77470f868,0x1b1b577b5633df5d,0x1b71b5d5d76677d7,0xb70f2e7cb1b1b0e7,0x800422877b75d7b7,0xf0e1b8c2e1b22400,0x3a221b0e01b266f0,0x1b41b1b0b000ba1b,0xb441b877f81b441b,0xdf91b1b51b3550f1,0xe1b233df71b1b743,0xbb1b2b661b691df1,0x6b6b333d1b5d0e1b,0x44b4b83314f50f33,0xb6c2e1b44b400800,0xb31ec001b71b70e1,0xb4b4b1b0e01b4b11,0x3df81b441b1b41b1,0x55d1bbb1b441b8f4,0x5d1b72e1b71b51b3,0x41e3773370e1b71b,0xccb4d43df1e49b2e,0xbcb7bcbec9ccb6be,0xf0e49b1e47090977,0x7f6b7b1e6b0e4fc,0x453df07fe479976b,0xf6b7b70f3e4953df,0x7973f976b9bf9c73,0xb70f79d33df9770f,0xbbdb0df8dbbbb2bb,0xbbbb66ca0df2bbb,0xb3cbb50fbb8bb228,0xa0dfecbb00fbbebb,0x4bb4bb66bbdb0dfc,0xb4bb4bbbb1b1b50f,0xc3cbb0e84841b1b9,0xb799753cbb588bb9,0xcb0e73c3cbbcb3cb,0xbcb0797cb1e76c7,0xb4b84dcb7bcbec0b,0x477cb77d7f3f7874,0xb1b7474771b1b749,0x877cb70f78484741,0x5d7750fbb7770f78,0x7b7b88577b5c13df,0x1e49b481e477b7bb,0x9b47898585868bb8,0x2b0df1e4b80df8e4,0x84848484849b83e4,0x898785858bb8bb84,0x661e76c7cb0e71e5,0xcb0e2700800cb228,0x4b1cb7b122cb0e0,0x744f1b76677d74b0,0x23df5d744f71b44f,0x840e74749b77477a,0x77b59770f2e7cb84,0x577b0e7bb7b7b775,0x560f355de0df3553,0xe5f58fc583c53c0e,0x5355337b57b510e5,0xf5854340e54341b5,0x845487f58485753d,0x90e58853cbb1e57b,0xe68b0e302f2e375,0x1b4f31b3fb11b6aa,0x81df1e36b1139d33,0xc30e51b51b1d6633,0x3843df9b33434345,0x46487f68433853df,0x1b37afbb0e36b6b8,0x49b480e47390e31b,0xb4df581bbaa8481e,0xc887c88118fb1889,0x80e49b47118fb88f,0x733df81b5843df44,0xf44033df8d23df88,0x9b85e46b0df1e460,0x5584848482e48484,0x9544bb88bbbbf5bb,0xcb0e7898755943df,0xf00cb9cb9799ac9,0x8d13df781cb7b10,0x1b79cb74c94b0e70,0x94941b1b9974941b,0x8494223df98899cb,0xbbb97b7b523df984,0x788cb595cb9bb99c,0xe69799ac94c0e,0xb4b1b194f684df16,0x94c990e74b001b04,0x71b71b5d5d76674c,0xb99494941b1b990e,0x94323df2e9553df9,0xabf44f523df98484,0x5ccf9bb9944f44f9,0x480e41b1b113df59,0x1851bb008481e49b,0x4b4b84b4b80e084b,0x849b44b4b8008008,0x5e478788781b7944,0x75570f8481e489b8,0xe7445880e578879,0x7b9bc9799ac97b,0x94b4b517b7b100f,0x13df984b4b7b0050,0x9a54df97b008009e,0xb91b7b39379bc74c,0x7b994949393997b1,0x595d33df1e9a53df,0x3df9848494423df9,0xbb997b7b990e7b62,0x99355770af77b575,0xac503fac7e0df395,0x57c053df58b960f3,0x54df3c0503cb13df,0x13df515fc5fc5154,0x60f3b54df7b0509f,0x53df59337e0df33,0xb23df33c39823df9,0x95560f37b3935335,0x353354c33c37e0df,0xfc943df0e5959939,0x33df9fc5fc5b53df,0x3cfc3c5723df595e,0xaffc7b7b997b5fc,0x8ccd0df38b5cccc3,0xdf58b8b60f38c58c,0x515fc5fc5157c153,0xb550fbb050bb50f,0xf3360f30b7b0507b,0xcc153df5cc33cd0d,0xf3bb35335cc923df,0xc5560f37b344f350,0xbb50f35335cd0df5,0xfc557b35c350f5c3,0x573f7b5bb5bb5fc5,0x7b550ffc3c73f57b,0x4bb5dbb7bfc7b5fc,0xb80df482b0df1b1e,0xcb8585868bb800e4,0xb0df1b6b80df4cb8,0xb61b51b651e61e42,0xb0df9b48b80df461,0xcb4bc4543464bb42,0xcb86bf587f858686,0x3dfbb570f8cb870f,0xbc5bb6bb6529f615,0xf32e437fcb5053df,0x8bb88b460f486b0d,0x81fc58753df518bb,0xcb8fbfbfc8887f81,0x346b0df3360f4cb8,0x3853df35c23df3bb,0xdf887f8833df3fc5,0xdf3133dff23dfe23,0x54349b4bb4cb3553,0x9b46b0df9b4860f4,0xcf4f3cfcbbfc5cb4,0xdbbcbbb88bb505ff,0xa53dffc7b50e4bb5,0xfcbfccbfc5b53df,0x2e409e470f8cb87,0x311b20b00b00b20b,0xe4b13f5f1b784df,0x9b49b2e44b4b04b0,0xe4b31b31b3e0b4e4,0xb0b39f1e0b0cfe43,0x40e20e4be53df3e4,0xb2206062202e406e,0xb16a3f1b884df611,0x9b1e44b601b064b1,0xb61b61b2266224e4,0xe424423e4691b961,0x50fbb29c6e424425,0x3df9372923282df2,0x8e241e2ee2df7326,0x22022f0f4e2793df,0x23a3df0b7e2fa3df,0xf2248e29b9b0e202,0x1df2b0e202e2c63d,0xb68c241df8c8c6a1,0xb6ab6eb6123df62,0xf0e2ba11df2b0b00,0xbeb2b8c2b241d,0xbeb2b463df2b0b,0xcf0b0563df00b0b0,0xf3d2e260e232f62d,0xf2790df1b22d90d,0xf3df9c2232ab0e24,0x644622bf3df9c22d,0xe20262400449b9b6,0x88660b000baab6a1,0xfd90df790df0e262,0x2abecec240f0e240,0x40f6263e2abab29c,0xfe1f22b90df56f22,0x23b2ab0e26b2590d,0x34df6b22e34dfbc2,0x64460e262886622c,0xe20262400449b9b6,0x90df0b000baab6a1,0x232f0e232fb90df5,0xe2abab29c2ab6b6b,0xe2bf3df0e2c34df0,0x90df71e2e90df6c1,0x54df3e200220228,0xf8d6890df711f0e2,0xb221e0b68876e90d,0x8890df75ab650e20,0x20b221e0be90df78,0xe20e00e0b578d50e,0xb0e20b22858520b2,0xb220e0b963df0b0,0xdf688dd4df6880e2,0x282481e49b484ff3,0x8585844080282080,0x4f44df788174df98,0xd71df44660e48446,0x80e48480e49b85e4,0xba58a2008022884,0xab2ab25569550b00,0xad0c222f0dfa0f22,0xb221a2a3e2cc22a2,0xb054df7b22984dfd,0xb423c0e5ab6520ea,0x5ec0404882522549,0x50e27b1e2052e252,0xd3e60b0b50e050b5,0xab166aa8b36602f6,0x62622a4df6626216,0x61b94df166e44df6,0xd0ea6a2e6154df6b,0x9b464646ad281dfa,0x4aba63dfa1da69b6,0x6206026ab6b6b848,0xbabab6ab69c02,0x84cf3df8d34df80b,0x4df5810e4a1e49b4,0x2820a0212fb188ab,0xdf781aa4df188080,0xf463dfbb849b4254,0xd44688663df5a63d,0x4a4a3e4a49b89e4a,0x8020282cbf5bb558,0xb55b63df9544990,0xf0e2e34df0e20b00,0xe2c90dfac1e2df3d,0x4df3e2022690df91,0x90df94b02210e298,0x2268896c90df8d66,0xdf91e05ab650e20,0xe2022c90df98869,0x585202e21e0598d5,0xe00e202e20223e08,0xdfabb13df5c03df2,0xef3dfab813df5f34,0xc503fac6e0df4c95,0xd51a091e08b9ad9a,0xf0863df6e01aad5a,0x6e0df4cabad9354d,0xaba563df2e095599,0xe0df955ad91e0aab,0x92e0a90ca4c2e06,0x7e0ada5b63df5a2e,0x420b20b200b5e0ad,0xb5af20b0b2420242,0x49b1e44b4b20b020,0xfeafe63dff90df2e,0x4009e44b004bf90d,0xf63df04b440404e,0xe302f1e31634b4b,0xf0e3fb136aa0e68b,0x366336b1134331b4,0x1e360f335c30e535,0x83df3d73df0b0df,0x2df61df73df680e3,0xf12dfbb0e36b6bb1,0xfb348cb3c73df3e3,0x9b9b0b0df3484318,0xcf73df84460f39b8,0xfc5482bb080bb287,0xbcb080cb4b845fc8,0xf8330b0df3360f34,0x3bb3873df1d8e73d,0x3b73df35335973df,0x30b0df5c8860f3cb,0xbcb35c353355c3bb,0xfcb8fc5fc858bb8b,0xbb5773df8cb8a73d,0x5bb5dbbcb5fc3cfc,0x7977474fccb5fc7b,0x40e793e70e47440e,0x4006e4ecae470f2e,0x6be7f1e6b49b3e40,0x9c9e40e79776bb8f,0x91e76bdbf9c36f6b,0x4998896880e790e7,0x804b84b481e49b48,0x85868980804b84b0,0xe4790e48446b0e45,0xb44848470f849b85,0x804b4b81581800b,0x6b336635597554b0,0xa6118b36b6b02f6d,0x694b34b16b21f16a,0x6b14e6b9394b64b9,0x4481dfd3f6b6b0e1,0x6b6b9b6b9b46b46b,0xb84846b421f483df,0x9c6b11d16b773df6,0xf6b51f6b6b06b06b,0xb4b6b0e06b4b6b21,0x8411e49b48498984,0xe1fb18895819aa,0x49b0e40804b84b01,0x6b88383df5483df8,0x4849b87e4d3f4479,0xbf5bb5544141410e,0x8559754497080bbf,0xe4b93e4b00804b4b,0x4b94b16e05a0df94,0x9774c0e9704b014b,0xdf6b11e07323df0e,0xe090e79704b01142,0x404017917e017911,0x4b213df9e0ebf6e0,0x3f91e4b90e4b90e,0x4b14b18e08b91e4b,0xc0e9704b0111e4b9,0x11e07423df559774,0x7283df2e0121f21f,0x15e017911e097559,0x5e021f5e04091595,0x948474b84b94804b,0xe021e04497989b0e,0x75e0116af8951122,0xf8683df89774c0e9,0xf583df11e097523d,0x6d0df9971e01342d,0x11e0fd0df9979898,0x95883df8119e0179,0x2df7e0882df9e011,0xdf0e970f9523df0f,0xf911e06d0df99fd0,0xac6d0df91e01912d,0x83df11e09fd0dfac,0x19ac15e01442df7,0xdf81f2df7e00cf5e,0x94899913df899e13,0xe021e04497989b0e,0x96e0414b84b54122,0x23df889774c0e970,0x2e0121f21f11e076,0x1df99789897983df,0x1f817e017911e0c2,0xf9e021f7e0901952,0xa13df599f13df521,0x8b1e9503f1e9599,0x14b4b9595fb1918e,0xdf550e94c1e90901,0x121f21f11e09723,0xf0e959599a83df2e,0x517e019911e0c21d,0x909195b83df21f9,0x6224021f5e021f6e,0x68c2b1e622600400,0x260e0622b6f0f2b6,0x64660b000ba63ba2,0x93df2b60e4669b2b,0x6963b63b0e644660,0x3b1e62b0e62b0e67,0x3b62b2b62b2b66b6,0x1e641f663b3b6b66,0x21b6f0f1b668c2b,0x4660b000ba6aba20,0xb66b0e6462b4462b,0xe62b0e6776699663,0x2b2b66b6ab1e62b0,0xf6d1e66bab66b66b,0xb616aa6368b36602,0x66414fb166bb4df3,0xe66b116fb664647c,0x4641d1d1e63b61d2,0x464643b1d9b69b46,0x63b2e63b873df61d,0x93b7c93b69673b3b,0x978b99793b03f997,0xbb34df903b0993b9,0x93bcb4dfb0f93b13,0x9903b0993bfb193b,0xf993b973b4c93b97,0x92e3bab3bab9823d,0xb979790e7973b93b,0x93b979797973b793,0xb0fab3b979793b79,0xc3b0e71e93bb0fab,0xb8c8ccc5b8b3b7cc,0xccc5b8b8bcc5b8c3,0x13bcc3bb0f3b13bc,0xb32f6b03b06bcc3b,0xc5b0b6b03b06b0b3,0x3bcc5b3be3fcc3bc,0xb1e3bcc923dfcccc,0xb6b32f3b6b3b32f6,0xbcc0e5bcc5b3b6b3,0xb6b6bab5b3b5b5b3,0xb5b3b6b5b0d6baba,0xbabab6b6bab5b3b5,0x3b32f1cab6b5b0d6,0x1e6bb0f6b3bb0f0d,0x2b2b1b066041f22b,0xba2b504dfa3e21b,0xb0e2422b26b20b00,0x72299226b26b3e22,0x26b1b1b2b6b2b2b7,0x2b6b222b2b6b6b0e,0xf2b2b6be2f26b26b,0x2b9b2b2b440f2b50,0xf31b1b42b2b0e42b,0x50f2b799732bfe3d,0x62b8c0e2bf0f2b2b,0xdf2ba222b0e02b26,0xbfda2b2bba3df8a3,0x2b2b0b0b2b0e02b0,0x1b2b1b62b2b62bdc,0x2b36f36fc1fc1f2b,0xb693df2b2b1b1b2b,0xf40f2b2b40f6b2b2,0xf250f2b2ecf593d,0x2b0e244229b2b224,0xb72925b2004df3e2,0xe2bf0f2b2b50f002,0xa1e2022b0e22b8c0,0x2b2bca3df9a3df2b,0xb0b2b0e02b0bfda,0x240f22662bdc2b2b,0xe22b22b21e2becec,0x240f6b2b2b993df0,0xe23f2df893df40f2,0x2e2c04df9e202200,0x3df22f0f2e202e20,0xf0b7e20b3df2e25a,0x1b8c6911df1b493d,0x1b61b61b68c131df,0x1b0b0b000b0b61b6,0x131df2b1b2b911df,0xf3b0b000b3b1b31b,0xb0b000b3b2ba93d,0x2bb247f0b0b93df0,0xa0df2b22fb0df2b2,0x4df0e242b22b3e2d,0xc2b2bcb244f25255,0xf22050f02b662bd,0xe2bf0f3e2becec25,0xdf0e22b0e22b28c1,0xe2022b26b2b2b1b3,0xb000ba2baa3dfa1,0x2df4a3df50f2250f,0x60e4669b9b64665f,0x8024244689d4df8,0x696563b566040282,0xe62b6721dfdc0e67,0x2b721dfc71df66b5,0xf6b68c68c66f0f6,0xb6a2006022666b65,0x3b6b663b0b000ba3,0x74df3e20be20223b,0x6411df2b1e203e2c,0xf62b68cb11df8c8c,0xab6eb2202e26a23d,0xf0e2b411df2b1e06,0x2b8c2b2202e2b11d,0x3df2b0e20221e0eb,0xe20220b2e0eb2b6a,0xdfa0f22a20b3e02,0x2554df210f0c22eb,0xa3e2c04df22004df,0x28d0e3b0d2db21a2,0xf3bec03b0a6623b2,0xb8c3ba0f2eb0dfa0,0x2baa3df3b201f3b2,0xd2e203b2e23b23b,0x66aa0b000b3b3b22,0x654df68b36602f6d,0x66db4df3b61661d6,0x60602620a0212fb1,0x1fa6a610f0e66b11,0x1df10f66b0ea6a67,0xc68c66f0f62b3618,0xf662b3bda3df66b8,0x60602026263b973d,0xa0b000b3b3b63b6b,0xe410f0e9b5b0df4a,0x3df8ad4df81b3df0,0xfb12bcda93df4499,0xdf25b2188ffd2bfd,0xa3df2820b4df8aa3,0xc10f7117a34df5b1,0x3df693dfdc5b0dfd,0xa3dfa31faa93dfc2,0x3dff93dfe93dffdd,0x93df293df628f60a,0xf0c10f10f0c5d5d3,0x2bdcdc10f10f5b0d,0xb0df8c2b8cf0f10f,0x2ba2b463df31f8c5,0xc82dffd2bfd2b0ea,0xa3df0234f2031f02,0xa3dfddfd2b2b31f6,0x3b0e00b000bfdfde,0x3b03fac5e0dfa1f9,0x3df93b8b910f0cac,0xdf813df3b754df4a,0xd3b1a0b93df09893,0xb10f0c5e01afd3bf,0xba1f5e0dfa1fa1f3,0x3bb23df3b593df3,0xe0a3b3ba2e0b93df,0xdfa1f0ca1f10f0c3,0xa0c0ca1e010f05e0,0xea3dffda563df6e0,0xb5e0fd5e0fdafd,0xe45b5b9b5b5b488,0xdfaa5b445b1fb85b,0x5b1445b4fb15b414,0x85b30f5b71179d5b,0xfb3df133df8e23df,0xc3df5b1c3df293df,0x838f5c3df860e5b6,0x3e5b63f5b5b6f1df,0x3b5b8b0df1e5b63f,0xf5b27f5b5b0e3b5b,0xdf0e5b6b66b6e82d,0xbc6b5b5b3c3df2c3,0x5b467c5c3df66b5b,0x3f5b9b69b9b8b0df,0x16fbfbb0f5b46446,0x260606264eb3df5b,0x6b4b613b4643b16,0xf30f663f5b4b6b06,0x3df6eb3df5b68b0d,0x33dff23dfd23df4c,0x393df0e60c3df660,0xb66b6b0f3bb0f63b,0x8b0df0e5b63f5b66,0x6b3b5b5b3b66b6b6,0x5b3b66b6b66b5bbc,0xf6b66b5bbc6b3b5b,0x3b6b66b63bb0f6b0,0x6466b0f6b3bb0fbc,0x8bd4df860e4669b7,0x4b84b080444b446,0xf04df0e641f0e604,0xe76e670e676563b5,0x67760e76c6766761,0x604b4b613b61600,0x66113b3b0e63b4b0,0x854df68b36602f6d,0x14df66a71fa661d6,0x1fb166eb4df3b610,0x6360604b64b0100e,0xdf20f16160e1612e,0xf336c66c66767581,0xb6bbccb6673bcc3d,0x63b3b63b66060663,0xb774114b00604b4b,0x478cd4df870e4779,0x114df5d7a31fa774,0x4bfb177fb4df7b71,0x74b84b1b4df874b7,0xdcb77d0e7e24dfcb,0x68c3df7bcc3df5d5,0xe720f77193f176cb,0xb770e1710e76ccb7,0x606192df7b5d7b7,0xb77dc3df77b0e75d,0x4b0e04b4b70e0cb4,0xdf04b3e040e4b44e,0x14b4bc84df4b1214,0x11e02e77d1e704b0,0x1e03e71e07010dbc,0x4b017717e0701771,0xe4b0e079e01cf2e0,0xe4b8b91e4b03fac1,0x4b6e090e4b954df0,0xb4b20f4b11314df0,0xf6c3b20f704b0114,0x3e03b7b3b73ba21d,0x71e09c3df013b3b1,0xc11e0a21df0e720f,0xdc3df7b15e070176,0x1e0983df2e020f17,0xe7461e04b5e020f,0x4b64b746440e769b,0x84df3b1122e02047,0x767d76775e01176d,0x3e013b613e060e76,0x7715e017711e03e7,0xe077e0392df5e01,0x9b69b9bc80dfac46,0x6c54df7b464420f9,0xc3df4e02049913df,0x4b64b3b11d04df2e,0x620f900d3df6e011,0x3e067b696c80dfac,0xd3df0120f3b20f61,0xc80df0e920f93e00,0x15e020f019ac11e0,0xf2e020f192d3df7b,0x20f9e020f1e0283d,0xfacc80dfac93b0e0,0x93b8b920f9ac3b03,0x99a13df3bd54df7b,0x11e04df0fc3df6e0,0xd3df0114b3b20f3b,0xbc80dfac3b20f901,0xf3b13e03b7b3b93,0x2e01d3df0120f3b2,0x11e0c80df0e920f9,0xdf7b15e020f019ac,0xa83df2e020f193d3,0x202020f5e020f1e0,0xb0e20b228e0b1e0,0xe20220e0b604df0b,0x2cd3df0e270e26c0,0xdf0e2493df0e270e,0xaa0df1b23f0e2ed3,0x61b68dfa0df1b8d6,0xb61b61b2e20b261b,0xa0df2b1b2baa0df1,0xdf31e231b31b1e2f,0xb000e20b2232bbd3,0x4df0e4b204b027e4,0x6c6caa0df70e4be8,0x33dfdd3df77fa0df,0x23f493df200b0272,0xdf723f542dffd3df,0x72002fa0df0e7aa0,0x70e3df720026c76c,0xe2049f20b0223f,0x41e29b41e240f0e2,0x84df3e240e200e24,0xe44b0e200e210e2f,0x40f240f0e22e49b1,0x23e469676ab6eb22,0x4240e25e4224240e,0xe240f0e2ec6e422,0x3df9770e290e240f,0xdf240f27f2df797e,0xf242424429b426e3,0xc2f8af25d4df8e3d,0xfc2f2e49b1e47292,0x7997c2f642df9e3d,0xdf79ae3df9704fe4,0x4b4e44b441e4b8f2,0x9b1e40e4b094df3e,0xfce3dfc7f1e0b2e4,0x1e0b04fe4c7f742d,0x4001b2240b592df,0xe1bf0f1e1b221b0,0x221b0e01b2661b8c,0xcda1b1b804df31ba,0xb1b0b0b1b0e01b0b,0xf3df2b1b441b1b41,0x1b31b2b1b441b1b1,0xe1b771b1b991b1b3,0x30e1b2b1b61b2b61,0x36b2b332b1b36f1b,0x2f0e38b3e32b40f3,0x3df63a71fa30e630,0x3fb1331c4df3319e,0xf6b31c94df133fc3,0x1b31b631d633ce3d,0x1d9b33434345c1e3,0xf3df61d4336f3df3,0xb40f0e36b6b34645,0xfc937390e31b1b32,0x79303f993938b993,0xe3df9903000e9399,0xc4df9d9313ae3df7,0x3000e93fb193932,0x934c3393de3df0e9,0xf3a2f3979392f3df,0x9737939392e3593d,0x9397979392e39393,0x799793977f3df9d9,0xc30e71e931e9d399,0xcc38c38b8bcc3fcc,0x313cccc5b8b38c8c,0x1cc3cc37d4df9dcc,0xfcccc03000ecc3fb,0xcccc0b3be3df40,0xf33cc30b0bcccc03,0xbcc3cc3f3dfcc3e3,0x40f340f40f2e3cc5,0x5bcc3b2f3a2f340f,0xf5c35ccc2e3cc5b3,0xc5b9d5b35c35c340,0xcccc5bcc5bcc5b3c,0xd340f1c9d36fcc5b,0xf441e40f9d9d39d9,0xe3df3e3df5e4b80d,0x1b1e61e49b04fe44,0x49b2e461b61b61b6,0xf3b5f3df63b1e69e,0xdf6b67696776f62d,0x93b76963b59f63f3,0xc449f2df73b2f3df,0x44fb100fe48b0e4f,0xdf31af349b7e4b0f,0xf39d336f3df33693,0xb3df5b35f3df4f3d,0x9d31e49bae47393e,0x1af5b379f9d69f1e,0x9d930e479975bf6f,0x799779d7937f3df9,0x91b91b4491b0e4b7,0x4701b0941b41b9b9,0x290b00b000b0b20b,0x1b294df311b5e3df,0xb4b04b094b44b139,0x1b1b4c1b1b91b444,0x31b31b1e0b791b99,0x71b791b1e4b90e4b,0xb1e4b31b31b1e0b9,0xf1e0b1e4b37931e0,0xe20e4b93e4b0b3c,0xdf1b9b644790df1b,0x1b0641b469b9bd90,0x3df206040f622460,0xf1b394df611b426e,0x601b064b1b16032d,0x90df1b6790df1b4b,0x33df1bff3df61b6d,0x2793df2640f62265,0xdf1b61b61b61b61b,0xd2d90df3d1b3d790,0x1b3d1b31b31b21b3,0xcf3df3240f40f29c,0xa2fa2f9c9c3871df,0xc92df240fab29c9c,0x2f39c96f240f9c23,0xb2bf2df9c3ef3dfa,0x42b22b3e22b22b2b,0x6b22526b25a3df22,0x2bcd3dfcb22164df,0x6b60601b1b2b6b2b,0xf2b1b2b2b6b6b0e2,0xb1e28c2b2b1b2bf0,0xba2b6ba1e22b6,0x4666be2f26b26b0b,0x56632f664884466b,0xf766274df966566b,0xb6621dfdc0e6dd3d,0x21dfb71df66b5e62,0x1b8c68c66f0f61b6,0xb000baab6a20026,0x3232a26bab66b66b,0x3e20b3df226b26b2,0xb22494df6b221a2a,0x1b1b0e22e3ed3df6,0x3eb31b5c36b3a060,0xb6b33904dfeb331b,0xe26b1e2032e23232,0xaa0b0b30e030b330,0x1631666b66b63636,0xf6b61d94df1660ea,0xa6a66aa630e6fd3d,0x366f0f61b5c3630e,0x26336633a04df8c6,0xb3361b66b0262060,0x88449b9b4aa0b000,0xcd904df1fda93df4,0x25b2fb1cdcd4c4df,0xf5b6b2824b4df86b,0xba4df1704df7ad3d,0xce0f0e3df7bd3df1,0xfaa31f33dc8e0dfd,0x4df1bcda04dfa93d,0xfb3df61b6304df20,0xe0fe0f35d5d0c3df,0xfe0f1bdcdc8e0df3,0xb8c8e0df8c1b8cf0,0xfcd2bcd2b0ea2ba2,0x2b2b85f31f020206,0xbcdcdb04dfddcd,0x290e2ac0e20220b0,0xdf3e290e2164df0e,0xdf1b4b02210e2494,0x68dea0df1b8d69a0,0x1b61b2e20261b61b,0xb1b2b9a0df1b3e06,0x31b31b1e2ea0df2,0xe032b704df31e23e,0xdf2e00e202e20223,0x93ac3ac3930e0f03,0xb13df3264dfe2f93,0xcd31a0b93df09e2f,0xdf01e3df6e01acd3,0x21df3a1f3e0f32e3,0xdf3e0ab3ab33a1f8,0x5ce0f33e0a33ab93,0xa33a1e0821df5c3,0xcdacdb04dfcda5e,0x2020b200b5e0cd5e,0xb0b20b20b20b20b,0x74b4b20b020bbaf2,0x77b41df6c6c9d0df,0xdfc0f7633dff04df,0xb004bc0f842df014,0x7b41df0e79d0df74,0x4bc0f004b4b6c76c,0x4df04bc0f7114df7,0x4b0314df00e4b021,0x2e19b144114b114b,0x12140e1364df1414,0xe18b3df21101001,0x1b4b0e10103e1010,0xb1b1b2c0df1b1b2c,0x1b14b9e11e0b71b6,0x11e0b2c0df71b72c,0x4a0e206fe11e0b5e,0xa464dfa4a40ea9ba,0xafb2a20a0aa2240e,0xba0a0a4ba1a0a0a1,0x1b6bb0df1b60c1b4,0x2c93df20ea2261b6,0xb0c0c1b61b61b3ea,0xb1ea2aa2bb0df0c1,0xdb1ea2aa20c1b0c1,0xeadb2aa2aa2aa21e,0x23c0503c2501fe44,0x5094b515fc5fc515,0x3c1b4e49b1e44b70,0x5fc1bfc35d93df1b,0xfc3c50cfe471b91b,0xc75fc9579975fc3c,0x4349b0e5b445b88f,0xba31fa5b5b411384,0xe45b15b3df4b3df5,0x5b7b0f5b5bfb15b0,0xb8d3df75b1ca4df1,0x4df833df838330f5,0xdf5b524dff93df20,0x4df8e14df5b5bc24,0x15f5b35b84f81bb2,0x1b5b15f5b1b0e5b3,0xe35b35b7b0df5b5b,0xb4cf5b0a2df5b5b0,0x724df1e5bd4f12f5,0x5b224df0e5b824df,0x5f1bfc84f1b512df,0x9b7b0df1b9b1b441,0xb11bfb5b41b41b9b,0xb00924df12f21b45,0x3df23b3df2b3df01,0x41b44424df311b6b,0x4dff14df4b1b19d3,0xd3df7d3df01b0032,0xdf1b1b15f1b4b4b6,0x24dfc14df1b1b7b0,0x4df1b5b733df1ba,0xa3dfe93df1b12f3,0xd39d1b9d624df31b,0xb8c3df1b024df1b9,0xb7b0df5b1b5b15f1,0xd1b31b31b3d1b3d1,0x63df5b12f5b3d1b3,0x5b124df5b35b5b36,0xd14df31e9d3383df,0xd39d9d312ff7f12f,0x99748844774979d9,0xb6b76657bc567bb6,0x767766b6b0e71b71,0xb1b6ccb71b0e71b7,0x4b17bcb1cb006b1,0xc2e3117bc7b6b4b0,0x661e13316aa6bc3b,0x1160e11b11b6b0e3,0xf6c331b3731b5c36,0x6b01e37cb33234d,0xb4b60e064b331b1b,0x5daa748844774114,0x4bfb1776c4df7b71,0x74b84b6b4df874b7,0x5d337d0e77c3dfcb,0xb1bcb1b7b234df5d,0x7372f73711134df6,0x176ccb71b0e71b0e,0xc89f7b5d7b7b0e17,0x7334df77b770cb0e,0xb92e4b0e04b004b7,0x13e00e4b764df4b4,0x4b014b4b894df4b,0xf1b6511df1b5d3df,0x611e061b61b6221d,0xb7511df1b04b011b,0x11b311e0221df71,0x2df7e017134df17e,0xe4b0e0313df7e03a,0x64df0e4b90e4bac0,0x91f4b115e090e4b8,0x3372f304b0114b4b,0x313e073bc33921df,0x3772f30d3df2e013,0x5e013311e0921df7,0x5e091f17334df7b1,0x20de41e04b3e091f,0x8f1b994df31122e0,0xe04e49b1e45e0119,0x41e03e43e011b313,0x6a2df7e01e45e01e,0x4471b0e0cf2df7e0,0x741b41b9b771b71b,0x1122e020474b1b4b,0x76e01171ba94df3,0xb771b1b7d1b1b71b,0xb74e011b313e0771,0x11b311e0771b771,0xe07a2df7e017715e,0x9b1b9b1b41b0e077,0xf1bc64dfbc41b41b,0xb31122e02049e13d,0x9c3df6e0114b1b4,0x1b3b0df1b1b72f1b,0xb91f313e091bbc1b,0xf1b9c3df4e0191f1,0x311e03b0df91b972,0x1f5e0197b15e011b,0x3ac3930e091f7e09,0xdf3d64dfbc9393ac,0xb391f3115e099f13,0x3372f301d3df0114,0x313e093bc333b0df,0x1d3df3e0191f391f,0x11e03b0df93972f3,0x19434df7b15e0133,0x91f3e091f5e091f,0xb613e04e49b1e41e,0x7e49b49b4e43e013,0x3b0a4df61122e020,0x1e03e45e011362df,0x42e01e45e0401e4,0x4df2df9e0aa2df1e,0xe644933df3e49b4e,0xe4696757c3b7c651,0xe4933df6e49b49b4,0xc57c515250605260,0xfe44b509054b7157,0x5769657c67c6b50e,0xc60c0c0e27c757c9,0x63c6ee3df6990df0,0xb3ea220ea2404df2,0x9b9b1ea44aa66b66,0xa24af53df0ea4a4a,0xa0a1a220aa0afb2,0x2e0c4ba0a0a4ba1a,0xb1ea20ea0c2990df,0x63df20ea26bbcbc6,0xcbc6b0ea934dfaa7,0xea2adb2aa2aa26bb,0xc0df6c62c714b15,0x4e11e0b6a33df676,0x419b9b1e1445e14b,0x63df063df1e14411,0x100e121010121411,0x2c711011014b2e10,0xb2e11e0b0c0df0e7,0x8e14b6e11e0b1e14,0x4220232f0e23e14b,0xb0e232f222e49b1e,0xe240e269676ab6e,0xa4df3e240e200e24,0xb4b1e2001e210e21,0x1e25e40e24223e44,0xe292e232f225e424,0x2ef2df79b34df970,0xdf56f6590dfe1f0e,0x3dfdd4df6e1f6b90,0x3b2266226c53dfb3,0xdfe1f66b66b63b6,0xbb90df56f9b64459,0x6032f064e1f469b9,0x4df613b220606224,0x64b6b16562df3b2a,0xf590dfe1f4b606b0,0xb26b6b2b90df0ee1,0xbbcbc6b3be1f42f3,0x1fd34df3b26b6b26,0x2f6b26bbcbc6b3be,0xb6b26b23bea2df23,0xf2df6b3bf34dfbc3,0x969764c96970e4bf,0xb63b1e0b69c33df9,0x9b1e9644973e4b63,0x20b4600990649746,0x3b9613b20b00b00b,0x4b04b44b16662df,0x93b1e0b90e79744b,0xb793b1e0b1e4b3b7,0xbfa2df1e0b1e4b3,0xea6a4e60e4b93e4b,0x4645b61d1d636d60,0xfab6166aa9b69b46,0xdf66262fb1667c4d,0x116f83df662623b4,0xbb464ab1d6aa1d6b,0xab6ab02026ab6b6b,0x774c0e970b000bab,0x797263df9064df99,0x71e0aababa1e0799,0x7090e7979797979,0xf991a095e0a79a1e,0xe0fb19a97fc4df22,0xe022f7e09a799a9b,0xb5e3661360e300b3,0x3434345c302f1e38,0xdf63a71fa30e69b3,0xfb1331c4df331073,0x6b31e94df133fc33,0xd33244df31de83df,0x36b6b3464144df61,0xb7393e32b791df0e,0xe16b10e6b63636b6,0xb46b41d1d6b36d30,0xb6115b6b9b6b9b46,0xb1e63df66ba71fa6,0xfb16b6b9c4df61f6,0x6b4645b4df66b434,0xb41d1d1e6b183df3,0x1da73df6bcb4cb46,0x6b02b02b9c6b6b11,0xb004b6b61f6b2d6b,0x64df0e4b74c0e974,0xe974b4be53df4b6,0x61f61f11e07d33df,0x4b4b94b90e4b1e01,0x4017911e090e797,0x4b4b11f63df04bde,0x14b14b4b3d4df61f,0xe09179914e04b0fb,0xe404b5e061f1e092,0xf344df11e02e49b1,0x1e41e03e41e01fa,0xb2df1e042e04e46e,0x74c0e97003df9e02,0x97d53df9b64df997,0x1f11e07e33df0e97,0x979797971e0161f6,0x1e0981df99779797,0xd63df09de0401791,0x14b73d4df61f9911,0xf61f9914e090fb19,0xf1e093e09197444d,0x9774c0e97075e061,0x474b8484b9757f88,0x3df2e0117f6b11e0,0x48984947978897ac,0x1ae017911e09b0e9,0xdf81122e024e0158,0x4b2df9e01195da4,0xf7c3b7c7c103df7e,0x67f880f3df2d3b76,0xbab43b1848fb3b3b,0x53bb44df3b53bbb3,0xc87c7c3b0d3bcb7c,0xc47c76f76f7c7c87,0x9b76f9b7c489b847,0xcb57c7c5abbbbbab,0xabbb48ffc8cb0d0d,0xcb87c57c85ab8bb8,0xbb082bb80dcb0d8,0x4bcb487c57c84528,0xcab7cbb54b80cb08,0x57c7b5bbabbbcb57,0xb9b0df0e0c2b7ccb,0x2ea8f3dfa2b882b2,0xa2a3df20ea2193df,0x880c2bcbdbdbcb1e,0xa40ea4a4a9b0df2b,0xb1ea0c20ea29ba9b,0xea21c1e2cb2b0c2,0xfb2a282b82b3ea22,0xa4a0a0a4a220aa0a,0x2aa2aa24ba0a0a4b,0x8777d1e74eadb2aa,0x11e0b72e1717780d,0xe141417788774b6e,0x4b6e11e0b9b17140,0x124e14b4e11e0b1,0xb0e1410101412101,0xdf5e14b6e1011014,0x6c6c890df71e1d44,0x33dff44df77e90df,0xa3df200b021e4b7f,0x1fd42df154df11f3,0xbe90df0e7890df71,0xb4b6c76c720021e4,0x1f7254df72002004,0xea4df0e4b204b021,0xf2b05cf20b020e4b,0x62b6db0df8d6ca0d,0x250f3e24200e26bb,0xf2b600f6ec6ab6eb,0x2db0df2bbbbbca0d,0xd2b250f3e2429b0e,0xe2ec2b00f2beb2b8,0xb0e250f1e20250f0,0xb2bbbec2bbb2bbb2,0x210e2fa4df3e2ecb,0x5e250f224b0e200e,0xceb454df00feb50f,0xcdcda0df2b203dfe,0x9d4df82b2bfb0dfd,0xb480842b093df2b8,0xdf654df52bbbb202,0x2bcb44f44fcb5e42,0xf2b83f88da0df83f,0x9b84da0df42bfb0d,0xbb29bfb0df9b2b48,0xb2bdc2b52bdc52bb,0xad4df8522bb82e2c,0x3f82b873f2b84bf5,0x4df815220bb08227,0x2b084b2b185bf50b,0x256cf250fbb24b80,0xcb5754df7b5bb2bb,0x4df8777d1e7303df,0xe0b07480840e78bd,0x71e4b5d8f854df51,0xe748784740e7887,0xb4e4b57751e0b9b,0x3e4b875cd4df851e,0xf81520b00b00b20b,0x4b00e4b18751b4d,0xb0bab2df1e0b4b4b,0xe4b954df3e4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w2,w0,w1,w200,w16,w4,w3,w5],[w2,w0,w1,w200,w4,w3,w5],[w2,w0,w1,w165,w4,w3,w5],[w2,w0,w1,w73,w4,w3,w5],[w2,w0,w1,w349,w16,w4,w3,w5],[w2,w0,w1,w201,w4,w3,w5],[w2,w0,w1,w166,w4,w3,w5],[w2,w0,w1,w16,w74,w4,w3,w5],[w2,w0,w1,w16,w4,w3,w10,w5],[w2,w0,w1,w16,w4,w3,w6,w5],[w2,w0,w1,w16,w4,w3,w53,w5],[w2,w0,w1,w16,w4,w3,w5,w30],[w2,w0,w1,w16,w4,w3,w5,w70],[w2,w0,w1,w16,w4,w3,w5,w375],[w2,w0,w1,w16,w4,w3,w5,w9],[w2,w0,w1,w16,w4,w3,w9],[w2,w0,w1,w16,w3,w45,w5],[w2,w0,w1,w353,w4,w3,w5],[w2,w0,w1,w49,w4,w3,w5],[w2,w0,w1,w139,w4,w3,w10,w5],[w2,w0,w1,w139,w4,w3,w5],[w2,w0,w1,w168,w4,w3,w6,w5],[w2,w0,w1,w168,w4,w3,w5],[w2,w0,w1,w74,w4,w3,w10,w5],[w2,w0,w1,w74,w4,w3,w6,w5],[w2,w0,w1,w119,w3,w5],[w2,w0,w1,w4,w3,w142,w5],[w2,w0,w1,w4,w3,w247,w5],[w2,w0,w1,w4,w3,w41,w5],[w2,w0,w1,w4,w3,w75,w5],[w2,w0,w1,w4,w3,w364,w5],[w2,w0,w1,w4,w3,w120,w5],[w2,w0,w1,w4,w3,w42,w5],[w2,w0,w1,w4,w3,w121,w5],[w2,w0,w1,w4,w3,w23,w5],[w2,w0,w1,w4,w3,w32,w5],[w2,w0,w1,w4,w3,w207,w10,w5],[w2,w0,w1,w4,w3,w122,w5],[w2,w0,w1,w4,w3,w10,w53,w5],[w2,w0,w1,w4,w3,w10,w5,w30],[w2,w0,w1,w4,w3,w10,w5,w70],[w2,w0,w1,w4,w3,w10,w5,w148],[w2,w0,w1,w4,w3,w145,w5],[w2,w0,w1,w4,w3,w170,w6,w5],[w2,w0,w1,w4,w3,w27,w5],[w2,w0,w1,w4,w3,w6,w53,w5],[w2,w0,w1,w4,w3,w6,w5,w30],[w2,w0,w1,w4,w3,w6,w5,w70],[w2,w0,w1,w4,w3,w6,w5,w149],[w2,w0,w1,w4,w3,w53,w5],[w2,w0,w1,w4,w3,w79],[w2,w0,w1,w4,w3,w209],[w2,w0,w1,w4,w3,w80],[w2,w0,w1,w4,w23,w5],[w2,w0,w1,w4,w10,w6,w5],[w2,w0,w1,w4,w27,w5],[w2,w0,w1,w4,w6,w5,w9],[w2,w0,w1,w4,w6,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 774) (nx := stop_x_7) (decHints stop_P 4881 [0xbb1e64640e6bb0e6,0x64d0df62b64bb4bb,0x8484bb60e0df68d6,0x656bb588066886bb,0xb6eb228641f68769,0xab6bb6bb66b66b6a,0xe0df8d64d0df2b6b,0xe20240e26bb62b60,0x66b6ab6eb0e241f1,0x2bbbbb4d0df2b66b,0xf3e2429b0e20e0df,0xf2beb2b8d2b241,0xf1e20241f0e26b2b,0xb2bbb2bbb2b0e241,0xe22b4df3e2bb2bb,0x241f224b0e200e21,0x4df00feb0e241f2e,0x9b1e4403df6bebe5,0x63b63b22662e24e4,0xe429b9bde460e967,0xe424400e406e421,0x613b220606226e42,0xb716b62df3b3b4df,0xf241fbb24b609064,0x4df93b72923bbb2d,0xd0df2b503df73b06,0xdf2b2bad0dfdc6b3,0x84802b2b77f881f3,0x3df2bb41fbb242b0,0xb6bcb5052df6b55a,0xdf2b883d0df2bcb6,0x89b843d0df42bad0,0xbbb29bad0df9b2b4,0xcb2bdc2b52bdc52b,0xf82b858522bb82e2,0x20bb08228e2f2be2,0x8c62df54b4df8152,0xbb24b802b084b2b1,0xf241fbb2599f241f,0xfcb5264df7b5bba6,0x49477cb776b7603d,0x6ccb4e7474776677,0x978870fcb7848477,0xb6b8857bc567bb60,0xf78cb7bcb4dcb0b0,0xbb7b6b4b4b87564d,0xf3e49b49b2e47bc7,0xb63b63b3e0b2e4fc,0x40ce49b9bde43e4,0xb20bbe4fcf4400e4,0xb4df613b20b00b00,0xb00e4b16d62df3b5,0xbfb2df1e0b4b4b04,0x664df2e4b0b4b4b0,0xdf880e77d1e70e4b,0x1e0b470848077f43,0xb764df4b4b50dbc5,0x1e788a71df0e70e4,0x1e0b9b0e74878474,0x58753e0b4e4b5775,0xb00b20b3e4b0d8,0xb18756b4df81520b,0xf1e0b4b4b04b00e4,0xb864df3e4b0b0c2d,0x6e01df4e670e60e4,0x66760e70e6e01df6,0xe764649b6746c67,0x226778464e2f6846,0xb612000e28006008,0x656ab5664b004b1a,0x7c0e67ab667666b7,0xe5652e61d6f11df,0x66d668b63f11df7c,0xf639b69b4646402f,0x3df68484643b374d,0xdf3b66fb166aa6e7,0x184647c684641072,0x3b63b2e63b6116b1,0xf0e48449b469673b,0xa24df8c14df5374d,0x5e47c444c3df8688,0xe4fc849b85e49b8,0xf588fb188aabb848,0xc887c88fb881172d,0x7cf5bb558117118f,0x55474df9544bb886,0xdf86860e80e68987,0xf87c887c87c884c3,0x889b89b484841b0d,0x588686e73df8887f,0xcb8cb10e809f587c,0x6898755856886558,0x991e674e6764c90e,0x4646499ac6966967,0xf684846499699b69,0x4b613b616006683d,0x400844b44b00604b,0x3b3b4e63b4b4b800,0xe4844bc4693b565,0x71df447868878779,0x8849b83e49b85e4e,0x81800bb8480e4844,0x4b84b00804b4b815,0x7554b4b80080084b,0xe6445880e578869,0x98898788786860e8,0xf1e89b8948484ac8,0xdf7815818006683d,0x886554b0e8008564,0xbc79bc9895880e56,0x9696bc3b93bbc0e7,0x941e9acbc970e979,0xf84845950e9bc994,0x4bbc17bbc1bc0000,0x9bc4b4b50090054b,0x3df98009008964df,0xb6967b99ab7b7b91,0xc9557716f77b575b,0x3df93b3e0df4c3b7,0x993b93b053df592f,0xbc53b3b53bab3bab,0x3e0df9557c93b93b,0xfac4c95ac58b7c99,0x4c5ab93c903f3e0d,0x959053dffc51e959,0x59597c55474df0e5,0x3df50ab05e54dfab,0xdfbc157c57c51581,0xab5a13df50905a64,0xc7b7b99ab57cab7c,0xd0df7c3b7c7c16f7,0x3df5cc3f3dfcc3bb,0xb3b5cccc3bcc3b15,0x6b3b6b3bbb3b6b53,0xcbd0df7c557c7c3b,0xc7c8b58c58b7c8b7,0xab57c7c58cbd0df8,0xd0d6bababbbbbab,0xbbb1e5153dffc56b,0x51557b56bab5bb5a,0xbb0541fbb157c57c,0xb506b050b6b41f50,0x6b57c7b541f7cab0,0x49b1e4bb6bbb6b7c,0x613df2084df0e22e,0x67aab6a0e246f1e2,0x241e24240e23e469,0x243e24200e25e40e,0x1e200e2ad3e27e4,0x92e2ad224b4b1e20,0x10f2bad7aad9a0e2,0x43df62b6be0df8d6,0x201f3e2fb200e261,0x10f2b6db6eca3b6a,0x429b0e2be0df0e2b,0xb2ba2b0ca210f3e2,0x242284df0e2ec2bd,0x2ba2bfda0e201f1e,0x200e2fd3e2ec2bdb,0xf5e2fd224b0e200e,0xa1e6fddbafddba01,0x63365c30ea6a0e61,0xb6dd0df6366e0f63,0x6636633674df66b6,0x1f94df1660aa1631,0x271f6a63713df6b6,0xf36360e36366ba26,0xe263636dd0df36e0,0x6a0e271f1e202fb0,0xf2b32be0f36363a3,0x3a3e2429b0e2dd0d,0x384df0e26b3db3a3,0xa2b774dfcda3e242,0x2cd3e26b2bdb2bcd,0x24b4b1e2001e200e,0xddba0e271f2e2cd2,0xbbb5b30f5bcd6bac,0x5b5b974df5bbbbb5,0x4bbbb97fbb5b6bb6,0xb2b5b5bbb5b5b4bb,0xe0dfbb5bbbbb97fb,0x80eabbabb8814849,0x70aa144bb4fb1bb8,0x8a2c2df5b0ebb711,0xf5d5bbb2ba28231f,0x2bbb5bbb0e5ba74d,0xb62b69e0df8d697f,0x513df2184df0e26b,0x2b6db6ecaab6a3e2,0xe29e0df2bbbbb97f,0x2b5ba25b3e2429b0,0x2fb0e2ec2bdb2ba,0xba2bbba0e231f1e2,0x200e243e2bb2bbb2,0x4e231f224b0e200e,0x16e622fdba22fdba,0x6db6f71df25f0e16,0xc66c6676768b63db,0xb74df6dbdb60c6b6,0xdb0e16bdbcb667db,0xaa06026206026216,0xba11a0262060266b,0x77d74b004b6bdb6d,0xf6a3dfdb7dbdb7cb,0x76cb6d14dfdbb74d,0xe74749b7747725f7,0x8474db784776ccb6,0xdddb70e1770e1717,0xb0282080272fb177,0x28cfdb2bdb2baa0c,0x77dd7db77a11a020,0x1df94b4b70e0bb4b,0x4df99941dfacac71,0x4df120029243dff6,0x9711df91e01e8fe7,0x9ac121e02941df0e,0x19f74df120021e01,0xe020207bf20021e0,0x541df332c3a03df3,0x52df1e11e0936b33,0xdf2e0114b1fb1e1d,0xe0541df9392c3bc3,0x1e1419b14142e11,0xdf141e17b4df115e,0xe020015e01141da4,0xb015e01ee07bf122,0xdf111e02e49b1e44,0x198f10a4df3e18b4,0x11de41e03e41e01,0xf13e042e0be45e04,0x1fe020e02000d2d,0xdf3360f34b015e01,0x3df33c31d5533de0,0xfb34552bf33fc57a,0xf37b3684df31543,0x5c33c3de0df5c556,0xc39b5439b3455335,0xb4df0e53c53c7b35,0xbfc5457c545fc559,0x55fc3cfc3c557b57,0xb6f3c7b0523c03c2,0x7b5fc7b5e5ffc57b,0xc4b7b0507b4b5fc,0x5cc0c2f0dfadabad,0xafa3df2a46fa2ab5,0x4dfab714df5aabab,0xb9b3df5032dfab2a,0xfcc55ad0cabdbdb7,0xc0caad2aada22f0d,0xc9b540c9ba0f45a0,0xa2ccaacc27b0cdb0,0x450a4aada5ab4df5,0xd22ada225db57b05,0x220ad0a22a3d2dfa,0xe2aa5f246fa20acc,0xdb4b5addbaaddba0,0x962df7b0500a84df,0xf559774c0e974b4b,0x21f21f11e0b7253d,0xab3df51e9814df51,0xb9755974b4b1914b,0xb9547994517911e0,0x19159511e0b4b114,0x4b9114b4b0545014,0xb00b20b121f0e0b1,0xe4b0b114b4b00b20,0x9141e4b11914b11,0xf2e49b2e44b4b010,0xf0e3bab3bab4353d,0x3b13bb0f3b3bbb4d,0xb93b7b0f3bfb3b7c,0xb0fabb0f3b20fe43,0xb4d2dfb0f4c2dfab,0x99703b2ab0ab23b3,0xcb4df9b0f93b0e47,0x3b094b3bb0f793b,0xdf10f3b10f0c4b7,0x443df3bfe3df3beb,0xba201faac04df23b,0xb0a1afda3bdb4df3,0xc3bdb3b0d03bfb3,0xeb0df10f0c10f10f,0xa0c0ca210faa10f2,0xc9b3b40c9ba0f43b,0xf2a01fa210f0cdb0,0x4df43bafdfdac63d,0xf3b4132df0b4dfb8,0x2282fdbdb82f373d,0xa22a5d2dffd22fda,0x74df20aaaf220fd0,0xafddba0e201fa2ac,0xd03b0db4b3bfddb,0xba41df6c3b20f74b,0xf3b11e0b3b7b3b73,0x3b00e120f13beb4d,0x4b55f114b4b03bfb,0x1e0ba41df0e720f7,0x3b479b6c43b176c1,0xe0b4b20f114b4b9b,0x3b20f17fb4df7b11,0x73df3b471b4df7b4,0xb14b4b1c84df14b4,0xb00b20b120f0e0,0x4b00bbaf632df20b,0x120f14b12e4b10b1,0xe4b010020f12e4b1,0x3df3bd32e49b1e40,0x3e4f31c4df39d38a,0x39313fc3fb39d39d,0x30afe49b9b0afe47,0xf9d7d4df9dbd9d9d,0x239d36d2df9d5c2d,0xf2822df06d4df0bd,0xe47997038afa22d,0x9d7932c4df99d973,0x194df94b3b03df7,0xf34b4bd22df7030,0x26b36b33c11df33e,0x33cda0b3df2a71fa,0x6b31a0afb303a3bf,0x11df5c35ce0f36b3,0xb34eb43a33a2aa2c,0x6b3db39beb9b3439,0xdacd4c4dfcda2aa2,0xdf346b4b4df6b43c,0xcda226bdbdb6b573,0xcd0a22a7d2dfcd22,0x271fa20a522df220,0xd6bacddba0e2ab5f,0xb0300594df6b4b3c,0x1310e34b4b722df6,0xe373e35c3661e163,0x33bcbc335c4df6c1,0xb6b0b3a6a60e37cb,0xdf10e60112e31310,0xf3372f34b4b61694,0xf11e0b73bc33e11d,0x1fb3031162df3391,0x4b4b1894df14b110,0x1e0be11df73772f3,0x9b3439b343173371,0x4df7b11e0b4b114b,0x6b4dfbc4391f176c,0xb14b114b673df347,0xb20b18d2df91f2e0,0x1e4b114b00b20b00,0x1f12e4b1191f14b1,0xe5652e60e4b01009,0x67c021df7cb0f660,0x8b631b0df67c667c,0xd3bac4df02f66d66,0x3f73df686144df61,0xf63b63ba6a3e63b6,0x6b6cb4663b3b072d,0x160e16110e6116b6,0x66967781df2c160e,0x12c118b1313ac66c,0x73df6671bc4df02f,0xdf11344df11d6b1b,0x1060611783df1583,0xf1e1fb1e161a1166,0xb16100104b16413d,0xcbc114b160010014,0x2c6113bc1e1bc11b,0xbc9b4bc4bc4a81df,0xdf02f12c118b139b,0x16b0e11d84841cc4,0x1a1161db0bc0db0e,0x7134b1bc0e05e1bc,0x6116611716001001,0x81df2c20f16160e1,0xb1313ac6ac669690,0x91dc4df02f12c118,0x4df11d6b1c73df66,0x1d83df1c83df1154,0x1e161a1166106061,0x1001694df16413df,0xa22e49b1e4114b16,0x22faab7c4dfaba2a,0xbb3b4dfbb914dfeb,0xe47997bb3dfeba3f,0x1e49bebde421e423,0x3e400e405e420e42,0x9d2df22f2231fa22,0xe02df22031f0a22a,0xf922f9a0e2a2a20a,0x9094b722f79afc4d,0xb8c4dfcb77d74b70,0xbcb5b73af8a4df75,0x4741e7d60df776bc,0x4841710e76ccb4e7,0x2df5b5d5b5b880e1,0x312df75d31f7a7ad,0x47417bb0bcb0b5ba,0x70d4df75b774fb71,0xb813a4df10e80117,0x453df2e49b1e44b4,0xc4df61f61f11e0b4,0xf5b61f1262df61f9,0x6f5b4df6a4dfa14d,0xb114bcb3df5bf5fe,0xb15e400e401bfe44,0xb0b1bd2df61f4e0,0xf012df20b00b00b2,0x44b4b10b14b00b5a,0x3d4df4b61f14b10e,0x10061f12e4b14b1,0x4f3dfe21df7c0e4b,0x4df8e14df5ac4df8,0x87c85b5c3df868b2,0x7c887c87c57c887c,0x9b89b484841b0df8,0xd2df5bb55fc3e858,0xf8585a8abbbb886c,0x88554d4dfcb5172d,0x94c981178cb8cbfc,0x24df1bc4df553df,0x9170e1134df694f6,0xc4c970e9710e92c9,0x17119b194141419a,0x1883df184141491e,0xdbdb10606acf1db1,0xfb1192e191171a11,0x5b4b1612df0e00e1,0xaf180010015a4df1,0xdf1cc4df849b4116,0xc44711771bc88124,0xe489b13e49b87e42,0xf1bb0e1410e41411,0x144a11717080bbc9,0x4b1871e1fb1e191,0x180010014b181001,0xf1ec4df894c9444b,0x534dfcb1bc88224d,0x719882c894d3df11,0xb1941414ac898898,0x1121f18180e18119,0x1bb080bb0e2df1bb,0x1871e191181a11bb,0xc114b1810013a4df,0xdf1d61b0df7c67c7,0x53b652e687f885f3,0xc66b6cb5c3dfb0f6,0xbbb61b0df7c887c7,0xb847c47c57c7c56b,0xcb9b1b0df9b7c489,0x885858bb86cbbcbc,0xbb58cb8cbf73dffc,0xb60628082657c67c,0x57cbc509f7c5bb6b,0x4b80cb084bcb7ccb,0x9c90dfacac690df9,0x20029643df174df9,0xdf91e010bfb94df1,0x12002c90df0e9690,0xa4df120021e019ac,0xcc2df20023e019a,0x9b1e4d03df3e0202,0x11bfc94df11e02e4,0x47e01e41e03e41e0,0xe03df7e0b9f7e01e,0x9ea0dfacac9a0df9,0x20029743df274df9,0x93e01c52dfd94df1,0x2ea0df0e99a0df,0xdf120023e019ac12,0x9cf20023e019ba4,0x9b1e4013df3e0202,0xa3dfbdbd804df2e4,0x9d24f1c4df424dfb,0x74dfde49bce47997,0x2df922df8d4dfbd5,0x93c4df977997bdc2,0xd8b4b0df1e8b9af7,0x843df374df6f3df1,0xf81fa04df1d853df,0x524df0efbda3df81,0xfac4dfc24df624df,0xf6c3df1c3dfb4fa4,0xc3df86fbc4df234d,0xdf8e8b4b0df5e8bc,0x8b4b0df2e8b9b4b0,0x1da63df1d81f1d1e,0xdf41dac4df244df4,0xdf1d0efb083dfd73,0xf674df483df1dcc4,0xf88f222df81f774d,0xfc02df81f974df81,0x81f95f81fb74df81,0xc4df441c4df0c4df,0xf5c4df41db4fa4fa,0xdf622df908f9dc4d,0x2df2f1dfec4df8c4,0x4953df2e49b1e471,0x8f2d4dfb14df1e0b,0xb10fe41e4bdb3df5,0xb4b4b0b212df1e0,0xe970e4b3d4df2e4b,0xdd7a53df0e9774c0,0xfcbcb724dfdddbdb,0xf79191334df72c3d,0x972d3df91919dc3d,0x79979797979778b9,0x91917979191974c9,0x979191970e197979,0xdbcbcb5d99411947,0x911dd9dd79191dd7,0x8f791914b0d4df79,0x4b741144b494b4b7,0x94e0df0e8b9fbfb1,0x943df474df7f3df9,0xfddddb04df9b53df,0x4f4d4df824dfea3d,0x3df99434df3c3dfc,0xe0df98b990e8b93d,0xf8b98b8b98b98b94,0xbb63df9dd2e94e0d,0x83df0e9444df90ef,0x9dddd4afdda74dfb,0xf993d4df1d4dfdd9,0x4b78]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 314 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w64,w2,w0,w1,w4,w3,w5],[w151,w2,w0,w1,w4,w3,w5],[w46,w2,w0,w1,w4,w3,w5],[w14,w2,w0,w1,w4,w3,w5],[w57,w2,w0,w1,w4,w3,w5],[w8,w2,w0,w1,w4,w3,w5],[w8,w2,w0,w1,w3,w5],[w20,w2,w0,w1,w4,w3],[w20,w2,w0,w1,w4,w3,w5],[w7,w2,w0,w1,w4,w3,w5],[w11,w2,w0,w1,w4,w3,w5],[w31,w2,w0,w1,w4,w3,w5],[w43,w2,w0,w1,w4,w3,w5],[w12,w2,w0,w1,w4,w3,w5],[w39,w2,w0,w1,w4,w3,w5],[w24,w2,w0,w1,w4,w3,w5],[w19,w2,w0,w1,w4,w3,w5],[w60,w2,w0,w1,w4,w3,w5],[w2,w0,w90,w1,w4,w3,w5],[w2,w0,w96,w1,w4,w3,w5],[w2,w0,w1,w16,w4,w3,w5],[w2,w0,w1,w74,w4,w3,w5],[w2,w0,w1,w4,w3,w10,w5],[w2,w0,w1,w4,w3,w6,w5],[w2,w0,w1,w4,w3,w5,w30],[w2,w0,w1,w4,w3,w5,w70],[w2,w0,w1,w4,w3,w5,w9],[w2,w0,w1,w4,w3,w9],[w2,w0,w1,w3,w45,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 314) (nx := stop_x_8) (decHints stop_P 2560 [0xe040e09b0e04b00,0x90f2e040e00d2df,0xe0ecf0e01f2df2e,0xfacac101df90e0fb,0x1e0945f55f99b01d,0x9093f2e0143f86f1,0x1e0b01df0e9101df,0xe01965f15e019ac1,0x2df0e053f7e0f3f5,0x40e040e0a9f0e02c,0xfb0e03f2df8e0400,0xf11e02e49b1e40e0,0x41e03e41e0175f96,0xe042e01e45e0401e,0x20b00214f9e004f2,0x240020b0020b00,0x20b00200240020b,0xacac201df90e00b0,0xf29b6fb5f99a01df,0xe01f7fc6f120e0a5,0x2a01df0e9201df91,0x1e00b019ac120e09,0xe01908f195f20e02,0xb8e020a6f20020b2,0xb4f42e8b48b0efb0,0x2f1df1d2df012df4,0xfe6fc4f4e02df38f,0xb37f212df001f001,0x512df4bf5ffb78ff,0x1e8b4b412df054f0,0x3f58f5afd4f8b13f,0xefb34f01f01f68fb,0x2dfc02df0efb78f0,0xb13f2e8bf6f43f61,0x1f4af1e8b1efb1e8,0xf02df1efb3af01f0,0xf3efba3f75f712df,0xefb01ff7f01f312d,0x46b2df0e48cf0e43,0xe4fb440af4040be,0xaf2e49b1e44b4040,0x2df46f46fc12df46,0x48b0e479971efbb1,0x9973efb1e4fb09fe,0x24c2dfae6f23efb7,0xb28ba425b2dfa24f,0xac5f22d2dfa424a8,0x2004b20e0fbfb24,0x2df8b52f1e8b4b0b,0x22df022df232df82,0x290f090f0a22df24,0xb000bafbfba622df,0xb08b08b252f2e8b0,0xb000bafbfba8b28,0x2df290f090f09af2,0xbfbafb532dffba22,0x90ffb00fb20b000,0xa6f290f0aaf2fb0,0x48ffb0b0fb00b90f,0xf1e8b8af94fd22df,0xdf6f1df132df912d,0xff12dffb90ffbf22,0x2f1e8b632df64fba,0x2df332df922df8b5,0xc22df1efb522df12,0xe8b722dff3f832df,0xfbfb1e8b1efb52f2,0xfcaf032df0efbdaf,0x342df4b3efb88f04,0x4bf2f8b4b242df4b,0x2df4b642df4b8b8b,0xb17ffb0b4b0b4b54,0x2dfc8f8bf2f1e8bf,0xb0b142dfeaf98f74,0xbf2f2e8b1efbb8f0,0x442df1efb8b0b0b8,0xefb0b2efb07f0b0b,0xb4b5c2df14b4b0b0,0x2f8b1144b4b2df14,0xdf144b8b4114b4bd,0x1e04b4b414b4b3d2,0xe8b74b4b10e00b1,0xb7a8f842df77f2f,0xf04b4b1fbfb10b00,0xe78b74b4b53f0fa,0xb1fbfb10b000bf2f,0xb4b4b8b08b04b4,0xdf04b4b1fbfb10b0,0xb0b014b4b14f0a42,0x4b00b00b04b00fb0,0xe40fb017f0fb04b1,0xb9bd2f9b1d0df9b2,0x5bfe4f8b4290df49,0x50fe8f152df190df,0xc5d2dfd52df050f0,0x8f18f47f162dffbf,0x62df4b352dffbfc3,0x90df44b2bf074f04,0xe4f0e41d0df9b9b2,0x50f0bf4752df45bf,0xf262dffc852df50f,0xf45f562df1bffc58,0xdf0e4290df4952d,0xb49b49b49b49b41d,0xf4452df450f49b49,0x4fc6af4b62df362d,0x552df4662dfc52df,0xf962df50ffc652df,0xf3bffc122df022d,0xc4bff8ffc50fb6f5,0x72dfe8f298fa8ff,0xdff62dfd8f27c2df,0x2f9b0d0df9b42ba2,0xe08b4cc0df49b2d,0x5f2df372dffb2442,0x72df04b2fbadc5f2,0x172df0b02a03df06,0xb9bcc0df44d2df4b,0x452df09f440d0df9,0x7bfad6bf2090f024,0xc0df40b000bad3af,0x2090f020d0df0e4c,0x420b0049b49b49b,0xb4ad48bf4040e,0x222df290f020b0b,0x19f00b095f290f02,0xb8c2df0e4b07f0b0,0x9b4b4b44aa2df0e4,0xe08b44b44b4bd2f,0xf0e4b0b4b1e04b4b,0x1df1e4fb0e4b6f2d,0xbbf44c01df9b9b30,0xb4652df552df29f,0x21fa3ff4f21f0b00,0x1df44b4b039f04b,0xb40b004c01df0e43,0xb000b44b0049b49,0x40e04421f405f40b,0x4b0088f0b0b00b0,0xb4b0082df04b00b0,0xe4d2f2e4190df444,0x46c2df40403e48b2,0xe4fb0e47f2df0e,0x2df3e49b1e44b404,0xfebf32f32ffbf475,0x997b0fb3f782dfb0,0xf0cf32fb0f0cfe47,0x7997b0f522df422d,0x20e0eaf79882df97,0x9b2d2f9bfc0df8c4,0x2df428b46a0dff0f,0xc82dfd8f26d2dfe8,0x192dffb290f27f24,0x4b2fbfd24f28f2df,0x6a0dff0f4b0b0200,0xdff0f8cfc0df0e8c,0xebf852dff82dfb82,0x2dffd090f0e027f2,0xb0b000b0bfd34f29,0x8cf0f8c6a0dff0f0,0xf290f0010f2fc0df,0x20b000b8cf0f8cf0,0x392dffd6bf2090f0,0xf020b000bfdb12df,0x201cf20622df290,0xb8f0b049f00b90f,0x4bd2f9b4b4b44b0e,0xb7d2df4b44b8b41e,0x90f04b04b4b40e4,0xe4b3b2df0b4b4b0,0x70e4bfb0e4b9f2df,0x77d01df6c6cbc0df,0xb000b0b7952df59f,0xb20ff6f69f20f0b0,0xbc0df7093f0e04b4,0xc70b000bd01df0e7,0xb4b20f004b4b6c76,0x4b20f779f70b000,0xf0b0b00b4b4b03cf,0x4b4b000b0e0722d,0x90df444b4b0b92df,0x6e4d2f2e48b0e42,0x42a2df4cf440490f,0xb1e4d03dfaf2df1e,0x4404b03df01e4fbf,0xdf449b1e43a2df4b,0xf40f40f89f2e48a2,0x9dd4f5a2df9db82d,0xe49a2df06fe47997,0xdf7a2df40f9dbbf5,0x9779979d922df822,0xc420e0c8f796a2df,0xa2df424f0f9b29b8,0x4a82dfe8f2bd2dfc,0xfea2dffb290f27f2,0x4b2fbcde6f2bf2d,0xf0b02c03df01b2df,0xdff0f0a2df4bf92d,0xf8c401df0e8cdf0,0xfbf0bfda2df89ff,0xa2dfcd27f20e090f,0xb0b000b0bcd68ff,0xf8cf0f8cdf0dff0f,0xf0f8cf0f2002401d,0xdfcd20020b000b8c,0xb000bcdc12df0b2,0xf020a22df290f02,0xb02b2df00b0a5f29,0x9b4b44b0e0142df0,0xe4bacf4b44b40e4b,0xe4b0b4b1e04b4b40,0xe4bfb0e4bdf2df0,0x7601df6c6cef0df7,0xb000b0b71bf6cf7,0xfc02dfab2df91f0b,0xdf74b4b0e099f091,0xb000b601df0e7ef0,0xb4b004b6c76c70,0x4b91f7bb2df70b0,0xc22df0b0b00b4b0,0x44b4b0db2df04b2e,0xdf4ad2df44249b1e,0xdf22f20022e42d62,0x20b000b22f4af9c2,0x2e42400424e422e4,0xdf44290f420e0400,0xb4020042fb442203,0x20b4004e420e0404,0xb020209af290f0,0x1e4442df0b0ac2df,0xc62df4dd2df1e49b,0xf0b000b4c52df3e4,0xb61ff02dfcc2df61,0x4004e400ce44b004,0x440090f040440e04,0xf403df1e4872df0b,0x44b44fbfb1e4f03d,0x440e0401e40b4004,0xb0e0032df0b0b00b,0x4b4b0b9f04b4b000,0x4dc0df9b9b190df4,0x2e45bfe4f48a2df4,0xf82df41f41fda2df,0xf6cf7c5af0e2df7c,0xe4190df459f55fd9,0xb8b190df44dc0df0,0x2fdc0df9b9b449b9,0x9b49b49b49b49b4d,0xf45bf290dfe4f9b4,0x47c41e2df409f441,0xd2df8d2df29f4e9f,0x8fe42df041f041f9,0x2df16f2e2dffb7cd,0x4bcd2dffb7c7afd1,0xc4b052df085f0f9f,0x32df232dfccf41f7,0xc41fb5f41fc9f7c3,0x842df7c7e2dfbcf7,0xf6c6cff0df7742df,0x4b273bfc9f77501d,0xdb1cf20e024b21e0,0xdf71e0db312dfdcf,0x5e042501df0e7ff0,0x4b06c76c720024b2,0x720024b21e0421e0,0x24b2e0db70f2df,0xf20022e04b2004b2,0xf1e8b4b5e021e0aa,0xdf0e2df5a2df8b02,0x71ffa2df782df262,0xb78f1efb292df71f,0x86fff2dfab2df2ef,0xfb1e8b02f2e8b69f,0x2f8b8b42e8b48b1e,0x71f9c2df1e8bd2f0,0xbe03dffbfb7bf71f,0x6fef2df4bc2df0ef,0xcc2dfabf9bf4d5f1,0xf3efbf4f96f003df,0xe5f071fce2dfbe2d,0xc6f71fdcf071f24f,0xdf3efb78ffbfb71f,0xf1df0103df4bcf2,0xec0df0e8b44ba4f0,0x62df1e2df9a2df44,0xf31f0b2df4b62df3,0xe03dffbfb392df31,0x3df5cf7b2df0efb,0xf592df38f28f16f5,0xf65f603dfbb2df2c,0xc0df48b440e8b479,0xbfb48bfb48b48b4e,0xdf8b8b441e8b44f,0x431f48b48b4d2fec,0xdf42efb44fb448bf,0x532df2efb05f4703,0xe2dfde2dffbdaffb,0xf031fc5f84f031fe,0xe431f08f31f0f2d,0xfb113df013df0efb,0xf0803df4b303df1e,0x5a0df94bd6f01f1d,0xdfd9f99801dfacac,0x2dfff2df11e09562,0xdf904b3e099f0161,0xc11e0801df0e95a0,0x8b042e05a0df019a,0x3df11e0d2f09b2e0,0x9cf04039f2e01960,0xe0282df0182df2e0,0xb0faf02fe0832df1,0x1df40e0c42df2e0f,0xe9f44901df9b9b00,0xf003df11e04662df,0xb2df03cf2e01712d,0x4001df4c92df2e0f,0x149b41e0901df0e,0xd2f09b2e08b042e,0xb3e04014703df41e,0x42df02fe0caf2e04,0x90e0d42df2e0fb0a,0x9f8fbcf9903f0e8b,0xdb2df01fbfb11e0,0x2e00c2df0b92df2e,0x11e003f0e98b906f,0x408b2e08b01fbfb,0xb013dffb11e08b2e,0x82df2e0b9f0fb1f,0xfe0fb1e0cbf2e040,0x4b017f0fb1e0fb00,0xa2df8b03f1e8b1e0,0xdf882df4bf7e2df6,0x7cf1efb49f002b2,0x8b03f2e8be92df0,0x2df8b008b1efb8b0,0x113dffbfb19f00ac,0xfbdbf00fc2df0efb,0xb17ffbfb2e00efb0,0xf7a2df8b701df1e8,0xf1efb0cf962dfcc,0x2e8b0b000b90f009,0xb008b8b1efb701df,0xf1efb0b000b90f8,0xfbfb0b000b90f009,0x1e0fb0b0fb00b90f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := rfl
def stop_d_10:=[[w2,w0,w1,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (decHints stop_P 67 [0xf85f8bd2f0e26f8b,0xf90ff7f04f86fa5,0x6ffb43fc6ffb14f9,0x6f8b96f54f0f1dfa,0xf8bd2f26f8b26f2,0x8bfb8b8bfb26f8b9,0xf90fb6f26f8b26f,0x5ffbf3f08ffb65f9,0xffb75f64f1f1df9,0xfb5ffb45f53f28f9,0xf2f1dffb90f74f90,0x93f55ffb18]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3038281783115937056
def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 36) (p2 := 53) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128666__k13

theorem PEqualNP.Outside.V_meta_128666__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038281783115937056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038281783115937056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128666__k13.upper, PEqualNP.Outside.V_meta_128666__k13.lower⟩
