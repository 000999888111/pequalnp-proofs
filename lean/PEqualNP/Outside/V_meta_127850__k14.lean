import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127850__k14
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
def w1:=0xcccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00
def w4:=0xffffffffffff0000
def w5:=0xffffffff00000000
def w6:=0xffff0000ffff0000
def w7:=0xa0a0a0a0a0a0a0a0
def w8:=0xf000f000f000f000
def w9:=0xeeeeeeeeeeeecccc
def w10:=0xaaaaaaaaaaaa0000
def w11:=0xaaaaaaaa
def w12:=0xff00ff00ff000000
def w13:=0xfcfcfcfcfcfcfcfc
def w14:=0xa0a0a0a0
def w15:=0xf0f0f0f0f0f00000
def w16:=0xa0a0a0a0a0a00000
def w17:=0x5555555555550000
def w18:=0x5f5f5f5f5f5f0000
def w19:=0x505050505050f0f0
def w20:=0xaaaa0000aaaa0000
def w21:=0xfff0fff0fff0000
def w22:=0xff000000ff000000
def w23:=0xececececececcccc
def w24:=0xa8a8a8a8a8a8a8a8
def w25:=0x5050505050505050
def w26:=0xf000f000f0000000
def w27:=0xfc00fc00fc00fc00
def w28:=0xeeeeeeeeeeeeeeee
def w29:=0x2222222222222222
def w30:=0xfffffffff000f000
def w31:=0xf000f000f000f00
def w32:=0xf0f0f0f050505050
def w33:=0xf0f0f0f0
def w34:=0xa0a0a0a0a0a0f0f0
def w35:=0x3030303030303030
def w36:=0xaaa0aaa0aaa0aaa
def w37:=0xecececececececec
def w38:=0x5757000057570000
def w39:=0xfaaafaaafaaafaaa
def w40:=0xffffffffff000000
def w41:=0x1010101010103030
def w42:=0xf0f0f0f0f0000000
def w43:=0xaa00aa00aa00aa00
def w44:=0xf000f000f0f0f0
def w45:=0xfcfc0000fcfc
def w46:=0xf0000000f000000
def w47:=0xf0f00000f0f0000
def w48:=0xeeeeeeeeeeee0000
def w49:=0xaaaa0000aaaa
def w50:=0x2020202020202020
def w51:=0xaaaa
def w52:=0xf8f8f8f8f8f8f8f8
def w53:=0xeeeecccc
def w54:=0xeecceecceecceecc
def w55:=0xc0c0c0c0c0c0c0c
def w56:=0x444444444444cccc
def w57:=0xc0c0c0c0c0c0c0c0
def w58:=0xfcfcfc00fcfcfc
def w59:=0xffffffffa0a0a0a0
def w60:=0xa0a0a0a0a0a0a0a
def w61:=0x8888888888888888
def w62:=0xf0a0f0a0f0a0a0a0
def w63:=0xfcccfcccfccccccc
def w64:=0xffffaaaaffffaaaa
def w65:=0xffffffffffffaaaa
def w66:=0xaaaaaaaaaa000000
def w67:=0xffa80000ffa80000
def w68:=0x555555555555aaaa
def w69:=0xafafafafafaf0000
def w70:=0xffffffff55550000
def w71:=0xa0a00000a0a0
def w72:=0xfcfc0000fcfc0000
def w73:=0xff005500ff005500
def w74:=0xffffffff50505050
def w75:=0x5050505050500000
def w76:=0xaaaaaaaaa000a000
def w77:=0xfeeefeeefeeecccc
def w78:=0xfcccfcccfcccfccc
def w79:=0xffffa0a0ffffa0a0
def w80:=0xffffffffffffa0a0
def w81:=0xffccffccffcccccc
def w82:=0xa0a0
def w83:=0x2222222222220000
def w84:=0xa8a80000a8a80000
def w85:=0xe0e0e0e0e0e0c0c0
def w86:=0xe0e0e0e0e0e0e0e0
def w87:=0xffffffff5050f0f0
def w88:=0xa0a0f0f0
def w89:=0x3ff000003ff0000
def w90:=0x50f050f050f050f0
def w91:=0xf0f0f0f010103030
def w92:=0xfaaafaaafaaaaaaa
def w93:=0xfc000000fc000000
def w94:=0xffffffff0000a0a0
def w95:=0xa000a000a000a000
def w96:=0xf0f0f0f0f0f0a0a0
def w97:=0xfafafafafafafafa
def w98:=0xaa00aa00aa00aa
def w99:=0xffffffff5f5f0000
def w100:=0xff000000ff0000
def w101:=0x1111111111110000
def w102:=0x4444444444444444
def w103:=0x5454fcfc5454fcfc
def w104:=0xcfcccfcccfcccfcc
def w105:=0xf000faaaf000faaa
def w106:=0xf0f05050f0f05050
def w107:=0xf8f80000f8f80000
def w108:=0xfaaafaaafaaa0000
def w109:=0xffffffffaaaaaaaa
def w110:=0xa0a0a0a0aaaaaaa
def w111:=0xaaa0aaa0aaaaaaa
def w112:=0x4c4c4c4c4c4ccccc
def w113:=0x5500ff005500ff00
def w114:=0x5f005f005f005f00
def w115:=0xffa8ffa8ffa8ffa8
def w116:=0xffaaffaaffaaaaaa
def w117:=0xfff0f0f0fff0f0f0
def w118:=0xfffffffff0000000
def w119:=0xffff0000
def w120:=0x5050505050f0f0f0
def w121:=0xc8c8c8c8c8c8c8c8
def w122:=0xccfcccfcccfcccfc
def w123:=0xffaaff00ffaaff00
def w124:=0xffffffffffffcccc
def w125:=0xf0f0f0
def w126:=0xaaa0aaa
def w127:=0xffffaaaa
def w128:=0xff000000ff00
def w129:=0x3232323232323232
def w130:=0xa800ff00a800ff00
def w131:=0xf0f0f0f0a0a0a0a0
def w132:=0xfafaf0f0fafaf0f0
def w133:=0xffffffff0000aaaa
def w134:=0xf000f000f000f0
def w135:=0xff00ff00ff0000
def w136:=0x707000007070000
def w137:=0x3333333333330000
def w138:=0xa0a0a0a0a0000000
def w139:=0xa0a0a0a0a0a08080
def w140:=0xaaa0aaa0aaa0aaa0
def w141:=0xaaaaaaaaaaaa0a0a
def w142:=0xeeeeeeeeeeeecece
def w143:=0xf0f0f0f0f0f05050
def w144:=0xff00ff00ff005500
def w145:=0xfff0fff0fff0fff0
def w146:=0xaaaa0000
def w147:=0xffff0000a0a0
def w148:=0xa800a800a800a8
def w149:=0x3333333333332222
def w150:=0x5700000057000000
def w151:=0xeccceccceccceccc
def w152:=0xeeeeeeeeeecccccc
def w153:=0xf000f000faaafaaa
def w154:=0xf0f0a0a0f0f0a0a0
def w155:=0xff005f00ff005f00
def w156:=0xececcccc
def w157:=0xfc00fc00fc00fc
def w158:=0x5500550055005500
def w159:=0x5700570057005700
def w160:=0xdcdcdcdcdcdcfcfc
def w161:=0xeeeceeeceeeceeec
def w162:=0xf000f000f000faaa
def w163:=0xfaaafaaafaaaf000
def w164:=0xff57fc00ff57fc00
def w165:=0xfaaafaaa
def w166:=0x3222322232223222
def w167:=0x3333000033330000
def w168:=0x5454545454545454
def w169:=0x555500005555aaaa
def w170:=0xaa000000aa000000
def w171:=0xaaaaaaaaaa0a0a0a
def w172:=0xafa8afa8afa8afa8
def w173:=0xcfcfcfcfcfcf0000
def w174:=0xdfdfdfdfdfdf0000
def w175:=0xf000ff00f000ff00
def w176:=0xf0ff0000f0ff0000
def w177:=0xffff0000ffffaaaa
def w178:=0xffffa0a0
def w179:=0xaa000000aa0000
def w180:=0x5f5f5f5f5f5fa0a0
def w181:=0xaaaaaaaaaaaa8888
def w182:=0xaaaaaaaaaaaaa000
def w183:=0xfaf0faf0faf0faf0
def w184:=0xfca8fc00fca8fc00
def w185:=0xff000300ff000300
def w186:=0xffa8a8a8ffa8a8a8
def w187:=0xffffccccffffcccc
def w188:=0xecececec
def w189:=0xffff0000aaaa
def w190:=0xaaff0000aaff00
def w191:=0xe0e0e0e0e0e0e0e
def w192:=0xf0a0f000f0a0f00
def w193:=0xf0f0f000f0f0f00
def w194:=0x1111111111112222
def w195:=0x2333233323332222
def w196:=0x3020302030202020
def w197:=0x3333333333332020
def w198:=0x4c4c4c4c4c4c4c4c
def w199:=0x5000500050005000
def w200:=0xa000a000a000aaaa
def w201:=0xa0f0a0f0a0f0a0f0
def w202:=0xaaaa00aaaaaa00aa
def w203:=0xaf00af00af00af00
def w204:=0xafa80000afa80000
def w205:=0xceeeceeeceeeceee
def w206:=0xeeeececeeeeecece
def w207:=0xefefefefefef0000
def w208:=0xf0a0f0a0f0000000
def w209:=0xf0a0f0a0f0a0f0a0
def w210:=0xfcecfcecfcececec
def w211:=0xff00ff00ff005f00
def w212:=0xffa0ffa0ffa0ffa0
def w213:=0xffffffff10103030
def w214:=0xa0a00000
def w215:=0xf0f00000f0f0
def w216:=0x57000000570000
def w217:=0xaaa0aaa0aaa0000
def w218:=0x3300330033003300
def w219:=0x3322332233223322
def w220:=0x3c3c3c3c3c3c3c3c
def w221:=0x5a5a5a5a5a5a5a5a
def w222:=0x6666666666666666
def w223:=0x8a8a8a8a8a8a8a8a
def w224:=0xa800a800a800a800
def w225:=0xaaaa0a0aaaaa0a0a
def w226:=0xafffafffafffaaaa
def w227:=0xeaeaeaeaeaeaeaea
def w228:=0xff570000ff570000
def w229:=0xffffffff50500000
def w230:=0xfffffffffffff000
def w231:=0xeeeeeeee
def w232:=0xf0a0f000f0a0f0
def w233:=0xfff0fff0fff0aaa
def w234:=0x1010101010101010
def w235:=0x2020202020200000
def w236:=0x3300000033000000
def w237:=0x5555000055550000
def w238:=0x88aa88aa88aa88aa
def w239:=0xa0aaa0aaa0aaa0aa
def w240:=0xaaaa0202aaaa0202
def w241:=0xaaaaaa00aaaaaa00
def w242:=0xaaaaaaaa00002222
def w243:=0xaaaaaaaaa0000000
def w244:=0xcececececececece
def w245:=0xcfffcfffcfffcccc
def w246:=0xd0d0d0d0d0d0d0d0
def w247:=0xdcdcdcdcdcdcdcdc
def w248:=0xdfdfdfdfdfdfcccc
def w249:=0xe4e4e4e4e4e4cccc
def w250:=0xecfcecfcecfcecfc
def w251:=0xefccefccefccefcc
def w252:=0xf000f000f000a000
def w253:=0xf050f050f050f050
def w254:=0xf0f0f0f00000a0a0
def w255:=0xf0fff0f0f0fff0f0
def w256:=0xf2f2f2f2f2f2f2f2
def w257:=0xf3f0f3f0f3f0f3f0
def w258:=0xf500f500f500f500
def w259:=0xf8a8ffa8f8a8ffa8
def w260:=0xfcfcfcfcfcfccccc
def w261:=0xfeeefeeefeee0000
def w262:=0xfeeefeeefeeefccc
def w263:=0xff00ff00ff00aa00
def w264:=0xff00ff00ffaaaaaa
def w265:=0xff030000ff030000
def w266:=0xff550000ff550000
def w267:=0xff57ff00ff57ff00
def w268:=0xffa0ffa0ffa0a0a0
def w269:=0xffa80300ffa80300
def w270:=0xffccccccffcccccc
def w271:=0xffffffff5f5fa0a0
def w272:=0xffffffffff00ff00
def w273:=0xf0f0
def w274:=0xaaaaaaa
def w275:=0xaaaa0a0a
def w276:=0xf0f0a0a0
def w277:=0x54fcfc0054fcfc
def w278:=0xa000a000a000a0
def w279:=0x700ff000700ff00
def w280:=0xa000a000a000a00
def w281:=0xa0a0a0a0a0aaaaa
def w282:=0xf0800000f080000
def w283:=0xf0f0f0fafaf0000
def w284:=0xff00ff00ff00ff0
def w285:=0x3000300030003000
def w286:=0x5057000050570000
def w287:=0x5555555550005000
def w288:=0x5555555555555000
def w289:=0x55ff000055ff0000
def w290:=0x5f5f5f5f50005000
def w291:=0xaa0aaa0aaa0aaa0a
def w292:=0xb0b0b0b0b0b0b0b0
def w293:=0xceeeceeeceeecccc
def w294:=0xcffccffccffccffc
def w295:=0xddddddddddddcccc
def w296:=0xeeeeeeee4e4e4c4c
def w297:=0xeeeeeeeeeeeeecec
def w298:=0xf000f000f0a0a0a0
def w299:=0xf0fcfcfcf0fcfcfc
def w300:=0xf4f4f4f4f4f4f4f4
def w301:=0xf555f555f5550000
def w302:=0xf800f800f800f800
def w303:=0xf800ff00f800ff00
def w304:=0xf8a80000f8a80000
def w305:=0xfa00f000fa00f000
def w306:=0xfa00fa00fa00fa00
def w307:=0xfafafafafaaaaaaa
def w308:=0xfc00fcfcfc00fcfc
def w309:=0xfcfcfcfcfccccccc
def w310:=0xfff00000fff00000
def w311:=0xffff5050ffff5050
def w312:=0xffffff00ffffff00
def w313:=0xffffffffcccccccc
def w314:=0xffffffffffff5050
def w315:=0xaaaaaa
def w316:=0xaaaafafa
def w317:=0xafffaaaa
def w318:=0xeeeecece
def w319:=0xeeeeecec
def w320:=0xf0f00000
def w321:=0xf0f05050
def w322:=0xfaaaaaaa
def w323:=0xfeeecccc
def w324:=0xfeeefccc
def w325:=0xffaaaaaa
def w326:=0xf0f00000a0a0
def w327:=0x30003000303030
def w328:=0xa8fcfc00a8fcfc
def w329:=0xaa00aa00aaaaaa
def w330:=0xaaaaaa00aaaaaa
def w331:=0xf000f000f00000
def w332:=0x202020202020202
def w333:=0x404040404040404
def w334:=0x44404440444cccc
def w335:=0x7ff000007ff0000
def w336:=0xa0a0a0aaaaa8a8a
def w337:=0xe0e0e0e0eeeeeee
def w338:=0xeee0eee0eee0ccc
def w339:=0xf0003000f000300
def w340:=0xf00fcfc0f00fcfc
def w341:=0xf0300000f030000
def w342:=0xf0c0c0c0f0c0c0c
def w343:=0xf0c0f0c0f0c0f0c
def w344:=0xf5f0f5f0fff0000
def w345:=0xfff0fff0fff0ccc
def w346:=0x1030103010301030
def w347:=0x1300130013001300
def w348:=0x1313131313130000
def w349:=0x1313131313132020
def w350:=0x2020202020203030
def w351:=0x2333233323332020
def w352:=0x2a2a2a2a2a2a2a2a
def w353:=0x3030303030300000
def w354:=0x3222322232220000
def w355:=0x3322332233222222
def w356:=0x4454445444544454
def w357:=0x44cc44cc44cc44cc
def w358:=0x4544454445444544
def w359:=0x500050005aaa5aaa
def w360:=0x5500550055aaaaaa
def w361:=0x5544554455444444
def w362:=0x555500005555a0a0
def w363:=0x555555555555a0a0
def w364:=0x5757fcfc5757fcfc
def w365:=0x57ff000057ff0000
def w366:=0x5f5f00005f5f0000
def w367:=0x5f5f00005f5fa0a0
def w368:=0x5f5f5f5f5f5faaaa
def w369:=0x7755000077550000
def w370:=0x88a888a888a888a8
def w371:=0x8a888a888a888a88
def w372:=0xa2a2a2a2a2a2a2a2
def w373:=0xaaaaaaaa0000a0a0
def w374:=0xaaaaaaaaaaaafafa
def w375:=0xaaaafafaaaaafafa
def w376:=0xab000300ab000300
def w377:=0xaeaeaeaeaeaeaeae
def w378:=0xaf00a800af00a800
def w379:=0xafafa8a8afafa8a8
def w380:=0xafffafffafffa0a0
def w381:=0xbabababababababa
def w382:=0xbbaa3300bbaa3300
def w383:=0xc4c4c4c4c4c4c4c4
def w384:=0xccff0000ccff0000
def w385:=0xcfdfcfdfcfdf0000
def w386:=0xe0e0e0e0e0e00000
def w387:=0xe0e0e0e0e0e0f0f0
def w388:=0xeccceccceccceeee
def w389:=0xeeeecccceeeecccc
def w390:=0xeeeeeeeee000c000
def w391:=0xeeeeeeeeeccceccc
def w392:=0xf000f000f000f0f0
def w393:=0xf000f000faaaaaaa
def w394:=0xf000f000feeefccc
def w395:=0xf0aaff00f0aaff00
def w396:=0xf0f0f0f000005050
def w397:=0xf0f0f0f050500000
def w398:=0xf0f0f0f05050f0f0
def w399:=0xf0f0f0f0f0505050
def w400:=0xf0f0fff0f0f0fff0
def w401:=0xf0faf0f0f0faf0f0
def w402:=0xf3f0f0f0f3f0f0f0
def w403:=0xf444f444f444f444
def w404:=0xf8ffa8a8f8ffa8a8
def w405:=0xfaaafaaafaaa5a0a
def w406:=0xfaf0f0f0faf0f0f0
def w407:=0xfc54fcfcfc54fcfc
def w408:=0xfcecfcecfccccccc
def w409:=0xfeeefeeef000c000
def w410:=0xfeeefeeefeeedece
def w411:=0xfefcfefcfefcfefc
def w412:=0xff005000ff005000
def w413:=0xff00f000ff005000
def w414:=0xff00fcfcff00fcfc
def w415:=0xff00ff00ff000f00
def w416:=0xff00ff00ff005000
def w417:=0xffaaffaaffaaffaa
def w418:=0xffcc0000ffcc0000
def w419:=0xffccffccffccffcc
def w420:=0xffecffecffecffec
def w421:=0xffff0000ffffa0a0
def w422:=0xfffff0f0ffff5050
def w423:=0xfffff0f0ffffa0a0
def w424:=0xfffff0f0fffff0f0
def w425:=0xffffffff0000f0f0
def w426:=0xffffffff5555a0a0
def w427:=0xa0a0a0
def w428:=0x20202020
def w429:=0x50505050
def w430:=0xafffa0a0
def w431:=0xe0e0c0c0
def w432:=0xffa0a0a0
def w433:=0xffff5050
def w434:=0x505000005050
def w435:=0x32003200320032
def w436:=0xa000a000a0a0a0
def w437:=0xec00ec00ec00ec
def w438:=0xf000f000f050f0
def w439:=0xf000f000f0a0f0
def w440:=0xfa00fa00fa00fa
def w441:=0x302030003020300
def w442:=0x302030203020302
def w443:=0x303030003030300
def w444:=0x330033003300330
def w445:=0x707fcfc0707fcfc
def w446:=0x808080808080808
def w447:=0xa0a00000a0a0000
def w448:=0xaa00aa00aa00aa0
def w449:=0xaaa00aa0aaa00aa
def w450:=0xc080c000c080c00
def w451:=0xc0c0c000c0c0c00
def w452:=0xc4c0c4c0ccccccc
def w453:=0xe0c0e0c0e0c0e0c
def w454:=0xf0a0f0a0f0a0f0a
def w455:=0xf0f0c0c0f0f0c0c
def w456:=0xfff0fff0aaa0aaa
def w457:=0x1010101010100000
def w458:=0x10101010baba3030
def w459:=0x1f1f1f1f1f1f0000
def w460:=0x2022202220222022
def w461:=0x2202220222022202
def w462:=0x2220222022202220
def w463:=0x2222000022220000
def w464:=0x3020302030203020
def w465:=0x3022302230223022
def w466:=0x3200320032003200
def w467:=0x3202320232023202
def w468:=0x3322330033223300
def w469:=0x3333330033333300
def w470:=0x4040404040404040
def w471:=0x4444444444cccccc
def w472:=0x444c444c444c444c
def w473:=0x4cec4cec4cec4cec
def w474:=0x4ecc4ecc4ecc4ecc
def w475:=0x5000500050a0a0a0
def w476:=0x5050505050507070
def w477:=0x505050505050a0a0
def w478:=0x54fcfcfc54fcfcfc
def w479:=0x5555555555000000
def w480:=0x55555555ffffaaaa
def w481:=0x5aaa5aaa5aaa5aaa
def w482:=0x5af05af05af05af0
def w483:=0x5f5f0a0a5f5faaaa
def w484:=0x5f5f5f5f5fff0000
def w485:=0x5fa05fa05fa05fa0
def w486:=0x5ff05ff05ff05ff0
def w487:=0x7070707070707070
def w488:=0x8080808080808080
def w489:=0x88aa000088aa0000
def w490:=0x88aaaaaa88aaaaaa
def w491:=0x8c8c8c8c8c8c8c8c
def w492:=0x9898989898989898
def w493:=0xa00aa00aa00aa00a
def w494:=0xa0a0a0a0a000a000
def w495:=0xa0a0a0a0a000f000
def w496:=0xa0a0a0a0a0a05050
def w497:=0xa0b0a0b0a0b0b0b0
def w498:=0xa4a4a4a4a4a4a4a4
def w499:=0xa800fcfca800fcfc
def w500:=0xaa00aaaaaa00aaaa
def w501:=0xaa88aa88aa88aa88
def w502:=0xaaaa8888aaaa8888
def w503:=0xaaaaa0a0aaaaa0a0
def w504:=0xaaaaff00aaaaff00
def w505:=0xaaf0aaf0aaf0aaf0
def w506:=0xafa0afa0afa0afa0
def w507:=0xafafafafaf000000
def w508:=0xafafafafaf000f00
def w509:=0xaff0aff0aff0aff0
def w510:=0xb0a0b0a0b0a0b0a0
def w511:=0xba00ba00ba00ba00
def w512:=0xc00cc00cc00cc00c
def w513:=0xc0d0c0d0c0d0c0d0
def w514:=0xc0f0c0f0c0f0c0f0
def w515:=0xc2c2c2c2c2c2c2c2
def w516:=0xc888c888c888c888
def w517:=0xcc00ff00cc00ff00
def w518:=0xccaaff00ccaaff00
def w519:=0xccecccecccecccec
def w520:=0xcd00cd00cd00cd00
def w521:=0xcecccecccecccecc
def w522:=0xceecceecceecceec
def w523:=0xda8ada8ada8ada8a
def w524:=0xdddddddddddd0000
def w525:=0xe0c0e0c0e0c0e0c0
def w526:=0xe0cce0cce0cce0cc
def w527:=0xe4cce4cce4cce4cc
def w528:=0xeaa8eaa8eaa8eaa8
def w529:=0xec00ec00ec00ec00
def w530:=0xec0cec0cec0cec0c
def w531:=0xec4cec4cec4cec4c
def w532:=0xececececececdcdc
def w533:=0xeeee0000eeee0000
def w534:=0xeeeeeeeeee000000
def w535:=0xeefceefceefceefc
def w536:=0xeefeeefeeefeeefe
def w537:=0xefecefecefecefec
def w538:=0xefeeefeeefeeefee
def w539:=0xefefefefef00cf00
def w540:=0xeffceffceffceffc
def w541:=0xf0005000f0005000
def w542:=0xf010f010f010f010
def w543:=0xf050f050f0505050
def w544:=0xf0aaf0aaf0aaf0aa
def w545:=0xf0f00000f0f05050
def w546:=0xf0f00000f0f0a0a0
def w547:=0xf0f0f0f000103030
def w548:=0xf0faf0faf0faf0fa
def w549:=0xf100f100f100f100
def w550:=0xf2f2f0f0f2f2f0f0
def w551:=0xf3a2f300f3a2f300
def w552:=0xf3f2f3f0f3f2f3f0
def w553:=0xf3f2f3f2f3f2f3f2
def w554:=0xf3f3f0f0f3f3f0f0
def w555:=0xf3f3f300f3f3f300
def w556:=0xf3f3f3f0f3f3f3f0
def w557:=0xf3fff0f0f3fff0f0
def w558:=0xf5f5f0f0f5f5f0f0
def w559:=0xf8000000f8000000
def w560:=0xf857ff00f857ff00
def w561:=0xf8f8f0f0f8f8f0f0
def w562:=0xfa0afa0afa0afa0a
def w563:=0xfaa0faa0faa0faa0
def w564:=0xfaaafaaafaaac888
def w565:=0xfafafafafafaaaaa
def w566:=0xfcfcfc00fcfcfc00
def w567:=0xfeeefeeefe4efc4c
def w568:=0xfefefefefefefefe
def w569:=0xff00cc00ff00cc00
def w570:=0xff00f000ff00a000
def w571:=0xff00f000ff00f000
def w572:=0xff00ff00ff00a000
def w573:=0xff00ff00ffa0a0a0
def w574:=0xff0aff0affaaaaaa
def w575:=0xff32ff32ff32ff32
def w576:=0xff54fffcff54fffc
def w577:=0xffaa0000ffaa0000
def w578:=0xffeeffeeffcccccc
def w579:=0xffffffff00005050
def w580:=0xffffffff0aaa0aaa
def w581:=0xffffffff11112222
def w582:=0xffffffffa000aaaa
def w583:=0xffffffffaaaa0a0a
def w584:=0xffffffffeeeecece
def w585:=0xfffffffff000a000
def w586:=0xfffffffff0f05050
def w587:=0xfffffffff0f0a0a0
def w588:=0xfffffffffaaafaaa

def s0_T : Nat := 7957419012188434030
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64]
def s0_QM : List Nat := [1,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w372,w1],[w0,w383]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w60,w0,w1],[w55,w0,w1],[w7,w0,w1],[w0,w57,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [1]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x1302]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2170205185142300190
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16]
def s1_QM : List Nat := [1,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_1:=[[w28,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2:=[[w29,w1,w2],[w102,w0,w2],[w0,w28,w2],[w1,w28,w2],[w28,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 5 = s1_d_2.length := rfl
def s1_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 5) (nx := s1_x_2) (decHints s1_P 5 [0x10432]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_1:=[[w1,w86],[w247,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w29,w1,w2],[w25,w1,w2],[w7,w1,w2],[w1,w28,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x1203]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7523377975159973992
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64]
def s3_QM : List Nat := [1,2,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[7,3,5,61,0,1,6,8,24,41,2,4,9,14,55,60],[49,58,59,11,13,19,27,30,38,44,46,10,15,20,21,32],[36,51,12,22,23,26,31,33,37,39,40,43,45,52,53,54],[56,57,16,17,25,29,34,35,42,47,48,50,94,18,28,62],[63,64,72,73,74,75,88,92,93,65,66,67,68,69,70,71],[76,77,78,79,80,81,82,83,84,85,86,87,89,90,91]]
def s3_d_1:=[[w191,w222],[w129,w221],[w220,w168],[w61,w86],[w492,w2],[w7,w121],[w498,w1],[w24,w57],[w0,w515]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 9 = s3_d_1.length := rfl
def s3_d_2:=[[w332,w0,w57],[w333,w7,w1],[w60,w0,w121],[w60,w377,w1],[w55,w24,w1],[w55,w0,w244],[w191,w61,w28],[w191,w0,w1],[w234,w61,w2],[w29,w0,w86],[w29,w381,w2],[w35,w24,w2],[w35,w0,w256],[w129,w7,w97],[w129,w0,w2],[w220,w0,w57],[w220,w0,w1],[w220,w0,w2],[w220,w0,w13],[w102,w1,w86],[w102,w247,w2],[w25,w121,w2],[w25,w1,w300],[w168,w57,w13],[w168,w1,w2],[w221,w7,w1],[w221,w0,w1],[w221,w1,w2],[w221,w1,w97],[w222,w61,w2],[w222,w0,w2],[w222,w1,w2],[w222,w28,w2],[w61,w7,w57],[w61,w0,w86],[w61,w1,w86],[w61,w86],[w61,w86,w28],[w61,w86,w2],[w61,w227,w2],[w61,w37,w2],[w61,w28,w2],[w7,w0,w121],[w7,w121],[w7,w121,w1],[w7,w121,w2],[w7,w121,w97],[w7,w1,w227],[w7,w1,w52],[w7,w1,w97],[w24,w0,w57],[w24,w57],[w24,w57,w1],[w24,w57,w2],[w24,w57,w13],[w24,w1,w2],[w0,w57,w37],[w0,w57,w52],[w0,w57,w13],[w0,w121,w2],[w0,w1,w86],[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 9) (nx := s3_x_1) (decHints s3_P 37 [0xb110b4170622670,0x2045a0620b1a5270,0x121e00e21e1]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 62 = s3_d_2.length := rfl
def s3_d_3:=[[w332,w0,w1,w2],[w333,w0,w1,w2],[w446,w0,w1,w2],[w60,w55,w0,w1],[w60,w25,w0,w1],[w60,w25,w1,w2],[w60,w7,w1,w2],[w60,w0,w57,w1],[w60,w0,w1,w2],[w60,w0,w1,w97],[w55,w35,w0,w1],[w55,w35,w0,w2],[w55,w7,w0,w1],[w55,w0,w57,w2],[w55,w0,w1,w2],[w55,w0,w1,w13],[w191,w0,w1],[w191,w0,w1,w28],[w191,w0,w1,w2],[w234,w0,w1,w2],[w50,w0,w1,w2],[w29,w35,w0,w2],[w29,w102,w0,w2],[w29,w102,w1,w2],[w29,w61,w1,w2],[w29,w0,w57,w2],[w29,w0,w1,w2],[w29,w0,w28,w2],[w352,w0,w1,w2],[w35,w61,w0,w2],[w35,w0,w57,w1],[w35,w0,w1,w2],[w35,w0,w2,w13],[w129,w0,w1,w2],[w129,w0,w2],[w129,w0,w2,w97],[w470,w0,w1,w2],[w102,w25,w1,w2],[w102,w61,w0,w2],[w102,w7,w1,w2],[w102,w0,w1,w2],[w102,w1,w28,w2],[w198,w0,w1,w2],[w25,w61,w1,w2],[w25,w7,w0,w1],[w25,w0,w1,w2],[w25,w1,w2,w97],[w168,w0,w1,w2],[w168,w1,w2],[w168,w1,w2,w13],[w487,w0,w1,w2],[w488,w0,w1,w2],[w61,w7,w1,w2],[w61,w0,w57,w2],[w61,w0,w1,w2],[w61,w0,w28,w2],[w61,w1,w28,w2],[w61,w28,w2],[w223,w0,w1,w2],[w491,w0,w1,w2],[w7,w0,w57,w1],[w7,w0,w1,w2],[w7,w0,w1,w97],[w7,w1,w2,w97],[w7,w1,w97],[w372,w0,w1,w2],[w24,w0,w1,w2],[w24,w1,w2],[w24,w1,w2,w13],[w0,w377,w1,w2],[w0,w292,w1,w2],[w0,w381,w1,w2],[w0,w57,w1,w2],[w0,w57,w1,w13],[w0,w57,w2,w13],[w0,w57,w13],[w0,w383,w1,w2],[w0,w121,w1,w2],[w0,w121,w2],[w0,w121,w2,w97],[w0,w1,w244,w2],[w0,w1,w246,w2],[w0,w1,w247,w2],[w0,w1,w86],[w0,w1,w86,w28],[w0,w1,w86,w2],[w0,w1,w227,w2],[w0,w1,w37,w2],[w0,w1,w28,w2],[w0,w1,w2,w256],[w0,w1,w2,w300],[w0,w1,w2,w52],[w0,w1,w2,w97],[w0,w1,w2,w13],[w0,w1,w2,w568]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 62) (nx := s3_x_2) (decHints s3_P 177 [0x5b3bbac12057b43b,0x36b6b358d7da35b4,0xcb0c7c2b74b64b0b,0x36b6b371b39493bc,0x395932c8c89b7b8b,0xb9c3b3c35b5b37ab,0x9ccec6d7bccfcfd3,0xdbdc4cadcdbcbdcb,0xac5bcced5d4b765c,0xdfbeb30f9d1dbbdd,0xb0b6c3d2d00f9b50,0x6b2b0c010b8b4d88,0x46c4d00f8d3d7d2d,0xa0d1dddeb20f1c9c,0xbd82c02a2b3cfb3c,0xb01babdcab1b5ccd,0xb5d3bfc4b7bedecd,0x3bfd88c2b7c04b94,0x86b83b2b7b5b7b6d,43]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 95 = s3_d_3.length := rfl
def s3_d_4:=[[w60,w0,w1,w2],[w55,w0,w1,w2],[w29,w0,w1,w2],[w35,w0,w1,w2],[w102,w0,w1,w2],[w25,w0,w1,w2],[w61,w0,w1,w2],[w7,w0,w1,w2],[w0,w57,w1,w2],[w0,w1,w28,w2],[w0,w1,w2,w97],[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 95) (nx := s3_x_3) (decHints s3_P 186 [0x6c0f1b51f491fa36,0xbe0f521fa1020b1b,0x1c9b17cd0f1c70f9,0x2f2cb0fbb4d88b0c,0x3c9d9c8cbb8a1f41,0xcbd0f4c6bab41f2c,0x98b0c4ccb3cad70f,0x31f522f5c4ddbb0f,0xc0ffbdcec9c8c9db,0xdc0d3eb7babb1f5c,0x6cfcdbac820bfbeb,0xdb86d5d3b00fa32f,0xc02f6c76ad3d0d2d,0xf40fec2d1debdd2,0xf1f6c7c4beb660f5,0x2b9b04b9d3d5c30f,0xb9ba0f90f80fbccb,0xbac9fc9bb6d5d3bc,0xf8d10fc1fe1fd1fb,0xb60f50f40fab7d20,0x71f81f61ffb1dfb1,0xf0f1b7bdcdcc510f,0xfd5bed410f01f11f,0xcbc4c1ca0f90f80f,0x1c2b4]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 12 = s3_d_4.length := rfl
def s3_d_5:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 12) (nx := s3_x_4) (decHints s3_P 12 [0x158b7240c00ba1b6]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w1,w256],[w244,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w60,w1,w2],[w29,w1,w2],[w1,w28,w2],[w1,w2,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [1]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [786]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1736164148113840152
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16]
def s6_QM : List Nat := [1,2,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14]]
def s6_d_2:=[[w60,w25,w1],[w55,w35,w0],[w352,w1,w2],[w129,w0,w2],[w198,w0,w2],[w168,w1,w2],[w61,w28,w2],[w24,w1,w2],[w0,w292,w1],[w0,w121,w2],[w0,w1,w246],[w0,w1,w256],[w0,w1,w300],[w0,w37,w2],[w1,w227,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 15 = s6_d_2.length := rfl
def s6_d_3:=[[w60,w0,w1,w2],[w55,w0,w1,w2],[w29,w0,w1,w2],[w35,w0,w1,w2],[w102,w0,w1,w2],[w25,w0,w1,w2],[w61,w0,w1,w2],[w7,w0,w1,w2],[w0,w57,w1,w2],[w0,w1,w28,w2],[w0,w1,w2,w97],[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 15) (nx := s6_x_2) (decHints s6_P 18 [0x3b52b2081b1a0b10,0x674923]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 12 = s6_d_3.length := rfl
def s6_d_4:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 12 [0x410b860a75392]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 7668058320836127338
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64]
def s8_QM : List Nat := [1,4,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4]]
def s8_d_1:=[[w0,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2:=[[w55,w0,w1],[w35,w0,w2],[w0,w57],[w0,w57,w1],[w0,w57,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 2 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 5 = s8_d_2.length := rfl
def s8_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 5) (nx := s8_x_2) (decHints s8_P 5 [0x10243]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 1880844493789993498
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16]
def s9_QM : List Nat := [1,4,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1:=[[w0,w292],[w227,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2:=[[w35,w0,w2],[w102,w0,w2],[w0,w57,w2],[w0,w28,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [531]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 2893606913523066920
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32]
def s10_QM : List Nat := [1,2,4,16,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1:=[[w60,w29],[w61,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2:=[[w60,w0,w1],[w29,w0,w2],[w61,w0,w2],[w7,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 4 [0x1100]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [786]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 1941081057943100144
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s9_B s9_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(1,0,1),(0,3,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,64,128,512,2048,4096]
def s11_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s11_d_3:=[[w0,w1,w2,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [6]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4:=[[w60,w0,w1,w2,w3],[w25,w0,w1,w2,w3],[w7,w0,w1,w2,w3],[w0,w1,w2,w97,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 12 [0x132040220502]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 4 = s11_d_4.length := rfl
def s11_d_5:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 4) (nx := s11_x_4) (decHints s11_P 18 [0x2e03e173980e0200,0x2e12e02]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 574780672900204538
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,3,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s12_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s12_d_3:=[[w0,w1,w548,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [6]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4:=[[w98,w0,w1,w2,w3],[w158,w0,w1,w2,w3],[w43,w0,w1,w2,w3],[w0,w1,w2,w3,w417]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 12 [0x204200251302]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 4 = s12_d_4.length := rfl
def s12_d_5:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 4) (nx := s12_x_4) (decHints s12_P 18 [0x10073983e1021e0,0x1e125e]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 1776697163244902568
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[0,1,3],false),(12297829382473034410,3,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(2,[(1,0,1)]),(1,[(0,0,2)]),(1,[(0,0,2),(0,0,1)]),(1,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(0,[(3,1,2)]),(0,[(1,0,1)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(1,[(2,0,1)]),(2,[(3,1,2)]),(0,[(0,0,2),(1,3,1)]),(0,[(2,0,1),(3,3,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,2048,4096]
def s13_QM : List Nat := [1,2,4,16,64,256,512,1024,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 18 18 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4,5,19,20,6,18,21,7,8,9,22,23],[24,29,10,25,26,27,28,31,11,12,30,35,13,14,15,16],[17,32,33,34,36,37,38]]
def s13_d_2:=[[w36,w37,w8],[w37,w8,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [8]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3:=[[w36,w199,w1,w2],[w36,w7,w1,w8],[w50,w0,w1,w8],[w29,w35,w0,w8],[w35,w0,w8,w78],[w166,w0,w8,w2],[w198,w7,w0,w8],[w223,w0,w1,w8],[w7,w0,w37,w8],[w7,w1,w8,w39],[w0,w1,w86,w8],[w0,w1,w37,w8],[w0,w151,w8,w2],[w0,w37,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 12 [0x968408486449]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 14 = s13_d_3.length := rfl
def s13_d_4:=[[w36,w0,w1,w8,w2],[w50,w0,w1,w2,w3],[w29,w35,w0,w2,w3],[w29,w0,w1,w8,w2],[w285,w0,w1,w8,w2],[w35,w7,w0,w1,w3],[w35,w0,w1,w8],[w198,w7,w0,w2,w3],[w199,w0,w1,w8,w2],[w223,w0,w1,w2,w3],[w95,w0,w1,w8,w2],[w7,w0,w1,w8],[w7,w0,w37,w2,w3],[w0,w1,w246,w2,w3],[w0,w1,w247,w2,w3],[w0,w1,w86,w2,w3],[w0,w1,w37,w2,w3],[w0,w1,w28,w8,w2],[w0,w1,w8,w2,w39],[w0,w1,w8,w2,w78],[w0,w37,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 14) (nx := s13_x_3) (decHints s13_P 73 [0x23c1ca07a0746901,0xb453ba511008b70b,0xb9b00eb5fb8b91b5,0x9b26ab88115b7cb6,0xb0bb46b00bbb405c,0x4c40b4103b014b5a,0x44cb]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 21 = s13_d_4.length := rfl
def s13_d_5:=[[w29,w0,w1,w2,w3],[w35,w0,w1,w2,w3],[w25,w0,w1,w2,w3],[w7,w0,w1,w2,w3],[w0,w1,w28,w2,w3],[w0,w1,w8,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 21) (nx := s13_x_4) (decHints s13_P 125 [0x22b112bcb0062322,0xab3362ba2b270e23,0x204b727b117b0200,0x3236c21e05b7b1e0,0xfb24e0332ceb1130,0xb111b03228b6bc8c,0xb1b04b030e00b0b1,0x7c2431e2322006,0xb5a0c5db0c311db3,0x5ac51e06b09b99cb,0x105b2e03b]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 6 = s13_d_5.length := rfl
def s13_d_6:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 6) (nx := s13_x_5) (decHints s13_P 21 [0x60021e1700a293b2,0x1104b2e1]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 12306273760625339080
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 3381691970726276846
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s15_B s7_B s7_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s15_QM : List Nat := [1,16,256,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 17220338886723170042
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s16_QM : List Nat := [1,4,256,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 12 4 16 18764998447377 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 781386458359925464
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,64,128,512,2048]
def s17_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0xafe0]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 139050760241283566
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,256]
def s18_QM : List Nat := [1,16,512,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x8e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 551699372617238440
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (1085102592571150095,4,[3,1,0],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[3,1,0],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,128,256,512,1024]
def s19_QM : List Nat := [1,2,4,16,64,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2]]
def s19_d_5:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 9 [0x1e24e1211be0]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 1925318218725464760
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,0,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true),(71777214294589695,3,[0,2,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(4,[]),(3,[]),(1,[(0,1,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(2,[(3,1,2)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(2,[(1,0,1)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,32,128,512,2048,4096]
def s20_QM : List Nat := [1,2,4,64,256,1024,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,3,2,5,4,6,12,13,14,17,8,15,16,18,19],[20,21,7,10,11,22,28,34,42,9,23,24,25,26,27,29],[30,31,32,33,35,36,37,38,39,40,41,43,44,45,46]]
def s20_d_3:=[[w90,w0,w54,w2],[w223,w43,w1,w2],[w24,w43,w1,w2],[w43,w501,w54,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [4]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 4 = s20_d_3.length := rfl
def s20_d_4:=[[w98,w35,w0,w1,w2],[w98,w0,w1,w2,w13],[w60,w35,w0,w1,w3],[w36,w0,w1,w2,w3],[w31,w35,w0,w1,w3],[w50,w0,w1,w2,w3],[w29,w35,w0,w2,w3],[w35,w7,w0,w1,w3],[w35,w43,w0,w1,w2],[w35,w0,w1,w8,w3],[w357,w43,w0,w2],[w198,w7,w0,w2,w3],[w90,w43,w0,w1,w2],[w90,w0,w1,w2,w3],[w238,w0,w1,w2,w3],[w223,w0,w1,w2,w3],[w7,w0,w1,w13,w3],[w7,w0,w37,w2,w3],[w239,w0,w1,w2,w3],[w24,w0,w1,w2,w3],[w43,w0,w1,w54,w2],[w43,w0,w1,w2,w183],[w43,w0,w1,w2,w13],[w43,w0,w54,w2],[w0,w514,w1,w2,w3],[w0,w1,w244,w2,w3],[w0,w1,w104,w2,w3],[w0,w1,w246,w2,w3],[w0,w1,w37,w2,w3],[w0,w1,w54,w2,w3],[w0,w1,w8,w13,w3],[w0,w1,w2,w78,w3],[w0,w104,w2,w3],[w0,w37,w2,w3],[w0,w54,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 4) (nx := s20_x_3) (decHints s20_P 62 [0xe4240b1480e06320,0x962033820076eb21,0x72427b20942010e4,0x9b66520b2041441b,0x9b2427b24]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 35 = s20_d_4.length := rfl
def s20_d_5:=[[w98,w0,w1,w2],[w60,w0,w1,w2,w3],[w31,w0,w1,w2,w3],[w29,w0,w1,w2,w3],[w35,w0,w1,w2,w3],[w218,w0,w1,w2,w3],[w7,w0,w1,w2,w3],[w43,w0,w1,w2],[w43,w0,w1,w2,w3],[w0,w1,w8,w2,w3],[w0,w1,w2,w13,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 35) (nx := s20_x_4) (decHints s20_P 228 [0x578b88b5e05e1010,0x2e0521120035bc30,0x3221dcc235c00295,0x30e122b51212113,0x32e032112dc55a0e,0x321120e353c00a3b,0xb30b335375b94b3b,0x3ac252112c0022b6,0xec4c305120e13121,0x50021120033fba2d,0x29c7c20104bbb0e0,0xb45e0400c28c2ab4,0x33223dfc23015b4c,0x120111e04001c252,0xd31201b02211221,0x621e1211216bdb23,0x50e38cb0506c5bb3,0x21125db3353]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 11 = s20_d_5.length := rfl
def s20_d_6:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 11) (nx := s20_x_5) (decHints s20_P 26 [0x104b5b0803b01b03,0x116ba1132b3ab307,9]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 1920814550377568936
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,6,[0,2,3],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s9_B s9_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,6,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(2,[(1,0,1)]),(0,[(0,1,2)]),(3,[(1,0,1)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2),(0,0,1)]),(0,[(0,1,2),(0,0,2)]),(0,[(1,1,2),(0,1,2)]),(0,[(1,0,1),(0,3,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(0,0,1),(0,3,2)]),(0,[(0,1,2),(2,0,3)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,1,2),(0,0,3)]),(0,[(2,1,2),(0,0,2)]),(0,[(3,1,2),(0,0,1)]),(0,[(1,1,2)]),(0,[(0,0,1),(3,3,2)]),(0,[(0,0,2),(3,3,1)]),(0,[(2,0,1),(0,1,2)]),(0,[(2,0,1),(3,3,2)]),(0,[(2,0,2),(0,1,2)]),(0,[(2,0,2),(3,3,1)]),(0,[(3,0,1),(3,3,2)]),(0,[(3,0,2),(3,3,1)]),(2,[(3,1,2)]),(0,[(2,1,2),(3,3,0)]),(0,[(3,1,2),(3,3,0)]),(3,[(3,1,2)]),(0,[(2,1,2),(3,1,2)]),(1,[(2,0,1)]),(1,[(2,0,2)]),(2,[(3,0,1)]),(3,[(3,0,1)]),(0,[(0,0,1),(1,3,2)]),(0,[(0,0,1),(2,3,2)]),(0,[(0,0,2),(1,3,1)]),(0,[(0,0,2),(2,3,1)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,5,7,9,11,12],[0,1,2,4,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32,128,512,2048,4096]
def s21_QM : List Nat := [1,2,4,16,64,256,1024,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 51 51 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,124,9,10,11,12,13,14],[15,16,17,52,57,51,54,56,18,19,22,55,20,21,23,58],[60,81,53,61,62,64,111,119,26,27,28,69,75,80,82,83],[85,96,118,30,31,32,33,34,35,36,37,59,63,65,66,68],[71,73,74,76,77,78,79,84,86,89,92,93,95,105,107,113],[115,116,117,38,67,70,72,87,88,90,94,97,98,99,104,106],[108,110,114,121,123,125,126,24,25,29,39,40,91,100,101,102],[103,109,112,120,122,131,132,135,143,144,148,158,41,42,128,129],[130,134,137,138,140,141,142,147,149,151,153,154,155,156,162,169],[170,171,174,175,176,43,44,45,46,47,48,49,50,127,133,136],[139,145,146,150,152,157,159,160,161,163,164,165,166,167,168,172],[173,177,178,179]]
def s21_d_1:=[[w528,w8],[w161,w403]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_1 : LevelN true s21_T 1 s21_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 0) rfl rfl (by decide +kernel)
def s21_x_1 := toC16 s21_d_1
theorem s21_n_1 : 2 = s21_d_1.length := rfl
def s21_d_2:=[[w36,w161,w8],[w102,w161,w8],[w140,w516,w8],[w140,w1,w403],[w0,w522,w8],[w0,w540,w8],[w161,w8,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 2) (nx := s21_x_1) (decHints s21_P 4 [0xab8bab8b]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 7 = s21_d_2.length := rfl
def s21_d_3:=[[w98,w0,w37,w8],[w134,w0,w251,w2],[w444,w0,w1,w8],[w60,w0,w54,w8],[w448,w0,w1,w8],[w36,w199,w1,w145],[w36,w90,w1,w3],[w36,w114,w1,w2],[w36,w140,w1,w8],[w36,w151,w2,w3],[w36,w37,w8,w3],[w36,w37,w2,w3],[w36,w54,w8,w2],[w36,w54,w2,w3],[w31,w0,w250,w3],[w284,w0,w512,w8],[w284,w0,w294,w8],[w346,w0,w54,w8],[w347,w0,w37,w8],[w462,w0,w1,w8],[w465,w0,w8,w2],[w467,w0,w8,w3],[w166,w0,w8,w145],[w102,w140,w1,w8],[w472,w140,w0,w8],[w356,w43,w122,w2],[w357,w0,w8,w183],[w358,w7,w104,w3],[w198,w0,w8,w212],[w473,w0,w2,w3],[w474,w0,w2,w3],[w90,w0,w54,w8],[w481,w1,w2,w3],[w482,w0,w1,w3],[w114,w0,w37,w8],[w485,w0,w1,w2],[w486,w0,w1,w8],[w61,w140,w1,w8],[w370,w43,w122,w2],[w371,w7,w104,w3],[w493,w0,w1,w8],[w7,w0,w54,w8],[w7,w0,w537,w3],[w201,w0,w104,w3],[w43,w0,w37,w8],[w43,w0,w535,w2],[w140,w0,w161,w8],[w140,w1,w8,w39],[w0,w203,w122,w2],[w0,w509,w1,w8],[w0,w510,w122,w3],[w0,w511,w104,w2],[w0,w1,w294,w8],[w0,w1,w161,w8],[w0,w1,w8,w563],[w0,w294,w8],[w0,w526,w2,w3],[w0,w527,w2,w3],[w0,w530,w2,w3],[w0,w531,w2,w3],[w0,w151,w8,w145],[w0,w151,w2,w3],[w0,w37,w8,w212],[w0,w37,w8,w420],[w0,w37,w542,w3],[w0,w37,w253,w3],[w0,w250,w8,w3],[w0,w54,w8,w183],[w0,w54,w8,w411],[w0,w54,w2,w549],[w0,w54,w2,w258],[w0,w161,w8],[w0,w251,w8,w2],[w151,w2,w39,w3],[w37,w8,w39,w3],[w54,w8,w2,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 7) (nx := s21_x_2) (decHints s21_P 22 [0x68bbb681fab0c81f,0xb68618bcb7c9b661,0xab9b8]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 76 = s21_d_3.length := rfl
def s21_d_4:=[[w435,w129,w0,w2,w3],[w278,w114,w0,w1,w2],[w278,w0,w37,w2,w3],[w98,w60,w0,w1,w8],[w98,w114,w0,w1,w2],[w98,w7,w0,w1,w8],[w98,w0,w1,w2,w258],[w98,w0,w37,w2,w3],[w437,w0,w37,w2,w3],[w134,w114,w0,w1,w2],[w134,w43,w0,w54,w2],[w134,w0,w203,w1,w2],[w134,w0,w37,w2,w3],[w134,w0,w54,w2],[w442,w219,w0,w2,w3],[w280,w90,w0,w1,w3],[w280,w0,w54,w2,w3],[w60,w90,w0,w1,w3],[w60,w43,w0,w1,w8],[w60,w0,w1,w253,w3],[w60,w0,w54,w2,w3],[w36,w199,w1,w2,w3],[w36,w25,w1,w2,w3],[w36,w158,w1,w2,w3],[w36,w95,w1,w2,w3],[w36,w7,w1,w8,w3],[w36,w7,w1,w2,w3],[w36,w43,w1,w8,w2],[w36,w43,w1,w2,w3],[w36,w0,w1,w8,w145],[w36,w0,w1,w2,w3],[w453,w0,w54,w2,w3],[w31,w90,w0,w1,w3],[w31,w7,w0,w37,w3],[w31,w201,w0,w1,w3],[w31,w0,w37,w3],[w31,w0,w54,w2,w3],[w284,w0,w1,w8],[w346,w0,w54,w2,w3],[w347,w0,w37,w2,w3],[w460,w0,w104,w2,w3],[w461,w0,w122,w2,w3],[w285,w0,w122,w2,w3],[w285,w0,w104,w2,w3],[w464,w219,w0,w2,w3],[w466,w129,w0,w2,w3],[w166,w0,w8,w2,w3],[w129,w0,w520,w2,w3],[w129,w0,w2,w3,w575],[w219,w0,w513,w2,w3],[w219,w0,w2,w553,w3],[w356,w0,w122,w2,w3],[w358,w0,w104,w2,w3],[w199,w0,w1,w8,w145],[w25,w291,w1,w2,w3],[w25,w0,w122,w2,w3],[w90,w95,w0,w1,w3],[w90,w7,w0,w1,w3],[w90,w43,w0,w1,w8],[w90,w0,w1,w8,w3],[w90,w0,w1,w2,w3],[w90,w0,w54,w2,w3],[w158,w239,w1,w2,w3],[w158,w0,w104,w2,w3],[w114,w95,w0,w1,w2],[w114,w7,w0,w1,w8],[w114,w43,w0,w1,w2],[w114,w0,w1,w8,w2],[w114,w0,w1,w2,w3],[w114,w0,w37,w2,w3],[w370,w0,w122,w2,w3],[w371,w0,w104,w2,w3],[w95,w0,w1,w8,w145],[w95,w0,w1,w2,w3],[w95,w0,w1,w2,w212],[w95,w0,w1,w183,w3],[w95,w0,w151,w2,w3],[w95,w0,w37,w2,w3],[w95,w0,w54,w2,w3],[w95,w1,w2,w39,w3],[w7,w43,w0,w1,w8],[w7,w291,w1,w2,w3],[w7,w0,w506,w1,w3],[w7,w0,w1,w8,w212],[w7,w0,w1,w253,w3],[w7,w0,w519,w2,w3],[w7,w0,w122,w2,w3],[w7,w0,w104,w3],[w7,w0,w151,w2,w3],[w7,w0,w37,w8,w3],[w7,w0,w54,w2,w3],[w7,w1,w8,w39,w3],[w239,w43,w1,w2,w3],[w201,w0,w1,w8,w3],[w201,w0,w250,w2,w3],[w43,w0,w505,w1,w2],[w43,w0,w1,w8,w183],[w43,w0,w1,w2,w258],[w43,w0,w122,w2],[w43,w0,w521,w2,w3],[w43,w0,w104,w2,w3],[w43,w0,w151,w2,w3],[w43,w0,w37,w2,w3],[w43,w0,w54,w8,w2],[w43,w1,w8,w2,w39],[w140,w0,w1,w8],[w140,w0,w161,w2,w3],[w0,w203,w1,w8,w2],[w0,w203,w251,w2,w3],[w0,w1,w8,w544,w2],[w0,w1,w8,w562,w3],[w0,w1,w8,w39,w145],[w0,w122,w536,w2,w3],[w0,w104,w538,w2,w3],[w0,w525,w54,w2,w3],[w0,w529,w37,w2,w3],[w0,w151,w8,w2,w3],[w0,w151,w2,w3],[w0,w37,w8,w2,w3],[w0,w37,w8,w3],[w0,w37,w2,w3,w212],[w0,w37,w2,w3,w420],[w0,w250,w2,w3],[w0,w54,w8,w2],[w0,w54,w8,w2,w3],[w0,w54,w2,w183,w3],[w0,w54,w2,w411,w3],[w0,w161,w2,w3],[w0,w251,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 76) (nx := s21_x_3) (decHints s21_P 284 [0x60ab10161f62fd0f,0x8b22f6d51f4ab61f,0x2fc0f4b0e83b63fa,0x4dbb82f80bb182f5,0x4c9c08c4c9b5c0cb,0xfcb10c9bac010f,0xe620ff1f01f83f5,0x1f13f0c4b31f0b3b,0xf1130f7c42f53f9,0xb16b60f24f24f0d4,0x2b180f1b233f1b27,0x2f2cb23fa0f43f2b,0x13d89b103d109b02,0xd64c1005d24c0f1f,0x3fc1f5bbce1fe0f5,0xc2d9c35cc0fd0f37,0xf0f011f14d96ca,0x42061fb0f41f01f1,0xfe1ffc01f11a5fa3,0xfc5f65d41fa34a0,0x7d6d231071f0a2ff,0xfec6d220182f90f,0x5f635b5f0b3580fe,0xf11b2f3d7d0b11fd,0x21f1da1f93f32f02,0xf300f12f70fd1f0c,0x1b1f150f31092f02,0xc2ec121f60f5b12f,0xca2f669cabc5c91f,0x41f660d72fab11f8,0xf71faa6a72fa66a,0xfccbbf0f10fb2f2,0xb880b7d88ac0b884,0x6693f86dc680bcc0,0x8b92f0b0b]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 129 = s21_d_4.length := by decide +kernel
def s21_d_5:=[[w278,w7,w0,w1,w2,w3],[w98,w60,w0,w1,w2,w3],[w98,w7,w0,w1,w2,w3],[w98,w0,w1,w8,w2],[w134,w25,w0,w1,w2,w3],[w134,w7,w0,w1,w2,w3],[w134,w43,w0,w1,w2],[w440,w0,w1,w2],[w280,w43,w0,w1,w2,w3],[w60,w43,w0,w1,w2,w3],[w60,w0,w1,w8,w3],[w36,w0,w1,w8,w2,w3],[w36,w0,w1,w2,w3],[w31,w158,w0,w1,w2,w3],[w31,w7,w0,w1,w3],[w31,w43,w0,w1,w2,w3],[w454,w0,w1,w3],[w129,w0,w2,w3],[w219,w0,w2,w3],[w199,w0,w1,w8,w2,w3],[w25,w0,w1,w8,w2,w3],[w90,w43,w0,w1,w2,w3],[w90,w0,w1,w2,w3],[w158,w0,w1,w8,w2,w3],[w114,w7,w0,w1,w2,w3],[w114,w0,w1,w2,w3],[w95,w7,w0,w1,w2,w3],[w95,w43,w0,w1,w2,w3],[w95,w0,w1,w8,w2,w3],[w95,w0,w1,w2,w3],[w7,w43,w0,w1,w2,w3],[w7,w0,w1,w8,w2,w3],[w7,w0,w1,w8,w3],[w7,w0,w1,w2,w3,w212],[w7,w0,w37,w2,w3],[w239,w0,w1,w2,w3],[w201,w0,w1,w2,w3],[w43,w0,w1,w8,w2],[w43,w0,w1,w8,w2,w3],[w43,w0,w1,w2,w183,w3],[w43,w0,w54,w2,w3],[w291,w0,w1,w2,w3],[w140,w0,w1,w2,w3],[w0,w203,w1,w2,w3],[w0,w1,w8,w2,w39,w3],[w0,w1,w8,w145],[w0,w1,w253,w2,w3],[w0,w1,w209,w2,w3],[w0,w1,w209,w3],[w0,w1,w2,w258,w3],[w0,w1,w2,w306],[w0,w1,w2,w306,w3],[w0,w122,w2,w3],[w0,w104,w2,w3],[w0,w37,w2,w3],[w0,w54,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 129) (nx := s21_x_4) (decHints s21_P 822 [0xf5f7cc3f446fb3f9,0x9b2a1f1126c18b2,0x2eb4cc3f19112bb0,0x12c6f22cd4b2cb0c,0x221ecdbbcb00112,0x9c21c42f21f002bc,0xf3b474fb3f090021,0xec20076f25c21b10,0xacec8c224b0e2d4f,0x1e11e21e011ecec,0xf3f586fd3f91e15e,0xf2912130f116f91f,0x3b10d40f1db50ff3,0xd000e121d6f11ad,0xf1d21120111eadbb,0x3c391d2da0f80fb1,0xf3c3c1001200233c,0x1e3c70fb0f60f90,0x5d12c72f41f001cc,0xe184ffc10036f12,0xfcfcd0ffcc0f113b,0x4b5e4fd3f0900122,0xe05e11e04d12bc1f,0xb22f6d1e11e01e25,0x11f1e01e17e012fa,0x27e01e223f20f33f,0x32fb1f004fe3f91e,0x1160f004f23b9020,0x63f30f31f9d73f20,0x10931f39d9d32002,0xd62f9d9d40f52f01,0x270f04be3f190104,0x61f8b51f8d83f102,0x1f011038d8d31001,0x25c7d8d8d0c71f95,0xffb34f52f456f90f,0x71f596fb0f151fa2,0x727f31fb2ffb44f,0xc1d92f1d54f7d62f,0x33fbfb37ffb26f36,0x191efbcc51fbc31f,0xf14a4f71f25f4f12,0x7d20209745fa3f52,0xb55f3b94f2e190f0,0x1f0e264f020203b3,0x3bcba3f080fb4f06,0xcc2a2fe5f65f111e,0xf34faa344661064f,0x94fa4a66a83f7c65,0x110303f03f311c0f,0xf141fd3f11cc0090,0x57ffd66f31e01103,0x1e0cc1190033fdfd,0x4b05f225de3ffdfd,0x1c4f010104b4b75f,0xa3f0a0f15f063f0e,0x109785f221e4b0d,0x6f95f0e2b0f062f1,0x558820c4fbc1b2f0,0xe0b73f91f95f44f3,0x3228c05f0b50b880,0x110bc0093f2ff2f,0x1122f2f0e221fb3f,0x33dcdc77fdca6f3,0x12211dcdc0220011,0xfedb6f35e01125f2,0xd00bc11933eded87,0xfb4f054f9c04fede,0xb2135f126c02f715,0xf132f2d35f92f1e5,0xf15b2e11e5b1e125,0xd3a1fc3f06c091d1,0x2100122dd20edd3d,0x21002e7b37b37e02,0x95e21e7bbe01e212,0x3bd3bd19bf3f06c0,0xe1be01e101010ebd,0xb36b37e01e11e6b1,0xfe6f82f005e12e6,0x42f81f81f74f43ff,0xe201f0e1b1e2d4f2,0x4f153f13ff6f93f7,0x72f14f14fe4f1e18,0x6443e1f1f0e2b1e1,0xa0e4a4caf4fa6644,0xf45fe1f00f47f17f,0x4f5855d0f610f655,0x7f0b8850b50f0ba,0x85f0b0e5e0f3d67f,0xc1fac8875f]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 56 = s21_d_5.length := rfl
def s21_d_6:=[[w98,w0,w1,w2,w3],[w134,w0,w1,w2,w3],[w60,w0,w1,w2,w3],[w31,w0,w1,w2,w3],[w25,w0,w1,w2,w3],[w158,w0,w1,w2,w3],[w7,w0,w1,w2,w3],[w43,w0,w1,w2,w3],[w0,w1,w8,w2,w3],[w0,w1,w2,w97,w3],[w0,w1,w2,w3,w417],[w0,w1,w2,w3,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 56) (nx := s21_x_5) (decHints s21_P 453 [0x10e230e2eb0e2522,0xc0eb0eb0e002f212,0x21eeb21e02208b07,0xf20204e2bb2eb2e,0x22331e253f1b1e2f,0xb20c11cb1e1b0e17,0x21b2e21b111b1e29,0xe1db0e141121e12,0xdb23f0e120e10e03,0x8b05c11e0110db0,0x104e18c12edb2e1,0x31e132f2b1e1d0f1,0x1e120f11e2b72e13,0x222b2b2e1ac2230f,0x30e01c3e023e12b,0x17e0f1f0e020e040,0xc150f2e1c111c1e0,0x10e030e02c3e010,0x2e2c2be0500c1f0e,0x340e1ac2270f2c22,0xf0e0331e421f45d4,0x80f1d2ab2c0f2d90,0x7c06c000e10e0404,0x1cb14d3d3e414140,0x42f513f5350e220f,0xf1e1f2da0f331e5,0xc05050e060fb1f10,0x22e5000e20e05c06,0xf9b22d1fe0f5525,0xf9c011f2db0f1e73,0xf8c114d3d0a1f10,0x3770fbb22d1fe0f5,0x2720e71710e730e7,0x11226d22e10e277,0x2e030301e18e013e,0x2f6bc2f6b40f0c2f,0x33f43f001e1010c,0x2f7b4e029e04c21e,0x2e030301e2d2f7bd,0x2f012f01e20d0d2f,0x2f5b02091f012e02,0x1f11e21e15be2fe,0xe1311e21e100e101,0x125e16d211e2f2]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 12 = s21_d_6.length := rfl
def s21_d_7:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 12) (nx := s21_x_6) (decHints s21_P 16 [0xb8c4c0c7c5c9b1e3,0xbb8b9c00f5e3cba]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 7541392648551557288
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (18374966859414961920,6,[0,1,2],false) := mkSlice (w := 8) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(18374966859414961920,6,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,5,7,11,13,14],[0,1,2,4,6,8,9,10,12,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,32,128,2048,8192,16384]
def s22_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0xafe0]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 211109453807616750
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,32,64,128,512]
def s23_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 1079191527864536826
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s24_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x5e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 1925881177268951738
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s25_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x5e0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 283168147373949934
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,256,512]
def s26_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x5e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 272471935047697352
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,128,256,512]
def s27_QM : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0xcfe0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 3224626537093409984
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,6,[1,2,3],false) := mkSlice (w := 1) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,6,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[6,7,10,11,13],[0,1,2,3,4,5,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,128,1024,2048,8192]
def s28_QM : List Nat := [1,2,4,8,16,32,256,512,4096,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0xcfe0]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 1920988273214797992
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (18446462603027742720,8,[0,1,2,3],false) := mkSlice (w := 16) s29_B s21_B s21_L (by decide +kernel)
def s29_Z : List SliceD := [(18446462603027742720,8,[0,1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,5,7,11,12,13,15,19,21,23,25,27,28],[0,1,2,4,6,8,9,10,14,16,17,18,20,22,24,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,32,128,2048,4096,8192,32768,524288,2097152,8388608,33554432,134217728,268435456]
def s29_QM : List Nat := [1,2,4,16,64,256,512,1024,16384,65536,131072,262144,1048576,4194304,16777216,67108864,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_8:=[[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x1afe0]) s29_cfg (LevelN_nil true s29_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 283444932246437802
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,24,28),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,2,4,6,16,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216,33554432]
def s30_QM : List Nat := [1,4,16,64,65536,1048576,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6:=[[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x20fe0]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 272692902525193408
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,8,[1,2,3,4],false) := mkSlice (w := 1) s31_B s21_B s21_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,8,[1,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[6,7,10,11,14,15,19,22,23,24,25],[0,1,2,3,4,5,8,9,12,13,16,17,18,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [64,128,1024,2048,16384,32768,524288,4194304,8388608,16777216,33554432]
def s31_QM : List Nat := [1,2,4,8,16,32,256,512,4096,8192,65536,131072,262144,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_8:=[[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x1efe0]) s31_cfg (LevelN_nil true s31_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def s32_T : Nat := 139311284367584992
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,8,[1,2,3,4],false) := mkSlice (w := 0) s32_B s21_B s21_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,8,[1,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,24],[0,1,2,3,4,8,12,16,20,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216]
def s32_QM : List Nat := [1,2,4,8,16,256,4096,65536,1048576,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_8:=[[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x1bfe0]) s32_cfg (LevelN_nil true s32_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 7880929982545834
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,17,21),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s33_B s12_B s12_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,19,20],[0,2,4,6,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576]
def s33_QM : List Nat := [1,4,16,64,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6:=[[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x24fe0]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 551968031411600384
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s34_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1085102592571150095,7,[3,1,4,0],false) := mkSlice (w := 0) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s34_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s34_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (2459565876494606882,6,[2,3,4],false) := mkSlice (w := 1) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (723401728380766730,6,[1,3,4],false) := mkSlice (w := 1) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (868082074056920076,4,[3,0,4],false) := mkSlice (w := 2) s34_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (1080880403494997760,4,[1,4,0],false) := mkSlice (w := 8) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_14 : SliceProp true s34_R s34_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_15 : SliceProp true s34_R s34_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_16 : SliceProp true s34_R s34_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_17 : SliceProp true s34_R s34_T (1085086035472220160,4,[3,1,0],false) := mkSlice (w := 16) s34_B s8_B s8_L (by decide +kernel)
def s34_Z : List SliceD := [(3689348814741910323,7,[0,3,2,4],false),(1085102592571150095,7,[3,1,4,0],false),(18446462603027742720,6,[0,1,2,3],false),(14757395258967641292,6,[0,2,3,4],false),(18374966859414961920,6,[1,0,2,4],false),(2459565876494606882,6,[2,3,4],false),(723401728380766730,6,[1,3,4],false),(3472328296227680304,4,[0,3,4],false),(1229782938247303441,4,[3,2,4],false),(868082074056920076,4,[3,0,4],false),(13889313184910721216,4,[0,3,4],false),(6124988953138320640,4,[1,2,4],false),(12249977906276641280,4,[1,2,4],false),(1080880403494997760,4,[1,4,0],false),(12297641735351828480,4,[1,2,3],false),(3689292520605548544,4,[0,3,2],false),(14757170082422194176,4,[0,2,3],false),(1085086035472220160,4,[3,1,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_17
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(16,[]),(11,[]),(2,[]),(13,[]),(5,[]),(6,[]),(8,[]),(3,[]),(15,[]),(4,[]),(11,[(1,0,1)]),(17,[]),(14,[]),(6,[(0,1,2)]),(9,[]),(12,[]),(7,[(0,0,2)]),(5,[(0,1,2)]),(10,[]),(14,[(1,0,1)]),(16,[(3,1,2)]),(5,[(3,0,2)]),(7,[(3,0,2)]),(6,[(3,1,2)]),(6,[(0,0,1)]),(5,[(0,0,1)]),(6,[(2,1,2)]),(8,[(0,0,2)]),(12,[(1,0,1)]),(6,[(2,0,2)]),(11,[(2,0,1)]),(6,[(0,0,2)]),(6,[(1,1,2)]),(6,[(3,0,2)]),(7,[(1,0,1)]),(13,[(0,1,2)]),(5,[(1,0,1)]),(5,[(3,1,2)]),(5,[(3,0,1)]),(5,[(0,0,2)]),(10,[(0,0,2)]),(5,[(2,1,2)]),(6,[(2,0,1)]),(9,[(0,1,2)]),(13,[(0,0,2)]),(16,[(0,1,2)]),(17,[(0,1,2)]),(7,[(1,0,1),(0,3,2)]),(5,[(1,1,2)]),(7,[(2,0,1)]),(5,[(0,1,2),(0,0,1)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(6,[(0,1,2),(0,0,1)]),(6,[(3,0,2),(0,0,1)]),(7,[(3,0,2),(1,3,1)]),(4,[(3,0,3)]),(5,[(2,0,1)]),(3,[(0,0,2)]),(8,[(0,0,1)]),(16,[(1,0,1)]),(0,[(0,1,3),(2,2,4)]),(1,[(0,0,2),(2,1,4)]),(10,[(3,0,2)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,2,1),(0,4,3)]),(5,[(3,0,2),(0,0,1)]),(3,[(2,0,2)]),(6,[(3,0,1)]),(14,[(2,0,1)]),(6,[(2,0,2),(0,1,2)]),(6,[(2,1,2),(0,1,2)]),(8,[(0,0,2),(0,0,1)]),(9,[(3,1,2)]),(1,[(0,0,2),(0,1,2)]),(1,[(0,1,0),(0,4,2)]),(1,[(0,1,0),(3,4,2)]),(6,[(0,1,2),(2,0,3)]),(1,[(0,0,2),(0,1,2),(0,0,1)]),(4,[(1,0,3)]),(8,[(2,0,1)]),(0,[(0,2,1),(3,4,3)]),(1,[(0,1,2),(0,0,1)]),(3,[(1,0,2),(0,4,3)]),(5,[(3,0,2),(0,0,2)]),(10,[(0,1,2)]),(0,[(3,1,3),(0,1,3)]),(5,[(0,0,2),(0,0,1)]),(6,[(3,0,1),(0,0,1)]),(6,[(3,0,2),(3,3,1)]),(11,[(1,0,2)]),(15,[(2,0,1)]),(0,[(3,1,2),(0,1,2)]),(0,[(3,1,3),(0,1,2)]),(0,[(3,1,3),(3,4,2)]),(5,[(0,0,1),(0,3,2)]),(5,[(0,0,1),(3,3,2)]),(5,[(0,1,2),(0,0,2)]),(5,[(1,1,2),(0,1,2)]),(5,[(3,1,2),(0,0,1)]),(5,[(3,1,2),(3,3,0)]),(6,[(0,1,2),(0,0,2)]),(6,[(2,0,2),(3,3,1)]),(6,[(3,0,2),(0,0,2)]),(6,[(3,0,2),(0,3,1)]),(6,[(3,1,2),(0,0,1)]),(8,[(2,0,2),(2,0,1)]),(0,[(0,1,3),(0,2,3),(0,1,2)]),(5,[(0,1,2),(0,0,2),(0,0,1)]),(6,[(0,1,2),(0,0,2),(0,0,1)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[10,11,12,13,14,19,21,24,25,26],[1,3,5,6,8,9,16,17,18,20,27,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [1024,2048,4096,8192,16384,524288,2097152,16777216,33554432,67108864]
def s34_QM : List Nat := [2,8,32,64,256,512,65536,131072,262144,1048576,134217728,536870912,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 111 111 8191 10 13 8192 (ofL [4504149450301441,144132782409646112]) (ofL [1152921504606846975,1152921504606846975,1023]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[1,0,2,4,5,11,6,7,12,14,3,9,13,20,17,18],[21,8,10,25,19,16,15,24,29,23,28,31,22,27,32,30],[36,34,44,48,51,113,35,115,117,41,45,46,116,118,47,111],[114,155,55,112,119,125,131,147,165,120,122,124,126,132,153,164],[54,121,133,144,145,146,149,152,154,159,166,173,181,198,38,123],[127,129,136,150,151,157,163,167,170,178,186,134,137,142,143,158],[168,171,184,185,191,235,33,43,50,56,128,135,138,139,140,141],[148,156,169,180,183,188,195,207,210,213,26,66,130,160,161,162],[172,176,179,182,189,190,192,199,200,201,202,208,214,217,61,62],[63,71,174,175,177,187,193,194,196,197,203,209,211,212,215,225],[228,233,237,240,242,37,39,57,60,65,70,77,78,205,216,222],[223,226,227,231,232,234,239,241,243,246,247,256,273,42,72,73],[76,206,218,219,236,238,244,245,249,250,255,274,276,284,64,74],[75,79,204,220,221,253,257,262,263,264,267,268,271,278,280,283],[285,83,84,85,88,90,224,229,230,248,251,252,254,258,259,266],[270,272,275,277,279,282,289,292,293,297,301,302,49,52,53,58],[68,80,81,86,87,89,260,261,265,269,281]]
def s34_d_2:=[[w45,w130,w172],[w136,w27,w67],[w38,w204,w27],[w130,w204,w13],[w303,w13,w67],[w560,w13,w6],[w304,w27,w67],[w107,w27,w67],[w107,w3,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_2 : LevelN true s34_T 2 s34_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 3 [0x1edbb60df]) s34_cfg (LevelN_nil true s34_T 1) rfl rfl (by decide +kernel)
def s34_x_2 := toC16 s34_d_2
theorem s34_n_2 : 9 = s34_d_2.length := rfl
def s34_d_3:=[[w45,w335,w24,w3],[w45,w31,w130,w24],[w45,w38,w172,w3],[w45,w24,w204,w3],[w45,w52,w3,w228],[w45,w52,w3,w67],[w45,w52,w3,w186],[w277,w282,w24,w3],[w277,w52,w3,w67],[w216,w136,w27,w6],[w216,w303,w13,w6],[w148,w279,w13,w6],[w328,w52,w3,w6],[w190,w46,w20,w13],[w58,w46,w84,w3],[w58,w46,w20,w27],[w279,w24,w27,w6],[w136,w13,w3,w67],[w136,w3,w164,w6],[w445,w38,w24,w3],[w46,w84,w27,w22],[w46,w20,w184,w22],[w31,w38,w164,w6],[w31,w24,w164,w6],[w340,w24,w22,w3],[w282,w24,w27,w67],[w47,w24,w27,w67],[w47,w24,w3,w269],[w286,w38,w27,w6],[w286,w130,w13,w6],[w150,w2,w27,w67],[w150,w2,w164,w6],[w159,w2,w164,w6],[w38,w364,w52,w3],[w38,w204,w13,w3],[w38,w172,w27,w6],[w38,w2,w27,w67],[w38,w2,w3,w269],[w38,w107,w27,w3],[w130,w172,w13,w6],[w24,w378,w27,w6],[w24,w204,w27,w6],[w24,w107,w27,w22],[w24,w404,w27,w6],[w20,w395,w13,w22],[w304,w259,w13,w3],[w304,w13,w3,w67],[w259,w27,w3,w6],[w107,w27,w115,w6],[w107,w13,w3,w228],[w107,w13,w3,w67],[w107,w13,w3,w186],[w52,w27,w67],[w52,w27,w67,w6],[w52,w27,w186,w6],[w52,w3,w164,w6],[w52,w3,w269,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 9) (nx := s34_x_2) (decHints s34_P 61 [0xb8dfbfbdb4d7cf4d,0xf8dccfb7cdbcc1dd,0x8ce2fe2f2b0d9de2,0x2f8cdb5d1ddbac0e,0x8cacdbac5ddbe2fe,0x2b81ac4d5ddb9d8c,0xcdcdb52d2d7cdc2b,0x8c9de2f58c2d8]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 57 = s34_d_3.length := rfl
def s34_d_4:=[[w45,w148,w47,w24,w3],[w45,w148,w38,w2,w3],[w45,w148,w52,w3,w6],[w45,w136,w38,w24,w3],[w45,w46,w24,w22,w3],[w45,w31,w38,w24,w3],[w45,w31,w24,w22,w3],[w45,w47,w159,w24,w3],[w45,w47,w224,w24,w3],[w45,w47,w24,w3,w115],[w45,w150,w24,w2,w3],[w45,w38,w24,w52,w3],[w45,w38,w2,w3,w115],[w45,w38,w52,w3],[w45,w365,w24,w2,w3],[w45,w130,w24,w2,w3],[w45,w24,w172,w3,w6],[w45,w24,w2,w3,w228],[w45,w24,w2,w3,w67],[w45,w24,w2,w3,w186],[w45,w24,w302,w3,w6],[w45,w24,w52,w22,w3],[w45,w52,w3,w115,w6],[w277,w24,w2,w3,w67],[w216,w136,w13,w3,w6],[w216,w38,w2,w27,w6],[w148,w107,w13,w3,w6],[w328,w24,w2,w3,w6],[w190,w55,w20,w2,w22],[w190,w46,w20,w1,w2],[w190,w20,w1,w2,w117],[w190,w20,w2,w13,w22],[w157,w46,w20,w13,w22],[w58,w46,w24,w3,w6],[w58,w46,w20,w1,w3],[w58,w46,w20,w13,w3],[w58,w46,w0,w27,w6],[w58,w46,w0,w72,w3],[w58,w31,w24,w3,w6],[w58,w31,w0,w27,w6],[w58,w84,w2,w22,w3],[w58,w24,w299,w3,w6],[w58,w24,w52,w3,w6],[w58,w20,w2,w27,w22],[w89,w31,w24,w27,w6],[w89,w31,w0,w27,w72],[w89,w24,w2,w27,w22],[w279,w24,w13,w3,w6],[w136,w38,w84,w13,w3],[w136,w38,w27,w3,w6],[w136,w13,w3,w267,w6],[w335,w24,w13,w3,w6],[w46,w103,w13,w22,w3],[w46,w113,w20,w13,w22],[w46,w84,w13,w22,w3],[w46,w24,w27,w22,w6],[w46,w20,w93,w13,w3],[w46,w20,w27,w13,w22],[w46,w20,w13,w22,w123],[w46,w240,w13,w22,w3],[w46,w0,w27,w72,w22],[w339,w24,w185,w3,w6],[w31,w103,w13,w22,w3],[w31,w38,w130,w1,w6],[w31,w38,w130,w13,w6],[w31,w38,w24,w27,w6],[w31,w38,w27,w3,w6],[w31,w38,w27,w6],[w31,w38,w13,w267,w6],[w31,w130,w24,w13,w6],[w31,w84,w27,w6],[w31,w24,w93,w27,w6],[w31,w24,w27,w22,w6],[w31,w24,w185,w3,w6],[w31,w20,w27,w13,w22],[w31,w0,w27,w72,w22],[w340,w0,w13,w22,w3],[w341,w20,w13,w3,w265],[w282,w24,w13,w3,w67],[w47,w159,w24,w27,w6],[w47,w24,w27,w115,w6],[w47,w24,w13,w3,w67],[w286,w38,w13,w3,w6],[w150,w38,w2,w27,w6],[w150,w24,w2,w27,w6],[w150,w2,w13,w3,w67],[w150,w2,w13,w267,w6],[w159,w38,w2,w27,w6],[w38,w364,w24,w2,w3],[w38,w24,w107,w13,w3],[w38,w172,w13,w3,w6],[w38,w2,w27,w115,w6],[w38,w2,w13,w3,w67],[w38,w2,w3,w164,w6],[w38,w302,w13,w3,w6],[w38,w303,w13,w3,w6],[w38,w107,w13,w3],[w38,w52,w27,w3,w6],[w499,w24,w2,w3,w6],[w84,w2,w27,w22],[w24,w378,w13,w3,w6],[w24,w204,w13,w3,w6],[w24,w172,w27,w6],[w24,w379,w27,w3,w6],[w24,w175,w27,w3,w6],[w24,w2,w27,w67],[w24,w2,w27,w67,w6],[w24,w2,w27,w186,w6],[w24,w2,w22,w414,w3],[w24,w2,w3,w164,w6],[w24,w2,w3,w269,w6],[w24,w176,w27,w6],[w24,w559,w13,w3,w6],[w24,w259,w13,w3,w6],[w24,w107,w27,w3,w6],[w24,w107,w13,w22,w3],[w24,w52,w27,w22,w6],[w24,w52,w185,w3,w6],[w24,w404,w13,w3,w6],[w20,w518,w1,w2,w22],[w20,w1,w395,w2,w22],[w20,w1,w2,w184,w22],[w20,w2,w184,w13,w22],[w20,w2,w184,w22],[w20,w132,w27,w13,w22],[w0,w175,w27,w72,w3],[w0,w299,w93,w3,w6],[w259,w13,w3,w6],[w107,w13,w3,w115,w6],[w52,w27,w115,w6],[w52,w13,w3,w228,w6],[w52,w13,w3,w67],[w52,w13,w3,w67,w6],[w52,w13,w3,w186,w6],[w132,w407,w13,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 57) (nx := s34_x_3) (decHints s34_P 434 [0xc741fd2febd2f13d,0xc10d03f2b14fd2fc,0xbc13f013d2b118da,0x80f3b0bc53f112b1,0xac7cfdb8d1012b2b,0xb1dc11dfbdb1cc5d,0xbbc1f71dc4dbbdb8,0x2b2b2d9dfbdb1dbc,0xedcdebed60fdbf2f,0x41f10d2ffd24f9af,0xd1bb0d00f2b000f0,0xdbb10f10fad7c7ca,0xfd10f9c14ad0fb1a,0xb0feb7d8af72b51f,0xdb2b7de2fdbed61f,0xdbdad0dfb2b80d4d,0x2b10fbd9c81bdfc0,0xd11bd38800f20f6d,0xdb17d5aaf2b33f20,0x23feb58b02feba0f,0xdbe2f557d70f5b5b,0xb3b558d58b81f47d,0x151355115fc15b55,0xbc12d71ffb8c03f1,0xf2b2b12ffb8c12f1,0x2f50eb23f33fdb90,0xbe2f43fdb8c51152,0x81fdb180f2b32f5e,0x8ccdebbcaca0f90f,0x2b070f22f61fcddb,0xaf2b7d60faaf2b8b,0xeb5f0febb0f2b2b8,0xe60df48f4e510b0f,0xf790f2b91f700bd,0xbc0fa0f5db5115dc,0xb1ffc51142f91f4d,0xffc48f543f5db0e5,0xdd12ffc1cd540f71,0xc1f102f32ff0f051,0x5b5bdbd0f13f153f,0x1fb0fe0f2b2b4411,0x5dd30f144f30f2b5,0xb56d8d0f1db130f1,0x48f2b52b48f5c2b2,0x8f52b52b0e52b2b5,0xb442b1552b20f5c4,0xbcbc42f0e2b63f42,0xb534fbc2be0f2e2b,0x40f55d2fbce0f55d,0xbfbcc41f24f55b1f,0x55b1f58c8ca1f55f,0x2b40f8c34f2b9d8c,0x75dc4dd44f41d8c]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_4 : 135 = s34_d_4.length := by decide +kernel
def s34_d_5:=[[w45,w148,w24,w2,w3,w6],[w45,w46,w0,w13,w22,w3],[w45,w31,w24,w3,w6],[w45,w31,w0,w13,w22,w3],[w45,w47,w24,w3],[w45,w159,w24,w2,w3,w6],[w45,w38,w24,w2,w3],[w45,w224,w24,w2,w3,w6],[w45,w24,w2,w22,w3],[w45,w24,w2,w3,w115,w6],[w45,w24,w52,w3,w6],[w128,w31,w20,w13,w3],[w216,w38,w2,w13,w3,w6],[w148,w47,w24,w13,w3,w6],[w148,w38,w2,w13,w3,w6],[w148,w52,w13,w3,w6],[w179,w47,w20,w13,w3,w6],[w179,w103,w2,w13,w3,w6],[w179,w132,w13,w3,w6],[w190,w20,w1,w2,w22],[w157,w46,w0,w13,w22,w6],[w157,w31,w20,w13,w6],[w157,w20,w2,w13,w22],[w58,w46,w0,w1,w3,w6],[w58,w46,w0,w13,w3,w6],[w58,w31,w0,w1,w3,w6],[w58,w31,w0,w13,w3,w6],[w58,w24,w2,w22,w3,w6],[w58,w24,w2,w3,w6],[w58,w20,w1,w2,w22,w3],[w58,w20,w2,w13,w22,w3],[w58,w0,w2,w93,w3,w6],[w58,w0,w2,w27,w22,w6],[w58,w0,w2,w27,w3,w6],[w58,w0,w2,w72,w22,w3],[w58,w0,w299,w13,w3,w6],[w100,w24,w2,w27,w6],[w441,w192,w20,w3,w6],[w89,w31,w0,w27,w13,w6],[w89,w31,w0,w13,w3,w6],[w89,w24,w2,w27,w3,w6],[w89,w0,w1,w2,w93,w3],[w89,w0,w1,w2,w27,w22],[w89,w0,w1,w2,w22,w3],[w89,w0,w2,w93,w13,w3],[w89,w0,w2,w27,w72,w3],[w89,w0,w2,w27,w13,w22],[w89,w0,w2,w13,w22,w3],[w89,w0,w557,w13,w3,w6],[w136,w38,w24,w13,w3,w6],[w136,w38,w13,w3,w6],[w450,w192,w20,w3,w6],[w55,w192,w20,w3,w6],[w55,w113,w20,w2,w22],[w55,w20,w2,w22,w123],[w46,w113,w20,w1,w2,w22],[w46,w24,w13,w22,w3,w6],[w46,w20,w1,w2,w22,w123],[w46,w20,w1,w13,w22,w3],[w46,w20,w1,w22,w3,w117],[w46,w20,w13,w22,w3],[w46,w20,w13,w22,w3,w6],[w46,w20,w13,w3,w6],[w46,w0,w93,w13,w3,w6],[w46,w0,w27,w13,w22,w6],[w46,w0,w72,w13,w22,w3],[w339,w0,w13,w185,w3,w6],[w31,w47,w20,w1,w22,w3],[w31,w103,w20,w13,w3,w6],[w31,w103,w13,w3,w6],[w31,w38,w24,w13,w3,w6],[w31,w38,w1,w3,w6],[w31,w38,w13,w3,w6],[w31,w84,w13,w3,w6],[w31,w24,w27,w3,w6],[w31,w24,w27,w6],[w31,w24,w13,w22,w3,w6],[w31,w20,w1,w13,w22,w3],[w31,w20,w1,w22,w3,w117],[w31,w20,w27,w13,w3,w6],[w31,w20,w27,w13,w6],[w31,w20,w13,w22,w3],[w31,w20,w13,w22,w3,w6],[w31,w202,w13,w3,w6],[w31,w240,w13,w3,w6],[w31,w0,w1,w72,w22,w3],[w31,w0,w93,w27,w13,w6],[w31,w0,w93,w13,w3,w6],[w31,w0,w27,w72,w3,w6],[w31,w0,w27,w72,w6],[w31,w0,w27,w13,w22,w6],[w31,w0,w72,w13,w22,w3],[w31,w0,w13,w185,w3,w6],[w341,w0,w13,w3,w265,w6],[w192,w20,w13,w3,w6],[w342,w20,w1,w2,w22,w3],[w47,w159,w24,w13,w3,w6],[w47,w224,w24,w13,w3,w6],[w47,w24,w27,w3,w6],[w47,w24,w13,w3,w115,w6],[w47,w170,w20,w13,w3,w6],[w47,w20,w1,w22,w3,w117],[w47,w20,w13,w22,w3],[w47,w0,w27,w72,w3],[w236,w113,w20,w1,w2,w22],[w236,w20,w1,w2,w22,w123],[w103,w84,w2,w3,w6],[w103,w170,w2,w13,w3,w6],[w103,w20,w2,w13,w22,w3],[w103,w376,w2,w13,w3,w6],[w103,w1,w2,w22,w3],[w103,w2,w13,w22,w3],[w103,w2,w13,w3,w576,w6],[w478,w20,w2,w13,w3,w6],[w113,w20,w1,w2,w13,w22],[w113,w20,w1,w2,w22,w270],[w113,w20,w1,w2,w22,w117],[w113,w20,w2,w13,w22],[w150,w38,w1,w2,w3,w6],[w150,w38,w2,w13,w3,w6],[w150,w24,w2,w13,w3,w6],[w159,w38,w2,w13,w3,w6],[w159,w24,w2,w27,w6],[w38,w224,w2,w13,w3,w6],[w38,w130,w1,w2,w3,w6],[w38,w130,w2,w13,w3,w6],[w38,w84,w2,w13,w3],[w38,w24,w2,w27,w3,w6],[w38,w24,w52,w13,w3,w6],[w38,w2,w27,w3,w6],[w38,w2,w13,w3,w267,w6],[w38,w2,w13,w3,w115,w6],[w38,w52,w13,w3,w6],[w365,w24,w2,w13,w3,w6],[w130,w24,w2,w13,w3,w6],[w84,w2,w27,w3,w6],[w84,w2,w13,w22,w3],[w84,w561,w13,w3,w6],[w84,w52,w13,w3,w6],[w84,w132,w13,w3,w6],[w24,w172,w13,w3,w6],[w24,w379,w13,w3,w6],[w24,w175,w13,w3,w6],[w24,w2,w93,w27,w3,w6],[w24,w2,w27,w22,w3,w6],[w24,w2,w27,w22,w6],[w24,w2,w27,w115,w6],[w24,w2,w308,w3,w6],[w24,w2,w13,w3,w228,w6],[w24,w2,w13,w3,w67],[w24,w2,w13,w3,w67,w6],[w24,w2,w13,w3,w186,w6],[w24,w2,w185,w3,w6],[w24,w176,w13,w3,w6],[w24,w302,w13,w3,w6],[w24,w107,w13,w3,w6],[w24,w52,w27,w3,w6],[w24,w52,w13,w22,w3,w6],[w20,w376,w2,w13,w3,w6],[w20,w1,w2,w402,w22,w3],[w20,w1,w2,w257,w22,w3],[w20,w1,w2,w93,w22,w3],[w20,w1,w2,w27,w22],[w20,w1,w2,w27,w22,w3],[w20,w1,w2,w184,w3,w6],[w20,w1,w2,w13,w22,w123],[w20,w1,w2,w22,w123,w270],[w20,w1,w2,w22,w123,w117],[w20,w1,w305,w13,w3,w6],[w20,w1,w132,w13,w22,w3],[w20,w2,w551,w3,w6],[w20,w2,w552,w3,w6],[w20,w2,w93,w13,w22,w3],[w20,w2,w27,w13,w22],[w20,w2,w27,w13,w22,w3],[w20,w2,w407,w13,w3,w6],[w20,w2,w184,w13,w3,w6],[w20,w2,w184,w3,w6],[w20,w2,w13,w22,w123],[w20,w2,w13,w3,w265],[w20,w401,w13,w3,w6],[w20,w176,w13,w3,w6],[w20,w255,w13,w3,w6],[w20,w305,w13,w3,w6],[w20,w406,w13,w3,w6],[w20,w132,w27,w13,w3,w6],[w20,w132,w13,w22,w3],[w240,w2,w13,w22,w3],[w0,w175,w27,w13,w3,w6],[w0,w175,w72,w13,w3],[w0,w2,w27,w72,w22],[w0,w2,w27,w72,w22,w3],[w0,w2,w13,w22,w414,w3],[w0,w176,w27,w13,w6],[w382,w1,w2,w22,w3],[w52,w13,w3,w115,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 135) (nx := s34_x_4) (decHints s34_P 2033 [0xacf2f0bb17db013f,0x5b1cc8d1fa5f4d8d,0x172f5b5b0e65b0e1,0xd0e5b1e1bb1151f1,0x101dc1535bdc5b1,0xded9d3d5e12b117e,0xf1bb7b6fb6f02d4,0x5d12b3e0c4f02d06,0xb00febfd10f60f11,0x6f1d3d8d41f2be,0x8f2e09dad0bb178b,0x3d60f14f2b20f008,0xf07db00dc3d1cc11,0x61fed1bb41f70f99,0xf2b2b1e12b0e42b0,0x2b2bac70f1bb1156,0xf1e12b1bd00f2bfd,0xb0b0e5850e82b20,0xc01ceb55b555b558,0xb13d71fdb03ff5f1,0xd2f7d6c1c4d7d2f8,0xf7578b8b78b78ddb,0x2f55d2f12f5577c7,0x765f4c3b2b996acd,0x2b55779757c8f797,0x1b1b1e20e01b552b,0x3f43f23f22f1b1e2,0xb553b53b532f30d3,0x50e02e55b53b55b3,0xf3bb32f5c00c005,0x53fcda0f80f11bb9,0xf0014b81fb0f1133,0xe1c0f4480f17f91,0xf0017f30f110017f,0xb90f000b0e0b0f17,0x4fd0fa0f91f0084,0x6f81f11cdd0f39c1,0xc0f76f353f91f01e,0x50055050050e10e5,0xb2e50e3b1e0460df,0x3f5b6d13552b52b3,0xa1f6d010515b1136,0x1a1f363f10101101,0x5de0f1c1d4f72b43,0x68feb0e1c2b72b2b,0xe1c2b2bc3f35feb,0xeb24f3be0f03f34f,0xc3b3b53b2beb2beb,0x3b3b5003b0c0ceb0,0xbfb0c5fb0c0ceb0c,0x5c0cfb51efbf6f00,0x23f0e0cfbf6ffbfb,0xc0d64b40f21b820c,0xf1b2ccf0f80f1ddf,0xf3b80e0b33f73f87,0xdd2e84b0b9908890,0xfc1f40f73f99b1f,0xe485c868832f52fa,0xe3b893b3b83b881,0xf39c8c1f04f31898,0xe6f362fcd1152ff0,0x54f8362f53f11dd8,0xb3b72b753b2b7420,0xb3b3b66555b3b4c3,0xebe4fdb15b01f3b5,0x5beb1d64f583f561,0x5b1e275f2eb5b2eb,0xeb5b5b7ebb5feb5b,0x74f666c5b65b5b6c,0xe5be1f95f5b5585f,0x55b3b53b7573b553,0xb3b5511f53b5b53b,0x566fc15151e10e55,0xb593f5b5b1195f2e,0x8b547f9e1e3f1155,0xe1f64f55b11f58b5,0xf15fc616d5b5b84f,0x408220b0bdc93fb0,0x3b3b5665b82f1e56,0x55b8b3b511f3b55b,0xf5588950b553b5b5,0xc96858582f556601,0xb665b58858775585,0xb663b58858770e55,0x3181f84f1bb20e53,0xb3e15bf1f3383513,0x5b330e5b511f5b55,0x1182f93f3131163f,0x31f1f11513f1f81f,0x64543b55a3f3372f,0xb00b0b552b53b51e,0x3d2da4f1672b17c3,0xf3f1e115f9dc2f71,0x92f660136f1e1f3f,0x3d17bc1e01100a4f,0xcb3b60b4fed1692f,0x1e8986690098088,0x98f3e13e02b2b660,0x21b21b0b200111e0,0xb3b700551e700daf,0x54c3b05005500e72,0xb50e2b52b2b52b0b,0xb0065f01b1b504c3,0x65f065f2b2b052b2,0x2b2b1e001f65fb1f,0x221b7460065f3b4c,0x52b1e538f0efb1b,0x38ffbfb52b2b0e50,0x51c0eb2b0e27040f,0x4114c5f5e5f960df,0x6f50eb2b060fb3f5,0xb3f1e1510e521f5b,0xfd6f521f55acf0e5,0xf07226c1c8ba4fac,0x85f07d6ceb5aaf75,0x55860df0e0f8af00,0x89f1bb00e50700e7,0xf4f1c7d05f5b3f8b,0x72b2b411464f521f,0xf7d79f24f7dfdd4f,0x40df71c7d0571fc5,0x5e0e1f95febeb7d3,0xdeb6c74fe5fdb34f,0x1cf4feb1c0dbbc07,0x2b441c42bf5f41f0,0xebeb27f1e755441c,0xbeb05f1cebc3f35f,0x6f116000f2beb2be,0xf83f518b610ad70,0x53b55d6f77504e51,0xe500d3f053e011f,0x55dd660df0fb1e50,0x73b71e0d3f5091f0,0xb3c55771c7752b3b,0xb3b73b7552b3b553,0x553b3c55771c7752,0xb7753b73b7552b3b,0x15111e53b2b55772,0x26f440e1dbe4f0e5,0xb1151f0e1e3f51db,0xb16f412b112b2b12,0xbaf2b2b1e115f442,0xd0d12c2b3da8f3d,0xe136f661e1f3f13d,0x84f1bb0d0d3d0d1,0xe0193f50f1bb50e,0x3f05b3f78f9c77f5,0xf0f1150f9c50f00d,0x5a1f0e010101001,0x4f0e5db0e586fbc5,0xf92ffc15115d6f5f,0x441e537f25f555c,0x1e10055560df1150,0xf2f13f11670c7f05,0x5f0e5db0e596ffc5,0x57af94ffc55fbfbd,0x50d7f02f7af5537f,0x2b125fb4ffc16f5f,0x4178f14b8f61f7af,0xb6fdb2b56f514f,0x1e072f3d154f113d,0x5b5b1cbdbcaf0011,0x147ffc0e1661fc11,0x154548b45bfc5b0e,0x4f57f0e1db27f2e5,0xf12b2b443cbd1154,0x35fd4f35f3c12fb7,0x6f1142f57f12bc3f,0x41535f67f12b1e14,0x5f0e586f554548b,0x2b0e146f1e150e15,0x157f57b8f9577f2b,0xb5020f77f30f167f,0x80b0b00b7c0b063,0x9c0509c01b1b050e,0x2d6f5c02b2b551e0,0xbfb1b22b2b597f20,0x2fb1b2b50df297ff,0xb2b62442643f5c1b,0xc1cf777c75c20b0,0x3b0e00e0c0e7c00,0xfa2f00c1f0b800c,0xc50f00d3f052b2b5,0xf1e0552f50f09c9,0xc8f5082f50f0b55d,0xfd6f462b502b4670,0xb0e52b0e52b2b566,0x2b52b2b55d6f4452,0x52b0e52b2b0e5a7f,0xf5573f5cfbfb552b,0xe522f55a7f566,0xe05a3f5c5500c44,0x59cb6644eb73b766,0x660b0b8cb5b5b445,0x56685c3b85b5b83b,0x60e53b886644853b,0xb4cf592e52b56569,0x97753b766552b953,0x545572b553b95544,0xb55656962b585a2f,0x585a2f55990b0e52,0x55d1f800b55000e,0xf1d50df1136f8b1e,0x180e18110d0d8898,0x3f0569fd60df198f,0x69f00c60df69f00d,0x11010130e0162f11,0xf3110f1f69f15130,0x5b1147f1a60df088,0x1b20215b130e135b,0xe5bc771e0360df0,0x86f5bcbcb7f54454,0xf57770fbc5445455,0x5596fd7]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_5 : 196 = s34_d_5.length := by decide +kernel
def s34_d_6:=[[w45,w31,w0,w13,w3,w6],[w45,w47,w0,w13,w3],[w45,w24,w2,w3,w6],[w45,w0,w2,w13,w22,w3],[w128,w55,w20,w2,w3],[w128,w31,w20,w1,w2,w3],[w128,w31,w0,w13,w3,w6],[w128,w20,w2,w13,w3],[w148,w24,w2,w13,w3,w6],[w179,w47,w20,w1,w2,w3,w6],[w179,w20,w2,w13,w3,w6],[w179,w1,w2,w132,w3,w6],[w157,w31,w0,w13,w6],[w157,w47,w0,w13,w3,w6],[w157,w20,w2,w13,w3,w6],[w157,w0,w2,w13,w22,w6],[w58,w0,w1,w2,w22,w3,w6],[w58,w0,w1,w2,w3,w6],[w58,w0,w2,w13,w22,w3,w6],[w58,w0,w2,w13,w3,w6],[w100,w55,w20,w2,w3,w6],[w100,w47,w0,w13,w3,w6],[w100,w24,w2,w13,w3,w6],[w100,w20,w2,w13,w3,w6],[w100,w0,w1,w2,w27,w6],[w100,w0,w2,w27,w13,w6],[w443,w193,w0,w3,w6],[w89,w0,w1,w2,w27,w3,w6],[w89,w0,w1,w2,w3,w6],[w89,w0,w2,w27,w13,w3,w6],[w89,w0,w2,w13,w3,w6],[w449,w1,w2,w3,w6],[w451,w193,w0,w3,w6],[w55,w193,w0,w3,w6],[w55,w113,w20,w2,w3,w6],[w55,w20,w2,w22,w3],[w55,w20,w2,w22,w3,w6],[w55,w20,w2,w3,w123,w6],[w55,w202,w2,w3,w6],[w55,w241,w2,w3,w6],[w46,w20,w1,w2,w22,w3],[w46,w20,w1,w2,w22,w3,w6],[w46,w20,w1,w2,w3,w6],[w46,w0,w1,w13,w22,w3,w6],[w46,w0,w1,w22,w3,w117,w6],[w46,w0,w13,w22,w3,w6],[w46,w0,w13,w3,w6],[w31,w47,w20,w1,w3,w6],[w31,w47,w0,w1,w22,w3,w6],[w31,w24,w1,w3,w6],[w31,w24,w13,w3,w6],[w31,w20,w1,w2,w22,w3],[w31,w20,w1,w2,w22,w3,w6],[w31,w20,w1,w13,w3,w6],[w31,w20,w13,w3,w6],[w31,w202,w1,w2,w3,w6],[w31,w0,w1,w72,w3,w6],[w31,w0,w1,w13,w22,w3,w6],[w31,w0,w1,w22,w3,w117,w6],[w31,w0,w27,w13,w3,w6],[w31,w0,w27,w13,w6],[w31,w0,w72,w13,w3,w6],[w31,w0,w13,w22,w3,w6],[w192,w20,w1,w2,w3,w6],[w192,w20,w1,w3,w6],[w342,w0,w1,w2,w22,w3,w6],[w343,w20,w1,w2,w3,w6],[w47,w24,w13,w3,w6],[w47,w170,w20,w1,w2,w3,w6],[w47,w20,w1,w2,w22,w3],[w47,w20,w13,w3,w6],[w47,w0,w1,w27,w3,w6],[w47,w0,w1,w22,w3,w117,w6],[w47,w0,w27,w13,w3,w6],[w47,w0,w72,w13,w3],[w47,w0,w13,w22,w3,w6],[w193,w0,w13,w3,w6],[w236,w20,w1,w2,w22,w3],[w218,w20,w1,w2,w22,w3],[w468,w20,w2,w3,w6],[w167,w20,w1,w2,w22,w3],[w103,w20,w2,w13,w3,w6],[w103,w1,w2,w3,w6],[w103,w2,w13,w3,w6],[w113,w20,w1,w2,w13,w3,w6],[w113,w20,w1,w2,w22],[w113,w20,w2,w13,w3,w6],[w289,w20,w1,w2,w3],[w289,w20,w1,w2,w3,w6],[w159,w24,w2,w13,w3,w6],[w38,w24,w1,w2,w3,w6],[w38,w24,w2,w13,w3,w6],[w38,w1,w2,w3,w6],[w38,w2,w13,w3,w6],[w369,w238,w1,w2,w3,w6],[w369,w1,w2,w3,w6],[w489,w1,w2,w3,w6],[w238,w1,w2,w22,w3,w6],[w490,w1,w2,w22,w3,w6],[w224,w24,w2,w13,w3,w6],[w84,w24,w2,w13,w3,w6],[w84,w20,w2,w13,w3,w6],[w84,w1,w2,w3,w6],[w84,w2,w13,w3,w6],[w24,w1,w2,w22,w3,w6],[w24,w2,w27,w3,w6],[w24,w2,w13,w22,w3,w6],[w24,w2,w13,w3,w115,w6],[w24,w52,w13,w3,w6],[w170,w20,w2,w13,w3,w6],[w170,w1,w2,w3,w266,w6],[w20,w504,w1,w2,w3],[w20,w1,w389,w2,w22,w3],[w20,w1,w2,w401,w3,w6],[w20,w1,w2,w176,w3,w6],[w20,w1,w2,w255,w3,w6],[w20,w1,w2,w550,w3,w6],[w20,w1,w2,w257,w3,w6],[w20,w1,w2,w305,w3,w6],[w20,w1,w2,w406,w3,w6],[w20,w1,w2,w132,w22,w3],[w20,w1,w2,w27,w3,w6],[w20,w1,w2,w13,w22,w3],[w20,w1,w2,w13,w3,w123,w6],[w20,w1,w2,w22,w3],[w20,w1,w2,w22,w3,w577],[w20,w1,w2,w22,w3,w270],[w20,w1,w2,w22,w3,w117],[w20,w1,w2,w22,w3,w117,w6],[w20,w1,w2,w22,w123],[w20,w1,w2,w3,w266],[w20,w1,w2,w3,w266,w6],[w20,w1,w2,w3,w418],[w20,w1,w2,w3,w310],[w20,w1,w2,w3,w310,w6],[w20,w1,w2,w3,w117,w6],[w20,w1,w132,w13,w3,w6],[w20,w2,w27,w13,w3,w6],[w20,w2,w13,w22,w3],[w20,w2,w13,w22,w3,w6],[w20,w2,w13,w3,w123,w6],[w20,w132,w13,w3,w6],[w202,w2,w13,w3,w6],[w240,w2,w13,w3,w6],[w241,w2,w13,w3,w6],[w0,w1,w384,w2,w22,w3],[w0,w1,w175,w13,w3,w6],[w0,w1,w2,w402,w22,w3,w6],[w0,w1,w2,w257,w22,w3,w6],[w0,w1,w2,w93,w27,w3,w6],[w0,w1,w2,w93,w22,w3,w6],[w0,w1,w2,w93,w3,w6],[w0,w1,w2,w27,w22,w3,w6],[w0,w1,w2,w27,w22,w6],[w0,w1,w2,w308,w3,w6],[w0,w1,w2,w72,w22,w3],[w0,w1,w176,w13,w3,w6],[w0,w175,w13,w3,w6],[w0,w2,w555,w3,w6],[w0,w2,w556,w3,w6],[w0,w2,w93,w27,w13,w3,w6],[w0,w2,w93,w13,w22,w3,w6],[w0,w2,w93,w13,w3,w6],[w0,w2,w27,w72,w3,w6],[w0,w2,w27,w13,w22,w3,w6],[w0,w2,w27,w13,w22,w6],[w0,w2,w308,w13,w3,w6],[w0,w2,w72,w13,w22,w3],[w0,w2,w566,w3,w6],[w0,w2,w13,w185,w3,w6],[w0,w2,w13,w3,w265,w6],[w0,w400,w13,w3,w6],[w0,w176,w13,w3,w6],[w0,w255,w13,w3,w6],[w382,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 196) (nx := s34_x_5) (decHints s34_P 4941 [0x3f580e6851e13181,0x1e12b11f5f33818b,0x118811ac14c81e18,0x1013e010185d0e18,0x2e1cc14c18ae11e0,0x440e01e12b4c2b4c,0x1d9f4e01141012e0,0xd2d2bbb160f1bb0e,0x14cbb0dc3e01d4de,0xcc01101100ac1bb,0xdf2e0a21df54e09d,0x9d065f82b0030f21,0x115d818d11800b00,0xb2f1e0b00b0b2e0,0xb0e01e0b90e0b00b,0x1e82c0e0c1e81e0,0xb000b2e20e828808,0xb288fd85b2e28220,0xe6851181e311e285,0xb1e385b118c5f580,0x2c5b5b1e380e30b2,0xe3885b35b85fd853,0x852b8599e0b2f001,0x8558800b01e53e08,0x76670e176771e0fd,0xc2f73bf007578b8b,0x7ad750e7db0e710f,0x4d5cf5500fc2f557,0x51f1b1b2963b9262,0x76677321df3b7677,0xfcb799757e11df00,0x7cb750e7f2f0e761,0xb262275551fcb557,0x21e761fcb71b0e21,0x131221b1b221b1b2,0x3e13ae11e31311e3,0x32e1c2fdb55b20f5,0xe13c2f3631e181,0x1300110134e1db1e,0x6650e4567557002e,0x50055221df055e05,0x50020f53b5500c0,0x30e00e30070f050e,0x30070f05003db0e0,0x30011001bd1130,0x5f045f33f020010b,0x145f1e01244202f5,0x110355f0e145f3,0x45f45f1e045f011,0x134b0071f55f0e,0x2f03f55f43f13f03,0xa0f3744790f32f02,0x110022f3355f0e1,0x3f017f55f17f0110,0x12f55f045f1e02,0x744740b0b40e080f,0xb0b0090b0c006886,0x100b00c0bcb0c0c0,0x110cb3631133663,0x383833002b8030e,0x50e15675571e036e,0x5002bf050e10066,0xd50e0550cb0e00e5,0xf85674470e051e0c,0x559053e06655db,0xe051e05500b00e5,0x31e050300110e03,0x310130030e133e03,0x50df31e0cd053db0,0x1301fe12e030e03e,0x17e01e302e135e,0x1244230f0c0f001,0x1e0c0f1001211210,0x1f01130310d0f07f,0xf06db0f250df07f9,0xe1e0f37447a1f63,0x6d100101103307f,0xf007f1e007f160df,0x6ee2042f1e081f07,0x81e21e71e20e7877,0xb0b1e309fe11e21e,0xefe130030b0b000,0x30b0b000b0b1e3,0xb3b670c775774743,0x740b02c0442c7763,0xc40ff6f0c2c0e70c,0xb94b94b0b4b0b0c2,0xb4b0b4b4b0b4b4b0,0xc949fb49989984b0,0x98989840f0cfbdd0,0x2e0b40b4000e0b98,0x6860b9f6ff6f4747,0xb0b0c0080b0b88,0x4747450e70c0b00b,0xc1e7b2f77fcf0c7,0x3b63b60c6b2f70c7,0xcddf6f0c77b1f0c,0xe01e740b00c0440e,0xe8470047e7002e70,0x1e70b000b0b000b1,0x475e370071e30e0,0x233000e3002e3470,0x89d1f0b000b21b1b,0x2f973ff0f52f992e,0x68898d1f83b3b996,0x42442883b54f5c8,0xf83b8983b0e83b40,0x30e0b890e83b8801,0x302f19b19b173f38,0xe34b0b993d1f308,0xf54f3e9c1f0e30e8,0xd85f103f175f9962,0x113880e3888d64fb,0x993393e131188e14,0x238399e1998801f,0x3b00866001b1b20e,0x83b1e680e283b822,0x11e1f21201008e1f,0xf6e20e123e128e12,0x1e20e19b1122e184,0x1e9f2e16ae1faf11,0x3f11f55b72f2e516,0xf1ac6e1f1f82f119,0x20b000b1e255b5a5,0xb4f9a3f4e2880a92,0x6008280e28994f99,0x8e1f963bb5f5c009,0x20e40e3b443b3b2b,0x23b55b55b3b66242,0xb5b553b1e63b223b,0xf3b5b23b23b5b883,0x3b52b3b2b5c55ba3,0x801f3b0e643b3b54,0x74f53b72f5cbf5c8,0x592fa4f0e61e583f,0xfb5f3b885b3b20f5,0x2270071e25fd85b4,0xc5f85b60e2800828,0xb21182e1881e20e8,0x9b0e139b10e5b225,0xb5bd5f1122119b81,0xbb1bb1a3f2331230,0x3394f3031d5f71f1,0x565313131e1333e1,0x4f8b338b1182f156,0x181f8821f0e138ba,0x35b3e4f1c4f1331e,0xb11e8b031df03fe1,0xb5b92f8b2e1f1f18,0xf5b5be5f1318b8b5,0x5b4e12b1e1d4f1b0,0x72f5b55b1e182e13,0x1f185b5b1165b656,0xe1d4fc4f0e15b332,0x19130b935bf4f182,0x5659a5f1e392e313,0x2f121f95b4fb5f56,0x82e385df4f3e4f11,0xe24003b0443b1e23,0x7f0e3b1b2e260063,0xe1b1e23bb1f3b3b2,0x53f3b3b44f3b3e21,0xe21b7e21e1b1e23b,0x8f310b133e21e1b1,0xe0403b1e2bb10106,0x3b1e00e21e01e23,0x8e10bf1102002202,0x5f161011a9f2e14,0x6f13e0c3f00fd3f,0xb2ab621e01cc07e1,0xb21b8216fcb63,0x82289860e269000b,0xe3f801b1b6681b0e,0xe1f88626f60b0b08,0x801f83e064646600,0xb51f2b16f4e0601e,0x4e11e0e3f9e0602,0x100e100e10010e01,0xe18b326f08311e01,0xb01b21df5e18f3f4,0x3001106f18b68b68,0x115f0113111e00e1,0x3e0c21df03fe1001,0x5f11e01011e3c3e1,0xe31619100981e11,0x3f0969690e031e89,0x131e033e01010e0e,0x1e33e102e13de131,0x220091b3e05e13e0,0xb0b00b0805bf0e0,0xe04b036f37f4b4b,0x131df21e07c7c4b,0xb0a0801af0e0220,0xe04b04b01e20220,0xe21b228e0abf7e02,0xb2e022e01e20204,0x22000b00b0e020,0x440b00b0b002000b,0x800b0b0e00b01b1b,0xb0764474662b1e08,0xb3b2b4c1e0ecf552,0xf0e025f070e2b3b2,0x4c0702b2bf2f2b78,0xe1b3e088f1e074f,0x4c8e04c7e01e1b77,0xb1e099f4e03b4c3b,0x25f04c2b3b3b2b2,0x4c4e089f2b57f2b,0xee083f3b4c3b4c4c,0x1b3b640041e047f,0xce246f771b20420,0x56f46ffb0e21b8e2,0xffb67ffb38f40ffb,0xe5f0f38f77f38f36,0x75002b62b3b55660,0x572b0e5400504457,0x2b52b2b55772b557,0xab1e70e20225556f,0xe20e7cb7702fe21e,0x6ab3b640042001b7,0xbcb2e7cb1b5e2002,0x151440e51e2cb1b1,0x87f774115144541,0x797f55757b6f1e50,0xf53cfc3f540df557,0x71e01001d3cf5566,0x22023e02e2411411,0x1e0202e21c221c1c,0x4f1441c00220e027,0x87f406c0e1004112,0x7febb7f6c07c8f55,0x7fad96fa7f02e1cd,0x11f6c070e076f079,0xc1c2e0dc2e0a8f00,0xa2f22caf1c1ceb1,0xc6c7e01c001c2e02,0xb1c1c5e084feb226,0xf406c3e06c34febe,0x76f098f41fc7fda,0x3feb6ceb6c6c01c0,0xb40705fe086f4e09,0x9f22e02e2bb9b9bb,0xe071e0202e249f23,0xb49f39f39f49f4b2,0x4b2e020c50df224,0x5e29e039f2249f6e,0x22e01e26e072e020,0x2e04b0e0202e21e0,0x9bbb9bbb0e044b,0xe04b0e0203e21e02,0x2009bbb9bbb074b2,0xf76670e1767721e0,0xe7b8f00757c2fc2,0x8b5577a7f0e7578b,0x76002db30df5505f,0x757574c076670e1,0x7073c3c77d8f3b77,0x550776f070e0575,0x670e4760e050e050,0xf3b776c075757076,0x25f071e03c3c77e8,0xe05005507075757,0x20072e0208e23e05,0x3b71e022e03e27e0,0x757025f03c3c7eaf,0xb553c3c070076f05,0xf7f8e0e7f4e072f3,0xe0190e0205e22e0,0x2216160e02014b1,0x8bbb1f9f1521e020,0xf55b9f5548b548b5,0xbb86fa8f00e7f566,0x118bbbf3f115118b,0x1018bbbf1f82f115,0xf91f1e01bf0e106f,0x990afcd50008ff8,0x900f7f0587f7c9f7,0xa5f91c1f1616960,0x8f0123f13f01010e,0x51e05009d3e008ff,0x757db0e5231dfbc5,0x141454557796f1e5,0x55b9f52cfd3ffc15,0x577ed2cf15141454,0x4114150050bcfccf,0xf7510f7231df5741,0xf1e1d7fb7f735fd8,0xe1f9f2e14bf2e1dc,0x677535f50af160f5,0xaf0076677721df97,0x5778f0e7cbcb757b,0x725516f9557790e7,0xe279abab201b1e29,0x1b0b8e20020e03,0xb3e281b1b80b1b,0x2e202020b2f0bb2f,0x84b0e02e21b020e0,0x20e02020fb090fb0,0x477321df3b7ab4e,0xcb1e23bcb1e204,0xcbf85b8cb4240e29,0x6882020ec8040488,0x83b84e285c83b600,0x2881e2040488dbf,0x71e05e2022800820,0x1e01e24e020472e0,0xe0a6f1b21b203b02,0x1e03b0043b2e03b1,0x2e07c03b42243b7c,0xf1b5e261b1e201af,0xe2040499621df99b,0x8e21b001b20e1b92,0xe2040477721df979,0x1b22ab0091e23b91,0x21b1e261b28281e2,0xb00b99ebf93af2,0x5281e21b5c1b922,0x52e08b008b1b21b2,0x3b3b42420e050e0,0x4b0050018f009f5e,0x499f01b0020293af,0xe04b9098046f19f4,0x900b0504b04b04b0,0x33f06bfa3f973f,0x2b50e0220018f09f,0xbf3b60404771b22b,0xbee20020419f0207,0x20200b00b090b900,0x1b1b20e01e298980,0x991b21b1e241b3e2,0x969600b00b4b44b4,0xb201b03e21b981b8,0xb00267f8bf4b4b04,0xe04b004b4b04b01,0xa00b0068f0087c7c,0xb21b277f2af99200,0x99800b00b3b3b991,0xa1e8d1f994f9d1f8,0x20028626f93b8202,0xe21b5e21b221b3e,0xfb5cddfbbbf19ffb,0x2af5c3e237ffb8bf,0x20ee214f4e252f5c,0xe21e71e20e79770e,0x5e21b72201e21e91,0x1e70404791b201b0,0x4e202091b1b99696,0x4b1e022e05e21e0,0x21e022e01e25e020,0xec3b1e281e9800fe,0x201e298983e2ec3b,0x2ec883b04040e83e,0x6265e20202e80802,0xb83b883b04040e89,0x229892020889883,0x272660e79b0e7208,0x4743b4746672b3b2,0x422b787ec757663b,0xaf3b2b443b9bf422,0x2b72b78b821df2b3,0x6468b608b00e7f05,0x4f3b3b8b08b4f3f4,0xaf0e056e050092fa,0x5985ebf950029f05,0x9549547f88f00f7f,0x84b9956f55bbf554,0xfb4f9559862f9899,0xf5029f5af043f04a,0x2b47470082b1e070,0x54f86868600b092b,0x3f0800908b5f801f,0xe52b2b553e059e0e,0x655772b1e57572b0,0xdf2b2b27f53b6565,0x7705050021df5f11,0x40050440e5bbf2b5,0x572b2b73be8f70e6,0x73b43b0e6561f72b,0x62b3b55621df2b47,0x2b3b55821df40e64,0x8752b85ebf2b3b88,0x74e057573e08872b,0x8700fe0c5f855880,0x74e057573e08872b,0x21dfce0b3f855880,0xe33e00e32b331e0a,0x1e03ce03e3034e01,0x9cf0e09cf0e0202,0x9b9b10e020e0210e,0xe180e18811484841,0x1e181819b130e180,0x1bb10305bf881163,0x810b10301af1310b,0x4f006bfc0f1e0101,0x4f0e04242d0f010,0xf001313004f10e01,0x10103010009f0c0,0xe018f09c09c30d0f,0x110e09c00309c0,0x2050330f0e010101,0x300310e0130e0424,0x110100100121200,0x6f2e0e6f0e020203,0x1d5f59f110e6f0e,0x419b9b10e0200121,0x130e130e15b5b113,0xe133119b1813130e,0x9f2c40e848488331,0x115e82c330e2c11a,0x1df6880e30e14cf8,0x81881c21df8131b2,0xb1e31e0b1e383838,0x10010e30b0b000b0,0x30b000b2e3002e30,0xb000b0b1e35e1300,0x31bf300301fe10b0,0x80f0e5f04f58f1,0x175f58f0b34af6d,0x758f060df22f042f,0x4f131358f31e0474,0x2f0021f58f004f10,0xf056af9af06d0e02,0x1109af116af1e0e7,0x110d4fc4f116af0,0x63f1e01131e015f,0x8f00fbf00cf11030,0xe4f50f130b35aff,0xcf3080f142f0101,0xf0008f050f9c9c30,0x9c9c50f0029f050,0x1010300185f1150f,0x132f01a1f0e010,0x547473db0300fbf,0x50df1310e31e02bf,0x101001030033031f,0x59f260df03003001,0x159f0e6f3e0f7f05,0x10100f4f59f164f1,0xcf0190f101030013,0xe00e32b331e0fbf0,0x3e3010016e01e33,0xf0760df82b3e03ce,0x38300b00474700d9,0x10e0f5f8195f131,0x47003db0e0114e01,0x2e30300221df0547,0x10100300179f131,0x3e142e103301010e,0x2e184e13e02b332c,0xfcb0e34331e0be10,0xcbfcb1e3cbcb11e9,0x3e30b31133cbcb88,0x15b1331031df30e1,0x51e33e132e13e318,0x2e134e1cbcb58dbf,0x2e1b1e0201e3be13,0x227c8e01cf7e0722,0x1e0131df2e0ec]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_6 : 175 = s34_d_6.length := by decide +kernel
def s34_d_7:=[[w49,w0,w1,w2,w22,w3],[w45,w0,w2,w13,w3,w6],[w128,w55,w0,w2,w3,w6],[w128,w31,w0,w1,w2,w3,w6],[w128,w43,w0,w1,w2,w3,w6],[w128,w20,w0,w1,w2,w3],[w128,w20,w1,w2,w3],[w128,w0,w2,w13,w3,w6],[w179,w20,w1,w2,w3,w6],[w98,w20,w1,w2,w3,w6],[w330,w0,w1,w2,w22,w3,w6],[w330,w0,w1,w2,w3,w6],[w157,w0,w2,w13,w3,w6],[w100,w55,w0,w2,w3,w6],[w100,w47,w0,w1,w2,w3,w6],[w100,w167,w0,w1,w2,w3,w6],[w100,w237,w1,w2,w3,w6],[w100,w20,w1,w2,w3,w6],[w100,w0,w1,w2,w13,w3,w6],[w100,w0,w2,w13,w3,w6],[w447,w20,w1,w2,w3,w6],[w55,w20,w2,w3,w6],[w55,w0,w2,w22,w3,w6],[w55,w0,w2,w3,w6,w312],[w46,w0,w1,w2,w22,w3,w6],[w46,w0,w1,w2,w3,w6],[w31,w47,w0,w1,w3,w6],[w31,w20,w1,w2,w3,w6],[w31,w0,w1,w2,w22,w3,w6],[w31,w0,w1,w13,w3,w6],[w31,w0,w13,w3,w6],[w343,w0,w1,w2,w3,w6],[w47,w20,w1,w2,w3,w6],[w47,w0,w1,w2,w22,w3,w6],[w47,w0,w1,w13,w3,w6],[w47,w0,w13,w3,w6],[w455,w0,w1,w2,w3,w6],[w193,w0,w1,w2,w3,w6],[w193,w0,w1,w3,w6],[w463,w20,w1,w2,w3,w6],[w236,w0,w1,w2,w22,w3,w6],[w218,w20,w1,w2,w3,w6],[w218,w0,w1,w2,w22,w3,w6],[w167,w20,w1,w2,w3,w6],[w167,w0,w1,w2,w22,w3,w6],[w469,w0,w2,w3,w6],[w113,w20,w1,w2,w3,w6],[w113,w0,w1,w2,w3,w6],[w237,w1,w2,w22,w3,w6],[w289,w0,w1,w2,w3,w6],[w238,w1,w2,w3,w6],[w24,w1,w2,w3,w6],[w24,w2,w13,w3,w6],[w170,w20,w1,w2,w3,w6],[w170,w0,w1,w2,w22,w3,w6],[w170,w0,w1,w2,w3,w6],[w43,w20,w1,w2,w3,w6],[w43,w0,w1,w2,w22,w3,w6],[w500,w0,w1,w2,w3,w6],[w20,w0,w1,w2,w22,w3],[w20,w0,w1,w2,w22,w3,w6],[w20,w1,w389,w2,w3,w6],[w20,w1,w2,w132,w3,w6],[w20,w1,w2,w13,w3,w6],[w20,w1,w2,w22,w3],[w20,w1,w2,w22,w3,w6],[w20,w1,w2,w3,w123,w6],[w20,w1,w2,w3,w419,w6],[w20,w1,w2,w3,w145,w6],[w20,w1,w2,w3,w6],[w20,w2,w13,w3,w6],[w202,w0,w1,w2,w3,w6],[w202,w1,w2,w3,w6],[w502,w1,w2,w3,w6],[w503,w1,w2,w3,w6],[w241,w0,w1,w2,w3,w6],[w241,w1,w2,w3,w6],[w0,w517,w1,w2,w3,w6],[w0,w1,w384,w2,w3,w6],[w0,w1,w175,w2,w3,w6],[w0,w1,w2,w400,w3,w6],[w0,w1,w2,w176,w3,w6],[w0,w1,w2,w255,w3,w6],[w0,w1,w2,w257,w3,w6],[w0,w1,w2,w554,w3,w6],[w0,w1,w2,w27,w3,w6],[w0,w1,w2,w72,w3,w6],[w0,w1,w2,w13,w22,w3,w6],[w0,w1,w2,w22,w3,w270,w6],[w0,w1,w2,w22,w3,w117,w6],[w0,w1,w2,w22,w3,w6],[w0,w1,w2,w73,w3,w6],[w0,w1,w2,w569,w3,w6],[w0,w1,w2,w571,w3,w6],[w0,w1,w2,w3,w266,w6],[w0,w1,w2,w3,w418,w6],[w0,w1,w2,w3,w310,w6],[w0,w1,w2,w3,w117,w6],[w0,w2,w27,w13,w3,w6],[w0,w2,w72,w13,w3,w6],[w0,w2,w13,w22,w3,w6],[w0,w2,w13,w3,w6,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 175) (nx := s34_x_6) (decHints s34_P 5695 [0xab0e2022e0a2f0e2,0x900bce2000e20220,0x98020200b00b090b,0xf4c1e0444e01e298,0xe06300114101001b,0x12b180e13af0e033,0xb4c0e011ac04c088,0x818800b13e02b4c2,0x108d011011004d1,0xb12e05d001e1001,0x440b0b7010b0b00b,0x10b30b0f70b0b40,0x1e0b33090b0b331,0x830b000b0b330b0e,0xcc0b2c0b2c332c38,0xe0b002e30e0b00,0x180300e31100b0e3,0x18bb1f0f280e6821,0x1b30e2380e30e183,0x30e03833223000b2,0x35b821d8232c220e,0x8837b23235b0e3dc,0xe2020421b0203322,0x341b28f41e2421b1,0xb20b003e21b31b2c,0xe2ab1b20e01e232a,0xa2e21b2c22c2c1b5,0xa2e00e20042a2002,0xe0ae20020e02a2a0,0x5e280e21b0e20b21,0xe2020202c0b2c00b,0x2f0ea0a2e047faa1,0xb1e2821b20b002a,0x2280200b0cc0b2d0,0xa9f2c1e0441e01d,0x10e0630010abf11e,0x8382b830e091e010,0x2d02c02b332c3e0,0x3fe0dc0e38300b3e,0xaf0e2420203e2030,0xe2c7f96f2e260e2b,0x60f77ab9e2fd2272,0x1bcb1e21e71e20e7,0x203e202a8e2ed1b,0x2a04e260e260e242,0x62242e2c7f96f220,0x1e41e20e460e4ae2,0x2920b006e21e61e2,0x27b20203e2041b23,0x4b70e93e2993e299,0x2e21b2e21b1e94b7,0x2321210e21202021,0x2272e27b20206e20,0xe71e20e79779be29,0xe31e291b1b91e21,0x311413133c2f0e34,0x31e0330e16b3360e,0x116b6b331db13fcf,0x2fdb00ad51e36b6b,0x41f311311336b31c,0x1031e13300f10133,0x3bb310e30010f310,0x310e370e340e310e,0x1f3cb0bcb0b94e31,0xbbdcb5e31e0b2e33,0x31120bbe3cbcb0b0,0x1cb36311323266,0xb82a3006330e1331,0x80e233000b000b21,0xe30320f300ea383,0x2400b0e0a0a030a0,0x10b1e0174470e011,0x200b00c6f0081184,0xb0b002200300b0e0,0xe0c6f2e00b0b2e00,0x4241bab2abab421,0x68ab2cbab6240b1e,0xb0b0ab00baaba0e0,0xbab2ab21b81bab8a,0xb0cb0bcb00b0e2a,0xbaa00aab2282e020,0xe2421e07e20a0e0a,0x2fa220e060e267f0,0xb02f00baae2002a,0xa00a1e22e02020bd,0xe01137343020e022,0x2026330e1331133,0x50300dcf0311011,0xab01b002023cbcb0,0x3030e031f30330e0,0x3f30e033032e0,0xe340e30e032e022,0x360e31329f11e3cb,0x39330e08bf310103,0xcbcb0070f50e3cb3,0xf33cbcb0002f51e3,0x71f320f3005e331,0x3e2030e0332e033,0x2722667e26224202,0x21e71e24e65e266e,0x67e463e43e21e63e,0x5e60e490f753f71e,0x90bbdcc0b0ba0fcd,0xbbb4b10b94b990b,0x31e0b4b330bbb4b1,0xe933949794979399,0x9330e90b0ba0fcd0,0xe0b830b2e319331,0xe01e0b330e0b2e3,0x3043130b000b1e3,0xb0b5e3ecf30b31,0x3303081f3730b0b0,0x301061e3002e3434,0xb03e300b3380f313,0x6d0b000b21b1b230,0xc0f2e90e30e80e39,0xb19963f9d0f9991f,0xe38899316d139b19,0x8ae120e140e13880,0x8830f993395e1311,0x83902fe1a1f1e199,0x6e100e16de1a1e13,0x361e133e17b26e12,0x3e0f5e11e642f663,0x3b221b3b1b5c2238,0xe60e243b03b03b4,0xc246f5c080830f3b,0x2e61e26226223b2e,0xbec223b1e6dd640f,0xf2e6260e266ec883,0xb3221d8244fb1f42,0x1aa3191223000b21,0xe20e30a0392e310,0x352f9244fb1f2626,0x73f13bb1bb13301f,0x238e0f3232310e31,0x44e143e14112830e,0xe1f9f2e161145e1,0x362e124f120e1616,0xe133e11e640f663,0x23e19b0e19b0e19b,0x135b352f1e1c1f11,0xf166340e14134143,0xe61134f64af313a1,0x62fd1f1e6dd66330,0x1f14d154f141f31,0x40e120e130e13dc3,0x30e100e130e12ae1,0xb0095f2e21e122e1,0x5e136e16b1e1b6fa,0x6462620031e13112,0x80e040b1e040b264,0xba6a88282830f,0xed1b74f0e61b660b,0x6611f6006a6a1b,0x2e60a003b000b00b,0x83fa0a0e06a42f,0x1000b000b21b82aa,0xb2890e312167b619,0x83fa96969a30e827,0xcfa010108f1f80aa,0x3e0f81683193f138,0xe1411300aa30e0a0,0xb9f2e1a5e144e143,0x1e65e10100e1011,0xe100e100e103e13e,0x611e0107e184f100,0x18a1f140e1416414,0xf4e611e1f1e60af8,0xf0100f172f660011,0x120f00f1f18d0182,0x12ae140e120e140e,0x6b1e1a0e100e180e,0xa00aa1b1c1b1c2e1,0x5e181aae16b1e1a,0xe120e130e1a00a1,0xe130e125e16b2e14,0xe232e122e1a0e100,0xf0e1a5f2e1aa00a2,0xe1a0e120e138e180,0x32f12131200a1100,0x1a1013121112f11,0x10101aa00a2e210,0x77f3e0200200a01,0x40e020e020e060e,0x2e0204e29b22022e,0xe022e01e27e02004,0x2bf0e006f20091b3,0x8f000b0b010b030,0x2e04b0e0a3f02e4b,0x6f009bbb9bbb4b4b,0x5af1b1e0c6f1e0c,0x60e056f3e0c3f21e,0x7c2ec21e026e0400,0x3e024e042e0401e2,0xb3e094f2e0ec227c,0x303bf0e005f20091,0xb010b10e0aa1e0,0x242420208f0e0a0e,0x4b10e014b0e094f0,0xe020013130021e04,0xb3e020e040e021,0x45e00b0e020e060e,0x2e0401b71b7871b7,0x6c0ec8ec88e04004,0xe0200b2e092f2e0,0xb10e040b1e0300b,0x47000b0b000b2001,0xe010b0e092f04b47,0x18182e00b040b10,0xb0c6f1e0c6f008cf,0x2036b05bf6b0206,0xa2e2321b21e06b,0x2e200aa00a3223aa,0xe21b0e260e202024,0x1b01fe2a02202444,0x1e22c90f7e5fb3f7,0xb221e1b1e21b71b7,0x212a5e203e2d5f1,0x243e21212321202,0xc72c2c71b05fe202,0xb1e21b71b71e22c2,0xb0900b1e21b21e1,0x9941b9941b81b989,0xba2fa9a991b991b,0x40b0040b090b90,0x996899682e00b00b,0xaaba0e0a00a9898,0xb01b2ab2aba00a0a,0x70ab0ab1722aaab1,0x41b3ab1ab1ab3ab1,0x1b27271e24ab2202,0xc4f0e2ab2ab221b2,0xcbcb7ab1b221b21f,0x1f71b7ab227cbcb7,0xbcb1b1bcbab22ab3,0x9b240022ab1b2aba,0x8f27f00c3f2e2bb2,0xbb2e02040446b046,0x20005f9b00bb9b22,0xf2e2441412410601,0x141611f5fe4f00e3,0x660416b016b01041,0x20036f101624f121,0xd78fd3f2e4188f16,0xff4f0015f16fd4f9,0x16634f1616644179,0x6b16b137f6be1f10,0x70f0025f1ac06b10,0xe2daf0e2420203e2,0x79ee221fc4f2e260,0x1e21e71e20e789f7,0x20b006e274f1b1b9,0xabab21b2241b2329,0x94b74b70e97e2992,0x20212e21b2e21b1e,0xab2e2321210e2120,0x71e20e7977901fe2,0x2a6e291b1b91e21e,0xe260e2420203e20,0x221fc4f220204e26,0xe41e20e460e400fe,0x920b006e21e61e21,0xe241b2002aa1e232,0x9e24922abab20a01,0x939324b4b44b40e9,0x20212e21b2e21b29,0x202e2321210e2120,0x3ab01fe2ab20202e,0x31e21e71e2377cb7,0x5e247b02fe2cb31b,0xe290e290e294e27b,0xe95e2491e291e290,0x2a2e21e91e21e4b3,0xb1e2321b20b00200,0xe27b0e241b1e247,0xe2821b20b002a21b,0x2a02e241b1e241b1,0xbaa4b04040e9a220,0x200e2009aa996964,0x1b72042e040202a0,0x69e045e0401e2772,0xc7e020e070e070e0,0x721e057f2e0ec227,0x22e622662279b21b,0xbf6f7f2e62fd21b2,0x2701b4701b471e60,0xe62260e21b787ec2,0x61b1b1e2caf1b1b3,0x1b8287f1b4606064,0xe6f7f6642e0402,0xf7b5f01b2e0e3f02,0x400440e040b3f7a7,0xe6048e040e043e04,0xe020e097f4e040f2,0xf24b257f21e066f8,0x6f22492498f29287,0xf4bd8f66f9d5f228,0x24ba3f4b76f4b9a0,0xf22991f9a8f994f2,0x2821b20b0020ea44,0xb221b2241b2241b2,0xb0cd0be8f00ba9a1,0xb00200b0040b0040,0x7fb7f6892f0a0a04,0xab1f22830fc0f68e,0xe20e083faa0a09,0x21b221b4e2a0a002,0xf53f7fafa7f71bce,0xf200e2024242e2b2,0xe26262e21b71b7a4,0xb2e21e1b85f275f2,0x2a02202444e286f1,0x2022e0205e21e02,0x601e28e020e042e,0xf4e020022e095f2e,0x4e604fe200a2e0d7,0xec883b00e20242e2,0xc8f8e21e6263e262,0x24000e2a02202b8f,0x4044604a4a1e2626,0x2faa00a62262e020,0x26f0e60bf662a00a,0xaf89fc5fb4f0015f,0x6dd2e63e4e5f60ff,0x2e0ad0eaf11f6006,0xe002f2d00d8fe8f,0x2321210e2121e012,0xe2721e022a21e07e,0x7a21e07e280e21b0,0xa1e22e02020772c0,0x821b270022002a00,0xf7a9f07aa00a2e2,0xaf0f2282e02070b,0x2821b24002200aa0,0x40446b04aa00a2e,0xaa00a9b2282e02,0xa00a2e2611210012,0x601010101161611a,0x120e0200a101a121,0x7e2321210e2121e0,0xb0e2721e022a21e0,0xf03a21e07e230e21,0xa1e22e0202077b2,0x21b27000e20022a0,0xf7f8f03aa00a2e23,0xa32232e0207081,0xb40b20b2a007baa,0x9b9bbb6b006b40b2,0xb0b000b0b1e28fbb,0x10b30b16b1e016b0,0xb1e010b0e030b10b,0x6b00b6b6b06b40,0xb9bbb9bbb3e06b,0x22e00b0b000e0b0,0xb9b9bbb4042e0c3f,0xe010e014e01e31fb,0x10e0101039e031f3,0x9bbb9bbb2e020e0,0x2819b9b11e008f2e,0x31134822f8284848,0x81108113e82c332c,0x3181810af8b9f110,0xe1231e13381819b1,0x3113113680800e30,0x2e126e1838388131,0x1e1aa00aa1b332c4,0x81105e1806fe1abf,0xa1100e1a0e120e1,0x4323311319b9b1a0,0xcbcb8846fcb3e323,0x31131314af3f9f11,0xa39b181313103110,0x1131131313110311,0xe13e30e1332300e3,0x67f2e232e122e122,0x9fe129f1e1cbab28,0xe120e132e131120,0x6b1e123231100e13,0xa6f33a6f42e123e1,0xe1a6fa6f0056fa6f,0x6b5e131e149e16b1,0xe120e146e1bb1e1,0xe13003bf1100e1bb,0xb1e6c42e122e1bb2,0xe16b1e10b0b000b0,0xb8e16b116b4e149,0xe140e120e1bb2e1,0x6b008b10b000b110,0x8b28b48b28b31131,0x8b0097f8b8b338b4,0x6b000e18b16b118b,0xf100313001003116,0x3112311336b010f3,0xe184f1018b311311,0x23f13f1e0c9fbcf0,0x100103f300e9fd9f,0x4042e0e3f0208118,0xe13c10113e01e3c,0x820df10e01160e0,0x11a1e016b0e01001,0x110c1f1813c81100,0xe10020e0c9f0110,0xf020e90091e04bf0,0x6f094747901b0036,0x4b10e04b90930e06,0x304b0e014b10e01,0x91d0f13169300b2e,0x101c9fccf0e052f,0xe9fd9f0101f2f51f,0xa0e04bf0e07b200,0x21e4b04b31e030e,0xb04b0e076f04b1b0,0xb9bbb2e04b1e04b4,0xf100b0064f0039bb,0x1e06cf0e0200a06c,0xa8fb7f91b21b21e9,0x300b00b9b19b11e9,0xf96d973f916d1399,0xb3883202a2e38893,0x22321b20b0022007,0xa2fa3e241b2241b,0x10b090b903aa20,0x19332e0200b0010b,0x20e0a00a32231933,0x3fe2000e20e0200e,0x20012097907a2000,0xe212322e0202001,0x1e0a20e0a00a1e21,0xb6b004b6b21e00e2,0x24b41b24b84b1b86,0xa1b4b4b1b4b4b41b,0xb04b6b6b06baa00a,0x6b006b0016b0016,0x9b3819b38a0e0a0e,0xe0a00a9b889b881,0x1a1e0a2a10e0aa,0x941b2941b2931131,0x1911aa00aa1b9339,0x110110011000e19,0x3113112311330101,0x1e0aa0e1a101aa11,0xb297274b2a1e0a2a,0xf227b0e27b239291,0x6f22a9a1b2201b99,0x9799391b221bc7f9,0x4b1704b177b2273,0x33190e32234b71b7,0x207b22a7b931b319,0xab21e02e27b227b2,0x7f02042e0201e232,0xe012e07b004b6e0d,0xe0103032235e010,0x22e012e0a2e0301,0x2493e2311212910e,0x99228b8fc8f22492,0x9b117b121191911,0x17b39b1181109b11,0x3113110311a37b12,0x227b2207b22a7b11,0x2e12193398e1227b,0x1905fe19988e7f94,0x1383922e1a2e195e,0x8b318b131100e17b,0x7f6b8b6b40e8b41e,0xf8b8b338b0e6b113,0x31168b338b8b00ea,0x18b36b8b14f3f113,0x1018b362fd1f1131,0x18f1af0e10e372f,0x110e31143f33f1e,0x19f7bf6b10109f,0x3c03c813c1871f3,0xc0011004042e015f,0x1100116034e01e3,0x54f1813c803c14,0x18f1e082f011011,0x10109f00e10030e,0x1e02af011006b011,0x42e90025f9930e93,0xd8fe8f0e933940e9,0x9331969334b2e900,0x301f0e393a1f63f1,0xf1018f6bff1f8009,0xf3019f7bf1014f61,0xe31e05d002af0010,0xe00e32b1e30e0300,0xe0f8f0b2f4e01e33,0x6034e03e30304042,0x9bf8e0a5f010e010,0x33e0306b010e010,30]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_7 : 102 = s34_d_7.length := by decide +kernel
def s34_d_8:=[[w49,w0,w1,w2,w3,w6],[w128,w0,w1,w2,w3,w6],[w98,w0,w1,w2,w3,w6],[w100,w0,w1,w2,w3,w6],[w55,w0,w2,w3,w6],[w31,w0,w1,w2,w3,w6],[w47,w0,w1,w2,w3,w6],[w218,w0,w1,w2,w3,w6],[w167,w0,w1,w2,w3,w6],[w237,w1,w2,w3,w6],[w43,w0,w1,w2,w3,w6],[w20,w0,w1,w2,w3,w6],[w20,w1,w2,w3,w6],[w0,w1,w2,w13,w3,w6],[w0,w1,w2,w22,w3,w6],[w0,w1,w2,w3,w419,w6],[w0,w1,w2,w3,w145,w6],[w0,w1,w2,w3,w6,w187],[w0,w1,w2,w3,w6,w424],[w0,w1,w2,w3,w6,w312],[w0,w2,w13,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 102) (nx := s34_x_7) (decHints s34_P 1394 [0xa040a040a083f4a2,0x4f2a07b2a06aa06a,0xa2e242424002aa0f,0xe0204044604a4aa0,0x2a004daa00a62262,0x93f84f0ea0440ea0,0x92faa040a06b0a0,0xb000baa0e4faa6aa,0xa1b7b7bcc82c1b80,0xb2d00b0ea00dca1d,0xb7b82e00b00b0ac0,0x2a7baa00ea00a5d7,0x263620e420e4247b,0x7ba2a7b7b2442636,0x236244244244227f,0x434424ed2442427b,0x6332232e42243446,0x242427b227b27b63,0x247b6b26b7b4273f,0xb7baa2637b2b5f36,0x232ab2ab2ab2e4f7,0x61f351fab2af2f2e,0x7b227b300f31f14f,0xdaa3322310faa31f,0x463e4a7baa27b7ba,0x2f70f5e61e420fee,0x416341436100fac0,0x166367b1416b16b1,0x31661b4f3a1a371f,0x1e613f6633636116,0x131616143f633f11,0x6637b1639b19b19b,0x135d323f12f13163,0x16b16b1416641466,0xf87b17b871f1aa14,0xf3e611616610e6a4,0x1a0f690f1166aa32,0x669b1a19b19b1616,0x80fa6aa16612f161,0x4f46b4402e40adaa,0xb6b0c5f6b6046b03,0x94f0a0a06b00e466,0xe400c0f8e40044,0x400e46b0440446b,0xbb9b7b7bbb6b0e,0xe400e407b0030f9b,0x6b6b0b3f6b60aa00,0xa3f6b6b07b6b6b06,0xe400d0f7e4000e40,0x406b040440446b00,0xbb9bbb9bbba40a0,0x83fde410f006d9b0,0xf6aa2e64aa5e4644,0x20e4247b251faae0,0xf24420e620e620e4,0x424224faba2aabf0,0xc1f2427b24424242,0x262e4221e461e424,0x42aa22cc252f2e62,0xf20e620e620e420e,0x20e442f27b27b2f0,0x2446244620e420e4,0x4a2a4a42ed242c1f,0x2264aa44221e463e,0x21da2d1f62f6aa66,0xf6bd01f6481f54f4,0x75f1e4a1f9d95f40,0xc0f4e1f4620f411f,0xa613f674f6d0faa4,0x2fdcaa85f64f32fa,0x1e4141441404041f,0x75f7e414144f6b,0x1641610e410e4144,0x416b0416b0416b04,0x6633f161664416b0,0x6b6b1d5f6b90f101,0x6b1a0a1e5f06b17b,0x2e94b94b61f0021f,0x2f49fd60f49f0fdd,0xf64fd1f62f97b7b5,0x6f21f9e0f94daa85,0xb6bc4f44b970f4b1,0x30f7b7b4b6b91f44,0x6905fd4f696daa4b,0xa923f7b7b971f03f,0xea7ba0e7b0ea80fa,0x2e2324240027b7b0,0x34400e1f24240404,0x406b0420e40446b0,0x606b06332231e06b,0x7b4429b00322f3,0x12616b0a0a068f02,0xf242614162e23112,0xb121161611662674,0xb19b16b1416b1417,0x3137b617b1626639,0x1c3f7b27b27b6621,0xaa7e400447b1a7ba,0x4aa0a072fa40ea00,0xa4004040446b044a,0xa9b89b8a40a0a04,0xaa00acdaa0a06aa0,0x1aa07baa0a0f5f,0xa60ea00aa2e61161,0x616114a4aa1a182f,0x1a1a141010101011,0x61a1a06a6a16166b,0x7baa1a179faa00aa,0x2e2321b20b002aa0,0xa0a5faf1f2aa00a,0x2f0b26f034a42a,0xb0a0a04a43e0200b,0xa6aa00a322363fa6,0x7bab0fa53faa0a06,0x6446aa0a7b2a2a0a,0xf646466464b1f644,0x643f2e60e4646411,0xf6b41f6b06fa0f2e,0x2d26f16f6b8d6bd3,335]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_x_8 := toC16 s34_d_8
theorem s34_n_8 : 21 = s34_d_8.length := rfl
def s34_d_9:=[[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_9 : LevelN true s34_T 9 s34_d_9 := levelStep_fast (nl := 21) (nx := s34_x_8) (decHints s34_P 42 [0xfd4ac460f46461e4,0x4bd00f4ed44d441f,0xd4f2f42d410f46cc,0xddc661f61d651f69,0x5d8d14fa]) s34_cfg s34_l_8 s34_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 10 := lowSearch s34_B s34_l_9 (by decide +kernel)

def s35_T : Nat := 7877622857727144
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (71777214294589695,7,[0,1,4,2],false) := mkSlice (w := 0) s35_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (6148914691236517205,6,[2,3,1,4],false) := mkSlice (w := 0) s35_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (3689348814741910323,6,[2,0,3,4],false) := mkSlice (w := 0) s35_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (1085102592571150095,6,[1,0,4,3],false) := mkSlice (w := 0) s35_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s35_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (17361641481138401520,5,[0,3,1,4],false) := mkSlice (w := 4) s35_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s35_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (18446462603027742720,4,[3,2,1,0],true) := mkSlice (w := 16) s35_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (1229782938247303441,4,[2,4,3],false) := mkSlice (w := 0) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_14 : SliceProp true s35_R s35_T (14355442858917939,4,[4,2,0],false) := mkSlice (w := 0) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_15 : SliceProp true s35_R s35_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_16 : SliceProp true s35_R s35_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_17 : SliceProp true s35_R s35_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s35_B s4_B s4_L (by decide +kernel)
def s35_Z : List SliceD := [(71777214294589695,7,[0,1,4,2],false),(6148914691236517205,6,[2,3,1,4],false),(3689348814741910323,6,[2,0,3,4],false),(1085102592571150095,6,[1,0,4,3],false),(12297829382473034410,5,[1,2,3,4],false),(17361641481138401520,5,[0,3,1,4],false),(361700864190383365,5,[1,3,4],false),(14757395258967641292,4,[0,3,2,4],false),(18446462603027742720,4,[3,2,1,0],true),(1229782938247303441,4,[2,4,3],false),(2459565876494606882,4,[2,3,4],false),(5787213827046133840,4,[3,1,4],false),(3472328296227680304,4,[0,3,4],false),(47851476196393130,4,[1,2,4],false),(14355442858917939,4,[4,2,0],false),(67555025218437360,4,[0,1,4],false),(868082074056920076,3,[0,3,4],false),(71776119077928960,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_17
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(1,[]),(5,[]),(3,[]),(6,[]),(7,[]),(0,[]),(10,[]),(9,[]),(12,[]),(15,[]),(8,[]),(13,[]),(14,[]),(16,[]),(11,[]),(0,[(3,1,2)]),(17,[]),(0,[(1,1,2)]),(15,[(3,1,2)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,5,7,10,11,12,13,14,15,16,17,19,20],[0,1,2,4,6,8,9,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,32,128,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576]
def s35_QM : List Nat := [1,2,4,16,64,256,512,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 21 21 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[1,3,0,5,8,6,11,10,2,4,7,9,13,12,15,14],[17,18,19,23,20,22,27,16,21,24,25,26,28]]
def s35_d_6:=[[w45,w0,w1,w2,w3,w6],[w167,w0,w2,w13,w3,w6],[w167,w0,w2,w3,w6,w187],[w168,w1,w2,w3,w6],[w0,w1,w2,w72,w3,w6],[w0,w1,w558,w3,w6],[w0,w28,w2,w3,w6,w187]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 163 [0xe211270e92b28008,0x1cb7cb11a66a12b0,0xe12b612b55770e6,0x59b9955995595466,0xb7229b9b550b0b22,0xe256b542b0e573b3,0x4e069e022756b6b2,0xe65e1545454541e1,0x1215592926608081,0x39e06611a66a112,0x221e65e15e41e12e,0x8550b50b558580b4,0x22755885]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 7 = s35_d_6.length := rfl
def s35_d_7:=[[w47,w0,w1,w2,w3,w6],[w167,w0,w1,w2,w3,w6],[w237,w0,w1,w2,w3,w6],[w0,w1,w28,w2,w3,w6],[w0,w1,w2,w13,w3,w6],[w0,w1,w2,w3,w6,w64],[w0,w1,w2,w3,w6,w187],[w0,w1,w2,w3,w6,w424]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 7) (nx := s35_x_6) (decHints s35_P 402 [0x20e1712181010181,0xe11e3911a0e163e1,0xe15e792e14e36331,0xb280b0504851e697,0xb5ba593b15179528,0x40b40b4e2a4b5b55,0x40b40b45b0b5b40b,0xb74b0e28b7e2ab22,0x5b4b5b4b73b73b73,0xc11e020e04021e0,0xa0e01b0e0991e0,0x35e41e384e089e08,0x5e02e201e21e1b5e,0x2bb6e23220222e08,0xb0e0a0e010e0900e,0x5e3000b0e00b0e00,0x82e1910e23221e1b,0xe3633eb101810181,0xab5e262212213e24,0xe1a2e191191e10e2,0xe611db0e1fb0e160,0x41e34e080e089e01,0x905e34020e0205e,0x2e0a01b2b2b1b12e,0xb40b0e2bb220801b,0xb40b47b0b7b40b40,0x7b3e204850580b40,0xb73b74b8b228b6e2,0x4b17951593b72b73,0x6ba57b5a4b6b2b2b,0x6331e1911e30e27b,0xe71e1018101814e3,0xe191e17120e1215,0x19162e1a11e64e19]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 8 = s35_d_7.length := rfl
def s35_d_8:=[[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 8) (nx := s35_x_7) (decHints s35_P 40 [0x8aa8aa8983828eb2,0xb2a2a292fb28b80c,0xeadb91c9a9a9ab2b,1]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def stop_T : Nat := 6795472578441781280
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,20,28),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,10,[3,4,5,0,2],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966859414961920,9,[4,5,1,0,2],false) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,9,[3,5,1,0,2],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,9,[4,1,0,2,3],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,9,[4,1,3,5,0],false) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (280375465148160,8,[5,1,2,0],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4278255360,8,[4,1,2,0],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12297829382473034410,7,[4,1,3,5,2],false) := mkSlice (w := 1) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446462603027742720,7,[1,3,5,0,2],false) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (56294136361779,7,[3,0,2,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (858993459,7,[0,2,4,3],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1095216660735,7,[5,1,0,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4042322160,7,[4,1,0,3],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (264913582878960,6,[3,5,1,0],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (2459565876494606882,6,[4,3,5,2],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3689292520605548544,6,[3,5,0,2],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (56075093029632,6,[0,2,5],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (855651072,6,[0,2,4],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (281470681743360,5,[1,3,0,2],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (17294086455919964160,5,[4,5,1,0],false) := mkSlice (w := 12) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (17361376567555522560,5,[1,3,5,0],false) := mkSlice (w := 20) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2863311530,5,[4,1,2,3],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446462598732840960,5,[1,3,0,2],false) := mkSlice (w := 48) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1030792151280,5,[1,5,0],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,5,3,2],false) := mkSlice (w := 3) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (13889313184910721216,4,[4,5,3,0],false) := mkSlice (w := 6) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (71776119077928960,4,[1,0,2,5],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (16711935,4,[4,0,2,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (730144440490,4,[5,1,2],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4278190080,4,[1,0,2],false) := mkSlice (w := 24) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (56294136348672,4,[3,0,2],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (280375465082880,4,[1,0,2],false) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (9570295239278626,4,[4,2,5],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2449995581255328256,4,[4,5,2],false) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3458817291183992832,4,[4,5,0],false) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (52982716575792,4,[3,0,5],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3472275313511104512,4,[3,5,0],false) := mkSlice (w := 20) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (186916976765440,4,[5,1,2],false) := mkSlice (w := 9) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (219043332147,4,[0,2,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (263882790727680,4,[5,1,0],false) := mkSlice (w := 12) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (572662306,4,[2,4,3],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (2852170240,4,[4,1,2],false) := mkSlice (w := 9) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (4026593280,4,[4,1,0],false) := mkSlice (w := 12) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (3689292519746568192,4,[3,0,2],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (4042260480,4,[1,0,3],false) := mkSlice (w := 20) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (18374686479671623680,4,[1,0,2],false) := mkSlice (w := 56) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (1095216660480,3,[1,0,2],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (38281180957114504,3,[4,5,2],false) := mkSlice (w := 3) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (54044020174749888,3,[4,5,0],false) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (67553994426286080,3,[1,0,5],false) := mkSlice (w := 20) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (2694881440,3,[3,1,4],true) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (15728880,3,[4,0,1],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,10,[3,4,5,0,2],false),(18374966859414961920,9,[4,5,1,0,2],false),(281470681808895,9,[3,5,1,0,2],false),(4294967295,9,[4,1,0,2,3],false),(17361641481138401520,9,[4,1,3,5,0],false),(280375465148160,8,[5,1,2,0],false),(4278255360,8,[4,1,2,0],false),(12297829382473034410,7,[4,1,3,5,2],false),(18446462603027742720,7,[1,3,5,0,2],false),(56294136361779,7,[3,0,2,5],false),(858993459,7,[0,2,4,3],false),(1095216660735,7,[5,1,0,2],false),(4042322160,7,[4,1,0,3],false),(264913582878960,6,[3,5,1,0],false),(2459565876494606882,6,[4,3,5,2],false),(3689292520605548544,6,[3,5,0,2],false),(56075093029632,6,[0,2,5],false),(855651072,6,[0,2,4],false),(281470681743360,5,[1,3,0,2],false),(17294086455919964160,5,[4,5,1,0],false),(17361376567555522560,5,[1,3,5,0],false),(2863311530,5,[4,1,2,3],false),(18446462598732840960,5,[1,3,0,2],false),(1030792151280,5,[1,5,0],false),(9838263505978427528,4,[4,5,3,2],false),(13889313184910721216,4,[4,5,3,0],false),(71776119077928960,4,[1,0,2,5],false),(16711935,4,[4,0,2,1],false),(730144440490,4,[5,1,2],false),(4278190080,4,[1,0,2],false),(56294136348672,4,[3,0,2],false),(280375465082880,4,[1,0,2],false),(9570295239278626,4,[4,2,5],false),(2449995581255328256,4,[4,5,2],false),(3458817291183992832,4,[4,5,0],false),(52982716575792,4,[3,0,5],false),(3472275313511104512,4,[3,5,0],false),(186916976765440,4,[5,1,2],false),(219043332147,4,[0,2,5],false),(263882790727680,4,[5,1,0],false),(572662306,4,[2,4,3],false),(808464432,4,[0,3,4],false),(2852170240,4,[4,1,2],false),(4026593280,4,[4,1,0],false),(858980352,4,[0,2,3],false),(3689292519746568192,4,[3,0,2],false),(4042260480,4,[1,0,3],false),(18374686479671623680,4,[1,0,2],false),(1095216660480,3,[1,0,2],false),(38281180957114504,3,[4,5,2],false),(54044020174749888,3,[4,5,0],false),(67553994426286080,3,[1,0,5],false),(2694881440,3,[3,1,4],true),(15728880,3,[4,0,1],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(20,[]),(18,[]),(12,[]),(28,[]),(8,[]),(21,[]),(36,[]),(7,[]),(15,[]),(23,[]),(46,[]),(11,[]),(29,[]),(30,[]),(5,[]),(31,[]),(6,[]),(12,[(0,0,2)]),(52,[]),(22,[]),(12,[(0,2,0),(1,4,1)]),(14,[]),(42,[]),(19,[]),(40,[]),(43,[]),(4,[]),(39,[]),(26,[]),(32,[]),(46,[(1,0,1)]),(27,[]),(6,[(0,2,3)]),(10,[]),(17,[]),(32,[(1,0,2)]),(9,[]),(24,[]),(37,[]),(25,[]),(16,[(0,0,2)]),(0,[]),(5,[(0,2,3)]),(12,[(2,0,2)]),(11,[(0,2,3)]),(17,[(0,0,2)]),(44,[]),(49,[]),(48,[]),(5,[(0,0,3)]),(17,[(0,0,1)]),(34,[(1,0,1)]),(6,[(0,3,0),(1,4,1)]),(12,[(0,0,3)]),(45,[]),(34,[]),(28,[(1,0,1)]),(5,[(0,3,0),(1,4,1)]),(11,[(0,0,2)]),(6,[(0,0,3)]),(23,[(0,1,2)]),(53,[]),(29,[(1,0,1)]),(5,[(0,0,3),(0,2,3)]),(35,[]),(41,[]),(11,[(0,2,0),(1,4,1)]),(11,[(3,0,2)]),(11,[(0,0,2),(0,2,3)]),(11,[(0,2,3),(0,2,0),(1,5,1)]),(12,[(2,0,3)]),(11,[(0,2,3),(2,4,0)]),(16,[(0,0,2),(0,0,1)]),(30,[(0,0,2)]),(42,[(1,0,1)]),(0,[(0,3,4),(1,1,2),(0,5,6)]),(5,[(0,3,2),(0,4,0)]),(0,[(0,3,4),(1,1,2),(0,3,6)]),(5,[(0,3,2),(0,3,0),(1,5,1)]),(5,[(3,0,3)]),(0,[(1,1,2),(0,3,5),(3,6,4)]),(0,[(1,1,2),(0,3,5)]),(9,[(0,1,2),(0,4,3)]),(4,[(3,0,4)]),(43,[(1,0,1)]),(6,[(2,2,3)]),(6,[(2,0,3)]),(0,[(1,1,2),(0,3,5),(0,6,4)]),(50,[]),(6,[(0,0,2)]),(16,[(0,0,1)]),(23,[(3,1,2)]),(31,[(1,0,1)]),(5,[(0,3,2),(3,4,0)]),(4,[(1,0,4)]),(5,[(0,0,2),(0,2,3)]),(5,[(0,0,2)]),(5,[(0,3,0),(3,4,2)]),(2,[(3,3,4)]),(47,[]),(6,[(0,0,3),(0,2,3)]),(2,[(0,3,4),(0,5,1),(1,6,2)]),(36,[(3,1,2)]),(0,[(0,4,0),(1,1,2),(0,3,6)]),(6,[(0,3,2),(0,3,0),(1,5,1)]),(0,[(0,3,4)]),(0,[(1,1,2),(0,3,4)]),(5,[(0,3,2),(2,4,0)]),(0,[(0,3,4),(1,1,2),(3,5,6)]),(0,[(0,0,4),(0,3,4)]),(0,[(0,3,4),(1,1,2),(0,4,6)]),(0,[(3,3,4),(1,1,2),(0,3,6)]),(13,[(2,1,3)]),(18,[(0,2,3)]),(29,[(0,1,2)]),(0,[(2,3,2),(1,1,2),(0,3,6)]),(0,[(0,3,4),(2,5,2),(1,1,2)]),(51,[]),(6,[(0,3,0),(3,4,2)]),(0,[(0,3,4),(1,1,2),(0,0,6)]),(0,[(1,1,2),(0,0,4),(0,3,4)]),(6,[(0,3,2),(0,4,0),(1,5,1)]),(3,[(3,0,2)]),(0,[(0,3,4),(1,5,2)]),(0,[(0,3,4),(2,5,2)]),(6,[(0,3,2),(0,4,0)]),(16,[(0,0,1),(0,3,2)]),(3,[(1,0,2)]),(6,[(0,0,2),(0,2,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(6,[(3,0,3)]),(5,[(0,3,2),(1,4,0)]),(6,[(0,3,2),(3,4,0)]),(0,[(1,1,2),(3,2,3),(0,3,4)]),(0,[(2,4,2),(1,1,2),(0,3,6)]),(2,[(0,3,1),(0,5,4),(1,6,2)]),(0,[(0,0,4)]),(28,[(3,0,1)]),(0,[(1,1,2),(3,3,4)]),(2,[(0,3,1),(0,5,4)]),(17,[(0,0,2),(0,0,1)]),(0,[(0,3,4),(2,5,1)]),(2,[(3,1,3),(0,3,4)]),(17,[(0,0,1),(0,3,2)]),(0,[(3,3,4),(1,1,2),(3,5,6)]),(0,[(1,1,2)]),(4,[(3,2,4)]),(17,[(0,1,2)]),(0,[(1,1,2),(3,2,3)]),(11,[(0,2,3),(1,4,0)]),(2,[(0,3,4),(0,3,1),(3,6,4)]),(33,[]),(1,[(2,3,4)]),(4,[(1,2,4)]),(5,[(2,2,3)]),(17,[(3,1,2)]),(37,[(1,0,1)]),(39,[(3,0,1)]),(0,[(0,3,4),(1,5,1)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,2),(0,4,5)]),(0,[(3,1,3),(0,3,4)]),(0,[(3,2,3),(0,3,4)]),(2,[(1,3,1),(0,4,5)]),(5,[(0,2,0),(2,3,4)]),(9,[(3,1,2),(0,1,3)]),(0,[(0,3,4),(2,5,1),(0,4,0)]),(2,[(0,3,4),(0,5,1),(3,6,4)]),(0,[(3,2,3)]),(0,[(3,3,4)]),(2,[(3,1,4)]),(6,[(3,0,2)]),(43,[(3,1,2)]),(0,[(2,1,2),(0,3,4)]),(6,[(2,2,3),(0,0,3)]),(11,[(0,2,3),(0,4,0)]),(0,[(0,3,4),(1,5,1),(0,4,0)]),(0,[(0,3,4),(1,5,2),(0,4,0)]),(0,[(0,3,4),(2,5,2),(0,4,0)]),(0,[(1,1,2),(3,2,3),(0,0,4)]),(2,[(0,1,4),(0,1,3),(0,3,4)]),(2,[(0,4,1),(0,3,5),(1,6,2)]),(5,[(0,3,2),(0,4,0),(1,5,1)]),(0,[(3,1,3)]),(17,[(2,0,1)]),(40,[(0,0,2)]),(0,[(0,0,3),(0,3,4)]),(0,[(0,3,4),(0,5,0)]),(0,[(3,2,3),(0,0,4)]),(2,[(2,3,1),(3,5,4)]),(6,[(0,3,0),(0,4,2)]),(0,[(0,3,4),(2,3,1),(3,6,0)]),(0,[(0,3,4),(2,5,1),(3,6,0)]),(0,[(0,4,0),(1,1,2),(3,5,6)]),(2,[(3,3,4),(0,3,1),(1,6,2)]),(6,[(0,3,0),(0,4,2),(1,5,1)]),(6,[(3,3,2),(0,3,0),(1,5,1)]),(5,[(1,0,3)]),(31,[(0,1,2)]),(0,[(0,3,4),(3,5,0)]),(0,[(1,1,2),(0,0,5)]),(0,[(1,1,2),(3,2,4)]),(0,[(1,3,2),(0,4,5)]),(2,[(0,1,4),(0,1,3)]),(2,[(2,1,3),(0,3,4)]),(2,[(3,3,1),(3,5,4)]),(5,[(0,2,0),(0,3,4)]),(6,[(1,2,3),(0,2,3)]),(6,[(2,0,3),(0,2,3)]),(6,[(3,3,0),(3,4,2)]),(6,[(3,3,2),(3,4,0)]),(0,[(0,3,4),(0,4,0),(1,5,6)]),(0,[(0,3,4),(0,4,0),(1,6,2)]),(0,[(0,3,4),(2,5,1),(1,6,2)]),(2,[(0,3,4),(2,5,1),(3,6,4)]),(0,[(1,1,3)]),(0,[(3,2,4)]),(12,[(0,2,3)]),(13,[(1,1,3)]),(29,[(1,0,2)]),(45,[(0,0,2)]),(0,[(0,4,0),(2,3,5)]),(3,[(1,2,0),(0,3,5)]),(6,[(2,0,2),(0,2,3)]),(11,[(0,2,3),(3,4,0)]),(12,[(2,0,3),(1,1,2)]),(0,[(0,3,4),(0,4,0),(2,3,6)]),(0,[(0,3,4),(1,1,2),(3,3,6)]),(0,[(0,4,0),(1,5,2),(0,3,6)]),(0,[(1,1,2),(0,0,5),(2,4,6)]),(0,[(1,1,2),(3,3,5),(3,6,4)]),(0,[(3,2,3),(0,0,4),(0,3,4)]),(2,[(0,3,1),(1,5,2),(0,5,4)]),(2,[(0,3,4),(3,5,1),(0,3,1)]),(5,[(0,3,2),(0,4,0),(3,5,2)]),(6,[(0,3,2),(3,4,0),(0,3,0)]),(6,[(2,2,0),(3,4,3),(1,5,1)]),(0,[(1,2,3)]),(0,[(3,1,4)]),(6,[(3,2,3)]),(36,[(1,0,1)]),(40,[(0,1,2)]),(0,[(0,4,0),(1,5,2)]),(0,[(1,1,2),(3,3,5)]),(0,[(2,4,1),(3,5,3)]),(2,[(3,3,4),(3,5,1)]),(16,[(0,1,2),(0,0,3)]),(0,[(0,3,4),(0,4,0),(1,3,6)]),(0,[(0,3,4),(2,5,1),(3,6,4)]),(0,[(0,4,0),(1,5,2),(1,1,2)]),(0,[(2,1,2),(0,0,4),(0,3,4)]),(0,[(2,3,2),(1,1,2),(0,4,6)]),(0,[(3,1,3),(0,0,4),(0,3,4)]),(5,[(0,3,2),(3,4,0),(0,3,0)]),(0,[(0,0,3)]),(1,[(1,3,4)]),(6,[(1,0,3)]),(16,[(3,0,2)]),(31,[(1,0,2)]),(36,[(0,1,2)]),(0,[(1,3,1),(0,4,5)]),(0,[(2,1,2),(3,3,4)]),(0,[(2,3,1),(1,5,2)]),(0,[(2,3,1),(3,5,0)]),(0,[(2,3,1),(3,5,4)]),(0,[(2,3,2),(3,5,4)]),(0,[(3,1,3),(0,0,4)]),(2,[(3,3,4),(0,1,3)]),(5,[(1,3,0),(0,2,4)]),(5,[(3,0,3),(0,2,3)]),(6,[(0,2,0),(0,3,4)]),(6,[(1,3,0),(0,2,4)]),(6,[(2,2,0),(3,4,3)]),(9,[(0,2,3),(0,1,2)]),(23,[(0,2,1),(1,3,0)]),(0,[(0,3,4),(1,5,1),(2,6,2)]),(0,[(0,3,4),(2,3,1),(1,6,2)]),(0,[(0,4,0),(1,1,2),(3,3,6)]),(0,[(1,1,2),(0,0,5),(1,6,2)]),(0,[(2,4,2),(1,1,2),(3,3,6)]),(0,[(3,3,4),(1,1,2),(0,0,6)]),(2,[(0,3,4),(3,5,1),(0,4,1)]),(2,[(0,4,1),(0,3,5),(3,6,4)]),(5,[(0,3,2),(0,3,0),(3,5,2)]),(6,[(0,2,0),(0,3,4),(1,5,1)]),(6,[(0,3,2),(3,4,0),(0,2,0)]),(11,[(0,2,3),(2,4,0),(3,4,0)]),(0,[(2,1,2)]),(37,[(0,0,2)]),(42,[(0,0,2)]),(46,[(1,0,2)]),(0,[(0,4,0),(1,3,5)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,3,1),(2,5,2)]),(0,[(2,4,1),(1,5,2)]),(2,[(0,1,4),(2,1,3)]),(2,[(3,3,4),(0,3,4)]),(3,[(1,2,0),(3,1,5)]),(9,[(0,2,3),(0,1,3)]),(9,[(3,1,3),(0,1,2)]),(12,[(0,0,3),(1,1,2)]),(12,[(2,0,3),(3,1,2)]),(0,[(0,3,4),(1,5,2),(2,3,2)]),(0,[(0,3,4),(1,5,2),(2,5,2)]),(0,[(0,4,0),(1,3,5),(1,1,2)]),(0,[(0,4,0),(2,3,5),(1,1,2)]),(0,[(1,3,2),(0,4,0),(0,4,5)]),(0,[(2,3,2),(1,1,2),(0,0,6)]),(0,[(2,3,2),(3,5,4),(1,1,2)]),(2,[(0,1,4),(2,1,3),(0,3,4)]),(2,[(0,3,1),(1,5,2),(0,6,4)]),(2,[(0,3,1),(1,5,2),(3,5,4)]),(2,[(0,3,1),(1,5,2),(3,6,4)]),(2,[(0,3,4),(0,5,1),(3,5,1)]),(5,[(0,3,2),(1,4,0),(0,3,0)]),(9,[(0,2,3),(0,1,3),(0,1,2)]),(0,[(2,0,3)]),(0,[(3,0,4)]),(6,[(1,2,3)]),(12,[(3,2,3)]),(14,[(1,0,3)]),(14,[(3,0,3)]),(30,[(0,1,2)]),(38,[(0,0,1)]),(38,[(0,0,2)]),(0,[(2,1,2),(0,0,4)]),(0,[(3,3,0),(3,5,4)]),(0,[(3,3,4),(1,5,2)]),(2,[(0,4,1),(3,3,5)]),(2,[(3,1,3),(3,3,4)]),(2,[(3,3,4),(1,5,1)]),(4,[(2,4,0),(1,5,2)]),(5,[(1,3,0),(3,1,4)]),(6,[(1,3,0),(3,1,4)]),(6,[(3,0,3),(0,2,3)]),(12,[(0,0,3),(3,1,2)]),(12,[(0,3,0),(1,1,4)]),(12,[(0,3,0),(1,2,4)]),(0,[(0,4,0),(1,1,2),(0,5,6)]),(0,[(1,1,2),(0,0,5),(1,3,6)]),(0,[(1,1,2),(0,0,5),(2,3,6)]),(0,[(1,1,2),(0,3,5),(0,0,5)]),(0,[(2,3,1),(0,4,0),(1,5,6)]),(0,[(2,3,1),(3,5,0),(2,4,6)]),(0,[(2,4,2),(1,1,2),(0,0,6)]),(0,[(2,4,2),(1,1,2),(0,4,6)]),(2,[(0,3,1),(1,5,2),(0,4,1)]),(2,[(0,3,4),(0,5,1),(1,5,1)]),(2,[(0,3,4),(3,5,4),(2,5,1)]),(2,[(0,4,1),(3,3,5),(3,6,4)]),(5,[(0,3,0),(1,4,1),(0,4,2)]),(5,[(0,3,0),(1,4,1),(0,5,2)]),(5,[(0,3,0),(1,4,1),(3,4,2)]),(5,[(0,3,0),(1,4,1),(3,5,2)]),(5,[(0,3,2),(1,4,0),(3,1,5)]),(5,[(0,3,2),(2,4,0),(3,4,0)]),(6,[(0,3,0),(1,4,1),(0,4,2)]),(6,[(0,3,0),(1,4,1),(3,4,2)]),(6,[(0,3,2),(0,4,0),(3,5,2)]),(6,[(1,3,2),(0,3,2),(3,5,4)]),(12,[(0,3,0),(1,2,1),(0,5,0)]),(28,[(3,1,2)]),(32,[(2,1,2)]),(44,[(0,1,2)]),(0,[(0,3,0),(3,5,4)]),(1,[(3,3,4),(0,3,4)]),(2,[(1,1,3),(0,3,4)]),(5,[(0,0,2),(0,0,3)]),(5,[(0,0,2),(2,0,3)]),(5,[(0,2,0),(3,3,4)]),(5,[(2,3,0),(3,4,2)]),(6,[(0,0,2),(0,0,3)]),(6,[(0,3,2),(1,4,0)]),(6,[(0,3,2),(2,4,0)]),(9,[(0,1,3),(3,4,2)]),(10,[(0,0,2),(3,4,1)]),(16,[(0,0,1),(2,3,2)]),(16,[(0,0,1),(3,3,2)]),(16,[(2,0,2),(0,0,1)]),(17,[(0,1,2),(0,0,1)]),(0,[(0,4,0),(1,3,5),(2,6,2)]),(0,[(1,1,2),(0,3,5),(0,4,5)]),(0,[(1,3,1),(0,4,0),(0,4,5)]),(0,[(1,3,1),(0,4,0),(2,5,2)]),(0,[(2,3,2),(1,1,2),(3,3,6)]),(2,[(0,3,4),(2,3,1),(3,5,1)]),(2,[(0,3,4),(3,5,4),(1,5,1)]),(5,[(0,0,2),(0,0,3),(0,2,3)]),(5,[(0,0,2),(2,0,3),(0,2,3)]),(5,[(0,2,0),(0,3,4),(3,5,2)]),(5,[(0,3,0),(1,4,1),(0,2,0)]),(5,[(0,3,2),(0,4,0),(1,4,0)]),(5,[(0,3,2),(0,4,0),(3,4,0)]),(5,[(0,3,2),(1,3,2),(0,5,0)]),(5,[(0,3,2),(1,3,2),(2,4,0)]),(5,[(0,3,2),(1,4,0),(0,2,0)]),(5,[(0,3,2),(2,4,0),(3,5,2)]),(5,[(0,3,2),(3,4,0),(2,3,0)]),(5,[(3,3,0),(3,4,2),(0,2,0)]),(6,[(0,2,0),(0,3,4),(3,5,0)]),(6,[(0,3,0),(1,4,1),(0,5,2)]),(6,[(0,3,0),(1,4,1),(3,5,2)]),(6,[(0,3,2),(0,3,0),(3,5,2)]),(6,[(0,3,2),(0,4,0),(1,4,0)]),(6,[(0,3,2),(1,4,0),(0,3,0)]),(6,[(0,3,2),(1,4,0),(3,1,5)]),(11,[(0,2,3),(1,0,4),(2,5,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,13,17,18,21,22,23,26,27,28,30,34,35,38,42,43,44,46,49,57],[1,3,4,7,10,12,14,15,20,24,29,31,36,39,40,45,48,53,55])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,8192,131072,262144,2097152,4194304,8388608,67108864,134217728,268435456,1073741824,17179869184,34359738368,274877906944,4398046511104,8796093022208,17592186044416,70368744177664,562949953421312,144115188075855872]
def stop_QM : List Nat := [2,8,16,128,1024,4096,16384,32768,1048576,16777216,536870912,2147483648,68719476736,549755813888,1099511627776,35184372088832,281474976710656,9007199254740992,36028797018963968]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 409 409 524287 20 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,4398054899728,2]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1048575]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,3,1,2,6,10,9,5,18,20,13,12,17,25,4,15],[8,22,11,24,32,7,35,14,23,40,16,29,21,19,44,30],[52,42,43,47,60,51,50,53,69,31,45,67,48,34,71,58],[63,49,28,66,93,76,33,37,70,72,59,57,121,54,68,74],[75,26,56,95,62,85,78,89,39,97,91,77,79,80,86,27],[73,83,64,81,101,84,87,82,55,61,102,109,410,413,103,132],[409,417,94,98,106,108,420,38,150,414,437,100,104,110,111,415],[419,426,428,472,497,512,107,122,416,478,105,115,131,421,427,434],[436,438,116,418,422,433,440,442,474,481,487,119,120,125,411,412],[430,461,486,504,510,531,113,118,123,127,439,441,446,450,469,513],[517,65,124,134,423,429,445,449,460,462,468,470,471,479,489,494],[501,503,565,732,114,135,141,151,431,432,435,443,444,448,454,456],[457,459,463,467,477,488,490,493,500,511,514,518,528,566,604,639],[645,661,46,117,133,138,139,145,147,197,464,465,473,475,476,492],[498,506,508,515,545,564,572,602,609,647,656,727,806,807,41,128],[142,143,208,241,424,458,466,480,482,484,485,495,502,505,516,521],[522,527,532,535,538,555,559,561,569,578,579]]
def stop_d_2:=[[w484,w7,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3:=[[w14,w21,w18,w9],[w14,w18,w9,w392],[w344,w0,w62,w408],[w494,w7,w77,w4],[w7,w48,w42,w81],[w7,w9,w567,w4],[w7,w9,w261,w30],[w7,w409,w77,w4],[w7,w410,w30,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 1 [0x52f]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 9 = stop_d_3.length := rfl
def stop_d_4:=[[w125,w16,w0,w63,w4],[w125,w16,w1,w92,w4],[w126,w7,w9,w8,w4],[w14,w135,w18,w9,w2],[w14,w21,w17,w16,w1],[w14,w21,w18,w10,w1],[w14,w21,w7,w9,w4],[w14,w35,w7,w48,w12],[w14,w56,w18,w10,w8],[w14,w19,w18,w9,w3],[w14,w18,w10,w1,w26],[w14,w18,w10,w9,w8],[w14,w18,w9,w8,w6],[w14,w18,w9,w8,w4],[w14,w18,w9,w15,w3],[w14,w139,w9,w8,w4],[w14,w139,w28,w8,w4],[w14,w7,w1,w48,w26],[w14,w7,w9,w26,w4],[w14,w7,w9,w8,w4],[w14,w7,w8,w77,w4],[w146,w18,w7,w9,w8],[w146,w7,w9,w8,w80],[w11,w135,w18,w9,w2],[w11,w21,w17,w9,w2],[w11,w21,w7,w9,w4],[w11,w35,w7,w48,w12],[w11,w7,w9,w26,w4],[w11,w7,w9,w8,w4],[w11,w7,w8,w77,w4],[w11,w34,w9,w8,w4],[w188,w7,w9,w8,w4],[w53,w21,w7,w9,w4],[w53,w7,w9,w26,w4],[w319,w7,w9,w8,w4],[w231,w7,w9,w8,w4],[w33,w111,w16,w63,w4],[w165,w7,w9,w8,w4],[w323,w7,w8,w77,w4],[w324,w7,w9,w8,w4],[w119,w18,w7,w9,w8],[w44,w0,w1,w48,w42],[w135,w0,w23,w2,w99],[w110,w361,w1,w2,w4],[w110,w0,w1,w298,w4],[w110,w0,w1,w62,w4],[w336,w0,w9,w8,w4],[w452,w0,w208,w62,w4],[w337,w0,w2,w81,w4],[w344,w0,w1,w208,w62],[w21,w120,w0,w1,w15],[w21,w17,w7,w23,w5],[w21,w17,w7,w9,w5],[w21,w18,w7,w9,w5],[w21,w7,w9,w30,w4],[w21,w171,w0,w1,w15],[w21,w0,w23,w2,w118],[w21,w0,w9,w91,w4],[w41,w7,w296,w3,w4],[w41,w7,w48,w12,w5],[w458,w7,w9,w3,w4],[w349,w0,w2,w3,w271],[w50,w7,w48,w26,w5],[w196,w0,w1,w208,w4],[w196,w0,w1,w42,w4],[w35,w138,w28,w12,w4],[w35,w7,w48,w12,w40],[w35,w0,w48,w42,w12],[w475,w0,w1,w62,w4],[w19,w7,w9,w3,w99],[w120,w0,w1,w62,w4],[w120,w0,w15,w63,w4],[w120,w1,w15,w92,w4],[w120,w28,w2,w81,w4],[w360,w0,w152,w2,w4],[w18,w7,w9,w392,w5],[w18,w7,w9,w398,w3],[w138,w0,w1,w62,w4],[w138,w28,w2,w81,w4],[w7,w10,w1,w8,w426],[w7,w181,w78,w30,w4],[w7,w0,w77,w30,w4],[w7,w508,w9,w3,w4],[w7,w1,w48,w42,w12],[w7,w1,w405,w30,w4],[w7,w23,w39,w30,w4],[w7,w296,w9,w8,w4],[w7,w390,w9,w8,w4],[w7,w48,w9,w26,w5],[w7,w48,w2,w81,w40],[w7,w9,w539,w3,w4],[w7,w9,w207,w12,w5],[w7,w9,w8,w153,w4],[w7,w9,w8,w394,w4],[w7,w9,w8,w261,w5],[w7,w9,w8,w30,w4],[w7,w9,w91,w12,w4],[w7,w9,w32,w12,w4],[w7,w9,w398,w3,w80],[w7,w9,w42,w12,w4],[w7,w9,w42,w3,w4],[w7,w9,w15,w3,w99],[w7,w9,w163,w30,w4],[w7,w9,w39,w30,w4],[w7,w9,w78,w30,w4],[w7,w9,w262,w30,w4],[w7,w28,w42,w81,w4],[w7,w8,w410,w5,w4],[w7,w108,w77,w30,w4],[w7,w77,w30,w4],[w497,w0,w1,w42,w4],[w66,w0,w152,w62,w4],[w171,w0,w15,w63,w4],[w171,w1,w15,w92,w4],[w0,w1,w173,w62,w40],[w0,w1,w385,w62,w40],[w0,w1,w208,w210,w4],[w0,w1,w42,w210,w4],[w0,w23,w26,w91,w4],[w0,w23,w2,w3,w271],[w0,w37,w42,w81,w4],[w0,w48,w42,w2,w81],[w0,w9,w26,w91,w4],[w0,w9,w2,w261,w30],[w0,w8,w547,w77,w4],[w0,w208,w62,w408,w4],[w0,w2,w409,w77,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 9) (nx := stop_x_3) (decHints stop_P 61 [0xac52f52fdc52f12f,0xf9a1faca9facdc9,0xf54dc52fdcdc35f9,0xfacdc12fed0b0b90,0x2fbba9f9e2f62f22,0xf43f0e9ed43fa9f2,0x3fac45facdc62f22,0xf22facdcbbacacd,0x5fa1fac43f641df9,0xd3f3]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 127 = stop_d_4.length := by decide +kernel
def stop_d_5_0:=[[w82,w7,w1,w39,w30,w4],[w51,w7,w1,w39,w30,w4],[w51,w76,w1,w2,w39,w4],[w125,w44,w0,w1,w48,w2],[w125,w21,w0,w1,w15],[w125,w16,w0,w1,w26,w4],[w125,w0,w1,w15,w92,w4],[w125,w0,w15,w63,w4],[w126,w7,w10,w1,w8,w4],[w126,w0,w9,w8,w2,w4],[w274,w21,w0,w1,w15,w2],[w274,w0,w15,w2,w63,w4],[w214,w19,w18,w0,w1,w3],[w214,w18,w0,w23,w2,w3],[w214,w18,w0,w9,w2,w3],[w214,w180,w0,w1,w2,w3],[w214,w0,w23,w2,w3,w80],[w14,w36,w18,w1,w8,w4],[w14,w36,w16,w1,w8,w4],[w14,w21,w29,w7,w1,w4],[w14,w21,w17,w7,w1,w6],[w14,w21,w17,w7,w1,w4],[w14,w21,w18,w0,w1,w6],[w14,w21,w18,w0,w1,w4],[w14,w21,w16,w0,w1,w4],[w14,w21,w7,w10,w1,w4],[w14,w21,w7,w1,w28,w4],[w14,w345,w7,w0,w1,w4],[w14,w41,w7,w9,w3,w4],[w14,w83,w7,w1,w8,w4],[w14,w29,w137,w7,w8,w4],[w14,w29,w18,w1,w8,w6],[w14,w29,w18,w1,w8,w4],[w14,w29,w18,w1,w15,w3],[w14,w29,w16,w1,w8,w4],[w14,w29,w7,w1,w26,w4],[w14,w29,w7,w8,w78,w4],[w14,w35,w18,w10,w1,w3],[w14,w35,w16,w28,w3,w4],[w14,w35,w7,w9,w3,w4],[w14,w35,w7,w28,w12,w4],[w14,w166,w7,w1,w8,w4],[w14,w56,w18,w10,w2,w3],[w14,w56,w7,w10,w8,w4],[w14,w112,w16,w0,w8,w4],[w14,w25,w7,w9,w3,w4],[w14,w19,w18,w10,w1,w3],[w14,w19,w7,w9,w3,w4],[w14,w17,w16,w1,w8,w4],[w14,w17,w7,w1,w26,w4],[w14,w17,w10,w9,w2,w3],[w14,w17,w23,w2,w3,w4],[w14,w18,w10,w1,w8],[w14,w18,w10,w1,w8,w6],[w14,w18,w10,w1,w8,w4],[w14,w18,w10,w1,w15,w3],[w14,w18,w10,w1,w2,w12],[w14,w18,w10,w9,w2,w3],[w14,w18,w0,w1,w26,w15],[w14,w18,w0,w1,w26,w4],[w14,w18,w0,w1,w15,w12],[w14,w18,w9,w2,w3,w6],[w14,w18,w9,w2,w3,w4],[w14,w16,w0,w1,w26,w4],[w14,w16,w0,w23,w8,w4],[w14,w16,w1,w28,w8,w4],[w14,w16,w1,w8,w39,w4],[w14,w139,w0,w1,w8,w4],[w14,w139,w9,w2,w3,w4],[w14,w7,w10,w1,w26,w4],[w14,w7,w10,w9,w8,w4],[w14,w7,w181,w1,w8,w4],[w14,w7,w182,w1,w8,w4],[w14,w7,w0,w1,w173,w12],[w14,w7,w0,w1,w162,w4],[w14,w7,w0,w1,w105,w4],[w14,w7,w0,w23,w8,w4],[w14,w7,w0,w9,w8,w4],[w14,w7,w1,w205,w8,w4],[w14,w7,w1,w524,w8,w4],[w14,w7,w1,w295,w8,w4],[w14,w7,w1,w48,w8,w4],[w14,w7,w1,w48,w15,w3],[w14,w7,w1,w48,w2,w12],[w14,w7,w1,w9,w8,w4],[w14,w7,w1,w28,w26,w4],[w14,w7,w1,w8,w301,w4],[w14,w7,w1,w8,w108,w4],[w14,w7,w9,w8,w6,w4],[w14,w7,w9,w8,w4],[w14,w7,w9,w32,w3,w4],[w14,w7,w9,w15,w3,w4],[w14,w7,w9,w2,w12,w4],[w14,w7,w9,w2,w3,w4],[w14,w7,w28,w8,w187,w4],[w14,w7,w28,w8,w4,w124],[w14,w7,w28,w260,w3,w4],[w14,w10,w1,w174,w2,w3],[w14,w0,w1,w174,w15,w3],[w14,w0,w1,w174,w2,w12],[w14,w0,w23,w32,w3,w4],[w14,w0,w23,w15,w3,w4],[w14,w0,w23,w2,w12,w4],[w14,w0,w23,w2,w3,w4],[w88,w21,w34,w0,w1,w4],[w88,w29,w34,w1,w8,w4],[w88,w16,w0,w1,w8,w4],[w88,w34,w0,w1,w26,w4],[w88,w0,w69,w1,w15,w3],[w88,w0,w23,w2,w3,w4],[w146,w41,w7,w9,w3,w4],[w146,w19,w18,w0,w1,w3],[w146,w19,w7,w9,w3,w4],[w146,w18,w7,w9,w2,w3],[w146,w18,w0,w23,w2,w3],[w146,w18,w0,w9,w2,w3],[w146,w7,w9,w15,w3,w4],[w146,w7,w9,w2,w3,w80],[w11,w44,w0,w1,w48,w2],[w11,w21,w29,w7,w1,w4],[w11,w21,w17,w7,w1,w4],[w11,w21,w17,w34,w1,w4],[w11,w21,w17,w10,w1,w2],[w11,w21,w7,w10,w1,w4],[w11,w21,w7,w1,w28,w4],[w11,w21,w34,w0,w1,w4],[w11,w21,w10,w9,w2,w4],[w11,w21,w0,w1,w86,w4],[w11,w21,w0,w9,w2,w4],[w11,w21,w0,w15,w2,w63],[w11,w345,w7,w0,w1,w4],[w11,w41,w16,w9,w3,w4],[w11,w41,w7,w9,w3,w4],[w11,w194,w68,w10,w2,w3],[w11,w83,w7,w1,w8,w4],[w11,w29,w137,w7,w8,w4],[w11,w35,w18,w10,w1,w3],[w11,w35,w16,w9,w3,w4],[w11,w35,w16,w28,w3,w4],[w11,w35,w7,w9,w3,w4],[w11,w35,w7,w28,w12,w4],[w11,w56,w18,w10,w2,w3],[w11,w56,w7,w10,w8,w4],[w11,w112,w18,w10,w2,w3],[w11,w25,w9,w2,w12,w4],[w11,w19,w18,w10,w1,w3],[w11,w19,w16,w9,w3,w4],[w11,w19,w7,w9,w3,w4],[w11,w19,w85,w9,w3,w4],[w11,w19,w9,w15,w3,w4],[w11,w19,w9,w2,w12,w4],[w11,w19,w9,w2,w3,w4],[w11,w17,w10,w23,w2,w3],[w11,w17,w10,w9,w8,w2],[w11,w17,w10,w9,w2,w12],[w11,w17,w23,w2,w3,w4],[w11,w17,w9,w8,w2,w4],[w11,w68,w10,w1,w8,w2],[w11,w68,w10,w9,w2,w3],[w11,w18,w16,w9,w2,w3],[w11,w18,w10,w1,w2,w12],[w11,w18,w10,w23,w2,w3],[w11,w18,w10,w9,w2,w3],[w11,w18,w9,w2,w3,w6],[w11,w18,w9,w2,w3,w4],[w11,w368,w10,w1,w2,w3],[w11,w16,w9,w2,w12,w4],[w11,w16,w9,w2,w3,w4],[w11,w139,w9,w2,w3,w4],[w11,w7,w10,w1,w26,w4],[w11,w7,w10,w9,w8,w4],[w11,w7,w181,w1,w8,w4],[w11,w7,w182,w1,w8,w4],[w11,w7,w0,w1,w173,w12],[w11,w7,w0,w1,w162,w4],[w11,w7,w0,w23,w8,w4],[w11,w7,w0,w9,w8,w4],[w11,w7,w1,w48,w8,w4],[w11,w7,w1,w48,w15,w3],[w11,w7,w1,w48,w2,w12],[w11,w7,w1,w9,w8,w4],[w11,w7,w1,w8,w108,w4],[w11,w7,w9,w8,w6,w4],[w11,w7,w9,w8,w4],[w11,w7,w9,w15,w3,w4],[w11,w7,w9,w2,w12,w4],[w11,w7,w9,w2,w3,w4],[w11,w7,w28,w8,w4,w124],[w11,w7,w28,w260,w3,w4],[w11,w34,w10,w1,w8,w4],[w11,w34,w9,w2,w3,w4],[w11,w10,w1,w174,w2,w3],[w11,w10,w1,w86,w8,w4],[w11,w10,w293,w8,w2,w4],[w11,w10,w249,w2,w3,w4],[w11,w10,w23,w2,w12,w4],[w11,w10,w23,w2,w3,w70],[w11,w10,w23,w2,w3,w4],[w11,w10,w23,w2,w3,w65],[w11,w10,w48,w9,w2,w12],[w11,w10,w9,w26,w2,w4],[w11,w10,w9,w8,w2,w70],[w11,w10,w9,w8,w2,w4],[w11,w10,w9,w8,w2,w65],[w11,w181,w9,w8,w2,w4],[w11,w0,w1,w174,w2,w12],[w11,w0,w249,w2,w3,w4],[w11,w0,w23,w26,w2,w4],[w11,w0,w23,w2,w12,w4],[w11,w0,w23,w2,w3,w4],[w11,w0,w48,w9,w2,w12],[w11,w0,w9,w26,w2,w4],[w11,w0,w9,w8,w2,w4],[w11,w0,w8,w2,w77,w4],[w430,w21,w7,w0,w1,w4],[w317,w21,w7,w0,w1,w4],[w156,w348,w0,w2,w3,w4],[w156,w7,w0,w23,w8,w4],[w156,w0,w23,w26,w2,w4],[w156,w0,w23,w2,w12,w4],[w188,w36,w7,w1,w8,w4],[w188,w21,w7,w0,w1,w4],[w188,w16,w0,w1,w8,w4],[w188,w7,w10,w1,w8,w4],[w188,w7,w0,w1,w26,w4],[w53,w21,w0,w9,w2,w4],[w53,w41,w7,w9,w3,w4],[w53,w25,w7,w9,w3,w4],[w53,w25,w9,w2,w12,w4],[w53,w19,w7,w9,w3,w4],[w53,w68,w0,w9,w2,w3],[w53,w7,w10,w9,w8,w4],[w53,w7,w0,w9,w8,w4],[w53,w7,w9,w8,w4],[w53,w7,w9,w15,w3,w4],[w53,w7,w9,w2,w12,w4],[w53,w0,w9,w26,w2,w4],[w319,w7,w9,w2,w3,w4],[w231,w21,w7,w0,w1,w4],[w231,w21,w7,w1,w28,w4],[w231,w7,w10,w1,w8,w4],[w320,w19,w18,w0,w1,w3],[w320,w18,w0,w23,w2,w3],[w33,w111,w21,w0,w1,w15],[w33,w111,w16,w1,w26,w4],[w33,w111,w0,w15,w63,w4],[w33,w21,w16,w0,w1,w26],[w33,w21,w0,w1,w15,w92],[w33,w21,w0,w15,w63],[w33,w194,w68,w0,w2,w3],[w33,w68,w0,w9,w2,w3],[w33,w18,w16,w0,w1,w26],[w33,w18,w0,w23,w15,w3],[w33,w16,w0,w23,w26,w4],[w33,w16,w0,w26,w63,w4],[w33,w16,w1,w26,w92,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 127) (nx := stop_x_4) (decHints stop_P 342 [0xe130fc81df16bc8f,0x66f9f0b6690f26f1,0xb12f55cf52f12f0b,0x689f52f1e64cf1d0,0xd610b635f2b35f16,0x22f5519f4c94c951,0xf522fe2f57c0df5,0xb7f5401df43fe2f3,0xa8bcbc73ff1fa88f,0xf62f6bd3f401dfa8,0xf984f962f73fed66,0xfb2f0e522f584fe3,0xe2f53f94f5824f62,0x5b2f84f53f53f96f,0x45f96f94f24f53f5,0x34f53f119bf9a1df,0xe5373f3b2f9dc99,0x3f7863f73f811899,0xf401df863fd3f6b6,0xba6f8116b2b52b63,0xf0cfed9924f70f92,0x4f9f1f9bfdc9edb0,0xf96f95f8b43f34f9,0xf66f73f934f6af34,0x3f9a1df71f66f971,0x5ffbf4c9936f66f7,0xfbf1df70f8b4c995,0x8da4f44f30fa4fd7,0xa8bf1fa1d6a4f44f,0xfbbf7f0eaf2faf1f,0xfabba4ff5f9f1ff2,0xf19f2fdc9954f1e7,0x4f12b1f7f6b171f2,0x57fb7fed998c92b6,0x4f8b44f54fdc935f,0x2f71ff2f954f6af5,0x54f0ea1f5f8bf5ff,0xf71f4c4c64facf2f,0x6fbbf5b4f835836c,0xed4c994c9a9f4c90,0xed1cf994ced71f4c,0xe90df71f71fdc70f,0x6fc4fa9fede90df,0xfed2cfc4fd31df8b,0x8f8ba9fc4fa5fc4,0xf1db6f50b4c9518f,0xf4a1f1d4b54b4bb6,0x12fb6f52]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:=[[w33,w0,w48,w9,w15,w3],[w33,w0,w48,w9,w2,w12],[w322,w21,w0,w1,w15,w2],[w165,w7,w10,w1,w8,w4],[w165,w0,w9,w8,w2,w4],[w323,w0,w8,w2,w77,w4],[w324,w0,w9,w8,w2,w4],[w119,w41,w7,w9,w3,w4],[w119,w19,w18,w0,w1,w3],[w119,w19,w7,w9,w3,w4],[w119,w18,w7,w9,w2,w3],[w119,w18,w0,w23,w2,w3],[w119,w18,w0,w9,w2,w3],[w178,w36,w7,w1,w8,w4],[w327,w21,w0,w15,w63,w5],[w331,w19,w18,w0,w1,w5],[w331,w18,w0,w23,w2,w5],[w44,w110,w0,w1,w42,w4],[w44,w29,w66,w1,w2,w4],[w44,w29,w171,w1,w2,w4],[w44,w29,w0,w1,w42,w4],[w44,w16,w0,w63,w5,w4],[w44,w16,w1,w92,w5,w4],[w44,w66,w1,w28,w2,w4],[w44,w171,w1,w28,w2,w4],[w44,w0,w1,w48,w2,w40],[w44,w0,w1,w28,w42,w4],[w44,w0,w1,w42,w307,w4],[w44,w0,w1,w42,w309,w4],[w44,w0,w23,w26,w5,w4],[w44,w0,w48,w9,w2,w5],[w135,w41,w7,w9,w6,w5],[w135,w41,w7,w9,w5,w4],[w135,w19,w18,w0,w1,w5],[w135,w19,w7,w9,w6,w5],[w135,w19,w7,w9,w5,w4],[w135,w18,w7,w9,w2,w5],[w135,w18,w0,w23,w2,w5],[w135,w18,w0,w9,w2,w5],[w334,w7,w8,w108,w5,w4],[w110,w35,w0,w1,w12,w4],[w110,w17,w1,w2,w12,w4],[w110,w7,w1,w42,w12,w4],[w110,w10,w1,w2,w12,w4],[w110,w0,w1,w2,w574,w4],[w110,w0,w1,w2,w116,w4],[w110,w0,w1,w2,w81,w4],[w336,w0,w9,w2,w3,w4],[w217,w7,w9,w8,w5,w4],[w36,w197,w7,w8,w5,w4],[w36,w7,w1,w8,w94,w4],[w36,w7,w23,w8,w5,w4],[w36,w7,w9,w8,w5,w4],[w111,w21,w7,w1,w15,w5],[w111,w16,w2,w63,w5,w4],[w111,w7,w15,w63,w5,w4],[w337,w0,w1,w2,w12,w4],[w338,w7,w9,w8,w5,w4],[w21,w50,w7,w28,w6,w5],[w21,w50,w7,w28,w5,w4],[w21,w29,w7,w37,w6,w5],[w21,w29,w7,w37,w5,w4],[w21,w29,w7,w28,w5,w4],[w21,w351,w7,w0,w6,w5],[w21,w351,w7,w0,w5,w4],[w21,w195,w7,w0,w5,w4],[w21,w17,w16,w7,w1,w5],[w21,w17,w7,w10,w1,w5],[w21,w17,w7,w1,w70,w4],[w21,w17,w7,w1,w30,w4],[w21,w17,w0,w9,w2,w5],[w21,w18,w7,w10,w1,w5],[w21,w16,w0,w1,w2,w118],[w21,w7,w10,w1,w30,w4],[w21,w7,w10,w9,w6,w5],[w21,w7,w10,w9,w5,w4],[w21,w7,w0,w1,w15,w118],[w21,w7,w0,w23,w6,w5],[w21,w7,w0,w23,w5,w4],[w21,w7,w0,w9,w6,w5],[w21,w7,w0,w9,w5,w4],[w21,w7,w0,w15,w63,w5],[w21,w7,w1,w15,w92,w5],[w21,w7,w245,w28,w5,w4],[w21,w7,w9,w8,w5,w4],[w21,w7,w9,w6,w5],[w21,w7,w9,w5,w4],[w21,w34,w0,w1,w70,w4],[w21,w34,w0,w1,w30,w4],[w21,w243,w0,w1,w15,w2],[w21,w0,w1,w393,w15,w2],[w21,w0,w1,w62,w15,w5],[w21,w0,w23,w26,w2,w5],[w21,w0,w9,w2,w30,w4],[w41,w101,w7,w3,w5,w4],[w41,w16,w28,w3,w6,w5],[w41,w16,w28,w3,w5,w4],[w41,w7,w48,w3,w6,w5],[w41,w7,w48,w3,w5,w4],[w41,w7,w9,w12,w5,w4],[w41,w7,w9,w3,w213,w4],[w41,w7,w9,w3,w272,w4],[w41,w7,w297,w3,w5,w4],[w41,w7,w28,w3,w5,w4],[w41,w0,w48,w15,w3,w5],[w41,w0,w48,w2,w12,w5],[w101,w7,w9,w8,w5,w4],[w194,w68,w0,w8,w2,w5],[w194,w68,w0,w2,w3,w581],[w349,w180,w0,w2,w3,w5],[w50,w18,w10,w1,w8,w5],[w50,w16,w28,w8,w6,w5],[w50,w16,w28,w8,w5,w4],[w50,w7,w0,w78,w30,w4],[w50,w7,w205,w8,w5,w4],[w50,w7,w9,w8,w5,w4],[w50,w7,w28,w26,w5,w4],[w50,w7,w28,w8,w30,w4],[w50,w0,w1,w42,w12,w4],[w83,w7,w1,w8,w30,w4],[w83,w7,w9,w8,w5,w4],[w29,w137,w7,w8,w30,w4],[w29,w137,w76,w8,w2,w4],[w29,w120,w1,w2,w12,w4],[w29,w138,w1,w2,w12,w4],[w29,w16,w1,w2,w3,w99],[w29,w16,w37,w8,w6,w5],[w29,w16,w37,w8,w5,w4],[w29,w7,w1,w42,w12,w4],[w29,w7,w23,w8,w5,w4],[w29,w7,w37,w26,w5,w4],[w29,w7,w37,w8,w30,w4],[w29,w7,w37,w105,w6,w5],[w29,w7,w9,w8,w5,w4],[w29,w7,w78,w30,w4],[w29,w76,w391,w8,w2,w4],[w29,w76,w2,w78,w4],[w29,w66,w152,w2,w12,w4],[w29,w10,w2,w78,w30,w4],[w195,w0,w2,w30,w4],[w196,w0,w1,w62,w40,w4],[w196,w0,w1,w2,w40,w4],[w35,w138,w0,w1,w12,w4],[w35,w16,w0,w1,w3,w99],[w35,w7,w28,w12,w40,w4],[w35,w66,w28,w2,w12,w4],[w35,w0,w1,w62,w40,w4],[w35,w0,w1,w42,w116,w4],[w35,w0,w28,w42,w12,w4],[w35,w0,w42,w309,w12,w4],[w354,w7,w1,w8,w5,w4],[w166,w137,w7,w8,w5,w4],[w355,w0,w1,w42,w2,w4],[w197,w7,w0,w8,w30,w4],[w56,w18,w7,w10,w8,w5],[w56,w7,w10,w8,w30,w4],[w112,w16,w0,w2,w3,w99],[w359,w76,w0,w1,w2,w4],[w25,w7,w9,w12,w5,w4],[w25,w48,w9,w2,w12,w5],[w25,w9,w2,w12,w74,w4],[w25,w9,w2,w12,w40,w4],[w476,w7,w9,w3,w5,w4],[w19,w366,w7,w9,w3,w5],[w19,w18,w7,w9,w3,w5],[w19,w16,w0,w1,w3,w99],[w19,w7,w9,w12,w6,w5],[w19,w7,w9,w12,w5,w4],[w19,w7,w9,w3,w6,w5],[w19,w7,w9,w3,w79,w5],[w19,w7,w9,w3,w5,w4],[w19,w7,w9,w3,w5,w80],[w19,w7,w9,w3,w87,w4],[w19,w7,w9,w3,w272,w4],[w19,w0,w1,w42,w12,w4],[w19,w0,w249,w3,w6,w5],[w19,w0,w249,w3,w5,w4],[w19,w85,w28,w3,w6,w5],[w19,w85,w28,w3,w5,w4],[w120,w7,w0,w1,w12,w4],[w120,w0,w1,w26,w15,w4],[w120,w0,w1,w15,w12,w4],[w120,w0,w1,w2,w116,w4],[w120,w0,w1,w2,w81,w4],[w120,w1,w28,w2,w12,w4],[w360,w66,w0,w1,w2,w4],[w361,w0,w1,w42,w2,w4],[w362,w7,w10,w1,w8,w5],[w169,w0,w23,w2,w3,w5],[w169,w0,w9,w8,w2,w5],[w17,w7,w10,w9,w8,w5],[w17,w7,w1,w42,w12,w4],[w17,w7,w23,w8,w5,w4],[w17,w7,w9,w8,w5,w4],[w17,w242,w10,w9,w2,w3],[w363,w7,w10,w1,w8,w5],[w68,w0,w23,w2,w3,w5],[w68,w0,w532,w2,w3,w5],[w68,w0,w9,w8,w2,w5],[w366,w7,w9,w15,w3,w5],[w367,w0,w23,w2,w3,w5],[w18,w7,w10,w1,w26,w5],[w18,w7,w10,w1,w8,w30],[w18,w7,w10,w9,w8,w5],[w18,w7,w9,w8,w6,w5],[w18,w7,w9,w8,w5,w4],[w18,w7,w9,w15,w3,w5],[w180,w0,w1,w2,w3,w271],[w180,w0,w1,w2,w3,w272],[w180,w0,w23,w2,w3,w5],[w138,w0,w1,w2,w268,w4],[w138,w0,w1,w2,w116,w4],[w138,w0,w1,w2,w81,w4],[w138,w1,w28,w2,w12,w4],[w495,w7,w0,w1,w8,w4],[w16,w7,w1,w39,w30,w4],[w16,w0,w1,w2,w3,w271],[w16,w0,w23,w91,w3,w4],[w16,w0,w23,w2,w3,w99],[w16,w0,w9,w91,w3,w4],[w16,w0,w2,w63,w118,w4],[w16,w1,w2,w92,w118,w4],[w139,w7,w9,w8,w6,w5],[w139,w7,w9,w8,w5,w4],[w7,w10,w1,w174,w8,w5],[w7,w10,w1,w8,w153,w4],[w7,w10,w1,w8,w30,w80],[w7,w10,w1,w32,w12,w4],[w7,w10,w1,w42,w12,w4],[w7,w10,w1,w2,w3,w426],[w7,w10,w1,w163,w30,w4],[w7,w10,w1,w39,w30,w4],[w7,w10,w1,w78,w30,w4],[w7,w10,w293,w8,w5,w4],[w7,w10,w9,w26,w5,w4],[w7,w10,w9,w8,w6,w5],[w7,w10,w9,w8,w79,w5],[w7,w10,w9,w8,w5,w4],[w7,w10,w9,w8,w5,w80],[w7,w10,w9,w8,w30,w4],[w7,w10,w9,w91,w3,w4],[w7,w10,w9,w32,w3,w4],[w7,w181,w1,w8,w30,w4],[w7,w181,w9,w8,w5,w4],[w7,w0,w1,w173,w12,w40],[w7,w0,w1,w174,w26,w5],[w7,w0,w1,w298,w12,w4],[w7,w0,w1,w32,w155,w4],[w7,w0,w1,w32,w211,w4],[w7,w0,w1,w42,w268,w4],[w7,w0,w1,w42,w116,w4],[w7,w0,w1,w42,w81,w4],[w7,w0,w1,w399,w12,w4],[w7,w0,w1,w108,w30,w4],[w7,w0,w23,w26,w5,w4],[w7,w0,w23,w8,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 127) (nx := stop_x_4) (decHints stop_P 389 [0x512dfac16f16f4ba,0x4c928ffca1ffb1df,0xbe70df444c99c6f,0xf0b90f90f12f52f,0xdf60b526f90f26f9,0x45fedebfc50dfcd0,0xfacacdce7fae70df,0x4c1df38f55c1dff0,0x35f970f97c1dff0f,0xdfed958f16b6fbb,0x91dfda0dfd1f00e9,0xd6f01da0dfda0df8,0x8d1130f65f30f22f,0x1e6fe2f30fa4f65f,0xcdc430f78f1bb0af,0xcd6f4650b165fdc4,0x2bac1d165f44f4cd,0xdc4dc4c78f70f9ac,0xf4c4dcdc4c4c4dc4,0xf144c06f4ce6f443,0x48d78f0af4b1d168,0x1dfdcf6fd8ff6f2e,0x7fa9f9dc4f6faa3f,0xf404008bc1ac1e40,0xac2b85f20b8bc317,0xcbc88bb148bc44ac,0xcbcbb1bc1bbacbbb,0xb7daacbb1bbbbbca,0xf0b118817d1e1bbb,0x8d4f1afac83fc02d,0xbd4fa90fbc2afd4f,0xf650b1af5b02df0,0xcdccd0df3afd4fa9,0xed8461df0b1afaca,0xa9f961dfac85f62f,0xdfdc84fe3fe3f40f,0x68fcbfe4f50b2be1,0xdfdbfdbf27f1d0b5,0x4c1df702df1bb3e1,0x5f9dcd6f0bdc4a8f,0x53f119f95fc31df6,0x24f70f455fb2fdc4,0xfc6fe6f94f9dcc6f,0xdf1d19f07f96f95,0xf9cf4f0b0dff0f0b,0xfbb47f8832bf4fd4,0x1fc1f19f10b0df89,0x2f1ecbb490dfc1f7,0xb57f9bfed912fec5,0xe8fa8f7af0b26af2,0xf511bba3f5130fac,0xf4c41f2b4bb2b46,0xfdcdce8fd7f9947,0x650bed937f2b85f7,0xf10b8af0b112df5,0x1b8f12b3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2:=[[w7,w0,w23,w8,w30,w4],[w7,w0,w23,w91,w3,w4],[w7,w0,w23,w32,w3,w4],[w7,w0,w9,w26,w5,w4],[w7,w0,w9,w8,w5,w4],[w7,w0,w9,w8,w30,w4],[w7,w0,w9,w91,w3,w4],[w7,w0,w8,w77,w5,w4],[w7,w0,w15,w63,w118,w4],[w7,w0,w78,w30,w4,w124],[w7,w1,w523,w8,w5,w4],[w7,w1,w48,w26,w5],[w7,w1,w48,w8,w30,w4],[w7,w1,w48,w2,w12,w40],[w7,w1,w9,w8,w30,w4],[w7,w1,w28,w42,w12,w4],[w7,w1,w8,w405,w5,w4],[w7,w1,w8,w564,w5,w4],[w7,w1,w8,w39,w94,w4],[w7,w1,w8,w77,w5,w4],[w7,w1,w42,w307,w12,w4],[w7,w1,w15,w92,w118,w4],[w7,w1,w108,w30,w4],[w7,w205,w8,w5,w4,w124],[w7,w245,w28,w8,w5,w4],[w7,w160,w9,w3,w5,w4],[w7,w23,w28,w8,w5,w4],[w7,w23,w8,w39,w5,w4],[w7,w37,w9,w8,w5,w4],[w7,w533,w9,w15,w3,w5],[w7,w296,w9,w2,w3,w4],[w7,w48,w9,w8,w6,w5],[w7,w48,w9,w8,w5,w4],[w7,w48,w9,w15,w3,w5],[w7,w48,w9,w2,w12,w5],[w7,w9,w297,w8,w5,w4],[w7,w9,w28,w8,w5,w4],[w7,w9,w207,w3,w6,w5],[w7,w9,w207,w3,w5,w4],[w7,w9,w26,w5,w4],[w7,w9,w8,w163,w5,w4],[w7,w9,w8,w39,w5,w4],[w7,w9,w8,w78,w5,w4],[w7,w9,w8,w262,w5,w4],[w7,w9,w8,w6,w5],[w7,w9,w8,w5,w4],[w7,w9,w8,w30,w4],[w7,w9,w91,w3,w4],[w7,w9,w32,w3,w6,w4],[w7,w9,w32,w3,w4],[w7,w9,w15,w3,w272,w4],[w7,w9,w2,w12,w40,w4],[w7,w28,w8,w6,w94,w313],[w7,w28,w8,w30,w4,w124],[w7,w28,w2,w81,w40,w4],[w7,w8,w108,w77,w5,w4],[w7,w8,w77,w5,w4],[w34,w0,w1,w42,w12,w4],[w34,w0,w23,w8,w5,w4],[w34,w0,w9,w8,w5,w4],[w243,w0,w15,w2,w63,w4],[w243,w1,w15,w2,w92,w4],[w76,w0,w2,w78,w4,w124],[w76,w28,w8,w2,w4,w124],[w66,w0,w1,w173,w2,w12],[w66,w0,w1,w62,w2,w4],[w66,w0,w1,w62,w4],[w66,w0,w152,w2,w116,w4],[w66,w0,w152,w2,w81,w4],[w66,w0,w152,w2,w578,w4],[w66,w152,w28,w2,w12,w4],[w66,w28,w2,w81,w4],[w171,w0,w1,w26,w15,w4],[w10,w0,w9,w8,w91,w4],[w10,w1,w86,w8,w30,w4],[w10,w9,w32,w2,w12,w4],[w10,w9,w32,w2,w3,w4],[w181,w9,w32,w2,w3,w4],[w0,w1,w173,w62,w12,w5],[w0,w1,w173,w2,w12,w264],[w0,w1,w173,w2,w116,w40],[w0,w1,w385,w62,w12,w5],[w0,w1,w174,w2,w12,w40],[w0,w1,w86,w42,w12,w4],[w0,w1,w37,w42,w12,w4],[w0,w1,w48,w42,w2,w12],[w0,w1,w208,w62,w4],[w0,w1,w62,w42,w4],[w0,w1,w62,w210,w40,w4],[w0,w1,w2,w210,w40,w4],[w0,w85,w48,w2,w12,w5],[w0,w85,w9,w91,w3,w4],[w0,w387,w9,w8,w5,w4],[w0,w23,w26,w2,w118,w4],[w0,w23,w91,w15,w3,w4],[w0,w23,w15,w3,w6,w213],[w0,w23,w15,w3,w213,w4],[w0,w23,w15,w3,w87,w4],[w0,w23,w2,w12,w40,w4],[w0,w23,w2,w3,w229,w4],[w0,w23,w2,w3,w70,w4],[w0,w23,w2,w3,w99,w4],[w0,w37,w2,w81,w40,w4],[w0,w390,w9,w8,w2,w4],[w0,w534,w9,w2,w12,w4],[w0,w48,w9,w26,w2,w5],[w0,w48,w9,w2,w12,w40],[w0,w9,w207,w2,w12,w5],[w0,w9,w8,w153,w2,w4],[w0,w9,w8,w394,w2,w4],[w0,w9,w8,w91,w4],[w0,w9,w8,w2,w261,w5],[w0,w9,w8,w2,w30,w4],[w0,w9,w91,w15,w3,w4],[w0,w9,w91,w2,w12,w4],[w0,w9,w32,w2,w12,w4],[w0,w9,w42,w2,w12,w4],[w0,w9,w2,w163,w30,w4],[w0,w9,w2,w39,w30,w4],[w0,w9,w2,w78,w30,w4],[w0,w9,w2,w262,w30,w4],[w0,w28,w42,w2,w81,w4],[w0,w2,w108,w77,w30,w4],[w0,w2,w77,w30,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 127) (nx := stop_x_4) (decHints stop_P 393 [0xf954f4c71f47f10f,0x1f35fdcdca3ffcf2,0x8f64fdca1fdc71f7,0x6137fac1689f1d1b,0x3f63fa61df17f4ac,0x85f3e14a61df1149,0x6f4af15af2af112b,0x8f3cf4af8af2bdc4,0x66161acbb6bacdcc,0x9f56fac886bb81df,0xf0e130fbbbbacac0,0x1facac2ba9f2b130,0xedb7f8c4b4f947f7,0x93fed70f940cf88f,0x3fedf6f93fd31df4,0xf18f971f08f971f9,0xc4f4cdcdc34f4cd8,0x8f44c4dc4cdc493f,0x446f16f9a3f70f9e,0x467f28f9f8fe90df,0x4944985f9973f994,0xfdcf8fedb0fdc13f,0xfdc78fdc99ed0f1d,0xbd21dfed71f71f70,0xaf98bed2cf311df8,0x7afdcdf1dfdc40f6,0xbb5aff4f85fac4ed,0xdca1f56fa1fdc8af,0xdca6fa1f40fdc70f,0xcacdc09fa1faca1f,0xba1ffb1dfa1fa1fd,0x1ecf5f40b70f70fb,0xf1d0b51e4f1eccbf,0x802df10b9c127f75,0x9c1bb0e198f75fbb,0x1bb802df3e1df10b,0xbff4f1aebaebbb2d,0xcf590fbb1e1bbebd,0x2df4cebebf9f4cf5,0xb0bc02df5b02dfb0,0xdf3af4af0b112df0,0x38f0b0df26f0b212,0xdf48f612df0b0b55,0x50babf0b0b83fd02,0xe02df0b0b38f75f5,0xdfd02df660b0b1af,0xdf4a5e02df10b351,0xc1df10f6cf0af490,0x3f4c90f1df112df3,0xf57fd8faebeba9f9,0xdf7c1df4c0eeb1c,0xeb201dfebe90dfe9,0xcfa9f67fbbfa5feb,0xb2cfa5fc21df85f7,0xe8f90f7af6afa5fe,0xcf9f8f46f9fca3f9,0xf212df58f8aff4f7,0x9facb8fac8d56f90,0xac8cf0eac8dacac0,0xac8dbbac]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 636 = stop_d_5.length := by decide +kernel
def stop_d_6_0:=[[w82,w14,w7,w0,w1,w8,w4],[w82,w11,w7,w0,w1,w8,w4],[w82,w36,w7,w1,w8,w5,w4],[w82,w7,w0,w1,w8,w30,w4],[w82,w7,w0,w1,w32,w3,w4],[w82,w7,w1,w8,w39,w5,w4],[w51,w14,w7,w0,w1,w8,w4],[w51,w11,w7,w0,w1,w8,w4],[w51,w36,w7,w1,w8,w5,w4],[w51,w7,w0,w1,w8,w30,w4],[w51,w7,w1,w8,w39,w5,w4],[w51,w76,w0,w1,w8,w2,w4],[w51,w0,w1,w2,w39,w30,w4],[w427,w7,w0,w1,w2,w12,w4],[w315,w7,w0,w1,w2,w12,w4],[w125,w44,w29,w0,w1,w2,w4],[w125,w44,w0,w1,w28,w2,w4],[w125,w0,w1,w26,w15,w4],[w126,w11,w7,w0,w1,w8,w4],[w126,w7,w0,w1,w8,w4],[w126,w10,w0,w1,w8,w2,w4],[w274,w0,w1,w26,w15,w2,w4],[w428,w14,w7,w0,w1,w8,w4],[w14,w71,w7,w0,w1,w8,w4],[w14,w49,w7,w0,w1,w8,w4],[w14,w147,w7,w0,w1,w8,w6],[w14,w36,w7,w0,w1,w8,w4],[w14,w36,w7,w1,w8,w6,w59],[w14,w36,w7,w1,w8,w4],[w14,w283,w7,w0,w1,w3,w4],[w14,w21,w7,w0,w1,w8,w4],[w14,w21,w7,w0,w1,w6,w4],[w14,w21,w7,w0,w1,w4],[w14,w235,w0,w1,w2,w3,w4],[w14,w50,w17,w1,w2,w3,w4],[w14,w50,w7,w0,w1,w8,w4],[w14,w50,w10,w1,w2,w3,w4],[w14,w50,w0,w1,w15,w3,w4],[w14,w50,w0,w1,w2,w12,w4],[w14,w83,w7,w1,w2,w3,w4],[w14,w29,w18,w1,w2,w3,w6],[w14,w29,w18,w1,w2,w3,w4],[w14,w29,w16,w1,w2,w3,w4],[w14,w29,w7,w0,w1,w8,w4],[w14,w29,w7,w1,w8,w6,w59],[w14,w29,w7,w1,w8,w6,w4],[w14,w29,w7,w1,w8,w4],[w14,w29,w7,w1,w15,w3,w4],[w14,w29,w7,w1,w2,w12,w4],[w14,w353,w7,w0,w1,w3,w4],[w14,w35,w17,w7,w1,w3,w4],[w14,w35,w18,w0,w1,w3,w6],[w14,w35,w18,w0,w1,w3,w4],[w14,w35,w16,w0,w1,w3,w4],[w14,w35,w7,w10,w1,w3,w4],[w14,w35,w7,w0,w1,w12,w4],[w14,w166,w7,w1,w8,w6,w5],[w14,w137,w7,w0,w1,w8,w4],[w14,w56,w7,w10,w2,w3,w4],[w14,w112,w16,w0,w2,w3,w4],[w14,w75,w0,w1,w15,w3,w4],[w14,w25,w16,w0,w1,w3,w4],[w14,w25,w7,w10,w1,w3,w4],[w14,w25,w7,w0,w1,w12,w4],[w14,w19,w16,w0,w1,w3,w4],[w14,w19,w7,w10,w1,w3,w4],[w14,w19,w7,w0,w1,w3,w4],[w14,w17,w16,w1,w2,w3,w4],[w14,w17,w7,w1,w8,w6,w4],[w14,w17,w7,w1,w8,w4],[w14,w17,w7,w1,w15,w3,w4],[w14,w17,w7,w1,w2,w12,w4],[w14,w17,w10,w1,w2,w3],[w14,w18,w10,w1,w2,w3],[w14,w18,w10,w1,w2,w3,w6],[w14,w18,w10,w1,w2,w3,w4],[w14,w18,w0,w1,w8,w6],[w14,w18,w0,w1,w8,w6,w4],[w14,w18,w0,w1,w8,w4],[w14,w18,w0,w1,w15,w3],[w14,w18,w0,w1,w15,w3,w6],[w14,w18,w0,w1,w15,w3,w4],[w14,w18,w0,w1,w2,w12,w6],[w14,w18,w0,w1,w2,w12,w4],[w14,w16,w7,w0,w1,w8,w4],[w14,w16,w0,w1,w8,w6,w4],[w14,w16,w0,w1,w8,w4],[w14,w16,w0,w1,w32,w3,w4],[w14,w16,w0,w1,w15,w3,w4],[w14,w16,w0,w1,w2,w12,w4],[w14,w16,w0,w23,w2,w3,w4],[w14,w16,w1,w28,w2,w3,w4],[w14,w7,w10,w0,w1,w8,w4],[w14,w7,w10,w1,w8,w6,w4],[w14,w7,w10,w1,w8,w4],[w14,w7,w10,w1,w32,w3,w4],[w14,w7,w10,w1,w15,w3,w4],[w14,w7,w10,w1,w2,w12,w4],[w14,w7,w10,w9,w2,w3,w4],[w14,w7,w0,w69,w1,w3,w4],[w14,w7,w0,w1,w26,w15,w4],[w14,w7,w0,w1,w26,w4],[w14,w7,w0,w1,w8,w78,w4],[w14,w7,w0,w1,w8,w6,w94],[w14,w7,w0,w1,w8,w187,w4],[w14,w7,w0,w1,w8,w4,w124],[w14,w7,w0,w1,w8,w4,w230],[w14,w7,w0,w1,w105,w6,w5],[w14,w7,w0,w1,w106,w3,w4],[w14,w7,w0,w1,w32,w12,w4],[w14,w7,w0,w1,w15,w12,w4],[w14,w7,w0,w1,w143,w3,w4],[w14,w7,w0,w1,w2,w73,w4],[w14,w7,w0,w1,w2,w155,w4],[w14,w7,w0,w1,w2,w144,w4],[w14,w7,w0,w1,w2,w211,w4],[w14,w7,w0,w1,w260,w3,w4],[w14,w7,w0,w23,w2,w3,w4],[w14,w7,w0,w9,w2,w3,w4],[w14,w7,w1,w205,w8,w6,w5],[w14,w7,w1,w295,w2,w3,w4],[w14,w7,w1,w9,w2,w3,w4],[w14,w7,w1,w28,w8,w6,w4],[w14,w7,w1,w28,w8,w4],[w14,w7,w1,w28,w15,w3,w4],[w14,w7,w1,w28,w2,w12,w4],[w14,w7,w1,w8,w39,w4],[w14,w7,w9,w2,w3,w6,w4],[w14,w7,w9,w2,w3,w4],[w14,w10,w0,w9,w2,w3,w4],[w14,w10,w1,w37,w2,w3,w4],[w14,w10,w9,w2,w3,w4],[w14,w0,w1,w248,w2,w3,w4],[w14,w0,w1,w23,w2,w3,w4],[w14,w0,w1,w37,w15,w3,w4],[w14,w0,w1,w37,w2,w12,w4],[w14,w0,w1,w26,w15,w4],[w14,w0,w23,w2,w3,w6,w4],[w14,w0,w23,w2,w3,w4],[w14,w0,w9,w2,w3,w4],[w88,w350,w0,w1,w2,w3,w4],[w88,w29,w34,w1,w2,w3,w4],[w88,w35,w34,w0,w1,w3,w4],[w88,w75,w0,w1,w15,w3,w4],[w88,w16,w0,w1,w2,w3,w4],[w88,w34,w0,w1,w8,w6,w4],[w88,w34,w0,w1,w8,w4],[w88,w34,w0,w1,w15,w3,w4],[w88,w34,w0,w1,w2,w12,w4],[w275,w141,w0,w142,w2,w3,w4],[w275,w0,w142,w2,w3,w4],[w11,w71,w7,w0,w1,w8,w4],[w11,w147,w7,w0,w1,w8,w6],[w11,w44,w29,w0,w1,w2,w4],[w11,w44,w0,w1,w28,w2,w4],[w11,w217,w10,w1,w8,w2,w4],[w11,w36,w7,w1,w8,w6,w59],[w11,w36,w7,w1,w8,w4],[w11,w36,w10,w1,w8,w2,w4],[w11,w21,w29,w0,w1,w2,w4],[w11,w21,w17,w0,w1,w2,w4],[w11,w21,w17,w1,w2,w6],[w11,w21,w17,w1,w2,w4],[w11,w21,w7,w0,w1,w8,w4],[w11,w21,w7,w0,w1,w6,w4],[w11,w21,w7,w0,w1,w4],[w11,w21,w10,w0,w1,w2,w4],[w11,w21,w10,w1,w2,w4],[w11,w21,w0,w1,w28,w2,w4],[w11,w21,w0,w1,w26,w15,w2],[w11,w233,w0,w1,w2,w4],[w11,w41,w10,w1,w2,w3,w4],[w11,w41,w10,w9,w2,w3,w4],[w11,w41,w0,w1,w2,w3,w4],[w11,w41,w0,w9,w2,w3,w4],[w11,w101,w10,w9,w2,w3,w4],[w11,w235,w10,w1,w2,w3,w4],[w11,w235,w0,w1,w2,w3,w4],[w11,w50,w7,w0,w1,w8,w4],[w11,w50,w10,w1,w2,w3,w4],[w11,w50,w0,w1,w15,w3,w4],[w11,w50,w0,w1,w2,w12,w4],[w11,w83,w19,w1,w2,w3,w4],[w11,w83,w16,w1,w2,w3,w4],[w11,w83,w7,w1,w2,w3,w4],[w11,w83,w10,w1,w8,w2,w4],[w11,w83,w0,w1,w8,w2,w4],[w11,w29,w19,w1,w2,w3,w4],[w11,w29,w18,w1,w2,w3,w6],[w11,w29,w18,w1,w2,w3,w4],[w11,w29,w16,w1,w2,w3,w4],[w11,w29,w7,w1,w8,w6,w59],[w11,w29,w7,w1,w8,w6,w4],[w11,w29,w7,w1,w8,w4],[w11,w29,w7,w1,w15,w3,w4],[w11,w29,w7,w1,w2,w12,w4],[w11,w29,w10,w1,w8,w2,w4],[w11,w353,w7,w0,w1,w3,w4],[w11,w35,w18,w0,w1,w3,w6],[w11,w35,w18,w0,w1,w3,w4],[w11,w35,w16,w10,w1,w3,w4],[w11,w35,w16,w0,w1,w3,w4],[w11,w35,w7,w10,w1,w3,w4],[w11,w35,w7,w0,w1,w12,w4],[w11,w137,w7,w0,w1,w8,w4],[w11,w149,w0,w8,w2,w4],[w11,w56,w19,w10,w2,w3,w4],[w11,w56,w19,w0,w2,w3,w4],[w11,w56,w16,w10,w2,w3,w4],[w11,w56,w16,w0,w2,w3,w4],[w11,w56,w7,w10,w2,w3,w4],[w11,w56,w10,w0,w8,w2,w4],[w11,w56,w10,w8,w2,w4],[w11,w112,w16,w10,w2,w3,w4],[w11,w112,w16,w0,w2,w3,w4],[w11,w25,w10,w1,w2,w12,w4],[w11,w25,w10,w9,w2,w3,w4],[w11,w25,w9,w2,w3,w6,w4],[w11,w25,w9,w2,w3,w4],[w11,w19,w17,w10,w1,w2,w3],[w11,w19,w17,w1,w2,w3,w4],[w11,w19,w16,w10,w1,w3,w4],[w11,w19,w16,w0,w1,w3,w4],[w11,w19,w7,w10,w1,w3,w4],[w11,w19,w7,w0,w1,w3,w4],[w11,w19,w10,w1,w15,w3,w4],[w11,w19,w10,w1,w2,w12,w4],[w11,w19,w10,w1,w2,w3,w70],[w11,w19,w10,w1,w2,w3,w65],[w11,w19,w10,w9,w2,w3,w4],[w11,w19,w0,w1,w15,w3,w4],[w11,w19,w0,w1,w2,w12,w4],[w11,w19,w0,w9,w2,w3,w4],[w11,w19,w1,w9,w2,w3,w4],[w11,w19,w1,w28,w2,w3,w4],[w11,w19,w9,w2,w3,w6,w4],[w11,w19,w9,w2,w3,w4],[w11,w17,w16,w10,w1,w2,w3],[w11,w17,w16,w1,w2,w3,w4],[w11,w17,w7,w1,w8,w4],[w11,w17,w7,w1,w15,w3,w4],[w11,w17,w7,w1,w2,w12,w4],[w11,w17,w34,w1,w8,w4],[w11,w17,w34,w1,w15,w3,w4],[w11,w17,w34,w1,w2,w12,w4],[w11,w17,w10,w1,w8,w2],[w11,w17,w10,w1,w8,w2,w4],[w11,w17,w10,w1,w15,w2,w3],[w11,w17,w10,w1,w2,w12],[w11,w17,w10,w9,w2,w3],[w11,w17,w10,w9,w2,w3,w6],[w11,w17,w10,w9,w2,w3,w4],[w11,w17,w1,w26,w2,w4],[w11,w17,w9,w2,w3,w4],[w11,w288,w1,w8,w2,w4],[w11,w68,w10,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 636) (nx := stop_x_5) (decHints stop_P 1681 [0x1b688553d9b1b1b1,0xbbc2df12b2b1516b,0xb52fb3f0b12b12b1,0xa3df16b193df6b11,0x1b1b31352fba3df9,0x2df1b18153d3e1df,0x12b1b112b2b0e174,0x2f130f12b12f0b0e,0xf114d35f1512b111,0x3df9cec50b135f12,0x593dfec23d1d0b59,0xb6da2dfca2df110b,0x3b2dfe1f0b1b2df0,0xe3df0b545f0b690f,0x51f5e2f643f2e651,0xb6622f5650e6d3f6,0x812b9b6b84b182b9,0x1bb0e14b1812b0e1,0x12b112b162f112b1,0xb6162f12bbb84f0e,0x66fbc53f4b4bb2f0,0x3d9b1b1551866fbc,0x6b583debf1b15183,0xb332b10e834b82b3,0x331180e2b82b2b32,0x4f880cf2b882bf4f,0x26532b3d3d2b63f3,0x2b4b4b2b2b511782,0x7f1153d2b2b4b4b8,0xb3c12e52b1a6f3dd,0xa4f55cc3d2b2b4b4,0xf55f44f73ff7fe7f,0xf22ed866f66fbca3,0xf2bf1df22211df6a,0x5b4f564f1cf38b7a,0xf08fa5c1fc4f06fa,0xb4fc61df3d0e1866,0xdf1bcbc88bcbc33,0xa8f64f2b2b8833a5,0xcb6f06f08fbcbc88,0x1df773f18ff5fbcb,0x52f0df18fc4fa321,0xa441df88757518fa,0xed3fb1dfac1f16f8,0x8c6fdbfa528f16fa,0xf5f864f526f6b11e,0xc1dfaa1cfed8b66f,0xfa3fc1f8ba4c1df3,0xf821352551b55c1d,0xf55828a0df525538,0x8285348f7c1df2c7,0xf81b115858fad6f5,0x837f55116b82e5a6,0xbf858f4b4b1b882b,0x6b5abf82287555fa,0x4b8a68f227272abf,0x3c1dfbbf88228855,0xce0df816f87c1df8,0x225e6f807f58865f,0xdf0af8f9f78f17f,0xf8b4f1e85881e5ce,0x8f11df7c0df8f11d,0xf11df8e6f7c0df58,0xb3835889d82e5d7f,0xf863f806f81b84b4,0x1e5e7ff6f8865f78,0x55c4f82285e11df8,0x11dfb5f3e11df88f,0xdf36ff6f8f9f225f,0x225f11dfb5f55e11,0xbf5853136ff6f0af,0xdad55331b0e85bcf,0xb4b5c1df1af5588a,0xb34f2af08fd4f884,0xf1df53a4f83f58f1,0xf9c5283f8a95f2ad,0x81afa91f9983fae8,0x31b1531d4ffb1dfa,0x3fe6f1138bc75f85,0x815d5d35331551b9,0x1b4b4b5331b5d5d8,0xafc8f27f65f78f88,0xf882b2b4c1df64f5,0x1df80e2883344fe3,0xff9f0e25b0df733f,0xf229cc73df5e3fd8,0xfa83df99e3f57f0a,0x527f48f9bbfaa9b0,0x8f5583f661578213,0xb55113d3d2e5dd58,0xd18f47ff6f83f4b4,0xbdd0e3dabfe3f3d3,0x1f5052b82bb6f0e2,0xf5a71df67f851f87,0x3d8cbf85f83af871,0x5dd8e4f89b11554f,0x22665253d8215ebf,0xb553d822835cc36f,0x6b553d093df553d6,0xcfa853d193df553d,0xb99fbfb93df993d2,0xf81d0f0c75f38f98,0x28f9a8b837f5a7f4,0x3dbc67f81166fc8f,0x6b2e8116b866f3e8,0xf2b8bc85f8bc8d4f,0xf88766ff7f47f8b8,0xb401df47fbe1df2c,0xb6b2e847f4afc6f6,0x2af1e811141df886,0xf1df2b3d82b26f88,0x93f07fdc99c3df80,0xf93f1df7b3dfed99,0xf98fb0f9ededac3d,0xf9f2f917f9938ff1,0x3f57f9d8f995af13,0xea90ea868faeb9a1,0x80e21ea99a68f991,0xf4b54b50b1d552d8,0xd51d54b1d1d0e583,0x90dfc1f99c1f955d,0x1f910f10f9df1df0,0xfe8f995f99d6f99,0xa992eaeb9aeba9a1,0x6f387f8fa71ea99a,0x558118afa09f8325,0x8af4b4b66116b858,0x8228746f3cff8f88,0xa79f4c93cf6b53cf,0xea90f9a8b79fa4ca,0x3316b1b561ea1e90,0xd1fccaf56cf401df,0xe12b182b2b133111,0x12b1812b112b1331,0xf5519f0e150b12b1,0x155a5f5112df612d,0x512e51152e155155,0xf55a5f212df5110e,0xb2b4b10e2b115551,0x5dd2b117c0df0e12,0x2df55112b2b3c10e,0xd51112df7cf19f51,0x5f557cf51f912df4,0x1f8cf51d554b2e5a,0x12dfc90df0e5a5f5,0x153f3f2df5812df5,0x15114bf1f9cf11d6,0x1f150e151150e155,0x71dfa8b221c12dff,0xdfaa79fd12dfa8b9,0xfbca62df852dfe52,0xf0e2852df228b866,0xa042df5032df662d,0x2dff12df352df38b,0x55f12dfd62dfbb36,0x88bcbc330c1e1a5a,0xf2b2b1133bb1bbbb,0xebb6b2d88bbf12d,0xdfbb719fbb022df,0xdf81bb55bbbba52f,0x222df9afa9af8441,0x22df9af78b322dfa,0x12df522df642df14,0x1e1550e15022df1f,0x8bf1f032df515115,0xf042dfb52dff1faa,0xb8ba762df8ba622d,0x2df622dfaa352df8,0x2dfd62dfbb2deb72,0xd2dfcfcbbbbf1f72,0xdffc51fbbf1f51f2,0xffcfcbbbb1efc362,0xf042dfe52df51f51,0x2df1a62df8ba822d,0x6a0df998b98b9992,0x8baa8b940f8b998b,0x1240f922df0e98b9,0xf2c7f72acfa22df2,0x22df223c22dfa22d,0x92210e2acf12bcfe,0xe955a55ac22dfa9a,0x9d22df98b9acfaa1,0x761dfbcf9e22df0e,0x2e15815aaafaccf5,0x112df0e11b1e1bb5,0xbb51581516b21272,0x212df0e1652df1e1,0x1151881516b52122,0x52df554b1bb232df,0x4b1152a5f1bb77f6,0x2df11a10e216b212,0xb68f8b8b4b0e1a33,0xf232dfaa40f8baa8,0xf332dfa4c8ba940,0x150e150e1550e154,0x752df8baa8ba8ba5,0x15aa40f77fa8ba8b,0xa3e2515150e1550e,0xea732dfa11e12df,0x4b29f1155]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w11,w18,w16,w10,w1,w2,w3],[w11,w18,w10,w1,w2,w3],[w11,w18,w10,w1,w2,w3,w6],[w11,w18,w10,w1,w2,w3,w4],[w11,w18,w0,w1,w2,w12,w6],[w11,w18,w0,w1,w2,w12,w4],[w11,w16,w7,w0,w1,w8,w4],[w11,w16,w10,w1,w2,w12,w4],[w11,w16,w10,w1,w2,w3,w70],[w11,w16,w10,w1,w2,w3,w65],[w11,w16,w10,w23,w2,w3,w4],[w11,w16,w10,w9,w2,w3,w4],[w11,w16,w0,w1,w26,w2,w4],[w11,w16,w0,w1,w2,w12,w4],[w11,w16,w0,w23,w2,w3,w4],[w11,w16,w0,w9,w2,w3,w4],[w11,w16,w1,w9,w2,w3,w4],[w11,w16,w1,w28,w2,w3,w4],[w11,w16,w9,w2,w3,w6,w4],[w11,w16,w9,w2,w3,w4],[w11,w7,w10,w0,w1,w8,w4],[w11,w7,w10,w1,w8,w6,w4],[w11,w7,w10,w1,w8,w4],[w11,w7,w10,w1,w15,w3,w4],[w11,w7,w10,w1,w2,w12,w4],[w11,w7,w10,w9,w2,w3,w4],[w11,w7,w0,w1,w26,w15,w4],[w11,w7,w0,w1,w26,w4],[w11,w7,w0,w1,w8,w6,w94],[w11,w7,w0,w1,w8,w187,w4],[w11,w7,w0,w1,w8,w4,w124],[w11,w7,w0,w1,w8,w4,w230],[w11,w7,w0,w1,w162,w6,w5],[w11,w7,w0,w1,w15,w12,w4],[w11,w7,w0,w1,w143,w3,w4],[w11,w7,w0,w1,w2,w73,w4],[w11,w7,w0,w1,w2,w155,w4],[w11,w7,w0,w1,w2,w144,w4],[w11,w7,w0,w1,w2,w211,w4],[w11,w7,w0,w1,w260,w3,w4],[w11,w7,w0,w23,w2,w3,w4],[w11,w7,w0,w9,w2,w3,w4],[w11,w7,w1,w9,w2,w3,w4],[w11,w7,w1,w28,w8,w4],[w11,w7,w1,w28,w15,w3,w4],[w11,w7,w1,w28,w2,w12,w4],[w11,w7,w1,w8,w39,w4],[w11,w7,w9,w2,w3,w6,w4],[w11,w7,w9,w2,w3,w4],[w11,w34,w10,w1,w2,w3,w4],[w11,w34,w0,w1,w8,w4],[w11,w34,w0,w1,w15,w3,w4],[w11,w34,w0,w1,w2,w12,w4],[w11,w10,w0,w1,w26,w2,w4],[w11,w10,w0,w23,w2,w3,w4],[w11,w10,w0,w9,w8,w2,w4],[w11,w10,w0,w9,w2,w12,w4],[w11,w10,w1,w160,w2,w3,w4],[w11,w10,w1,w23,w2,w3,w4],[w11,w10,w1,w37,w2,w3,w4],[w11,w10,w1,w9,w8,w2,w4],[w11,w10,w1,w28,w8,w2,w4],[w11,w10,w1,w26,w2,w4],[w11,w10,w1,w8,w2,w163,w4],[w11,w10,w1,w8,w2,w39,w4],[w11,w10,w1,w8,w2,w78,w4],[w11,w10,w1,w8,w2,w70],[w11,w10,w1,w8,w2,w65],[w11,w10,w85,w9,w2,w3,w4],[w11,w10,w23,w2,w3,w6,w4],[w11,w10,w23,w2,w3,w4],[w11,w10,w9,w8,w2,w6,w4],[w11,w10,w9,w8,w2,w4],[w11,w10,w9,w32,w2,w3,w4],[w11,w10,w9,w15,w2,w3,w4],[w11,w10,w9,w2,w12,w4],[w11,w10,w9,w2,w3,w70],[w11,w10,w9,w2,w3,w65],[w11,w141,w0,w142,w2,w3,w4],[w11,w141,w142,w2,w3,w4],[w11,w182,w0,w1,w8,w2,w4],[w11,w182,w1,w8,w2,w4],[w11,w0,w69,w1,w2,w12,w4],[w11,w0,w1,w160,w2,w3,w4],[w11,w0,w1,w248,w2,w3,w4],[w11,w0,w1,w23,w2,w3,w4],[w11,w0,w1,w37,w15,w3,w4],[w11,w0,w1,w37,w2,w12,w4],[w11,w0,w1,w9,w8,w2,w4],[w11,w0,w1,w26,w397,w2,w4],[w11,w0,w1,w252,w96,w4],[w11,w0,w1,w8,w154,w4],[w11,w0,w1,w8,w96,w4],[w11,w0,w1,w8,w2,w108,w4],[w11,w0,w1,w162,w2,w4],[w11,w0,w1,w105,w2,w4],[w11,w0,w85,w9,w2,w3,w4],[w11,w0,w23,w15,w2,w3,w4],[w11,w0,w23,w2,w3,w6,w4],[w11,w0,w23,w2,w3,w4],[w11,w0,w206,w2,w3,w4],[w11,w0,w9,w8,w2,w6,w4],[w11,w0,w9,w8,w2,w4],[w11,w0,w9,w15,w2,w3,w4],[w11,w0,w9,w2,w12,w4],[w11,w0,w142,w2,w3,w4],[w11,w0,w26,w15,w2,w63,w4],[w317,w21,w0,w1,w2,w4],[w431,w0,w85,w9,w2,w3,w4],[w156,w16,w0,w23,w2,w3,w4],[w156,w7,w0,w23,w2,w3,w4],[w156,w10,w0,w23,w2,w3,w4],[w156,w0,w23,w15,w2,w3,w4],[w156,w0,w23,w2,w3,w4],[w53,w41,w0,w9,w2,w3,w4],[w53,w101,w10,w0,w2,w3,w4],[w53,w101,w0,w9,w2,w3,w4],[w53,w25,w10,w9,w2,w3,w4],[w53,w25,w0,w9,w2,w3,w4],[w53,w25,w9,w2,w3,w4],[w53,w19,w0,w9,w2,w3,w4],[w53,w17,w10,w0,w9,w2,w3],[w53,w17,w0,w9,w2,w3,w4],[w53,w16,w0,w9,w2,w3,w4],[w53,w7,w10,w9,w2,w3,w4],[w53,w7,w0,w9,w2,w3,w4],[w53,w7,w9,w2,w3,w4],[w53,w10,w0,w9,w8,w2,w4],[w53,w10,w0,w9,w2,w12,w4],[w53,w10,w0,w9,w2,w3,w65],[w53,w0,w85,w9,w2,w3,w4],[w53,w0,w9,w8,w2,w4],[w53,w0,w9,w15,w2,w3,w4],[w53,w0,w9,w2,w12,w4],[w318,w141,w0,w142,w2,w3,w4],[w318,w0,w142,w2,w3,w4],[w33,w111,w0,w1,w26,w15,w4],[w33,w21,w0,w1,w26,w15],[w33,w101,w0,w9,w2,w3,w4],[w33,w75,w16,w0,w1,w3,w4],[w33,w75,w0,w69,w1,w15,w3],[w33,w17,w10,w0,w1,w15,w3],[w33,w17,w10,w0,w1,w2,w12],[w33,w17,w10,w0,w9,w2,w3],[w33,w17,w0,w9,w2,w3,w4],[w33,w68,w10,w0,w1,w2,w3],[w33,w68,w0,w1,w2,w3],[w33,w18,w16,w0,w1,w15,w3],[w33,w16,w0,w1,w26,w4],[w33,w16,w0,w23,w15,w3,w4],[w33,w10,w0,w9,w15,w3,w4],[w33,w10,w0,w9,w2,w12,w4],[w33,w10,w0,w9,w2,w3,w65],[w33,w0,w1,w26,w15,w92,w4],[w33,w0,w23,w15,w3,w4],[w33,w0,w9,w15,w3,w4],[w33,w0,w9,w2,w12,w4],[w33,w0,w26,w15,w63,w4],[w322,w0,w1,w26,w15,w2,w4],[w165,w7,w0,w1,w8,w4],[w165,w10,w0,w1,w8,w2,w4],[w432,w7,w0,w1,w2,w12,w4],[w325,w7,w0,w1,w2,w12,w4],[w178,w29,w7,w1,w8,w6,w5],[w178,w7,w0,w1,w8,w4],[w127,w7,w0,w1,w8,w4],[w71,w7,w0,w1,w32,w3,w4],[w147,w7,w0,w1,w32,w3,w6],[w327,w0,w26,w15,w63,w5,w4],[w44,w111,w0,w1,w15,w5,w4],[w44,w21,w0,w1,w15,w5],[w44,w29,w0,w1,w2,w40,w4],[w44,w17,w10,w0,w1,w2,w5],[w44,w16,w0,w1,w26,w5,w4],[w44,w66,w0,w1,w2,w4],[w44,w171,w0,w1,w2,w4],[w44,w10,w0,w9,w2,w6,w5],[w44,w10,w0,w9,w2,w5,w4],[w44,w0,w1,w28,w2,w40,w4],[w44,w0,w1,w42,w4],[w44,w0,w1,w15,w92,w5,w4],[w44,w0,w9,w2,w6,w5],[w44,w0,w9,w2,w5,w4],[w44,w0,w15,w63,w5,w4],[w334,w0,w8,w2,w108,w5,w4],[w110,w0,w1,w42,w2,w12,w4],[w110,w0,w1,w2,w12,w40,w4],[w110,w0,w1,w2,w12,w4],[w217,w7,w10,w1,w8,w5,w4],[w217,w0,w9,w8,w2,w5,w4],[w36,w50,w7,w1,w8,w5,w4],[w36,w137,w7,w1,w8,w5,w4],[w36,w18,w7,w1,w8,w5,w4],[w36,w16,w7,w1,w8,w5,w4],[w36,w7,w10,w1,w8,w5,w4],[w36,w7,w1,w37,w8,w5,w4],[w36,w7,w1,w8,w5,w4,w80],[w36,w7,w1,w8,w5,w4,w124],[w36,w0,w9,w8,w2,w5,w4],[w111,w21,w0,w1,w15,w2,w5],[w111,w16,w1,w26,w2,w5,w4],[w111,w7,w1,w26,w15,w5,w4],[w111,w0,w15,w2,w63,w5,w4],[w338,w0,w9,w8,w2,w5,w4],[w21,w50,w7,w0,w1,w6,w5],[w21,w50,w7,w0,w1,w5,w4],[w21,w29,w7,w0,w1,w6,w5],[w21,w29,w7,w0,w1,w5,w4],[w21,w29,w7,w1,w8,w5,w4],[w21,w29,w7,w1,w6,w5],[w21,w29,w7,w1,w5,w4],[w21,w195,w0,w1,w2,w5,w4],[w21,w195,w0,w2,w6,w5],[w21,w195,w0,w2,w5,w4],[w21,w17,w7,w0,w1,w5,w4],[w21,w17,w7,w1,w8,w5,w4],[w21,w17,w7,w1,w6,w5],[w21,w17,w7,w1,w5,w4],[w21,w17,w34,w0,w1,w5,w4],[w21,w17,w10,w0,w1,w2,w5],[w21,w17,w0,w1,w2,w70,w4],[w21,w17,w0,w1,w2,w30,w4],[w21,w18,w7,w0,w1,w6,w5],[w21,w18,w7,w0,w1,w5,w4],[w21,w200,w7,w0,w1,w6,w5],[w21,w200,w7,w0,w1,w5,w4],[w21,w16,w7,w0,w1,w6,w5],[w21,w16,w7,w0,w1,w5,w4],[w21,w16,w0,w1,w26,w2,w5],[w21,w7,w10,w0,w1,w6,w5],[w21,w7,w10,w0,w1,w5,w4],[w21,w7,w10,w1,w8,w5,w4],[w21,w7,w10,w1,w6,w5],[w21,w7,w10,w1,w5,w4],[w21,w7,w0,w380,w1,w6,w5],[w21,w7,w0,w380,w1,w5,w4],[w21,w7,w0,w226,w1,w5,w4],[w21,w7,w0,w1,w245,w5,w4],[w21,w7,w0,w1,w37,w6,w5],[w21,w7,w0,w1,w37,w5,w4],[w21,w7,w0,w1,w28,w5,w4],[w21,w7,w0,w1,w26,w15,w5],[w21,w7,w0,w1,w30,w4],[w21,w7,w1,w28,w8,w5,w4],[w21,w7,w1,w28,w6,w5],[w21,w7,w1,w28,w5,w4],[w21,w34,w0,w1,w8,w5,w4],[w21,w34,w0,w1,w6,w5],[w21,w34,w0,w1,w5,w4],[w21,w76,w0,w1,w2,w4],[w21,w10,w0,w1,w2,w30,w4],[w21,w10,w0,w9,w2,w6,w5],[w21,w10,w0,w9,w2,w5,w4],[w21,w0,w1,w388,w2,w5,w4],[w21,w0,w1,w15,w2,w92,w5],[w21,w0,w1,w15,w2,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 636) (nx := stop_x_5) (decHints stop_P 2142 [0xa22df822dfa32df2,0xf1122887857832df,0x8a22df8622dfb32d,0x2df2278baf7889af,0x25b5f5ce0dfdcfd3,0xbb842df51b31dcf2,0xf27f32dfdcfa39f5,0x2dfaf52df72ad52d,0x32dff1f9a32dfae3,0xb862df83f51acf9b,0xf9aa99a962df525b,0xf322dfa222df9a66,0xf9acff1ff1f1e9ba,0x9c12df9d32df832d,0x51531661dff32df9,0x1f42df1e1bb942df,0x162fa73df533151b,0xcf880b4b335d5d81,0xf12df052dfd42dff,0xcfecf112b2b722df,0x152df0e25b0df727,0xdcf229cc73df2ecf,0xa83df99aecf252df,0x22df9b32dfaa9b0f,0x155ccdd51615fcfc,0x1e1ecf11bb1e152e,0x71fc71df1871f0dd,0x2df11442df452df1,0x42dfdd1542df11b1,0x516b551232122627,0xdf5216b521093df5,0x3df991552df71193,0xf8b98b99a842dfb9,0x2df422df9a8b942d,0xbb0e10e82e12e8d4,0x1a42df11bb452df1,0x42df552df7512df1,0x81c42df522df6b1b,0xb11881e182b18118,0xc3df1e42df2b0e1b,0xd1e9f42dfbafdc99,0xedac3df98b99b7fe,0x8bf1f142dfb0f9ed,0x3f9d12df9d32df99,0xdf9152df99052df1,0x752df8277213f252,0x135132e1558652df,0x2df11652df11bb0e,0xdf1e126b52127261,0xdf99115ecfbbc62,0xf99ccff52dfaa88,0x32df462df9fcf2d0,0x8b332dfaa00f4ca2,0x515952df2d1fc822,0x151fdaf4b1554b1d,0x4b51d50b5bb1d1d1,0xdf1184b4b8515bb5,0x2df10e4b1551f262,0xa91e151e129fbb46,0x2dff52df1e9d22df,0xc0df99aafccfaad5,0xe94c0df4c0df39f4,0x9fcfc262df462df1,0xfdaf9fc77f232df9,0x2df8b9a998ba998c,0xf4e3df0eafcdafe2,0x2dfbcff32df2ea90,0x50dfdafa062dfa33,0x2ea8baa8ba8bafcc,0xf2ea8b40f262df8b,0xa40f462df0ea732d,0x99aa91ea91ea40fa,0x35542df311ea99aa,0x120e50b10e54b2b3,0xf5fc156b22722121,0x1e1550e1564bd42d,0x3311550e15515115,0x53311550e1551e15,0xe42df0e12b5151e1,0x2b552b12de62df15,0x5512e5742df51551,0xba1515151e1550e1,0xdf9a142df090df8,0xcd910f862df95f6b,0xf10f99090dfc1f99,0x62df99aaf991f910,0x1f9979f20f9910f9,0xf9920f0e96641f4,0xf42dfeb920f20f92,0xe984f504dffceb99,0x942dffc562df00f0,0xf9fc77f0e9052df9,0x8b9a8ba912dfc62d,0xa4cafcc62df152df,0xdf2ea90fc04dfafc,0xab62dfaa922df252,0xa9aafcc50dfc62df,0x9aa992ea90f9a79f,0x490df1d61b2f1ea9,0x2b4b55619cf301df,0xb2b072df114b4b61,0x994f3df994b2b4b4,0x4cc1fc1fa273df4c,0xdf71fa71fa93df4c,0xdfc1f0ea4c99272,0xf10f372df7f3df6b,0xc1fc1f10f1e94cc1,0xf99172dfc1faa91f,0xa4cb72df910f472d,0xdfa4c994c8ba4ca,0xdf4cc72df8b4c6a,0x8b70f40f40f1e96a,0xf998b6a0df9c72df,0x71df94ca9e9fd72d,0x4c8bab53dfe72df8,0x73df4c9a8b0ea4ca,0x983df994cc1f71f4,0x4ca082dfe72df9aa,0x71f71faf93df4ced,0x94ced182dfc72df9,0xdceded8c3df9ed1e,0x99c72df71f71fb0f,0xfed9d21dfedb72df,0x82df9382df99282d,0xebeb2e3df4c99ed4,0x9febaa4c4ca082df,0xdf994ceb4f3df9a4,0xb704df9eb99eb604,0xdf9182dfebeb00fe,0xbe90dfe90df99282,0xaa72df59f9eba9fe,0x21df382dfa04df8b,0x4dfa4ca4caeb59fc,0x2df482df4ea90fb0,0x50df59faaebaebd7,0xa9a4c0ea4c9aaebc,0x1ea99aa992ea90f9,0xe82dfd82df00b50b,0x65565651d66c82df,0xfaf60e060060622f,0xf6440f82df6c82df,0x5054aa9061e4192d,0xaa9468f02020056f,0x250272214392df12,0x2df469f1e0292df4,0xdf00e2f5583f5549,0x440492df0b4b4692,0x4792dfd82df892df,0xa692df69f40f82df,0x4b43f392df4a4ca4,0x995f04bfaf892df5,0x49a3e4947f0df994,0x4ca4e4992dfa4a9a,0xa92df1e4a4c4a4ca,0xd66321df1d4fc2e4,0xfe82df66464d3f61,0x192df460e464792d,0xe3b92df0e4b6144,0xdf11bb1e181e1381,0xbd92df5312b11c92,0x411523d552c92dfb,0xb0b1e02b50e3553,0x111e31e03d84400,0x6b11b1e01140e11e,0xdf301df1e43093df,0x4460b1e04b5167a2,0x610e022f50e610e0,0xf0b611e044b5101e,0xf14b4b0da2dfba2d,0xa2df150b46b2dfe2,0xc1150b59c5ea2dff,0xce1fe1f1e0b110b9,0xbba2df0b2df119c9,0xb9c0b50b59c50b0,0x1f1e0b9c0b0b9c0e,0x1b2df10b9c9ce1fe,0xe40b0b9c9cca2df,0xdf1190fc50df8d4c,0xdf52b2df0be1f0b2,0xdf8bf6e60b5e63b2,0x2dfec8bfda2df3b2,0xc0b550becaa2df4b,0xb550bec8bf5b2dfe,0x50bfa2df43f00e60,0x50df4c48d0e48c4b,0x1e490f4c490f4c48,0xdfc50df4cc50df4c,0x46cd0df44c2e47b2,0xea2df64d3f1d0e61,0x2e4bb301dfcd0df4,0x2dacac40c2df8d46,0xf3c2dfec60b62eb,0xdfec6210baa2dff,0xb0b5c2df22ecec5a,0xc2dff0ff0f66f0f0,0xf2c2df4c2dff0f6,0x1ef0f7c2df1c2dff,0xdf1154283df5a0df,0x9bb12b30f2bac9c2,0x2bb03df419c2dfeb,0x81002b112bda0df1,0xbbbcc2df0063f2b1,0x162f502b34f12b12,0xb1801e12bbbdc2df,0x1ac2dfbb16572df2,0xf12b0b3df6a2df2b,0x4f94eb541df2b1a1,0xf153f500b1dc2df8,0xffc2df0c82dfec2d,0x6ec2df0d2df0d82d,0x2dfb2fcd0df1a1f1,0x9e82df160d2df1fc,0x2df4e90df2d2dfeb,0xbf14d2dff21df43d,0xdf42b2b19ff21df0,0x4da0df2b2b1bbda0,0xb4d1f4dbdbbbacac,0x1df445d2df1e100b,0xacacda0df42b2bf2,0x6d2df0e40bf004bb,0xf21df4473ff21df4,0x7d4e17d16b6b0e14,0xb7dda0df17d1dd1f,0xfad2df2e17d7d6b6,0x89f7d7d1dda0df89,0xdf553c0117d89f1d,0x2b2b112b1087f112,0x140010db115ed2df,0x1010a6f500e10100,0xd2df440e01152b2b,0xbd2df55f5087f5d,0x12df050f2df00140,0x5f87ffd2df04d002,0x5dd2df4d50f2df6a,0x2df4d61f2df60e15,0xe0dfd7f010e015ed,0x10e2df0e7f53c001,0x46e2df0512b2bdb,0xdf0a4f1547e2df0e,0xdf152b45f2df1bd2,0xf048e2dff82df1e2,0x7f7cf51549e2df30,0xf2b2bde2df1512b8,0x30f01db30f52e2d,0xee2df43e2df30f0e,0xf52b2b50030f0044,0x2df044f50e030f30,0x544fe2df44e2df0e,0xdf410db05087f30f,0xdf42b02bd2f2b8d2,0x2b0b12bf62df59d2,0xac2b072df5ad2df4,0xd2dfac5acacce2df,0x5046d2df2e0df015,0xf2e0df0bf44672df,0xb4f2df0eaf5512d,0xdf0ec2dfbe2df1d0,0x2b881655e2df4ae2,0x1131352bac2b12b1,0xdfacac2b0e0df66,0x2bed2df2e2df2b0e,0xe12b41b3df113c3c,0xdb4d1f1acac2b2b0,0xf0e14143d2df4141,0xb4ce2df141142e0d,0x444d2df40e1ac2b2,0xe0df0bf4f7f2e0df,0x44882df2e0df0e42,0x10151f2df0b1e1,0x4446f50e01151041,0xac2e14d501612df5,0x2b2b4b4b112b4b2b,0xe2b0e0dfacac14d,0xdf14dac6f2df7d16,0xc43e2df8d444d2e2,0x8cf4e2dffd2df8d4,0xfaf04f2df2bbe2df,0xf662b610e6b92df5,0x2df65e2df1511e2d,0x65ac6ac55bb53f2f,0x22f4b1e613e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:=[[w21,w0,w1,w2,w582,w4],[w21,w0,w9,w8,w2,w5,w4],[w21,w0,w9,w2,w6,w5],[w21,w0,w9,w2,w5,w4],[w21,w0,w15,w2,w63,w5],[w233,w7,w0,w1,w5,w4],[w457,w0,w23,w2,w3,w5,w4],[w234,w10,w9,w2,w3,w6,w5],[w234,w10,w9,w2,w3,w5,w4],[w41,w101,w0,w2,w3,w5,w4],[w41,w16,w0,w1,w3,w6,w5],[w41,w16,w0,w1,w3,w5,w4],[w41,w16,w0,w23,w3,w6,w5],[w41,w16,w0,w23,w3,w5,w4],[w41,w16,w0,w9,w3,w6,w5],[w41,w16,w0,w9,w3,w5,w4],[w41,w7,w10,w1,w3,w6,w5],[w41,w7,w10,w1,w3,w5,w4],[w41,w7,w10,w9,w3,w6,w5],[w41,w7,w10,w9,w3,w5,w4],[w41,w7,w0,w1,w3,w5,w4],[w41,w7,w0,w23,w3,w5,w4],[w41,w7,w0,w9,w3,w5,w4],[w41,w7,w9,w3,w6,w5],[w41,w7,w9,w3,w6,w5,w4],[w41,w7,w9,w3,w5,w4],[w41,w0,w1,w2,w3,w87,w4],[w41,w0,w85,w9,w3,w5,w4],[w41,w0,w23,w15,w3,w6,w5],[w41,w0,w23,w15,w3,w5,w4],[w41,w0,w9,w15,w3,w6,w5],[w41,w0,w9,w15,w3,w5,w4],[w41,w0,w9,w2,w12,w5,w4],[w41,w0,w9,w2,w3,w213,w4],[w101,w7,w1,w8,w5,w4],[w101,w7,w9,w2,w3,w5,w4],[w101,w0,w85,w2,w3,w5,w4],[w101,w0,w9,w8,w2,w5,w4],[w194,w68,w10,w0,w2,w3,w5],[w194,w68,w0,w2,w3,w5],[w348,w0,w23,w2,w3,w5,w4],[w459,w0,w9,w2,w3,w5,w4],[w235,w7,w0,w1,w8,w5,w4],[w50,w17,w7,w1,w8,w5,w4],[w50,w18,w10,w1,w2,w3,w5],[w50,w18,w0,w1,w8,w6,w5],[w50,w18,w0,w1,w8,w5,w4],[w50,w18,w0,w1,w15,w3,w5],[w50,w16,w0,w1,w8,w6,w5],[w50,w16,w0,w1,w8,w5,w4],[w50,w7,w10,w1,w8,w6,w5],[w50,w7,w10,w1,w8,w5,w4],[w50,w7,w0,w1,w26,w5,w4],[w50,w7,w0,w1,w8,w30,w4],[w50,w7,w0,w1,w105,w6,w5],[w50,w7,w1,w8,w39,w5,w4],[w50,w0,w1,w2,w12,w40,w4],[w350,w34,w0,w1,w8,w5,w4],[w83,w19,w7,w1,w3,w6,w5],[w83,w19,w7,w1,w3,w5,w4],[w83,w7,w10,w1,w8,w6,w5],[w83,w7,w10,w1,w8,w5,w4],[w83,w7,w0,w1,w8,w5,w4],[w83,w7,w1,w8,w6,w5],[w83,w7,w1,w8,w5,w4],[w83,w10,w1,w32,w2,w3,w4],[w83,w0,w1,w8,w2,w30,w4],[w29,w19,w16,w1,w3,w6,w5],[w29,w19,w16,w1,w3,w5,w4],[w29,w19,w7,w1,w3,w6,w5],[w29,w19,w7,w1,w3,w5,w4],[w29,w19,w1,w2,w3,w87,w4],[w29,w18,w16,w1,w2,w3,w5],[w29,w18,w7,w1,w8,w6,w5],[w29,w18,w7,w1,w8,w5,w4],[w29,w18,w7,w1,w15,w3,w5],[w29,w18,w10,w1,w2,w3,w5],[w29,w18,w1,w2,w3,w99,w4],[w29,w16,w7,w1,w8,w6,w5],[w29,w16,w7,w1,w8,w5,w4],[w29,w7,w10,w1,w8,w6,w5],[w29,w7,w10,w1,w8,w5,w4],[w29,w7,w1,w26,w5,w4],[w29,w7,w1,w8,w6,w5,w94],[w29,w7,w1,w8,w30,w4],[w29,w7,w1,w105,w6,w5],[w29,w7,w1,w2,w12,w40,w4],[w29,w34,w1,w8,w5,w4],[w29,w76,w1,w8,w2,w4],[w29,w66,w1,w2,w12,w4],[w29,w10,w1,w8,w2,w30,w4],[w29,w0,w1,w42,w2,w12,w4],[w195,w0,w8,w2,w5,w4],[w196,w0,w1,w62,w12,w5,w4],[w196,w0,w1,w2,w12,w5,w4],[w35,w18,w16,w0,w1,w3,w5],[w35,w18,w7,w10,w1,w3,w5],[w35,w18,w10,w0,w1,w3,w5],[w35,w18,w0,w1,w3,w99,w4],[w35,w7,w0,w1,w12,w40,w4],[w35,w66,w0,w1,w2,w12,w4],[w35,w0,w1,w62,w12,w5,w4],[w35,w0,w1,w42,w12,w4],[w35,w0,w1,w2,w12,w264,w4],[w35,w0,w1,w2,w116,w40,w4],[w354,w0,w1,w8,w2,w5,w4],[w166,w7,w1,w8,w6,w5,w59],[w166,w7,w1,w8,w5,w4],[w355,w0,w1,w2,w40,w4],[w137,w7,w0,w1,w8,w30,w4],[w137,w7,w1,w8,w39,w5,w4],[w137,w76,w0,w1,w8,w2,w4],[w197,w7,w0,w8,w6,w5],[w197,w7,w0,w8,w5,w4],[w149,w7,w0,w8,w5,w4],[w149,w0,w8,w2,w30,w4],[w56,w19,w16,w0,w3,w6,w5],[w56,w19,w16,w0,w3,w5,w4],[w56,w19,w7,w10,w3,w6,w5],[w56,w19,w7,w10,w3,w5,w4],[w56,w19,w7,w0,w3,w6,w5],[w56,w19,w7,w0,w3,w5,w4],[w56,w19,w0,w2,w3,w87,w4],[w56,w18,w16,w0,w2,w3,w5],[w56,w18,w7,w10,w2,w3,w5],[w56,w18,w10,w0,w2,w3,w5],[w56,w7,w10,w0,w8,w6,w5],[w56,w7,w10,w0,w8,w5,w4],[w56,w7,w10,w8,w6,w5],[w56,w7,w10,w8,w5,w4],[w56,w10,w0,w8,w2,w30,w4],[w56,w10,w32,w2,w3,w4],[w471,w66,w0,w2,w12,w4],[w112,w19,w16,w0,w3,w6,w5],[w112,w19,w16,w0,w3,w5,w4],[w112,w19,w7,w0,w3,w6,w5],[w112,w19,w7,w0,w3,w5,w4],[w112,w18,w16,w0,w2,w3,w5],[w112,w18,w10,w0,w2,w3,w5],[w112,w16,w7,w0,w8,w6,w5],[w112,w16,w7,w0,w8,w5,w4],[w359,w76,w0,w1,w2,w6,w5],[w75,w0,w23,w2,w3,w5,w4],[w25,w7,w10,w1,w12,w5,w4],[w25,w7,w10,w9,w3,w6,w5],[w25,w7,w10,w9,w3,w5,w4],[w25,w7,w0,w1,w3,w94,w4],[w25,w7,w0,w23,w3,w5,w4],[w25,w7,w9,w3,w6,w5],[w25,w7,w9,w3,w6,w5,w4],[w25,w7,w9,w3,w5,w4],[w25,w10,w1,w2,w12,w74,w4],[w25,w10,w1,w2,w12,w40,w4],[w25,w10,w9,w2,w12,w6,w5],[w25,w10,w9,w2,w12,w5,w4],[w25,w10,w9,w2,w3,w74,w4],[w25,w0,w9,w2,w12,w5,w4],[w25,w9,w2,w12,w6,w5],[w25,w9,w2,w12,w5,w4],[w25,w9,w2,w3,w6,w74,w4],[w25,w9,w2,w3,w74,w4],[w477,w68,w0,w1,w2,w3,w5],[w19,w169,w0,w1,w2,w3,w5],[w19,w17,w7,w10,w1,w3,w5],[w19,w17,w7,w1,w3,w6,w5],[w19,w17,w7,w1,w3,w5,w4],[w19,w68,w0,w1,w2,w3,w5],[w19,w18,w16,w0,w1,w3,w5],[w19,w18,w7,w10,w1,w3,w5],[w19,w18,w10,w0,w1,w3,w5],[w19,w18,w0,w1,w15,w3,w5],[w19,w18,w0,w1,w3,w6,w5],[w19,w18,w0,w1,w3,w5,w4],[w19,w16,w0,w1,w26,w6,w5],[w19,w16,w0,w1,w26,w5,w4],[w19,w16,w0,w1,w12,w6,w5],[w19,w16,w0,w1,w12,w5,w4],[w19,w16,w0,w1,w3,w79,w5],[w19,w16,w0,w1,w3,w5,w80],[w19,w16,w0,w1,w3,w87,w4],[w19,w16,w0,w23,w3,w6,w5],[w19,w16,w0,w23,w3,w5,w4],[w19,w16,w0,w9,w3,w6,w5],[w19,w16,w0,w9,w3,w5,w4],[w19,w16,w1,w28,w3,w6,w5],[w19,w16,w1,w28,w3,w5,w4],[w19,w7,w10,w1,w12,w6,w5],[w19,w7,w10,w1,w12,w5,w4],[w19,w7,w10,w1,w3,w79,w5],[w19,w7,w10,w1,w3,w5,w80],[w19,w7,w10,w1,w3,w87,w4],[w19,w7,w10,w9,w3,w6,w5],[w19,w7,w10,w9,w3,w5,w4],[w19,w7,w0,w1,w12,w6,w5],[w19,w7,w0,w1,w12,w5,w4],[w19,w7,w0,w1,w3,w87,w4],[w19,w7,w0,w23,w3,w6,w5],[w19,w7,w0,w23,w3,w5,w4],[w19,w7,w0,w9,w3,w6,w5],[w19,w7,w0,w9,w3,w5,w4],[w19,w7,w1,w9,w3,w6,w5],[w19,w7,w1,w9,w3,w5,w4],[w19,w7,w1,w28,w3,w6,w5],[w19,w7,w1,w28,w3,w5,w4],[w19,w7,w9,w3,w6,w5],[w19,w7,w9,w3,w6,w5,w4],[w19,w7,w9,w3,w5,w4],[w19,w34,w0,w1,w3,w6,w5],[w19,w34,w0,w1,w3,w5,w4],[w19,w0,w1,w15,w3,w87,w4],[w19,w0,w1,w2,w12,w40,w4],[w19,w0,w85,w9,w3,w6,w5],[w19,w0,w85,w9,w3,w5,w4],[w19,w0,w23,w15,w3,w6,w5],[w19,w0,w23,w15,w3,w5,w4],[w19,w0,w9,w15,w3,w6,w5],[w19,w0,w9,w15,w3,w5,w4],[w19,w0,w9,w2,w12,w6,w5],[w19,w0,w9,w2,w12,w5,w4],[w19,w0,w9,w2,w3,w87,w4],[w19,w1,w28,w2,w3,w87,w4],[w120,w0,w1,w2,w12,w4],[w362,w7,w10,w1,w2,w3,w5],[w169,w16,w0,w1,w2,w3,w5],[w169,w10,w0,w1,w8,w2,w5],[w169,w10,w0,w9,w2,w3,w5],[w169,w0,w9,w2,w3,w5],[w17,w16,w7,w1,w8,w6,w5],[w17,w16,w7,w1,w8,w5,w4],[w17,w7,w10,w1,w8,w5],[w17,w7,w10,w1,w8,w5,w4],[w17,w7,w10,w1,w15,w3,w5],[w17,w7,w10,w1,w2,w12,w5],[w17,w7,w10,w9,w2,w3,w5],[w17,w7,w1,w26,w5,w4],[w17,w7,w1,w8,w70,w4],[w17,w7,w1,w8,w30,w4],[w17,w7,w1,w15,w3,w70,w4],[w17,w7,w1,w2,w12,w70,w4],[w17,w7,w1,w2,w12,w40,w4],[w17,w7,w23,w2,w3,w6,w5],[w17,w7,w23,w2,w3,w5,w4],[w17,w7,w9,w2,w3,w6,w5],[w17,w7,w9,w2,w3,w5,w4],[w17,w10,w0,w1,w2,w3,w87],[w17,w10,w0,w23,w2,w3,w5],[w17,w10,w0,w9,w8,w2,w5],[w17,w10,w0,w9,w2,w12,w5],[w17,w0,w1,w42,w2,w12,w4],[w17,w0,w23,w2,w3,w5,w4],[w17,w0,w9,w8,w2,w5,w4],[w17,w1,w32,w2,w12,w4],[w288,w7,w1,w8,w5,w4],[w363,w7,w10,w1,w2,w3,w5],[w68,w16,w0,w1,w2,w3,w5],[w68,w496,w0,w1,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 636) (nx := stop_x_5) (decHints stop_P 1374 [0x4b4e164b4b2b7d11,0x64b2b110e0df12b1,0x4c6f2dfde2dfeb91,0x2df48e2df8d0e48d,0x4c444c2e48d0e4ee,0xfe2df49e2df48d8d,0xcfd2df4912df4c44,0xd41444c1e4a72df4,0xfa1f4ae2df111e67,0x7a2df411e4bb449c,0x1e03e1192df1d0e4,0x4991f40100114185,0x48f2df47f2dfa4a4,0xf2df48f2df49f2df,0xf9f2df448f2df449,0x1702df949499c12d,0x48b44003df4003df,0x448b4d12df9003df,0xeb3df8b994cd8ccd,0xdf8b2df8ccdaf2df,0xf2dfdcdc448b40a2,0x94ff2dffb3df8b9d,0xdfbf2dfb72df9f2f,0xdfcf2df9ef2df7f2,0xdf0e48b0a2df99b2,0x4a4a0e49f3df48f3,0xdf404df44ca103df,0x41df2df9203dfcf2,0xe10e41e8442e141,0x7f2df9b0f48b4114,0x3df44a303dfd21df,0xb4a9f303df900f5f,0x44e12df70f8b70f5,0x8b8baa70f8b503df,0xdf8b40f403dfa8ba,0x72df991f8b40f292,0xdf84893df49a441,0xcb71df8703dfedab,0x8211df4703df8b,0x903dfbc00803df4,0x7f973df040d0f104,0x3df04c03df703dfb,0x2bacd03df151dfe8,0x3dface03dfbcbc1,0xbac83a3dfb61df4a,0xfbcf03dfbe3df210,0xf343df143df8ab0d,0xb683df4d0f10483d,0xd93dfedb7f113dfb,0xdf4d0f00f12dfb7f,0xed41bb41dbdb5c3,0x2b2b6c3df4113df0,0x7f013df64fb7f4bb,0x4df8b5e3df4ed44b,0x400c1f013df12b90,0xa50df8400b4f8148,0xac4f8211df06f8bc,0x3df44d0f00613dfa,0x3df1bc4a13df0071,0x44d0f100408f81,0xbb11001bbe13dfbb,0xf151df4b13df44bb,0x141140ebb0e4bb18,0x13dfbb0e2bbb1133,0xbcbbbcbbc13dfbb0,0xf0ebbf13dfbbbbbc,0x1bbacbbbcbb213d,0xf614114d13df3e10,0x811bc913dfbb513d,0xbb0e4bbf8fab0df4,0x2bbb114b2b1144bb,0xcbbbcbb023dfbb2b,0xb123dfbbbb1bbacb,0xacbbbcbb313df0eb,0x23dfbb0b0bbb1122,0xbbeb413df513dfa2,0x5abbba2dfbb1ea11,0x60b6f03df323dfbb,0x1da2df913df513df,0xe1423df818117d3e,0xdfae3df0b11887d0,0x8ed8c1f1bfac0523,0xf118823df9af816f,0xb1bc923df2bfd83d,0xa23df52bf9d3df20,0x3dfb23df7e3df0b1,0xb68bf6622668bff0,0x2bfad23dfac0e2a0,0xe23df6c23df1c2df,0xe3df2a0e656aa6aa,0x23df9e3df0b11bf8,0xacf23df8d5c23dfb,0xf23df2b2b11666b1,0xb2b26f2b6bbb88bb,0x2bac2b2b033dfbb2,0xbbb1bf3e12bbb2b,0xb133df4e0bbb111e,0xdf4b2b11013df110,0x33df1f23dfac213,0xb0044313df52b1ac,0x4450e08c8550b0,0xc2df800580e50b0b,0x405005233df0085a,0x11001e18511001,0x515151153e1bb101,0x943df44843df110e,0x8b44343df143df44,0x333df3c1dfedc1f4,0xd93dfbb49622dfa4,0x4bb722dfb7f71fbb,0xd2e45c3df483df0e,0xdf0e4ed4bb4acace,0xdfb7f3e46c3df683,0xb7facac333df44c1,0xd44b7f433df4bbed,0xfebbbbbac904df4e,0xa8b3ea5e3dfa433d,0x5eaec0eaf1ff1f0e,0xa0eec2decece1fec,0xf4e4aece1f1eecbb,0x93df449822dfa4c1,0x61df5c1df71fbc48,0x4733df991f633df9,0x8c8b8b1e4070f949,0xe470f40f8c98b99,0x38f998b98bdc8b8b,0xf733df940fc72df9,0xdf20b933df70f940,0xca9970f4ca46ba33,0x48c922df4c733df4,0x4c8c8c0e48c4c48c,0x4c933df4733df4c4,0xf2e4833dfd72df4c,0x98b44c440f4ca33d,0xdf8b98b0e98baa8b,0x933df8b40f1e96a0,0xdf121c7f1298b40f,0x7c1df8c7f24f08a0,0xfa22df802dfd33df,0xf8a2df0b11df070d,0xdfab2df1a2dfa82d,0xcf3e420059c001a2,0x3df49f2df48f2dfa,0x43df243df043dff3,0x2004cf9494543df4,0x9cdc22df994491e4,0x494003dfcd92b3df,0x9c33df243df8c8c9,0xdfbb2dff33df98b9,0x543dfdcdc94942a2,0x3df443df48f998b9,0xdf9643dfe72df9d3,0x2a2df9cb2df043,0xe0f743df120b11b2,0x22dfb43df4a43df4,0xe22dfa44af3df44d,0xf043df4ca4f33df4,0xec22a4c543df99bc,0x53df1155e1f59cec,0x3df9cc43df413df1,0x3df0e9c053df9cf4,0xf0e73dfe0f9c9ce4,0x653df14553df453d,0x40f653df1ea470f4,0x154953df0e048c00,0x15d811e0bd2df58f,0x5d03e1bb753df881,0xdf187f0e14a53df5,0xfb0f4129c10205b0,0x1103e1400753df68,0xe1bb510102e1abf5,0xd2df0e1855d5d151,0xb0e12b2e1bb50e1d,0x1511bb6b1d0df181,0x71225b0df11ed2df,0xb853df120b6b129c,0xc448b953dfd6f8c6,0xa53dfa9b0f48b8cd,0xf00f4ccf880df452,0x2df00f4232df753d,0xdf0b62d3df6ec633,0x991f0b0b853df2c2,0x3df900f4d3df4aaf,0xb6b0e5fd2df77fa5,0x24b556b20b0b0e26,0x118511002e1400,0xdfc53df20c31df01,0x274e53df274d53]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:=[[w68,w10,w0,w1,w8,w2,w5],[w68,w10,w0,w9,w2,w3,w5],[w68,w0,w1,w8,w2,w5],[w68,w0,w9,w2,w3,w5],[w367,w16,w0,w1,w2,w3,w5],[w483,w10,w0,w1,w2,w3,w5],[w290,w7,w0,w1,w8,w30,w4],[w18,w16,w0,w1,w26,w2,w5],[w18,w16,w0,w1,w2,w12,w5],[w18,w16,w0,w23,w2,w3,w5],[w18,w16,w0,w9,w2,w3,w5],[w18,w7,w10,w1,w8,w6,w5],[w18,w7,w10,w1,w8,w5],[w18,w7,w10,w1,w8,w5,w4],[w18,w7,w10,w1,w15,w3,w5],[w18,w7,w10,w1,w2,w12,w5],[w18,w7,w10,w9,w2,w3,w5],[w18,w7,w0,w1,w26,w15,w5],[w18,w7,w0,w1,w26,w5,w4],[w18,w7,w0,w1,w8,w30,w4],[w18,w7,w0,w1,w15,w12,w5],[w18,w7,w9,w2,w3,w6,w5],[w18,w7,w9,w2,w3,w5,w4],[w18,w10,w0,w1,w2,w12,w5],[w18,w10,w0,w23,w2,w3,w5],[w18,w10,w0,w9,w2,w3,w5],[w18,w0,w1,w2,w12,w99,w4],[w18,w0,w1,w2,w12,w40,w4],[w18,w0,w23,w15,w2,w3,w5],[w18,w0,w23,w2,w3,w6,w5],[w18,w0,w23,w2,w3,w5,w4],[w18,w0,w9,w2,w3,w6,w5],[w18,w0,w9,w2,w3,w5,w4],[w180,w16,w0,w1,w2,w3,w5],[w180,w0,w1,w2,w3,w5],[w368,w10,w0,w1,w2,w3,w5],[w200,w7,w0,w1,w8,w5,w4],[w138,w7,w0,w1,w2,w12,w4],[w138,w0,w1,w2,w12,w4],[w16,w7,w0,w1,w26,w6,w5],[w16,w7,w0,w1,w26,w5,w4],[w16,w7,w0,w1,w8,w30,w4],[w16,w7,w0,w1,w32,w3,w4],[w16,w7,w0,w23,w8,w6,w5],[w16,w7,w0,w23,w8,w5,w4],[w16,w7,w1,w28,w8,w6,w5],[w16,w7,w1,w28,w8,w5,w4],[w16,w7,w1,w8,w39,w5,w4],[w16,w34,w0,w1,w8,w6,w5],[w16,w34,w0,w1,w8,w5,w4],[w16,w0,w1,w160,w3,w6,w5],[w16,w0,w1,w160,w3,w5,w4],[w16,w0,w1,w37,w8,w6,w5],[w16,w0,w1,w37,w8,w5,w4],[w16,w0,w1,w26,w2,w118,w4],[w16,w0,w1,w15,w3,w87,w4],[w16,w0,w1,w2,w12,w40,w4],[w16,w0,w1,w2,w3,w229,w4],[w16,w0,w1,w2,w3,w70,w4],[w16,w0,w1,w2,w3,w99],[w16,w0,w1,w2,w3,w99,w4],[w16,w0,w23,w26,w2,w6,w5],[w16,w0,w23,w26,w2,w5,w4],[w16,w0,w23,w2,w12,w6,w5],[w16,w0,w23,w2,w12,w5,w4],[w16,w0,w23,w2,w3,w79,w5],[w16,w0,w23,w2,w3,w5,w80],[w16,w0,w9,w2,w12,w6,w5],[w16,w0,w9,w2,w12,w5,w4],[w16,w0,w26,w2,w63,w5,w4],[w16,w1,w26,w2,w92,w5,w4],[w139,w7,w9,w2,w3,w6,w5],[w139,w7,w9,w2,w3,w5,w4],[w139,w0,w9,w2,w3,w6,w5],[w139,w0,w9,w2,w3,w5,w4],[w7,w66,w0,w1,w2,w12,w4],[w7,w10,w0,w1,w26,w5,w4],[w7,w10,w0,w1,w8,w30,w4],[w7,w10,w0,w9,w8,w6,w5],[w7,w10,w0,w9,w8,w5,w4],[w7,w10,w1,w160,w3,w6,w5],[w7,w10,w1,w160,w3,w5,w4],[w7,w10,w1,w37,w8,w6,w5],[w7,w10,w1,w37,w8,w5,w4],[w7,w10,w1,w9,w8,w6,w5],[w7,w10,w1,w9,w8,w5,w4],[w7,w10,w1,w28,w8,w5,w4],[w7,w10,w1,w26,w5,w4],[w7,w10,w1,w8,w163,w5,w4],[w7,w10,w1,w8,w39,w5,w4],[w7,w10,w1,w8,w78,w5,w4],[w7,w10,w1,w8,w79,w5],[w7,w10,w1,w8,w5,w80],[w7,w10,w1,w8,w30,w4],[w7,w10,w1,w32,w3,w6,w4],[w7,w10,w1,w32,w3,w4],[w7,w10,w1,w2,w12,w40,w4],[w7,w10,w9,w8,w6,w5],[w7,w10,w9,w8,w6,w5,w4],[w7,w10,w9,w8,w5,w4],[w7,w10,w9,w15,w3,w6,w5],[w7,w10,w9,w15,w3,w5,w4],[w7,w10,w9,w2,w12,w6,w5],[w7,w10,w9,w2,w12,w5,w4],[w7,w10,w9,w2,w3,w79,w5],[w7,w10,w9,w2,w3,w5,w80],[w7,w182,w0,w1,w8,w5,w4],[w7,w182,w1,w8,w5,w4],[w7,w0,w69,w1,w12,w5,w4],[w7,w0,w1,w245,w8,w5,w4],[w7,w0,w1,w160,w3,w5,w4],[w7,w0,w1,w248,w8,w5,w4],[w7,w0,w1,w23,w8,w5,w4],[w7,w0,w1,w37,w26,w5,w4],[w7,w0,w1,w37,w8,w30,w4],[w7,w0,w1,w37,w105,w6,w5],[w7,w0,w1,w9,w8,w5,w4],[w7,w0,w1,w26,w15,w118,w4],[w7,w0,w1,w8,w153,w4],[w7,w0,w1,w8,w108,w5,w4],[w7,w0,w1,w8,w6,w94,w313],[w7,w0,w1,w8,w94,w4],[w7,w0,w1,w8,w30,w4,w80],[w7,w0,w1,w8,w30,w4,w124],[w7,w0,w1,w162,w6,w5],[w7,w0,w1,w162,w5,w4],[w7,w0,w1,w105,w6,w5,w59],[w7,w0,w1,w105,w6,w5,w313],[w7,w0,w1,w105,w5,w4],[w7,w0,w1,w32,w155,w6,w5],[w7,w0,w1,w32,w12,w6,w4],[w7,w0,w1,w32,w12,w4],[w7,w0,w1,w32,w211,w6,w5],[w7,w0,w1,w32,w3,w6,w94],[w7,w0,w1,w42,w12,w40,w4],[w7,w0,w1,w42,w12,w4],[w7,w0,w1,w15,w12,w40,w4],[w7,w0,w1,w2,w12,w573,w4],[w7,w0,w1,w2,w12,w264,w4],[w7,w0,w1,w2,w268,w40,w4],[w7,w0,w1,w2,w116,w40,w4],[w7,w0,w1,w2,w81,w40,w4],[w7,w0,w1,w39,w30,w4],[w7,w0,w1,w78,w30,w4],[w7,w0,w23,w8,w6,w5],[w7,w0,w23,w8,w6,w5,w4],[w7,w0,w23,w8,w5,w4],[w7,w0,w23,w15,w3,w6,w5],[w7,w0,w23,w15,w3,w5,w4],[w7,w0,w23,w2,w12,w6,w5],[w7,w0,w23,w2,w12,w5,w4],[w7,w0,w9,w8,w6,w5],[w7,w0,w9,w8,w6,w5,w4],[w7,w0,w9,w8,w5,w4],[w7,w0,w9,w15,w3,w6,w5],[w7,w0,w9,w15,w3,w5,w4],[w7,w0,w9,w2,w12,w6,w5],[w7,w0,w9,w2,w12,w5,w4],[w7,w0,w26,w15,w63,w5,w4],[w7,w1,w205,w8,w6,w5,w59],[w7,w1,w205,w8,w5,w4],[w7,w1,w295,w8,w5,w4],[w7,w1,w9,w8,w6,w5],[w7,w1,w9,w8,w5,w4],[w7,w1,w28,w26,w5,w4],[w7,w1,w28,w8,w6,w5,w94],[w7,w1,w28,w8,w30,w4],[w7,w1,w28,w2,w12,w40,w4],[w7,w1,w26,w15,w92,w5,w4],[w7,w1,w8,w301,w5,w4],[w7,w1,w8,w108,w5,w4],[w7,w1,w8,w39,w5,w4,w124],[w7,w1,w39,w30,w4],[w7,w9,w297,w2,w3,w5,w4],[w7,w9,w8,w6,w5],[w7,w9,w8,w6,w5,w4],[w7,w9,w8,w5,w4],[w7,w9,w15,w3,w6,w5],[w7,w9,w15,w3,w5,w4],[w7,w9,w2,w12,w6,w5],[w7,w9,w2,w12,w5,w4],[w34,w10,w0,w1,w8,w5,w4],[w34,w0,w69,w1,w15,w3,w5],[w34,w0,w1,w26,w5,w4],[w34,w0,w1,w8,w70,w4],[w34,w0,w1,w8,w30,w4],[w34,w0,w1,w15,w3,w229,w4],[w34,w0,w1,w15,w3,w70,w4],[w34,w0,w1,w2,w12,w70,w4],[w34,w0,w1,w2,w12,w40,w4],[w34,w0,w23,w2,w3,w6,w5],[w34,w0,w23,w2,w3,w5,w4],[w34,w0,w9,w2,w3,w6,w5],[w34,w0,w9,w2,w3,w5,w4],[w34,w1,w28,w8,w5,w4],[w242,w10,w0,w9,w2,w3,w4],[w242,w10,w9,w2,w3,w4],[w242,w0,w9,w2,w3,w4],[w243,w0,w1,w26,w15,w2,w4],[w76,w0,w1,w391,w8,w2,w4],[w76,w0,w1,w8,w2,w4,w124],[w76,w0,w1,w2,w39,w4],[w76,w0,w1,w2,w78,w4],[w76,w1,w28,w8,w2,w4],[w66,w0,w1,w152,w2,w12,w4],[w66,w0,w1,w15,w2,w12,w4],[w66,w0,w1,w2,w116,w4],[w66,w0,w1,w2,w81,w4],[w66,w0,w152,w2,w12,w4],[w66,w1,w28,w2,w12,w4],[w171,w0,w1,w2,w12,w4],[w10,w0,w1,w8,w153,w2,w4],[w10,w0,w1,w32,w2,w12,w4],[w10,w0,w1,w42,w2,w12,w4],[w10,w0,w1,w2,w163,w30,w4],[w10,w0,w1,w2,w39,w30,w4],[w10,w0,w1,w2,w78,w30,w4],[w10,w0,w293,w8,w2,w5,w4],[w10,w0,w23,w2,w12,w6,w5],[w10,w0,w23,w2,w12,w5,w4],[w10,w0,w23,w2,w3,w64,w5],[w10,w0,w23,w2,w3,w5,w65],[w10,w0,w9,w26,w2,w5,w4],[w10,w0,w9,w8,w2,w64,w5],[w10,w0,w9,w8,w2,w5,w65],[w10,w0,w9,w8,w2,w30,w4],[w10,w0,w9,w91,w2,w3,w4],[w10,w0,w9,w32,w2,w3,w4],[w10,w0,w9,w2,w12,w40,w4],[w10,w0,w9,w2,w3,w213,w4],[w10,w0,w9,w2,w3,w74,w4],[w10,w0,w9,w2,w3,w87,w4],[w10,w1,w9,w32,w2,w3,w4],[w10,w1,w28,w8,w2,w30,w4],[w10,w1,w32,w2,w12,w4],[w10,w9,w32,w2,w3,w6,w4],[w10,w9,w32,w2,w3,w4],[w10,w9,w2,w3,w74,w4],[w0,w507,w1,w2,w12,w4],[w0,w69,w1,w15,w2,w3,w229],[w0,w69,w1,w2,w12,w74,w4],[w0,w69,w1,w2,w12,w40,w4],[w0,w226,w1,w2,w30,w4],[w0,w1,w160,w2,w3,w87,w4],[w0,w1,w248,w2,w3,w99,w4],[w0,w1,w388,w8,w2,w5,w4],[w0,w1,w37,w2,w12,w40,w4],[w0,w1,w9,w8,w2,w30,w4],[w0,w1,w28,w42,w2,w12,w4],[w0,w1,w26,w393,w15,w2,w4],[w0,w1,w26,w62,w15,w5,w4],[w0,w1,w252,w96,w585,w4],[w0,w1,w8,w254,w4],[w0,w1,w8,w96,w30,w4],[w0,w1,w8,w2,w77,w5,w4],[w0,w1,w298,w2,w12,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 636) (nx := stop_x_5) (decHints stop_P 2408 [0x470f29f114f53df1,0x403df4732df70f8b,0xb400110150e102e1,0x8ba8ba8b8baa70f5,0x2df8b40ff53df49f,0x63df173df8b40f39,0xdf49c0889b312041,0x494f491f449c0492,0x832df96f49e0df,0xf8563dfe6f0e0101,0x8815d8810e0ef0d,0x63df65f1e8703df8,0x63dfef0df8333df4,0x3df0078f055d0083,0xf0df0e2df263df66,0x763dff9f005b0dfe,0x4263df0af9c263df,0xf5cfd33dfbbf4b0f,0x6f510e088f60463d,0xf63df18113263dff,0x8b36f60363df89d8,0x2df563df07f4dc44,0x3df417f9b0f48b3a,0xa2dfdb2df763df66,0x2df880df4dcf4203,0xc02df4eb4a32dfb0,0x9dec20b19c5b32df,0x82df9a2df46b0df4,0x91f4a2dfc1f469fb,0xf4a444a2dfeb2df9,0x4d32df9a45a2dfba,0xfd51df5a2dffb2df,0xf603df49bf54a63d,0x63df1e085522863d,0x2b3102be32df2059,0x63df5c43dff0f22b,0xeecf0fec0b0dfecb,0xdf9decec0e5ec9c0,0xcecc63df513dfe63,0xc9cececd63df2bf9,0x54793df0048c0ade,0xd12bbb993df583f1,0x3df5073dfad25f1a,0x7b0df94494458bb9,0xdf803df0e4d0f1af,0xfd4f903df18443b3,0xaf1889f6b1bb4b3d,0xd3df0048c0073df2,0x84713df448af1543,0xb6f3df772df813df,0x73df673df1ec14bb,0xfaaf3dfe2f1e2df5,0xc10babf3df9c070d,0xf3df23acf3dfad2e,0x533df373df5523ad,0xf8613df8228e33df,0x9c23aef3df88823d,0x92df311df4c0e4ad,0x163df7b0df4c0e46,0xa4c0e4a63df9a1df,0xbb490dfa1f1f32df,0x3dfea2dffc2df1ec,0x73dffa2df792df57,0x3df773dfcd892df6,0xfa9873df98fed9b3,0x5c43df10b2ec142d,0x4b1ecf5114c93df1,0x83df0e12bbbe93df,0xdc944162f30f30f0,0xd753dffcf970f944,0xb7f04d0f8b2b3dfc,0xf4872df5045b3df8,0xd5dc94113df0e4d0,0x982df5114db3dfe,0xf263df0e3f50b0b0,0xb30f440c3df4383d,0xf530f04430f01152,0xb30fac1c3df01030,0x2c3df15f73df12b2,0x2df5083df112b1bb,0x183df0e2b3c3dfc9,0x3df004583df010bb,0x54783df088550045,0x3df0e0c53dfc31df,0xd30f03f3305005b7,0x3df363dfb73df5d5,0x13df7c3df7a3df88,0xf0e2bf73df433df0,0x530f183df0e15d30,0xc3df15d2e2df30f5,0xf8ba83df88223379,0x3df1b2e78b8bac3d,0x30fcc3df20b26bc7,0x583df44995dd73df,0x94998cdcdc8c44dc,0x70f9dc444e98cdc4,0x94499dc3e2dfdc8c,0xc44463df783df27f,0x1e9dc9c2df1c3dfd,0xa53df753df9dc9dc,0x83df9883df082df9,0xc48b0e4dc94e2df3,0x3dfd02df98b4a44d,0xf4a4dc4f33df4438,0x3df383dfdc4c043d,0x2df443dfa583df24,0x542df513783dfe0,0x52b2b44e4f50b0b0,0x1b3df1010052b001,0xdf048acac302b1ac,0xdf71f301a13df3b3,0x972df501b13dfe21,0xbbc18831c13dfbc8,0xdfdb3df401d13df2,0x71f3d42df9104e13,0x1a3df5ea3df0b14b,0x133180e18165e2df,0xa73df83132b1e1bb,0xb102b30f112b1811,0xdf040a3df1e42df2,0xc3dfd61df132b693,0x400511510b0b0e0d,0xe052b0066d2fd2f4,0xbb13b73df842f0b1,0x3df0b2b12b1233df,0x12a3df1b83dfacec,0x10e0db141002b12b,0xf52b2b443e1df500,0x70f01005100742d,0x11001e141ebf50,0xb2255f0f093df001,0x6bc73df6b52f0df6,0x20b2193df06b6b66,0xdfde3df6680f5612,0x2660b6293df22f03,0xda3df913df8a3df2,0xd73df6393df3c2df,0xe6566493df853df,0xb1d80f61220b280f,0x3df1550b13d3d550,0x93df3c0bb63df1f8,0x3df3c10bc63df652,0x3dfbb0baff3df539,0x93dfbb6fc3df0bd6,0x1e1bb1bb88616164,0x83df12b2b117bf2b,0xdf31331bb1112f10,0x8a03dfbb660e1693,0xb1f13df1ebb2bbc8,0x1bb183df2bbb10e2,0xbb33bb2a3df2b2b1,0xd0f448c8c441bb2b,0xc8c994998c98c8c4,0x10f447b0df6e2df8,0x3df43b3dffbf910f,0xdf9842df9cc2df4b,0xf9993df272df9953,0x47b0df97e2df793d,0xf4c8c793df95f48c,0xf8cebeb44793dfe8,0x4e98c4491e8c44d0,0xc8c449f42df9dc44,0x9ebfc4470f8e2df8,0xc44db3dfc83df75f,0x1e9dcdc2df2c3dfd,0xf4499052df9942df,0x9e93df182df9a53d,0x4470f99e2dfc93df,0xf152df98b4a48c8b,0x3df4a4c8c8c4c93d,0xdfc93df252df4c73,0x71df40d2df1d1cd0,0xf0c16ae2df1a3dfd,0xf4f2b41b03dfbbd0,0xbb0b3df2b2b0e12b,0x48112b1e1ac1e1,0xb0e4bb1137fab0df,0xf41144bbbb442b2,0xf4d0f4d0f1e4d0fd,0x9411dbdb9492e4d0,0xf90e4c03df5b3df4,0xc43c3df4113df4c8,0x4ed92b2b1e49494d,0x3df4494497a3df1,0xf0e1447fe21df14d,0x4a3df42e10e4e21d,0x144c4dc3df1142e1,0x6bbc181ace03dfbb,0xb11bbec3df1bb1bb,0x1ac18115a3df1e12,0xfc3df923dfe63df1,0xf6b6b8a3df16a3df,0x12b160be2dfea3d,0x2b7e1bb12b0cf2b0,0x666b30f112b0e12b,0xdfca3df880f1df2b,0x3df0c2df1d3df0d3,0x3df2e2b30fbbbbf2,0x2e12e2b30f2b2bfa,0xdf1aa3df2b1aca1f,0xbf2b0e68ac8bb541,0x52f8073df86b6b87,0xb1e2bac2b12b12b8,0x2b2b12b2bacbbacb,0x2b2b12b1fa3df2b1,0x471fff2df0e12b3c,0x3dfcb3df682df98b,0x98cdcdc8c44d0f77,0xf8cd0f8c1e970f44,0x48c1e9d0f4470fd0,0xc44940e942e970f4,0x4dc563df44993f9d,0xd0f448b3dfed9dc4,0x44dc48c9dcdc44dc,0xe4dc9494ee2df4dc,0xc44cb3df873df490,0x95af1e9dcb0f13fd,0xf4c3dfdc663df449,0xf9282df1e9dc2d2d,0x3df99303df449b3d,0xdf440c3dfdc0e97c,0x48b4dc99fe2dfde2,0xf946b3df8b4063df,0x8b492e4dc8c4d31d,0xdf98b4763df4d8f9,0xc3dfdc44ab3df382,0x8c49449bc3df3e40,0xdc8c4ed4c4dc8c44,0x33df4c44cdcdc0e4,0xf4ccf2df457f4c47,0x3dfdc44bb3df482d,0x4b0f4ccc3df3e40c,0x52df1144d3df044c,0xe1413cf5110056f6,0xf4e1bb1851e10106,0xdf114b1833110f2d,0x511bb1e1bb16b2d0,0x71227122111f2df1,0xd3df12ec10b6b125,0xb43d3df09f98c6b2,0x3df752df8ba948c8,0xe10e48148811844d,0xdfa4ca9ebaa91144,0xcaa3e4ca4ca4cb53,0x4e4cb53dfebeb4c4,0xebeb0e4c0ea8b9aa,0xaa8b4c94c8b94c4c,0x4c8b0e4cebeb4c4c,0x6d3dfd43df1ec51e,0xbc2f2df4b4b5d3df,0xf1512bec4b1023df,0xb17d3df8d3df201d,0xe10d1633df8812b2,0xb135f2e17bf81bb0,0xec2b2b14d119b18b,0xf1ebb1bbbb0e2bec,0x2b12b2b12bbb123d,0xb4b2bbb7d3df112b,0xb116bbc1bc1ac2bb,0xbb8d3dfacbb1bb1b,0xfd3dfebaac16b4e1,0xbecdd3df21223df,0x10e0b15e43df1ec1,0x43dfc63dfbbcd3df,0xc1bb0e10d1253dff,0xf1ad3dfbb110b119,0x3df0b0b10b11bd3d,0xb0b053dfd63dfadd,0xb0b11a0e3dfa0e1b,0xe0bbb0b0b11a9c10,0xc5cecece1fec1ea0,0xd3dfafd3df70f0ee,0x1fececed3df0eecc,0x3df1aafd3dfebece,0xfa1a0e1eb153dfe6,0x1aa110e3df1aa23d,0xcae1f22a10b2df4e,0x9caa229c0e50b9ce,0x20b9ca0b9c1e0b9c,0x312b1bb504df20b2,0xf565ac04dfa73df5,0x6ecad04df6b5c73d,0xdf4c2df60b743df6,0xd1ace04df0b0bd73,0xdbbf04df5f73df14,0x14df54b083df117,0xdf323df1bbbb2b2d,0x83df41f2b44bb183,0x9f7b0df4c2e4caf2,0xf52dfd53df553df3,0xdfdaf383df70f4c4,0xf2d462dff53df653,0x883dfeb00f8de04d,0x3df4ceb9473df99a,0xa83df0e9a2e3df98,0xba90fa5c8d5ca8b9,0xa9a8baa9a4caa9ae,0x4e3df3e3df12da4c,0x4b550b0b0e2a26ba,0xdf99aa8b8b1e9aa2,0x9a8baa99aae9f4e3,0xcec1e1bb1220ea0e,0xb19c11bb1e151ec9,0x1211256f76b12516,0xb1e17d3e16b2110b,0x161160e181423dfb,0xf2ec10bff3df1188,0x14df7a3dfbcde3d,0x3dfe63df4b112b8d,0xdfec214dfd23df8a,0xe3df60b6ce3df1d2,0x3f2df4b4b3b2df2e,0x4b04f2df4b0b1d61,0xe5151511bb154e16,0x1e01e41e13e0de10,0xbb151133117e03e1,0xa3df110e515151e1,0x83df5514b3ac0bbc,0x20b21d2e0b1df0ff,0x5e0b1d11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:=[[w0,w1,w62,w2,w40,w4],[w0,w1,w62,w210,w12,w5,w4],[w0,w1,w62,w40,w4],[w0,w1,w32,w2,w73,w4],[w0,w1,w32,w2,w413,w4],[w0,w1,w32,w2,w416,w4],[w0,w1,w32,w2,w144,w4],[w0,w1,w42,w2,w307,w12,w4],[w0,w1,w42,w2,w309,w12,w4],[w0,w1,w42,w2,w116,w4],[w0,w1,w42,w2,w81,w4],[w0,w1,w399,w2,w12,w4],[w0,w1,w15,w2,w92,w118,w4],[w0,w1,w2,w108,w30,w4],[w0,w1,w2,w210,w12,w5,w4],[w0,w386,w9,w2,w3,w6,w5],[w0,w386,w9,w2,w3,w5,w4],[w0,w85,w9,w2,w12,w5,w4],[w0,w387,w9,w2,w3,w5,w4],[w0,w23,w26,w2,w6,w5],[w0,w23,w26,w2,w5,w4],[w0,w23,w2,w12,w6,w5],[w0,w23,w2,w12,w5,w4],[w0,w152,w2,w12,w40,w4],[w0,w9,w207,w2,w3,w6,w5],[w0,w9,w207,w2,w3,w5,w4],[w0,w9,w26,w2,w5,w4],[w0,w9,w8,w2,w163,w5,w4],[w0,w9,w8,w2,w39,w5,w4],[w0,w9,w8,w2,w262,w5,w4],[w0,w9,w8,w2,w30,w4],[w0,w9,w91,w2,w3,w4],[w0,w9,w32,w2,w3,w6,w4],[w0,w9,w32,w2,w3,w4],[w0,w9,w2,w12,w40,w4],[w0,w9,w2,w3,w213,w4],[w0,w9,w2,w3,w74,w4],[w0,w9,w2,w3,w87,w4],[w0,w8,w2,w108,w77,w5,w4],[w0,w8,w2,w77,w5,w4],[w0,w15,w2,w63,w118,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 636) (nx := stop_x_5) (decHints stop_P 593 [0x2e0bad3df1613c11,0x23df66bb1bf2f3df,0xb0b50b55351df11b,0x60b0b660f3df0b60,0xf4b0b0b0e160b60b,0xb1613c1bb1bb1f3d,0xb0b10b0b1bd3df0,0xfbb1f3dfbb0b10b1,0xe0bfe3df6e0b523d,0xb54b0e56b550e15,0xb54b0e56b3e5660b,0xb1e256b3e5660b0,0x1e256b552255220b,0xfda3df2255220b0b,0x23df0b64b2df62f0,0xb65b2df26251dfe,0x6393df6c2dfc63df,0xdf0bc23df60b0b0e,0xe60b550b560b133,0xdf0e0b0e60f3df0b,0xdf7c2dfd63dfa214,0x251df353df0b6493,0xe65560e0b66a1e6a,0xff0fec0e0b60b0b2,0xaa22f0f0bf0f593d,0xf220e0bf0f22a0b,0x1673df20b221e0bf,0xb1614b6d3dfea3df,0xa3df2b693df543f4,0xfac112b4d112b2bf,0xbbbacac414df314d,0x1e1554d6b2b0b4bb,0xca942f3df250114d,0x3dfa98b443f3dfa4,0x48c8c4c8c8c48c5f,0x93df4c0e44c8c8c4,0xdf490df862df4c47,0x46b2df372df4c490,0xc0e45f2df4c6f3df,0x44c8c8c0e48c4c44,0x472df4c962df4c4c,0x4c410f4cbf3df1e4,0xfaecec90fe1fe1f4,0xcaece1fecaecec90,0xf4eb3dfaaebaecae,0xc93df404dfa9fb3d,0xdc62df4c440c3df4,0xf4204df59f4c8d8,0xdf44c0e48d4c8d49,0xc3df70f9e04df1c3,0xfd92df94fcf04df2,0xf9114dfe90df4c3d,0xdf04df4804dff92d,0x8d997c3df9e93df8,0xb004df8d114df84f,0xf996f2df8d0e9fce,0xc2df4ca420dfeb00,0xf1e98c3df9f93df8,0xebaa201dfeb94f3d,0x4dfeb9311df8beb,0xebb04df9a04df997,0xb1e9a6e3dfa9c3df,0xfc8b8b0e9ac3df98,0xc04df0e98b8bebaa,0x90fa33dfcc3df40f,0xa104df8d90fa5c8d,0xd04df90f8da304df,0x4c991eaebaeba4ca,0x3eaeb1ea0e90ea9a,0x8baa0e9a8b2ea0e9,0xe9a8b0ea4c991ea,0xf8d0d3df1eaeb1ea,0x70f8d4a1f314dfa1,0x3dfa1f0a3dfa1f8d,0xde62df8da1fa1f1d,0xdfa1faca1f8d40f8,0xdf1ea1f8dac8d414,0xdf70f70fbba1fe92,0xdf61a3df189f1573,0xdf89fbb67db2f5d3,0x1df1e6112e6bb490,0xe67d66d3f1d0e630,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4)))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1065 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w82,w14,w7,w0,w1,w8,w6,w5],[w82,w14,w7,w0,w1,w2,w3,w4],[w82,w11,w7,w0,w1,w2,w3,w4],[w82,w25,w7,w0,w1,w3,w6,w5],[w82,w25,w7,w0,w1,w3,w5,w4],[w82,w18,w0,w1,w2,w3,w5],[w82,w7,w0,w1,w8,w6,w5],[w82,w7,w0,w1,w8,w5,w4],[w82,w7,w0,w1,w32,w3,w6,w5],[w51,w14,w7,w0,w1,w2,w3,w4],[w51,w11,w7,w0,w1,w8,w6,w5],[w51,w11,w7,w0,w1,w2,w3,w4],[w51,w11,w0,w1,w8,w2,w4],[w51,w33,w17,w0,w1,w2,w3],[w51,w36,w0,w1,w8,w2,w5,w4],[w51,w17,w0,w1,w8,w2,w5],[w51,w18,w0,w1,w2,w3,w5],[w51,w7,w0,w1,w8,w6,w5],[w51,w7,w0,w1,w8,w5,w4],[w51,w0,w1,w8,w2,w39,w5,w4],[w51,w0,w1,w8,w2,w30,w4],[w51,w0,w1,w32,w2,w3,w4],[w315,w0,w1,w2,w12,w4],[w125,w44,w0,w1,w2,w4],[w125,w0,w1,w2,w12,w4],[w126,w11,w7,w0,w1,w8,w6,w5],[w126,w11,w0,w1,w8,w2,w4],[w126,w7,w0,w1,w8,w6,w5],[w126,w0,w1,w8,w2,w4],[w14,w71,w7,w0,w1,w8,w6,w5],[w14,w71,w7,w0,w1,w2,w3,w4],[w14,w49,w7,w0,w1,w8,w6,w5],[w14,w49,w7,w0,w1,w2,w3,w4],[w14,w147,w7,w0,w1,w2,w3,w6],[w14,w36,w7,w0,w1,w8,w6,w5],[w14,w36,w7,w1,w8,w6,w5],[w14,w25,w7,w0,w1,w3,w6,w4],[w14,w25,w7,w0,w1,w3,w4],[w14,w17,w7,w1,w2,w3,w6,w4],[w14,w17,w7,w1,w2,w3,w4],[w14,w17,w0,w1,w2,w3,w4],[w14,w17,w1,w2,w3,w4],[w14,w18,w0,w1,w2,w3,w6],[w14,w18,w0,w1,w2,w3,w6,w4],[w14,w18,w0,w1,w2,w3,w4],[w14,w16,w7,w0,w1,w2,w3,w4],[w14,w16,w0,w1,w2,w3,w6,w4],[w14,w16,w0,w1,w2,w3,w4],[w14,w7,w10,w0,w1,w2,w3,w4],[w14,w7,w10,w1,w2,w3,w6,w4],[w14,w7,w10,w1,w2,w3,w4],[w14,w7,w0,w1,w8,w6,w59],[w14,w7,w0,w1,w8,w6,w4],[w14,w7,w0,w1,w8,w4],[w14,w7,w0,w1,w106,w3,w6,w5],[w14,w7,w0,w1,w32,w3,w6,w4],[w14,w7,w0,w1,w32,w3,w4],[w14,w7,w0,w1,w15,w3,w6,w4],[w14,w7,w0,w1,w15,w3,w4],[w14,w7,w0,w1,w143,w3,w6,w5],[w14,w7,w0,w1,w2,w73,w6,w5],[w14,w7,w0,w1,w2,w155,w6,w5],[w14,w7,w0,w1,w2,w12,w6,w4],[w14,w7,w0,w1,w2,w12,w4],[w14,w7,w0,w1,w2,w211,w6,w5],[w14,w7,w0,w1,w2,w3,w6,w94],[w14,w7,w1,w8,w39,w6,w5],[w14,w10,w0,w1,w2,w3,w4],[w14,w10,w1,w2,w3,w4],[w14,w0,w1,w32,w3,w4],[w14,w0,w1,w15,w3,w4],[w14,w0,w1,w2,w12,w4],[w88,w17,w0,w1,w2,w3,w4],[w88,w34,w0,w1,w2,w3,w6,w4],[w88,w34,w0,w1,w2,w3,w4],[w275,w141,w0,w1,w2,w3,w4],[w11,w71,w7,w0,w1,w8,w6,w5],[w11,w71,w7,w0,w1,w2,w3,w4],[w11,w49,w7,w0,w1,w2,w3,w4],[w11,w49,w0,w1,w8,w2,w4],[w11,w147,w7,w0,w1,w2,w3,w6],[w11,w44,w0,w1,w2,w4],[w11,w281,w0,w1,w2,w3,w4],[w11,w36,w7,w1,w8,w6,w5],[w11,w36,w0,w1,w8,w2,w4],[w11,w283,w0,w1,w2,w3,w4],[w11,w21,w0,w1,w8,w2,w4],[w11,w21,w0,w1,w2,w6,w4],[w11,w21,w0,w1,w2,w4],[w11,w149,w0,w2,w3,w4],[w11,w75,w0,w1,w15,w2,w3,w4],[w11,w25,w10,w1,w2,w3,w6,w4],[w11,w25,w10,w1,w2,w3,w4],[w11,w25,w0,w1,w2,w12,w4],[w11,w19,w10,w0,w1,w2,w3,w4],[w11,w19,w10,w1,w2,w3,w6,w4],[w11,w19,w10,w1,w2,w3,w4],[w11,w19,w0,w1,w2,w3,w6,w4],[w11,w19,w0,w1,w2,w3,w4],[w11,w17,w7,w1,w2,w3,w6,w4],[w11,w17,w7,w1,w2,w3,w4],[w11,w17,w34,w1,w2,w3,w6,w4],[w11,w17,w34,w1,w2,w3,w4],[w11,w17,w10,w1,w2,w3],[w11,w17,w10,w1,w2,w3,w6],[w11,w17,w10,w1,w2,w3,w4],[w11,w17,w0,w1,w8,w2,w4],[w11,w17,w0,w1,w15,w2,w3,w6],[w11,w17,w0,w1,w15,w2,w3,w4],[w11,w17,w0,w1,w2,w12,w4],[w11,w17,w1,w8,w2,w6,w4],[w11,w17,w1,w8,w2,w4],[w11,w17,w1,w15,w2,w3,w4],[w11,w17,w1,w2,w12,w4],[w11,w18,w0,w1,w2,w3,w6],[w11,w18,w0,w1,w2,w3,w6,w4],[w11,w18,w0,w1,w2,w3,w4],[w11,w16,w7,w0,w1,w2,w3,w4],[w11,w16,w10,w0,w1,w2,w3,w4],[w11,w16,w10,w1,w2,w3,w6,w4],[w11,w16,w10,w1,w2,w3,w4],[w11,w16,w0,w1,w15,w2,w3,w4],[w11,w16,w0,w1,w2,w3,w6,w4],[w11,w16,w0,w1,w2,w3,w4],[w11,w7,w10,w0,w1,w2,w3,w4],[w11,w7,w10,w1,w2,w3,w6,w4],[w11,w7,w10,w1,w2,w3,w4],[w11,w7,w0,w1,w8,w6,w59],[w11,w7,w0,w1,w8,w6,w4],[w11,w7,w0,w1,w8,w4],[w11,w7,w0,w1,w15,w3,w6,w4],[w11,w7,w0,w1,w15,w3,w4],[w11,w7,w0,w1,w143,w3,w6,w5],[w11,w7,w0,w1,w2,w73,w6,w5],[w11,w7,w0,w1,w2,w155,w6,w5],[w11,w7,w0,w1,w2,w12,w6,w4],[w11,w7,w0,w1,w2,w12,w4],[w11,w7,w0,w1,w2,w144,w6,w5],[w11,w7,w0,w1,w2,w3,w6,w94],[w11,w7,w1,w8,w39,w6,w5],[w11,w34,w0,w1,w2,w3,w6,w4],[w11,w34,w0,w1,w2,w3,w4],[w11,w225,w0,w1,w2,w3,w4],[w11,w10,w0,w1,w8,w2,w6,w4],[w11,w10,w0,w1,w8,w2,w4],[w11,w10,w0,w1,w15,w2,w3,w4],[w11,w10,w0,w1,w2,w12,w4],[w11,w10,w0,w9,w2,w3,w6,w4],[w11,w10,w0,w9,w2,w3,w4],[w11,w10,w1,w8,w2,w6,w4],[w11,w10,w1,w8,w2,w4],[w11,w10,w1,w32,w2,w3,w4],[w11,w10,w1,w15,w2,w3,w4],[w11,w10,w1,w2,w12,w4],[w11,w10,w1,w2,w3,w70],[w11,w10,w1,w2,w3,w65],[w11,w10,w9,w2,w3,w6,w4],[w11,w10,w9,w2,w3,w4],[w11,w141,w0,w1,w2,w3,w4],[w11,w141,w1,w2,w3,w4],[w11,w0,w69,w1,w2,w3,w6,w4],[w11,w0,w69,w1,w2,w3,w4],[w11,w0,w1,w26,w15,w2,w4],[w11,w0,w1,w26,w2,w4],[w11,w0,w1,w8,w153,w2,w4],[w11,w0,w1,w8,w154,w6,w5],[w11,w0,w1,w8,w2,w39,w4],[w11,w0,w1,w8,w2,w177,w4],[w11,w0,w1,w8,w2,w64,w4],[w11,w0,w1,w8,w2,w70,w4],[w11,w0,w1,w8,w2,w4,w65],[w11,w0,w1,w8,w2,w4,w230],[w11,w0,w1,w162,w2,w6,w5],[w11,w0,w1,w105,w2,w6,w5],[w11,w0,w1,w106,w2,w3,w4],[w11,w0,w1,w154,w2,w3,w4],[w11,w0,w1,w397,w15,w2,w3,w4],[w11,w0,w1,w32,w2,w12,w4],[w11,w0,w1,w15,w2,w12,w4],[w11,w0,w1,w143,w2,w3,w4],[w11,w0,w1,w96,w2,w3,w4],[w11,w0,w1,w96,w3,w4],[w11,w0,w1,w2,w73,w4],[w11,w0,w1,w2,w415,w4],[w11,w0,w1,w2,w144,w4],[w11,w0,w1,w2,w263,w4],[w11,w0,w206,w2,w3,w6,w5],[w11,w0,w9,w2,w3,w6,w4],[w11,w0,w9,w2,w3,w4],[w11,w374,w1,w2,w3,w4],[w316,w0,w1,w2,w3,w4],[w53,w10,w0,w9,w2,w3,w4],[w53,w0,w9,w2,w3,w4],[w321,w0,w1,w2,w3,w4],[w276,w0,w1,w96,w3,w4],[w276,w0,w1,w2,w3,w4],[w33,w149,w0,w2,w3,w4],[w33,w75,w0,w1,w15,w3,w4],[w33,w17,w10,w0,w1,w2,w3],[w33,w17,w10,w0,w1,w2,w3,w6],[w33,w17,w10,w0,w1,w2,w3,w4],[w33,w17,w0,w1,w15,w3,w4],[w33,w17,w0,w1,w2,w12,w4],[w33,w16,w0,w1,w15,w3,w4],[w33,w10,w0,w1,w15,w3,w4],[w33,w10,w0,w1,w2,w12,w4],[w33,w10,w0,w1,w2,w3,w65],[w33,w10,w0,w9,w2,w3,w6,w4],[w33,w10,w0,w9,w2,w3,w4],[w33,w0,w1,w26,w15,w4],[w33,w0,w1,w15,w12,w4],[w33,w0,w1,w143,w3,w4],[w33,w0,w1,w96,w3,w4],[w33,w0,w1,w2,w73,w4],[w33,w0,w1,w2,w144,w4],[w33,w0,w1,w2,w263,w4],[w33,w0,w9,w2,w3,w6,w4],[w33,w0,w9,w2,w3,w4],[w165,w7,w0,w1,w8,w6,w5],[w165,w0,w1,w8,w2,w4],[w325,w0,w1,w2,w12,w4],[w178,w7,w0,w1,w8,w6,w5],[w178,w7,w0,w1,w2,w3,w4],[w127,w7,w0,w1,w8,w6,w5],[w127,w7,w0,w1,w2,w3,w4],[w127,w0,w1,w8,w2,w4],[w127,w0,w1,w2,w3,w133],[w71,w25,w7,w0,w1,w3,w5,w4],[w71,w18,w0,w1,w2,w3,w5],[w71,w7,w0,w1,w8,w6,w5,w59],[w71,w7,w0,w1,w8,w79,w5],[w71,w7,w0,w1,w8,w5,w4],[w71,w7,w0,w1,w32,w3,w6,w5],[w49,w18,w0,w1,w2,w3,w5],[w49,w7,w0,w1,w8,w6,w5,w59],[w49,w7,w0,w1,w8,w79,w5],[w49,w7,w0,w1,w8,w5,w4],[w49,w0,w1,w32,w2,w3,w4],[w326,w0,w1,w8,w131,w6,w5],[w147,w25,w7,w0,w1,w3,w6,w5],[w147,w7,w0,w1,w8,w6,w5],[w147,w7,w0,w1,w8,w6,w5,w59],[w436,w7,w0,w1,w2,w12,w5,w4],[w329,w7,w0,w1,w2,w12,w5,w4],[w438,w0,w1,w2,w5,w4],[w439,w0,w1,w2,w5,w4],[w44,w17,w0,w1,w2,w6,w5],[w44,w17,w0,w1,w2,w5,w4],[w44,w10,w0,w1,w2,w6,w5],[w44,w10,w0,w1,w2,w5,w4],[w44,w0,w1,w26,w15,w5,w4],[w44,w0,w1,w15,w6,w5],[w44,w0,w1,w15,w5,w4],[w44,w0,w1,w2,w40,w4],[w232,w0,w1,w106,w6,w5],[w232,w0,w1,w2,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1065) (nx := stop_x_6) (decHints stop_P 8248 [0x8055a3f3d9b1b1b1,0xf9b802df1b1b152f,0x652f82822f55c02d,0xfb2df6bbb2df1b1b,0x6b1b1b12f8222f52,0xb24df16b1b1b01,0xe2852e080bb4df8,0xb05561df1e085445,0x9bdb0040401b1b01,0x800b0b0050e01100,0x1b050e03d3d4455,0x9b2b0040401b1b,0xb0b1e0215df503c1,0x2f440800552f0e50,0x545f0012f535fe,0x15dfd15df6b11b05,0xf31b1b2321322f0e,0x28757b02df9b802d,0x10119b2df1b143f8,0xb2df31b1b2321d3f,0x3f820e72eb2df6bb,0x2d551f51b1b50e1d,0x350d1557f2df2b51,0x4b11554b1d551153,0xe50b51155d3f0d5,0x271e070b23df70e0,0x10e04b700250272,0x2f104b500b112b2b,0x10e010b94df1016,0x150e102e10d5110e,0x10052e08080e0110,0xf1e040854450e281,0x401b101b0305f81d,0xe01100515df10040,0x100114110110010,0x40401b1b01b03010,0x103c100615df2b00,0x448043f50b0b1e01,0x4f0100d3f562f53f,0x153f14d12b010058,0x51f51b54b500b24f,0x33561552b2b512d5,0xf7d24f1166551e15,0xd51f51154bb2f584,0x2a2a21b7215e50b7,0x4b226b4b22523267,0xe27221e722f95df,0xe26d2e24b552270b,0xa1a3e20b224a5df6,0xd110b0e1f0f196f1,0xe2a10e0b11ea3e20,0x620b2e210e0b0d11,0x61e0b843df2e0b65,0x2e60b7e6c43df60b,0x1df8bf1e60b2e60b,0xb550b1e68bf9bf9a,0x1e60b60b550b1e60,0x262263e2b65df2e2,0x1e20e60b3e61ea3e,0xe23e61e20e60b3e6,0x4f84b182b19b1264,0x4b51f4b9b9b4b113,0x4b511fb334b84b2d,0x4b1bb4b51f4b2b4b,0xb4b2b4b0d14b2b2b,0x4b2b34f884b4b112,0x9b036b1e4b1d2b4b,0xe1001184db0c41db,0xb110c0e14b181db0,0x73f2b11db12b1e1d,0x2b4b2b4b9b2b2b11,0xe1cb2b4b2bcb4b1e,0x2b0e1bb1bb64b4b0,0xf12b2b173f2b0d11,0x2bac10e2b114b1a6,0xd10e4bac4b4bbb1e,0x302b4b4b0e2b14b0,0x3a3f3d9b1b105501,0x1b26f33df551e7f5,0x30e7f8535cf9b56f,0xa4f53d3cf1b10501,0xb56f31b232517571,0x43df55a4f824cf9,0x182b3136b44f2532,0x31313dbf7f0e834b,0x10c8c8c0c2b2b3db,0x4f13d3d0e180edb8,0x3d2b882b19f332b5,0xb3d3d0e2b54f2b88,0xdf8211332b2bf2f2,0x33233116b85e3e51,0x807f337af76b778b,0x11756b83f717f8b7,0x70e5898f8225521b,0x78112df55816b82e,0x1d77a08f8a1b8373,0x868f88223af84b4b,0xbf827f88e3f1d0df,0x20b72725721d0dfc,0x4b74b78337a7a72e,0x74b74b75787a7a27,0x253e24b80e2e4f27,0xb78757a7a75e273e,0x22ea55a2e4f24b74,0x59e254b4b57c4b1e,0x6f880e31e851e82e,0xe8561dfb5f88558c,0xd51e8fbf99f8d6f0,0x3e1dfb5f2330e289,0x99fbe1df837f75f8,0x235889d89d0e82e5,0x8278a8d12dfa3228,0x6f81b81d4b4b8822,0xf0e8dbfebf885582,0xfb8f0e8f4f99f865,0xdf553199f4af88a8,0x2afbce02df5283c4,0xf9c1b32c8f8807f5,0x247f1b82332a222d,0xb0f1df553532321b,0xa55adad881badad1,0xf322dfe12df3f1df,0x4b1d1b1afaaf6fc4,0x1b3c1dfd8f881d4b,0xbe6f1b3af1b07f55,0x1b93f1b1b0cf25f1,0x221b87531725f5af,0xf1b2af3bc6cf8253,0x9c1b7f4df357f817,0x812df3e1df225522,0x85f35331b551cf1b,0xd881b5d5d8f4df1b,0x12dfa530e231b5d5,0x4b4b1d1b17fab6fb,0xfdbfebf80e281b1d,0x8f912df212dfbf1d,0xf1b88d4f331b88f2,0xcf1b1b67f03f1b78,0x4b4b7e303f6af1b2,0xc0df54f85c1df833,0xd41f41f2e344f887,0x33118811852f8113,0x8847f8e7f83d4b4b,0x2e3d38fa5ffbf75f,0xfbc98f1cf3d8a4f8,0xbc6e3b4f3e3dbc46,0x13d80e9b89b8d7f8,0x18f8bc0e36c852f8,0xcfc8f84b9b9b89b8,0xf7cf8bcf4f852f80,0x8cf89b87c1df4c1d,0x3f867f57f8f2ff7f,0xbc3dbce8fbce3f84,0x8af95f3dbbfbcf8f,0xd521030506ff5f3d,0xe822f87d0df356f3,0xb2e3b5f8222c8220,0xdf86b86b3388b88,0x33a8b8a33822f87d,0xf1df84b4b6b3322,0x78b785f1e38b7822,0x66736b09f64f76b7,0xe33db5f37f225522,0x8680f80f780f7862,0xff12dfa3380f80f8,0x1d36f70e2893fa16,0x8f80e2893f1d4b4b,0x755748f512dfa8fb,0xdfabfd02df27f2cf,0xf333d4bf95f3ddf1,0x2252803054bf702d,0xd54b6b55802df3d5,0x3d52ca15df554cf3,0x255211b15df555cf,0x9f3e53d3dbe1df2,0x194f225dfc15dfcc,0xfafb1df022dfa556,0x25af1d4b4b1dcc83,0x55cc58f612df4af2,0xccf9fcccbf6af83f,0xcc702dfcccc95f3d,0xf3d52d15df559b9b,0x32250e15df55c02d,0x8811888c80c88a3f,0x3d81141df8816b6b,0x882b3d82b0af8e81,0x353e2888cf83d83d,0xcfa22eb2e20b7252,0x1b331b1ea422dfa9,0xb1b551b1ea271e4b,0x24b1be4f270e21e4,0x2dfaa7e21bce24b2,0x21e4b1b551b0eac1,0xb4b1e22ea55a2e4f,0x233e23be254b4b51,0xe73e21e71e31e75e,0xe23be21e71e21ea1,0x6f5593f1ea6e20b9,0xe22ea55a3e21e4b3,0xe23254b4b59af4b1,0xea6e20b22cc3e256,0x5a3e21e4bcc559b1,0x4b4b5cc4b1e22ea5,0x7271e237224b4e25,0x4b78767a7a72e20b,0x24b80e2778a72767,0x22df82255211731e,0x26816b80e758377a,0xb4b677a522df8a62,0x622df8822922df64,0xcf2d0df8722df877,0xdfd22df8c22df88a,0xb1b0e25523522d0,0x1eabcfae22dfa2e2,0xa1e260b0b61b661b,0x301e24b1b221b1ba,0x535b2df16b1b5006,0xb2f33df556032df5,0x32df853db2df6b11,0x6b131b2325177210,0x31e13511823cb2df,0xf1e15154e1550e15,0x11313350d0e18f2d,0x525152e151e13315,0xb0bccf25332043df,0x3e4b0e50b0b4b4b0,0xb64b5564bcc4b55,0xe4b0b4b0b4b0b4b,0xff1f4b0b554b0bcc,0x55ccf1f232df332d,0x55cc4b4b554b4bcc,0x4b0e54b54b554bcc,0x5a0df1e532523532,0xa5f1f51b0e55a0df,0x30d1554b0b512332,0x31311e5f1f2e5322,0x1811e0c2b662b131,0x1131e12b1337e1db,0x9f2b112b2b77f183,0x12b313132b14b112,0x12b1e12b2b112b18,0x2b133134b4b1e12b,0x9f2b10d1e1bb1151,0x16b112b1732df112,0x2727270e2371e22b,0x73e2727272270e27,0x10b0b11e21ea7337,0x21b4b1b727227727,0xb556684b1e10e24b,0xb2b1d2b2b4b0e2b4,0xd2b1d2b1d112b612,0xb2b1d11fb334b552,0x2b2b0e1d2bbaf1d2,0x2b5150d1d14b4b1d,0x14b55614b1e5612b,0x114b554b55664b0e,0x51154b554b5d32df,0x4b5e54b554ba32df,0x1f4b0e57b2b4b1d6,0xdddd55dd4b51f4b5,0xd2b1d2b7b4b5564b,0xb554b4b1d2b1d2b1,0x42df51fcc0d1dfb2,0xe32dfdd51f832df1,0x42dff32dfdddd55,0xdd55ddb32dfdcf55,0x5dd55dd551f5551f,0x176e272272e273e2,0x71e210b0b1a55a71,0xb5662df13e22e171,0xf1b36f7157e214b0,0x52116b15511bcc2d,0x1b7331771272df27,0x7a78b751e7116b77,0x2df1b2276b70b71b,0x1338b8b372df8b17,0x156b1072df11b1b1,0xb1a1bb4e16bcc155,0xe1bb1be2df222e19,0x276b1cc11072df50,0x182df27723e0f51b,0x72df1b772df862df,0x552472dfd72df1b8,0xb51b72721b482df2,0xa55c72dfd72df1b1,0x672dfa442df2d2df,0xf1b2271d0b0b1d1b,0x42df59f282dfe72d,0xf51b5672df762dff,0x2df1b1b572df472d,0xfc5fb72dfc5f1ba7,0x21b233229c1b23c5,0xf1b1b55321b2353,0x21b3352e0f1be0fe,0x2dfa642dfce2dfa2,0xdf722110b0b11b77,0x1b5972df452df382,0xb49f1b1b572df1b5,0x21b1172c5f082df1,0x7727282778182255,0x13178b57716b2e78,0xb0b0e1a8b8a1b73,0x82df188b8822eaf1,0x6ba82df8982df188,0x7781822552b5f772,0x78b52e780e727282,0x1a8b8aac2df77151,0x8b8822eaf10b0b0e,0xf8c82df18b82df18,0x27272120e76bd82d,0xe212727727e4f27,0xa6b0e17171717171,0x82df8ba8b292df8b,0x8a14b4b1472df886,0x4be82df11a4b18ba,0x113e270e21216b4b,0xea392dfa2211b212,0x2aa0e27727211550,0x2572211222c824b1,0x2df757a7a71e272e,0xfa492dfa4b70b7ac,0x72df55eaf1ea692d,0xf82dfa22a10b0b15,0x2192df21822faf4b,0x1880e155156b24b2,0xf810e33e12d1bb4e,0x83e1bb1bb1b1bc2d,0x82df117c511882df,0xdcf14b1511e82dff,0x1272574b10e51335,0x151eafcc2df31b33,0x25124b1faf5982df,0xf151a1a14e216b21,0x82df1a1a22e1dc2d,0x10e2192df23e151a,0x157e15515515214b,0x32df54e15150c155,0x4b84b1e51551551a,0x17c8557c4b14b818,0x7c52e1bb1bb14b51,0x82dff82dfb82df81,0xb7c55bb1bbbb11be,0x1569f10e4b51f55b,0x55e2521e5b32df1d,0x2fafc82df5eaf151,0xb5569f1522a5a55a,0x250e20b0e52514b0,0x20b22494df6e251e,0xe1d82df151a1a14e,0xb0b1a55a2192df21,0x214b0b569f11e210,0x251e855785724b2e,0x5552df880e381128,0x2df0e8381dfb5f85,0xf2332289d271e8f5,0x99fd92df8b92dfb5,0x89d0e85572827572,0xe2dfa3228235889d,0x1b810b0b17221a8d,0xdfc92df855652df8,0xdf1e8062df0e8a92,0x3c4df51b3199fe92,0x85972df8b1c2df52,0xc80df51b72f92df8,0xdf8a2df8afc2df53,0xf2a2df772df1ba62,0xdf2752aed2df682d,0x1b72721bba2dfb92,0x51a2df2a2df1b1b5,0xd2df3d2df3a2dfa5,0x2dfaae62df942dff,0x92df1d0b0b1d1b67,0x4a2dfa92dfc92df9,0xf052dfca2df9a2df,0x2df672df551b962d,0xdf1b1bdaf1beaf68,0xdffb0df0a2dffb0,0xdf93ffc0df1b32fb,0xa2df0e5849f1aaf2,0xabf2df9c1b3225f5,0x3532321b21b82332,0x55ad1badad1b1b55,0xcf2dfee2df7a2dfa,0x72dfaaf62dfa42df,0xaa2df8810b0b11b7,0xdf1beaf1b55752df,0x225f6a2df1b1b262,0xdf8253221b775317,0xdf1e7972df38b2c2,0x5229c1b7f4df2da2,0xf1b8c2dfb92df225,0x331b572721b2ea2d,0x5d5d8f4df1b771b5,0x530e231b5d5d771b,0x1d77ac42df4d2dfa,0x2df80e281b1d0b0b,0xc2df2b2dfa92dfc9,0xb62df152df9c2df3,0x2df1b77872df331b,0x1b1bfa2df03f1b36,0xf1b2df03f1b0b2df,0xf8334b4bae303f03,0xe387c0df77f8852d,0x1d3f82e11e3ccf81,0x881032df80e1334e,0xe1e01df1e1952df1,0xbb6b2df1e1ea2df1,0xdf8bb8e3d32df3e1,0x3f34ff05df818ab0,0x8bb0e36c8d3f1e17,0xf14b6bfb818b42df,0xc2df1bb812f8f92d,0xf17c2df0e1cafbb4,0x3f1fa2dfda2df129,0xfbb1bbbb1882df1d,0xb2df1562dfbb7b2d,0x2e32dfbaf18b2df4,0x322321b5f2552667,0x680f80f780f7760e,0x7d42dffe2df3380f,0xc2df82280b0b10e2,0xf0b2df1551b52df5,0xdfe52df0c2df982d,0xf3314bf4b2df13b2,0x1322305024bfab2d,0x54b6b055005bb2df,0x5df055005cb2df11,0xdf52db2df1152ca1,0xfd92df2255211b15,0xb9b2e52fb29b21f0,0xf325dfc15dfcc6b6,0x42df0f2dfa556196,0x26a2df10b0b0e1ae,0x5139f6c2dfe92df2,0xdfcca82df1b2df15,0xdf1cc4b2df1cc462,0xb0550026b6bccab2,0x5df552eb2df11526,0x6685b2df532250e1,0x81db181e180c80c8,0x181e10c1881885e1,0x772117c2df81330e,0x72821b5f82332211,0xe273716b2e782e72,0x10b0b0e1a8b8a350,0xc2df15718b78221b,0xdf18bc2df188b87a,0x232626bdc2df8cc2,0x55610b0b1b1b5563,0xf20fdf2df20ff0fa,0x2710b0b12332aa20,0x1b2c1b1b2c0e1b72,0x12def2df11312c2c,0x4b554b5ea2df1133,0x6fc65df5535352e1,0x2d556d6d8111b1ba,0xfff2df1f2df0d2df,0x2b12d2dc62df352d,0x2dffc111b331b12b,0x9d2df1dfcd52df6d,0xdf1bda2df1d732df,0x87f511b1b51b5fa2,0x4b4be82dff82df15,0xf27232f32dfec2df,0x31331ba003dfcc0d,0xf250b2df7571b49f,0x52552e24bec2dffa,0xa226d2e20bd65df2,0xdf1ea103dfa1d2df,0x10b0b1082df556a2,0x72df551b2df1ea21,0xdf211e24b0b0b4b0,0xa24b4bec2df2a192,0xfa8ba95caaebeb9,0xebeba392dfaa20f2,0xc75df9cffceb2e9a,0xea00f00f8b8b0eeb,0xc5c182df998a2df2,0xa04f04f8b8b5cfcf,0xc5c172df992b2dfa,0x8ba6e2dfa8b5cfcf,0xc0d2df292df492df,0x55335c5c1d2df5c5,0x1f0e2df4b14b554b,0xb4b554b114b554b5,0x31b4b5e54b554b50,0x1d4bfc4b51f4b355,0x4b1b1b551b4b1d4b,0xdffcbd2df4b587f5,0xffc252df1e2df5d2,0x1daaf8d2df1dd62d,0xe82dff82df1b551b,0x51b1dfcad2dffc7c,0x1d0e4b51f55fc1b5,0x21e5042df1d550bf,0x70e2727272722372,0xa2e2df73e27270e2,0xb7227aa72771b57,0x5ae24b4b1b1e24b7,0xdf57551ba3e2df22,0xe2aa5a55a2fafa72,0x2554b0b550bf4b50,0xfe24b50e20b0e5,0xdfaa6e20b22385df,0x2df550a2df0ea4e2,0x192df24b0b0b4bb7,0x1e2a2a0b0baa55a2,0x4b2e254b0b50bf4b,0xa4e275e272e270e2,0x881a2df0ea5e2dfa,0x5ea72e21e4bc72df,0xe21e4bbd2df4b1e2,0xea6e2dfaa05fe272,0xb1d72df552a2df0,0xb1a55a2892df210b,0x4b0b587f13e210b0,0x85df0ea3e24b4e21,0xca482dfba2df5ea4,0xafc20faa392dfa95,0xfcaa20f9a5c0e2df,0xa99a5c5c3ea5ca5c,0xdfa9c12dfafca04f,0xaa5cafca585df2e2,0xf0ea5e2dfaa6e2df,0xe72df99ca2df4a2d,0x492df5cfcfc5c59f,0x9dd2df692df292df,0x4f5cfcfc5c542df9,0x91e2df5c842dfaa0,0xc5c9aa3e2df95cfc,0xe25cfc5caa4e2df5,0xdfa2e20b1b252352,0x331b1ea203dfa7e2,0x1b1ea1e210b0b11b,0xb1e24b0b0b4b1b55,0xfaa5e21b01fe24b1,0xb4b1b551b0ea8e2d,0xb0baa55a3e24b0b0,0x254b0b51b4b1e2a0,0x277233211b2113ae,0x7116b771b3732321,0xe78b7732321b20e,0x21ba8b8ba77111b5,0x11e1b0e10b0b11b2,0xf295df556b1be2df,0x4b662f2df5516155,0x1515a2df66559af5,0xf1f303df0e53b2df,0x4b54bf1f5f1f55bb,0x4b8e5dd5ecf4b54b,0xd4b0d1d1bb4b51f,0xb50e1cccc55cc4b1,0xb2dfcc2e1bb1bb64,0x510bfec2df1cc514,0xbb10dbb0dbb169f1,0xd0e4b51f55bbcc55,0x81d8bb881e5dd0d1,0x11e80e12b2b4b14b,0xd81d8813130e81d1,0x3fb2b1d1e4b1d882,0xe140c841585114b3,0x3110c1e100150051,0x2df51552e1511531,0x10e82b180e18114f,0x7c2df82e1bb0e14d,0x1bb112d19d2df1e1,0x31313fb1fb2b0e18,0x1554b8551516f2df,0xb554b5513135850e,0x33530e54b15150b4,0x3e17c18550e15351,0x1552e151bb112d15,0x553513313134f2df,0x8664b14b8184b84b,0xb11353880d54b3e1,0x84b4bbd2df4b87c4,0x4b814b14b4b84b4b,0x1550e151134b384b,0x1e187f50e1614b1e,0x62df1bb112d12d7c,0x5fcf1e10d1151516,0xb5515313135f2df1,0xf664b51e161554b2,0x2df59e2df0e58b2d,0xf552d792df5151ae,0xe5dd52b515150b51,0xb44b51f455113530,0xf0e1001500511db4,0x7f2df2e511559b2d,0x4360dfdd0df410e5,0xe152e100150051e1,0x1215118f2df51150,0x1132321e15513232,0xb0e10d1151155115,0x7252775151322314,0x2323710b2e750e72,0x50e18b58b55a7511,0x154f2df15322310b,0xb2f2df1b2e2721e5,0xe250e252a2a2524,0xb6b1fb151e24b24b,0xe210b0b1221ea226,0x2663e25224b4bcc1,0x1516a2df0e20b51e,0x22a5a55a225ab2df,0xe52514b0b55cc15,0x3e25224b50e24b0b,0x3531b0e20b51e235,0x22a5a55a225bb2df,0xe51e214b0b550d15,0x73e2773e272e20b0,0xa22171713130e20e,0xb550d1522a55aa55,0x555f2df151e214b0,0x72276e275e214b0b,0x3e22e171717176e2,0xdf11e210b0b1a55a,0xb0e57e214b0b53f2,0xf2c552c4b2c4b2c4,0x64b51e11e0b1c95d,0x2e151cb2df1bb1bb,0x20f55bb2c1512c2c,0x50d12c552c10b0b1,0x15fb11e51360df0b,0xb22cc6e2522fb0b,0xe22e151cc1a1a6e2,0xc11e210b0b1a55a3,0xdf6e259e214b0b5c,0xdf1a1a6e20b22f95,0x1a55a3e22e151eb2,0x4b0b50d11e210b0b,0x76e272276e279e21,0xa55a3e22e1717171,0xb0b50d11e210b0b1,0x79f45b20f997e214,0x6446641f41f69449,0xc2e9cd94c4c0e9cd,0xba9a99df2df920f8,0xeaeb0eaeb9b5dfae,0xa272df8c2dfaaeb5,0xb20faa8b0ea20f8b,0xaa20f9a5cef2dfa8,0xeba0e92ea8ca5cfc,0xba9422dfafc8ba8b,0x8bebaeb8baab5df8,0xb04f04f00f0eaeba,0x999c2df2c2df0ea8,0xc8bfc8b5c372df8b,0xf2df692df8baa5c5,0x5cfcfc5c742df999,0xc9ff2df5c8baa04f,0xdf5c9aa003df95cf,0x76e27225cfcaa103,0x3e22e171717175e2,0x7c11e210b0b1a55a,0x2276e23ce214b0b5,0xe22e171717176e27,0x11e611e216611e61,0xeeb0e9a0eeba7e2,0xdfeb99d55dfc55df,0x3df2ea00f0eebb75,0x3df1eeb113df9941,0x3dfaa0eeb313df21,0xdfaaa13dfe03df51,0xb813dfc03dfeb213,0xbebaebeb913dfebe,0x9eba0e9e55dfebae,0xebaebeba8b5dfeba,0xfebeb00f0eaebaeb,0x13df613df0ea420d,0xeeb013dff03df997,0xf99b13df313dfaa2,0xfd03dfaa3eebb03d,0xebeb9c13dfeb201d,0xe13dfeb9aad13df9,0x201e212e2ebebaa,0x11e01e13e00e2122,0x2e202fe01e17e01e,0x3e00e25220201e25,0x7e070b74b1e07474,0x1e232e204fe01e4,0x74743e00e252202,0xe01e47e070b74b1e,0xe252202056e204f,0x5e01e41e047743e0,0x2353206fe070b74b,0xdf570536f32822df,0x423df1e40050121,0x441b0523df60b0b6,0x4f7211776e0423df,0x6b72e06b80e72e,0x2188788b78b823df,0x3df0011212252e01,0x226b2bf81bf00492,0xe40020252055e235,0x4401bf60b0b61e01,0x2552204b6e01bf00,0x1e01e41e0250255e,0xb004402bf60b0b6,0xf323204b4e02bf0b,0x40050fc0df550593,0xdf1e4333df4e23df,0xc23df60b0b60423,0xf040423df0e0447c,0x55e23e0d23dff01d,0xf4f23df400202520,0x60b0b61e01e4433d,0x2e041bf2e04401bf,0x251e2553e20e04b,0x33df4033df41e025,0x2bf60b0b61e01e45,0x42bf0e00b0b00440,0xe02502721204b2e0,0x3df0a23df4133df1,0xeba9a0e04b4e07b2,0x9a9ebeba44a44a49,0x9eb9ac12df9cfa0e,0x5c94492e49ebeb1e,0x923df823df5cfcfc,0x3df44133df994a7f,0x33df5c9f23df9982,0x61e41e59af55c5c0,0x452e052e0663f0e5,0xf06123df233df61e,0xe4633df445e0d23d,0xdd0223df004b6e00,0xe22e01e252e20e0,0xb61e01e422e00e25,0x4bbe01e45e060b0,0xe250e22e01e252e2,0xb0b4b1e01e41e00,0x2e204fe01e47e04b,0xe2522023e01e25,0x70b74b1e074743e,0x1e52c504fe01e47e,0x1e43e03e60501e4,0x4fe01e45e01e61e,0xe26220201e252e2,0x45e01e61e01e43e0,0x201e252e204fe01e,0xe074743e00e26220,0x4fe01e45e076761,0x4a44eb4aa94a9a9a,0xfa44aa44a4494a0e,0x2dfa1e4a44a8e4a7,0x9a2e9a9eba99a942,0xfa7f9a44eba9eba9,0xfcfc5c99449944a7,0x5c9449923df4495c,0x323df44a7f5cfcfc,0x90e4433df4499499,0x6635cfc44533df5c,0x311340c84381e133,0x10c1880e180e1001,0x3df80e10c80e181e,0x4b84b381134b1183,0xb8fb4b12b4b2b818,0xb1bb64b4b0e1fb84,0xf12b81833df82e1b,0x2b12b2b114b1933d,0xe4b51f4b4bbb2b88,0x84b4b0e2b14b0d10,0x6e20b220b6e252e2,0x2e1f0f1b33df1a1a,0x11e210b0b11ea3e2,0x15320b2e210e0b0d,0xb5148c543113350e,0xb0b1e030503351d,0x3d8c33df80e58558,0x205d33df50553d58,0x6b5003550e352523,0x80b0b7d081e41e0,0xf3d040e080e0441e,0x4311336633e0d33d,0x1e03050332e140c5,0x33df505e10c15811,0x3770e372723201e,0xb0b1011e41e06b70,0x40e010e0471e010,0x43511353e0e33df1,0x14149e012b0e511e,0x14417e0e33df02e,0x2e2006e28e00b6e,0x41e22e1002e1220,0x20510111e21e140,0x3b24df16b661e202,0x51668051e0802800,0x1bd2f9b1b1e08544,0x531e066010100e5,0xc84455010b0b440e,0x40406601050e03,0x15df5003c1009b2b,0xe50b0b0033e03002,0x53c3c4408005e7f0,0x1b010053c00032df,0x3e15dfa15df6b31,0x51e080e080f33df,0x40854452128110e,0x1030d2f715df1b1e,0x133e061010e0105,0x11415500e1440e,0x101061010305001,0x11003c100915df10,0xa4f5110033e0300,0x1001101001e1418,0x353171713a58b522,0x95df6b556b4b0e53,0x770b22751e73223c,0xe10c58c513311e56,0xdfdd0df003553153,0x6315001150e1dd0,0x4040660033001030,0xb0b003050e010db0,0x2fd2f44544f55800,0x80511b350ccf500d,0xb0b60b94f516144f,0x10b96f51010063c4,0x1e41e6197f14b0b,0xe51e01e43e03e606,0x606ce01e45e054b1,0xe43e03e60601e41e,0x1e45e054b1e51e01,0xe0110b10b6106ee0,0x116611016e041410,0xb1050e10e0100415,0xe00b5010b0b60b60,0xe50e64b51e01e41,0xb54b5500440543df,0xb60b014e0543df4,0x4943df40e010b0b6,0x6504b6e01e4e43df,0xb5004554b2e04411,0x1e00b500e0b60b60,0x1e4f43df4a43df4,0x543df5664b60e51e,0xf0e04b54b5500440,0x4460b052e04543d,0x60e063f50e62e060,0x43df6243dfd43df6,0x4053df6444b51006,0x55664b566064002e,0xe01100660343df06,0x2e012e01e41e6060,0x45e01e55e01e42e6,0x1e460b60b06be01e,0x462e060b565562e0,0xe45e054b1e51e01e,0xb2e60b1e606be01,0xf8bf1e60b3e653e6,0xb1e68bf443dfb43d,0xe60b552e0b743df0,0x3df0b660b552e0b1,0x1e41e14e60b3e6c4,0xe01e11e612e012e0,0x6019e01e45e01e17,0xe43e03e60601e41e,0x5e05360df1e51e01,0x6ee01e4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w217,w10,w0,w1,w8,w2,w5,w4],[w36,w7,w0,w1,w8,w6,w5,w59],[w36,w7,w0,w1,w8,w5,w4],[w36,w7,w0,w1,w209,w6,w5],[w36,w7,w1,w8,w6,w5,w59],[w36,w7,w1,w8,w5,w4],[w36,w7,w1,w209,w6,w5],[w36,w7,w1,w39,w6,w5],[w36,w10,w0,w1,w8,w2,w5,w4],[w111,w0,w1,w26,w15,w2,w5,w4],[w283,w0,w1,w32,w2,w3,w4],[w21,w17,w0,w1,w8,w2,w5,w4],[w21,w17,w0,w1,w2,w6,w5],[w21,w17,w0,w1,w2,w5,w4],[w21,w200,w0,w1,w2,w6,w5],[w21,w200,w0,w1,w2,w5,w4],[w21,w7,w0,w1,w8,w5,w4],[w21,w7,w0,w1,w6,w5],[w21,w7,w0,w1,w6,w5,w4],[w21,w7,w0,w1,w5,w4],[w21,w10,w0,w1,w8,w2,w5,w4],[w21,w10,w0,w1,w2,w6,w5],[w21,w10,w0,w1,w2,w5,w4],[w21,w0,w226,w1,w2,w6,w5],[w21,w0,w226,w1,w2,w5,w4],[w21,w0,w1,w26,w15,w2,w5],[w21,w0,w1,w2,w30,w4],[w233,w0,w1,w2,w6,w5],[w233,w0,w1,w2,w5,w4],[w41,w10,w0,w9,w2,w3,w6,w5],[w41,w10,w0,w9,w2,w3,w5,w4],[w41,w0,w9,w2,w3,w6,w5],[w41,w0,w9,w2,w3,w6,w5,w4],[w41,w0,w9,w2,w3,w5,w4],[w101,w10,w0,w9,w2,w3,w6,w5],[w101,w10,w0,w9,w2,w3,w5,w4],[w101,w0,w9,w2,w3,w6,w5],[w101,w0,w9,w2,w3,w5,w4],[w197,w7,w0,w2,w3,w6,w5],[w197,w7,w0,w2,w3,w5,w4],[w149,w7,w0,w2,w3,w5,w4],[w149,w0,w8,w2,w6,w5],[w149,w0,w8,w2,w5,w4],[w75,w19,w0,w1,w2,w3,w6,w5],[w75,w19,w0,w1,w2,w3,w5,w4],[w75,w16,w0,w1,w2,w3,w6,w5],[w75,w16,w0,w1,w2,w3,w5,w4],[w75,w7,w0,w1,w15,w3,w6,w5],[w75,w7,w0,w1,w15,w3,w5,w4],[w75,w34,w0,w1,w15,w3,w6,w5],[w75,w34,w0,w1,w15,w3,w5,w4],[w75,w0,w69,w1,w15,w2,w3,w5],[w75,w0,w1,w26,w2,w5,w4],[w75,w0,w1,w15,w2,w3,w229,w4],[w75,w0,w1,w2,w12,w5,w4],[w25,w17,w1,w2,w12,w5,w4],[w25,w16,w7,w0,w1,w3,w6,w5],[w25,w16,w7,w0,w1,w3,w5,w4],[w25,w7,w10,w1,w3,w6,w5],[w25,w7,w10,w1,w3,w6,w5,w4],[w25,w7,w10,w1,w3,w5,w4],[w25,w7,w0,w1,w12,w5,w4],[w25,w7,w0,w1,w3,w6,w5,w94],[w25,w10,w0,w1,w2,w12,w5,w4],[w25,w10,w0,w9,w2,w3,w6,w5],[w25,w10,w0,w9,w2,w3,w5,w4],[w25,w10,w1,w2,w12,w6,w5],[w25,w10,w1,w2,w12,w5,w4],[w25,w10,w1,w2,w3,w6,w74,w4],[w25,w10,w1,w2,w3,w74,w4],[w25,w10,w9,w2,w3,w6,w5],[w25,w10,w9,w2,w3,w6,w5,w4],[w25,w10,w9,w2,w3,w5,w4],[w25,w0,w69,w1,w2,w12,w5,w4],[w25,w0,w1,w2,w412,w5,w4],[w25,w0,w1,w2,w73,w5,w4],[w25,w0,w1,w2,w12,w74,w4],[w25,w0,w1,w2,w12,w40,w4],[w25,w0,w1,w2,w416,w5,w4],[w25,w0,w1,w2,w144,w5,w4],[w25,w0,w9,w2,w3,w6,w5],[w25,w0,w9,w2,w3,w6,w5,w4],[w25,w0,w9,w2,w3,w5,w4],[w25,w9,w2,w3,w6,w5],[w25,w9,w2,w3,w6,w5,w4],[w25,w9,w2,w3,w5,w4],[w19,w17,w10,w0,w1,w2,w3,w5],[w19,w17,w0,w1,w2,w3,w6,w5],[w19,w17,w0,w1,w2,w3,w5,w4],[w19,w16,w7,w0,w1,w3,w6,w5],[w19,w16,w7,w0,w1,w3,w5,w4],[w19,w16,w10,w0,w1,w3,w6,w5],[w19,w16,w10,w0,w1,w3,w5,w4],[w19,w16,w0,w1,w15,w3,w6,w5],[w19,w16,w0,w1,w15,w3,w5,w4],[w19,w16,w0,w1,w3,w6,w5],[w19,w16,w0,w1,w3,w6,w5,w4],[w19,w16,w0,w1,w3,w5,w4],[w19,w7,w10,w0,w1,w3,w6,w5],[w19,w7,w10,w0,w1,w3,w5,w4],[w19,w7,w10,w1,w3,w6,w5],[w19,w7,w10,w1,w3,w6,w5,w4],[w19,w7,w10,w1,w3,w5,w4],[w19,w7,w0,w1,w3,w6,w5],[w19,w7,w0,w1,w3,w6,w5,w4],[w19,w7,w0,w1,w3,w5,w4],[w19,w10,w0,w1,w15,w3,w6,w5],[w19,w10,w0,w1,w15,w3,w5,w4],[w19,w10,w0,w1,w2,w12,w6,w5],[w19,w10,w0,w1,w2,w12,w5,w4],[w19,w10,w0,w1,w2,w3,w64,w5],[w19,w10,w0,w1,w2,w3,w5,w65],[w19,w10,w0,w1,w2,w3,w87,w4],[w19,w10,w0,w9,w2,w3,w6,w5],[w19,w10,w0,w9,w2,w3,w5,w4],[w19,w0,w1,w15,w3,w6,w5],[w19,w0,w1,w15,w3,w5,w4],[w19,w0,w1,w2,w12,w6,w5],[w19,w0,w1,w2,w12,w5,w4],[w19,w0,w1,w2,w3,w87,w4],[w19,w0,w9,w2,w3,w6,w5],[w19,w0,w9,w2,w3,w6,w5,w4],[w19,w0,w9,w2,w3,w5,w4],[w169,w10,w0,w1,w2,w3,w5],[w287,w0,w1,w8,w2,w30,w4],[w479,w0,w1,w2,w12,w40,w4],[w17,w480,w1,w2,w3,w4],[w17,w16,w7,w1,w2,w3,w6,w5],[w17,w16,w7,w1,w2,w3,w5,w4],[w17,w16,w10,w0,w1,w2,w3,w5],[w17,w16,w0,w1,w2,w3,w6,w5],[w17,w16,w0,w1,w2,w3,w5,w4],[w17,w7,w10,w1,w2,w3,w6,w5],[w17,w7,w10,w1,w2,w3,w5],[w17,w7,w10,w1,w2,w3,w5,w4],[w17,w7,w0,w1,w8,w5,w4],[w17,w7,w0,w1,w15,w3,w6,w5],[w17,w7,w0,w1,w15,w3,w5,w4],[w17,w7,w0,w1,w2,w12,w5,w4],[w17,w7,w1,w8,w6,w5],[w17,w7,w1,w8,w6,w5,w4],[w17,w7,w1,w8,w5,w4],[w17,w7,w1,w15,w3,w6,w5],[w17,w7,w1,w15,w3,w5,w4],[w17,w7,w1,w2,w12,w6,w5],[w17,w7,w1,w2,w12,w5,w4],[w17,w7,w1,w2,w3,w70,w4],[w17,w34,w0,w1,w8,w5,w4],[w17,w34,w0,w1,w15,w3,w6,w5],[w17,w34,w0,w1,w15,w3,w5,w4],[w17,w34,w0,w1,w2,w12,w5,w4],[w17,w10,w0,w1,w8,w2,w5],[w17,w10,w0,w1,w8,w2,w5,w4],[w17,w10,w0,w1,w15,w2,w3,w5],[w17,w10,w0,w1,w2,w12,w5],[w17,w10,w0,w9,w2,w3,w6,w5],[w17,w10,w0,w9,w2,w3,w5],[w17,w10,w0,w9,w2,w3,w5,w4],[w17,w0,w1,w26,w2,w5,w4],[w17,w0,w1,w8,w2,w70,w4],[w17,w0,w1,w8,w2,w30,w4],[w17,w0,w1,w15,w2,w3,w70,w4],[w17,w0,w1,w2,w12,w70,w4],[w17,w0,w1,w2,w12,w40,w4],[w17,w0,w9,w2,w3,w6,w5],[w17,w0,w9,w2,w3,w5,w4],[w17,w1,w32,w2,w3,w6,w4],[w17,w1,w32,w2,w3,w4],[w17,w1,w2,w3,w74,w4],[w288,w0,w1,w8,w2,w5,w4],[w68,w10,w0,w1,w2,w3,w5],[w68,w0,w1,w2,w3,w5],[w290,w7,w0,w1,w8,w6,w5],[w290,w7,w0,w1,w8,w6,w5,w30],[w18,w16,w10,w0,w1,w2,w3,w5],[w18,w16,w0,w1,w15,w2,w3,w5],[w18,w16,w0,w1,w2,w3,w6,w5],[w18,w16,w0,w1,w2,w3,w5],[w18,w16,w0,w1,w2,w3,w5,w4],[w18,w7,w10,w1,w2,w3,w6,w5],[w18,w7,w10,w1,w2,w3,w5],[w18,w7,w10,w1,w2,w3,w5,w4],[w18,w7,w0,w1,w8,w6,w5],[w18,w7,w0,w1,w8,w6,w5,w4],[w18,w7,w0,w1,w8,w5,w4],[w18,w7,w0,w1,w15,w3,w6,w5],[w18,w7,w0,w1,w15,w3,w5],[w18,w7,w0,w1,w15,w3,w5,w4],[w18,w7,w0,w1,w2,w12,w6,w5],[w18,w7,w0,w1,w2,w12,w5,w4],[w18,w10,w0,w1,w2,w3,w6,w5],[w18,w10,w0,w1,w2,w3,w5],[w18,w10,w0,w1,w2,w3,w5,w4],[w18,w0,w1,w2,w12,w6,w5],[w18,w0,w1,w2,w12,w5,w4],[w18,w0,w1,w2,w3,w99,w4],[w200,w0,w1,w8,w2,w5,w4],[w16,w7,w0,w1,w8,w6,w5],[w16,w7,w0,w1,w8,w6,w5,w4],[w16,w7,w0,w1,w8,w5,w4],[w16,w7,w0,w1,w15,w3,w6,w5],[w16,w7,w0,w1,w15,w3,w5,w4],[w16,w7,w0,w1,w2,w12,w6,w5],[w16,w7,w0,w1,w2,w12,w5,w4],[w16,w7,w0,w23,w2,w3,w6,w5],[w16,w7,w0,w23,w2,w3,w5,w4],[w16,w34,w0,w1,w2,w3,w6,w5],[w16,w34,w0,w1,w2,w3,w5,w4],[w16,w10,w0,w1,w2,w12,w6,w5],[w16,w10,w0,w1,w2,w12,w5,w4],[w16,w10,w0,w1,w2,w3,w64,w5],[w16,w10,w0,w1,w2,w3,w5,w65],[w16,w10,w0,w23,w2,w3,w6,w5],[w16,w10,w0,w23,w2,w3,w5,w4],[w16,w10,w0,w9,w2,w3,w6,w5],[w16,w10,w0,w9,w2,w3,w5,w4],[w16,w0,w1,w26,w2,w6,w5],[w16,w0,w1,w26,w2,w5,w4],[w16,w0,w1,w2,w12,w6,w5],[w16,w0,w1,w2,w12,w5,w4],[w16,w0,w1,w2,w3,w79,w5],[w16,w0,w1,w2,w3,w5,w80],[w16,w0,w23,w15,w2,w3,w6,w5],[w16,w0,w23,w15,w2,w3,w5,w4],[w16,w0,w23,w2,w3,w6,w5],[w16,w0,w23,w2,w3,w6,w5,w4],[w16,w0,w23,w2,w3,w5,w4],[w16,w0,w9,w2,w3,w6,w5],[w16,w0,w9,w2,w3,w6,w5,w4],[w16,w0,w9,w2,w3,w5,w4],[w7,w10,w0,w1,w8,w6,w5],[w7,w10,w0,w1,w8,w6,w5,w4],[w7,w10,w0,w1,w8,w5,w4],[w7,w10,w0,w1,w15,w3,w6,w5],[w7,w10,w0,w1,w15,w3,w5,w4],[w7,w10,w0,w1,w2,w12,w6,w5],[w7,w10,w0,w1,w2,w12,w5,w4],[w7,w10,w0,w9,w2,w3,w6,w5],[w7,w10,w0,w9,w2,w3,w5,w4],[w7,w10,w1,w8,w6,w5],[w7,w10,w1,w8,w6,w5,w4],[w7,w10,w1,w8,w5,w4],[w7,w10,w1,w15,w3,w6,w5],[w7,w10,w1,w15,w3,w5,w4],[w7,w10,w1,w2,w12,w6,w5],[w7,w10,w1,w2,w12,w5,w4],[w7,w10,w1,w2,w3,w79,w5],[w7,w10,w1,w2,w3,w5,w80],[w7,w10,w9,w2,w3,w6,w5],[w7,w10,w9,w2,w3,w6,w5,w4],[w7,w10,w9,w2,w3,w5,w4],[w7,w0,w69,w1,w3,w6,w5],[w7,w0,w69,w1,w3,w6,w5,w4],[w7,w0,w69,w1,w3,w5,w4],[w7,w0,w1,w26,w15,w6,w5],[w7,w0,w1,w26,w15,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1065) (nx := stop_x_6) (decHints stop_P 7041 [0x53df1154275df7d1,0xf553df12b4d2bac6,0x7f2b0e8103634baa,0xe10010b6b116167,0x73f2b11331e12b14,0x2b112b18161002b3,0xc112b1e1bb1bbf7f,0xdf129f2b112b2b13,0x12b1e12b162f1b53,0xe130e183e10b80e,0xc1e83e180c80c168,0x818184e161e10c10,0xb882b835df33180c,0x4f2b2b88161642f2,0x8c0c8c0cd2f1e2b5,0xf1d2f12b2bdb1db1,0x2b106312b54f2bd2,0x1e2b112b2b935df1,0xdf12b12b2b12b2b1,0xb753dfc53dfbb245,0xf2f1e2b3c10e2b1b,0xf35fd53dfa53df2b,0x1e2b3c10e2b1953d,0xb1853dfbbe53dfbb,0x2b12b3c12b2b12b2,0xb1db11611db0e12b,0x860e160e1611db1d,0xf81e18d1f80c1db1,0x1fdb8db8db1e8141,0x182b2b8141f41f1d,0x82b12b2b11e81db8,0xc80c1db03fe16b1,0xe10c2e11e82e1618,0xb0e12b7e182b2b81,0x3df10a6f500b1002,0xdfb53df0e12bbbf5,0xf55f500b1000b732,0xf363df263df1163d,0x16063df243df5a0d,0x2a8b8ba7337123df,0x5e76b4b4b6b1b31e,0x74b70e27a8b2e71b,0xf0f6b1e1b2720e76,0xb6117d112b616b6b,0x73df56f83df062b2,0x1db6115673df01d0,0x2e041410010e07d1,0x6611012e0093df01,0x100173df0141511,0x2e010a32df50e11e,0x15007d7d62b7b2b1,0x373df2e01e40e01,0x567b5573df5193df,0xf63df440473df0e,0x2df5dcf5500273df,0x11e042e0473dfb3,0xf44edb7d1db1db11,0xe1001db00db47dd1,0xe2b2edb973df64b0,0xe2b7d2b2b7d2b7d0,0x47d693df42b2b7d3,0x993df4b7d62b002b,0xa73df7b006552b4b,0x1f2e2b7d7d1d2b2b,0xb12b10e2b9b886b4,0x42b605df4db4df2,0xc001130e12b332b0,0xdff5f2b3c0b1e2b3,0x3c3e2b3c963dfc83,0x4073df083dfbaf2b,0xbb83df2b2b53c42b,0x110103c3c1dd52b2,0xdb0e0dfdb383dfdb,0xbd1f4973dfdb11db,0x112b53c10dd014d,0x14563df783df40e,0xfd83df145dddd510,0x6100611a63df763d,0x154dd410011dd15,0x153c000e2b03c1dd,0xfb4f53c003c00101,0x3c44773df00b73d,0x3dfd32df503c003c,0x73df0100183df0e7,0x3c5050400440041,0xdf2b483df2b010e,0xf2b2b583df2b2b0e,0xdd542b683df4a73d,0xf40e00e3c53c2b2b,0xf0edd54663df883d,0x4873df00c73df506,0xf863dfe83df983df,0x5e32df0edd54b63d,0x63df00283dff73df,0x5400454dd4273dff,0xf157d7d1162b3c3c,0x3df1562b2b64a93d,0x16db4d5393df1d08,0x3df4004d0e07d7d1,0x4d6e01e4b93df449,0x3df0e73df4411650,0xb2b52e0554d2e018,0x4d4d5007d7d62b7,0xe4c93df4593df40e,0x73df5664d1e51e01,0x283df0f73df4404,0xe0042df5f32df550,0xe1db051e0473df0,0x1446e1db16b6b1db,0xdfdb11d63dfd1f1,0x14b161001100100e,0x2b7d0e2b12b0edb1,0xb2b2e12b2b6b6b7d,0xe7d1d2b2b583df2,0xe63dfc63df7d7d44,0xb002b00e0df2b7d4,0x403df4b7d4b552b2,0x600111e2b6007b6,0x63df793df2e62b5e,0xa83df100d73df60,0x2e4d93df644ecf5,0x566343df06064040,0x660e05566893df,0xf2b2b223df51e011,0x4b0e2bac2e2bb85d,0x30e65355fb2b664b,0x66b83df2b1eac0e6,0xb2b4b4b293df0e2b,0x62b673df55393df2,0xc55ac2b4b4b2b2b6,0x562b562b4b62b2ba,0x105e11e651e7b62b,0xe01e15e0105e17e0,0x14141e1019e01e45,0x3e012b51553e00b0,0x1551e0e93df01414,0x1ce01e45e01fcf5,0xf997a3df40a3df44,0xdf1a3df44ba3df21,0x31df998a3df49e75,0x44542dfca3df21fa,0xccdebcd9cd445b8b,0xf9cd4cd9aa9a44a8,0x9cd8c494cd990b3d,0xb5df448b9aa44a1e,0x7b3dfcd21f1b3df1,0xb44a31df361df8c9,0xbeb8d94b3df445b8,0xacb5dfaab3df98de,0x421f2b5df448b0e9,0xdf0e92b3df9fa3df,0x3df94944b3df742,0xb3df1e92a3df21fb,0x1df9b3df9361df98,0xb4eb5b44a31df939,0xf470f8b4900f0e45,0x448b2e4c03df842d,0x45b5b8c8beb8bd0f,0x8baeba8b95b8b45b,0x8bcdd0f8bd0f45b9,0xd0fd0facda8b45b4,0xba5df448b2e48b5b,0xa00fa8b98d8beb8b,0xcb3df45b5b8b998b,0x8b2a3dfdb3df0e8b,0xb48b201dfad03dfa,0x23df8b40feb3df45,0xe45b8b5b5b8b40f3,0x1e080b0b7d080e04,0x550097f880e05225,0x4e450e0904df8c0,0x820e580b0b7d080e,0xdf0e0585584e0522,0x461df3e0a04df791,0x1010e0472e405005,0x4e0722820e710b0b,0x3e0b04df10e01e71,0x1e45e05e1010076b,0x2e0101e15e0101e1,0x14414114019e01e1,0x4df01e11e01e41e0,0x1662df51551e0b0,0x551c04df5100b4e,0x119c0864df0e01ee,0x70df5e0f964df00,0xad0e04cd09c0e011,0x423df174724df05,0xf0076b10e03660e,0x176b10036f01b38,0xe05f51dff51df0e,0x45df5355df0076b1,0x176b100822df0f,0xb10e05885dff45df,0xe1414100523df176,0x155116611055df02,0xe00e102e100e1410,0xdf3355df2d4df010,0x822df176b151885,0x5510e23e10141410,0x100e11e011014101,0xe010e20e101143e0,0x12e0151e10e01410,0xf1e031ccd1e0100e,0xb1e007f0138bc24d,0xf8b924df18030e18,0x331170e18b8bd24d,0x16b0e1e24df1b117,0x31b0e76b778b1e0,0x4df8ba24df8817f7,0xf76b1131378b8bf2,0x3e1bb2e0116b824d,0x1bb183f6b00505df,0x116b1e1824df115,0x34df5203b24df365,0x72df50824df1145,0xdf48b9924df90e41,0x9a24df70f9449f75,0x110114008b172df9,0x4634df4234df2200,0x11e00e1010011004,0xb0824df4400100e,0x4df0050e2034df0b,0xe1550044734df433,0x106b5134df2e0400,0x71e1834df2127520,0x76b74b71b7a78b75,0x4df8b434df1b220e,0x1b113137338b8b93,0x76b034df76b1b71b,0xa449924df33f0e41,0xc40f40f8c944944a,0xa445e98b8b494998,0x4df8b70f98b44944,0x33f0e43c0dfe9f23,0x85dfa434df9a24df,0x40fe9f94491e49a6,0xf93c0df1e9e9f40f,0x9e03df98b8b93c0d,0xf9e9f334df9e9f1e,0x5985df505df03c0d,0x1014141000e10e01,0x1411e055112c53e,0x100113e01150e10e,0x12c53e10141410e0,0x11510e01411e0551,0xa1bb0e10100113e0,0x985df221552e1cc1,0x34df115150e1bb1,0x2e16b0e1cc6bcc11,0xe10b0e161161a1bb,0xf221785dfec10e20,0x1f0e160e1bb1a85d,0xe611bb1134df11e,0x1414100116b6b151,0x1411e05510e23e10,0x100113e011510e0,0x510e23e10141410e,0xe011510e01411e05,0x8b5b8b1e40100113,0xaa9a44a8c8beb8b9,0x4d24df98b448bcd9,0x98b4498b8c8b8c49,0x4df9448b9aa44a5e,0x449272df98b449e2,0xb8b1e470f40f8c8b,0xa8b98d8beb8b98b5,0x3f9448b0e9adb5df,0x494f24df98b448b3,0x98b1e98b40f8b40f,0x3df98b4499372df,0x40f534df940f1e9f,0xd24df9cd8b4470f9,0x3e9448b8c8b8c8b9,0x4470fcd8ccd8c944,0xc49492e49943e98b,0xdf40e942e970f448,0xb9834df9448b4e24,0xdf98b443c0df9448,0xdf9e48b4433f6a0,0x48c9d90df40f443c,0x94e9f440f44634df,0x8b0e490e43c0df94,0xb40f8b9f24df933f,0x8b0e9934df9940f8,0x40f40fe9f9449944,0x433f9013df1e9e9f,0xe4994994994998b4,0x34dfe9f0e9e9f992,0x3c0df99e9f40f447,0x34dfe0f01d84df10,0x64df0123e0472dfc,0x1123e0d34df9c08,0xdfe34df5e0f964df,0x24dfd54df0e0572,0xe08a0dfa44df81b,0x8c7f1b124dfe54df,0x44dfb44df1af1b,0xe01bd04dff44df1e,0xe04df054df244df1,0xf0e0672df8a0df1b,0x4df00b11df04e64d,0xd4df001bbe0df64,0x4dfb11df54f64df0,0x1b861df744df0034,0x3dfbc4df0e08a0df,0x1be14dfd44df003a,0xbcd3df154df8a0df,0xdf844df444df01b1,0xcc4df0e08a0dfbe0,0xdf001bc44df4a3df,0xf8a0df1bf14dfe44,0xdf254df544df044d,0xbbe0df772df1bdd3,0xdf1b861df944df1,0xdff54df01b10e08a,0xf01b70e0c7f1b114,0x1b214df064df244d,0xc34df872df1bc7f,0xb119a3df9e4df001,0xf854dfc7f554df01,0xdf3d3df564df164d,0xb1bbe0dfbe0dff04,0xf1b11b1b559cc7f1,0x354dfd34df1b664d,0xe4df0070c7fc11df,0x54df30f30faa3dfa,0xdfd4f1b01b1b71b7,0x4df954df144df654,0x14df4d3df764df26,0x4dfc34df5c7f51b0,0xdf454df1bc11dfe3,0x1b30e0c7f1b491,0x4df880011cdcd1b3,0xe0dfbe0dfed3df36,0x1b1101b1b559c1bb,0xdfd34df1b1b444df,0xb30e0c7fbe0dfa54,0xda3df705df1b3001,0xf1b00711bc54df11,0x464df544df881b2a,0x1b5972df51bfd3df,0x54df1bbe0dfe34df,0xdf0e0c7f1b861dfb,0x4174df23e01b4074,0xa72df0b11df501b,0xf00844df4274df0e,0xf4374df520e0354d,0x2df454df9c50944d,0xdff34df12b34dfb7,0x4df474df71b26d72,0x54df1b51bc44df31,0xdf99f44df4494457,0xdf449085df944854,0xf954df931df99054,0xb0b1b1e04400e72d,0x1b445229c1b0e00,0xb0b1b1e0440055e,0x441b0e050e2a64df,0x81df3e049f50e01b,0x844df1e42e050057,0x4412211e010b0b10,0xc9c0e09c9c0a54df,0x944df1e41e05059,0xe50e29c110b0b1,0x82df50b54df441e,0x2050e0f5b64df3e0,0xfa3b3dfc85dfa266,0xf35564b4b61bc44d,0x3df574df1b22070d,0xf3e1b551bc54df0e,0xe0fc5f0e9c1ba64d,0xf5b9445b0e90e41b,0x44a8cebeb8c9f44d,0xf9f54df421f9aa9a,0x9c64df994499564d,0xdf9448b9aa44a42e,0x74df44482df44664,0x31df261df274df90,0xdf5b9445b0e90e49,0x4df98debeb8d9054,0x448b0e9aeb5dfa47,0x764df9064df421f9,0xdf4459f9182df1e9,0x4df1e9113df99d64,0xdf374df9261df917,0x10e21e0931df9761,0xf5ba74df40022122,0x874df5b45b5bb74d,0x3e210b0b1b34df00,0x12d1bb0e14b974df,0xb2b10e30e1331361,0x11bb14d1619b2b19,0x1814b112b4b4e12b,0x61a1a122116b2b2b,0x6d21150e1611e1f1,0xe10b0e1e1fa16d21,0x1212ec0b110b0e20,0xe1717171712e26b2,0x11e711e754e75771,0x22510b0b11e57221,0x552251522511e515,0xd34df4984df0e0,0xdf4a84df0e0c74df,0x8d74df03af17e34,0x175be84df0c80df0,0xd004cd09c00682df,0x10eaf274294df05a,0x4b84df21e09c070,0x7111e00e101d34df,0x827118b803b775d7,0x34df88b284dfe4f2,0x8e74df188b81177c,0x20055d07076b871,0xf17e34df04c84df0,0xb184df8084dff74d,0x8131e141bb12e016,0x48811001b133116c,0x82df8117c53e1bb1,0x10e74dff74df118,0x6001011f63df0e1,0x380f01015731df10,0x1084df982df51020,0xfa82df5102556010,0x8e10c110e010184d,0x2e140c846e1010,0x540c41002e158851,0x140e0117c03e1001,0x11b00e16010e01e,0x1800c74df98f510,0x101e1001400410,0x10e011010173df01,0xb3df1a35dfbb11e0,0x84df8112b12b114b,0xbe74dff74df7c514,0xc516b8144c3df841,0x1800d74df5e3f887,0x7c14004547c414bb,0x384df17c51584df,0xe1273df073df0,0x31df002b2b0e0144,0x11e04435731df307,0x52e0110402280e0,0xf35684df30e01440,0x27f2511e0440084d,0x384df104080e022,0x140e05005681df3e,0x4450e10100110e01,0xe01104022001101,0xdf50e014400100e1,0xb01440184df55784,0x1040e022cbf250b0,0x6b5884df3e0384df,0x5d1e716178b57010,0x8b81e2827118b85d,0xdf780e718484df18,0x116b784df76b8684,0x55df83e141bb12e0,0x7c18e45df17c5111,0x2df80e1bb1881100,0x11373df0e10101b8,0x1010e0f51df0010,0x1c82df02005455df,0xdf125005555df010,0x116d80e12e01d82,0xf81bb2e1bbf84df0,0x181e82df82e1e74d,0xdf056de45df00881,0xf82dff74df114394,0xcc0df001473df100,0x176b1faf084df0e0,0x126d20e1412e01bf,0x12120e15b094df00,0x2df2121e1184df5b,0x4112bf6b543df119,0xb8b5b8b44eb5b8b4,0xb2e5b70f392df5b5,0x5b8b8b00f8b8b8d8,0xb70f8b8b40f40f1e,0xdf2e8b284df5b8b8,0xff84df213df8b292,0xf48b40f823df8b40,0xb492df70f8b44900,0x70f40f094df5b5,0x55df012e01e14141,0xe14101551166110,0x169f50e100384df0,0x1010e00e100e10e0,0xf811663e1bb1bb0e,0x1bb16d6d1351155d,0xe17c4b2e1484df8,0xe188573df0e14b15,0xe12b0e16112d1bb2,0x6611255df7c10e30,0xc0e1bb11b14dec11,0x4b11bb54e1584df7,0x60e16b7c673df151,0xdf3455df63d4df1,0xe274b12684df51cc,0x2e1555df161a1a11,0x1e1784dfa16d2152,0x11226b4b10e211e2,0x1655df161a1a12e2,0x16d212e210b0e161,0xe10b0e1884dfa12,0x4df0b110b0e211e2,0x5b1e4226b2121219,0xbeb8b955df448b5b,0x95b8b45b45b5b8c8,0x84df45b98baeba8b,0xba8ba8b45b48b8bb,0x8c5b40f8ccd8b5b8,0xb5b5b1e48b5b8b8c,0x8d8beb8ba55df448,0x5b8b998ba00fa8b9,0xa8ba8b8bc84df45b,0x3df8b45b48b692df,0x8b40f394df5b8b31,0xf5b5b8b40f923df,0x2727721e75b8b5b4,0x255722771e2a2552,0x4fe72e255252255,0x6ba4ba8b55a1e71b,0xb772722e70e2a22a,0xf4b522556b4b57c6,0x7171716b4b22494d,0x55a272273e21e171,0x4b4b57c15e21aa1a,0xe141410006fe2721,0x331166139b012e01,0x594df00e1411e0,0x110100792df50e1,0xfb3df5b13b2e011e,0xba94df40072120e1,0x4df5b45b5bc94df5,0x710b0b1f34df0079,0x892df2727112120e,0x76ba23df76b994df,0x40c3df0e5b43b100,0xb0b1894df00a34df,0x71710e70e212110,0x40041270e2772e10,0xb94df17227145b1,0x10b23df207706b0b,0x88c43110887726b2,0xe83113100113314,0xe81e0df86b8ab0df,0x10e841fdb8ab0df0,0xf00f94df86b889b3,0xf324df1b4df0c80d,0xf3a4dfae0df8244d,0xb31df8044df8414d,0x4df0fc0df00992df,0x70df5344df45b,0xb31df8191df0a4df,0x6b4df09c080c23df,0xe0b31df508444df4,0xdf2a4df0088ad880,0xb31df0e8044df224,0x88f3df0e81e3df88,0xb4df05ad8a81df1e,0xf1a4df9d5544df47,0x8010e0b31df191d,0x8ea4df3e1df0e09c,0xe870e0ae0df4a4df,0x3e85c3df800e85d1,0xdf8514df9a4dfdbf,0x89f3df8ae0df8144,0xdf1e85a4dfce0df,0xebf055d070e08ce,0x7a4df6a4dffa4df0,0xae0dfce0df8a4df8,0x8db1488c431183e0,0x380e18318030811,0xe808089d86c3df80,0x1e0df82e3df8fbf1,0x311001003e89d9d8,0x4a4df9d0075f001b,0x3e09d773df1e0df8,0x2b148805df437c18,0x1b833816c88318,0x8f4f1e89d87c3df8,0x8953df83e3df8080,0xdf885a4df6a4df0e,0xd8873dfba4df8ca4,0xf37f0e0606010e09,0xe0a11df1e0dfa11d,0xdf8008680f880080,0x8f1e8e11df8008c3,0x4df5858004e3df8a,0x1dfa11df8e11dfaa,0xb8f0380f010e08e1,0x4dfba4df87a4df00,0x10e0a11dfe11dfda,0xdf9dbe1df509d100,0xdf4af556010e01e0,0xdfba4df8a4df01a4,0x48b4df2023e0da4,0xfb92df00508444df,0x8118100810e0ae0d,0x14df2b4df0082eb2,0xae0df0e8244df886,0x8a92df3e85e3df88,0xe08ce0df1e8af3df,0x5544df049b4df722,0xdf0b4df00c92df9d,0xe01e41e0ae0dfce0,0x9d509d2e010b0b11,0x9d97f97f44550e2,0x9d9d5e0440d92df5,0xb11e01e41e050e05,0xe50e23b4df510b0,0xdfe92df54401a4df,0x54b4df4e044000b4,0x8d85dfa62260509d,0xf83551cbcb18221a,0x56e3df84d4df5d4d,0xdf89d3e8bf3df1e8,0x5df42b2b9d89d3b4,0x2b17d0e02b147de8,0x1332b4b0e136b00,0xb2bdb4df7d0e2b60,0xd1e2b7d2b7d7d1d2,0x4c4df42e0110e2b7,0xc4424df8c925df8c,0x3180301b116bdb10,0xd9c3dfdc4df00311,0x6c4df1b1b8008ada,0xb0b0df0b0df7e3df,0x14a25df01b1b9c1,0x1b1b0047f0081310,0xdb73df0b0dfc74df,0xf905df5c4df42e0a,0xc4524df3c3dfb25d,0x1ad1b331b16b2b1b,0xac3dfec4df008831,0xcf1bc8f1b1bad25f,0xf8e3df7c4df80080,0xf92df1ba53df8c4d,0xdf1b2c4dfd74df1b,0xdf00ad1bc73df1c4,0xf000b0df06014c25,0x4df93f086314d25d,0xa54df4e25df001c,0x4f25df000b0df9c0,0xa4df05af515b54df,0xf9d54df0e41c4df1,0xf0e44c4df91fad4d,0xdf3f1df991f9e54d,0xf005c4df2a4dfbd4,0xc4df80864df4755d,0x17964df4855df009,0xdf00ac4df8922df5,0x4df04cd4df204375,0x4df254475df0e084,0xc5944df04dd4df0b,0x4df4575df00a2df9,0x274675df0874dfe9,0x42a2df794dfcb4df,0xd44df949880df90e,0x91b4df880df90e49,0x3a2df91f9e44df94,0x9f44df944eb5b0e4,0xdf9442b4dfeb90e4,0x4a2df9e0df9054,0x11e4ca5df46d4df4,0x9c3e0644df10b9c,0xc4df9c9c445115,0xe059c9c009c4049c,0x5df47d4df4005050,0x44df10bc0f11e4da,0xa4df5119c60e507,0x4df163dffd4df440,0x4ed4df5a2df501c,0x3df5fc4df0643df4,0xe0500d23df51e0d7,0x1e4ea5df48d4df40,0xc2e010b0b10844df,0xe0409c9c44522509,0x9d4df4005059c9c0,0x10944df1e4fa5df4,0xdf5229c20e510b0b,0xe0406a2df54401a4,0xdf0e050ad51d4df1,0xd94df0a44df4ad4,0xdf0050e0ad0e0162,0x51df250b44df4bd4,0x85bb4df0ab4df2d,0x5981df3e0591df2e,0xdf4e64dfcd40500,0xdf4910f6d4df446b,0xdf6b0df9f64df724,0x1f910f7d4df445b4,0xc9d44df2e4e23df9,0x1f494998c10f10f8,0xa3df9450f1e9c1f9,0xfc1f991f44941e95,0x491f10f8d4df6b4d,0x1e91e10f9e44df2e,0x4df2a4df991f991f,0x3df97a2df9450f7b,0xf910f1e9603df96a,0xdf2e491f910f9d4d,0xb49a8cebeb8c9f44,0x4b1f9aa9a9e0df45,0x41e97a3df0e94499,0x2df448b4dfa9a44a,0xdf061dfcd4df44ba,0xeb8d9054df2e49e0,0xeba9e0dfa0e98deb,0x94b1f9b4df3a4df9,0x944ca2df98a2df1e,0xdf1e9413df98a3df,0xf9661dfdd4df9061,0x18111e031b9e0d,0xf8c035df8c7e4df4,0x10301b2e10c4714d,0x4e19e3df1431131,0x5df11b11b155d110,0x5d001b1131001413,0x1e73df1100ea2df5,0x857f1b0bfc1e031b,0xdfd05df8e4df4008,0xbc4814df7d3df235,0x30e11b331b12b2b1,0xf4ae3dffe4df411,0x1b30fb53df2f4df3,0xa2df1bda2df1b1b5,0xe74dff74df10015f,0x73df5e4df1b6e4df,0x104335df1e011f,0x35df020e015b0df1,0xdf0b2df570631044,0x35df22e05e4df084,0xe019c100a54df045,0x4635df0b4df0251,0xdf5824df015b54df,0x5b95e4df184df1b2,0x99f54df944eb5b44,0x5b97e4dfb0f924df,0x9442b4df5b9cf944,0x9a24df9b0f9064df,0xb8e4df284df2b2df,0x3dfbe4df40e031b1,0x4f4df0115d5d14bc,0xde4df451b1b55d10,0xf745dfb35dfaf4df,0x1914df48d3df5d3d,0x1b00e1db30fdb30f,0x1430f0e11b515d10,0x1b11001541b41001,0x1b0e01b11b0151,0xf4a4df001b1cf55d,0x2b2b44845df4bf4d,0x41011505d00601b,0x530f5d005d400440,0x183df030f0030f01,0x31b1b010e05d5050,0xf4cc3dfce4df40e0,0xf0e1b530f5d03f30,0xa4df05f4df01b567,0xf4dfee4df45a4df6,0x6d3df945dfc35dfc,0xdf30fa14df49d3df,0x530f2b553df2b1f4,0x74dff74df55d0e1b,0x1b430f43f4df47ce,0x1b6f4df1b5400454,0x3df000f4df30f1b5,0x42e05d1b5283df08,0xf225b0df0e011e04,0x10e044a45df4df4d,0x403305b0df002b2b,0x442e052e030f1004,0xdf0e0222cf2571e0,0x44b45df4ef4df7a4,0x84df35b0df3570e0,0xf4df30f0044000,0x443e05005581df3e,0x4df229c0e00b0b01,0x4df0e044c45df4ff,0x4401509c002b9b35,0x5059c9c0e030f100,0x50b0b0824df442e0,0xdf8a4df0e0226af2,0xdf0e044d45df4005,0x400184df59c55454,0xdf3e00f4df30f004,0x508080e0505d59f4,0xf00554df04105df5,0x4f4df5d0400774d,0xdf0822825080050e,0xc31df5654df04205,0x691df0e0400694df,0x5c31df3e05f4df,0xdf45b0e45b5b9905,0xaab0f44105df9924,0x4df9854df4949944,0xf49499dcededdc56,0xfdc9ba3df2e9dcb0,0xdf0e4a0e41e9af4d,0x84dfdc9b0f449664,0xf4df9df4dfbf4dfb,0xe45b5b99b0fb0ff,0xbf1dfa99a24df45b,0x4df44205dfc12dfa,0xf9954df49499449a,0x13fb0fb0f13f764d,0x284df9b0f9b0f1e9,0x13df9ca3df9c84df,0x4df1e9cf4df13f95,0x913f005df9b0f9ef,0xb10031b180300b0f,0xe17118b8b173e18,0x30016b0e11b1b17,0xe78b70031b887af7,0xe17118b8b77111b1,0x116b1505df176b0,0xe012e00c4df66440,0x2e00c4df66445560,0xe6006400446001,0x4006001060e0cc0e,0x2e01c4df0b395df4,0xf0e09af5df1df551,0x263df145df44aa4d,0x3b2df512e01c4df,0xf080f40044735df0,0xc50dd0a83df5e05d,0x60e01100c]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w7,w0,w1,w26,w5,w4],[w7,w0,w1,w8,w153,w6,w5],[w7,w0,w1,w8,w39,w5,w4],[w7,w0,w1,w8,w6,w421,w5],[w7,w0,w1,w8,w6,w177,w5],[w7,w0,w1,w8,w6,w5,w94],[w7,w0,w1,w8,w6,w5,w80],[w7,w0,w1,w8,w79,w5,w4],[w7,w0,w1,w8,w64,w5,w4],[w7,w0,w1,w8,w5,w4,w80],[w7,w0,w1,w8,w5,w4,w65],[w7,w0,w1,w8,w5,w4,w230],[w7,w0,w1,w8,w30,w4],[w7,w0,w1,w105,w6,w5],[w7,w0,w1,w106,w3,w6,w5,w59],[w7,w0,w1,w106,w3,w79,w5],[w7,w0,w1,w106,w3,w5,w4],[w7,w0,w1,w32,w3,w6,w59],[w7,w0,w1,w32,w3,w6,w4],[w7,w0,w1,w32,w3,w4],[w7,w0,w1,w15,w12,w6,w5],[w7,w0,w1,w15,w12,w5,w4],[w7,w0,w1,w15,w3,w79,w5],[w7,w0,w1,w15,w3,w5,w80],[w7,w0,w1,w143,w3,w6,w5],[w7,w0,w1,w143,w3,w5,w4],[w7,w0,w1,w96,w3,w5,w4],[w7,w0,w1,w2,w73,w6,w5,w59],[w7,w0,w1,w2,w73,w5,w4],[w7,w0,w1,w2,w155,w6,w5,w59],[w7,w0,w1,w2,w155,w5,w4],[w7,w0,w1,w2,w12,w268,w5,w4],[w7,w0,w1,w2,w12,w116,w5,w4],[w7,w0,w1,w2,w12,w40,w4],[w7,w0,w1,w2,w144,w5,w4],[w7,w0,w1,w2,w211,w5,w4],[w7,w0,w1,w2,w572,w5,w4],[w7,w0,w1,w2,w263,w5,w4],[w7,w0,w1,w2,w3,w94,w4],[w7,w0,w1,w2,w3,w133,w4],[w7,w0,w1,w39,w6,w5,w30],[w7,w0,w23,w2,w3,w6,w5],[w7,w0,w23,w2,w3,w6,w5,w4],[w7,w0,w23,w2,w3,w5,w4],[w7,w0,w9,w2,w3,w6,w5],[w7,w0,w9,w2,w3,w6,w5,w4],[w7,w0,w9,w2,w3,w5,w4],[w7,w1,w8,w39,w6,w5,w59],[w7,w1,w8,w39,w5,w4],[w7,w1,w39,w6,w5,w30],[w7,w9,w2,w3,w6,w5],[w7,w9,w2,w3,w6,w5,w4],[w7,w9,w2,w3,w5,w4],[w34,w10,w0,w1,w2,w3,w6,w5],[w34,w10,w0,w1,w2,w3,w5,w4],[w34,w0,w1,w8,w6,w5],[w34,w0,w1,w8,w6,w5,w4],[w34,w0,w1,w8,w5,w4],[w34,w0,w1,w15,w3,w6,w5],[w34,w0,w1,w15,w3,w5,w4],[w34,w0,w1,w2,w12,w6,w5],[w34,w0,w1,w2,w12,w5,w4],[w34,w0,w1,w2,w3,w70,w4],[w373,w0,w1,w2,w3,w4],[w76,w0,w1,w8,w2,w30,w4],[w76,w0,w1,w8,w2,w4],[w76,w0,w1,w2,w39,w6,w5],[w66,w0,w1,w2,w12,w40,w4],[w66,w0,w1,w2,w12,w4],[w10,w0,w1,w26,w2,w5,w4],[w10,w0,w1,w8,w2,w163,w5,w4],[w10,w0,w1,w8,w2,w39,w5,w4],[w10,w0,w1,w8,w2,w64,w5],[w10,w0,w1,w8,w2,w5,w65],[w10,w0,w1,w8,w2,w30,w4],[w10,w0,w1,w32,w2,w3,w6,w4],[w10,w0,w1,w32,w2,w3,w4],[w10,w0,w1,w2,w12,w40,w4],[w10,w0,w1,w2,w3,w74,w4],[w10,w0,w1,w2,w3,w87,w4],[w10,w0,w85,w9,w2,w3,w6,w5],[w10,w0,w85,w9,w2,w3,w5,w4],[w10,w0,w23,w2,w3,w6,w5],[w10,w0,w23,w2,w3,w6,w5,w4],[w10,w0,w23,w2,w3,w5,w4],[w10,w0,w9,w8,w2,w6,w5],[w10,w0,w9,w8,w2,w6,w5,w4],[w10,w0,w9,w8,w2,w5,w4],[w10,w0,w9,w15,w2,w3,w6,w5],[w10,w0,w9,w15,w2,w3,w5,w4],[w10,w0,w9,w2,w12,w6,w5],[w10,w0,w9,w2,w12,w5,w4],[w10,w0,w9,w2,w3,w64,w5],[w10,w0,w9,w2,w3,w5,w65],[w10,w1,w32,w2,w3,w6,w4],[w10,w1,w32,w2,w3,w4],[w10,w1,w2,w3,w74,w4],[w141,w0,w142,w2,w3,w6,w5],[w141,w0,w142,w2,w3,w5,w4],[w182,w0,w1,w8,w2,w5,w4],[w0,w69,w1,w2,w12,w6,w5],[w0,w69,w1,w2,w12,w5,w4],[w0,w69,w1,w2,w3,w6,w74,w4],[w0,w69,w1,w2,w3,w74,w4],[w0,w226,w1,w8,w2,w5,w4],[w0,w1,w26,w15,w2,w92,w5,w4],[w0,w1,w26,w15,w2,w118,w4],[w0,w1,w252,w96,w6,w5],[w0,w1,w252,w96,w5,w4],[w0,w1,w8,w153,w2,w4],[w0,w1,w8,w154,w5,w4],[w0,w1,w8,w254,w6,w5],[w0,w1,w8,w131,w6,w423,w5],[w0,w1,w8,w96,w6,w5],[w0,w1,w8,w96,w5,w4],[w0,w1,w8,w2,w301,w5,w4],[w0,w1,w8,w2,w108,w5,w4],[w0,w1,w8,w2,w133,w4],[w0,w1,w8,w2,w30,w4,w65],[w0,w1,w162,w2,w6,w5],[w0,w1,w162,w2,w5,w4],[w0,w1,w105,w2,w5,w4],[w0,w1,w543,w2,w12,w5,w4],[w0,w1,w62,w2,w12,w5,w4],[w0,w1,w62,w12,w5,w4],[w0,w1,w396,w2,w3,w4],[w0,w1,w254,w2,w3,w4],[w0,w1,w32,w2,w73,w6,w5],[w0,w1,w32,w2,w413,w6,w5],[w0,w1,w32,w2,w12,w6,w4],[w0,w1,w32,w2,w12,w4],[w0,w1,w32,w2,w144,w6,w5],[w0,w1,w32,w2,w3,w422,w4],[w0,w1,w32,w2,w3,w4,w314],[w0,w1,w131,w2,w73,w6,w5],[w0,w1,w131,w2,w570,w6,w5],[w0,w1,w42,w2,w12,w40,w4],[w0,w1,w42,w2,w12,w4],[w0,w1,w15,w2,w12,w40,w4],[w0,w1,w2,w39,w30,w4],[w0,w1,w2,w12,w264,w4],[w0,w1,w2,w12,w74,w4],[w0,w1,w2,w116,w40,w4],[w0,w85,w9,w2,w3,w6,w5],[w0,w85,w9,w2,w3,w6,w5,w4],[w0,w85,w9,w2,w3,w5,w4],[w0,w23,w15,w2,w3,w6,w5],[w0,w23,w15,w2,w3,w5,w4],[w0,w23,w2,w3,w6,w5],[w0,w23,w2,w3,w6,w5,w4],[w0,w23,w2,w3,w5,w4],[w0,w206,w2,w3,w6,w5,w109],[w0,w206,w2,w3,w6,w5,w584],[w0,w206,w2,w3,w5,w4],[w0,w9,w8,w2,w6,w5],[w0,w9,w8,w2,w6,w5,w4],[w0,w9,w8,w2,w5,w4],[w0,w9,w15,w2,w3,w6,w5],[w0,w9,w15,w2,w3,w5,w4],[w0,w9,w2,w12,w6,w5],[w0,w9,w2,w12,w5,w4],[w0,w142,w2,w3,w6,w5],[w0,w142,w2,w3,w5,w4],[w0,w26,w15,w2,w63,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1065) (nx := stop_x_6) (decHints stop_P 6719 [0x14dc3dfa05df40e0,0x595f0ecc510b0e3c,0xdf14ba4df001c4df,0x13c0e1be3dfbbd35,0xf14b2dfcc1cc513c,0x84df1000f4df5e4d,0x454cc413c43cbb13,0xdd0e3c513c3c1400,0xc16363180e180e1,0x180e1830e13db1e1,0x310011811810c484,0xe1611f05df81311,0xc0e1bb1bb8861618,0xdf8112b81e12b113,0x14153f12f4df17c2,0xb0e1725df80e1bb1,0x5df3833df8113312,0x3080b0b000e10001,0x3d083d84455100,0xb001400410100303,0x3110e050350e0d,0x1003030e00e1416,0x10310e0100140041,0x15a3f55850b0b0e0,0xce3dfe35df531315,0x365b2df0e5d2fd2f,0x2f5548c45115df36,0x305215df5051db1d,0x55080b0b2e035350,0x42f08d2f8440858,0xc0410100303850,0xdb00101904df040,0xb440e0500500e0df,0x440e08580e5010b0,0xdf088501003033c8,0x3c2b0014004004f4,0xe0d33df500330e05,0x85606110e011e030,0x40040e00e100e141,0xdf500330e00e1001,0xb0e011e030e0e33,0x844080e08580e50b,0x5f4df0885d53df,0x400bc047c0100303,0x1005315dfa04df0,0x5050e0df02b003c,0x7c0885111e0d33df,0xbc047c010e02e141,0xc010011b04df0400,0xdf0501e93df01003,0x9b8af50b0b1e0e33,0x8b2df52b2b44800,0x100405df0305df0,0xe0152b4004594df,0xb0e30010101dd02b,0x2b1bbec3dfb05dfb,0xb9b3c14b2bfbfb9b,0xc4dff94df9b2b2b9,0xbbca4df45f315df2,0xe1de3dfbbf35df1,0x12b1545df2b725df,0x4df173f2b19b9b3c,0x84df184f16f4df6e,0xbb3c12b825df2b15,0xfbb415dfbbac2b2b,0xf2b12b3c10e3604d,0xe00e12b6c3cb83d,0x2e14fc3dfc05df4,0xf1e153cf715df510,0x41008e1006e1ee3d,0xdf03e100154815df,0x10d2f1052011915,0x150011004100e11e,0x418056f533e050e0,0x3c1010e0115130e0,0x73322330100113e0,0xdf8337b5f6b7338b,0x3df87d0df2233043,0xdff0f7338b70e8f3,0x1e8b77f4df1e77d0,0x36bb15df1e6b62e7,0x86b321e388b88b2e,0x1e7822f83c4df86b,0xe78f4df2e73e378b,0xf6b66e71e8b1e6b5,0x11e044001e6bc15d,0x6610e0442261e066,0xe62e0110405500,0xf250b0b11e044006,0x44da4df1e022702d,0x40e05ab2df5510e0,0x80f5125df3e03c10,0x45500e600440e060,0x52e0550080f8004,0x4082282587d00440,0x5d81df7e05855004,0xb0b31e0440e0500,0xf97f30e0442280e0,0x50e011040550097,0x2df250b0b31e0440,0x5530e04480e02280,0xe03c1040e05bb2df,0x1e40e05005e81df3,0x722820e710b0b101,0x40e01e710e0471e0,0xb5010076b3e03c10,0x1011e400d2f10554,0x1e052c54cf1e5166,0xe05cb2df5510e044,0x50100663e03c1040,0x11e400d2f10552c,0xe052c55cf1e51661,0x5db2df5510e0441,0x100663e03c1040e,0x5df03c3c4b0b10b6,0x4b0b60b1a33df542,0xdf5525df03c197f1,0x1d3dff85dfa66b33,0x61660b6425df0e1a,0x94f2fb4dfeceb4df,0x4b4df221d4dfec22,0xdf1661fe3df045df,0xf96fe1f4e4df6525,0x3df6884df9f4dfe1,0xf6163c166625dfcf,0x125df66025dff15d,0x11e400119b9b6566,0x22b02df20e516610,0xb2df5510e0441e05,0x663e03c1040e05e,0xe51661011e40e010,0x441e0522c02df20,0x40e05fb2df5510e,0xe40e0100663e03c1,0x522820e51661011,0x40e0585510e0441e,0x40e0100663e03c10,0x722820e71661011e,0x40e01e710e0471e0,0x40e0100763e03c10,0x7d0b0b7d0b24df1e,0xe0441e052212656,0x2f040e05656b24df,0x43e056b3e0215df4,0x122126161e1011e,0x1040e02e10e0411e,0x88616161e0113e01,0xfdb118184e10c10c,0x30e10c11dbdb117b,0xe1725df813133131,0xf8c9cd44cd50f443,0x1e9c1f4498c10f10,0x910f10fcd4494d0f,0x925df8c9cd0e9c1f,0x49222df991f442e9,0x5df984df996b4df4,0x10fe25df9c25dfa2,0x4df4450f50f4491f,0xe02df1e91e10f9c2,0xf7b4df4499322df9,0x2df99c24df449450,0x9ea3df9a84df991c,0xe9b25df10f9703df,0xf25df910f9d25df1,0x5b2e4df4491f910f,0x44a8cebeb8c98b44,0x94944d0f01f9aa9a,0xcededdcd24df98b4,0xdf8c9cd2e9dc449d,0xf449a9a44a1e9035,0xb0f449e24df48b4d,0xdfb84df4498c2df9,0xf535df9335df135,0xb445b3e4df44b0fb,0xcfa0e98debeb8d98,0x9b4df4499422dfa6,0xf98b49494401f01f,0x13fb0fb0f13ff24d,0x999c2df92c2df1e9,0xdf9fa3df9c84df44,0xf1e9235df13f9613,0x3f635df9b0f9435d,0x80c304df8e8b0f91,0x181882bd2f82b8c8,0x6160e842f6b86b18,0xdf8bb88d2f181881,0xe616b6b83c180d3,0xf88c4df88cf882b8,0xb12b12b12b2b18e2,0xdfbb82b2b8404df2,0x12b2b1704dfbb445,0x12b82b1545df0e2b,0x2b812b82b2b12b3c,0xe12b12b1345df2b1,0x41f810e68d1f80c0,0xb86b6b87bfdb1e81,0x1f41f1d1fdb1db1d,0x81e11edb82b2b814,0xdbdb1dbdb1db81db,0xb1545df2b41f2b11,0xf0e1db11db112b82,0x9d24df944d0f0e4d,0x2e9dc449dcededdc,0xedd0fdc0b3df9494,0xfdc3e9d0f44dcd0f,0x49491e494994745d,0xdf40e942e9dc44dc,0x812df9b0f4494e24,0xf1b3df4ea4df449,0xf4401fed9b0f44b,0x45df7e4845dfdc4d,0x9edb0f44b0f91e4a,0xb0f4ed44c45df4dc,0xe4df490e4b0f9494,0xf9f24df944645df1,0xdf1e913fb0fb0f13,0x4949fa4df4499912,0xfb0fb0f13f2b3df9,0x4401f9713df1e913,0x4945df13f99cb3df,0xb45df449940e9499,0xf13f0e9b0f0e90e4,0xf9913fb0f44d45d,0x64df04955df23e0b,0x4a55df8273e01108,0xdfac2df717964df0,0xe140c840e0131e45,0x3e10c1e158851004,0x1540c41007e100,0xe10e0117c03e1,0x18009c4dfa22df51,0x410011001e10014,0xdf0100101e100140,0x138010e011010093,0xbcb8142d3df840e0,0x4df5acf887c510b6,0xdfbbb55df14800ac,0xbc2df817c52e10f3,0xc414bb1100e45df1,0x1255df7c14004547,0xf83df00055df17c5,0x11e044000e1193df,0x10e0442280e00b0b,0x1e0440052e011040,0xe022c22df250b0b1,0x40cc2df510e04480,0x5091df3e0055df10,0xe01e1011e42e0500,0x110400e104152251,0x11e41e0100e10e0,0x2d22df20e510b0b1,0xdc2df510441e052,0x655df3e0055df104,0x1a8b8a72270106b5,0xf7228237710b0b0e,0x81e7118b78223d4d,0x780e718155df188b,0x6b555df76b8455df,0x656612e61e50e211,0xf79fa3522351e6cb,0x55e65522555e6a79,0x56221e62254e6522,0x32b12decacec4b4b,0xec112b332b61ec0e,0xb9bec1e2bacac116,0xcec2b12b4b2b4b12,0xc2b2b4b4bec2b2be,0xc0e2b112bec2e2be,0x39b2b1bbec065dfe,0xf2b2b9bec4d132b3,0xbb0e14d6deca0fe1,0xe11f3dfbb465df1,0xb9b4d12b12b265df,0xb2f14d1ad0df2b19,0xbb4d12b365df2b11,0xfbb165dfbbac2b2b,0x12b4d19b9b2b804d,0xdf2bad0df293df2b,0x1624df881db2bad0,0x84e17bf810c2e10d,0x265df80e19b180c1,0x1ea0b5dfaeca2211,0x1ec50e0b1e1f66ec,0xbe1fe1faa121216,0xca22aa0b12e2ec1e,0xb20b20bec22ec0be,0xc965df565dfa2e2e,0x9cfb4dfecd14dfae,0xb6d0b1674dfe1fec,0xdf1a0e14d150bcb0,0x4e4df12f3dfbba65,0xb10b765df0e19c1,0xf3dfa9ca1226d4d1,0x2a4d10b865df0b1d,0xf1743df0b0b4d1a2,0xebeb0b9c22665d,0x11e43b5df4775df4,0x2e160e51e012b4d,0xf4df05e4df4d4d44,0xe00bf5ec2df55000,0x4d54d00b0444d10,0x12b4dac4b5df010e,0x5df8d2df1f4df12b,0x7d2b1bb5b5df15f6,0x75df9d2df2f4df11,0x75df00933df50fc0,0x100e10d0974df48,0x14975df0051e0151,0x101b94df0994df1e,0xe011010e0187f50e,0x95dfa75df2d55053,0xb14dfbd3df7b5df0,0x4d0e2bf65df12d2d,0x166dec6d1b331b61,0x75df3f3df285df3e,0xb6f4df1b6e4df4d0,0x75df1551a6f4d1b1,0x393df4d554b4b4d1,0x263a9b5df16d1b1b,0x27257257f4df5233,0xbab5df8bc75dfa0e,0xb3671b73378ba8b8,0xa776b4b4b6b1b331,0xf4df1b771b3e78b7,0x22774b76b71b5778,0xf6b0e1b770b220e7,0xd75dfa226b6bd65d,0x661d4df1eabb5dfa,0x6d614d1e0b1b64df,0xf9f4dfaa212e26d2,0x14e26d4d1e0b134d,0x52e65df0b4d2aa0b,0xaf75dfa1e2eb20b2,0xb11b331b1eadb5df,0x7a7a212e232714b4,0x16e2774b74b7571b,0xfa4e2172274b1b72,0x61b1eaeb5dfa085d,0xf2e232764b4b61b6,0xe25251b1baa2d84d,0xb1e21b4b1bd84df2,0x4df90e45b92e24b0,0x90e45b9b1f45b9c6,0x1f45b831df9d64df,0xb95b944eb9dd2dfb,0x10f10f8c94491e45,0xe9cd880df494998c,0xdf44575df994b1f1,0x4c0df880df1e9880,0xcdc1f991f4494499,0xdf375df44ed2df44,0x5b95b944880df4c0,0xf10f4c0df94491e4,0x9880df1e94c0df10,0x1f294dfe84df991f,0xfd2df9fc2df1e94b,0x3df9e84df44675df,0x4c0df94c0df1e980,0x94c0df4c0df475df,0x8c8d8d8c2e4880df,0xe9eb00f4940e9449,0xaf4df97e4df432f1,0xeb9900f44875df99,0xf8ceb900f44940e9,0xf8d440e2df44bf4d,0xb5df8d2e400f493d,0xf2e94498d653df4,0x394dff84df900f90,0x9cf4df98e4df432f,0x5df1e2df90d2df1e,0xc813df9f84df4497,0x3df775df9a75df9f,0xf48b449400f0e959,0xeb8ddf4df0e4074d,0xf9174df48b44945b,0x3e2dfef4df44c51d,0x4f23dfeb9fc775df,0x8c274df44cd4df2e,0xf45b45b5b8ceb5c,0xf4df45b4caa4c5b0,0x445b90f90f234dff,0x8deb5c5b00faa00f,0x5beb00ffc5b943df,0x74df44dd4df2e45c,0xa5c4c5c8dfc5c5c3,0x5b094df4c00fa00f,0x90f334df005df45b,0xe2dfa1d2dfa5c90f,0x13df5c094df445b4,0x3df775df5b751df9,0x5cd75df033df5ca4,0xfebeb1e45b5c5bfc,0xb0e8bb74df5ba74d,0xf00f875df8b8b5,0xb90f90f1e48b5b5b,0x4df5ba94dfa70fa8,0xb8b6e2dfa8ba8bc9,0x75df5b5ba13df8b5,0xf5b5b133df8b40f9,0xdf5b8b0e5b8d8b40,0x1e2552272752a485,0xa2e2552255255275,0xaad3df585df185df,0x1b551b71b57c14df,0xe7fa0df4b4bfa0df,0xdfa4ba1b55a7a8b1,0x6b74b70e2a22afa0,0x22551b4b50e1b227,0xa0df4b22385df4b5,0xb551b0ea685dfaaf,0x2ea55a274e21e4b1,0x1b254b4b51b4b5e2,0xf8c94492e404fe2,0x9aa95b445b8c90f9,0xe495b99aa449945b,0x90f90fde0df94492,0xfae22dfa0e9de0df,0xa0e945b5b445b9bc,0xdf9448e2dfa7e2df,0x9de0df5b5b1e9f13,0xb2b11e4005b95b5b,0x1e030e163351e012,0x5df0305df2b2b44,0xae2df59e2df55004,0x12e011e052b00b00,0x1e11e01e41011014,0xe15e011221012e0,0xdf50505df441e010,0xb0b11e01e410be2,0xf4e0401122120e51,0x3211b20106b5a85d,0x7732321b20e12323,0xa77111b1e750e78b,0x4b4b11b221ba8b8b,0x71b1b11322123371,0x6b1985df176b0e1b,0xbb1144117d9e10e7,0xb81100100e15f3df,0x30d4b11331100109,0xe1b85df81811006,0x45df1fd4df11882b,0x3df5a5dfd43df6b1,0x395df16010c0f79,0x5a5df733df5233df,0xf6e05df151fc4df6,0x1c5df68bf55ff55d,0xb568bf68bf55bb66,0x65893df56564b66c,0x656663f4b3e6113e,0x5e05e15e0105e10e,0x19e01e12e0101e4,0x51551e03c02e1414,0x1e014413e013f2df,0x495df5100b2e01e4,0xd11bb1bb01ee0551,0x5df813813812b110,0x11d1c65df12b81f0,0x882b2b882b12b2b1,0x6b0e2bacbb1dbb2b,0x8cb82b2b12b0d10e,0x2b82b682b0e1cb0e,0x51551e0302e14148,0x1e014413e014f2df,0x5513c510b6e01e4,0x54546e100ce101ee,0x3e1004e154541001,0x5df5001005511050,0xe131353111e01159,0x5e18c550cdd0df80,0x31551000e15114b5,0xe05e15e0305e1355,0xe01e12e013e01e45,0x551e0302e1414019,0x14413e015f2df51,0x5df5100b7e01e41e,0xf2b0e101ee055169,0x12b1e10100e1245d,0x4e1010102b114bb1,0x2b00b10b01012b2b,0xd112b1331166132b,0xb345df2b015df2b4,0x116f2df2b10102b2,0xc5dffb5df795df4,0xbbbb204df4153df4,0xf1e2b02b04d06b6b,0xb02e2b4d2b2b6a5d,0xe16332b882b2b00,0x13e03e11e0109e13,0x3e1012e01e11e01e,0x54e1ce0595df15e0,0x1bb112d12d1bb1e1,0xe1611515151c04df,0x1313695df10e52b1,0x4152b14b11616113,0x515df01db1db141,0x1e45e01e415155e,0x2b1e4059e055117e,0xdf1e51e0615df01e,0x1e41e01e41e057f2,0x405ee00e52b557e0,0x551e0915df02e141,0x41141e018f2df51,0xe01151157e01e41e,0xbb110b3e1010101e,0x1100e10016110b14,0xb16110b0015510e2,0x3c1010110b0e1660,0xf40b0b4b0b0b6161,0xdf66bb7f3df47a5d,0x50b060b600611ef3,0xc160b000b5224b25,0xb660b0b610b0e63,0x95df0b660b60b64b,0x3c1bb1bb110b0e69,0x10b0b10b113c1161,0xb0b10b10b0b14b0b,0xb16f3dfbba95dfb,0xb10e0b3c15e0b10b,0xdf0e0b12e0b4b1e0,0x732e70e13e0b1b95,0x1e73e01e71e0737,0xe70b77022e01e41e,0x165165141404fe00,0x11e01e43e01e11e0,0x1550b51022e0144,0xb0505ee0595df15e,0xb6b48c455f0f4b56,0x110100110b0b154,0x6b0500e5c95df3e5,0xb0b154b6b48c40e5,0x5df3e50110100110,0xe25525b15df1e5d9,0x55220b0b0e2a2551,0x24b25522552552e2,0x6b0e5a2f0df6ba0e,0xbcc55c15dfcc6bfb,0xfd65df6b4b4bf0f6,0xdfa494df6b22385d,0xfa4bacc55a6ba2f0,0xb0b4b6b0e2a22af0,0xc6f0f2266bf0f0b4,0xb4b52255cc4b5ccc,0xa4a42256b05056b6,0x220200210b0b122,0x52e722f95df1e255,0xb228b55a7573731b,0xf56b2231e570e270,0x223556b54b55d95d,0x3221b27727221e73,0x2272770b22a22a32,0xe24b322520e5627,0x26b24b22e95df24b,0x50c40c4152e10102,0x50e105501004e10c,0x4150e101010e50e1,0x5501004e10c50c48,0xf1ec10e50e150e10,0xec60b6f15df1353d,0xa22a60ba61eaec22,0xe626261565661622,0xf265262263e20b2,0xca4f3df195dfa22c,0x253df0a5dffb4dfe,0x3e6025df6ec453df,0xf22e65df0e62a5df,0x2e6eca1a5dfa194d,0xa0e63a5df66ff3df,0x3df9e652e60e2a22,0x4dfc0f0e61e266c4,0xdf60b6125df1511d,0x62260ba6a55a2665,0x262e262610b65661,0xf262664e260b1e6,0xb725df81bb1bb22c,0x6612b12b61545df2,0xb12b2b12b265df2b,0xb662b124f1075df2,0xb1e2bac2b12b12b2,0x11fb2bfb8acbbacb,0x62b66b6b60e2b64b,0x312b2b1332b2b62b,0xe7b2b12b16a5df2b,0xf1325df1bb1a0e10,0x1cb0b10b110d11f0,0xfa0b1220b0b150b,0xe0b10b0b1004dfaf,0xf0b10e0b0d10b222,0xb0e20b222e0b895d,0xcc1a1a60b22110e0,0xa1a55a9e2522e151,0xc214b4b5cc15e21a,0xb1bb4e24b20bae2c,0xf0b661161525df1b,0xe0b10b0b10b765d,0xb104df66bb0b10b1,0x6e0b504df0b10b10,0xb11b95df0b995df,0x60b0b62a5df0b0b6,0xb0b1cb0e0b60b60b,0xe10b10b10b0b510,0xd44994d0f445bb1f,0xa44ad0febd0f8c9c,0xf850dfcd4499aa9,0xf44b1fa9a44a1e9d,0x1df850dfd0fb1fd0,0xf445bb1f831df16,0xb3df449f2df0e945,0xdfa0e98debeb8d94,0xc3df44b1f9eba503,0xfb13df94b3df4492,0x9161df1e9db3dfb1,0x831df9291dfaa5df,0x4450f4c25dfcd449,0xe47f0df95b3df4cd,0x10f10f44ca5df8c0,0xdf1e49490e491e4,0x724df4499492e47f,0x450faf2df94d25df,0x3df96b3df4f93df4,0x4da5dfd11df0e490,0x1f944994410f10f4,0x3df90e4d11df3e49,0xd49449d11df1e433,0xd8ccd8c944944cdc,0xcd8c9442e9cd449c,0x943e9cd44c1fcd8c,0x9c1f448c49492e49,0xdf991f44940e942e,0x91f4491fcd449bf2,0x1f9e4cd4450fc1f9,0x5df48c910f91f449,0xf949410f410f44ea,0x94450f50f490e491,0xcf2df1e91e10f944,0x10f9449294df4499,0x4450f9a03df1e91e,0x994994994991c3df,0xdf10f0e910f992e4,0x91f9910f10f44fa5,0xd5b0e9cd994c4c99,0xf641f64940e94c4c,0xb99aacd946469941,0xe9cd992c2ccd4cd5,0x469941f641f64943,0x64466445b5bcd946,0xb445b9df2df1e93e,0x5b971f1e92e64465,0x4664664664665b44,0x45b5b3e65b0e45b4,0xc44d0f8c5b60e5b4,0x4745df9035df91e8,0xd0f8c1e9eb441e94,0xd0f44eb9449d0f8c,0x41e9eb44eb9eb2e9,0x35df40e94949491e,0x900f44944845df41,0xf4400f8c449ef2df,0x4ebd0f4432feb900,0x8d48c98d00f4400f,0x9498e4b93df48d44,0x4432f32f490e400f,0xf98df53df5b5df8d,0xf4e944945df9235d,0xf8d394df4499ff2d,0xe94498d463df6b5d,0xb3df4432f9c13df2,0xd0e97b5df0e9fc9e,0x3dfa93df443b5df8,0x900f992e499499c9,0x4a45df4335df8b44,0x7b3df48b448a5df4,0xc0e4c21df94c51df,0xe45b1e4ebeb448d8,0x94a2e490f1e4a490,0xb45df4435df8b449,0xb449a5df003df944,0x1dfd13df98b3df48,0xeb443b5df8d1e4f7,0xf3e4eba449944fc,0x1df1e4433dfa0e49,0x5df445b5b4944988,0x634df8c44c45df53,0x4caa4c5b445b1e8c,0xb8ceb0e8c44850df,0xaa5c4c5b5b4400f5,0x43df90f48d8c4ceb,0xb45b45b4a44c2e4e,0x5beb4ca00fa4cfc5,0xdf445b5b45c5b5b4,0xf534df44d45df635,0x4c8d90f90f5c734d,0xb445b4c103dfaa5c,0xf8d9b3df44aa5df5,0x13dfaa5c4c8dfc90,0x5b5b44751df5b4ce,0xf43df90f43b5df8d,0xc2e4533dfa45c4c4,0xfc5b5c4cabb5dfa4,0x4499440e5b5c5b5b,0x5b445bcd8ccd8c99,0xcd8ccd8c94499aa9,0x49940e9aa95b445b,0x9aa95b445b4a492e,0x9445b5b495b5b45b,0x90f90fde0df99449,0xb9203dfaa99de0df,0xfde0df94495b445,0x3dfaa99de0df90f9,0x94994995b445b902,0xfa95b0e45b449a49,0xe5b445b5b99ade0d,0x1ed4df363df65b90,0x3df321df4735df14,0x53df46490df4630,0xe61c5df321df644,0x490df4bb44d93df4,0x143df1e411446644,0x461e4633df1d0e4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 676 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w82,w14,w7,w0,w1,w2,w3,w6,w5],[w82,w7,w0,w1,w2,w3,w6,w5],[w82,w7,w0,w1,w2,w3,w5,w4],[w51,w11,w7,w0,w1,w2,w3,w6,w5],[w51,w11,w0,w1,w8,w2,w6,w5],[w51,w11,w0,w1,w2,w3,w4],[w51,w33,w0,w1,w2,w3,w4],[w51,w127,w0,w1,w2,w3,w5],[w51,w25,w0,w1,w2,w3,w6,w5],[w51,w25,w0,w1,w2,w3,w5,w4],[w51,w17,w0,w1,w2,w3,w5],[w51,w7,w0,w1,w2,w3,w6,w5],[w51,w7,w0,w1,w2,w3,w5,w4],[w51,w0,w1,w8,w2,w6,w5],[w51,w0,w1,w8,w2,w5,w4],[w51,w0,w1,w32,w2,w3,w6,w5],[w273,w11,w0,w1,w2,w3,w4],[w126,w11,w0,w1,w8,w2,w6,w5],[w126,w0,w1,w8,w2,w6,w5],[w14,w11,w0,w1,w2,w3,w4],[w14,w71,w7,w0,w1,w2,w3,w6,w5],[w14,w49,w7,w0,w1,w2,w3,w6,w5],[w14,w25,w7,w0,w1,w3,w6,w5],[w14,w7,w0,w1,w8,w6,w5],[w14,w7,w0,w1,w32,w3,w6,w5],[w14,w7,w0,w1,w2,w3,w6,w59],[w14,w7,w0,w1,w2,w3,w6,w4],[w14,w7,w0,w1,w2,w3,w4],[w14,w0,w1,w32,w3,w6,w5],[w14,w0,w1,w2,w3,w6,w59],[w14,w0,w1,w2,w3,w6,w4],[w14,w0,w1,w2,w3,w4],[w11,w71,w7,w0,w1,w2,w3,w6,w5],[w11,w49,w7,w0,w1,w2,w3,w6,w5],[w11,w49,w0,w1,w8,w2,w6,w5],[w11,w49,w0,w1,w2,w3,w4],[w11,w215,w0,w1,w2,w3,w4],[w11,w189,w0,w1,w2,w3,w6],[w11,w36,w0,w1,w8,w2,w6,w5],[w11,w25,w0,w1,w2,w3,w6,w4],[w11,w25,w0,w1,w2,w3,w4],[w11,w17,w0,w1,w2,w3,w6,w4],[w11,w17,w0,w1,w2,w3,w4],[w11,w17,w1,w2,w3,w6,w4],[w11,w17,w1,w2,w3,w4],[w11,w7,w0,w1,w8,w6,w5],[w11,w7,w0,w1,w2,w3,w6,w59],[w11,w7,w0,w1,w2,w3,w6,w4],[w11,w7,w0,w1,w2,w3,w4],[w11,w225,w0,w1,w2,w3,w6,w5],[w11,w10,w0,w1,w2,w3,w6,w4],[w11,w10,w0,w1,w2,w3,w4],[w11,w10,w1,w2,w3,w6,w4],[w11,w10,w1,w2,w3,w4],[w11,w0,w1,w8,w153,w2,w6,w5],[w11,w0,w1,w8,w2,w39,w6,w5],[w11,w0,w1,w8,w2,w6,w177,w5],[w11,w0,w1,w8,w2,w6,w64,w5],[w11,w0,w1,w8,w2,w6,w109],[w11,w0,w1,w8,w2,w6,w4],[w11,w0,w1,w8,w2,w4],[w11,w0,w1,w106,w2,w3,w6,w5],[w11,w0,w1,w154,w2,w3,w6,w5],[w11,w0,w1,w32,w2,w3,w6,w4],[w11,w0,w1,w32,w2,w3,w4],[w11,w0,w1,w15,w2,w3,w6,w4],[w11,w0,w1,w15,w2,w3,w4],[w11,w0,w1,w143,w2,w3,w6,w5],[w11,w0,w1,w2,w73,w6,w5],[w11,w0,w1,w2,w12,w6,w4],[w11,w0,w1,w2,w12,w4],[w11,w0,w1,w2,w144,w6,w5],[w11,w0,w1,w2,w3,w6,w133],[w11,w0,w1,w2,w3,w6,w59],[w11,w0,w1,w2,w3,w177,w4],[w11,w0,w1,w2,w3,w64,w4],[w11,w0,w1,w2,w3,w70,w4],[w11,w0,w1,w2,w3,w4,w65],[w316,w0,w1,w2,w3,w6,w5],[w321,w0,w1,w2,w3,w6,w5],[w276,w0,w1,w2,w3,w6,w5],[w33,w49,w0,w1,w2,w3,w4],[w33,w17,w0,w1,w2,w3,w6,w4],[w33,w17,w0,w1,w2,w3,w4],[w33,w10,w0,w1,w2,w3,w6,w4],[w33,w10,w0,w1,w2,w3,w4],[w33,w0,w1,w15,w3,w6,w4],[w33,w0,w1,w15,w3,w4],[w33,w0,w1,w2,w73,w6,w5],[w33,w0,w1,w2,w12,w6,w4],[w33,w0,w1,w2,w12,w4],[w33,w0,w1,w2,w3,w64,w4],[w33,w0,w1,w2,w3,w4,w65],[w165,w0,w1,w8,w2,w6,w5],[w119,w25,w7,w0,w1,w3,w5],[w119,w7,w0,w1,w8,w5],[w433,w0,w1,w2,w3,w6,w5],[w178,w7,w0,w1,w2,w3,w6,w5],[w178,w0,w1,w2,w3,w6,w5],[w127,w49,w0,w1,w2,w3,w5],[w127,w7,w0,w1,w2,w3,w6,w5],[w127,w0,w1,w8,w2,w6,w5],[w127,w0,w1,w2,w3,w4],[w71,w25,w7,w0,w1,w3,w6,w5],[w71,w7,w0,w1,w8,w6,w5],[w71,w7,w0,w1,w106,w3,w6,w5],[w71,w7,w0,w1,w2,w155,w6,w5],[w71,w7,w0,w1,w2,w3,w6,w5,w59],[w71,w7,w0,w1,w2,w3,w6,w5,w109],[w71,w7,w0,w1,w2,w3,w79,w5],[w71,w7,w0,w1,w2,w3,w5,w4],[w49,w232,w0,w1,w2,w6,w5],[w49,w25,w0,w1,w2,w3,w5,w4],[w49,w7,w0,w1,w8,w6,w5],[w49,w7,w0,w1,w2,w73,w6,w5],[w49,w7,w0,w1,w2,w3,w6,w5,w59],[w49,w7,w0,w1,w2,w3,w79,w5],[w49,w7,w0,w1,w2,w3,w5,w4],[w49,w0,w1,w8,w2,w64,w5],[w49,w0,w1,w8,w2,w5,w4],[w49,w0,w1,w105,w2,w6,w5],[w49,w0,w1,w32,w2,w3,w6,w5],[w49,w0,w1,w131,w2,w3,w6,w5],[w326,w0,w1,w131,w2,w3,w6,w5],[w147,w7,w0,w1,w2,w3,w6,w5],[w147,w7,w0,w1,w2,w3,w6,w5,w59],[w189,w7,w0,w1,w2,w3,w6,w5],[w189,w0,w1,w8,w2,w6,w5],[w189,w0,w1,w131,w2,w3,w6,w5],[w329,w0,w1,w2,w12,w5,w4],[w44,w0,w1,w2,w12,w5,w4],[w44,w0,w1,w2,w6,w5],[w44,w0,w1,w2,w6,w5,w4],[w44,w0,w1,w2,w5,w4],[w232,w0,w1,w2,w6,w5],[w281,w0,w1,w2,w3,w6,w5],[w281,w0,w1,w2,w3,w5,w4],[w36,w7,w0,w1,w8,w6,w5],[w36,w7,w1,w8,w6,w5],[w36,w0,w1,w8,w2,w5,w4],[w36,w0,w1,w2,w39,w6,w5],[w456,w0,w1,w8,w2,w6,w5],[w21,w0,w1,w8,w2,w5,w4],[w21,w0,w1,w2,w6,w5],[w21,w0,w1,w2,w6,w5,w4],[w21,w0,w1,w2,w5,w4],[w149,w0,w2,w3,w6,w5],[w149,w0,w2,w3,w5,w4],[w75,w0,w1,w15,w2,w3,w6,w5],[w75,w0,w1,w15,w2,w3,w5,w4],[w75,w0,w1,w2,w3,w6,w5,w4],[w75,w0,w1,w2,w3,w5,w4],[w25,w17,w1,w2,w3,w6,w5,w4],[w25,w17,w1,w2,w3,w5,w4],[w25,w7,w0,w1,w3,w6,w79,w5],[w25,w7,w0,w1,w3,w6,w5,w59],[w25,w7,w0,w1,w3,w6,w5,w4],[w25,w7,w0,w1,w3,w5,w4],[w25,w10,w0,w1,w2,w3,w6,w5],[w25,w10,w0,w1,w2,w3,w6,w5,w4],[w25,w10,w0,w1,w2,w3,w5,w4],[w25,w10,w1,w2,w3,w6,w5],[w25,w10,w1,w2,w3,w6,w5,w4],[w25,w10,w1,w2,w3,w5,w4],[w25,w0,w69,w1,w2,w3,w6,w5],[w25,w0,w69,w1,w2,w3,w6,w5,w4],[w25,w0,w69,w1,w2,w3,w5,w4],[w25,w0,w1,w2,w412,w6,w5],[w25,w0,w1,w2,w73,w6,w5],[w25,w0,w1,w2,w12,w6,w5],[w25,w0,w1,w2,w12,w6,w5,w4],[w25,w0,w1,w2,w12,w5,w4],[w25,w0,w1,w2,w3,w6,w5,w314],[w25,w0,w1,w2,w3,w6,w74,w4],[w25,w0,w1,w2,w3,w311,w5,w4],[w25,w0,w1,w2,w3,w5,w4,w314],[w25,w0,w1,w2,w3,w74,w4],[w19,w10,w0,w1,w2,w3,w6,w5],[w19,w10,w0,w1,w2,w3,w6,w5,w4],[w19,w10,w0,w1,w2,w3,w5,w4],[w19,w0,w1,w2,w3,w6,w5],[w19,w0,w1,w2,w3,w6,w5,w4],[w19,w0,w1,w2,w3,w5,w4],[w90,w7,w0,w1,w3,w6,w5],[w287,w0,w1,w8,w2,w6,w5],[w287,w0,w1,w8,w2,w6,w5,w30],[w17,w7,w0,w1,w2,w3,w6,w5,w4],[w17,w7,w0,w1,w2,w3,w5,w4],[w17,w7,w1,w2,w3,w6,w5],[w17,w7,w1,w2,w3,w6,w5,w4],[w17,w7,w1,w2,w3,w5,w4],[w17,w34,w0,w1,w2,w3,w6,w5,w4],[w17,w34,w0,w1,w2,w3,w5,w4],[w17,w10,w0,w1,w2,w3,w6,w5],[w17,w10,w0,w1,w2,w3,w5],[w17,w10,w0,w1,w2,w3,w5,w4],[w17,w0,w1,w8,w2,w6,w5],[w17,w0,w1,w8,w2,w6,w5,w4],[w17,w0,w1,w8,w2,w5,w4],[w17,w0,w1,w15,w2,w3,w6,w5],[w17,w0,w1,w15,w2,w3,w5,w4],[w17,w0,w1,w2,w12,w6,w5],[w17,w0,w1,w2,w12,w5,w4],[w17,w0,w1,w2,w3,w70,w4],[w18,w7,w0,w1,w2,w3,w6,w5],[w18,w7,w0,w1,w2,w3,w6,w5,w4],[w18,w7,w0,w1,w2,w3,w5,w4],[w18,w0,w1,w2,w3,w6,w5],[w18,w0,w1,w2,w3,w6,w5,w4],[w18,w0,w1,w2,w3,w5,w4],[w16,w7,w0,w1,w2,w3,w6,w5],[w16,w7,w0,w1,w2,w3,w6,w5,w4],[w16,w7,w0,w1,w2,w3,w5,w4],[w16,w10,w0,w1,w2,w3,w6,w5],[w16,w10,w0,w1,w2,w3,w6,w5,w4],[w16,w10,w0,w1,w2,w3,w5,w4],[w16,w0,w1,w15,w2,w3,w6,w5],[w16,w0,w1,w15,w2,w3,w5,w4],[w16,w0,w1,w2,w3,w6,w5],[w16,w0,w1,w2,w3,w6,w5,w4],[w16,w0,w1,w2,w3,w5,w4],[w7,w10,w0,w1,w2,w3,w6,w5],[w7,w10,w0,w1,w2,w3,w6,w5,w4],[w7,w10,w0,w1,w2,w3,w5,w4],[w7,w10,w1,w2,w3,w6,w5],[w7,w10,w1,w2,w3,w6,w5,w4],[w7,w10,w1,w2,w3,w5,w4],[w7,w0,w1,w8,w209,w6,w5],[w7,w0,w1,w8,w39,w6,w5],[w7,w0,w1,w8,w6,w79,w5],[w7,w0,w1,w8,w6,w64,w5],[w7,w0,w1,w8,w6,w5,w59],[w7,w0,w1,w8,w6,w5,w109],[w7,w0,w1,w8,w6,w5,w30],[w7,w0,w1,w8,w6,w5,w4],[w7,w0,w1,w8,w5,w4],[w7,w0,w1,w106,w3,w6,w5],[w7,w0,w1,w32,w3,w6,w5],[w7,w0,w1,w15,w3,w6,w5],[w7,w0,w1,w15,w3,w6,w5,w4],[w7,w0,w1,w15,w3,w5,w4],[w7,w0,w1,w2,w73,w6,w5],[w7,w0,w1,w2,w155,w6,w5],[w7,w0,w1,w2,w12,w6,w5],[w7,w0,w1,w2,w12,w6,w5,w4],[w7,w0,w1,w2,w12,w5,w4],[w7,w0,w1,w2,w3,w6,w421,w5],[w7,w0,w1,w2,w3,w6,w177,w5],[w7,w0,w1,w2,w3,w6,w5,w94],[w7,w0,w1,w2,w3,w6,w5,w133],[w7,w0,w1,w2,w3,w6,w5,w80],[w7,w0,w1,w2,w3,w79,w5,w4],[w7,w0,w1,w2,w3,w64,w5,w4],[w7,w0,w1,w2,w3,w5,w4,w80],[w7,w0,w1,w2,w3,w5,w4,w65],[w7,w1,w8,w39,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 676) (nx := stop_x_7) (decHints stop_P 18792 [0xd4f1af9bf6f1b1b1,0x2f52f52258062f55,0x40401b1b01b1b01,0x61009b6b001b3df0,0xb7d045f1e40050e0,0x452252082e07d0b0,0x500b3fb3f45f0e04,0x1b050e043f3d0405,0x3df0040401b1b01b,0xcb3df6009b6b002b,0x22f1e41e0fb3df50,0x12f20e57d0b0b7d0,0xe044e2f081e0522,0xdf040e0535f5522f,0x5005b3f3e0d3f771,0xbd12df31b1b23210,0x7070570021222df6,0xb50e1b2f53f77225,0xdf2b510c551f51b1,0xe10e53350d155542,0x14b1d144b51f4550,0xf110d14b00515005,0xf0e50b51154b5553,0xe2fdfd2260e25524,0x2df0e230e2a0e2a0,0xdf4b1e2fb4b1e2c4,0xb2255f6e252e2152,0x57b2f7a7a11f7e20,0xa55a272e270b74b7,0xb524f4b1e2a0b0ba,0x21e03e24b2e254b0,0x40e01b00caf21e03,0xc62df2e032e040e0,0xf62df61e0fb4b1e0,0x5220201e252e20e0,0xb4b1e01e43e00e2,0x1e42e094f2e04b0b,0x72230e23e04bee0,0x72df2e20222e0202,0xe073e2005e2722b,0x400472e22e7002e7,0x20550551e25b45b4,0x1b101b101e272020,0xe011006b13e04040,0x1e01e10141410010,0x100110e01417221,0x1b701b7010010017,0xdf1006b6b3e04040,0x70747471e01108e2,0x1e05770e2776b70b,0xb2e01001e70e0747,0x3df73b3b010e0176,0x2e03b03b073b3b44,0x710e01123b103b3b,0x7216b0e171700171,0x10071710e72211f2,0xb140041270e2772e,0x6b0b09bf17227145,0x7726b21094f20770,0xb1b01b1b1e0331e0,0xb3df0e030e040401,0x10e061009b6b001,0x82e010b0b1011e40,0xf97f10e044722720,0x63f104055070097,0xb1e0331e05006bf0,0x30e040401b1b01b1,0x9b6b002b3df0e0,0x1e00c3df50bb3df6,0x5757d0b0b7d071e4,0xa1df082e072284f2,0x7005b2f5570e0449,0xf3e034f051df0400,0xe050e0051df5e01d,0xdb1e040e040e01b0,0x141ae0611e0014df,0x5150d6e063f02e14,0xe00b01e45e014411,0xe01b0e059e051512,0x114df2b1e040e040,0xe04df57e07b61e0,0x7d96f73f7d1e40e,0x2e0524f1e51e034f,0x2e01e41e01e409bf,0x5ee00e5a6f5500b,0x25232672a2a21b72,0xe2c14df4b226b4b2,0x4a7270e20e707071,0x2202002170b1227,0x4e255f0e2750e255,0x2df71e262e2752df,0x2832df732df1e265,0xb4b1e2322a0e2a0e,0x232e2052df4b1e2f,0x1e31ea6e20b2236e,0xba1e33e24b0b0b4b,0xe232e23e31e2a0b0,0xb51f4b9b9b4b0e14,0x1551fb334b84b0c4,0x10c4b51f4b2b4b1e,0xbdb4b0d14bdbdb4b,0x44f880e14b4b12b4,0x1e4b1d2b4b114b2b,0x44b9bdbdb4b4bf7f,0xedb4dbdb4bd1fdb,0x11cbdb04b0dbcb4b,0xe10c10c2e104b04b,0xbdb154fdb0d11db0,0x10edb114b12b2e1d,0xb141f41f11edbd1f,0x4b2e10e4b2b4b4b2,0xb4b4bdb1dbdb1db1,0xb2b1f2f2b41f4b1d,0xa0e2a0e2332e22b4,0x7e24b0e24b0e2322,0x31e2322a0e2a0e23,0x5e24b0e24b0e2e3f,0x3e274b74b1e37a7a,0x9e23e31e21ea1e3,0xf1b260182df55013,0x2c8553d4f07f9b78,0x107570130f5f64f5,0x536f9b78f31b2325,0x81c5e306fb4f5225,0x38145f8116b8188b,0x6b8336b778b3320e,0x7e51df6b78b73383,0xcbc6e316f3b6f33,0xb819b0c80e3b0df8,0x2fc93df813d180e9,0x8bc1e3d6f31843f5,0x84b9b9b89b83b0df,0xe3d6f0e3864f83d,0xaf89b80e3b0df8bc,0xb4f83d3d818f08f2,0xdbc3b0dfbc1e33d8,0xd1e33dbc3b0dfbc3,0x6e3e6f365f3e31e3,0xf86b86b0e388b88b,0xaa3df38862f87d0d,0xb6b332233a8b8a33,0xe3228322c8284b4,0xb337b5f6b71e38b7,0x85e30af3f9f6b778,0x131df8a2e3aa3df3,0x322c8284b4b9b38a,0xf9b880e3131df80e,0x6f9b3131df0e38b5,0xdf3f9f3e3c4f833d,0xf861b3f41f41fba3,0xf74fa33668811812,0xf9b4b4b9b3b6fa74,0x282c5f5f2c5822b3,0x4c1df80e287c1df2,0x6f0e374f74f3c1df,0x3d806f8b3f3db3fb,0x4fbc74f3fb1dfabf,0xf3e365f9b3b3fbc7,0xc7e39b17f1e9b3bb,0xca3df30af3874f8b,0x12f86b3f80e9b89b,0x80e74f8abc0e36c8,0xb9b4b89b9b316f3a,0x212f2848f38f9b84,0x380e74f8bc5c1df8,0x8f58f89b89b16f3e,0xb74f2e328f884f86,0xb3374fbc74fbc1e9,0xf9b1e388f3e3e6f9,0xe2333e23221e9b83,0x1e77e21e71e31e78,0x3f02fe21e75e21ea,0x1ea38e233e233e2e,0x1ea1e37e21e4b1e3,0x33e2306fe23e35e2,0x31ea6ce263e20b22,0xe22c22c0e21e4b1e,0x3e2a2a0e21ea1e35,0xb24b8e23230e23e3,0x3e3f3a2a20e38e24,0xb0e2624bcb2cb4b2,0x4b9b1e3a74f74fa7,0xfc6f2298f3af9b4b,0x3a22a9ba4ba1e326,0x22cbf4b332227f4e,0xdf05500506309b4b,0xdff12df6b11b2182,0x5ffbf552c8553322,0x2510705700201307,0x531e12df6b131b23,0x1313005f4f117225,0xdfdd0df4150030e,0x10e05150051e1436,0xe1642df1e15154e,0x33150e130e13350d,0x151e1552e1dd0df1,0x21312211a8f5151e,0x72c2727255737612,0x210b20b72682df72,0x1a50e2ab7b722121,0x135312c5a12c520f,0x1fb4b2c12c1742df,0x1237f42df0d2c14b,0x1f4f18b1a33110e2,0xb2c112122c2c2e15,0x22a10b0b120f55aa,0x5225111f0b5a8f1a,0x72c222c0b1222c11,0x32a2a20e37566226,0x624b0b20b0b23323,0xdf2c7572c2c560e2,0x2aa2c520f2ca5722,0xd0b4b54b0b2c50e,0x3a20f20fa331e233,0x222c2c0d0b0b0d1e,0xa20f0b0ba1e32c2c,0x2c0b33222c4e3a22,0x304fe215e22c0b22,0xe21229e14e217e2,0x14b1e11e21e1a55a,0xe1313db14b215e2,0x1db1811e0c12b313,0x2b12b5e12b662b1e,0x132e133134b4b1e1,0x10d1e10c13314b0e,0x12b1e12b1e14af2b,0xe14e311c8f2b16b1,0x131a18b1334e1772,0x212217112c11222e,0x1df110e318b1dcf2,0x18b8b1e1d8f1e1b4,0xe31e76e36b4e13e3,0xe30e71e16b0e713,0xb171373a7718b771,0x2df72127716b1714,0xe12e37318b7717a3,0xb6b11e3717157f71,0x16b1cf17e31e8b16,0x10e2172125126b6b,0x2df331a1a12217e2,0xe23213210e21e152,0x22e1517af1a1a210,0x6f210e22c217210e,0x824b1a22a2aa3e24,0x12121128223cf22c,0xe7e5f0e7226b2122,0x7727727c6f272720,0x10e27272211216b2,0xf7313771a7718b77,0x776b1714b171622d,0xf1df7718b771a7fd,0x4b1716b1717c771d,0xa270e2a3ff8f0e71,0xaf1a22a1a4b18ba8,0xf182256f16b4b4b8,0xdf6e25226b4b2209,0xf151a1a100fe2f33,0xf0e2722c0e21e195,0xe210b0b1a55a246,0x702df11e2a0e2a2a,0xe22c22c0e214b0b5,0x210e24b24b0e27c4,0x27272713dfe5f76e,0x27272043df72726f,0xb7e8f77c7a78b71e,0xa7cafda3ff8f6b74,0xa22a31fa4ba281df,0xc31f4b4b802df31f,0xb225cf4b7c224cf7,0xe0df80c0c8e331f4,0x110c88e0dfab0df8,0x81e154f44fa93df8,0x3131163f53fd93df,0xbfb8188e0df80c1e,0x12df331fbf8114b6,0xdf0c8e0df10c0e38,0x14af1422df0e18e0,0xe3e01df0e1e01df1,0xe0df110c0c10e310,0x2df3e31e11e310c8,0xe3232321e39cf391,0x1df8a4e3aa3df375,0x2c8284b4b9b37a03,0xb871e3031df80e32,0x9b3031df2e38b5f9,0x23237f81133812df,0xf41fba3df374e323,0x70e17b2f7616bf41,0x131a86f86fa33ab6,0x5f2c58226bf10b0b,0xf80e28a5f2282c57,0x386f86fb02dfc02d,0xf4f76bff0f6bf10e,0xf37af11612dff0f7,0xdf1386f8b86f8b86,0x6b9b3b12df3e3912,0xe39b1022df16b9b,0xe378b78b4e322e32,0xb6b9b76bca3df373,0xe36c7b2f766bf79,0x9b373a80e86f8a8b,0x2df9b84b6b4b89b,0xd02df8235f287cfe,0x73e3786f8b86f78b,0xf78cf512df76b76b,0x8b86f2e3df1df7b2,0x86f8b86f8b9b6b6b,0x3c12df3e39cf9b33,0x29b6b9b6b9af9b1e,0xf45536300233b326,0xb0b11b001b42c20,0x20ff0fa550e10011,0x332aa20f20f352df,0xe22c3233210b0b12,0xb5110e51b1b331b0,0x1b722df1b2c110e1,0xb4e3df252352e21b,0xdfa22eb5e2eb0e20,0x3a5f1ea452dfac22,0x22c0e210b0b16af3,0x2df1ea1210e23273,0x24b0b0b4bd8f5561,0x214e22c22c2c270e,0xb24b822df2aa246f,0xeb4e2124b4b222c1,0x2721b1b731b37226,0xb725e3df7273af27,0xd6d72272eb27eb2e,0x4fd22df04faa0e26,0x4fa04f04f552df0,0xf31b31b7cf6cfbda,0xd1e4bfdfdbf1df67,0x4f8b04f7aa0e7fdf,0xe1b78cf512dfa70,0xfd70e4b7fd6b57f7,0xa3ff8f7722aaf272,0x22afca4ba04fa1ba,0x1bfd4b4b922dffda,0xacffd4b1b22a22df,0x7f3dfce2fd4bfd22,0x19f0ea77faa00fe2,0xe24b0b0b4b85f55,0xa55a246f0e21b22c,0xb3e2a2a0e2a0b0ba,0xb0e254b0b5e22df4,0xb0e24b24b6e22c21,0x2a2a231b23fd7e24,0x8f3df032df21b98f,0x2df22aaf224b24b2,0x4fa04f29f04fa33,0x4bfd2cf1b1b112df,0x1ba31fa3ff8ffd4b,0xfda22afca4ba04fa,0x22ccf1bfd4b4bbcf,0xbfd22232dffd4b1b,0xd14b81d80c88fd4,0x1d811e81e1dbdb4b,0xc8110e81313880e1,0x14b33fb5e4b1d880,0xd32df81d34b13155,0xb181e180c80c10e8,0x10c4e14d1886681d,0xc1e183e1422df82e,0xb1fb181e1810c110,0x8134b131e131313f,0x8144b845511f32df,0x10050d14b500514b,0xb5115131354b583e,0x5354b15150b4b554,0x50e1355042df1e53,0x51e140c8415335,0xe17c18100500e15,0x151e10d11552e10c,0xf151e1510c110c0e,0x2df50e131313e32d,0x84b2e3150e131114,0x11e31e11e31e184b,0x1e10e31e11e3135e,0x12e35e13135e11e3,0x4b51f4b0e33e11e3,0xe3141f4b41f1d12d,0x24f5042df5610d13,0x12d660d4b52e10d1,0xe3912df32e14b0df,0xd1a8f1142df10d11,0x11511e22df822df0,0xd11e312d0d1702df,0x52d0d12d54b0df52,0xd10d10d134b351f5,0xf1df1d150d10d10,0xb0df4b0df2d00fe3,0xf604dfd32df0d2d4,0xfcf60d3e30df2ff7,0xf4b0df2d7becf24f,0xc8ff32df0d2d4b0d,0xcf922df1e39cf30d,0xd802df8af24ffcfb,0xf2d1e30d2d4b0df2,0xd3fb34b0df2d4b0d,0x3f0cf0d442dfbaf0,0x21242c20f4151e39,0x2e15005313002003,0x1321213220f1e100,0x1511551e151e150e,0x223211214b0e10d1,0x711742df53e15113,0x700200725272c747,0x110b710e70e0750e,0x125327231c70e100,0x55a7117750b71577,0x255210b50e11c51c,0x5e32df153370e253,0x77842df751177551,0x70e230e232727232,0x5f22722eb0df2272,0x772371e373e27225,0x10e2aa27aa7270e2,0xe27272c270e2170b,0x24b24b4b22332334,0x3778b2778b20e32e,0x6b232233e3f3220e,0x272eb0df2776b277,0xe71e376e32e7255f,0x7a78b2e722032df2,0xe2a22a6ba4ba1e37,0x1e2776b0e74b0e70,0x42df4b3224e347f7,0xe2663e2326b4b22a,0x1a5f65e260e20b31,0xcf0e25523b12df15,0xe2a2552a3a55a23,0x230e214b0b550d15,0x320b0e3230e23233,0x4b255231e22c2332,0x756622a2a20e32e2,0xdf060df7942df22,0x4b23322327f32206,0xdf0e2624bc0f2c0f,0xfacf0dfcf0dfa060,0xfbe1df5757cf212d,0xf1e3c12df373f1d,0xccfa22dfc0f4b4bc,0xcf0df5aa4cf56f22,0xdf2e3cf0dff1fa5,0xe2a22ac0fa4bacf,0x4b5baf0db32dfc0f,0xb6e30d5fb4bc0f4b,0xb42df4b330e23234,0x1e242a252c0f4b22,0x500200e235200200,0x531b0e20024b20b2,0x5a55a25225d12df3,0xe214b0b550d1522a,0x2df0e251e20b0e55,0xb20f2c44b0e522c4,0x2c05052c4b42c2c4,0x51e11e0b11814df,0xe12df10c10c2e105,0x1552e10b10b0e151,0x10b0b120f550c51e,0xb50d154b4b51551,0x3e11e515511360df,0xf42df2c2c515110b,0x14df6e25222c52c1,0xa1a6ce263e20b22a,0x2c0e22e151022df1,0xb0b1a55a215e22c2,0x11e2a0e2a2a0e210,0x2c22c0e214b0b50d,0x1e24b0e24b24b6e2,0xf2cccbf2a2a20efb,0x24df4b2b14dfa42d,0xfa7b0e2624bd7f25,0xccc9afa531df531d,0xfacf0d4b4b0d1cfc,0xacca5cf09f22232d,0xda22a0da4ba531df,0x2dfccb8f4b4bbaf0,0x2522fbfb4bcc22b4,0xdf20200e240e2a0e,0xe210e20b0e2c14,0x51222df1a1a2e202,0xb0b1a55a216e22e1,0xe214b0b50d15e210,0xe213e2152df5e21a,0x29e133e200e2020c,0xe21e1a55a236e212,0xe212219e214b1e15,0xe37a7a3de238e23b,0xa1e3237e274b74b1,0x79e21ae23e35e21e,0xe29e79e272276e2,0xa0b0baa55a5e2327,0x42df4b3e27270e2,0x76e27230e254b0b5,0x72c272720e7de272,0x26d0e710b2772772,0x22e1717171770e21,0xb18b55a71222c70e,0x22a8b77171a710b0,0xdf716b0b5142df1a,0x6b15225377131842,0x2c0b222c14b17171,0xe270e2722311e237,0xe270e270e270e270,0x29e711f2e263e270,0xdf27231f270e2323,0x272e2725ea2e2332,0x2e2721e4becf4b1e,0x6e278e272e272e23,0x71717177bae27227,0x1f272e2aaf2722e1,0x2a2e210b0b1a55a3,0xb5fcf15af2a2e2bd,0x2df2d42df2e214b0,0xdf24b4e23232e2e4,0x213e2fb24b2e2252,0x200e270e270e2320,0x200e210e270e2720,0xe22e171717172e20,0x1e272e216611e616,0x5e212e276e211e61,0xe210e234e2752df,0x10e210e252240e25,0x1002e10e0221e022,0x21e140042e20022e,0x2022e0510112e200,0x22caf2003e20020,0xe250e230e210e20,0xe02210e250e27224,0x4b70057a740e0221,0xb440042e200270b7,0xe0550552e2002a40,0x2003e20022020222,0xcaf020032e02239f,0x50424255252c200,0x40e025e060b2552,0xdf61e0fb4b9e040e,0xb0b61e01e45e0e62,0x52204fe01e47e060,0x200102250255e23,0xb61e01e4001020e,0x62df2023e020260b,0x62df23e02004400,0x27c8e0420020e0,0x237c35220e04b002,0xc6f2237ba0dfe4f2,0xe742527c522726f,0x7c2001256b26b52,0x11df7811df8b470e,0x4b677c81e07c7448,0xf52dfdaf66b4b74b,0x811df8b811df741b,0xf74b76b7c7007c87,0x4094f0e0f52dfda,0xc7c400431f44b440,0xe0262df007c4b07,0x31f4b00362df4b7c,0xb02250251e2353e2,0xdf4001b020e0200e,0x61e01e4172df4862,0xdf2023e020260b0b,0xe023e0200440062,0x28e042002062df,0x522356eb222e04b2,0x522598f3af2231b3,0x21b521b1b542521b,0x440e01b200eb25eb,0x272dfa7f962dfa7f,0xb1bbd4a7f4a7fa7f,0xd1e4b6fd1b1b1e01,0xa7f47cf52dfdaf6f,0xbfd1b1b001b1b41e,0xaf0e0762df0fd4b4,0xfc44b44004f52dfd,0xf001b4b01b1b4004,0x2dffd4b1b0e0562d,0xe232e2fd4bfd0066,0x2e0200e230e22e01,0xb0b61e01e422e02,0x201e45e022e0206,0x22e0204fe04022e,0x23232332327f26e,0x3023c0f23323303,0xdf4b51dfb51df432,0xb4bc0fe52df00462,0x262df00562dfc0f4,0xf4004c0f44b44004,0x300c0f4b0a62dfc0,0x5c0f4b00b62df4b3,0x42c0e5445515152c,0x61e01612e6166564,0x6006420f20f40e01,0x646440041e56003e,0x6606654450e4004,0x3e600661e0562e,0xe252e20066e62df5,0xe060200e26220201,0xe61e01e46024e022,0x201e45e022e0201,0x22e0209fe04022e,0x252cc525cbf21e06,0x26a4f2cc52fbfb54,0x51dfa51df47b2006,0xdf64b4b6cc00cc4a,0xb44004362df00662,0xcc60cc64004644,0xfbfb4bcc0e0b62df,0x52070424255272c2,0x32e039f02060b25,0x70b761e074743e03,0xe042e0401e48e020,0x52e2be04b2e0607f,0x24e00e25220201e2,0xe074743022e039f0,0x3e0762df070b74b1,0xbd042e01e42e07c,0x62dfce0d52df042e,0x72df064e034e0d,0x1e134b0e0fb04b2e,0x8e71df4b2b844b38,0xfb4b31db4bdb8314,0x4b04b11fb804b08,0x72df82e10c10c2e1,0xe14b1182e12b813,0xc0d12b882b1dbdb,0x10e4b80c4b4b2b81,0x812b81db81db4b2e,0x2b0d4b1db84bdb4b,0x4fe12b4b2b1472df,0x4e36e18b115e3130,0xb1e11e31e188b88b,0x6c15e31e13e32e18,0x16c16c2e16c6c16c,0xfbf0dfbc1e36c31e,0x1cb9bcb9b1bcbf0d,0xe10ebf0df1bc1e3,0x313c3c11e313c13c,0x25b0e210e230e25e,0xe210e2521e02240e,0xe022020e030e210,0x43e201022e1002e1,0x10112e20021e1400,0x22020203b002005,0x3200223b2003e210,0x1ab150e352126652,0x170054411df54335,0x841e0305033516b5,0x880b0b1d584411df,0xe50e28523b05022,0x58b3f88005411df8,0xdf3d5411df2e5b3f,0x205772df501e5672,0x40e25b0e230e210e,0x210e250e2721e022,0x5b40e022020e030e,0xb00221e0b500545b,0x25b45b440042e23,0x3b00200550552e20,0x3b2003e200202020,0x112031221120e022,0x1271270027272712,0xb12e010100e20e01,0x20b72df21203b103,0x21272e1007171711,0x17227145b1400411,0x2712211020705505,0xab170e372620e723,0xb71700571c743371,0x1c841e0307033716,0x287200210b0b0e14,0x576b710011c1e70e,0x872df151c57110e7,0x13507972df700e15,0x44181df0e544351e,0x551e05511db0e511,0x140e031050e03351,0x11500872df52e10c,0x40c0e1511515000d,0xb55454100140041,0x5051e0515110015,0x7320051a72df5001,0xdf70039f27272372,0x200327cb2cb72614,0x6b700972df75b743,0x43b3b003b3b70b7,0xd3b003b5b45b440,0x3b2e011f0b0a72df,0x616116163b3b003b,0x16b1c2f11ccdcd1c,0xf2e0345f0bf3181e,0xdf0e181000e1341d,0x1e1c72df151e1341,0xdf07a0df40c01e6,0x9b9b6c6c100c47a,0x306c49f03c13c19b,0x40e03543f0e93df5,0x10b0e6c141e7a0df,0x72df5516c149f00e,0x10e7a0df145564fe,0x1561006113c13c0e,0xdf41001143c11fbf,0x1513c11001547a0,0x406101006c1082df,0x1100c2f10030040,0x1e40050508a3df0,0x1e51011e01e1011e,0x101015000e10e041,0x404066011010e03c,0x4005050e09b60100,0xe56061e01661011e,0x4055006610e0441,0xb7a3df1b260e03c1,0x552c58551b6b3df9,0x16b11b260e72df50,0x66066015151551b,0xe40e0531e08a3df0,0x41e560660b0b6081,0xc04055006c880e04,0x4066026050e049f6,0x9b6b009a3df0040,0xfb3df5007b3df60,0xc72df1e40033e030,0x2c5f5f1e560b0b60,0xe044d72df082e05,0x40e0575f55c72df,0x60056c3e0082df6c,0xe0600cb61e0662e0,0x2df2e062e040e040,0xe4611650e053e079,0x6e014142e63e0101,0x69e01e45e0151506,0xb13e010106106100,0x30011004e2df1006,0x23e10141410033e0,0x10e01411e057122c,0x10e00e12e0100117,0x10c062e130316c00,0x3df1e1011df0df01,0x11301103c1e106a,0xdfdf0df40e03163f,0x110482df04e14df0,0xdf1e15b4f382df5,0xdf4100ae106e1df,0x1159f03e100154df,0x10610111e0112e0,0xe09b1010e010e01,0x2e01e1011e400101,0xe10e0411e5101,0x5100100110401501,0x3df9b7a3df31b232,0xf10572525510304b,0xe0660663e010382d,0xe40e0533e08a3df1,0x41e510110b0b1011,0x405501006c810e04,0x1e0500100482df10,0xe04040660261e033,0x9b6b009a3df0e030,0xc3df5005b3df600,0xb1011e40033e0300,0x72c206f257510b0,0x510e044282df082e,0x59f104001005f4f5,0x10e010e015c2f3e0,0x105e10e01003ee0,0x101e45e05e1012e,0xe060e05be01e12e,0x214df7b1e040e04,0xe0e04df59e07b61e,0x59f02e141437e031,0x13e01a8f51551e0,0x7b2e01e41e01441,0x10e01ee05517b51,0x1be0610010e010e,0x5e1016e0106e10e,0x19e01e17e01e45e,0x70171030a58b522,0xb556b4b0e5335331,0x78b7322377814df6,0x7724b750e7050e70,0x2170b122748b0e72,0x7556b22550220200,0x5015152277682df,0xe10e3150e1030331,0x22311f14df0e19b3,0xe150e1500e101c13,0x1c51c41c41521120,0x2201210e0521e122,0x33515111e2150e10,0x154b13e2a520f51b,0xf4550e1010322355,0xb0b12220f520f420,0x2204a0df28005210,0x1e0551e215eaf150,0x66003300211e023,0x3050e0106b2e0404,0xb0b7d0882df1e400,0xc4f20e52082e07d0,0x97f882df0e044522,0x2f040537f550097f,0xb3232552e0982df4,0xa82df5055252511,0x211e0231e0c4f8,0x1012e01010610033,0x1e1011e4003010e0,0x10e04172272012e0,0x11040115101000e,0xe010e030e010010,0xbe010e010e010e01,0x8e16e0105e130e01,0xe01e12e0101e45e0,0xe205025252321019,0x10e230e250e20300,0xe2121e10104e212,0xe0521e122a5a4a4,0x12e2150e102200e2,0xb651df140b66122,0x4df106010b0b410b,0x21cb50b0b7b0b131,0x10b0b51d7f20b0b,0x82df1bb1bb0b100b,0xb0b67b10b161161c,0xb10b10b0b14b0b10,0xb0b7b1651df66bb0,0x10b667b15e0b7b17,0x60b60b64b0b60b0b,0x60e10b1e7b17b7b1,0xb0e644660b0e60b,0x626cb5660e00e644,0x4661e00b0e6a4f26,0xe600646e0df6e0df,0x54b0e0b5660b60b1,0x40b60e40040b000b,0xb0e64004540b4664,0xe00b006600e61e07,0xc51e6692df0b2e60,0x1e646644e60b66c,0x46e0df6e0df42e60,0x454b4b560066006,0x61e0544b4400440,0x1e41e6066cc0606,0xcb0604e62e06006,0x62e062e01e46062e,0xf2e0192df054b1e5,0x402e42e042e0f82d,0x64e0492dfee042e0,0xb60b063e06600600,0x6cc57b7b640b6460,0x4cb600cb0b6e7f0b,0xc00cc46e0df6e0df,0x92df5b8f4b4bcc5c,0x4544b44004faf002,0x69f00cc50cc5400,0x1e646644e6cc0e,0x64951df951df42e6,0xdf360df56006600,0x60df440044004536,0x92df0606061e0543,0x40e040e01b0e0668,0x28e0611e0cb0b9e0,0xdff0f3e01e430e0,0x1e51e0f0f5a0df5a,0xfe01e41e02e42e0,0xe01b0e051e01e50,0x61e0cb0b9e040e04,0x331e0180df21e07b,0xa0df89f3e01e45e0,0xe1df1e589f5a0df5,0xf5502fe06e48e05b,0x9b11054e00e55a0d,0xc0e10c3e13311cb,0xc1613154f0e13be1,0x990df1c92df111e0,0x12b08fa92df2b5e1,0x10a2df4e10c0e10c,0x14af0e12b6e13c0e,0x12b0c0c2b4e10c1e,0x3631db0e1b92df7e,0x3e0dfdb3e0df1db1,0xb60e1613c0a2df11,0xe0df3e0df0c1db1d,0x3c1dbf92dfdb10c3,0x18fd92df2b13c3c1,0x13c1db3e0dfdb12b,0x2b0c3e0df2b10c3c,0xe92df3c1db1db2e1,0x31df142b6612b3c1,0x2b2b7b2b1412b2b3,0x2bcb1302b601cbcb,0x2b31f2f1e2b1332b,0x1bbc04df102b012b,0xdf2b67b12b1611bb,0xb12b61e92df2bb92,0x11a2df1c8f2b10e2,0x2b7b17b2b7b1196f,0xfbb331dfbb2e2b66,0xb17b7b12b7b6331d,0x60e2b7b17b7b17b7,0x6b9e162b62b62b2b,0xdfdb4e1db7e135e1,0xc2e1db66dbde10a2,0xdf1db182b2b81e10,0x12b7e168686e1990,0xe1db0e140e13133e,0x102e1301101cbcb4,0x8fe131db0e130e10,0xe2b1e11edb0e1db0,0xedb4e1db5e1db111,0x4df0e2b0e12b111,0xdf2b44d53df0e2b1,0xcb2b0e0442b2b2c0,0x7b7b337b5cb2b1e0,0xdf2c0df40e632e6,0xb62b7b2b7b7b642c,0xb52b2b009a2df2b7,0xdf00da2df50cf0e2,0x47b6442b7b444a2,0x2b7b64004542b440,0x7b63b2df2b7b7b56,0x60e07b7b66dd57b5,0x2b002b002b502b50,0x2dfdb0b2dfdb0e60,0xb00cbdb4dbd1f47a,0x667b57b60dd06cbd,0xdfdd42c0df2c0df4,0xdd56006dddd00aa2,0x54dd4400440045dd,0xdd50dd50dd007b0,0x7d2b7d2b07b6dd06,0xe57b2e07b4e01e4,0xba2df01e460600e6,0x1df1e57b2e07b2e0,0xa2df2e0ea2df050f,0x2e0402e42e042e05,0x63e07b500506fe04,0x48a2df2b1b2df2b0,0x2b00cb2b42b2c0df,0xe7b57b7b2bdd5cb,0xdfdd42c0df2c0df4,0x3f0edd5dddd00ca2,0x46a2df00fa2df59,0x50dd5400454dd440,0x7b7b50dd00dd00dd,0x215b414004411ab,0x22e100ab722720,0xdf0b02c2df112272,0x21200202072e0e41,0x75b0b21df23b0272,0x722745b45b400447,0x6b7001c2df3b003b,0x75af22b21df770b7,0xff41df3b3b003b3b,0xdf70f41df0b03c2d,0xf272e0d52df20b21,0x3b3bb21df72e41d,0x4003bb21df23b3b0,0xac2df1b06c2df1e,0xdf2e060b0b63d3df,0x35262a41df360a41,0x8c2df3e06c2df443,0x6b00110e04040040,0xf1e01070e071e06b,0xf1e4005052e0121d,0x3df0bc2df1b07c2d,0xf2ec2df360b0b64d,0x1b0cc2df3352060d,0x9c2df3e07c2df44,0x10e04040043f1df5,0x77006b6b00dc2df,0xf50e0221df3e0110,0x5005371df1e0e52d,0xe0202e10141410e0,0x1b013310e2132013,0x11001e10010141,0x101e10019e040041,0x10e0110106b0100,0x17c7747718b7711e,0x17b2773161710b17,0x18b77171b7733772,0x71771772e170077,0x41e7146b1400410,0xc707706b6b07c140,0xc2df17716b712e07,0x1142e00e16b6b00f,0x13e0110e2113e010,0x136010e01e10e014,0xe0400410011b0131,0x6b0100101e10019,0x33b311010e01101,0x72e17c1e718b711e,0xe07017721143df27,0xe07017718b71770,0x1b7737717732e177,0x40041e7146b14004,0x7c707706b6b07c1,0xd2df17716b712e,0x241df2e00e16b6b0,0xdf1e1811003133e1,0x38311a21df1e1241,0x2e1cd881c150e131,0x778b3320e3883188,0x70e38336b84e376b,0x370e37481df6b78b,0x1336b1818b881c6e,0xe18b2e083882df18,0x493df593df3e135,0x2dfb6f31c72df810,0x1df1e18b1845f81d,0xf4d2df131331e1a2,0x8b1c18b8b3e13d2d,0x36b6b3e132e18b1c,0x18b714e311e31313,0x10e37336b0e17177,0xb88b0e3693df7177,0xdf316f1e316b8188,0xe18b7717822f82d2,0x1715d2df73372e32,0x331e8b1e316b6b17,0x6b16b6d2df10e36b,0x1b1418b12e01336b,0xdf400722120021e1,0xc48b8b9e2df8b9d2,0x1103072e11b001b1,0xd2df1b118b143113,0x17711003e11b0103,0x522002017111b117,0x310014ae2df1b001,0x8f57001b04d2df11,0x478b72e016b1100d,0xe3df2776b70b71b7,0xdf4001b0071b7727,0xb48b8bbe2df8bad2,0x33716b6b11b001b8,0xf1b778b741130e17,0xe76b76b1b0705d2d,0x771001757f0e71b0,0x8d2df176b1b71b1b,0xf133f8b10e0116b1,0x2e11b3d2df1b433,0x2df33f472127111e,0x33f33fce2df33ffd,0x1e6b11b1e01b33f4,0x111b3717101b00e1,0xb71001146b140043,0x72e01b1b01b1741,0x11b01711b1100105,0xe0704d2df440e01b,0x3e0150e2dd2df1b3,0x44de2df40e2df1b,0x1350700601b6b6b0,0xf9e0400440041013,0xdf015c2f6b00fa0d,0x70fa0df06b00bd2,0x8b71e010e0c01df5,0xb5d2df1b433f733f,0xf2ed2df776b76b71,0x41b1e071b7279f3d,0xee2df33f1e2df33f,0xb1e01b33f433f33f,0x7fa0df6b6bfa0df1,0xe737c01df1b1b31b,0x41b733f46b440040,0x701b1b01b1b40047,0xa0df1b72e01b501b,0x87ffa0df1b71bf,0xc01df1b5fa0df6b,0x1493df1b1418b12e,0xb1b171711701073e,0x73e101018b11e031,0x2e11b001b48b8b41,0x1b11b13113110307,0x7593df017111b7,0x1b1b1e015ff3df1b,0x72e016b0e1310011,0x76b7693df1b7478b,0x11b0e7004df0e76b,0x71e031b1b7701077,0x477111b1e707078b,0x6b6b11b001b48b8b,0x71b1b1130e173371,0x6b12e2df176b0e1b,0x1140e10c0e10e011,0x50e12c2e11e07e16,0x5e1010e00e10c1e1,0x2e140041e150e100,0x2e061011540c4100,0x3e2df03e10010606,0x1140e10c0e11e011,0x50e12c2e11e07e16,0x5e1010e00e10c1e1,0x2e140041e150e100,0x2e061011540c4100,0x4e2df03e10010606,0x1140e10c0e11e011,0x2120e1211e026e16,0x1010e00e10c1e151,0x140041e150e1005e,0x61011540c41002e,0xcc06e1010106062e,0x202e10141410e011,0x15510e2112013e0,0xe0141df3df013e01,0xe1510100600e10,0x4100110100bd2df,0x106b01e10019e040,0xdfbb411e010e0110,0x2dfcc44911df1911,0x51610b10b1619b6d,0x521624df25e2df6b,0xdf1e0fc2df1fb5cc,0xb911df14ef3df2e2,0xe06d2dfcc1911dfb,0xcf6b15cc51e10cc0,0xdf10087f8d2df511,0x4cc414bb140040d2,0xcc50cc60cc140045,0x16e2dfcc12e0cc50,0x4141000e10e6bcc5,0x172212e0202e101,0x170100110e01411b,0x7e04004303001b01,0x100106b010010101,0x1222e131a18b1330,0x20e10e32217112c1,0x10e318b1ff3df221,0x2df1e31e1c41df1e,0x6e17e318b8b2e1dd,0x2e13370e17116b,0x2c711202e1014141,0xe01412e01015711,0x10011710300600e1,0x3e2df017e0100110,0x10031e00e16b0100,0x47470e011e030e01,0x5770e2776b70b707,0xe07471b071e0701,0x3001b07701001e7,0x10e0176b7e040043,0x1016b06b007e2df0,0xa7718b7710e30010,0x1e36b1714b171373,0x7717004df7212771,0xf75e31e12e37318b,0x6b6b11e37171ed2d,0x16b71de31e8b1e71,0x76b6b16b5e2df177,0x43b1b11b4e00e10e,0xb11b4f2df421f21f,0xf4007221200210b0,0xf21f113df21fa03d,0x2df1b4f2df21f421,0xe0fe0f9c1b01b08f,0x59ce0f01b01b1b9c,0xbf2df21f21f51b1b,0x703df1b1bdf2df1b,0xbe0fe0f1e1be0f00,0xb0015220020e01b1,0x1b09f2df4213df1,0xf2df0f2df9c5e0f0,0xf1b303df0085f00e,0x71b4e0e0fe0f503d,0xf2df421f21f43b1b,0x3df74d0b0b4d1b5,0x71b71b28e3df29,0x3df21fb03df4001b,0xf2df21f421f21f31,0x5f1b01b0af2df1b5,0xb1b51bc5fe0fe0fc,0xffe2df5e0f1be0f1,0xbcf2df21f21f1f2d,0xf1b67f1e1bff2df1,0x1bfe2df00803df2c,0x5f1be0f1b403df1e,0xf1bc5fc5f603dfc,0x21f443b1b31b1e0e,0x19c1b8f2df1b441e,0x29c19c0be0f0be0f,0x3521b21b3521b1e0,0x3df1b41e21f4,0x1b9ce0fe0f9c1b1b,0xf4400451b1b59c00,0x1b541b440049c421,0x9c05052e01b1b01b,0xb51b0551b1b59c00,0xb109f2df1e42e01,0x3201b3e020e0f10b,0x104c2df3350e29c,0xb0103df441b01b3e,0xdf001b6af5e0f001,0xdf7e0400440040f2,0xe0f00e0f1b1e0c03,0xf00e03df09c5e0f,0x50e0e0f5050e0f0e,0xe21f443b1b31b2e0,0x6c5f1baf2df1b441,0x356c5f0be0f0be0f,0x31b521b62013df1b,0xf41b1b1e075c2df3,0x1b00203df1b41e21,0xb5c5fe0fe0fc5f1b,0x2df001b5bf1df0e1,0xb421f421f440041f,0x1b1b01b1b4004541,0xd03df001b501b50,0xf1b51be0f1b51b0e,0x5c5fe0f00f03dfc5,0x161131330e6e0f1b,0xe616166b3e63136,0xdf0c0c4e61660e1,0x6b6110c0c890df89,0xb14e6b11660e1616,0x6166b0e1890df6b6,0x16b16b6b60e16161,0xe6b16616166b616b,0xe16616b616162e11,0x3e13130e140e10c3,0x100e19b9b110130,0x10c1e130e16130e1,0xc880c2e1a0f03fe,0x9e16b1180c0c81e1,0xc10c3e1a0f111e8,0xdb10e30e13313611,0xc19bdb131631e19b,0xb4b2e14b2e1db110,0x14b10cdbdb0c1dbd,0x2b186b80edb8182e,0x660070105e1513df,0xb13df2720021b3,0xf7af5700dc0df108,0x6b18123df100d13d,0x3010771478b72e01,0x733776c773676b78,0xb0b0e148b84001b,0xc13df7c6f2820e71,0xb771070178b74800,0xf1df0e77c0e76b76,0x70e13dff13df77d,0xdf8718023df188b8,0x116b323df76b8223,0xe0114ab11cab10e0,0xab11ab1db11ab010,0xb71ab7316ab10ab0,0x16b81e140e1c843a,0x1c0472828711e01,0x41c71001141c11c4,0x7c6b0423df17c17,0x16b1100105071e01,0xe01440e07c17c017,0x60dc0df0e072b2b0,0x1b0d13df35dc0df3,0xf2583e0dc0df0144,0x83e0813df22fb1d,0x523df10400440044,0xdc0df7c1e02bf7e0,0x923df015c2f6b00,0xdf50701d0df06b0,0xe0df8b71e010e0dc,0x8070e07744e0df74,0x77b23df7376b76b7,0x41be13dff13df37c,0xd0df0e740e4e0df8,0xf228f8287c786b81,0x7c0481e0913df726,0x1d0df46b44e0df40,0xdf7c7c4004748b7,0x7c77c07c6b01bf1d,0x7c0e0823df007c50,0xdf7c76b1d0df6b7,0x1d0df6b00a23df1d,0xdf007010dc0df7c5,0xec3df5ec0dfec0,0x1800b13df272002,0x6b18d23df10095f0,0x7010771478b72e01,0xe77d3df0e76b76b7,0xe017c78fc3df77c0,0xe710b0b0e148b841,0x800c13df7e4f2820,0x707e8f3e71188b7,0xdf8718c23df188b8,0x116bf23df76b8e23,0xec3df001415b13e0,0x21121013b01722e1,0x5b433df40e0712eb,0x13df5b45b5bd33df,0x3b122e10f2df00b,0xb112120e12103b3b,0x3b013b00e1d13df5,0xb113b3b146f21211,0x5e1062df713b3b16,0x13b3b131e3b0e13b,0x716b0e1717171717,0x8b5b0e3b0e716d0e,0xa13df8b5b8b533df,0x1e716b6b1fe2df88,0xe13df718b77171e1,0xa3f1e71771e17171,0xe715b6b18b5b85b1,0x1e716b6b8033df11,0xe07716b717f52df,0xb7fc3df007475b7,0xe01b7726d2776b7,0xb5be33df5b633df4,0x1f2df00c13df5b45,0xb7112120e710b0b1,0x1f8f27277f13df5,0xf5b3b3b5b3b03b3b,0xb233dfdaf76b133d,0xb333df3b176b83b3,0xe10e00e16b3b6b13,0x30107e140e10c0,0x3010110d3df7c11,0x1e131e1661131e10,0xe100423df7c4e10c,0x42e17c4e1010e02,0x16b11540c4100140,0x7c0105051e02e100,0x12e01e141410e011,0x36013e06011d3df0,0xf01411b013311661,0xdf51e13e0100523d,0x1400410013e01702,0x2df0100101e10010,0x1e010e011018e05a,0x4611df1611dfbb41,0xc07c1612b12b1614,0x3df7cc23df800307,0x617b7b833df8312d,0xb033df133df337c5,0x1611dfbb611df141,0xc001bf7c023df82e,0x7c8af87c17c57c17,0x33df133df1802df,0x400414bb109bf0e0,0x7c10e6b4004547c4,0x733df17c51933df,0x507c56a2df4a2df0,0x1011e4000e12e07c,0xdf2e01b0b13df3e0,0x60b0b63d3df0d23,0x62921df30921df2e,0xdf13e0b13df44352,0xe0921df002bf0123,0x4040400423cf250,0x3b1e06b0b00110e,0xf022e00b1e02070e,0xe400505121df221d,0x1b0c13df3e07011,0xb64d3df0e23df2e,0x2060df2a33df360b,0xc13df440233df335,0x823df0223df13e0,0x233df4cf256f250,0xdf10e0404040040e,0x20077006b0b00733,0x262df20e00b3e01,0x221df005271df1e,0x1140e15b0e11e05,0x10225e15d3df11e,0x122621211212003b,0x923df115b1e151,0xe2112010e0125e1,0x2420021e14004121,0x52e0f82df10115b2,0x2112121120102020,0xb15b5b411e0123b0,0x23df1e0fc2df1445,0x610b10b1616d3dff,0x1f5227b2b33df251,0xb143b333df3bfb53,0xa23df323df10e5,0xf510b10b110d2df1,0xf3b15cf209f0e231,0xb1400403b0e0333d,0xf13b003b5b224145,0x31f50faf0b0733d,0xc33df212e0362df2,0xe21123b6b3b31f52,0x716771a7718b7710,0x76171cb1717d3df7,0x18b77176d6d7730e,0x2771e17171b23df7,0x8a270e27731f270e,0xa22a72271a4b18ba,0x27716b4b4b833df1,0xb21822a33df7e4f2,0x6b4b22b33df17726,0x8a2f43ab184e0112,0x1186b1ab30801184,0x4003816683180308,0x9d889d89d884a2f8,0x87c588d72df0809d,0x8008a2f853c1df0e,0xf85850e89d9d89d8,0xe05e8f43df9d8a2,0x58009d1b36600601,0xdf9d00943df4c1df,0xf8253df053df8c43,0x37c784e09d9d553d,0xb68308077848a2f4,0x1b833866c883686,0x89d899f884a2f840,0xdf855c1df0e87c58,0xf8e2f080a43dfb43,0xe43df858588008a2,0xf99f8a2f0e8d43df,0x53df453df2e8153d,0xd899f653df89d883,0xa2fa2f4438181e09,0x18ab81e01844a2f8,0x7c02819d0b80b9d,0x8629d83529d9d003,0x840ea2f8437c52,0x2df009d9d89d89d8,0x45b02df887c5828,0x49d49d4a2f407c,0x7c7c07c7c547c44,0x7c507c507c007c0,0x7c0557c7c59d009d,0xb0b11e01e42e07c5,0x29d3209d3e020810,0xd441b0943df3350e,0x753dfc02df58009,0xd9e0400440044080,0xa53df09d59d9d009,0xe09d50509d09d00,0x2fa2f44383b82e05,0x87c81e07844a2f8a,0xf835699f0b80b9d6,0xdf337c5287b2c53d,0xea2f841ba43dfb43,0x7c589d899f800840,0x3df953df5d02df88,0x407c0489a1df0085,0x4547c4a2f49d4a2f,0x7c507c7c07c7c400,0x7c507c007c007c50,0xb53df99f7c57c9d,0xf43e09d7c599f9d0,0xf50f2c3df50f563d,0x3df1b2f2df1c450,0x3180301b116b6b10,0x2df450f50f400316,0x81b9cadad9c1b1d,0x1b1b5ad9c80573df,0x1d2df001b50f50f5,0xb50f1b559c1badad,0xdf001e1be53dfad1,0x8136006103df43c3,0xdf007c1df5ad001b,0x53df813df1b1b943,0xdad363df1b163dff,0x3df50f663df43e0a,0x3f2dfbc450f50f4c,0x31b66b6b6203df1b,0x50f40088366ad1b3,0xad25f1b2d2df450f,0xb38f1b1b51b25fad,0xdf80673df08548f1,0x1b50f50fa43dfb43,0x5e02df51b2d2df00,0x5f1b50f1b913df1b,0xb263df1e1b063df2,0xd1b25f463df1bad1,0x3dfb1fd63df43e0a,0x4f2df5b4b1fb1fbe,0xf03b01b210b0b11b,0xdf4007227eb2c80d,0x1fb1fc73dfb1ff63,0x4f2df01b01b50f4b,0xb9cadad9c8f2df1b,0xb59cc80df01b01b1,0xdf1b1bb1fb1f51b1,0x1f0e1bc80df00b63,0xbfb0dfc80df1b1bb,0x520024ce3df001b1,0x2df04d73df753df2,0xb13df9c5ad001b9f,0xb0df963df0019f00,0xfe63df43e0c80dff,0x5b4b1fb1fde3dfb1,0xb4d0b0b4d1b5f2df,0xdf7eb2c80df21b71,0x400853df953df743,0xb1fe73dfb1f073df,0x2df01b01b50f4b1f,0xadfb0dfaf2df1b5f,0xdf1b1b51bfb0dfad,0x3dfa13df5ad1bc80,0xb6cf1e1bb1fb1fc1,0x3df00c63df112df1,0xfb0df1e1bb1f1ba1,0xb0dfa63dffb0df1b,0x400c80df1bfb0dff,0xdf1e4b24df4773df,0xc03df06f2df106c2,0x60fc0df2e060b0b6,0xdf6c2df3e0443223,0xf9c0e04040040163,0x1b1e0adad00173d,0x2e0fc0df1e05050e,0x24df4873df400505,0x7f2df707c2df1e4c,0x233560b0b6d03df0,0x7c0843df362fc0df,0x263df7c2df3e044,0xf0e0404004212df5,0x25fad00273dff01d,0xdf3e0ad5001b500,0xdf1e0462df50e0fc,0xf50f441e05005fc0,0xf50fd24df50f973d,0x8f2df1b5b450f450,0x19c0bad0bad19c1b,0x52ad9c00301b021b,0x41e50f43521b21b3,0x1b9cadad9c1b001b,0x401b0451b1b59c00,0xb440049c450f450f,0x52e01b1b01b1b541,0x551b1b59c009c050,0x4a73df40e01b51b0,0xb109f2df1e4e24df,0x520ad3e0201b10b0,0x7c0943df3229c233,0x1ba5f5ad001b44,0x4004400440b13df,0xdf09c5adad00ad9e,0xad5050ad0ad00373,0x73df50f441e050e0,0x450f50ff24df50fb,0xf1baf2df1b5b450f,0x5625f0bad0bad625,0xf3562ad1b21b331b,0xe50f47ca43dfb43d,0xfadad25f1b001b41,0xf001b57cf0e1b525,0xf450f401b04c13d,0x1b4004541b450f45,0x1b501b501b1b01b,0xf25f1b51bad1b52e,0xad1b525fad00473d,0xf01f45e033b30e1b,0x3b08210b0b0e1401,0x83df4007227eb280,0x401f01f5c3df01f6,0x1bbf2df0301b1b1c,0x301b116b6b1003df,0x1401f01f43163170,0x5d9c3d2df1b101b0,0xb55d9c70071b9c5d,0x73df11b01f1b51b1,0x21e01b1b5d5d11bf,0xdf753df001b25200,0x137006103df046c3,0xdf55d001b4d2df01,0xf083dfd13df00612,0xb5d5d483df1b283d,0x1f01f45e033b30e1,0xb71b4d0b0b4d7740,0x3b081b73af258f21,0xf400853df953df80,0xf01f7c3df01f783d,0xf2df0301b1bbc401,0x1b66b6b6203df1bc,0xf01f4773665d1b33,0x5d2df1b701b07401,0xb1b51b03f5d5d03f,0x700758cf1b512df1,0xb01f1be13dff13df,0x3df1e1b183df03f1,0x583df03f1b5d1b38,0xb31b1b5d1b03f03f,0xdf1b41e01f41e033,0x1b9c5d5d9c1b3d2,0x21b55d9c0e0f83df,0x1f193df01f4521b,0xb01f401f01fbc3df,0x9cdf2df1b0e01b01,0x1b061b9cdb5ddb5d,0x4351b1b35ab5d9c0,0x49c45d401f401b0,0x3df5d1b1b541b440,0x5051e01b01b1b088,0xb0551b1b59c009c0,0xb04d2df443e01b51,0x1b22abf255d3e01,0x3df4293dfc43df3e,0x2b2bef2df0e044cc,0xdf39c3505d00601b,0x4004400440ab0d13,0xb83df7e0983df5d0,0x9c55d5d005d1b1e0,0x505d05d00d83df0,0x33b31b1b050e05d5,0xd2df1b41e01f41e0,0x1b503f5d5d03f1b5,0x1b598f268f1b21b,0x3dfe43df0e0093df,0xdf01f393df01f4d4,0x1b01f401f01fdc3,0xd03fff2df1b0e01b,0x5d1b1b31b503f5d5,0x47ce13dff13df35,0xb401f45d401f401b,0xdf03f1b1b4004541,0x501b51b01b1b0a83,0xb51b0e0c83df001b,0xe83df03f1b51b5d1,0xc0e65d1b503f5d00,0xb10c80e4d0df80c0,0x84e1cbcb9bdb9b19,0x89b89b8fb8110e6c,0xd0df0c4d0df10cfb,0xdbc92df1db19b114,0x36363cdb0e1f92df,0xbdb1181860e160e1,0xf0c84d0df80c0c1d,0x9b810c6c14d0dfd1,0xc0e16c19b9bdb80c,0xf6c81189b19bdb16,0x389b89b838116c41,0xc80c16189b19b9b1,0x1e16160e16b2e180,0x3c2e10c0e10c11e8,0xe12bbe10a2df0e1,0x10c2e10c4e1422df,0x1c3df8e180c0c81e,0x1131372df0e139e1,0xdf840e00e1b93df,0xc110b6c6c8140e1b,0x45588552e149f016,0x3c13c0e10e1b0df1,0x61482df006c66c11,0x8156611301036c38,0xdf00c41001143c11,0xdf41b0df40c01b0,0xc106c00e1001541b,0x149f6c0513c16c6,0x93df03506c10a3df,0xc840e030672df5f,0x1588561611004e14,0x6e163e107e10c1e,0x40c40c110100c110,0xe104e10100e10015,0xf110310111a3df00,0x2b0df8bc1e30872d,0xf842f84b9b9b89b8,0xbc2e3d6f1e38e72d,0xc3df89b80e2b0df8,0xf42f8d92dfa92df8,0xf1e342f8382df842,0xbc2b0dfbc6e3812d,0x342fbc2b0dfbcd2f,0xf0c82b0df80cbc1e,0xfd2f42f2b0df2b0d,0x189b819b1e342fd2,0x93df8142f3e39b9b,0xf33982dfa82df18f,0xe37e180c80c0e3d6,0x2e311e3ae10c1e15,0xe10c2e10c11e35e1,0x1335e13e35e11e31,0xc5d0df5d0df0c0e3,0xc14bdbfbfb9bdb10,0xdb9b9b1e313c3c13,0x543df643df9bdb9b,0x15d0df0c5d0df10c,0xb1ac3dfdb1c3df0e,0xb9b1e360e1613c1d,0xdfdb0e154fdb119,0x1e310c3c13c1db5d,0xf0cdb5d0dfdb0c0c,0x313c13c115d0dfd1,0xe35a3df33c4e311e,0x333c41f113cdb111,0xb9b1415f15f40e01,0xa3df06c110b9bc,0xf365f1e36c1082df,0xf93df0e53dff53d,0xf14f43df053df43f,0x6c113c13c0e10e15,0x6c159f01a3df06c6,0xf083df3912df1e36,0x10883df983dff73d,0x423df523df1163f0,0x1bc015f06c1143c1,0x40c015f00c41e36c,0x36c13c03c06c115f,0x3c03c3c110e33c3,0x3aa2dfba2df3c3c1,0xe311e30306c311e,0xcb9b9bbc15f15fbc,0x3df3e6f1e33ccb9b,0xc153dfd3f2a3df06,0xfb93df9bbc1e15fb,0x3ce92dfb92df9c3d,0x83df183df39cf1e3,0xbf023df34f3a3dfa,0xfbc1e33cbc15f3c1,0xe35a3df3315fbc15,0xf3c4a3df993df3c0,0xe06c33ca2df9a2d,0x30149f0df9f0df4,0xe08a3df04e131003,0x1e1578f7a3df5110,0xe1310e030119f0df,0x9f0df02e150e1005,0x1549f0df41004e10,0x1011e0101103c0e,0x30119a3df03e1001,0x6b3323e388b88b0e,0x8182df87d0df86b8,0xb1e733232aa3df33,0xd0df776b1e75e378,0x6b0e78b773e31e77,0x710e7171e31e8b1e,0xa3df3e31e6b1e31e,0x3f40e01e3ca3df3b,0x3b0ab0163df41e2,0x80f0b80f618c2df0,0xf60e0fa3df0660b,0xdf41e23f43232338,0xf618c2df0e010163,0x43e366000e61e80,0x46480f423f4023f,0xf03c1793df61e340,0x3033003001080f80,0x40e00e302e360060,0xf3e080f0b0b11e04,0xe0163df22bbf2380,0xe80f10e044253df3,0x2df33080f0080f00,0xb83df0283df3b1,0x44004402bf0123df,0x80f37e03c10400,0xda3df06380f80f,0xe080f303080f080f,0x63df41e23f41e030,0xc2df003b03b3df02,0xf0b80f0b80f4bf79,0xf327f288f320e34b,0x3df0e00b3df0263d,0xdf41e23f4353df45,0xbf79c2df0e070263,0x2df2e34bf80f80f4,0xc83df383df33c1,0x23f04823df223df,0x41e323f480f423f4,0x3df3c893df4bf400,0x30333c04bf80f099,0xbf0e380f1e30080f,0x334bf80f00ea3df4,0x41e0c0df440e080f,0x5111e01e11e62e14,0x4552c36f2c4b3df5,0x1010c0df0c0c0df1,0x61006116161e10e0,0xf4060451e12df155,0xdf4100114610c0d,0xe0106603c161540c,0xf016161100106061,0x1c0df441e0615b3d,0x1e01e11e62e1441e,0x2c07f2c6b3df5511,0x1c0df0c1c0df1455,0x6116161e10e0101,0x60451f12df155610,0x4100114611c0df40,0x6603c161541c0df,0x6161100106061e01,0x5f441e0617b3df01,0x20e11e62e1441e0,0x145529b29b55211e,0xe10e010105f0c05f,0x9b15561006116161,0x1146105f4060451,0x6603c161549b410,0x6161060106061e01,0x1e40e0619b016616,0x52063e0206166101,0xf0363df52217f20e,0x3df0553df3e0373d,0x600600e610e044a5,0xf0483df5022df550,0x440923df0100d83d,0xdf7e03c104004400,0x9b01e600661e0da3,0x5f441e010e066060,0x66cc6d2dfcc441e0,0x660bb82df0b8b3df,0xf283f9b29bfb59b5,0xe0473df463df55cb,0xe05f4b53df653df1,0x66d2dfcc0e0cc041,0xb59b56c82df9b3df,0x3df583df559af9b9,0x4a23df323df00e8,0x9b46405f405f40cc,0x993df3ccc6400454,0xcc509b53c0cc60,0x3df9b6cc0e0ea3df,0x1e4000e61e9b56ab,0x32e020880b0b7d08,0xe04452252013e020,0x30300b3f08b3f880,0xd040044055ab0100,0xe06b0015e0c93df3,0xb1011e40e050350,0x72063e02031e010b,0xe076b710e047722,0x44077ab0100303,0x6b0013e0d93df104,0x6d0df40e070370e0,0xb0b1d50bf46d0df,0xf20e522803b0521d,0x53221223656522d4,0xbf0056d0df6d0df3,0x5322df2e597f97f0,0xdf6d0df535363656,0x42f5546d0df456d0,0x142f50102e5e93df,0x50305fb3df50516b,0x11df511df42e0353,0x2722103b0523e145,0xf131322122361672,0x361e155e1001511d,0xe15114511df53131,0xc3df503e10105150,0x81e42e0313103010,0xe52e020880b0b7d0,0x80e0447c08522820,0x358550042f0897f8,0x1c0440ab010030,0xf93df42f0fb2df04,0x6b0060131e0ab5e0,0x81e40e0500509b0,0x2c581e520660b0b6,0xe0442e0573df085,0x8585507003036c88,0xc0400440e0f83df0,0xfa3df7e00a3df6,0x500330e056c6b006,0xe061e030e0772df,0xe760610b0b1011e4,0x10e0471e072c2820,0x400441e02e7076b7,0xb6b0067e01a3df10,0x972df700330e076,0xd081e40e011e030e,0x8522820e580b0b7,0xe0447c081e0673df,0x300093df08585580,0xbc04407c070030,0x3df671df00c2df04,0x3df1e00b3df3e02a,0xdf0600542f31e03b,0xdf05059b06b00db3,0xb0b1011e41e0772,0x7c081e0722820e71,0x7c070e02e710e047,0x1c2df0400bc0440,0xe03b3df5e03a3df1,0xeb3df060076b31,0x972df07019b06b,0xc10c8f0df8f0df0c,0xc3c10e617bfdbdb3,0xb12b2af8c3df2b13,0xf0c18f0df10c1dbd,0xf0df2b10c3c18f0d,0x3c10a2df3c12b0c8,0x3c1ac3dfdb13c0e1,0xc112b12b60e161db,0x2b3c19c3df3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w7,w1,w39,w3,w6,w5],[w34,w0,w1,w2,w3,w6,w5],[w34,w0,w1,w2,w3,w6,w5,w4],[w34,w0,w1,w2,w3,w5,w4],[w225,w0,w1,w2,w3,w6,w5,w109],[w225,w0,w1,w2,w3,w5,w4],[w373,w0,w1,w2,w3,w6,w5],[w76,w0,w1,w8,w2,w6,w5],[w76,w0,w1,w8,w2,w6,w5,w30],[w10,w0,w1,w8,w2,w6,w5],[w10,w0,w1,w8,w2,w6,w5,w4],[w10,w0,w1,w8,w2,w5,w4],[w10,w0,w1,w15,w2,w3,w6,w5],[w10,w0,w1,w15,w2,w3,w5,w4],[w10,w0,w1,w2,w12,w6,w5],[w10,w0,w1,w2,w12,w5,w4],[w10,w0,w1,w2,w3,w64,w5],[w10,w0,w1,w2,w3,w5,w65],[w10,w0,w9,w2,w3,w6,w5],[w10,w0,w9,w2,w3,w6,w5,w4],[w10,w0,w9,w2,w3,w5,w4],[w141,w0,w1,w2,w3,w6,w5],[w141,w0,w1,w2,w3,w5,w4],[w0,w374,w1,w2,w3,w5,w4],[w0,w375,w1,w2,w3,w5,w4],[w0,w69,w1,w2,w3,w6,w5],[w0,w69,w1,w2,w3,w6,w5,w4],[w0,w69,w1,w2,w3,w5,w4],[w0,w1,w541,w106,w2,w6,w5],[w0,w1,w26,w15,w2,w6,w5],[w0,w1,w26,w15,w2,w5,w4],[w0,w1,w26,w2,w5,w4],[w0,w1,w8,w153,w2,w6,w5],[w0,w1,w8,w209,w39,w6,w5],[w0,w1,w8,w154,w6,w64,w5],[w0,w1,w8,w154,w6,w5],[w0,w1,w8,w131,w6,w5],[w0,w1,w8,w131,w6,w5,w109],[w0,w1,w8,w2,w39,w5,w4],[w0,w1,w8,w2,w6,w177,w5],[w0,w1,w8,w2,w6,w5,w133],[w0,w1,w8,w2,w6,w5,w580],[w0,w1,w8,w2,w6,w5,w588],[w0,w1,w8,w2,w6,w5,w65],[w0,w1,w8,w2,w64,w5,w4],[w0,w1,w8,w2,w5,w4,w65],[w0,w1,w8,w2,w5,w4,w230],[w0,w1,w8,w2,w30,w4],[w0,w1,w105,w2,w6,w5],[w0,w1,w545,w2,w3,w6,w5],[w0,w1,w546,w2,w3,w6,w5],[w0,w1,w106,w2,w73,w6,w5],[w0,w1,w106,w2,w3,w5,w4],[w0,w1,w154,w2,w3,w5,w4],[w0,w1,w396,w2,w3,w6,w5],[w0,w1,w254,w2,w3,w6,w5],[w0,w1,w32,w2,w3,w6,w422,w5],[w0,w1,w32,w2,w3,w6,w4],[w0,w1,w32,w2,w3,w4],[w0,w1,w131,w2,w3,w6,w423,w5],[w0,w1,w15,w2,w12,w6,w5],[w0,w1,w15,w2,w12,w5,w4],[w0,w1,w143,w2,w3,w6,w5],[w0,w1,w143,w2,w3,w5,w4],[w0,w1,w96,w2,w3,w6,w5],[w0,w1,w96,w2,w3,w5,w4],[w0,w1,w96,w3,w6,w5],[w0,w1,w96,w3,w5,w4],[w0,w1,w2,w39,w6,w5,w30],[w0,w1,w2,w565,w3,w5,w4],[w0,w1,w2,w73,w6,w5,w133],[w0,w1,w2,w73,w6,w5,w109],[w0,w1,w2,w73,w5,w4],[w0,w1,w2,w12,w116,w5,w4],[w0,w1,w2,w12,w40,w4],[w0,w1,w2,w415,w5,w4],[w0,w1,w2,w144,w5,w4],[w0,w1,w2,w263,w5,w4],[w0,w1,w2,w3,w6,w5,w579],[w0,w1,w2,w3,w6,w5,w94],[w0,w1,w2,w3,w6,w5,w583],[w0,w1,w2,w3,w6,w5,w586],[w0,w1,w2,w3,w6,w5,w587],[w0,w1,w2,w3,w6,w74,w4],[w0,w1,w2,w3,w64,w5,w133],[w0,w1,w2,w3,w5,w133,w65],[w0,w1,w2,w3,w133,w4],[w0,w1,w2,w3,w425,w4],[w0,w1,w2,w3,w74,w4],[w0,w206,w2,w3,w6,w5],[w0,w9,w2,w3,w6,w5],[w0,w9,w2,w3,w6,w5,w4],[w0,w9,w2,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 676) (nx := stop_x_7) (decHints stop_P 7203 [0x6b6b3c1ab6ab1e1c,0xbf7bf713c3c117bf,0xc1c11cab1ab1ab77,0xb171c1c711c1c111,0x13c117172e1ab11a,0xc173c17bf6b13c0e,0x1e0113ab73c17bf3,0xb0b82e1440e1c844,0x2837211e020e10b6,0xab11cabab143728,0x1c0417171004e101,0x1c71001141c11c40,0x7c6b00d3df17c174,0x6b1100105071e010,0x11e42e07c17c0171,0xe020ec0df10b0b10,0xdf322dbf23352083,0x447c083e01b0763,0xf522df5700ec0df1,0x4400440100ec3d,0x3d3df7e01d3df104,0x2f6b00ec0df7c1e0,0xdf06b005d3df015c,0x10e0ec0df50702d0,0xe0df8441e03b7380,0xb862d0df0e7440e7,0xf828337c7680b6b0,0x63df37ba0df23e1d,0x7e0df747c81e01b8,0x6b77070877e0df8b,0xf7622df777c776b7,0xdf407c04700fc3d,0x748b72d0df46b47e,0x3df2d0df7c7c4004,0xc507c77c07c6b02d,0x6b77c0e04d3df007,0xf2d0df7c76b2d0df,0x7c52d0df6b006d3d,0xfcdbd0dfa15ec0df,0x12332aa20fcd034d,0x11b515322323321e,0xb1b120f1141e151e,0x1b010111b1e10101,0x234df5b65b440e01,0x61e0265b45b45b5b,0x3b3b3662662639e,0x6645b5b43b3b1e,0x3b5722df0e1b53e6,0xb45b45b440043b00,0x660663b003b5b45,0xe63b0e03b0066066,0xe23b60e3b003b3b3,0x600e640e579f5450,0x2611e6cb65616160,0xe2353262060562,0x6227e6a79f79fa35,0x526625e651e25226,0x62622626623e6522,0xd3df562266226626,0xe0df40c0edb62628,0x40c5e0dfec5e0df5,0xc14d13db339bdb11,0x1a0fe1f0db0db9be,0x16ec32b110ec04d1,0xdf0c5e0df10c30e,0x1db1dbbd3df0e15e,0xe1ad0dfdb19b9b4d,0xe0dfdb110e9b12b2,0x1d1fdbdb0c4d1db5,0xbdb2b0c9b2b10c4d,0x1fdb1db1db2e19b9,0xb4d9b1db2bdb2b14,0xb4b9b2b9b1ad3df9,0xe3db10cecd1f0c4,0x631551db33db61ec,0xc1edbd1fd1f0e131,0xdbdb4b14b4bdb9be,0xcdbdb0cecdb1db4b,0xedb12b12c2c4b4be,0x12b2b9d3df2b41f6,0x32f440e01141f1db,0x32f334df32fee3df,0xdb4d112d432f432f,0xb1b1e01b1b11db4d,0x3516d100301b0111,0xe10e32f1430e161b,0x883df1bf73df1b2,0xe01e3df011b11b0,0x4144d110e1b156d1,0xeb1b541b41001400,0x51e0511b110011b,0x3df40e01b11b0105,0x2b2b11e4434df4fe,0x5606d3e0601b1e01,0x83df4410130e1633,0x6d3e01b00983df00,0x3e0e22df5822df55,0x6d00b400440041,0xdf04d004d0154d6d,0x10e06d5058e0ea2,0xf32f0f3df32f441e,0xd432f432f32f534d,0x992df2bfd3df64d2,0x1b1b1e01b1b64d2b,0x5666d1b7b1b331b5,0x2f47c033df133df3,0x1a2df0e3df4d41e3,0xa83df1b183df1b4d,0x922df1e1b50e1b00,0xf0e02e3df05bcf1b,0x4d432f4033df133d,0xc1b4004541b44004,0x1b51b3e3df1b51bf,0xdfda2df00ed3df4d,0x1b52e01b501b5fa2,0x634df41f3df4006d,0xe01013e01b01b1e4,0xb0b6c03df0303df2,0x432230cc0df2e060,0x3df0283df13e01b4,0x400422cc0df2e0b8,0xeb0b004d11e0440,0xb1e02070e03b1e,0xdf400500cc0df22e,0xb01b1e4734df42f3,0x403df2e07073e01,0xf233560b0b6d03df,0xb440233df362cc0d,0xc83df0383df73e01,0xe0ccf2a22df2500,0xd1e04404004233df,0xb700fc0b00ed3df4,0xf20e00b3e0eb2001,0x1df5171df1e0562d,0x3df5b441e050e057,0x5b45b5b834df5b3f,0x1e0373df963df5b4,0x1e0b11e03df503df,0x26d2003b03b02211,0xdf10e5b14111e255,0xbd2df100d83df483,0x20e03b0210b10b11,0x145b1400411e256d,0x4d15b22423b005b2,0x202052e0192df0b0,0x2eb526d21fc203b0,0x3df5b441e06d23b0,0x5b45b5b934df5b4f,0x1e0473dfa63df5b4,0xe0b64df03df603df,0x26d0e2fb5fd564d1,0xe5b43b333df3b556,0xdf00e83df583df41,0xd54d1e0b4d87f8d2,0xb05232df2acf0e2f,0x44004333df3b0e03,0x5b3b5b2245b45b,0xdf0b0ed3df4d3b3b,0xe0662df20fd50292,0xfc3b6d526e3df252,0x3df5b40e03b6d23b,0xdf00b63df5b45b5f,0x413df3b10b0b1703,0x717170e10e711f3b,0x410e7173b73e100,0x1e73b003b145b140,0x72e06b0b01e3df1,0x3b717113b006b107,0xf3df5b41e073b3b0,0x3df00c63df5b45b6,0x1210e27710b0b180,0x17443df3b343df3b,0xf270e2772e100717,0x145b140043b711aa,0xf13b3b003b3b7227,0xdf207706b0b02e3d,0x6b213b0e03b00762,0x23b13b003b6b1772,0x73dff63df4e5b3b7,0x5c113dfa03df1e9c,0x5bebeb5c5c1eeb5c,0xb00feb5b5b5c5b5c,0x81f99ebeb5c5c99e,0x193df683df0e5b0e,0xeb5cfd2df9d2df99,0xe5b5f3df5beb5ceb,0xe3df91e5c900feb0,0x5cebeb5c6b2df999,0x5c9eb5c9eb5b5beb,0xb5beb95ceb9ee3df,0xeb5c5b5b5ceb2e95,0xb5ceb5c5b99fceb9,0x213df44d73df2e45,0x5b5c5b5c5cebeb5c,0xf5b00f5b45b5b4,0x33df9ebaeba5c95c,0x293df45bd33df5b4,0xb45b5b45b5c0e2df,0x77fac22dfa5c00f5,0xf433df5b45b5b45b,0x81feb5c00f5b5b00,0x5cfe3dfbb2df5b5b,0xf862df5c95b5b00f,0xc5b5b5c95b5b1f3d,0x5b3f3df5b5cebebf,0xf5c5b95b5c5beb5b,0x73df5e5beb0e5b00,0xdfb03df1e9e73df0,0x95c5c1efc5c5c313,0x900f5c00f1e5c95c,0xe33df533df633df9,0xdf783df0e5b0e81f,0xc1e2dfad2df99393,0x22df1e5c95cfcfc5,0x5b6f3df5b929f5cd,0xe3df533df633df0e,0x5cfcfc5c7b2df99a,0x5b81f9852df0e5c9,0xc90f3df5ccb2df5b,0xf9962df995c995cf,0xfc5cfc995b5b2f3d,0x5c5b5b4f3df0e5c9,0x5b440e000f0e5cfc,0x5b5ba34df5baf3df,0xb1b1e01b1b5b45b4,0x1e02219c1e0b19c1,0xb41e5b4351e23522,0xc0b0b9c1b1b001b1,0x4400451e2521e029,0x1b5b22420025b45b,0x202052e01b0b01b,0x1e01b23b02522520,0xb34df5bbf3df5b44,0xe01b1b5b45b45b5b,0xf1e0b6111df1b1b1,0xebf0e2331b56111d,0x43b3b1e03b3b3562,0xf1b1b001b1b41e5b,0x1b5111df0b0b111d,0xb5832df2732df0e2,0x5b45b440043b1e03,0x1b1b3b003b5b224,0x3b001b201b501b0b,0x1b52111df253b0e0,0x3b1b23b3b003b3b,0x71007c715b77170e,0x1652df270e2771e1,0x7715b7714711e03b,0x710b17161711e07c,0x31752df270e2330e,0xb140043b11e03b3b,0x7c13b003b7227145,0x12e07c207706b0b0,0x23b3b003b17726b2,0x171006717170e011,0x1471003b1771771e,0x161211e067715b77,0xdf27721330e71617,0x43b11e03b3b31752,0xb003b1e7145b1400,0x12e0670770660613,0xe13b3b003b177167,0xbc9f141e0313b1b0,0x1b00493df1b1c9f8,0x9f441717710703e1,0x1b1b1e01b1b441ec,0xb020e10b6b0b6b11,0x12121b3727100301,0xb71001146b140043,0x1b001b1b01b1741,0xdf101b501b701b0,0x1711b113d0df003d,0x593df442e01b11b0,0x41001bdcf57001b0,0x201b10b0b11e01e,0x101322123352073e,0x3d0df9e040044004,0xdf3df015c2f6b00,0xdf50703d0df06b0,0x1e0373b1b010e06f,0x3df1b7c9f8bc9f74,0x1b776b76b71b0069,0x4770701b7a32df77,0xb1e01b1b441ec9f4,0xb6b0b6b63d0df1b1,0xb21b331b763d0df0,0x40e737626f0df1,0x4741b7c9f46b44,0x501b701b1b01b1b4,0xdf1b701b001b001b,0xdf3d0df1b71b3d0,0x6b3d0df00ef3df3d,0x5e16f0df1b53d0df,0x107e17e01012e010,0xcb0101e45e012e0,0x9e01e11e0792df01,0x1e61e401de010e01,0x793df012e0173df0,0xe0400e46441e55e0,0xb0601e41e042e042,0x4e62e0492df060c,0x5be010e063e0cc5e,0xdf204df61e4062e0,0x2df2e0273df062a2,0xdf1e51e0893df0dc,0xe4c34df441e05b32,0x2e02e42e042e0400,0x69f0392df0cb0c0f,0x2b2df0556304df56,0xe0661e0cc52e0dd0,0x1df4066e0a62df58,0xcc67b7b64451df45,0xecc5cccc00993df,0x733df00ed3df5baf,0xcc4400467b47b7b4,0x7b7b6cc7b6400454,0xcc50cc5dd0e7b56,0x110d110c10c0e62e,0x93df8113811381db,0xbdb118182e1db81a,0xbd1fdb48db84db1d,0x2b8141f41f1db88d,0x141f10e6b0edb82b,0xcb882b1dbdb1db0e,0xe10db0811cb80808,0xe81db81382b81130,0xb1604df2b41f2b11,0x1fe13cdbae12b82,0xe10c2e10c1db88db,0xdf0e16b1182b2b81,0xe13161e1db5e1990,0xe12b0e1fb6e11e81,0x13e012e0108e12b1,0x2e42e046e05e160,0x4e02e12e012e012e,0x140050e050018e03,0x61130036c2e10c,0x4140c11e32df1561,0x154081df41001400,0x13c11001cb6c0cb0,0x1704df0105051e05,0xe13e32e10c10c06c,0x31df0c10c0c11e31,0xc431df1431df0c4,0xe1cb9b1cb9b11e31,0xe31eaf904df11e31,0xe311e31e13e35e17,0x1e31e10c880c1e12,0xe11e37e10c2e10c1,0x1bb1bb1335e1be39,0xbb93df8612b167b1,0x6612b12b619c3df2,0xe3df1f32df812b8,0xb662b17b7b1173f1,0x231df2b412b142b2,0xfbb231dfbb82b2b8,0xb12b7b16b7b6231d,0x10e7b1424df2b7b7,0xcb2bcb82b7b17b7b,0xb862b832b06cb101,0x2b1332b862b62b62,0xdf2b31472df2b2b8,0x140e12b102b01d04,0xd2e0d93df02e14,0x1441151512e032e,0x13e00b02e42e046e,0x505fe05151db2e0,0xe1007e10050e030,0x41e130e138e1010,0x52e1415454100140,0x5051e0ae1001511,0x31001100804df151,0x310011e04df5001,0x130bfe12e0313110,0xdbdb2b0e12b1130e,0x1412b4b4b2b1e12b,0x30e138e14b112b2e,0xb1fb1db4b4b2b3e1,0x3e12b113100e101f,0x8db0cfe1db100e10,0xe14184b4b81e1db8,0x84b4b8ce14b110c2,0x113100e101cb1cb1,0x6e12b100e103e12b,0x10103e11e012e010,0x2e02d0401e45e01e,0x1e12e0102c2df04,0x8e04b2df012e0601,0x2e011e034e0a04df,0xe01a3df02e141405,0xdf01142df5155062,0xe042e014413e01e3,0xb2e06007b2e02e42,0x704df6e05517b517,0x2df51e0339e034e0,0xe1414015e032e0a7,0xcf51551e03a3df02,0x4107c3e02e3df01f,0x2d042e01e41e014,0xf5100b03c2df042e,0xe07b064e0551f04d,0x4dfae05b2df02b2,0xa72df05001034e0b,0x3df067b7b61e40e0,0xe05442df1e51e04a,0xe4243df2e0cf3df2,0x42e042e01e41e01,0xb3e0605567b5607b,0x60600603fe0dd07,0x2daf0dfaf0df2d0e,0xdf37b67b424df7b6,0xad3df9d3df1e35a3,0xe3df513dff2f2b2b,0xb6933dfa6ff04df3,0x2d1e37b67baf0df7,0xf2daf0df2dac2b2b,0x67b7b61e37b3af0d,0xe60e7b7e33b2df7b,0xd41df2e1851df140,0x11d41df006a3df,0x4d1f1141642df151,0xb54851df41001400,0x2b151001cb100cbd,0x1214df0105051e01,0x11e022e0201e107b,0xe022e0201e21e01e,0xe021e01e21e01e11,0x204fe020e028e020,0x2e0207474021e01e,0x1e21e070b74b1e02,0x21e01e41e022e020,0xe028e020e021e01e,0x21e01e25e02ce020,0x11e01012e0101e10,0xe012e0101e13e01e,0x612e01e41e01e11,0x5e010e018e0cb11e,0x11e01e1ce0792df1,0xa3df032e02014140,0x742df51551e11e09,0x14411e042e044e01,0xcb0b1e07b66e01e4,0x8fe0caf21e031e0,0x474014e0551c2f51,0x70b7672e022e0307,0xe044e07842df7757,0x65e074472e42e042,0x9f21e0331e00b0e0,0xf74e0704df6c9e03,0xe05766c578e0fd0d,0x717371732e7064,0x78b1e722720022e7,0x20b40b44004774,0xe70b7170e272272,0x223732720e070221,0xe2072e0550551e0,0x4df7002722720020,0x3165179f14007261,0x2520022e10053165,0x4004554479f54412,0xe252242002140b1,0xe0502211550b511,0xdf1511e022353252,0x520e02010550804,0x50025221200200e2,0x2e707070052714df,0xa748b0e7373731b5,0x77276b70b7228b55,0x1e232e502201e200,0x54b55914df56b56b,0x22377d14df75776b,0xe3ba3df4e378b7a3,0x577eb0df274b76b1,0xf3df4e3df72682df,0xe37a8b7f33df7227,0x31df58b2a0fa4ba1,0xe2a22aeb0df28b56,0xf52726b0b70b4b70,0x6762eb0df277d14d,0x3322e323e36f0f22,0xb2a0f56b5a0f2322,0x2a0f4b22a14df4b6,0xca3df4e378b78b33,0xdf5e3df76b76b1e3,0x8b7043df755f78f3,0xba0f6b6b8b1e378b,0x3f3631df8b631df8,0xdf76bcb7cb6b73e,0xe363a2df7e14df06,0x6ba0f6bb14dfa0f7,0x31353580e1010a0f,0x20f520f48455ab51,0x2810b0b12220f55a,0x502201e20054a0df,0x54a0df2515904df1,0x24df513e23ab5ab2,0x432231e59b54b150,0x3df012e0373df01e,0x52251e01e61e0da,0x241e02e42e042e04,0x4e0cb61e0612e042,0xdf65e020e063e03b,0x6262663e02ae0492,0x473df01e4061e06,0x1e0ea3df0fc2df2e,0x5b42df225560b0b6,0x223e42e042e042e0,0xe0cb0b1e07b66e04,0x9f0b8e0621e0fb51,0xf265e0b62df24e06,0x40600c0f0552324d,0x1b3df032e01b01e,0x51e0f0f0b0bf0f1e,0x2e42e042e040522,0xb1e0612e042241e,0xb5e020e038e0cb,0x4051e052252e028e,0x2b3df032e01b01e,0x225589f0b0b89f1e,0xe042e044e05c42df,0x1e07b66e04223e42,0xcaf21e0331e0cb0b,0xe0c62df24e00bde0,0x54e0552471df254,0x2e0ab012e0301414,0x42e04012271e02e1,0x2271e0144142e040,0x8e0cb0b1e0612e07,0xe0a04df11e020e03,0x20e078e0d01df0b1,0x7474051e072213e0,0x72e03b3df072e030,0x7d42df225770b76b,0x2e42e04042e044e0,0xb0b1e07b66e07227,0x9e039f21e0331e0c,0xf0b1e0b04df011df,0x1e0fd0df71e0011d,0xd01df277e0d62df2,0xab1ab14054e0572,0x4004122720022e10,0xdf172272002145b1,0x72e0d01df0b0404,0xf23b027221200202,0x3b3df75b7404a0d,0x22fd0df770b76b70,0x3b3b003b3b7e42df,0x3b72275b45b44004,0xb0504df011df3b00,0xf20fd0df70011df0,0x72d01df272e0b52d,0x23b3b003b3bfd0df,0xdf810c10c3b4a0df,0xb1db61ac3dfdb1c3,0x3dfdb18181e1661d,0x66dbdb1dbdb1dbbd,0x7b1d1fdb1db1dbdb,0xfb81edb82b2b817b,0x81661db64b11fbdb,0x6b6b6dbdb6db86db,0x1db813db81515116,0xb131dbdb133dbdb3,0x10e7b1424df2b7b7,0x7017170e17b117b1,0xe01771771e1074e0,0x4e01e7144142e048,0xb0b1e07b607fe03b,0x7e011f21e0331e0c,0x2e1014e07716b71,0xe14004de10103e10,0xb2e1415b45b41002,0x5105052e0510115,0x3b00ee1001100110,0xe061e1001100113b,0xc550c4e1502fe12,0xc2e14154b4b55e1,0xf11e52e1360df1e1,0xc02fe100e101f14d,0x5b412c100e103e12,0x64e2df005b3df45b,0x2df2c2c14f567b7b,0x5b440043b003b5f4,0x63b003b5b45b45b4,0x5014f50892df607b,0xb567b7b62e0e62df,0xbb3b60e3b003b3b7,0x67b11619b3df1bb1,0xb0b10b0b661610b1,0x66bb0b10b10b0b14,0xb140b17b7b1551df,0xb15e0b551df0b410,0xf0b414df0b10b667,0xbcc0b060b101514d,0x160b60b64b0b60b0,0x724df0b7b7b10b7b,0xb21cb50e0b2e7b1,0x10b0b51572df20b,0xf711dfa0e10b100b,0xe2df66ab3dfa711d,0xdf7b67b724df7b66,0x3dfd7f22dd3dfcd3,0x6ac33df226e3df61,0x7b711df7b6711df6,0x667b6a22aa22a7b6,0x224df124df6692df,0x7b622324df6a4f22,0x4662cbcb7b7bcb7b,0x7b7b6cc00cc45b5b,0x3b5052df22cc56,0xb2245b45b440043b,0x50cc607b63b003b5,0xb527b262e0cc20cc,0x43b623b3b003b3b7,0xe2df00bb3df45b5b,0x2df2214f567b7b68,0x5b440043b003b515,0xb63b003b5b2245b4,0xf2014f50e82df607,0xb7b527b262e0f62d,0xb743b623b3b003b3,0x777b76700eb3df75,0x3b7252df22101df,0x2275b45b440043b0,0x82df607b63b003b7,0x72df20101df70d,0x3b3b7b727b272e,0x100717173b623b3b,0x412e23213e20022e,0x273e2002145b1400,0x220722e05505172e,0x2122002002200720,0x223b200272e212e,0xb5b42e031e200220,0x5220021e0b500545,0x45b4400432e262e2,0xb2e2425b3e20025b,0x20220522e0550555,0x2e25220020022005,0x200223b200252e21,0x5e61ea2e031e2002,0x3200e23b2e21b2e2,0xe23e6a2e246e25e6,0xe21266e200e20266,0x4140e200e206e262,0x1b01e21e01e11e01,0x1e014411e03033e0,0xe20afe042e0401e2,0x1e0cb00b2e060101,0x74b1e07474027e02,0x30301e2521e070b,0x1e21e01e42e012e,0xe03b5e029e042e04,0xcb00b2e060101e28,0x1e31a1a027e021e0,0xe230e22c270e21e1,0xa0e21aa11e3ab219,0xe23230e23e37e2a2,0xe24b24b4e232e230,0xe2ab5e26be2120b4,0x22110e22e1002e12,0x2e1400411221e1,0xe05100e122172271,0xe10011020102072,0xdf212200e1221122,0x11e0321220110b72,0x2e212e2122e1002e,0x22007e21e1400421,0x2002020202051011,0xe00e200217e20e0,0x5b1430e2b72df0e2,0x6227b3e1000c3df1,0xb140043b1003b3b1,0xf13b003b5b224145,0x14df5014f0b0e04d,0xb12cb212e0caf207,0x3200323b3b003b1c,0x3df2e6300345b5b4,0x30033b003b66228d,0xb003b5b2245b45b4,0x3b00320330330333,0x3b3b66262630e0,0x378b7a3200323b3b,0xe3220e374b76b1e,0x3df7229f3df7e3df,0x7227a0fa4ba1e314,0x73220e3225e3a22a,0x22624df4bcb72cb2,0xf71f60e27b2a0f4b,0x65b5b8e65b5b5f0d,0xb6e69352df034df9,0xe6971f134df965b5,0xb3e65b5b3e65b5b4,0x81f81f5b66234df5,0x99bc3df5c3df5b5b,0xebeb5cce2df9e2df,0x95c5c9eb5b5beb5c,0xeb5c8b2df99824df,0xb5c9eb5b5beb5ceb,0xb95ceb9334df5c9e,0xeb5b5beb2e95b5be,0xb5ceb5c5b99fceb9,0x4cc3df6c3df440e5,0xbeb5cde2dfae2df4,0xf5b5b45b45c5b5ce,0xc5b9452dfaa5c900,0xdfd33df5b5b45b45,0xebeb5c9b2df44924,0xf5b5b45b400f5b5c,0x481f5b9ebaa5c900,0xdf5cdb2df5b5b45b,0x5b400f445ceb4434,0x4172dfa45c9945b4,0x5b945b45b4634df4,0xeba9fc5b5b45b45c,0x4834df5b5c5beb9a,0xb5b5c5beb5b5b45b,0xb45b400f5c5b5b95,0xb5b81f81f5beb0e5,0x2df99dc3df7c3df5,0x95cfcfc5cee2dfbe,0x5b5b5c9552df0e5c,0xb2df99a24dfe33df,0xdf0e5c95cfcfc5ca,0xeb2df5b5b81f9952,0x5c995cfc9534df5c,0xb5b734df9272df99,0xdf5c5c9fc5cfc995,0xf0e5cfc5b5b934]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 349 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w51,w11,w0,w1,w2,w3,w6,w5],[w51,w0,w1,w2,w3,w6,w5],[w51,w0,w1,w2,w3,w5,w4],[w273,w0,w1,w2,w3,w6,w5],[w273,w0,w1,w2,w3,w5,w4],[w429,w0,w1,w2,w3,w6,w5],[w14,w11,w0,w1,w2,w3,w6,w5],[w14,w7,w0,w1,w2,w3,w6,w5],[w14,w0,w1,w2,w3,w6,w5],[w11,w49,w0,w1,w2,w3,w6,w5],[w11,w215,w0,w1,w2,w3,w6,w5],[w11,w25,w0,w1,w2,w3,w6,w5],[w11,w7,w0,w1,w2,w3,w6,w5],[w11,w0,w1,w8,w2,w6,w5],[w11,w0,w1,w32,w2,w3,w6,w5],[w11,w0,w1,w2,w3,w6,w177,w5],[w11,w0,w1,w2,w3,w6,w64,w5],[w11,w0,w1,w2,w3,w6,w109],[w11,w0,w1,w2,w3,w6,w4],[w11,w0,w1,w2,w3,w4],[w33,w49,w0,w1,w2,w3,w6,w5],[w33,w0,w1,w2,w3,w6,w64,w5],[w33,w0,w1,w2,w3,w6,w4],[w33,w0,w1,w2,w3,w4],[w119,w25,w0,w1,w2,w3,w5],[w119,w7,w0,w1,w2,w3,w5],[w119,w0,w1,w8,w2,w5],[w127,w0,w1,w2,w3,w6,w64,w5],[w127,w0,w1,w2,w3,w6,w5],[w434,w0,w1,w2,w3,w6,w5],[w71,w7,w0,w1,w2,w3,w6,w5],[w71,w0,w1,w2,w3,w6,w5],[w49,w25,w0,w1,w2,w3,w6,w5],[w49,w7,w0,w1,w2,w3,w6,w5],[w49,w0,w1,w8,w2,w6,w5],[w49,w0,w1,w106,w2,w3,w6,w5],[w49,w0,w1,w2,w73,w6,w5],[w49,w0,w1,w2,w3,w6,w5,w133],[w49,w0,w1,w2,w3,w6,w5,w109],[w49,w0,w1,w2,w3,w64,w5],[w49,w0,w1,w2,w3,w5,w4],[w215,w0,w1,w2,w3,w6,w5,w109],[w215,w0,w1,w2,w3,w5,w4],[w189,w0,w1,w2,w3,w6,w5],[w189,w0,w1,w2,w3,w6,w5,w109],[w36,w0,w1,w8,w2,w6,w5],[w36,w0,w1,w2,w3,w6,w5],[w25,w7,w0,w1,w3,w6,w5],[w25,w43,w0,w1,w2,w3,w6,w5],[w25,w0,w203,w1,w2,w3,w6,w5],[w25,w0,w1,w2,w3,w6,w311,w5],[w25,w0,w1,w2,w3,w6,w5,w74],[w25,w0,w1,w2,w3,w6,w5,w4],[w25,w0,w1,w2,w3,w5,w4],[w90,w0,w1,w2,w3,w6,w5],[w158,w7,w0,w1,w2,w3,w6,w5],[w17,w0,w1,w2,w3,w6,w5],[w17,w0,w1,w2,w3,w6,w5,w4],[w17,w0,w1,w2,w3,w5,w4],[w114,w7,w0,w1,w2,w3,w6,w5],[w95,w7,w0,w1,w2,w3,w6,w5],[w7,w43,w0,w1,w2,w3,w6,w5],[w7,w0,w1,w8,w3,w6,w5],[w7,w0,w1,w8,w6,w5],[w7,w0,w1,w2,w3,w6,w79,w5],[w7,w0,w1,w2,w3,w6,w64,w5],[w7,w0,w1,w2,w3,w6,w5,w59],[w7,w0,w1,w2,w3,w6,w5,w109],[w7,w0,w1,w2,w3,w6,w5,w4],[w7,w0,w1,w2,w3,w5,w4],[w201,w0,w1,w2,w3,w6,w5],[w225,w0,w1,w2,w3,w6,w5],[w10,w0,w1,w2,w3,w6,w5],[w10,w0,w1,w2,w3,w6,w5,w4],[w10,w0,w1,w2,w3,w5,w4],[w0,w375,w1,w2,w3,w6,w5],[w0,w1,w8,w2,w39,w6,w5],[w0,w1,w8,w2,w6,w64,w5],[w0,w1,w8,w2,w6,w5,w109],[w0,w1,w8,w2,w6,w5,w30],[w0,w1,w8,w2,w6,w5,w4],[w0,w1,w8,w2,w5,w4],[w0,w1,w106,w2,w3,w6,w5],[w0,w1,w154,w2,w3,w6,w64,w5],[w0,w1,w154,w2,w3,w6,w5],[w0,w1,w32,w2,w3,w6,w5],[w0,w1,w131,w2,w3,w6,w5],[w0,w1,w131,w2,w3,w6,w5,w109],[w0,w1,w15,w2,w3,w6,w5],[w0,w1,w15,w2,w3,w6,w5,w4],[w0,w1,w15,w2,w3,w5,w4],[w0,w1,w2,w39,w3,w6,w5],[w0,w1,w2,w73,w6,w5],[w0,w1,w2,w12,w6,w5],[w0,w1,w2,w12,w6,w5,w4],[w0,w1,w2,w12,w5,w4],[w0,w1,w2,w3,w6,w177,w5],[w0,w1,w2,w3,w6,w311,w5],[w0,w1,w2,w3,w6,w79,w5],[w0,w1,w2,w3,w6,w5,w133],[w0,w1,w2,w3,w6,w5,w425],[w0,w1,w2,w3,w6,w5,w74],[w0,w1,w2,w3,w6,w5,w59],[w0,w1,w2,w3,w6,w5,w65],[w0,w1,w2,w3,w64,w5,w4],[w0,w1,w2,w3,w5,w4,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 349) (nx := stop_x_8) (decHints stop_P 11695 [0xe2a0e2fdfd2260e2,0xb1e23af0e230e2a0,0x4f3e2cbf4b1e2fb4,0xe240e2a0e2522e,0x4b0e20b0e29bf202,0xa0e211f0e23b01e2,0x270b74b75745f7a7,0xbaa55a2c3f5e272,0x4b0b522f4b5e2a0b,0xe2f5e24b224b9e25,0x5b3b3b06d3b3b1e2,0xf030303b05b3b3b0,0xe3b0cbcb0e3b00b,0xb4c3f3b23b3b07b6,0xb0d62f00b2f45b5,0x22511f203b020d0b,0x420025b45b440045,0x11f0b094f0d5b22,0x523b0011f202052e,0x3b3b011f23b02522,0x5b3b3b05b3b3b0fd,0x3b08d2df030303b0,0x2df7b0e3b0cbcb0e,0x3b0fe2dfc3f3b25e,0x84f0024f45b5b43b,0x22c3f514f0b0b14f,0x53f3b3b03b3b5e2f,0xb2245b45b440043b,0xb096f14f3b003b5,0x2e043f20c3f5014f,0xb14f3b11f5211f25,0x3b03b11f20e3b003,0xb0ea2df3b3b0ab3b,0x33b05b3b3b05b3b3,0xb60e3b0cbcb0e3b0,0x345b5b433b23307,0x3223200260b0b630,0x2320025b45b43003,0x330030e03300e32,0x323023223200202,0xf3b3b00b2df3b3b0,0x3b3b05b3b3b0fa2d,0xcbcb0e3b033b05b,0xf33b24e2df7b0e3b,0x345b5b43300f2d,0x3ca0df0b0bca0df3,0x33b003b39a1df223,0x3b32235b45b4300,0x320330330333b0,0x32ca0df20e30303b,0x33b323b3b003b3b3,0x5babab21cabab20e,0x261ab2cb1ab23ab3,0xab3ab2623b23b2ab,0x3321121e11e31ab1,0x232aa21a4b13e322,0x2112322323324e32,0x32231e2323223223,0xb0e2322a0e2a0e23,0x3322dbf8e24b0e24,0x31e23322a0e2a0e2,0x8e24b0e24b0e2f2f,0x6e274b74b1e37a7a,0xe23e35e21ea1e323,0xbc5e31e273f5e23a,0x3a4f31c80e76f81c,0xf680e9b869b682df,0x812f52ff82df86b3,0xe76f8abc1e344f36,0xb4b89b9b3d7f3a80,0xa6f2c82b3f9b84b9,0xe364f244f0e3282c,0xd7f3e380e76f8bc1,0xf8b3fb3f80e9b89b,0x1e9b76f8e3b3f855,0xf9b3e3b3fbc76fbc,0x3f7f3e31e9bae3e7,0x6f276fa5b24e354f,0x2cb4b623f2f35ba7,0x2623b23b26264bcb,0xb1e3a76f76fa364f,0x23322c2c29b4b4b9,0x232aa29ba4ba3e32,0xb4b2322323324e32,0x2b4f3f5f22322324,0x612231313b022323,0x2c220f7425573037,0x2212df702072c247,0x3b07212110b20b71,0x1a50e21127b17202,0x135312c5a12c520f,0x4b1fb4b2c12c107f,0x21230e7198f0d2c1,0x1c20f1a331122e4f,0xb0e10e51c4f120f,0xe1257272712210b1,0x5210b0b120f55a50,0x11f0b508f1722725,0xc1111f2722725521,0x8f2c2c2271221122,0x672c3b0222c22c21,0xa420e33b07566226,0x330203324a2c220f,0x26264b0b20b0b62,0x7572c2c532c26202,0xa2c520f2ca5abf2c,0xb4b54b0b2c50e2a,0xf20fa331e22e30d,0x5520d0b0b0d1e3a2,0xf0b0ba4e32c2332,0x233224e322325522,0x2c22332552322323,0x76e3232b6f32c223,0xe7115e3771c0e71c,0x131162f0e71e16b0,0x1373a7711c7711e3,0x712c1216b1714b17,0x1c7717332320e321,0xdf116b17112e3731,0xc14e310e370e1b41,0x100fe311c1c111c1,0xc6f328f0e311e31e,0x71c1c7e324e322e3,0x31c73a0df8b3a0df,0xb9b766b682df376e,0x45ffaf766bf679b6,0xf8a1c1e3ab367b2f,0x89b9b373a80e3a0d,0x2c826bf9b84b6b4b,0x27c1df0e3282c06f,0x3a0df71c1e323dbf,0xb76b74e373a0df1c,0xc4f76bf6bf79b6b9,0xa0df5e3ab0e36bf7,0x3a0df1c9b1c6b1c3,0xae338f9b3e36bf1c,0xe39b1e36b9b6b9b,0xdf2d2d4e358f348f,0xf78f60d2d2d1edb0,0x5e360d34f63f9b2d,0x4f22f0c2df0af60d,0xdb0df2d388f360d9,0xb1dff9f0d2ddb0df,0xfbbf0d1e338f30df,0xf2d0e388f0e30d08,0xdf2d1e30d2ddb0d,0x1e0d3fb2e30d2ddb,0x8b25e336f3f6fbe3,0xf2f3221e3778b277,0x776b2776b2332233,0x72729bf272eb0df2,0x721e71e376e31e73,0xa78b0e70e3723327,0x32aa26ba4ba1e377,0x6b0e74b0e70e2322,0xe31e23322772c722,0x24b4b231e2323325,0x1af383f2236b2233,0x270e270e27223232,0x270e270e2720200e,0xe262e23b02211f0e,0xe23271e271e29e70,0x4e2a0b0baa55a274,0x4b0b50af4b3e2727,0xe2727ae27234e25,0xe2ab6e23e1df8e27,0xc2772c277420e732,0x110b277127702072,0xe7123b072027b172,0x71711c77171126d0,0x11f27210b170e157,0xc55a70e12772e271,0x171a7255210b0b11,0xb0b5bbf172271c77,0x37713117f7255216,0x171716b121127227,0x2c2272c17122114b,0x2ab212377272ebf7,0x72723272722e3112,0xab1ab1ab0e32e212,0xc33a0e321122e133,0xab22ab2aa21a4b11,0xb22c323fb4b388f1,0x1ab22fb12112322a,0xa2a20e316f22ab22,0xb22d2df83f23f5f2,0x27b611f24bcb2cb4,0x62611f2e2f23e1df,0xdfa7b7b11f22ab2,0x28f3348fa590df59,0xbf2c11f2fb4b4bfb,0x65f68f11f218f2ce,0x3a4c1dfab26f2ab2,0xabd2fba4ba590df3,0xa22a11f2bda590df,0x311f23fb4b3f6ffb,0xb2322d4f32b6f2c3,0xfb4bfb2fb4bfb4bf,0xd2e32fb4bfb22e3f,0x73fbd590df590dfb,0xbfb3d2df1af33b4f,0x5f7b11ffbcbfbcbf,0x590dfbdcbfbfe2f7,0xbc6f3358fbd590df,0xfe2f75fe6fd6f1ef,0xdf33bd5c1df3c1d,0xfbd590dfbd1efb59,0xf3fbfb336ffb590d,0xfb27ffb39a1df32a,0x8f12231353b0201e,0x425512152c23030a,0xb255120e5442c255,0xe20e0121e012160,0x303050a45020f450,0xf65650fb4b556050,0xf43520223055093,0x260b0b65005420f2,0x452252ba0df2502,0x422442002640b440,0x251e0552e0560565,0x252262500360df,0x512172c20052b8f5,0x5120e7442c255425,0x522121e012160b25,0x35353b020303037f,0xb76700578b740e0,0x2272e2502ba0df27,0xa42002640b440047,0x5674224720f45050,0x7730503053e0560,0x4b5605066200271e,0x52d8f50025507227,0x23f5f2300e203700,0x23cb23321e323233,0x306233230307b63,0x4ac0dfac0df40e32,0xba0df264b4b63003,0x8fba0df2b8f0d8f0,0x44b43003be1df00c,0xdf2bd0ac0df0bd26,0x330334bd00bd4ba0,0x300cf0303030300,0x6fb2fb0fb0fb2330,0xb4f0e30fb4b005af,0xdfbd1e37b33cbce3,0xefb1e3bdac0dfac0,0x1e34af43f57f47f1,0xdfbdac0dfbd1efb,0xffb1e30f1df4e3ac,0x6182f1611efb3f1d,0xf182f1182f1182f1,0x382f31e11e38b182,0x1df1601df8bbd11e,0xcb161367f3bd8b60,0x601df18b5e361cb1,0x12e367f31601df8b,0xfe316b6b17e31e,0xc6c66c6c666c6c66,0x61e36c66c66c6c66,0xa0dfbdbc1e36c31e,0x9b66367f3bdbc1ee,0xdfbc5e366cb9bcb,0xb9b667f3e3bc1eea,0x69b9b6ea0df8e369,0xb67b6ae385f9b3e3,0x37b2e31e67b67b67,0xd741df741df2d37b,0xb65e385f367b7b62,0x11726e37b6e367b7,0x52775b277427712,0x172110b27712771e,0xb73b123b03b0e07b,0x22e100717170e033,0x41121272e23b027,0x5b3b2002145b140,0x5172275b3b3b03b,0x7503b03b053e055,0x13b03b00b1200202,0x7af3b3b07122110b,0x73b00723b3b002,0xb2ab7323b3b003b2,0x1df2721df75b237a,0xdf7323737f25b772,0x1f267cb2cb762fc2,0xb2323bd3f23b2331,0x57df1df71c75b3b3,0xf3b3b11f270b76b7,0x5b55bab72ab2727a,0x3b20d5b0b5b721df,0xf0b595f0d722723b,0x3b2722723b3b2511,0xf3b2270d220d723b,0xb3b13b211f2e8fe5,0x5b3b3b05b3b3b0a,0x613b0cb13b06c3b,0x3b07e2df3b303b3b,0xb3e100ab1ab1433b,0xb1400417173b1003,0x72f1745b71001145,0x100105072e072f60,0xe6082f13b01710b1,0x1c45bf05bf41c05,0xb6c6c6059f61ff8f,0xb82df68af69b09b9,0xf0192df5306c09f0,0x441e5bf440e03512,0xc0b6c6661fa3f61f,0x6c63b009f01e60b6,0x52ca6f2c3cf556c6,0xf0e061f041e5bf45,0x6000e61e6c6a3f61,0x61f045506f56f556,0xf44004646c45bf40,0xc6046f6c61f6545b,0x6600605051e06c06,0xb06c6702df06566c,0x3b3b05b3b3b063b3,0xbcb0e3b061f3b05b,0x303b3b07b60e3b0c,0x5b433b3b08e2df3b,0x60b0b661f006c45b,0x52c2c53b3b003b3b,0x3b003b5b45b44004,0xe06c6061f65b45b4,0x560b63b003b05052,0xe160e106c3b3b03b,0x61f0111c0111c060,0xe10a0f1e10103030,0x2f01130110142df1,0x140e11c0e10e0316,0xe12c2e11e07e16c1,0x1010e00e11c1e150,0xe140041e152e105e,0xc2f1011741c71002,0xf04e1001105072e0,0x33113b6c0e0114c,0xf11c00e616611330,0x6c01c12a0df02a0d,0x6059f61f10303310,0xb02df19b09b9b6c1,0xdf130abab0a82df6,0xdf440e031b2f0292,0xf0bc2f2e1441e2a0,0x3b0d02df01e10bc2,0xcc02df557b16c100,0xc2a0df14552c55f2,0xc1e10e01012a0df1,0x556ab1ab06116c16,0xdf4061f0451c4f1,0xdf4100114c2f12a,0x6c605cf161f1542a,0x6c006c105051e010,0xc1e02df0151c2f11,0xf0b01df12d066106,0xb112df1602d1b01d,0x7b67b17b09c2df7,0xb6cf061f0303061f,0x43194f01c2df1307,0x5cf61f2e1b01df1,0x567b16cf061161f0,0x14004147b1108f1,0x1cb7b654b01df410,0x105051e0517b1100,0x10e0610e07b119f0,0x2e03b0e030e010e0,0xf11e0b90df11e03b,0x102e10e013e0cc2d,0x12e01e11e01012e0,0x1e11e012e0101e10,0x11e07b12e01e41e0,0xe015e010e018e0cb,0x3b1011e01e11e019,0x3b05b13b05b13b06,0x7b3b1cc2df03b060,0xfd2df13b03b3b0cb,0x2df15b1414f13b0,0x3b7b13b03b3e100b,0x1145b1400412c15,0x2df607b15b45b410,0x3b007b105052e080,0xe207b13b01517b11,0x103b0113b0113b00,0x1e1014f1e10103b0,0xb00de2df110fd2df,0x2e132e13b2003b3,0x1221121210222e10,0x21e140040e12121e,0xb11212415b224200,0x5102052e0510115,0xe122121001200120,0x123b3b0020e12120,0xe07b1123b1001200,0x2c0e12c0e1a10e22,0xe2df2e1fb4e13131,0x1fd0e1311e231e10,0x211224e152e11c1e,0xe11c55a3e1251121,0x1121241722721121,0x22721121c2f1e11c,0x21e12011202a5f17,0x2c220e12120e1221,0x2ab1123b10212212,0xe01010ab3b112c20,0x1033b3b03b103b12,0xab1ab1413b0de2df,0x417173bab3e100,0x45b73b003b145b14,0x5072e0cb0b06cf17,0x3b710b113b007b10,0x7b3b3b07af3b3b0,0x3b05b3b3b05b3b3b,0xb0e3b0dc2df03030,0x1e2df7b0e3b0cbc,0x3b0fe2dfc3f3b3b3,0x3b03b03b3b03030e,0xf00e02df45b5b433,0x2cc3f57b0b0b7b4c,0x3b03b03b3b518f2c,0xb45b45b440043bab,0x19f7b3b003b5b45,0xe0b8f50c3f50cb0b,0xb7b3bcb57bcb0b52,0xe12c53b7b1e3b003,0x520f2ca5d92df2c1,0x4b54b0b110e2aa2c,0x3b2c05331e22e311,0x62c62c3b202ab262,0x21121e11e3120f1a,0x210b0b16e32c20e3,0xfa422c24a3223255,0x322323233223e320,0x322321120332020e,0x2323220b1620b261,0xb3b02c3202620262,0xe92df3b3b01b2df3,0xb05b3b3b05b3b3b0,0x7b3b3b0cb3b3b033,0x1e300f2df33b330,0x45b5b40e30303303,0xb6f1e360b0b63003,0xb45b430033b003b3,0x330333b003b1e35,0x1e300303b0033033,0x33b3b003b3b0e3cb,0x23b06230323b03b3,0x30303b05b23b05b,0x623b0cb23b0ac2df,0x323b0c3f2303b3b0,0xb022e1008cf15b14,0x4116f22c3f5ab203,0xb2242002145b1400,0x2e014f0b0812df15,0x123b00180df20205,0xe2120c3f23b02522,0x22c0e2a0e2a0e230,0x16de210e210e230e,0x5a213e211e21229e,0x1e1a2e246e21e1a5,0xe202912df6e214b,0x6e212e213e211e20,0x116f0e2ab0e23b20,0xdfdbed0df12ddb66,0xdb7b522df12d1ed0,0x3d9f631cbcb990df,0xdb617b17b161cb13,0xc3134fdb2c2df13,0x67b1522df16110c1,0x322dfd9f222dfd9f,0xf12b1e1d9f1d9f61,0x17bed0df7b11fb1d,0xb17b7b1d1f660c7b,0xd9f7b62b0ced0df2,0xb62b16617b17b2e1,0x17b7b1422df7b162,0xdfdbed0df15bdb66,0xb13631cbdb5b1ed0,0xb17b1ab990df131c,0x3db613b13b161337,0xc310f0dfdb0f0df1,0x9f161d9fd9f10c10,0xe167b11990df161d,0x1f660c10f0df12b1,0xb17b17b990df7b1d,0x12b0c9b0df2b17b7,0xb62b16611d9f667b,0xdf7b17b17b2e162,0x11cab14e37b7b10f,0x31e13c0e1ab1abab,0x116b6b11e1c1e317,0xd7faaf31a3f332df,0x1ab0e11cabab1ab3,0xb0e1a21df11f61df,0x1c111c1c1337133a,0x16b31e131c1c311c,0xe1367f129f77f33,0x6111c0e11c3e1d9f,0x16bae1ab2e1ab0e1,0x11c0e1a0f0e1fb0e,0x39e1613130e11c0e,0x64e11c1e130e16b1,0x11c111e61e16bbe1,0x72e161e171c1c74e,0xe1cb6e16b7e1766,0xb0e13c6111c0e11c,0x6b0e16b8e1ab2e1a,0xe131a0f0e13130e1,0xb8e1ab1e164e11c1,0x130e11c0e11c4e16,0xe630e16b139e1613,0xe171c1c74e11c111,0xe16b7e176672e161,0xf1140e11c0e10e00,0x62e13b010ab8e161,0xe11c1e150e12c0e1,0xb0e10105e1010e00,0x1513131103060e1a,0xc00e1002e140041e,0xf1011741c7111c01,0x3010061f00100c2,0x2e1001105073061f,0xe1a0f1e1010042df,0x31011742df00e101,0xc7711e3011542df0,0x1714b171373a7711,0x212e321712c1216b,0xe37311c77173e3ab,0xe1c41df116b17112,0x1c1c103fe310e370,0x71c0e71e311c1c11,0x11e31e106fe3771c,0x42df3377116b7113,0x2df7111e3942df36,0x8b410e0133771154,0x61377f344b9f1b9f,0xdf07b271610b10b1,0x282f13b0703b0742,0xce2df2642df0e37b,0x2df0abbcf111e323,0xfe32df3b0103b054,0x142b2df3b2dfd32d,0xe077f31b9f8bb9f,0x82f11a0f1a0f1103,0x2e36714cf07082f6,0xf732df832df3328f,0x162f010a32dfb32d,0x1146b13003abccf1,0x1e382f18b0b9f08b,0x33b9f41c0b9f01c4,0x300e303030300330,0xb0a0f13030303003,0xe3c2f336b1a0f06,0xb6b106b0ecffcf11,0x82f311e3a0fa0f6,0x9f8b5b70e311e303,0xb7329f35b8bb9f7b,0xf0e37b6bcb7cb6b7,0xdf73e31f2df3942d,0x2df3b73b842df032,0xf8bb9f78b4b2dff3,0x76b76b2e329f37b9,0xf7bafdcf33c6f2e3,0xb6b8b1e3232df784,0x9f8bb9f8b1e3a0f6,0xfa0f0e3a0f00fe3b,0x33a0f6ba0f6b442d,0x65b0e63636cb682f,0x6ab2e65b6e61df0e,0xe63b63b2e633663,0x6b890df36a0f0e63,0x3e6052df66b890df,0x890df61e6b6e6a0f,0xfa0f6b4e6a0f3e6,0xe6a0fce67b0e66ba,0xa90dfabab0e6a0f8,0xbab19babab1990df,0xeab111cabab11ca,0x1ab16ab16ab33113,0x37ab19b73161ab16,0xc80e1c81c1cab6ab,0xe1cb69b1e6161e11,0x779b89b877111e61,0xabab0e11cabab1ab,0x1616ab1ab1ab0e16,0xc2e6ab1719b7ab0e,0x171c1c7166116611,0x6671660e10e63c16,0x617619b6160e1617,0xcabab13b3b17619b,0x313abab15babab11,0xab1cb1ab1a92dfab,0x6ab13133ab1ab161,0x3ab7ab17b7bab731,0x52dfab11cabab1ab,0x13b1ab2e1ab1ab15,0x1fab7ab1ab713bab,0x15b1c11c5b1c5b13,0x2df175b1c713b3b1,0x13b3b1131f6b6bd5,0x3b1716b2e177c7c7,0x5b410e03b31f131f,0xdf1e0bcf1445b15b,0xb10b161b92df852,0x3b0303b07b27261,0xdf2317b2280df23,0xf3b3331f7227b228,0x2df10e5b146d3bca,0x1e1ccf100652df35,0x3b03b03b0280df2,0xf226f0e231f7723b,0x3b010caf3b14c1d,0xb2145b140043b03b,0x3b72275b23b03b05,0x2df15b3b3b03b05b,0x280df0031f0b0e5,0xdf2031f77c03b03b,0x3b03b0062df00be1,0x6b23b03b031f27c0,0xdf3b11c2f72c2f21,0x1f3b6b3b103b0262,0xb0280df31f127123,0x5b70e3b1123b3b03,0xb5b4f0df74f0df8b,0x52df3737c032df75,0xcb7cb6b7b7c92df9,0xcbcb462df7377b6b,0x52df39f3331f77b7,0xdf8b4f0df75bfdb,0x7c7752df452df74f,0x31f776b76b232df7,0x1df31f3c1df731f7,0xf0e3bb52df39f75c,0xb4f0df5b7c5b3b53,0x5b75b8b731f5b6b5,0x6bf52df31f5b3b3b,0xf7c7c31f77c31f6b,0xf6b77c3b3bdaf74a,0x362df31f31f76b31,0x280df0e31f6b3b3b,0xb19bab6131cb9b66,0x6618c0df6613361a,0x66331136abab111c,0x9b63161616161661,0xc0df80c0c0e63661,0x9b1e6161e10c80e8,0x9b89b8111e6119b6,0xc8c0df10c9b89b8,0x160e10e60e18c0df,0xb860e16119b69b16,0x618c0df2e69b1819,0xc16180c9b8166116,0x1611e61660e10e63,0x619b616619b6160e,0x61d9fd9f61cb9b1e,0xdf0e61c661cb0df6,0x3161616161661052,0xdf0c0c0e636619b6,0x69b60e10c0c1ecb0,0xb111e6116161669b,0xdf0ccb0df10c5e9,0x6169b1e10e60e1cb,0x19b19b9b60e16161,0x169b61cb0df2e69b,0x1619b0c9b0c16616,0xe11e61660e10e63c,0x661616619b616162,0xe63131cb69b6363,0x11c1c1ebb0df1c1c,0x11616166cb69b62e,0xb6b1e9bfb6b111e6,0x1bb0df6619b9b61f,0xf0e631330e611c66,0x1616161abab1052d,0xdf11c36619b6316,0x10e60e1bb0df1cbb,0x60e161ab1616ab0e,0xdf2e69b16b19b6b,0xb1c16616169b61bb,0xe10e63c1616b1c9,0x9b616162e11e6166,0xc02f02f0c0e3661,0xab1cb9bcbcb9b9b1,0xbcb9b9bcb9b9b3c1,0x39b9b316c6c13c1c,0xab0e102f0c02f10c,0x3c1ab13c1992df3c,0x1613c19b9b19b9b1,0xc02f0c139b1360e,0xc19b0c9b0c3c13c1,0x11e30c9b310c6c13,0x6c19b16c1319b31e,0xb0e39b19b9b339b1,0x3c1e02f1e39b19b9,0xf6c3ccb9bcbc72df,0xf082df36c46fe72d,0xfd72df3c3e02f3e7,0x3c322df222df892d,0xf36c6c5cf49f6c6c,0x2f02f3c338f182d,0x2f36c02f02f6c3c,0x2df36c3c3c6c302f,0x482df382df333c28,0x90df8440e0385f6c,0x6672f332df8440ef,0x6c66c0e60b6c0b8,0xc82c8553e63b009f,0x2f040ef90df84552,0xe6c86332df80e07,0x66d02df006c66c66,0x566ab630ab036c38,0x90df4072f0455885,0xdf01c44004646c4f,0xdf4f90df41c0f90,0xe72df6c72f654f9,0x72f006c06c06c6,0x6050530ab0306c,0x66c69b6c609b00e6,0xc6492df0609f6c05,0x306af5392df03506,0x82e1440e1c8440e0,0xab111e01e10b6b0b,0x14772c82c8776ab6,0xb1e10e01011cabab,0x1ab1ab06ab116c1a,0x1c04ab171576abab,0x1c41001141c11c40,0xf1741c71c4ab0ab0,0xc2e0106c6049f172,0x1001050730ab0306,0x716b19b1ab0ab061,0x3706c169f01ab6c0,0xabc1e30df1df7ab0,0xb9b3aaf3a80ed5f8,0x8242f9b84b9b4b89,0x244f2e3282c3cf2c,0x380ed5f8bc3e364f,0x42f80e9b89baaf3e,0x3e342f8c02df842f,0xe9bd5f01fe37c1df,0xbc1e3d5fbcd5fbc1,0x3d5fd5f1c8d5f81c,0xe9b05fe3082df9b3,0x9b9b689b869b1e31,0xf68392df8642f3e3,0xe344f33512df612d,0x11313a80e1c8a1c0,0x6f2c820e14b6b4b8,0xab3e32320e3212c5,0xab0e14e311cabab1,0x3ab0e1071df119b1,0x111c1c11c8e3ab1e,0x1ab11cab1e311c1c,0xe3182df1331cabab,0xb1ab1611e31e103f,0x1ab1ab1613e39b1a,0xe92f440e0ab338cf,0x9b0b9b66377f3441,0x492df07b26c0e60b,0x26c63b0702df03b0,0x33f5f2f7f322e37b,0xf472dfb62dfc62df,0x2f03b0392df0372d,0xdf562df662df3b01,0x41e92f4862df962,0xc661e9b677f30e03,0xc6e02df069f06c66,0xf772df3348f2e366,0xb0972dfa72df672d,0x52dfab352dfb2f0a,0xb492f30303552df6,0x6c4bc092f06c4649,0x2f41c092f01c41e3,0x30330382df9b339,0xf3003300e3030303,0x60e303030eaf882d,0x39b339b69b09b09b,0xb0c82dfd82df660e,0x306c361e31e9b609,0xe92f5bbc0e361e30,0x9b7b9b329f35bbc1,0x54f4e37b9bcb9bcb,0x572dfd62df33b4f3,0x62df3b35f3b692df,0x3bc1e92fbca62df7,0x358f2e31e9b29f3e,0x792dfb72df872df3,0x2e3752df452df24f,0xc92fbc1e31e9b92f,0x9e3482df9b3392fb,0xf9b0e39b3e3982df,0xab366c331e9be82d,0x6841df0e65b6361e,0xe6336631e60eab5b,0x69b0e630e63b63b2,0xb6abab6ab1cab1c3,0xb6ab69b66ab66aba,0xf2e6ab9bab9bab6a,0x69b1c9b1c5e6841d,0x9b2e69b03fe67b0e,0xdf665b5b0e3b0e6,0xbd5b65b662f2df5f,0x633b33b9e63630e6,0x5b30e69e2df636ab,0xb8e65b5f0df5f0df,0x1babfd92df1b61e3,0x3b5b65b65b65b65b,0x61b5b5f0df5b5b3b,0x3e63b3b3e63b3b4e,0xb5b1e3b66e92df3b,0xf2df81fba2df81f5,0xbd5b81f5b81f81f3,0x31b31b372dfe62df,0xbeb66dd42dfa42df,0x3fd3b6eb66dcbebc,0xb6d31bab6deb33b3,0x5b1e81f5b31b6eb7,0xdf1b1b972df672df,0x6debeb6da32df732,0xdeb0e3b9a2df3beb,0xf5b1b5b1b1efd1b6,0x3b3b5beb5beb5b81,0xa2df6d1b5bfc5b5b,0xb3b3beb1b6deb1b2,0xbeb6d3b3b6deb2e1,0xdebfd3b1b1bfceb1,0xbca2df5b440e03b6,0x5b45b45b5b4f2df5,0x2df1e0472dff62df,0x6d1e0b66de42dfb4,0x3b0303b07b26d26,0xb0e2336d57b26d23,0xb4ab3bcaf3b3562e,0xa72df772df41e5,0xb0b6db32df832df,0xb03b03b03b06d26d,0x5f268f0e26d56d23,0x3b3b03b03b03b056,0x5b25b45b44004caf,0x3b5b2245b23b03b0,0xdf6d5b3b3b03b05b,0x3b06d006d0b03a2,0xf00c8f20fd51b03b,0x6d21b03b03b05a2d,0xb52eb25fc23b03b0,0x3b07a2df3b6d3be,0x21b3b26d3beb3b3b,0xb23b3b03b06d6d3b,0xa2df81f5b5b1e3be,0xb81f81f5f2df81fd,0x2df072dfbd5b81f5,0x2dfc42df31b31b57,0xfdcbfccbfc7bfdf4,0x6d6dcbfd33fd1b7b,0xfb52df39f31b7b7b,0x872df5b1e81f5b31,0xdbafdcf1b1bb72df,0xd6f1efd1bfdfcfcf,0x3baa2df3b1be6ffd,0x5b1b5bb52df39f0e,0xbfc5bfc5bfc5b81f,0x2dffd5b3b3b5b1b5,0x1bfd1b1bfdfc1b4a,0x3b3b6a2df1b47f1b,0xfd6d1bfc6dfc1b1b,0xdfcfd3b3b8a2dffd,0x1ab1ab3b3b10e6df,0xb13b3e1ab1ab16ab,0xcabab15bab171713,0x1ab13ab316abab11,0x1313161ab161ab16,0x65b31f4f7ab137ab,0xc713b3b115b6165b,0x713b3b111e6175b1,0xb2df3b17162e1766,0x167b110c10c3b611,0x72dfa90df61522df,0xdf61892dfa90dfd,0x2b1e1661a90df1a9,0xf660c17b7b11f9f1,0xc2d1421df12d0cd1,0xdf2b17b7b1421df0,0x1a90df7b62b0c421,0x17b0e17b1522df7b,0xcbdb7b7b1dd2df7b,0xdf36cb131cbab2df,0x6162b62b16613a90,0xc2df132b617b17b1,0xfb2df7b1311cf2b3,0xf72f2e10c147b7b1,0x6cf067b1172f0049,0x147b11bbf1566161,0x21df02d410014004,0x521df4521df42d05,0x7b0611001cb7b654,0x72f2e0517b17b160,0x72f030cb2dfbb2df,0x6cf7b00505372f30,0xdf03507b15c2df01,0xe10c10c3095f54c2,0x1e31e11e3182df32,0x11e310c0c12e388f,0x12d0c1e310c621df,0x3621df0c2d1621df,0xc2df1611e31e13fb,0xb2df7e3622df1613,0xc2df161be3db2dfe,0x2d88f33812df1614,0xf7b62d3f0df3f0df,0x3282df37b67bdd2d,0x1a2df1e367b7b61e,0x4fdb3c2dfdb0a2df,0xdf7b6152df252df3,0x7b7b61e37b67b3f0,0xb3f0dfdb2d2d1e36,0x637b33f0dfd1f2dd,0x7fe361e367b67b6,0xb7b661e38c2df37b,0xa0df46337b7b667,0x2df367b7b640a0df,0x5c2df07b6330038,0x2df3f6f1e37b619f,0x4f04c2df02a2df3a,0x647b4d52dfe52df9,0x2d00a0df07b43003,0xa0df02d41e37b4,0x7b637b30a0df42d,0x60e37b337b67b07b,0xdf7b7b607b07b7b6,0x30303030822df922,0x2e3030303003300e,0xdf2d61e30307b36,0xfb2df7b2d0a0df0a,0x5e3482df37b422df,0x6f6c2df4a2df336f,0xb2d0a0df7bf52df9,0xdf2d0a0df2d5e37,0xe38c2df0e3cb30a,0xdf7b7c2df8b2df7b,0xf147b9e3a22df722,0x1f317b030611901d,0x10063e161f0059f6,0x901df05b1107f156,0x2f14004901df15b0,0x54901df4100114c,0xcb07b65b2df13b3b,0xb03060cbcbb90df1,0xf1ae2df031303b03,0x61f6c2f061f130a8,0x50503b03b0e0c2f,0xc2df0151c2f11001,0x2e0ab01414082f1d,0xab3e0ab02e12e01,0x142e042e04017176,0x744742e042e0144,0xe0703ae00b0e011e,0x3bbe0bb2df11e050,0x2e066e070e03b0e0,0xe050054e071516c,0xab036c41cab4005,0x6abab0ab06cabab3,0xab56ab0066ab6cab,0xb0501df05b4ab17f,0xdf4072f04501df45,0x1df44004646c4501,0x6ccb0663b3b05450,0x35303b03b03060cb,0x72f63037f5be2df0,0x6c06c60cb2df6c,0xf050fd0df503b03b,0x2df06566c6600672,0xf6e378b78b06c6ec,0xdf76b76b1e3682d,0xb5b73e37212df7eb,0xa01df75b8ba01df8,0xdf8ba0f6b6b8b1e3,0xf2f2e3eb0df8ba01,0xf6766bcb7cb6b673,0x36eb0df3b73b1d2d,0xe36ba0f6ba0f06fe,0xc1e33d2df32d2df3,0xab9babae3ab1cab1,0xaba5fab4a0dfab9b,0xc0dfbc0df5b1c3e3,0x3bc0dfbc0df5b1cb,0xc9b1c9b1cbc0df2e,0x2e34a0df1cbc0df1,0x9bcb9bcb9b69b3ab,0xcf3b4d2df64a0df6,0xdf9b7e364a0df3b7,0x9b7e34a0df3e3db2,0xe1ae31ab1ab7e31e,0xaa3e3ab20e321122,0xb11c2e31c1caa1c8,0x21cab32232aa21a4,0x4b110e21cabab2ab,0x233220e2c822111e,0x222e3eb2df15e31e,0x232323231e232233,0x29b13223211233ab,0xf22323229b1ab2ab,0x912df2ab2ab24a0d,0x41a0df1a0df4ab32,0xdf0ab0372df172df,0xeaf3abd22df022,0xe360066c0fc0f633,0xdf45b01a0df05b41,0xf41a0df303031a0,0xf633b01e3400464c,0xc0fc0fcb07b66b2d,0x30300e303060cbcb,0xf0e300e300e301e,0xe303303b0330e0c,0x1e400e302e360060,0x2df0bcf2e0472df0,0x60df060b0b61e088,0xd4f2233060df2e00,0x62df2e05a2df03,0x2e0402e42e042e04,0xb62e042e04032234,0x30e032e0cb0b1e07,0x21e0330030e030e0,0xe033e00b3e032e06,0xe031e00cf25e03b0,0x3c0f2e0c0f0e03b0,0x5d2df060332c0f2,0xf300300c0f0c0f2e,0xf1a0df4033e0060d,0x572df272df41a0d,0xdfe22df9af0ed2df,0xc0f3300982df3032,0x6a2df32af1e31e,0x45b01a0df05b4daf,0x41a0df303031a0df,0xb040041e3c0f4c0f,0xb2df7b7b2dfc0f33,0xb0cbcbc0fc0fcb08,0x7b3060df3301e37,0x330c0f0e301e303,0x3b033000f1df1e3,0xd2dfc0f0e3c0f0e3,0x60df33c0fc0f006,0xfa90dfabab1ab1ab,0xbab1ab1abab1992d,0x71e1ab1ab116ab1a,0xab15bab1c661c171,0x7b117b7b11cabab1,0xbabcbab71c1c717b,0x667b1ab3abab131c,0x172b6716611a90df,0x61317bab1ab133ab,0xf7ab137ab13b13b1,0xb17b0e17b131041d,0x1df7b177b1001df7,0x1df801df5b77b104,0x142df66a82df5b80,0xf14f63b3b667b7b6,0xf5b65b14f98f0e2d,0xb3b5b65b7b5b801d,0x614f5b801df5b5b3,0x63b3b66f12df667b,0xb663b3b6693f614f,0xb7b61e2df3b67b67,0xf5b9c0df9c0df5b3,0x667b7b6ecf66c82d,0xdf5b65b1efb63b3b,0x3b3b5b65b7b5b9c0,0xf667b6fb5bfb5b5b,0xfb6fb63b3b66c12d,0x7b7b67b63b7b3b66,0x43b7b6fb3b67b7b6,0x6fcf00d82df45b5b,0xb23b03b07b267b7b,0xa2df3b5e3f22fb57,0x4262df3b3b03b07,0xb03b05b25b45b440,0x3b05b3b5b2245b23,0x12df607b65b3b3b0,0xb57b03b03b07b00d,0x3b05d2df005af20f,0xb23b03b07b2603b0,0xb3b7b3b7b527b267,0x3b07b7b3b27b3b2c,0x9c0df5b3b623b3b0,0xcccce82df5b9c0df,0xb9cf2e2df7b442df,0xb8a2dffb27f1efb7,0xdf5bcc5b362df3b3,0x5b7b5b9c0df5b9c0,0x7b5b3b3b5bfb5bfb,0x12dfb12dfcc8b2df,0xdffb3f1df1efb7be,0x2dffb7bcc3b3b6d2,0x5b740e7b2ecb7b3e,0x1f270b76b700faf7,0xab2303b03223b001,0x25b45b440047227,0x275b23b03b05b220,0x11f0b00c2df0d72,0x7303b030bc2df3e,0xb23b03b062200202,0xf23b023b3b07227c,0x143011f23b032011,0x3b03b3e10061f15b,0x13b0303b613bab10,0x5b1400412c1533b3,0x13b03b05b1100114,0x1f6061f15b45b45b,0x61f003b0061f006,0x82f10505303b03,0x13b03b07b3b6113b,0x3b3b0510b1cb3bcb,0xf13b031082f13b01,0x2f006c45b5b4302c,0xb003b6c3b60b0b67,0xab3b303b033b31e3,0x45b4400452c2c53b,0x3b05b3b3b003b5b,0x72f65b45b45b3b3b,0x6c003b006c006c60,0xb003b0505303b030,0xb6cb3b3b03b063b3,0x6c3b3b00e3b0560,0xb30bf1df3b3b033b,0x151292df1701df15,0x180df21de2df122e,0x2327b11e4f22c3f5,0xb1701df5b55b316,0x5b5225b23b3b215b,0x1df55b2701df25b,0xb2114f0b51c2df17,0x320d2df5522523b3,0x4f11180df235a8f2,0xcb162cb261522121,0xc3f2fe2dfc3f3b22,0xf32ee2df3b2323b2,0x1df5b3b3b23b23c3,0x21e61e35b821df82,0x2f92df6322323b3b,0x65b65b1e3ab662ab,0x625b5b322323b3b2,0xe323e3821df65b2,0x20e32321e3220e32,0x2626636223323b3b,0x2320f2df33b220e6,0x3b32320e32332323,0x7274b76b1e371c7a,0x32323e32ab23322c,0x2232aa2a0fa4ba6e,0xdf75b2941df25b73,0xe3223323323e3941,0x23324b4b20e32321,0x2cb762cb2673a0f2,0x32321f2df3ce2df2,0xfaab323b2623b262,0xb4b4b9b1e3ad5fd5,0x3dbf220e322c2c29,0xa29ba4ba5e32323e,0x5b2d5f25ba32232a,0x3223323323e3d5fa,0x2324b4b20e32321e,0x22cb4b62cb264b32,0x323b2623b2622323,0x22e100ab1ab1464f,0x11ab22ab723b00ab,0x2145b140043bab,0x3b0bd3b5b3b72272,0x2df1acf3b5b3b3b0,0x2072e06c0df0b04c,0x30bd2df3b9d2df00,0x7221200233b303b0,0xbcb13b03b07b3b61,0xb3b00e5f23b02cb3,0x69f75b743b11f23,0xf73b7b3b70b77b70,0xb9a2df3b7ebf77e5,0xb45b440040e3b003,0x75b3b3b03b05b3b5,0xc2df7b3b003b745b,0x30ec2df00cb0b05,0x2e0d8f50e5f7303b,0xb7cb3b3b03b07b3b,0x3b003b3bcb77bcb0,0xe8fe5f0e3b0331e,0x303b3b03b0333b03,0x792df75b743b7b3b,0xf22e5f770b76b700,0xe3b03baa2df3b775,0x5b45b440043b31f1,0x3b5b3b3b003b7227,0xdf3b5b3b3b03b0bd,0xb06c2df101dfc22,0x57f20e5f70101df,0xb03087f3bad2df3e,0xf726c0df2733b303,0x3b7b0e3b003b3be5,0xbcb3b3b03b06e2df,0xf3be5f23be5f2cb3,0x3b3b0e8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 106 = stop_d_9.length := by decide +kernel
def stop_d_10:=[[w11,w0,w1,w2,w3,w6,w5],[w33,w0,w1,w2,w3,w6,w5],[w119,w0,w1,w2,w3,w5],[w49,w0,w1,w2,w3,w6,w5],[w215,w0,w1,w2,w3,w6,w5],[w134,w0,w1,w2,w6,w5],[w25,w0,w1,w2,w3,w6,w5],[w158,w0,w1,w2,w3,w6,w5],[w7,w0,w1,w2,w3,w6,w5],[w43,w0,w1,w2,w3,w6,w5],[w0,w1,w8,w2,w3,w6,w5],[w0,w1,w8,w2,w6,w5],[w0,w1,w2,w3,w6,w64,w5],[w0,w1,w2,w3,w6,w5,w109],[w0,w1,w2,w3,w6,w5,w4],[w0,w1,w2,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 106) (nx := stop_x_9) (decHints stop_P 1421 [0xbd1e9a0dfbdbd0e3,0x7f96f1e362f43fbd,0xbfbcbfbcbfb7bfb4,0xf52f2cf9bf7b11f7,0xbdfb63ffb7b11f12,0x324fbd9a0df9a0df,0x9a1df11f1efbb2f3,0xfb363ffb3311f84f,0xbd1efb9a0df33bd3,0x3fbfb311fbd9a0df,0xf311f3fbfb394ffb,0x331efb31efb2e353,0xb3fbfb73ffb34ffb,0xbd0e3e2f0e362f3f,0xe37b3e39d0df0e3,0x2e345f0e37b0e3cb,0xe3bd9d0df9d0dfbd,0xa6f55fba0df1efb1,0xdfbd1efb5e3ba0df,0xdf1e3ba0dfbd9d0,0x7f3e31efb00fe3ac,0xcb7bcb7b1e3e7f3d,0x7bcb337bcb7bcb7b,0xf021dfbdfbcbcb1e,0x7ba4f3344fbd021d,0x33bd3fbfb37bcbcb,0xfb37bcbcb7b021df,0x3e3cbcb3f7f7b3fb,0xf5bbd3b0e7b37bcb,0xbbd5b8b0df3b8b0d,0xdf18f33b361fb4f3,0xbcb3b1ecb7b3bbe1,0xcb28f3b57f7bb6f7,0x3f12f3b7af16f33b,0x5b8b0df8b0df5b3c,0xcb7b06f61f61fc4f,0xbcb7b28f3b0e7bcb,0xbc3f84ffb1dfc3f7,0xbcb5b8b0df5b61f5,0xdf5b5b3b3b5b7b5,0xecb08f7bc3f5b8b,0x61fc3f7b3b3b7b7b,0xcb3b3bcb7b61fa6f,0x6f3b7bcb7bcb7b7b,0xebf6b4f3b3bcb7bc,0xf5bbd3bcbf664f3b,0x6bd5bfe0df3bfe0d,0x6cb3bcb67b3b7b7b,0x45f3bdf1df62e37b,0x5bfe0dffe0df5b33,0xb66cbcb660f3360f,0x335b353f26f363b3,0x3b3b5b65bcb5b60f,0x360f635bfe0df35b,0x61e37b1e37b63cb6,0x1df3b336cb363b3b,0xecb60f7ecb3cb63c,0xdff31df2d3cbcb31,0xecb60f3360f2df31,0xb60f3360f3fbfb31,0xe3cb3cb3fbfb31ec,0xbdab1e3cbcbfbcb3,0x1caa0dfabaa0df1c,0xf7bab60f48f60fbd,0xbab7babfcbabcba0,0xb82f64fab6af68f7,0x33e2fab95fd6f337,0xaa0df1caa0dfab1c,0xf360f0e348f60fab,0x2f82fab0ea0fab58,0xfab3382fab06fab8,0xa0f1c60f331c33b2,0x1caa0df1caa0df1c,0xf60f31caa0df382f,0xf360f360f60f360,0xfb90dfa0f82f2e36,0x6f65f33a0fa0f3a0,0xabcb7bab3a4f82fe,0xd7b7babe31df7b7b,0xb627f63ab367babb,0xb67bab7b67bab7b7,0xc37b7babfb7b3ab7,0x6ab6abf9fab1cab1,0xbab67bcb7b7bab7b,0xf661cabfbabfbab7,0x67b7b667b7b6e31d,0xfb2e6cb667b61efb,0xb7b67b0e67b66fb6,0x7b7b6fb7b67b7b6c,0xfbd2ef3fbdf3f0e3,0xb9b7b36f60f48f60,0xaf7b6c7bf6fcb9bc,0x7b6cb4ff5fbf1df1,0x3362fd3fe8f2af33,0xf60f0e360f33ef3f,0x6c6cf9f1e9b07f48,0xf3af336c6cc4fd4f,0xf60f360f360f3324,0x3f6cf3f9b9bf3ff3,0xf3f3ff3f36cf3ff,0xf60f383f17f60f6,0xc2e360f360f60f36,0x8f339b9b39b6c9b6,0xcb7b7b344f6ce3f9,0xd7b7b6ff0df7b7b6,0xb7b678f636367b6b,0xb367b67b67b67b67,0xff0df2d37b7b6fb7,0xb58f6607f2dff0df,0x67b7b67b60e7bcb7,0x7b6ff0df662d1efb,0xefb67b7b67b67bcb,0xfb6fb2e6cb667b61,0x7b6fb7b67b67b3e6,0x2d980df980df2d7b,0x67c1df7bd8f7b7b6,0x60f60f3317f60f7b,0xb67b6cb7bcb7b7b6,0xf7b7b63fbfb367b7,0x3360f7b6bd7b980d,0xb6cb7bcb7b7b660f,0x7b63fbfb367b7b67,0xb67b67b67b60e3cb,0x67b1e37b6fb7b337,0xb62e363633cb7bcb,0xcb7b337b67b67b67,0x2f37b6fb7b0e37b6,0x7b02f980df980df0,0x3383f60f7b38ffbf,0x7b08f75f7b60f60f,0xf980df7b394ff4f3,0xdf7b60f3360f7b02,0x2f980df37b02f980,0x7ba8f31e7b0ecb30,0xb8f37f3e360f37b3,0x4fab1cab5b3f7f7b,0xabcbab7bab72fabd,0xb7bab28f3b7bcb7b,0xb9a1dfabe5f7b7ba,0xb5b8d0df5b72f5ba,0xd5b5b3b3b5b7b5bc,0xdf5bbd3b8d0df3bb,0xbe5f5b8d0df5b8d0,0x3b3b7b7b0ecb75f7,0x64f3b33bc8f4af7b,0x72f55f72fe5f372f,0x3bcb3b0e7b3b3b7b,0x3bcb7bcb7bcbcb7b,0xcb7b46f3b7b28fcb,0x2f54fa3f3b3e5f3b,0x33afab1cab1c33bf,0x180dfabfbabfbab3,0xffb3fb3abfb1dfab,0xfbee0df331c2e363,0x180df1cee0df1c1e,0xe0dfabbd1c3fbfb3,0x4ffbee0df1cbdabe,0x26f3180df3fbfb3f,0xfab330cf0f1df2e3,0xfb3fbfb31efb33e2,0xb3cbfb7babcbab7b,0xa3fab7b180df31ef,0xfb4c1df5c1df7bab,0x90df290df5b63ffb,0xbcb7b65f3398f5b2,0x6f3b46f3bcb7b7bc,0xbf334f0efb3cb7bc,0xbf12f3ba3f3be4fd,0xb5b290df335b0afb,0x290df3bcb5b7b5bc,0x5b35bfb3cb5bbd3b,0xf5bbd3b290df3bbd,0xb3cbcb337f7b290d,0xb0e33c1df3b33cb7,0xb3393f5af3d7f33f,0x3bcb3bcb7b3345f3,0xcb37bcbcb3cb7bcb,0x3bcb3b1cf67f7b7b,0xcb7b7b37b31ecb7b,0x290dfbd0e7b2e3cb,0xbe6f33e3fbd290df,0x373f0efb3fbcbcbf,0xbd88f35ff8f3e1df,0x3fbcbcbfb290df33,0xdfbd290dfbd3fbfb,0xb33fbcb3b8ffb290,0x22f33f1df3e7f33f,0x85ffbcb3fbcbcb33,0xecbfbcbfbcb]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 16 = stop_d_10.length := rfl
def stop_d_11:=[[w0,w1,w2,w3,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 16) (nx := stop_x_10) (decHints stop_P 60 [0x3f60f60f62f1e3bf,0x24fcbd3fcbcb84f4,0xffb52f94ffbcb45f,0xcb3bf3bf60f60f3b,0xbcb3bf3bfcb3bfcb,0xbb2f53ffb3bf3bff,0x2f60fcb60fe2fcbc,0xecbfb12f60ffbcb2,0xbf96fcbcbfbcbfb1,0xfb35fcb9]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 6795472578441781280
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 5) (p1 := 7) (p2 := 23) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127850__k14

theorem PEqualNP.Outside.V_meta_127850__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6795472578441781280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6795472578441781280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127850__k14.upper, PEqualNP.Outside.V_meta_127850__k14.lower⟩
