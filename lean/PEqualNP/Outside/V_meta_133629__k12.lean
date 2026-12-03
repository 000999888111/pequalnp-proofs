import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133629__k12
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
def g_bank:=gB [0xfcfcfcfcfcfcfcfcfff0fff0fff0fff0ffccffccffccffcccc00cc00cc00cc00ffff8888ffff88880000f0f00000f0f0fffff0f0fffff0f08888888888888888,0xf000f000f000f0050505050505050500f0f08080f0f0808ff00f000ff00f000f8f8f8f8f8f8f8f80000888800008888eeeeeeeeeeeeeeeea0a0a0a0a0a0a0a0,0x707070707070707000ff00f000ff00f000ff000000ff00000000f8f80000f8f800aa00aa00aa00aa0f0f00000f0f0000aaa0aaa0aaa0aaa0ff008800ff008800,0x8080808080808080c0c0c0c0c0c0c0cffcc0000ffcc00008800880088008800f000f000f000f000aa00aa00aa00aa003333000033330000eeee0000eeee0000,0xaaaa0000aaaa0000f0f07070f0f070703030303030303030fff00000fff00000f0f00000f0f00000f0f0f8f8f0f0f8f8808080808080808000f000f000f000f0,0x44444444444444440a0a0a0a0a0a0a0affa0ffa0ffa0ffa0eeeecccceeeecccccccc0000cccc00000f0c0f0c0f0c0f0c0f0ff0f00f0ff0f0f0f08080f0f08080,0xffff0808ffff080800cc00cc00cc00cc00fc00fc00fc00fca8a8a8a8a8a8a8a80000cccc0000cccc0000aaaa0000aaaaf0fff0f0f0fff0f0ffffff00ffffff00,0xff000000ff00000070f070f070f070f00f0f0f000f0f0f00ffff8800ffff8800ffff8080ffff8080fafafafafafafafaeeaaeeaaeeaaeeaafff0f0f0fff0f0f0,0xffff7070ffff70700000f8f00000f8f0f0c0f0c0f0c0f0c0fffcfffcfffcfffc22222222222222225555000055550000eeaa0000eeaa0000fcfc0000fcfc0000,0xf0f0f000f0f0f077007700770077007777707077777070fffff8f8fffff8f8ffff0f00ffff0f00f8f0f8f0f8f0f8f0fff0ff00fff0ff0000f070f000f070f0,0xff70f000ff70f00ff00ff00ff00ff0fc00fc00fc00fc00d0d0d0d0d0d0d0d0f0faf0faf0faf0fabbbbaaaabbbbaaaa3300330033003300ee00ee00ee00ee00,0x333033303330333000000808000008088888808088888080fffff000fffff000f7f0f7f0f7f0f7f08f008f008f008f00f0f0f000f0f0f000fff0f8f0fff0f8f0,0x300030003000300aaa8aaa8aaa8aaa8ececececececececaa0aaa0aaa0aaa0a000a000a000a000a0000eeee0000eeeebbbb0000bbbb00006666666666666666,0xf0000000f000f00ff000f00ff0000ff008800ff0088f0fff000f0fff000ffff7700ffff770080f080f080f080f00f00f0000f00f000faf0faf0faf0faf0,0xaaaaaa00aaaaaaa0a0aaaaa0a0aaaa0000ff000000ff007777000077770000ff88ff88ff88ff88f000f0f0f000f0f0ff888888ff888888ff000f00ff000f00,0xfafa0000fafa0000aa88aa88aa88aa88ccffccccccffcccc0000fcfc0000fcfcf8f80000f8f80000ff30ff30ff30ff30f3f3f0f0f3f3f0f0ffa00000ffa00000,0xff0aff0aff0aff0a5050f0f05050f0f04444cccc4444cccc33ff000033ff0000dddddddd000000001111000011110000bbffaaaabbffaaaa4444eeee4444eeee,0x2a2a2a2a2a2a2a2aeaeaeaeaeaeaeaea3232323232323232c8c8c8c8c8c8c8c84c4c4c4c4c4c4c4cb0b0b0b0b0b0b0b0f4f4f4f4f4f4f4f4f2f2f2f2f2f2f2f2,0x787800007878ffaaffaaffaaffaaa0aaa0aaa0aaa0aaff0f0000ff0f00005f005f005f005f0002aa02aa02aa02aac0c0c0c0c0c0c0c05454545454545454,0x7f7f70707f7f7070787878787878787800ff008000ff008000ff08f800ff08f8777778787777787800ff088800ff088870ff70f070ff70f0ffff7878ffff7878,0xfffff8f0fffff8f070ff707070ff70708f8f8f008f8f8f00f800f8f8f800f8f8f8f8f800f8f8f800f8f80808f8f808080808f8f80808f8f88f8f80808f8f8080,0xf0f07000f0f0700ffff80f0ffff80f00000f7f00000f7f0fffff7f0fffff7f08800f8f08800f8f077ff70f077ff70f00f0f08000f0f0800ffff70f0ffff70f0,0xff70ff70ff70ff70ff00f700ff00f700ff00f800ff00f800fff0ff70fff0ff70f0ff8088f0ff80880fff08880fff08887700f7f07700f7f088ff80f088ff80f0,0x880888088808880888f888f888f888f88080f0f08080f0f0f7f7f0f0f7f7f0f07070f0f07070f0f0f8f8f0f0f8f8f0f0f070f070f070f070f0f8f0f8f0f8f0f8,0x88ff888888ff8888008888880088888880808888808088888f8f88888f8f888888880808888808088888f8f88888f8f80808888808088888f8f88888f8f88888,0xcccccc00ccccccc0c0ccccc0c0cccc0c0ccccc0c0ccccc0a0aaaaa0a0aaaaacc0ccc0ccc0ccc0c888800008888000000880088008800888800888888008888,0xfcf0fcf0fcf0fcf0fc00fcfcfc00fcfcccfcccfcccfcccfc00300030003000305f5f00005f5f0000a0a2a0a2a0a2a0a2cc00cccccc00ccccaa00aaaaaa00aaaa,0xee00cc00ee00cc00ffccccccffcccccccfcccfcccfcccfcc8888aaaa8888aaaafcfcf0f0fcfcf0f088aa88aa88aa88aaff330000ff330000f0fcf0fcf0fcf0fc,0xcc00ff00cc00ff00eeeeaaaaeeeeaaaa44440000444400000000eeaa0000eeaa1155000011550000eeaacc00eeaacc00]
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
def s0s:=Packed.states g_in2 g_bank 8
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
def s1s:=Packed.states g_in3 g_bank 8
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

def s2_T:Nat:=0x1a1a1a1a1a1a1a1a
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,3,4],[0,2,5,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,8,16]
def s2_QM:List Nat:=[1,4,32,64,0x80]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 31 32 0x421 0x7fff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 8
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [63]
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 4:=lowSearch s2_B s2_l_3 (by decide+kernel)

def s3_T:Nat:=0x2e2e2e2e2e2e2e2e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[1,2,3,5],[0,4,6,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,32]
def s3_QM:List Nat:=[1,16,64,0x80]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 15 16 0x1111 0xffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 8
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 1 [63]
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nx:=[]) (s3h 0 3 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 3:=lowSearch s3_B s3_l_2 (by decide+kernel)

def s4_T:Nat:=0x7a407a407a407a4
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xcc00cc00cc00cc,3,[0,2],true):=mkSlice (w:=2) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_1:SliceProp true s4_R s4_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_2:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f,3,[3,1,0],false):=mkSlice (w:=0) s4_B s3_B s3_L (by decide+kernel)
theorem s4_s_3:SliceProp true s4_R s4_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],false):=mkSlice (w:=1) s4_B s2_B s2_L (by decide+kernel)
theorem s4_s_4:SliceProp true s4_R s4_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s4_B s1_B s1_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xcc00cc00cc00cc,3,[0,2],true),(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f,3,[3,1,0],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false),(0x3333333333333333,4,[0,3,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s4_s_0
 · exact s4_s_1
 · exact s4_s_2
 · exact s4_s_3
 · exact s4_s_4
def s4_C:=uC [0x40060080080005]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[2,5,7,8,9,10],[0,1,3,4,6,11,12,13,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[4,32,0x80,0x100,0x200,0x400]
def s4_QM:List Nat:=[1,2,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 5 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65539,6) else (10,6)) else (65544,5)) else (bif bt v 4 then (65541,5) else (65538,5))) else (65537,3)) else (1,2)) else (0,1))
def s4s:=Packed.states g_in4 g_bank 8
def s4h:=Packed.hints s4_code
def s4_d_4:=s4s 10 [0x324221f787631327a9c7c71ddc4cbac710f169f]
theorem s4_l_4:LevelN true s4_T 4 s4_d_4:=levelStep_fast (nx:=[]) (s4h 2 8 [0x7e]) s4_cfg (LevelN_nil true s4_T 3) rfl (by decide+kernel)
def s4_x_4:=toC256 s4_d_4
def s4_d_5:=s4s 7 [0x1000c3ef00e36985c041f]
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nx:=s4_x_4) (s4h 57 8 [0x1c913511b9f31b962725753fc95cfb4f5781d2c45]) s4_cfg s4_l_4 rfl (by decide+kernel)
def s4_x_5:=toC256 s4_d_5
def s4_d_6:=s4s 1 [0x7f]
theorem s4_l_6:LevelN true s4_T 6 s4_d_6:=levelStep_fast (nx:=s4_x_5) (s4h 11 8 [0xf3331e]) s4_cfg s4_l_5 rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 7:=lowSearch s4_B s4_l_6 (by decide+kernel)

def s5_T:Nat:=0x1818181818181818
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[3,4],[0,1,2,5,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[8,16]
def s5_QM:List Nat:=[1,2,4,32,64,0x80]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 63 64 65 0xfff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s5s:=Packed.states g_in3 g_bank 8
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 15 [0x4a788e423408f88e8d39712c6c46445c32cb8a8898548888724019]
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nx:=[]) (s5h 0 3 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl (by decide+kernel)
def s5_x_2:=toC256 s5_d_2
def s5_d_3:=s5s 12 [0x25078070918382e0e8080bc10e09000f]
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=s5_x_2) (s5h 12 3 [0x340d00d]) s5_cfg s5_l_2 rfl (by decide+kernel)
def s5_x_3:=toC256 s5_d_3
def s5_d_4:=s5s 1 [63]
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nx:=s5_x_3) (s5h 6 3 [0]) s5_cfg s5_l_3 rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 5:=lowSearch s5_B s5_l_4 (by decide+kernel)

def s6_T:Nat:=0x25c025c025c025c
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xa0a0a0a0a0a0a0a,3,[1,3],false):=mkSlice (w:=1) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0x3333333333333333,5,[0,3,2],false):=mkSlice (w:=0) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xff00ff00ff00ff,3,[1,2,0],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a,3,[1,3],false),(0x3333333333333333,5,[0,3,2],false),(0xff00ff00ff00ff,3,[1,2,0],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
def s6_C:=uC [0xc105402100404418808411011052020080080008]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,16,64,0x200]
def s6_QM:List Nat:=[1,2,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 8 0x7ff 0x800 0x100200400801 0x7fffffffffffff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65539,5) else (12,5)) else (bif bt v 4 then (11,5) else (8,5))) else (bif bt v 3 then (65541,4) else (65537,4))) else (bif bt v 2 then (bif bt v 3 then (2,4) else (1,4)) else (65544,3))) else (0,1))
def s6s:=Packed.states g_in4 g_bank 8
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 2 [0x6a50e55a23e]
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nx:=[]) (s6h 0 11 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl (by decide+kernel)
def s6_x_2:=toC256 s6_d_2
def s6_d_3:=s6s 7 [0xcfd48b66a49533a943156a378307223f1]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=s6_x_2) (s6h 3 11 [0xfb9]) s6_cfg s6_l_2 rfl (by decide+kernel)
def s6_x_3:=toC256 s6_d_3
def s6_d_4:=s6s 7 [0x706224eb3d352225156b630733]
theorem s6_l_4:LevelN true s6_T 4 s6_d_4:=levelStep_fast (nx:=s6_x_3) (s6h 19 11 [0x3cf770bd32b1ccac309]) s6_cfg s6_l_3 rfl (by decide+kernel)
def s6_x_4:=toC256 s6_d_4
def s6_d_5:=s6s 5 [0x780c3e38da60d1f]
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nx:=s6_x_4) (s6h 34 11 [0x1ba734bb4c93f69a76aa286c5]) s6_cfg s6_l_4 rfl (by decide+kernel)
def s6_x_5:=toC256 s6_d_5
def s6_d_6:=s6s 1 [0x7f]
theorem s6_l_6:LevelN true s6_T 6 s6_d_6:=levelStep_fast (nx:=s6_x_5) (s6h 7 11 [0x8c4]) s6_cfg s6_l_5 rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 7:=lowSearch s6_B s6_l_6 (by decide+kernel)

def s7_T:Nat:=0x1898189818981898
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xff00ff00ff00ff00,5,[0,1,2],false):=mkSlice (w:=8) s7_B s5_B s5_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[8,16,0x80,0x800,0x1000]
def s7_QM:List Nat:=[1,2,4,32,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 0x7ff 0x800 0x100200400801 0x7fffffffffffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in4 g_bank 8
def s7h:=Packed.hints s7_code
def s7_d_5:=s7s 1 [0x7f]
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 4) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 6:=lowSearch s7_B s7_l_5 (by decide+kernel)

def s8_T:Nat:=0x606060606060606
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s8_B s0_B s0_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[1,2],[0,3,4,5,6,7])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,4]
def s8_QM:List Nat:=[1,8,16,32,64,0x80]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 63 64 65 0xfff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in3 g_bank 8
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [63]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 4 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 4:=lowSearch s8_B s8_l_3 (by decide+kernel)

def s9_T:Nat:=0x6a6a6a6a6a6a6a6a
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s9_B s0_B s0_L (by decide+kernel)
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
def s9s:=Packed.states g_in3 g_bank 8
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [63]
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 4:=lowSearch s9_B s9_l_3 (by decide+kernel)

def s10_T:Nat:=0x6aa06aa06aa06aa
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s10_B s8_B s8_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s10_B s2_B s2_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,32,0x80,0x200,0x400]
def s10_QM:List Nat:=[1,4,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 3 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65539,2)) else (0,1))
def s10s:=Packed.states g_in4 g_bank 8
def s10h:=Packed.hints s10_code
def s10_d_5:=s10s 1 [0x7f]
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nx:=[]) (s10h 4 6 [83]) s10_cfg (LevelN_nil true s10_T 4) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 6:=lowSearch s10_B s10_l_5 (by decide+kernel)

def s11_T:Nat:=0x8f808f808f808f8
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s11_B s3_B s3_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[8,16,32,64,0x80,0x800]
def s11_QM:List Nat:=[1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 8
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [0x7f]
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 4:=lowSearch s11_B s11_l_3 (by decide+kernel)

def s12_T:Nat:=0xbcbcbcbcbcbcbcbc
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[2,3,4,5,7],[0,1,6])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,16,32,0x80]
def s12_QM:List Nat:=[1,2,64]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 7 8 0x1249 0x7fff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in3 g_bank 8
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [63]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 4 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 4:=lowSearch s12_B s12_l_3 (by decide+kernel)

def s13_T:Nat:=0x25caa50025caa50
def s13_R:List Nat:=[0,1,2,3,4]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,16,18),(2,0,4),(3,1,9),(4,2,18)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x303000003030,3,[0,3],true):=mkSlice (w:=4) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0x808080808080808,3,[3,4],false):=mkSlice (w:=3) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xa0a0a0a0a0a0a0a,4,[3,1,4],false):=mkSlice (w:=1) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0xc0c0c0c0c0c0c0c0,4,[4,0,3],true):=mkSlice (w:=6) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_6:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,6,[3,1,2,4],false):=mkSlice (w:=1) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_7:SliceProp true s13_R s13_T (0xc0c0c0c0c0c0c0c,4,[0,4,3],false):=mkSlice (w:=2) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_8:SliceProp true s13_R s13_T (0xffff0000ffff0000,7,[0,1,2,3],false):=mkSlice (w:=16) s13_B s6_B s6_L (by decide+kernel)
theorem s13_s_9:SliceProp true s13_R s13_T (0xcccccccccccccccc,7,[0,2,3,4],false):=mkSlice (w:=2) s13_B s4_B s4_L (by decide+kernel)
theorem s13_s_10:SliceProp true s13_R s13_T (0x3333000033330000,5,[0,3,2],false):=mkSlice (w:=16) s13_B s5_B s5_L (by decide+kernel)
theorem s13_s_11:SliceProp true s13_R s13_T (0xff00ff00ff00ff,4,[1,4,2,0],false):=mkSlice (w:=0) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_12:SliceProp true s13_R s13_T (0xff000000ff0000,3,[1,2,0],false):=mkSlice (w:=16) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_13:SliceProp true s13_R s13_T (0x3333333333333333,6,[0,3,2,4],false):=mkSlice (w:=0) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_14:SliceProp true s13_R s13_T (0xcc00cc00cc00cc,3,[4,2,0],false):=mkSlice (w:=2) s13_B s3_B s3_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x303000003030,3,[0,3],true),(0xa0a00000a0a0000,3,[1,3],false),(0x808080808080808,3,[3,4],false),(0xa0a0a0a0a0a0a0a,4,[3,1,4],false),(0xc0c0c0c0c0c0c0c0,4,[4,0,3],true),(0xf0f00000f0f0000,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,6,[3,1,2,4],false),(0xc0c0c0c0c0c0c0c,4,[0,4,3],false),(0xffff0000ffff0000,7,[0,1,2,3],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0x3333000033330000,5,[0,3,2],false),(0xff00ff00ff00ff,4,[1,4,2,0],false),(0xff000000ff0000,3,[1,2,0],false),(0x3333333333333333,6,[0,3,2,4],false),(0xcc00cc00cc00cc,3,[4,2,0],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
 · exact s13_s_4
 · exact s13_s_5
 · exact s13_s_6
 · exact s13_s_7
 · exact s13_s_8
 · exact s13_s_9
 · exact s13_s_10
 · exact s13_s_11
 · exact s13_s_12
 · exact s13_s_13
 · exact s13_s_14
def s13_C:=uC [0x4144090488290901c20c4240680c01602804880109010204424608840c010800e018028040060080080016]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[4,6,9,11,13,15,18,19,20,22,25],[0,1,2,3,5,7,8,10,12,14,16,17,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[16,64,0x200,0x800,0x2000,0x8000,0x40000,0x80000,0x100000,0x400000,0x2000000]
def s13_QM:List Nat:=[1,2,4,8,32,0x80,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s13_C16:=toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 22 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (65544,5)) else (bif bt v 4 then (65539,5) else (28,5))) else (bif bt v 3 then (bif bt v 4 then (18,5) else (9,5)) else (2,4))) else (bif bt v 2 then (65542,3) else (65541,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s13s:=Packed.states g_in5 g_bank 8
def s13h:=Packed.hints s13_code
def s13_d_5:=s13s 10 [0xad1ba24f54e79bc4cce4631a2417568488fafb6d347d]
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nx:=[]) (s13h 2 25 [0x37c]) s13_cfg (LevelN_nil true s13_T 4) rfl (by decide+kernel)
def s13_x_5:=toC256 s13_d_5
def s13_d_6:=s13s 19 [0x958fcf405bca47dfd443f18d9373c8317ef176c7453a640c5fbc5db44fed1327a316ed082f64e2d3f]
theorem s13_l_6:LevelN true s13_T 6 s13_d_6:=levelStep_fast (nx:=s13_x_5) (s13h 90 25 [0x8d8be0117c727121ee6fc357f248108895c12450635c92713700814a49c8dcc3a0fe0146d05e83c89930186d025733c]) s13_cfg s13_l_5 rfl (by decide+kernel)
def s13_x_6:=toC256 s13_d_6
def s13_d_7:=s13s 9 [0x3c200181b1fbc3b4c1a0b8083f]
theorem s13_l_7:LevelN true s13_T 7 s13_d_7:=levelStep_fast (nx:=s13_x_6) (s13h 125 25 [0x94c56c306414ab06aa0a25a14a13a80c88468b07844627c22a611a15a842f87a8116265285691a81e8f214ad196a63c64e995ab9bc8f79424cac9dfd1b3c7c72c9f30637884828]) s13_cfg s13_l_6 rfl (by decide+kernel)
def s13_x_7:=toC256 s13_d_7
def s13_d_8:=s13s 1 [0xff]
theorem s13_l_8:LevelN true s13_T 8 s13_d_8:=levelStep_fast (nx:=s13_x_7) (s13h 11 25 [0x7bccb8e7af41]) s13_cfg s13_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L:LowN true s13_R s13_T 9:=lowSearch s13_B s13_l_8 (by decide+kernel)

def s14_T:Nat:=0x3e3e3e3e3e3e3e3e
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s14_B s0_B s0_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[1,2,3,4,5],[0,6,7])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,4,8,16,32]
def s14_QM:List Nat:=[1,64,0x80]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 7 8 0x1249 0x7fff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in3 g_bank 8
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [63]
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nx:=[]) (s14h 0 4 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 4:=lowSearch s14_B s14_l_3 (by decide+kernel)

def s15_T:Nat:=0xe8e8e8e8e8e8e8e8
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
def s15_Z:List SliceD:=[]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=fun _ h=>by cases h
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[3,5,6,7],[0,1,2,4])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide+kernel)
def s15_PM:List Nat:=[8,32,64,0x80]
def s15_QM:List Nat:=[1,2,4,16]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 0 15 16 0x1111 0xffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in3 g_bank 8
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [63]
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nx:=[]) (s15h 0 3 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 4:=lowSearch s15_B s15_l_3 (by decide+kernel)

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
def s16s:=Packed.states g_in3 g_bank 8
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [63]
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 4:=lowSearch s16_B s16_l_3 (by decide+kernel)

def s17_T:Nat:=0x36e036e036e036e
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf000f000f000f0,3,[0,1],false):=mkSlice (w:=4) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_2:SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true):=mkSlice (w:=1) s17_B s15_B s15_L (by decide+kernel)
theorem s17_s_3:SliceProp true s17_R s17_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s17_B s16_B s16_L (by decide+kernel)
theorem s17_s_4:SliceProp true s17_R s17_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_5:SliceProp true s17_R s17_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s17_B s3_B s3_L (by decide+kernel)
theorem s17_s_6:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s17_B s14_B s14_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf000f000f000f0,3,[0,1],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true),(0xff00ff00ff00ff,4,[0,1,2],false),(0x505050505050505,3,[1,3],false),(0x3333333333333333,3,[0,3,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
 · exact s17_s_2
 · exact s17_s_3
 · exact s17_s_4
 · exact s17_s_5
 · exact s17_s_6
def s17_C:=uC [0x18028040060080080007]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,4,8,32,64,0x100,0x200]
def s17_QM:List Nat:=[1,16,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 7 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65541,5) else (65539,5)) else (65544,4)) else (bif bt v 3 then (65538,4) else (65537,4))) else (bif bt v 2 then (bif bt v 3 then (9,4) else (8,4)) else (1,3))) else (0,1))
def s17s:=Packed.states g_in4 g_bank 8
def s17h:=Packed.hints s17_code
def s17_d_4:=s17s 1 [0xa45b7]
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nx:=[]) (s17h 0 10 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl (by decide+kernel)
def s17_x_4:=toC256 s17_d_4
def s17_d_5:=s17s 4 [0x1b00a3e984b5d]
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nx:=s17_x_4) (s17h 20 10 [0x3ca445a65212b1]) s17_cfg s17_l_4 rfl (by decide+kernel)
def s17_x_5:=toC256 s17_d_5
def s17_d_6:=s17s 1 [0x7f]
theorem s17_l_6:LevelN true s17_T 6 s17_d_6:=levelStep_fast (nx:=s17_x_5) (s17h 13 10 [0x1c9fe8c6762]) s17_cfg s17_l_5 rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 7:=lowSearch s17_B s17_l_6 (by decide+kernel)

def s18_T:Nat:=0xf78f8000f78f8
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,7,15),(4,0,16)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xaa000000aa00,3,[1,2],false):=mkSlice (w:=9) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_1:SliceProp true s18_R s18_T (0x22002200220022,3,[2,4],false):=mkSlice (w:=1) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_2:SliceProp true s18_R s18_T (0xcc000000cc00,3,[0,2],false):=mkSlice (w:=10) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_3:SliceProp true s18_R s18_T (0x8888888888888888,4,[2,3,4],true):=mkSlice (w:=3) s18_B s15_B s15_L (by decide+kernel)
theorem s18_s_4:SliceProp true s18_R s18_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s18_B s2_B s2_L (by decide+kernel)
theorem s18_s_5:SliceProp true s18_R s18_T (0xcccc0000cccc,4,[0,2,3],false):=mkSlice (w:=2) s18_B s16_B s16_L (by decide+kernel)
theorem s18_s_6:SliceProp true s18_R s18_T (0xc0c0c0c0c0c0c0c,3,[0,4,3],false):=mkSlice (w:=2) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_7:SliceProp true s18_R s18_T (0x11001100110011,3,[2,4],false):=mkSlice (w:=0) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_8:SliceProp true s18_R s18_T (0xcc00cc00cc00cc00,4,[0,2,4],false):=mkSlice (w:=10) s18_B s8_B s8_L (by decide+kernel)
theorem s18_s_9:SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false):=mkSlice (w:=1) s18_B s17_B s17_L (by decide+kernel)
theorem s18_s_10:SliceProp true s18_R s18_T (0xcccccccccccccccc,7,[0,2,3,4],false):=mkSlice (w:=2) s18_B s17_B s17_L (by decide+kernel)
theorem s18_s_11:SliceProp true s18_R s18_T (0xa0a0a0a0a0a0a0a,3,[1,4,3],false):=mkSlice (w:=1) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_12:SliceProp true s18_R s18_T (0xcc00cc00cc00cc,4,[0,2,4],false):=mkSlice (w:=2) s18_B s14_B s14_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xaa000000aa00,3,[1,2],false),(0x22002200220022,3,[2,4],false),(0xcc000000cc00,3,[0,2],false),(0x8888888888888888,4,[2,3,4],true),(0x4444444444444444,4,[2,3,4],false),(0xcccc0000cccc,4,[0,2,3],false),(0xc0c0c0c0c0c0c0c,3,[0,4,3],false),(0x11001100110011,3,[2,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0xa0a0a0a0a0a0a0a,3,[1,4,3],false),(0xcc00cc00cc00cc,4,[0,2,4],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s18_s_0
 · exact s18_s_1
 · exact s18_s_2
 · exact s18_s_3
 · exact s18_s_4
 · exact s18_s_5
 · exact s18_s_6
 · exact s18_s_7
 · exact s18_s_8
 · exact s18_s_9
 · exact s18_s_10
 · exact s18_s_11
 · exact s18_s_12
def s18_C:=uC [0x3024286048480c11018541402c440615048c310a182212028614850c110a01230c4246148480800e018028040060080080017]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[3,4,5,6,7,11,12,13,14,16,17,18,19],[0,1,2,8,9,10,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000]
def s18_QM:List Nat:=[1,2,4,0x100,0x200,0x400,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s18_C16:=toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 23 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (65543,9) else (158,9)) else (bif bt v 8 then (157,9) else (51,9))) else (bif bt v 7 then (159,8) else (156,8))) else (bif bt v 6 then (bif bt v 7 then (155,8) else (154,8)) else (bif bt v 7 then (135,8) else (98,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (76,8) else (43,8)) else (bif bt v 7 then (40,8) else (27,8))) else (bif bt v 6 then (bif bt v 7 then (20,8) else (17,8)) else (bif bt v 7 then (14,8) else (10,8))))) else (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (65539,5))) else (bif bt v 3 then (bif bt v 4 then (65536,5) else (9,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (65541,4)) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s18s:=Packed.states g_in5 g_bank 8
def s18h:=Packed.hints s18_code
def s18_d_2:=s18s 2 [0x102354134af61]
theorem s18_l_2:LevelN true s18_T 2 s18_d_2:=levelStep_fast (nx:=[]) (s18h 0 26 [0]) s18_cfg (LevelN_nil true s18_T 1) rfl (by decide+kernel)
def s18_x_2:=toC256 s18_d_2
def s18_d_3:=s18s 29 [0x9caa66e1cb4d8600523e0191aa2522c58a06852258a03410f90cd4832bd14824068f884318087c2402bd149a0850f8020d30f88c4a08f869310c8d46404cd2947ee433e95100b1870a989f08cc248a0f91988978e7b2859]
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nx:=s18_x_2) (s18h 5 26 [0x2f20a4]) s18_cfg s18_l_2 rfl (by decide+kernel)
def s18_x_3:=toC256 s18_d_3
abbrev s18L4:=LevelN true s18_T 4
theorem s18g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s18_T 3 23 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s18_PM s18_QM s18_C16 s18_x_3 Wp hs=true):s18L4 Wp:=levelStep_fast (nx:=s18_x_3) hs s18_cfg s18_l_3 rfl h
def s18d4_0:=s18s 32 [0x91808033218b72e452528e9cfa51659b3154cc0c48a199a2a7259632950964146722932cb480a1a1414472595352a0b918e1a9f0591414e612c5a404fd069141725a1243ec67a1c809db5218bb1679]
set_option maxHeartbeats 0 in
theorem s18l4_0:s18L4 s18d4_0:=s18g4 (s18h 40 26 [0x719480a4b886b814af02e20a22b005350bc817905c46b]) (by decide+kernel)
def s18d4_1:=s18s 32 [0x2ba95b4aca72118096ecc71386a6ae402aa870691534e4178532a9a90401b10df1151446a53cb908c0401b10c954535395de9b1a58f2016353117211e511ca46025aa94a408e456312601a947be79]
set_option maxHeartbeats 0 in
theorem s18l4_1:s18L4 s18d4_1:=s18g4 (s18h 29 34 [0x3731282ee1284014e100532cb2b329]) (by decide+kernel)
def s18d4_2:=s18s 32 [0x32c5397d281281a47281a934ca011b17461881a934ca0b88208ccd9d2cab95c8643281a9341198a06a4d28150007cc4d2502e42301146666106888b1a5852be9cb5c22990401aa7f1]
set_option maxHeartbeats 0 in
theorem s18l4_2:s18L4 s18d4_2:=s18g4 (s18h 65 38 [0xd50356f34638156af3884a4a62379c49716af225b57812a2b096052b08c416]) (by decide+kernel)
def s18d4_3:=s18s 32 [0x2c6184da40163529b5ea39b6a815ad858a4c984802c6a532bb439046231f8975494092ec671366364802b5030b48256423013636998aa42301145c621720a6301180a2003e31f0c48b16281690c9179]
set_option maxHeartbeats 0 in
theorem s18l4_3:s18L4 s18d4_3:=s18g4 (s18h 28 47 [0x1b6c035d91d0036d806bb3f8069b3f94a2b94a7098c0196c210]) (by decide+kernel)
def s18d4_4:=s18s 6 [0xd32a423f8185a158d02724c00087e9]
set_option maxHeartbeats 0 in
theorem s18l4_4:s18L4 s18d4_4:=s18g4 (s18h 3 42 [0x69b3f9]) (by decide+kernel)
def s18_d_4:=((s18d4_0++s18d4_1)++(s18d4_2++(s18d4_3++s18d4_4)))
theorem s18_l_4:s18L4 s18_d_4:=(LA (LA s18l4_0 s18l4_1) (LA s18l4_2 (LA s18l4_3 s18l4_4)))
def s18_x_4:=toC256 s18_d_4
abbrev s18L5:=LevelN true s18_T 5
theorem s18g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s18_T 4 23 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s18_PM s18_QM s18_C16 s18_x_4 Wp hs=true):s18L5 Wp:=levelStep_fast (nx:=s18_x_4) hs s18_cfg s18_l_4 rfl h
def s18d5_0:=s18s 32 [0xa9981891809830029714423d72b54b795291811809918030322e7c8dc854cc0598a0891811809919901830030a1167082460200c0c85a123b0079]
set_option maxHeartbeats 0 in
theorem s18l5_0:s18L5 s18d5_0:=s18g5 (s18h 233 26 [0x9635958354b21d22d63da6a0854102e1c239812c014aae359cc2c02a1228b1c13d3b8b1a95b14496846a6384e1a9cdc20c1802988a97293ac13547830535af9521ab711abca21a0b1c10414df821ad65846350ac710e8b084e109dd162d5563588508bcc14566a10c70a04b02f21]) (by decide+kernel)
def s18d5_1:=s18s 32 [0x1021a4a08110121e20cd9396da20549a4a0408c0401797b218a22ee9754046024eb1ae8d545ba5cd2e25caa6a4230137230035219c23c27c44a8079]
set_option maxHeartbeats 0 in
theorem s18l5_1:s18L5 s18d5_1:=s18g5 (s18h 278 70 [0x829ac2a205e0961f26aa9dee15458bd548e9999c41c4b891c1058014951cc0a9aaa98d52777112770914e64329c5e0c6b1f398e2044d060d71c420389864b98d542963459118aa84aea828ab2b71645064859460d1999716e8ca22638b5a989ba2c9c4630a12a2d28ae2cd42f7107077d282e20b2ac20b8ab48102844e25984c,0x7106b80c29a60a4aea8141fe82589e]) (by decide+kernel)
def s18d5_2:=s18s 32 [0x136c5eb132c5daf20a3332dd4498054e0c60439c0d4846023cc4b8f200f403ea6fe2fa1caa6a4137231b352b94bda5e40202202498910811808a326244009cb6c832069]
set_option maxHeartbeats 0 in
theorem s18l5_2:s18L5 s18d5_2:=s18g5 (s18h 174 123 [0x18ae0d6bba4b6ad1a1357b854a3886b6f3947716ace616128ae0281dc2515cc70c1708ae217b87b4e2460d3f3e87c95575793e06a36984ba2a8a68d134e147a4a4a15f8345a0a4c3e24b150c205c3fa180525c51e74101fd38b0c19ed79af3417302222e75c50c]) (by decide+kernel)
def s18d5_3:=s18s 32 [0x3642b42f30d584cca6cc2da082643e3ae54c40132231e1e9166b97e29f5cbf1e00131a1c63163121ca4665c2cc3b30a11b974b16904df6e5d3f4983e5f64100087f9]
set_option maxHeartbeats 0 in
theorem s18l5_3:s18L5 s18d5_3:=s18g5 (s18h 96 109 [0x8ad80113b0088dcf8111b9f418022f6045ed19d0db994ebad4605ccb77a1897f5ccc34023b62c16b25abd63b0365e9f9f8133b025f6049ec091d99e2008cde7a17f3c01cb66fafef811fb2fe04c6c092d80446c071d81fefafcf9]) (by decide+kernel)
def s18d5_4:=s18s 9 [0x381854eb0c099e10af046231f1ed522049747f1366f]
set_option maxHeartbeats 0 in
theorem s18l5_4:s18L5 s18d5_4:=s18g5 (s18h 11 139 [0x17f3fdf5f7f9abf7f93]) (by decide+kernel)
def s18_d_5:=((s18d5_0++s18d5_1)++(s18d5_2++(s18d5_3++s18d5_4)))
theorem s18_l_5:s18L5 s18_d_5:=(LA (LA s18l5_0 s18l5_1) (LA s18l5_2 (LA s18l5_3 s18l5_4)))
def s18_x_5:=toC256 s18_d_5
abbrev s18L6:=LevelN true s18_T 6
theorem s18g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s18_T 5 23 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s18_PM s18_QM s18_C16 s18_x_5 Wp hs=true):s18L6 Wp:=levelStep_fast (nx:=s18_x_5) hs s18_cfg s18_l_5 rfl h
def s18d6_0:=s18s 32 [0x11ef3144e422025ee62c8510a91d69813f2244088092321e4808311b10074a3800a2341932a89d4c9a39d1c22e47c858804279]
set_option maxHeartbeats 0 in
theorem s18l6_0:s18L6 s18d6_0:=s18g6 (s18h 370 26 [0x8689a2daa23a10e211f2fa83546aed6daff63ed1db1a4ccba45d9fab22260982a67409c285c9d0283844a638af5a6c8d0a1640840969c464bdc60893bde5b4c305de4b54ebdd319df274869030e266888880d18246716a9edcbb4e231b6868e60262b864b8430cee8130c305945bc44282858ccc44c1a27106661e2f03598898,0x151180f88e23e6a05454196a1503cc07d610427ff711ef7119ff495694b6d6ead0c2838d70cee98e55daf3866184b436bee1dd3a7bd0a0e32b4a57410ea5d5dadb5e6e89b576feef1b2b4a148c9117cd296cbd35d4c0]) (by decide+kernel)
def s18d6_1:=s18s 32 [0x703fcf9dbbcf73a76ed1ea44fb8422fda586f04df5fb4fbcc2fdef843f828c9f6e84997e6cef323dc0af08808f225c7e7a02bf2e76c91eaa57825f8c6caf5c8fc2667b]
set_option maxHeartbeats 0 in
theorem s18l6_1:s18L6 s18d6_1:=s18g6 (s18h 176 99 [0x141bbf02836ff40516c097d804aec01f773773c007cd8143b02836807bdae76dfa025b6b025373b407adbfcbf9fac075da3803a6ce00e7b400e5b100396c1600386c026760037ef7006edef86f8078036ec006cdee07804c6c57006bd807a001af7b8034ec17c099d9c01a36004c6c170067d9c42c170066d804b6c096d8148,0x12e0115b002277b8044ef727c44f9c0217672fe2c084dee0103b4050ec0a1d80101bc678807fd9bf9e8bfcfc4cd0f01fb6]) (by decide+kernel)
def s18d6_2:=s18s 9 [0xe5188ff4677a13df41667efba7cff837]
set_option maxHeartbeats 0 in
theorem s18l6_2:s18L6 s18d6_2:=s18g6 (s18h 39 139 [0x127b4bebe00496d1c024762002476112dc5814115c26b84]) (by decide+kernel)
def s18_d_6:=(s18d6_0++(s18d6_1++s18d6_2))
theorem s18_l_6:s18L6 s18_d_6:=(LA s18l6_0 (LA s18l6_1 s18l6_2))
def s18_x_6:=toC256 s18_d_6
def s18_d_7:=s18s 15 [0x2a0eb1807e090040084607840030363fcc7790f4039]
set_option maxHeartbeats 0 in
theorem s18_l_7:LevelN true s18_T 7 s18_d_7:=levelStep_fast (nx:=s18_x_6) (s18h 214 26 [0x27e24782e2cd05c32fa0af5019a2278891e9b42504fa6256913f123cf7c2fad0d599d0e6897606c6d8fbdf0a153b569fec5def8baea6043c4c15d56a91d0a68775d6bed263ad227a247867504f0a8af43dbc09c205b4c3cd227e24788940aea2859021308f43ebc30d8d72786096a6d21860f3a3c11ca974acd3333333333333,0x24d05fa226]) s18_cfg s18_l_6 rfl (by decide+kernel)
def s18_x_7:=toC256 s18_d_7
def s18_d_8:=s18s 1 [0xff]
theorem s18_l_8:LevelN true s18_T 8 s18_d_8:=levelStep_fast (nx:=s18_x_7) (s18h 13 26 [0x4cccccc214f8f]) s18_cfg s18_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L:LowN true s18_R s18_T 9:=lowSearch s18_B s18_l_8 (by decide+kernel)

def s19_T:Nat:=0x6fe06fe06fe06fe
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s19_B s3_B s3_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s19_B s3_B s3_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,3,[0,2,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
def s19_C:=uC [0x60080080004]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400]
def s19_QM:List Nat:=[1,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_C16:=toC16 s19_t.cuts
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 4 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65537,2) else (2,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s19s:=Packed.states g_in4 g_bank 8
def s19h:=Packed.hints s19_code
def s19_d_4:=s19s 1 [0x49f]
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nx:=[]) (s19h 1 7 [2]) s19_cfg (LevelN_nil true s19_T 3) rfl (by decide+kernel)
def s19_x_4:=toC256 s19_d_4
def s19_d_5:=s19s 1 [0x7f]
theorem s19_l_5:LevelN true s19_T 5 s19_d_5:=levelStep_fast (nx:=s19_x_4) (s19h 10 7 [0x2441e]) s19_cfg s19_l_4 rfl (by decide+kernel)
theorem s19_L:LowN true s19_R s19_T 6:=lowSearch s19_B s19_l_5 (by decide+kernel)

def s20_T:Nat:=0xacacacacacacacac
def s20_R:List Nat:=[0,1,2]
def s20_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
def s20_Z:List SliceD:=[]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=fun _ h=>by cases h
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[2,3,5,7],[0,1,4,6])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide+kernel)
def s20_PM:List Nat:=[4,8,32,0x80]
def s20_QM:List Nat:=[1,2,16,64]
def s20_C16:=toC16 s20_t.cuts
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 0 15 16 0x1111 0xffff s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in3 g_bank 8
def s20h:=Packed.hints s20_code
def s20_d_2:=s20s 1 [63]
theorem s20_l_2:LevelN true s20_T 2 s20_d_2:=levelStep_fast (nx:=[]) (s20h 0 3 [0]) s20_cfg (LevelN_nil true s20_T 1) rfl (by decide+kernel)
theorem s20_L:LowN true s20_R s20_T 3:=lowSearch s20_B s20_l_2 (by decide+kernel)

def s21_T:Nat:=0x8b808b808b808b8
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s21_B s3_B s3_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s21_B s20_B s20_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[8,16,32,0x80,0x800]
def s21_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s21s:=Packed.states g_in4 g_bank 8
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 2 [0x401e01d]
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nx:=[]) (s21h 0 5 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl (by decide+kernel)
def s21_x_3:=toC256 s21_d_3
def s21_d_4:=s21s 1 [0x7f]
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nx:=s21_x_3) (s21h 3 5 [22]) s21_cfg s21_l_3 rfl (by decide+kernel)
theorem s21_L:LowN true s21_R s21_T 5:=lowSearch s21_B s21_l_4 (by decide+kernel)

def s22_T:Nat:=0xaafcaafcaafcaafc
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s22_B s20_B s20_L (by decide+kernel)
def s22_Z:List SliceD:=[(0x3333333333333333,3,[0,2,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s22_QM:List Nat:=[1,2,0x100,0x400,0x1000,0x4000]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 63 64 0x41041041041041 0xfffffffffffffff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 8
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [0x7f]
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 4:=lowSearch s22_B s22_l_3 (by decide+kernel)

def s23_T:Nat:=0x2cafac002cafac
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,7,23)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xaa00aa00aa00aa,4,[1,2,4],false):=mkSlice (w:=1) s23_B s16_B s16_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0xaa000000aa0000,3,[1,2],false):=mkSlice (w:=17) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0x505050505050505,3,[1,3,4],false):=mkSlice (w:=0) s23_B s3_B s3_L (by decide+kernel)
theorem s23_s_4:SliceProp true s23_R s23_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s23_B s21_B s21_L (by decide+kernel)
theorem s23_s_5:SliceProp true s23_R s23_T (0x333300003333,3,[0,3,2],false):=mkSlice (w:=0) s23_B s20_B s20_L (by decide+kernel)
theorem s23_s_6:SliceProp true s23_R s23_T (0xff000000ff,3,[0,1,2],false):=mkSlice (w:=0) s23_B s20_B s20_L (by decide+kernel)
theorem s23_s_7:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s23_B s19_B s19_L (by decide+kernel)
theorem s23_s_8:SliceProp true s23_R s23_T (0xffff0000ffff,4,[0,1,3,2],false):=mkSlice (w:=0) s23_B s22_B s22_L (by decide+kernel)
theorem s23_s_9:SliceProp true s23_R s23_T (0x2222222222222222,3,[2,3,4],false):=mkSlice (w:=1) s23_B s3_B s3_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xaa00aa00aa00aa,4,[1,2,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xaa000000aa0000,3,[1,2],false),(0x505050505050505,3,[1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x333300003333,3,[0,3,2],false),(0xff000000ff,3,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xffff0000ffff,4,[0,1,3,2],false),(0x2222222222222222,3,[2,3,4],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def s23_C:=uC [0xc510401210241c2008200800e01802804006008008000d]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[2,3,5,7,8,9,10,11,13,15,18,19,21],[0,1,4,6,12,14,16,17,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[4,8,32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x40000,0x80000,0x200000]
def s23_QM:List Nat:=[1,2,16,64,0x1000,0x4000,0x10000,0x20000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s23_C16:=toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 13 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (20,7)) else (65539,6)) else (8,5)) else (65544,4)) else (bif bt v 3 then (7,4) else (2,4))) else (bif bt v 2 then (65542,3) else (65541,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s23s:=Packed.states g_in5 g_bank 8
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 5 [0xc7550f80e40a447c12eaa31190a14f1207c9]
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nx:=[]) (s23h 0 16 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl (by decide+kernel)
def s23_x_3:=toC256 s23_d_3
def s23_d_4:=s23s 26 [0x48448ebaa88d8ad2a7289748db3572da431d3175188b58c5225a463a43c53d52b74391bd46b15a139909d79a6ae999a8c45b62305352e93b516af147455a207e9]
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nx:=s23_x_3) (s23h 19 16 [0x97e454bd19129efd3a1205c0e]) s23_cfg s23_l_3 rfl (by decide+kernel)
def s23_x_4:=toC256 s23_d_4
abbrev s23L5:=LevelN true s23_T 5
theorem s23g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s23_T 4 13 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s23_PM s23_QM s23_C16 s23_x_4 Wp hs=true):s23L5 Wp:=levelStep_fast (nx:=s23_x_4) hs s23_cfg s23_l_4 rfl h
def s23d5_0:=s23s 32 [0x2fcfdc18897af31fba4dd44d4a225116bb182956e0a749fa83f186f152976f51a82247ec9050e5db83b421220c464bdd88fe4520e4d3a5a465907d]
set_option maxHeartbeats 0 in
theorem s23l5_0:s23L5 s23d5_0:=s23g5 (s23h 89 16 [0x5a48642a1e048b13f511b9891b78ed24a3b751c84bf2e6b33bf029e449d5653f086fd60709323431c0f1c967e78b38ca39ccf17b2a4ca7]) (by decide+kernel)
def s23d5_1:=s23s 4 [0x1da7bab3f706485f]
set_option maxHeartbeats 0 in
theorem s23l5_1:s23L5 s23d5_1:=s23g5 (s23h 9 41 [0x2523d10ac72]) (by decide+kernel)
def s23_d_5:=(s23d5_0++s23d5_1)
theorem s23_l_5:s23L5 s23_d_5:=(LA s23l5_0 s23l5_1)
def s23_x_5:=toC256 s23_d_5
def s23_d_6:=s23s 11 [0x4823080060647fb03f6284a038fc83d]
theorem s23_l_6:LevelN true s23_T 6 s23_d_6:=levelStep_fast (nx:=s23_x_5) (s23h 135 16 [0x3e1aa27984f57f13cd204188bc6e2314d310b7070b94af97e42b44086e348ad7cbc599dc85711909cb9001536ff5a2b4c58b30dd2d5cf195be16279f1382ce078d85f3210e3]) s23_cfg s23_l_5 rfl (by decide+kernel)
def s23_x_6:=toC256 s23_d_6
def s23_d_7:=s23s 1 [0xff]
theorem s23_l_7:LevelN true s23_T 7 s23_d_7:=levelStep_fast (nx:=s23_x_6) (s23h 12 16 [0x19dcc59def29]) s23_cfg s23_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L:LowN true s23_R s23_T 8:=lowSearch s23_B s23_l_7 (by decide+kernel)

def s24_T:Nat:=0x1afe1afe1afe1afe
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x3300330033003300,3,[0,2],false):=mkSlice (w:=8) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s24_B s16_B s16_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0x5555555555555555,3,[2,1,3],false):=mkSlice (w:=0) s24_B s3_B s3_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x3300330033003300,3,[0,2],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,3,[2,1,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x800,0x1000]
def s24_QM:List Nat:=[1,0x100,0x400,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 3 63 64 0x41041041041041 0xfffffffffffffff s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s24s:=Packed.states g_in4 g_bank 8
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 2 [0x14297d0939]
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nx:=[]) (s24h 0 6 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl (by decide+kernel)
def s24_x_3:=toC256 s24_d_3
def s24_d_4:=s24s 3 [0x70743e49b]
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nx:=s24_x_3) (s24h 5 6 [0xb49]) s24_cfg s24_l_3 rfl (by decide+kernel)
def s24_x_4:=toC256 s24_d_4
def s24_d_5:=s24s 1 [0x7f]
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nx:=s24_x_4) (s24h 4 6 [0x79]) s24_cfg s24_l_4 rfl (by decide+kernel)
theorem s24_L:LowN true s24_R s24_T 6:=lowSearch s24_B s24_l_5 (by decide+kernel)

def s25_T:Nat:=0x2acc2acc2acc2acc
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s25_B s1_B s1_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[4,8,64,0x80,0x200,0x800,0x2000]
def s25_QM:List Nat:=[1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 8
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [0x7f]
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 5:=lowSearch s25_B s25_l_4 (by decide+kernel)

def s26_T:Nat:=0x388038803880388
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) s26_B s1_B s1_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[8,0x80,0x100,0x200]
def s26_QM:List Nat:=[1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 0xfff 0x1000 0x1001001001 0xffffffffffff s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 8
def s26h:=Packed.hints s26_code
def s26_d_4:=s26s 1 [0x7f]
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl (by decide+kernel)
theorem s26_L:LowN true s26_R s26_T 5:=lowSearch s26_B s26_l_4 (by decide+kernel)

def s27_T:Nat:=0x88b888b888b888b8
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s27_B s3_B s3_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s27_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s27_C16:=toC16 s27_t.cuts
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 8
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [0x7f]
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nx:=[]) (s27h 0 4 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl (by decide+kernel)
theorem s27_L:LowN true s27_R s27_T 4:=lowSearch s27_B s27_l_3 (by decide+kernel)

def s28_T:Nat:=0x8afa8afa8afa8afa
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x8000]
def s28_QM:List Nat:=[1,4,0x100,0x400,0x1000,0x2000,0x4000]
def s28_C16:=toC16 s28_t.cuts
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 8
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [0x7f]
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nx:=[]) (s28h 0 3 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl (by decide+kernel)
theorem s28_L:LowN true s28_R s28_T 4:=lowSearch s28_B s28_l_3 (by decide+kernel)

def s29_T:Nat:=0x388bbb80388bbb8
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0x1111111111111111,3,[3,2,4],false):=mkSlice (w:=0) s29_B s3_B s3_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s29_B s16_B s16_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0xf0f00000f0f0000,4,[0,3,1],false):=mkSlice (w:=16) s29_B s1_B s1_L (by decide+kernel)
theorem s29_s_3:SliceProp true s29_R s29_T (0xf000f000f000f0,3,[4,1,0],true):=mkSlice (w:=4) s29_B s3_B s3_L (by decide+kernel)
theorem s29_s_4:SliceProp true s29_R s29_T (0xf0f00000f0f,3,[0,3,1],false):=mkSlice (w:=0) s29_B s20_B s20_L (by decide+kernel)
theorem s29_s_5:SliceProp true s29_R s29_T (0xff000000ff,3,[0,2,1],false):=mkSlice (w:=0) s29_B s20_B s20_L (by decide+kernel)
theorem s29_s_6:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f,5,[0,3,4,1],false):=mkSlice (w:=0) s29_B s25_B s25_L (by decide+kernel)
theorem s29_s_7:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true):=mkSlice (w:=4) s29_B s28_B s28_L (by decide+kernel)
theorem s29_s_8:SliceProp true s29_R s29_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s29_B s2_B s2_L (by decide+kernel)
theorem s29_s_9:SliceProp true s29_R s29_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s29_B s24_B s24_L (by decide+kernel)
theorem s29_s_10:SliceProp true s29_R s29_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s29_B s0_B s0_L (by decide+kernel)
theorem s29_s_11:SliceProp true s29_R s29_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s29_B s27_B s27_L (by decide+kernel)
theorem s29_s_12:SliceProp true s29_R s29_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s29_B s26_B s26_L (by decide+kernel)
theorem s29_s_13:SliceProp true s29_R s29_T (0xffff0000ffff,4,[0,2,3,1],false):=mkSlice (w:=0) s29_B s22_B s22_L (by decide+kernel)
def s29_Z:List SliceD:=[(0x1111111111111111,3,[3,2,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xf0f00000f0f0000,4,[0,3,1],false),(0xf000f000f000f0,3,[4,1,0],true),(0xf0f00000f0f,3,[0,3,1],false),(0xff000000ff,3,[0,2,1],false),(0xf0f0f0f0f0f0f0f,5,[0,3,4,1],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xa0a00000a0a0000,3,[1,3],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xffff0000ffff,4,[0,2,3,1],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
 · exact s29_s_3
 · exact s29_s_4
 · exact s29_s_5
 · exact s29_s_6
 · exact s29_s_7
 · exact s29_s_8
 · exact s29_s_9
 · exact s29_s_10
 · exact s29_s_11
 · exact s29_s_12
 · exact s29_s_13
def s29_C:=uC [0x2021028246402050480d1032122024240600b0120282048480800e018028040060080080013]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[3,4,5,7,8,9,11,12,13,15,19,23,24,25],[0,1,2,6,10,14,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[8,16,32,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x1000000,0x2000000]
def s29_QM:List Nat:=[1,2,4,64,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s29_C16:=toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 19 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s29_PM s29_QM s29_C16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (65539,7)) else (bif bt v 6 then (65538,7) else (65536,7))) else (13,5)) else (bif bt v 4 then (11,5) else (7,5))) else (bif bt v 3 then (65544,4) else (65541,4))) else (bif bt v 2 then (65542,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s29s:=Packed.states g_in5 g_bank 8
def s29h:=Packed.hints s29_code
def s29_d_4:=s29s 13 [0xd68df12d5f60172e31ec84eafd3951ca662f950e6aa051d50a2cd57b805d]
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nx:=[]) (s29h 2 22 [0x1ef]) s29_cfg (LevelN_nil true s29_T 3) rfl (by decide+kernel)
def s29_x_4:=toC256 s29_d_4
abbrev s29L5:=LevelN true s29_T 5
theorem s29g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s29_T 4 19 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s29_PM s29_QM s29_C16 s29_x_4 Wp hs=true):s29L5 Wp:=levelStep_fast (nx:=s29_x_4) hs s29_cfg s29_l_4 rfl h
def s29d5_0:=s29s 32 [0x1510afcaf7053f57baf051a0a94854b77ca3d740a32414771da16a811fd00a93f21e4188c91468297b291fa8e474a2751cebd5c8fd4b007d]
set_option maxHeartbeats 0 in
theorem s29l5_0:s29L5 s29d5_0:=s29g5 (s29h 63 22 [0xcc6fc3813d8cc8dd0e52f74dcd3ff9878374fb4e0c377bb81d9d1940bcc2de5cff2c2e4]) (by decide+kernel)
def s29d5_1:=s29s 14 [0x188ddf637a7eef3ddd9fc81f5f9fee4f76e6fb51e9e419b15fb31fd8b7]
set_option maxHeartbeats 0 in
theorem s29l5_1:s29L5 s29d5_1:=s29g5 (s29h 30 29 [0x1ca5780427cc00407f18c052bce2fcc70e1c93]) (by decide+kernel)
def s29_d_5:=(s29d5_0++s29d5_1)
theorem s29_l_5:s29L5 s29_d_5:=(LA s29l5_0 s29l5_1)
def s29_x_5:=toC256 s29_d_5
def s29_d_6:=s29s 15 [0x543f03c060642b0518d8050107f28dde1fbee38fc03d]
set_option maxHeartbeats 0 in
theorem s29_l_6:LevelN true s29_T 6 s29_d_6:=levelStep_fast (nx:=s29_x_5) (s29h 201 22 [0xeef1a2b6e7a8702fa46f898d5a63ea4eea9616e6ea063058e5c18810c222430c1aa0b12b8dd6946f4228b740ce8561bda34a29aaca8a6850b5a8a14744d44b441c25a8ade0537024a21d1da0a4a8baa53708ed688511504a6a8a9150812d1494474a44dda338ef871276f2d1561561bd842c]) s29_cfg s29_l_5 rfl (by decide+kernel)
def s29_x_6:=toC256 s29_d_6
def s29_d_7:=s29s 1 [0xff]
theorem s29_l_7:LevelN true s29_T 7 s29_d_7:=levelStep_fast (nx:=s29_x_6) (s29h 12 22 [0x1bbc6eeed173]) s29_cfg s29_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L:LowN true s29_R s29_T 8:=lowSearch s29_B s29_l_7 (by decide+kernel)

def s30_T:Nat:=0x6aafefa06aafefa
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,4,20)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xf0000000f000000,3,[0,1],false):=mkSlice (w:=24) s30_B s0_B s0_L (by decide+kernel)
theorem s30_s_1:SliceProp true s30_R s30_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s30_B s16_B s16_L (by decide+kernel)
theorem s30_s_2:SliceProp true s30_R s30_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s30_B s24_B s24_L (by decide+kernel)
theorem s30_s_3:SliceProp true s30_R s30_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_4:SliceProp true s30_R s30_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s30_B s19_B s19_L (by decide+kernel)
theorem s30_s_5:SliceProp true s30_R s30_T (0x5555555555555555,4,[1,3,2,4],false):=mkSlice (w:=0) s30_B s11_B s11_L (by decide+kernel)
theorem s30_s_6:SliceProp true s30_R s30_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s30_B s10_B s10_L (by decide+kernel)
theorem s30_s_7:SliceProp true s30_R s30_T (0xf000f000f000f00,4,[0,1,4],false):=mkSlice (w:=8) s30_B s16_B s16_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xf0000000f000000,3,[0,1],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0x5555555555555555,4,[1,3,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf000f000f000f00,4,[0,1,4],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s30_s_0
 · exact s30_s_1
 · exact s30_s_2
 · exact s30_s_3
 · exact s30_s_4
 · exact s30_s_5
 · exact s30_s_6
 · exact s30_s_7
def s30_C:=uC [0x6402050104090200e01802804006008008000a]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[1,3,4,5,6,7,9,10,11,12,13,14,15,17,19,21,23,25,26],[0,2,8,16,18,20,22,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x4000000]
def s30_QM:List Nat:=[1,4,0x100,0x10000,0x40000,0x100000,0x400000,0x1000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 10 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s30_PM s30_QM s30_C16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65540,4)) else (bif bt v 3 then (65537,4) else (8,4))) else (bif bt v 2 then (65541,3) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s30s:=Packed.states g_in5 g_bank 8
def s30h:=Packed.hints s30_code
def s30_d_5:=s30s 2 [0x1ce8ff5f]
theorem s30_l_5:LevelN true s30_T 5 s30_d_5:=levelStep_fast (nx:=[]) (s30h 2 13 [5]) s30_cfg (LevelN_nil true s30_T 4) rfl (by decide+kernel)
def s30_x_5:=toC256 s30_d_5
def s30_d_6:=s30s 3 [0x3c3bb83a3f]
theorem s30_l_6:LevelN true s30_T 6 s30_d_6:=levelStep_fast (nx:=s30_x_5) (s30h 16 13 [0x1c80cf0c0d83]) s30_cfg s30_l_5 rfl (by decide+kernel)
def s30_x_6:=toC256 s30_d_6
def s30_d_7:=s30s 1 [0xff]
theorem s30_l_7:LevelN true s30_T 7 s30_d_7:=levelStep_fast (nx:=s30_x_6) (s30h 12 13 [0x80d996bdf2]) s30_cfg s30_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L:LowN true s30_R s30_T 8:=lowSearch s30_B s30_l_7 (by decide+kernel)

def s31_T:Nat:=0x888b8b80888b8b8
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,23,31),(4,4,20)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xff00ff00ff00ff00,5,[0,1,2,4],false):=mkSlice (w:=8) s31_B s21_B s21_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2,4],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[3,4,5,7,11,12,13,15,19,23,27],[0,1,2,6,8,9,10,14,16,17,18,20,21,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[8,16,32,0x80,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000]
def s31_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s31_C16:=toC16 s31_t.cuts
set_option maxHeartbeats 0 in
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s31_PM s31_QM s31_C16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in5 g_bank 8
def s31h:=Packed.hints s31_code
def s31_d_5:=s31s 1 [0xff]
theorem s31_l_5:LevelN true s31_T 5 s31_d_5:=levelStep_fast (nx:=[]) (s31h 0 4 [0]) s31_cfg (LevelN_nil true s31_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L:LowN true s31_R s31_T 6:=lowSearch s31_B s31_l_5 (by decide+kernel)

def s32_T:Nat:=0xaac0aac0aac0aac0
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s32_B s20_B s20_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[64,0x80,0x200,0x800,0x2000,0x8000]
def s32_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def s32_C16:=toC16 s32_t.cuts
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s32_PM s32_QM s32_C16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 8
def s32h:=Packed.hints s32_code
def s32_d_3:=s32s 1 [0x7f]
theorem s32_l_3:LevelN true s32_T 3 s32_d_3:=levelStep_fast (nx:=[]) (s32h 0 4 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl (by decide+kernel)
theorem s32_L:LowN true s32_R s32_T 4:=lowSearch s32_B s32_l_3 (by decide+kernel)

def s33_T:Nat:=0xaaaafcccaaaafccc
def s33_R:List Nat:=[0,1,2,3,4]
def s33_E:List (Nat×Nat×Nat):=[(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s33_B s32_B s32_L (by decide+kernel)
def s33_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3,4],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[2,3,6,7,10,11,12,13,14,15,17,19,21,23,25,27,29,31],[0,1,4,5,8,9,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s33_QM:List Nat:=[1,2,16,32,0x100,0x200,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def s33_C16:=toC16 s33_t.cuts
set_option maxHeartbeats 0 in
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s33_PM s33_QM s33_C16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in5 g_bank 8
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [0xff]
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nx:=[]) (s33h 0 4 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L:LowN true s33_R s33_T 5:=lowSearch s33_B s33_l_4 (by decide+kernel)

def s34_T:Nat:=0x2ac02ac02ac02ac0
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],false):=mkSlice (w:=1) s34_B s9_B s9_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[64,0x80,0x200,0x800,0x2000]
def s34_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 0x7ff 0x800 0x100200400801 0x7fffffffffffff s34_PM s34_QM s34_C16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 8
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [0x7f]
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nx:=[]) (s34h 0 4 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl (by decide+kernel)
theorem s34_L:LowN true s34_R s34_T 5:=lowSearch s34_B s34_l_4 (by decide+kernel)

def s35_T:Nat:=0x6aea6aea6aea6aea
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s35_B s9_B s9_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def s35_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x8000]
def s35_C16:=toC16 s35_t.cuts
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s35_PM s35_QM s35_C16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 8
def s35h:=Packed.hints s35_code
def s35_d_4:=s35s 1 [0x7f]
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nx:=[]) (s35h 0 4 [0]) s35_cfg (LevelN_nil true s35_T 3) rfl (by decide+kernel)
theorem s35_L:LowN true s35_R s35_T 5:=lowSearch s35_B s35_l_4 (by decide+kernel)

def stop_T:Nat:=0x1410fe32cc00ee22
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,32,36),(3,2,10),(4,1,17),(5,4,36)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0x5500000000000000,3,[1,2],false):=mkSlice (w:=56) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0x5000000050000000,3,[1,5],false):=mkSlice (w:=28) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0x5555000055550000,5,[3,2,5,1],false):=mkSlice (w:=16) stop_B s34_B s34_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xff000000ff000000,6,[1,2,0,5],false):=mkSlice (w:=24) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0x5500550000000000,4,[1,2,4],false):=mkSlice (w:=40) stop_B s16_B s16_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0x5500000055000000,4,[1,2,5],false):=mkSlice (w:=24) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0x5555000000000000,4,[3,2,1],false):=mkSlice (w:=48) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0x5000500050005000,4,[1,5,4],false):=mkSlice (w:=12) stop_B s16_B s16_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0x5050505050505050,5,[3,5,4,1],false):=mkSlice (w:=4) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0x5500550055005500,5,[1,2,5,4],false):=mkSlice (w:=8) stop_B s35_B s35_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,4,[4,5,1,3],true):=mkSlice (w:=1) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0x33003300330033,4,[2,5,0,4],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0x30003000300030,3,[5,0,4],false):=mkSlice (w:=4) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0xa0a0a0a0,3,[4,1,3],true):=mkSlice (w:=5) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xf0f0,3,[3,0,1],false):=mkSlice (w:=4) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,8,[3,1,0,5,4],false):=mkSlice (w:=4) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0x555500005555,4,[3,2,5,1],false):=mkSlice (w:=0) stop_B s32_B s32_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0x3300330000000000,3,[2,0,4],false):=mkSlice (w:=40) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0x5555555500000000,5,[3,2,4,1],false):=mkSlice (w:=32) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[1,2,0,5,4],false):=mkSlice (w:=8) stop_B s30_B s30_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0xffffffff00000000,8,[3,2,1,0,4],false):=mkSlice (w:=32) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0xf0f00000000,3,[3,0,1],false):=mkSlice (w:=32) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0xff0000ffff0000ff,9,[3,2,0,1,5],false):=mkSliceEq (w:=0) (vi:=3) (vj:=4) (ng:=false) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0xffff00000000,4,[3,0,2,1],false):=mkSlice (w:=32) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0xf000f000f000f000,6,[1,0,5,4],false):=mkSlice (w:=12) stop_B s24_B s24_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0x55aa55aa55aa55aa,9,[2,5,1,4,0],false):=mkSliceEq (w:=0) (vi:=0) (vj:=3) (ng:=true) stop_B s18_B s18_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xffff0000ffff,5,[3,0,2,5,1],false):=mkSlice (w:=0) stop_B s33_B s33_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[3,1,0,5,4],false):=mkSlice (w:=0) stop_B s31_B s31_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[4,5,1,3],true):=mkSlice (w:=5) stop_B s28_B s28_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x5500000000000000,3,[1,2],false),(0x5000000050000000,3,[1,5],false),(0x5555000055550000,5,[3,2,5,1],false),(0xff000000ff000000,6,[1,2,0,5],false),(0x5500550000000000,4,[1,2,4],false),(0x5500000055000000,4,[1,2,5],false),(0x5555000000000000,4,[3,2,1],false),(0x5000500050005000,4,[1,5,4],false),(0x5050505050505050,5,[3,5,4,1],false),(0x5500550055005500,5,[1,2,5,4],false),(0xa0a0a0a0a0a0a0a,4,[4,5,1,3],true),(0x33003300330033,4,[2,5,0,4],false),(0x30003000300030,3,[5,0,4],false),(0xa0a0a0a0,3,[4,1,3],true),(0xf0f0,3,[3,0,1],false),(0xf0f0f0f0f0f0f0f0,8,[3,1,0,5,4],false),(0x555500005555,4,[3,2,5,1],false),(0x3300330000000000,3,[2,0,4],false),(0x5555555500000000,5,[3,2,4,1],false),(0xff00ff00ff00ff00,8,[1,2,0,5,4],false),(0xffffffff00000000,8,[3,2,1,0,4],false),(0xf0f00000000,3,[3,0,1],false),(0xff0000ffff0000ff,9,[3,2,0,1,5],false),(0xffff00000000,4,[3,0,2,1],false),(0xf000f000f000f000,6,[1,0,5,4],false),(0x55aa55aa55aa55aa,9,[2,5,1,4,0],false),(0xffff0000ffff,5,[3,0,2,5,1],false),(0xf0f0f0f0f0f0f0f,6,[3,1,0,5,4],false),(0xa0a0a0a0a0a0a0a0,4,[4,5,1,3],true)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:=uC [0x8a84020f21710042832a2008506244010a10588021410508041e10020e83c0b8c31141022264283128508504150781310721e4104502008781401418942c30c2008506288a10a080a1320421e20c43c82c8a00f1002280546248a10390f1012260480881010521e0380680c0160280480800e018028040060080080031,0x10d14480230f21600408961e20a40e83c65c8290c88a8c021618018942c06482862d0c90a004086b1421828d008628430512008c3c8500102258790b082a0f0360700504150784011b18010042c01832a010c584548110790b84020f08020741e20c44c6008b1051012190344144640c0c00832161d]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[1,5,9,10,11,13,14,15,26,27,30,31,33,36,37,41,42,43,44,45,46,47,52,58,60],[0,2,3,4,6,7,8,12,16,17,18,19,20,21,22,23,24,25,28,29,32,34,35,38,39,40,48,49,50,51,53,54,55,56,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,32,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x4000000,0x8000000,0x40000000,0x80000000,0x200000000,0x1000000000,0x2000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x10000000000000,0x400000000000000,0x1000000000000000]
def stop_QM:List Nat:=[1,4,8,16,64,0x80,0x100,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x100000000,0x400000000,0x800000000,0x4000000000,0x8000000000,0x10000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 78 0x7fffffffff 0x8000000000 (ofL [0x8000000001,0x200000000040000,0x1000000000,0x40000000008000,0x200000000,0x8000000001000,0x40000000,0x1000000000200,0x8000000,0x200000000040,0x1000000,0x40000000008,0x200000,0x8000000001,0x200000000040000,0x1000000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (65536,8) else (20,8)) else (65540,7)) else (bif bt v 6 then (65538,7) else (84,7))) else (bif bt v 5 then (bif bt v 6 then (55,7) else (32,7)) else (bif bt v 6 then (22,7) else (19,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (18,7) else (15,7)) else (34,6)) else (bif bt v 5 then (31,6) else (6,6)))) else (bif bt v 3 then (bif bt v 4 then (65544,5) else (65539,5)) else (bif bt v 4 then (14,5) else (13,5)))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (2,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 8
def stoph:=Packed.hints stop_code
def stop_d_5:=stops 8 [0x16106c96a5640db2a0ce2a3d810d2e0297441c58ec182dd]
theorem stop_l_5:LevelN true stop_T 5 stop_d_5:=levelStep_fast (nx:=[]) (stoph 0 81 [0]) stop_cfg (LevelN_nil true stop_T 4) rfl (by decide+kernel)
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 78 0x7fffffffff 0x8000000000 (ofL [0x8000000001,0x200000000040000,0x1000000000,0x40000000008000,0x200000000,0x8000000001000,0x40000000,0x1000000000200,0x8000000,0x200000000040,0x1000000,0x40000000008,0x200000,0x8000000001,0x200000000040000,0x1000000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 32 [0x10d39c442d35efd6fac6fbf5d8109bd4a5d593212ce471b3c1d2f54884cf61825f50b1527c15379262b1f3dbdec1678842b36b06baa16db59ae889cbb494053eb02ae20e367618fd24c001f5d7093053e885ce7]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 52 81 [0x6eb9921f32670c90d0d99bac5cfce9767cdc0ef69da1121a11237c1a18467f435ff13]) (by decide+kernel)
def stopd6_1:=stops 10 [0x52a40d37f2e2b1f3ddde8359fc90adb7869bf94e6dbc110ef]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 14 85 [0x1b5d9fb4058ff3769db38de7]) (by decide+kernel)
def stop_d_6:=(stopd6_0++stopd6_1)
theorem stop_l_6:stopL6 stop_d_6:=(LA stopl6_0 stopl6_1)
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 78 0x7fffffffff 0x8000000000 (ofL [0x8000000001,0x200000000040000,0x1000000000,0x40000000008000,0x200000000,0x8000000001000,0x40000000,0x1000000000200,0x8000000,0x200000000040,0x1000000,0x40000000008,0x200000,0x8000000001,0x200000000040000,0x1000000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 32 [0x869de162c0fec92b2ee20e26764bf9cbcbbb4c3bc9c71fc42df790ebec1c7ea93bc147f24c547bedfefbec17f50adec92b2fe216f42a4e5f4e1ee4af27d10b79200beae77]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 298 81 [0x644bf95f0608725564c349850e8e4a593c42584cccc182d40970be0c740f50808c5c169d94d9d1b7acd7646f837e2106f4d42e90976f1a6671d97d19f42e87d76466b445d5633e917d1a12135bcc94509720cdeb235bae1f1b695690d4d7d5e5f930c17c186f68eeb13c20f10c0d1dc8a4427fd31be2547a1f2dd70aa775b9e0,0xcb32c4209a0ad17c6dbf07449b10c50224d4d020b21666440448bce51495f1262c484c5c5f880617c48c9744224]) (by decide+kernel)
def stopd7_1:=stops 10 [0x396c96f528ff5992bfc91fd924253910842a6facaf889cef]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 121 113 [0x9f83ad2500f0d584080dfc07aa8b8f42e287a513558aa44a9666fc983941548951ccde956dd1cae8f8db8254f5586434b776090997384448626332851182ba2e3c433264e43a3c282d175b49e]) (by decide+kernel)
def stop_d_7:=(stopd7_0++stopd7_1)
theorem stop_l_7:stopL7 stop_d_7:=(LA stopl7_0 stopl7_1)
def stop_x_7:=toC256 stop_d_7
def stop_d_8:=stops 10 [0xc8563f8837a144e3f9c3bde087048007f]
set_option maxHeartbeats 0 in
theorem stop_l_8:LevelN true stop_T 8 stop_d_8:=levelStep_fast (nx:=stop_x_7) (stoph 225 81 [0x40c1c3d62868fca54ce55dc41d74bdb25499e244861e2ae54973b28b447473d9da07f4e14273d260d902273566c34562a1360b2db020e9529f9589399e4ce5529a45e6c847e4665b8b4b22687d25e6d70ec920a5349f1acc21f15b1f9b243041f0eca249bc577249c31f5a3bd894e5ae5b551f9d93d7770fafc31d31961a942f,0xfc45a9ab514ddc6481404bc516904e1cc4]) stop_cfg stop_l_7 rfl (by decide+kernel)
def stop_x_8:=toC256 stop_d_8
def stop_d_9:=stops 1 [0x1ff]
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nx:=stop_x_8) (stoph 20 81 [0x4952e5daab4387cb8e7277b]) stop_cfg stop_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 10:=lowSearch stop_B stop_l_9 (by decide+kernel)

def T_raw : Nat := 17000809099199189469
def wit : Circuit := ⟨[⟨.and,[5,2]⟩,⟨.and,[1,3]⟩,⟨.and,[0,4]⟩,⟨.and,[4,5]⟩,⟨.or,[6,0]⟩,⟨.not,[10]⟩,⟨.and,[10,9]⟩,⟨.not,[7]⟩,⟨.or,[12,13]⟩,⟨.or,[8,11]⟩,⟨.or,[1,15]⟩,⟨.and,[16,14]⟩],17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133629__k12

theorem PEqualNP.Outside.V_meta_133629__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17000809099199189469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17000809099199189469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133629__k12.upper, PEqualNP.Outside.V_meta_133629__k12.lower⟩
