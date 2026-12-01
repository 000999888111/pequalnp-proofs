import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123928__k11

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace Pins

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons

lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append

lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f

lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f

lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d

lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map

lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h

def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]

lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp

lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]

def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2

lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]

lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp

lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp

def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]

lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _

def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L

def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}

def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false

lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj

lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]

def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g

lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]

def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)

lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]

lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]

abbrev Stat:=Sum Bool ℕ

def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false

def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m

def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)

def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)

def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)

def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)

lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ko] at hg; subst hg; simp [Ok]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ji] at hg; subst hg; simp [Ok]
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp [wr] at hg; subst hg; simp [Ok]
 . simp at hg
 . simp at hg

lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]

lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]

def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc

lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl

lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]

lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega

lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)

lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp

lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)

lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega

lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega

lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h

lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false

lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2

def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]

lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)

lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩

lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp

lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj

lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]

lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp

lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

lemma q79 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (b:Bool)
   (hand:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
   (hc:Sum.inl b ∈ ins):∃ c,(qg op m ins).2=Sum.inl c:=by
 rcases hop with rfl | rfl | rfl
 . have:=hand rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ko]
 . have:=hor rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]

lemma vs (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c) :
   (qa n acc g).2.length=acc.2.length:=by
 have hnone:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
   apply jh
   . exact hg.1.1
   . simpa using hg.1.2
   . intro h;simpa using hg.2 h
   . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
 rw [hnone];simp

def wl (g:Gate):Bool :=
 match g.op with
 | GateOp.or => true
 | _ => false

lemma q90 (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (wl g)) :
   ∃ c,(qa n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
 have e:(qa n acc g).1.getD acc.1.length (Sum.inl false)
     = (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩

lemma q53 {n : ℕ} (pre post:List Gate) (L:List (Finset (Fin n))) :
   zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,List.foldl_append]

lemma q54 {n : ℕ} (gs:List Gate):∀ L:List (Finset (Fin n)),
   (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil => intro L;rfl
 | cons g gs ih =>
   intro L
   have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
   rw [h,ih]
   simp only [lLA,lLC,List.length_nil]
   omega

lemma q124 (n : ℕ) (D : ℕ->Prop) (gs:List Gate) :
   ∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j : ℕ,¬ D j->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,¬ D j->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (hno g List.mem_cons_self a ha) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj

lemma q173 (n : ℕ) (gs:List Gate) (hnok:∀ g ∈ gs,NOk g) (o : ℕ)
   (hdep:Fin.last n ∈ (zb gs (qr (n+1))).getD o ∅)
   (hout:∀ b c,(elim n gs (qd n b,[])).1.getD o (Sum.inl false)≠Sum.inl c) :
   ∃ b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have hon:o≠n:=by
   intro e
   apply hout false false
   rw [e,wy n n _ gs _ (by simp [qd])]
   exact kp n false
 by_cases hread:∃ g ∈ gs,n ∈ g.inputs
 swap
 . exfalso
   push Not at hread
   exact jr n gs (qr (n+1)) hread (yi n) o hon hdep
 obtain ⟨g,hg,hng⟩:=hread
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have hgn:NOk g:=hnok g hg
 have hpren:∀ g' ∈ pre,NOk g':=fun g' h => hnok g' (List.mem_append_left _ h)
 have hpostn:∀ g' ∈ post,NOk g' :=
   fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have hsplit:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g) :=
   fun b => by rw [jz,k4]
 have hAn:∀ b,(elim n pre (qd n b,[])).1.getD n (Sum.inl false)=Sum.inl b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have hAl:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have hA2:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length :=
   fun b => q29 n pre (qd n b,[])
 have hB2:=fun b => vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,hAl b]
 have hBn:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Sum.inl false)
     = Sum.inl b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [hAl b];omega)]
   exact hAn b
 have hF:=fun b => q29 n post (qa n (elim n pre (qd n b,[])) g)
 have hlen:(pre++g::post).length=pre.length+post.length+1:=by
   simp only [lLA,lLC];omega
 by_cases h1:∃ g' ∈ pre,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length :=
     zt n n pre (qd n false,[]) hpren (by simp [qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 by_cases h2:∃ g' ∈ post,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) hpostn
     (by rw [hBl];omega) ⟨false,hBn false⟩ h2
   have:=hA2 false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g hgn n hng
   (hAn (wl g))
 rw [hAl (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
 . have a1:=zt n (n+1+pre.length) post
     (qa n (elim n pre (qd n (wl g),[])) g) hpostn
     (by rw [hBl];omega) ⟨c,hc⟩ h3
   have:=hA2 (wl g)
   have:=hB2 (wl g)
   rw [hsplit,hlen]
   omega
 . exfalso
   have hom:o≠n+1+pre.length:=by
     intro e
     apply hout (wl g) c
     rw [hsplit,e,wy n _ _ post _ (by rw [hBl];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (pre++g::post) (qr (n+1))
       = zb post (zb pre (qr (n+1))
         ++ [yb (zb pre (qr (n+1))) g]):=by
     rw [q53];rfl
   rw [hs] at hdep
   have hL:=jr n pre (qr (n+1)) h1 (yi n)
   have hLl:(zb pre (qr (n+1))).length=n+1+pre.length:=by
     rw [q54]
     simp [qr]
   refine q124 n (fun j => j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [hon,hom]) hdep
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have hj':j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e => hj (Or.inl e)
       . exact fun e => hj (Or.inr e)
     rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
     exact hL j hj'.1

lemma q114 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∀ b:Bool,∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 have hinv:∀ (b:Bool) (y:Fin n->Bool),
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)))
       (elim n gs (qd n b,[])):=by
   intro b y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ (b:Bool) (y:Fin n->Bool),
     ze (q3 (elim n gs (qd n b,[])).2 (List.ofFn y))
       ((elim n gs (qd n b,[])).1.getD C.output (Sum.inl false))=f (Fin.snoc y b):=by
   intro b y
   rw [((hinv b y).2 C.output).2,hevg]
 have hout:∀ b c,
     (elim n gs (qd n b,[])).1.getD C.output (Sum.inl false)≠Sum.inl c:=by
   intro b c hst
   obtain ⟨y,y',hne⟩:=hnc b
   apply hne
   rw [← hval b y,← hval b y',hst];rfl
 have hsupp:Fin.last n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
   by_contra hns
   obtain ⟨x,hx⟩:=hdep
   apply hx
   have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠Fin.last n:=fun e => hns (e ▸ hk)
       simp [fUN this])
   rw [← hevg,← hevg]
   exact hag
 obtain ⟨b,hb⟩:=q173 n gs hnok C.output hsupp hout
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Sum.inl false) with
 | inl c => exact absurd hst (hout b c)
 | inr j =>
   refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
     ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval b y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m

def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩

def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩

def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false

lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]

lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)

lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]

lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this

lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]

lemma restrictOne (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

def pins : List (Fin 10) := [1, 2, 5, 6]
def hot (i j : Fin 5) : Fin 10 → Bool := fun k => decide (k.val = i.val ∨ k.val = j.val + 5)
def targetPoint (i j : Fin 5) : Bool := (21609959 : ℕ).testBit (5*i.val+j.val)
def erasePins (x : Fin 10 → Bool) : Fin 10 → Bool :=
  Function.update (Function.update (Function.update (Function.update x 1 false) 2 false) 5 false) 6 false
lemma hot_list : ∀ i j : Fin 5, List.ofFn (hot i j) = PEqualNP.Represents.oneEach i j := by decide +kernel
lemma two_probes : ∀ p ∈ pins, hot 0 2 p = false ∧ hot 0 3 p = false := by decide +kernel
def DependsOn (f : (Fin 10 → Bool) → Bool) (p : Fin 10) : Prop :=
  ∃ x : Fin 10 → Bool, f (Function.update x p (!x p)) ≠ f x
lemma update_false_of_false (x : Fin 10 → Bool) (p : Fin 10) (hx : x p = false) :
    Function.update x p false = x := by
  rw [← hx, Function.update_eq_self]
lemma ignore_pin (f : (Fin 10 → Bool) → Bool) (p : Fin 10) (hn : ¬DependsOn f p) (x : Fin 10 → Bool) :
    f (Function.update x p false) = f x := by
  cases hx : x p with
  | false => rw [update_false_of_false x p hx]
  | true =>
    by_contra h
    exact hn ⟨x, by simpa [hx] using h⟩
theorem pin_reduction
    (minor : ∀ p ∈ pins, ∀ C : Circuit, FanInTwo C → C.size ≤ 9 →
      (∀ i j : Fin 5, hot i j p = false → C.eval (List.ofFn (hot i j)) = targetPoint i j) → False)
    (remainder : ∀ C : Circuit, FanInTwo C → C.size ≤ 10 →
      (∀ i j : Fin 5, C.eval (List.ofFn (erasePins (hot i j))) = targetPoint i j) → False)
    (C : Circuit) (hC : FanInTwo C) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents targetPoint C) : False := by
  classical
  let f := fun x : Fin 10 → Bool => C.eval (List.ofFn x)
  have heval (i j : Fin 5) : f (hot i j) = targetPoint i j := by
    change C.eval (List.ofFn (hot i j)) = _
    rw [hot_list]
    exact hrep i j
  by_cases used : ∃ p ∈ pins, DependsOn f p
  · obtain ⟨p, hp, hd⟩ := used
    have hnc : ∃ x y : Fin 10 → Bool, f (Function.update x p false) ≠ f (Function.update y p false) := by
      refine ⟨hot 0 2, hot 0 3, ?_⟩
      obtain ⟨ha,hb⟩ := two_probes p hp
      rw [update_false_of_false _ p ha, update_false_of_false _ p hb, heval, heval]
      decide
    obtain ⟨s', hsm, D, hD, hsize, hfun⟩ := restrictOne 9 f p false C.size hd hnc ⟨C, hC, le_rfl, fun _ => rfl⟩
    refine minor p hp D hD (by omega) ?_
    intro i j hh
    rw [hfun]
    change f (Function.update (hot i j) p false) = _
    rw [update_false_of_false _ p hh, heval]
  · have eqAt (p : Fin 10) (hp : p ∈ pins) (x : Fin 10 → Bool) :
        f (Function.update x p false) = f x :=
      ignore_pin f p (fun h => used ⟨p, hp, h⟩) x
    refine remainder C hC hs ?_
    intro i j
    change f (erasePins (hot i j)) = _
    unfold erasePins
    rw [eqAt 6 (by decide), eqAt 5 (by decide), eqAt 2 (by decide), eqAt 1 (by decide), heval]

end Pins

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 0x60
def M60 : ℕ := (Nat.lor (Nat.shiftLeft 0xffffffffff 56) 0xffffffffffffff)
def P60 : ℕ := (Nat.lor (Nat.shiftLeft 0x10000000000 56) 0x0)
def M2 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 56) 0xffffffffffffff) 56) 0xffffffffffffff) 56) 0xffffffffffffff)
def NGOAL : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 56) 0xffffffffffffff) 56) 0xffff0000000000) 56) 0x0)
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

def okRoot (k : ℕ) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (k + 1)) l) M60 &&
    (if NT && Nat.beq l.length k then disjPair l else true)

def candidateRoots (k : ℕ) (inp : List ℕ) : List (List ℕ) := inp.sublists.filter (okRoot k)
lemma rule_samples (C : Circuit) (probes : List (Fin 5 × Fin 5))
    (render : Fin 5 × Fin 5 → List Bool)
    (ht : enc (probes.map (fun q => Pins.targetPoint q.1 q.2)) = M60)
    (h : ∀ q ∈ probes, C.eval (render q) = Pins.targetPoint q.1 q.2) :
    beh (stepAll C.gates (probes.map render)) C.output = M60 := by
  rw [← ht, beh, stepAll_eq, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q hq
  exact h q hq

def NoLive (k : ℕ) (L : List (List ℕ)) := ∀ l ∈ L, l.Nodup → live bopP uopP M60 k l.toFinset → False
theorem downLayer (k : ℕ) (L : List (List ℕ))
    (ng : L.all (fun l => decide (l ≠ [M60])) = true)
    (sub : NoLive (k+1) (expand (k+1) L)) : NoLive (k+2) L := by
  intro l hl hn hb
  have hng : l ≠ [M60] := of_decide_eq_true (List.all_eq_true.mp ng l hl)
  obtain ⟨c,hc,hnd,hb⟩ := step_kidsL hn hb hng
  exact sub c (List.mem_flatMap.mpr ⟨l,hl,hc⟩) hnd hb
theorem reject_case (k : ℕ) (inp : List ℕ) (X : List (List Bool))
    (hX2P_len : X.length = 2 * P) (hX2P_wlen : ∀ w ∈ X, w.length = 10)
    (hINP2P_nd : inp.Nodup)
    (hINP2P_cov : (List.range 10).all (fun i =>
      let x := beh X i
      Nat.beq x 0 || Nat.beq x M2 || inp.contains x) = true)
    (cert : NoLive k (candidateRoots k inp))
    (C : Circuit) (hC : FanInTwo C) (hs : C.size ≤ k)
    (hfin : beh (stepAll C.gates X) C.output = M60) : False := by
  have hF : ∀ g ∈ C.gates, okGateN g := fun g hg =>
    ⟨(hC g hg).1, (hC g hg).2, by simp [NT]⟩
  have hinv : ∀ i, inAvail inp.toFinset (beh X i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hb := build_mono (to_buildP C.gates hF 10 X inp.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := inp.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ inp.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 k l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ k + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot k l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (k + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ candidateRoots k inp := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact cert l hl_root hl_nd hlive'

def inp_r : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30303 56) 0x3030303030303) 56) 0x3030000000000) 56) 0xffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40404 56) 0x4040404040404) 56) 0x4040000000000) 56) 0xffffffff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60606 56) 0x6060606060606) 56) 0x606ff00ff0000) 56) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80808 56) 0x8080808080808) 56) 0x80800ff000000) 56) 0xff0000ff0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x181818 56) 0x18181818181818) 56) 0x18180000ffffff) 56) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x202020 56) 0x20202020202020) 56) 0x202000000000ff) 56) 0xff0000ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x404040 56) 0x40404040404040) 56) 0x4040000000ff00) 56) 0xff0000ff00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x919191 56) 0x91919191919191) 56) 0x91910000000000) 56) 0xff000000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e0 56) 0xe0e0e0e0e0e0e0) 56) 0xe0e0ffff000000) 56) 0x0)]
def roots_r := candidateRoots 9 inp_r
def points_r : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(2,4),(3,2),(3,3),(4,0),(4,1),(4,3)]
def render_r := fun q : Fin 5 × Fin 5 => List.ofFn (Pins.hot q.1 q.2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma block_r (cert : NoLive 9 roots_r)
    (C : Circuit) (hc : FanInTwo C) (hs : C.size ≤ 9) (good : ∀ i j : Fin 5, Pins.hot i j 1 = false → C.eval (List.ofFn (Pins.hot i j)) = Pins.targetPoint i j) : False := by
  refine reject_case 9 inp_r (points_r.map render_r) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cert C hc hs ?_
  apply rule_samples C points_r render_r (by decide +kernel)
  have ok : ∀ q ∈ points_r, Pins.hot q.1 q.2 1 = false := by decide +kernel
  exact fun q hq => good q.1 q.2 (ok q hq)

def points_rr : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,1),(4,3)]
def render_rr := fun q : Fin 5 × Fin 5 => List.ofFn (Pins.hot q.1 q.2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma block_rr (cert : NoLive 9 roots_r)
    (C : Circuit) (hc : FanInTwo C) (hs : C.size ≤ 9) (good : ∀ i j : Fin 5, Pins.hot i j 2 = false → C.eval (List.ofFn (Pins.hot i j)) = Pins.targetPoint i j) : False := by
  refine reject_case 9 inp_r (points_rr.map render_rr) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cert C hc hs ?_
  apply rule_samples C points_rr render_rr (by decide +kernel)
  have ok : ∀ q ∈ points_rr, Pins.hot q.1 q.2 2 = false := by decide +kernel
  exact fun q hq => good q.1 q.2 (ok q hq)

def inp_c : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30303 56) 0x3030303030303) 56) 0x3030000000000) 56) 0xffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40404 56) 0x4040404040404) 56) 0x4040000000000) 56) 0xffffff0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80808 56) 0x8080808080808) 56) 0x80800000000ff) 56) 0xffff0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e 56) 0xe0e0e0e0e0e0e) 56) 0xe0eff00ff0000) 56) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x101010 56) 0x10101010101010) 56) 0x101000ff000000) 56) 0xff0000ff00ff00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x303030 56) 0x30303030303030) 56) 0x30300000ffff00) 56) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x404040 56) 0x40404040404040) 56) 0x4040000000ff00) 56) 0xff0000ff00ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa1a1a1 56) 0xa1a1a1a1a1a1a1) 56) 0xa1a100000000ff) 56) 0xff00000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c0 56) 0xc0c0c0c0c0c0c0) 56) 0xc0c0ffff000000) 56) 0x0)]
def roots_c := candidateRoots 9 inp_c
def points_c : List (Fin 5 × Fin 5) := [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,1),(4,3)]
def render_c := fun q : Fin 5 × Fin 5 => List.ofFn (Pins.hot q.1 q.2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma block_c (cert : NoLive 9 roots_c)
    (C : Circuit) (hc : FanInTwo C) (hs : C.size ≤ 9) (good : ∀ i j : Fin 5, Pins.hot i j 5 = false → C.eval (List.ofFn (Pins.hot i j)) = Pins.targetPoint i j) : False := by
  refine reject_case 9 inp_c (points_c.map render_c) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cert C hc hs ?_
  apply rule_samples C points_c render_c (by decide +kernel)
  have ok : ∀ q ∈ points_c, Pins.hot q.1 q.2 5 = false := by decide +kernel
  exact fun q hq => good q.1 q.2 (ok q hq)

def points_cc : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(2,4),(3,2),(3,3),(4,0),(4,3)]
def render_cc := fun q : Fin 5 × Fin 5 => List.ofFn (Pins.hot q.1 q.2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma block_cc (cert : NoLive 9 roots_c)
    (C : Circuit) (hc : FanInTwo C) (hs : C.size ≤ 9) (good : ∀ i j : Fin 5, Pins.hot i j 6 = false → C.eval (List.ofFn (Pins.hot i j)) = Pins.targetPoint i j) : False := by
  refine reject_case 9 inp_c (points_cc.map render_cc) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cert C hc hs ?_
  apply rule_samples C points_cc render_cc (by decide +kernel)
  have ok : ∀ q ∈ points_cc, Pins.hot q.1 q.2 6 = false := by decide +kernel
  exact fun q hq => good q.1 q.2 (ok q hq)

def inp_s : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18 56) 0x3060c183060c18) 56) 0x3060000000007f) 56) 0xfe000000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060 56) 0xc183060c183060) 56) 0xc18300001fff80) 56) 0x3fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c1 56) 0x83060c183060c1) 56) 0x8306000000007f) 56) 0x1fc0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x40807f01fc000) 56) 0xfe00000fe03f80),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d1a34 56) 0x68d1a3468d1a34) 56) 0x68d1f800000000) 56) 0x7f0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 56) 0xc183060c18306) 56) 0xc180000000000) 56) 0x1fff800000000)]
def roots_s := candidateRoots 10 inp_s
def points_s : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,3),(1,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3),(4,0),(4,3),(0,3),(0,4),(1,4),(3,2),(3,3)]
def render_s := fun q : Fin 5 × Fin 5 => List.ofFn (Pins.erasePins (Pins.hot q.1 q.2))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma block_s (cert : NoLive 10 roots_s)
    (C : Circuit) (hc : FanInTwo C) (hs : C.size ≤ 10) (good : ∀ i j : Fin 5, C.eval (List.ofFn (Pins.erasePins (Pins.hot i j))) = Pins.targetPoint i j) : False := by
  refine reject_case 10 inp_s (points_s.map render_s) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cert C hc hs ?_
  apply rule_samples C points_s render_s (by decide +kernel)
  exact fun q _ => good q.1 q.2

theorem restrict_bound
    (r : NoLive 9 roots_r)
    (c : NoLive 9 roots_c)
    (s : NoLive 10 roots_s)
    (C : Circuit) (hC : FanInTwo C) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents Pins.targetPoint C) : False := by
  apply Pins.pin_reduction _ (block_s s) C hC hs hrep
  intro p hp
  simp only [Pins.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact block_r r
  · exact block_rr r
  · exact block_c c
  · exact block_cc c
abbrev Dead (x : ℕ) := x = 0 ∨ x = M2

def charge (x : ℕ) : ℕ := if Dead x then 1 else 0

def lost (f : ℕ → ℕ) (s : Finset ℕ) : ℕ := (s.filter (fun a => Dead (f a))).card

def pool (f : ℕ → ℕ) (s : Finset ℕ) : Finset ℕ := (s.image f).filter (fun a => ¬ Dead a)

theorem lost_le (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) :
    lost f (insert a s) ≤ lost f s + charge (f a) := by
  by_cases h : Dead (f a)
  · simpa [lost, charge, Finset.filter_insert, h] using
      Finset.card_insert_le a (s.filter (fun i => Dead (f i)))
  · simp [lost, charge, Finset.filter_insert, h]

theorem lost_eq (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
    lost f (insert a s) = lost f s + charge (f a) := by
  have hn : a ∉ s.filter (fun i => Dead (f i)) := fun h => ha (Finset.mem_filter.mp h).1
  by_cases h : Dead (f a) <;> simp [lost, charge, Finset.filter_insert, h, hn]

theorem pool_mem {f : ℕ → ℕ} {a : ℕ} {s : Finset ℕ} (ha : a ∈ s) (hd : ¬ Dead (f a)) :
    f a ∈ pool f s := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f ha, hd⟩

theorem pool_sub {f : ℕ → ℕ} {r : Finset ℕ} {v : ℕ} {av : Finset ℕ}
    (hr : pool f r ⊆ av) (hv : Dead (f v) ∨ f v ∈ av) : pool f (insert v r) ⊆ av := by
  intro x hx
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hv.resolve_left hd
  · exact hr (pool_mem ha hd)

theorem pool_mono {f : ℕ → ℕ} {r s : Finset ℕ} (h : r ⊆ s) : pool f r ⊆ pool f s :=
  Finset.filter_subset_filter _ (Finset.image_subset_image h)

theorem build_sub {k : ℕ} {r s : Finset ℕ} (h : r ⊆ s)
    (hb : build bopP uopP M60 k r) : build bopP uopP M60 k s := by
  induction k generalizing r s with
  | zero => exact h hb
  | succ k ih =>
    rcases hb with skip | ⟨a, ha, b, hb, hne, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih h skip)
    · exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hne, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)
    · exact Or.inr (Or.inr ⟨a, h ha, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)

structure Restriction (f : ℕ → ℕ) : Prop where
  goal : f M60 = M60
  maskAnd : ∀ a, f a &&& M2 = f a
  maskOr : ∀ a, f a ||| M2 = M2
  mapAnd : ∀ a b, f (a &&& b) = f a &&& f b
  mapOr : ∀ a b, f (a ||| b) = f a ||| f b
  mapNot : ∀ a, f (M2 ^^^ a) = M2 ^^^ f a

theorem bin_restrict {f : ℕ → ℕ} (hf : Restriction f) {a b z : ℕ} (hz : z ∈ bopP a b) :
    ((Dead (f z) ∨ f z = f a ∨ f z = f b) ∧ charge (f a) + charge (f b) ≤ charge (f z) + 1) ∨
    (¬ Dead (f a) ∧ ¬ Dead (f b) ∧ f a ≠ f b ∧ f z ∈ bopP (f a) (f b)) := by
  have hop : f z = f a &&& f b ∨ f z = f a ||| f b := by
    have h := (Finset.mem_filter.mp hz).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inl (hf.mapAnd a b)
    · exact Or.inr (hf.mapOr a b)
  have sa (ha : Dead (f a)) : Dead (f z) ∨ f z = f b := by
    rcases ha with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, Nat.and_comm M2, Nat.or_comm M2, hf.maskAnd, hf.maskOr]
  have sb (hb : Dead (f b)) : Dead (f z) ∨ f z = f a := by
    rcases hb with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, hf.maskAnd, hf.maskOr]
  by_cases ha : Dead (f a)
  · rcases sa ha with hd | he
    · exact Or.inl ⟨Or.inl hd, by by_cases hb : Dead (f b) <;> simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inr he), by simp [he, charge, ha, Nat.add_comm]⟩
  by_cases hb : Dead (f b)
  · rcases sb hb with hd | he
    · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inl he), by simp [he, charge, ha, hb]⟩
  by_cases hd : Dead (f z)
  · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb]⟩
  by_cases he : f a = f b
  · have hz' : f z = f b := by simpa [he] using hop
    exact Or.inl ⟨Or.inr (Or.inr hz'), by simp [charge, ha, hb]⟩
  · exact Or.inr ⟨ha, hb, he, Finset.mem_filter.mpr ⟨by simpa using hop, not_or.mp hd⟩⟩

theorem restrict_live {f : ℕ → ℕ} (hf : Restriction f) {k : ℕ} {s : Finset ℕ}
    (h : live bopP uopP M60 k s) :
    ∃ j, j + lost f s ≤ k ∧ build bopP uopP M60 j (pool f s) := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at h
    subst s
    have hd : ¬ Dead M60 := not_or.mpr hM60_proper
    refine ⟨0, by simp [lost, hf.goal, hM60_proper.1, hM60_proper.2], ?_⟩
    change M60 ∈ pool f {M60}
    have hd' : ¬ Dead (f M60) := by rw [hf.goal]; exact hd
    simpa only [hf.goal] using pool_mem (Finset.mem_singleton_self M60) hd'
  | succ k ih =>
    rcases h with h | ⟨a, _, b, _, _, z, hz, fresh, r, rfl, tail⟩ |
      ⟨a, _, z, hz, fresh, r, rfl, tail⟩
    · obtain ⟨j, hj, hb⟩ := ih h
      exact ⟨j, by omega, hb⟩
    · obtain ⟨j, hj, ht⟩ := ih tail
      let s := insert a (insert b r)
      have ha : a ∈ s := by simp [s]
      have hb : b ∈ s := by simp [s]
      have hr : r ⊆ s := fun w hw => by simp [s, hw]
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a (insert b r)
      have hcb := lost_le f b r
      rcases bin_restrict hf hz with ⟨simple, hc⟩ | ⟨da, db, ne, hz'⟩
      · have hv : Dead (f z) ∨ f z ∈ pool f s := by
          by_cases d : Dead (f z)
          · exact Or.inl d
          · rcases simple.resolve_left d with e | e
            · exact Or.inr (e ▸ pool_mem ha (e ▸ d))
            · exact Or.inr (e ▸ pool_mem hb (e ▸ d))
        exact ⟨j, by omega, build_sub (pool_sub hr' hv) ht⟩
      · have hv : pool f (insert z r) ⊆ insert (f z) (pool f s) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inl ⟨f a, pool_mem ha da, f b, pool_mem hb db, ne,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, db, ite_false, Nat.add_zero] at hca hcb
        omega
    · obtain ⟨j, hj, ht⟩ := ih tail
      have hr : r ⊆ insert a r := Finset.subset_insert _ _
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a r
      have hn : f z = M2 ^^^ f a := by
        have hmem : z ∈ ({M2 ^^^ a} : Finset ℕ).filter (fun x => x ≠ 0 ∧ x ≠ M2) := hz
        have he : z = M2 ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hmem).1
        rw [he, hf.mapNot]
      by_cases dz : Dead (f z)
      · exact ⟨j, by by_cases da : Dead (f a) <;> simp [charge, da] at hca <;> omega,
          build_sub (pool_sub hr' (Or.inl dz)) ht⟩
      · have da : ¬ Dead (f a) := by
          rintro (e | e) <;> apply dz <;> simp [Dead, hn, e]
        have hz' : f z ∈ uopP (f a) := by
          simp only [uopP, NT, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨hn, not_or.mp dz⟩
        have hv : pool f (insert z r) ⊆ insert (f z) (pool f (insert a r)) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inr ⟨f a, pool_mem (Finset.mem_insert_self _ _) da,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, ite_false, Nat.add_zero] at hca
        omega

def project (keep p q x : ℕ) : ℕ :=
  ((x &&& keep) &&& M2) ||| ((M2 ^^^ keep) &&&
    ((if x.testBit p then M60 else 0) ||| (if x.testBit q then NGOAL else 0)))

def pick (keep p q i : ℕ) := if keep.testBit i then i else if i < P then p else q

theorem project_bit (keep p q x i : ℕ) : (project keep p q x).testBit i =
    (decide (i < 2 * P) && x.testBit (pick keep p q i)) := by
  unfold project pick
  rw [← hNGOAL_def]
  by_cases hi : i < P <;> by_cases hj : i < 2 * P <;>
    cases h₀ : keep.testBit i <;> cases h₁ : x.testBit p <;> cases h₂ : x.testBit q <;>
    simp [hi, hj, h₀, h₁, h₂, testBit_M2, testBit_M60] <;> omega

theorem project_hom {keep p q : ℕ} (hp : p < P) (hq : P ≤ q) (hq' : q < 2 * P) :
    Restriction (project keep p q) := by
  have hi {x i : ℕ} (h : 2 * P ≤ i) : (project keep p q x).testBit i = false := by
    simp [project_bit, Nat.not_lt_of_ge h]
  refine ⟨?_, fun _ => land_M2 (fun _ => hi), fun _ => lor_M2 (fun _ => hi), ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    rw [project_bit, testBit_M60, testBit_M60]
    by_cases h : i < P <;> cases e : keep.testBit i <;> simp [pick, h, e, hp, Nat.not_lt_of_ge hq] <;> omega
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_land]
    cases decide (i < 2 * P) <;> simp
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_lor]
    cases decide (i < 2 * P) <;> simp
  · intro a; apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < 2 * P
    · have h' : pick keep p q i < 2 * P := by unfold pick; split_ifs <;> omega
      simp [project_bit, testBit_M2, h, h']
    · simp [project_bit, testBit_M2, h]

def viable (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (k + 1) &&
    (if Nat.beq ws.length (k + 1) then Nat.beq (ncuts false ws) M60 else
     if Nat.beq ws.length k then disjPair ws else Nat.beq (ncuts true ws) M60)

theorem live_viable {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) : viable k ws = true := by
  have hc := live_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  refine Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hc, ?_⟩
  split_ifs with h1 h2
  · exact Nat.beq_eq.mpr (ncuts0_of_live hn h (Or.inr (Nat.beq_eq.mp h1)))
  · exact disjPair_of_live hn h (Nat.beq_eq.mp h2)
  · exact Nat.beq_eq.mpr (ncuts1_of_live h)

def excludes (k : ℕ) (av : List ℕ) : Bool :=
  av.sublists.all (fun l => !viable k l || !nopt k l)

theorem excludes_sound {k : ℕ} {av : List ℕ} (hn : av.Nodup) (he : excludes k av = true)
    (hb : build bopP uopP M60 k av.toFinset) : False := by
  obtain ⟨S, hS, h⟩ := compress hb
  let l := av.filter (fun x => decide (x ∈ S))
  have hl : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have h' : live bopP uopP M60 k l.toFinset := hl ▸ h
  have nd : l.Nodup := hn.filter _
  have chk := List.all_eq_true.mp he l (List.mem_sublists.mpr List.filter_sublist)
  simp [live_viable nd h', nopt_complete k l nd h'] at chk

def survivors (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (l.map f).filter (fun x => decide (¬ Dead x))

theorem survivors_pool (f : ℕ → ℕ) (l : List ℕ) :
    (survivors f l).toFinset = pool f l.toFinset := by
  ext x; simp [survivors, pool]

def checkPlanAt (k : ℕ) (l : List ℕ) (keep p q : ℕ) : Bool :=
  let f := project keep p q
  let xs := (survivors f l).dedup
  decide (p < P ∧ P ≤ q ∧ q < 2 * P) && excludes (k - lost f l.toFinset) xs

theorem checkPlanAt_sound {k : ℕ} {l : List ℕ} {keep p q : ℕ} (h : checkPlanAt k l keep p q = true)
    (bad : live bopP uopP M60 k l.toFinset) : False := by
  simp only [checkPlanAt, Bool.and_eq_true, decide_eq_true_eq] at h
  let f := project keep p q
  obtain ⟨j,hj,hb⟩ := restrict_live (project_hom (keep := keep) h.1.1 h.1.2.1 h.1.2.2) bad
  change j + lost f l.toFinset ≤ k at hj
  have he : (survivors f l).dedup.toFinset = (survivors f l).toFinset := by ext w; simp
  apply excludes_sound (List.nodup_dedup _) h.2
  change build bopP uopP M60 (k - lost f l.toFinset) (survivors f l).dedup.toFinset
  rw [he,survivors_pool]
  exact build_mono hb (by omega)

abbrev Plan := Option (ℕ × ℕ × ℕ)
abbrev Record := Plan × List ℕ
def evalRecord (v : Record) := match v.1 with
  | none => !nopt 8 v.2
  | some (d,p,q) => checkPlanAt 8 v.2 d p q
theorem record_sound {v : Record} (ok : evalRecord v = true) (hn : v.2.Nodup)
    (bad : live bopP uopP M60 8 v.2.toFinset) : False := by
  rcases v with ⟨p,l⟩
  rcases p with _ | ⟨d,a,b⟩
  · simp [evalRecord, nopt_complete 8 l hn bad] at ok
  · exact checkPlanAt_sound ok bad

def w0 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30303 56) 0x3030303030303) 56) 0x3030000000000) 56) 0xffffff)

def w1 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60606 56) 0x6060606060606) 56) 0x606ff00ff0000) 56) 0x0)

def w2 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70707 56) 0x7070707070707) 56) 0x7070000000000) 56) 0xffffffffffffff)

def w3 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80808 56) 0x8080808080808) 56) 0x80800ff000000) 56) 0xff0000ff0000)

def w4 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x181818 56) 0x18181818181818) 56) 0x18180000ffffff) 56) 0x0)

def w5 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x202020 56) 0x20202020202020) 56) 0x202000000000ff) 56) 0xff0000ff)

def w6 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x404040 56) 0x40404040404040) 56) 0x4040000000ff00) 56) 0xff0000ff00)

def w7 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40404 56) 0x4040404040404) 56) 0x4040000000000) 56) 0xffffffff000000)

def w8 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70707 56) 0x7070707070707) 56) 0x707ff00ff0000) 56) 0xffffff)

def w9 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb0b0b 56) 0xb0b0b0b0b0b0b) 56) 0xb0b00ff000000) 56) 0xff0000ffffff)

def w10 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1b1b1b 56) 0x1b1b1b1b1b1b1b) 56) 0x1b1b0000ffffff) 56) 0xffffff)

def w11 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c 56) 0xc0c0c0c0c0c0c) 56) 0xc0c00ff000000) 56) 0xffffffffff0000)

def w12 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c1c1c 56) 0x1c1c1c1c1c1c1c) 56) 0x1c1c0000ffffff) 56) 0xffffffff000000)

def w13 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x242424 56) 0x24242424242424) 56) 0x242400000000ff) 56) 0xffffffff0000ff)

def w14 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x444444 56) 0x44444444444444) 56) 0x4444000000ff00) 56) 0xffffffff00ff00)

def w15 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e 56) 0xe0e0e0e0e0e0e) 56) 0xe0effffff0000) 56) 0xff0000ff0000)

def w16 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e1e1e 56) 0x1e1e1e1e1e1e1e) 56) 0x1e1eff00ffffff) 56) 0x0)

def w17 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x262626 56) 0x26262626262626) 56) 0x2626ff00ff00ff) 56) 0xff0000ff)

def w18 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x464646 56) 0x46464646464646) 56) 0x4646ff00ffff00) 56) 0xff0000ff00)

def w19 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x181818 56) 0x18181818181818) 56) 0x181800ffffffff) 56) 0xff0000ff0000)

def w20 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x282828 56) 0x28282828282828) 56) 0x282800ff0000ff) 56) 0xff00ffff00ff)

def w21 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x484848 56) 0x48484848484848) 56) 0x484800ff00ff00) 56) 0xffff00ffff00)

def w22 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x606060 56) 0x60606060606060) 56) 0x6060000000ffff) 56) 0xffff00ffff)

def w23 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfcfcfc 56) 0xfcfcfcfcfcfcfc) 56) 0xfcfcffffffffff) 56) 0xffffffff000000)

def w24 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbfbfb 56) 0xfbfbfbfbfbfbfb) 56) 0xfbfbffffffffff) 56) 0xffffff)

def w25 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf9f9f9 56) 0xf9f9f9f9f9f9f9) 56) 0xf9f900ff00ffff) 56) 0xffffffffffffff)

def w26 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7f7f7 56) 0xf7f7f7f7f7f7f7) 56) 0xf7f7ff00ffffff) 56) 0xff00ffff00ffff)

def w27 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7e7e7 56) 0xe7e7e7e7e7e7e7) 56) 0xe7e7ffff000000) 56) 0xffffffffffffff)

def w28 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdfdfdf 56) 0xdfdfdfdfdfdfdf) 56) 0xdfdfffffffff00) 56) 0xffffff00ffff00)

def w29 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbfbfbf 56) 0xbfbfbfbfbfbfbf) 56) 0xbfbfffffff00ff) 56) 0xffff00ffff00ff)

def w30 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x919191 56) 0x91919191919191) 56) 0x91910000000000) 56) 0xff000000000000)

def w31 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20202 56) 0x2020202020202) 56) 0x2020000000000) 56) 0x0)

def w32 : ℕ := 0xff0000

def w33 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10101 56) 0x1010101010101) 56) 0x1010000000000) 56) 0x0)

def w34 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x939393 56) 0x93939393939393) 56) 0x93930000000000) 56) 0xff000000ffffff)

def w35 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40404 56) 0x4040404040404) 56) 0x4040000000000) 56) 0x0)

def w36 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60606 56) 0x6060606060606) 56) 0x606ff00ff0000) 56) 0xffffffff000000)

def w37 : ℕ := 0xff0000000000

def w38 : ℕ := 0xff000000000000

def w39 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x959595 56) 0x95959595959595) 56) 0x95950000000000) 56) 0xffffffff000000)

def w40 : ℕ := (Nat.lor (Nat.shiftLeft 0xff0000 56) 0x0)

def w41 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x979797 56) 0x97979797979797) 56) 0x9797ff00ff0000) 56) 0xff000000000000)

def w42 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80808 56) 0x8080808080808) 56) 0x8080000000000) 56) 0x0)

def w43 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x999999 56) 0x99999999999999) 56) 0x999900ff000000) 56) 0xffff0000ff0000)

def w44 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x101010 56) 0x10101010101010) 56) 0x10100000000000) 56) 0x0)

def w45 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x999999 56) 0x99999999999999) 56) 0x99990000ffffff) 56) 0xff000000000000)

def w46 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6e6e6e 56) 0x6e6e6e6e6e6e6e) 56) 0x6e6effffffffff) 56) 0xffffffffffff)

def w47 : ℕ := 0xff

def w48 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x232323 56) 0x23232323232323) 56) 0x232300000000ff) 56) 0xffffffff)

def w49 : ℕ := 0xff000000

def w50 : ℕ := (Nat.lor (Nat.shiftLeft 0xff 56) 0x0)

def w51 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x383838 56) 0x38383838383838) 56) 0x38380000ffffff) 56) 0xff0000ff)

def w52 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb1b1b1 56) 0xb1b1b1b1b1b1b1) 56) 0xb1b100000000ff) 56) 0xff0000ff0000ff)

def w53 : ℕ := 0xff00

def w54 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x434343 56) 0x43434343434343) 56) 0x4343000000ff00) 56) 0xff00ffffff)

def w55 : ℕ := 0xff00000000

def w56 : ℕ := (Nat.lor (Nat.shiftLeft 0xff00 56) 0x0)

def w57 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x585858 56) 0x58585858585858) 56) 0x58580000ffffff) 56) 0xff0000ff00)

def w58 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd1d1d1 56) 0xd1d1d1d1d1d1d1) 56) 0xd1d1000000ff00) 56) 0xff00ff0000ff00)

def w59 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e0 56) 0xe0e0e0e0e0e0e0) 56) 0xe0e0ffff000000) 56) 0x0)

def w60 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe3e3e3 56) 0xe3e3e3e3e3e3e3) 56) 0xe3e3ffff000000) 56) 0xffffff)

def w61 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe4e4e4 56) 0xe4e4e4e4e4e4e4) 56) 0xe4e4ffff000000) 56) 0xffffffff000000)

def w62 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe6e6e6 56) 0xe6e6e6e6e6e6e6) 56) 0xe6e6ffffff0000) 56) 0x0)

def w63 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e0 56) 0xe0e0e0e0e0e0e0) 56) 0xe0e0ffff0000ff) 56) 0xff0000ff)

def w64 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e0 56) 0xe0e0e0e0e0e0e0) 56) 0xe0e0ffff00ff00) 56) 0xff0000ff00)

def w65 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f1f1f 56) 0x1f1f1f1f1f1f1f) 56) 0x1f1f0000ffffff) 56) 0xffffffffffffff)

def w66 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe8e8e8 56) 0xe8e8e8e8e8e8e8) 56) 0xe8e8ffff000000) 56) 0xff0000ff0000)

def w67 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf8f8f8 56) 0xf8f8f8f8f8f8f8) 56) 0xf8f8ffffffffff) 56) 0x0)

def w68 : ℕ := (Nat.lor (Nat.shiftLeft 0xff00000000 56) 0x0)

def w69 : ℕ := (Nat.lor (Nat.shiftLeft 0xff000000 56) 0x0)

def w70 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x808080 56) 0x80808080808080) 56) 0x80800000000000) 56) 0x0)

def w71 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf1f1f1 56) 0xf1f1f1f1f1f1f1) 56) 0xf1f1ffff000000) 56) 0xff000000000000)

def w72 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x202020 56) 0x20202020202020) 56) 0x20200000000000) 56) 0x0)

def w73 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x404040 56) 0x40404040404040) 56) 0x40400000000000) 56) 0x0)

def w74 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30303 56) 0x3030303030303) 56) 0x3030000000000) 56) 0xffff)

def w75 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70707 56) 0x7070707070707) 56) 0x7070000000000) 56) 0xffffffffff)

def w76 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80808 56) 0x8080808080808) 56) 0x80800000000ff) 56) 0xffff0000000000)

def w77 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e 56) 0xe0e0e0e0e0e0e) 56) 0xe0eff00ff0000) 56) 0x0)

def w78 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x101010 56) 0x10101010101010) 56) 0x101000ff000000) 56) 0xff0000ff00ff00)

def w79 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x303030 56) 0x30303030303030) 56) 0x30300000ffff00) 56) 0x0)

def w80 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x404040 56) 0x40404040404040) 56) 0x4040000000ff00) 56) 0xff0000ff00ff)

def w81 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40404 56) 0x4040404040404) 56) 0x4040000000000) 56) 0xffffff0000)

def w82 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb0b0b 56) 0xb0b0b0b0b0b0b) 56) 0xb0b00000000ff) 56) 0xffff000000ffff)

def w83 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0f0f 56) 0xf0f0f0f0f0f0f) 56) 0xf0fff00ff0000) 56) 0xffff)

def w84 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x131313 56) 0x13131313131313) 56) 0x131300ff000000) 56) 0xff0000ff00ffff)

def w85 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x333333 56) 0x33333333333333) 56) 0x33330000ffff00) 56) 0xffff)

def w86 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c 56) 0xc0c0c0c0c0c0c) 56) 0xc0c00000000ff) 56) 0xffffffffff0000)

def w87 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x141414 56) 0x14141414141414) 56) 0x141400ff000000) 56) 0xff00ffffffff00)

def w88 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x343434 56) 0x34343434343434) 56) 0x34340000ffff00) 56) 0xffffff0000)

def w89 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x444444 56) 0x44444444444444) 56) 0x4444000000ff00) 56) 0xffffffff00ff)

def w90 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x181818 56) 0x18181818181818) 56) 0x181800ff0000ff) 56) 0xffff00ff00ff00)

def w91 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x383838 56) 0x38383838383838) 56) 0x38380000ffffff) 56) 0xffff0000000000)

def w92 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x484848 56) 0x48484848484848) 56) 0x4848000000ffff) 56) 0xffff0000ff00ff)

def w93 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e1e1e 56) 0x1e1e1e1e1e1e1e) 56) 0x1e1effffff0000) 56) 0xff0000ff00ff00)

def w94 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e3e3e 56) 0x3e3e3e3e3e3e3e) 56) 0x3e3eff00ffff00) 56) 0x0)

def w95 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4e4e4e 56) 0x4e4e4e4e4e4e4e) 56) 0x4e4eff00ffff00) 56) 0xff0000ff00ff)

def w96 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x303030 56) 0x30303030303030) 56) 0x303000ffffff00) 56) 0xff0000ff00ff00)

def w97 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x505050 56) 0x50505050505050) 56) 0x505000ff00ff00) 56) 0xffff00ffffffff)

def w98 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfcfcfc 56) 0xfcfcfcfcfcfcfc) 56) 0xfcfcffffffffff) 56) 0xffffffffff0000)

def w99 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbfbfb 56) 0xfbfbfbfbfbfbfb) 56) 0xfbfbffffffffff) 56) 0xffff000000ffff)

def w100 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7f7f7 56) 0xf7f7f7f7f7f7f7) 56) 0xf7f7ffffffff00) 56) 0xffffffffff)

def w101 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf1f1f1 56) 0xf1f1f1f1f1f1f1) 56) 0xf1f100ff00ffff) 56) 0xffffffffffffff)

def w102 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xefefef 56) 0xefefefefefefef) 56) 0xefefff00ffffff) 56) 0xffff00ff00ff)

def w103 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcfcfcf 56) 0xcfcfcfcfcfcfcf) 56) 0xcfcfffff0000ff) 56) 0xffffffffffffff)

def w104 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbfbfbf 56) 0xbfbfbfbfbfbfbf) 56) 0xbfbfffffff00ff) 56) 0xff00ffff00ff00)

def w105 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa1a1a1 56) 0xa1a1a1a1a1a1a1) 56) 0xa1a100000000ff) 56) 0xff00000000)

def w106 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa3a3a3 56) 0xa3a3a3a3a3a3a3) 56) 0xa3a300000000ff) 56) 0xff0000ffff)

def w107 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa5a5a5 56) 0xa5a5a5a5a5a5a5) 56) 0xa5a500000000ff) 56) 0xffffff0000)

def w108 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa9a9a9 56) 0xa9a9a9a9a9a9a9) 56) 0xa9a900000000ff) 56) 0xffffff00000000)

def w109 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xafafaf 56) 0xafafafafafafaf) 56) 0xafafff00ff00ff) 56) 0xff00000000)

def w110 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb1b1b1 56) 0xb1b1b1b1b1b1b1) 56) 0xb1b100ff0000ff) 56) 0xff00ffff00ff00)

def w111 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb1b1b1 56) 0xb1b1b1b1b1b1b1) 56) 0xb1b10000ffffff) 56) 0xff00000000)

def w112 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5e5e5e 56) 0x5e5e5e5e5e5e5e) 56) 0x5e5effffffff00) 56) 0xffff00ffffffff)

def w113 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x434343 56) 0x43434343434343) 56) 0x4343000000ff00) 56) 0xff0000ffffff)

def w114 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe1e1e1 56) 0xe1e1e1e1e1e1e1) 56) 0xe1e1000000ffff) 56) 0xffff00ff00ff)

def w115 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x707070 56) 0x70707070707070) 56) 0x70700000ffff00) 56) 0xff0000ff00ff)

def w116 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c0 56) 0xc0c0c0c0c0c0c0) 56) 0xc0c0ffff000000) 56) 0x0)

def w117 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc3c3c3 56) 0xc3c3c3c3c3c3c3) 56) 0xc3c3ffff000000) 56) 0xffff)

def w118 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc4c4c4 56) 0xc4c4c4c4c4c4c4) 56) 0xc4c4ffff000000) 56) 0xffffff0000)

def w119 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8c8c8 56) 0xc8c8c8c8c8c8c8) 56) 0xc8c8ffff0000ff) 56) 0xffff0000000000)

def w120 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcecece 56) 0xcecececececece) 56) 0xceceffffff0000) 56) 0x0)

def w121 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c0 56) 0xc0c0c0c0c0c0c0) 56) 0xc0c0ffff00ff00) 56) 0xff0000ff00ff)

def w122 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f3f3f 56) 0x3f3f3f3f3f3f3f) 56) 0x3f3f0000ffffff) 56) 0xffffffffffffff)

def w123 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd0d0d0 56) 0xd0d0d0d0d0d0d0) 56) 0xd0d0ffff000000) 56) 0xff0000ff00ff00)

def w124 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0f0f0 56) 0xf0f0f0f0f0f0f0) 56) 0xf0f0ffffffff00) 56) 0x0)

def w125 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e 56) 0xe0e0e0e0e0e0e) 56) 0xe0eff00ff0000) 56) 0xffffff0000)

def w126 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e 56) 0xe0e0e0e0e0e0e) 56) 0xe0eff00ff00ff) 56) 0xffff0000000000)

def w127 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe1e1e1 56) 0xe1e1e1e1e1e1e1) 56) 0xe1e1ffff0000ff) 56) 0xff00000000)

def w128 : ℕ := (Nat.lor (Nat.shiftLeft 0x7f 56) 0x0)

def w129 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18 56) 0x3060c183060c18) 56) 0x3060000000007f) 56) 0xfe000000000000)

def w130 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e3c78 56) 0xf1e3c78f1e3c78) 56) 0xf1e300001fffff) 56) 0xfe000000003fff)

def w131 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c1 56) 0x83060c183060c1) 56) 0x8306000000007f) 56) 0x1fc0000000000)

def w132 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x40807f01fc000) 56) 0xfe00000fe03f80)

def w133 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d1a34 56) 0x68d1a3468d1a34) 56) 0x68d1f800000000) 56) 0x7f0000000)

def w134 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 56) 0xc183060c18306) 56) 0xc180000000000) 56) 0x1fff800000000)

def w135 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x366cd9 56) 0xb366cd9b366cd9) 56) 0xb366000000007f) 56) 0xfffc0000000000)

def w136 : ℕ := 0xfe000000000000

def w137 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x468d1a 56) 0x3468d1a3468d1a) 56) 0x346807f01fc07f) 56) 0xfe00000fe03f80)

def w138 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40810 56) 0x20408102040810) 56) 0x20400000000000) 56) 0x0)

def w139 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8f1e3c 56) 0x78f1e3c78f1e3c) 56) 0x78f1f80000007f) 56) 0xfe0007f0000000)

def w140 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc78f1e 56) 0x3c78f1e3c78f1e) 56) 0x3c78000000007f) 56) 0xfffff800000000)

def w141 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x102040 56) 0x81020408102040) 56) 0x8102000000007f) 56) 0x0)

def w142 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e7cf9 56) 0xf3e7cf9f3e7cf9) 56) 0xf3e700001fffff) 56) 0xfffc0000003fff)

def w143 : ℕ := (Nat.lor (Nat.shiftLeft 0x1fc000 56) 0xfe000000003f80)

def w144 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5ebd7a 56) 0xf5ebd7af5ebd7a) 56) 0xf5eb07f01fffff) 56) 0xfe00000fe03fff)

def w145 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc1830 56) 0x60c183060c1830) 56) 0x60c10000000000) 56) 0x0)

def w146 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9f3e7c 56) 0xf9f3e7cf9f3e7c) 56) 0xf9f3f8001fffff) 56) 0xfe0007f0003fff)

def w147 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdfbf7e 56) 0xfdfbf7efdfbf7e) 56) 0xfdfb00001fffff) 56) 0xfffff800003fff)

def w148 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c3 56) 0x870e1c3870e1c3) 56) 0x870e07f01fc07f) 56) 0xfffc000fe03f80)

def w149 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbd7af5 56) 0xebd7af5ebd7af5) 56) 0xebd7f80000007f) 56) 0x1fc07f0000000)

def w150 : ℕ := 0x1fc0000000000

def w151 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf1e3c7 56) 0x8f1e3c78f1e3c7) 56) 0x8f1e000000007f) 56) 0x1fff800000000)

def w152 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcd9b36 56) 0x6cd9b366cd9b36) 56) 0x6cd9fff01fc000) 56) 0xfe0007ffe03f80)

def w153 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x4080000000000) 56) 0x0)

def w154 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 56) 0xc183060c18306) 56) 0xc1807f01fc000) 56) 0xfffff80fe03f80)

def w155 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x810204 56) 0x8102040810204) 56) 0x8100000000000) 56) 0x0)

def w156 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcd9b36 56) 0x6cd9b366cd9b36) 56) 0x6cd9f800000000) 56) 0x1fffff0000000)

def w157 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf9f3e7 56) 0xcf9f3e7cf9f3e7) 56) 0xcf9fffffffff80) 56) 0x1ffffffffffff)

def w158 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe1c387 56) 0xe1c3870e1c387) 56) 0xe1cffffe00000) 56) 0x1ffffffffc000)

def w159 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcf9f3e 56) 0x7cf9f3e7cf9f3e) 56) 0x7cf9ffffffff80) 56) 0xfe03ffffffffff)

def w160 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf7efd 56) 0xfbf7efdfbf7efd) 56) 0xfbf7f80fe03fff) 56) 0x1fffff01fc07f)

def w161 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x72e5cb 56) 0x972e5cb972e5cb) 56) 0x972e07ffffffff) 56) 0xfffff80fffffff)

def w162 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e7cf9 56) 0xf3e7cf9f3e7cf9) 56) 0xf3e7ffffffffff) 56) 0xfe0007ffffffff)

def w163 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x102040 56) 0x81020408102040) 56) 0x81020000000000) 56) 0x0)

def w164 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060 56) 0xc183060c183060) 56) 0xc18300001fff80) 56) 0x3fff)

def w165 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3870e1 56) 0xc3870e1c3870e1) 56) 0xc38700001fffff) 56) 0x1fc0000003fff)

def w166 : ℕ := (Nat.lor (Nat.shiftLeft 0x1fc000 56) 0x3f80)

def w167 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x58b162 56) 0xc58b162c58b162) 56) 0xc58b07f01fff80) 56) 0xfe00000fe03fff)

def w168 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x81020 56) 0x40810204081020) 56) 0x40810000000000) 56) 0x0)

def w169 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9d3a74 56) 0xe9d3a74e9d3a74) 56) 0xe9d3f8001fff80) 56) 0x7f0003fff)

def w170 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd9b366 56) 0xcd9b366cd9b366) 56) 0xcd9b00001fff80) 56) 0x1fff800003fff)

def w171 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7cf9f 56) 0x3e7cf9f3e7cf9f) 56) 0x3e7cffffe0007f) 56) 0xffffffffffc000)

def w172 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060 56) 0xc183060c183060) 56) 0xc18300001fffff) 56) 0x3fff)

def w173 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x40807f01fc07f) 56) 0xfe00000fe03f80)

def w174 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d1a34 56) 0x68d1a3468d1a34) 56) 0x68d1f80000007f) 56) 0x7f0000000)

def w175 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 56) 0xc183060c18306) 56) 0xc18000000007f) 56) 0x1fff800000000)

def w176 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 56) 0xffffffffffffff) 56) 0xffffffffffff80) 56) 0xffffffffffffff)

def w177 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x76eddb 56) 0xb76eddbb76eddb) 56) 0xb76e07f01fc07f) 56) 0xfffc000fe03f80)

def w178 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf7efd 56) 0xfbf7efdfbf7efd) 56) 0xfbf7f80000007f) 56) 0xfffc07f0000000)

def w179 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7efdf 56) 0xbf7efdfbf7efdf) 56) 0xbf7e000000007f) 56) 0xfffff800000000)

def w180 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc99326 56) 0x4c993264c99326) 56) 0x4c99ffffffff80) 56) 0x3ffffffffff)

def w181 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060 56) 0xc183060c183060) 56) 0xc18300001fff80) 56) 0xfe000000003fff)

def w182 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c1 56) 0x83060c183060c1) 56) 0x8306000000007f) 56) 0xfffc0000000000)

def w183 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d1a34 56) 0x68d1a3468d1a34) 56) 0x68d1f800000000) 56) 0xfe0007f0000000)

def w184 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 56) 0xc183060c18306) 56) 0xc180000000000) 56) 0xfffff800000000)

def w185 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 56) 0xffffffffffffff) 56) 0xffffffffffffff) 56) 0x1ffffffffffff)

def w186 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcf9f3e 56) 0x7cf9f3e7cf9f3e) 56) 0x7cf9fff01fc07f) 56) 0xfe0007ffe03f80)

def w187 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc78f1e 56) 0x3c78f1e3c78f1e) 56) 0x3c7807f01fc07f) 56) 0xfffff80fe03f80)

def w188 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb972e5 56) 0xcb972e5cb972e5) 56) 0xcb97f80fe03f80) 56) 0x1fffff01fc07f)

def w189 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c3870 56) 0xe1c3870e1c3870) 56) 0xe1c300001fff80) 56) 0x3fff)

def w190 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3468d1 56) 0xa3468d1a3468d1) 56) 0xa346000000007f) 56) 0x1fc0000000000)

def w191 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x448912 56) 0x24489122448912) 56) 0x244807f01fc000) 56) 0xfe00000fe03f80)

def w192 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc58b16 56) 0x2c58b162c58b16) 56) 0x2c580000000000) 56) 0x1fff800000000)

def w193 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbf7ef 56) 0xdfbf7efdfbf7ef) 56) 0xdfbfffffffffff) 56) 0xffffffffffffff)

def w194 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcf9f3e 56) 0x7cf9f3e7cf9f3e) 56) 0x7cf9f80000007f) 56) 0xfffffff0000000)

def w195 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c3 56) 0x870e1c3870e1c3) 56) 0x870e07ffffff80) 56) 0x1fff80fffffff)

def w196 : ℕ := (Nat.lor (Nat.shiftLeft 0x7f 56) 0x1fc0000000000)

def w197 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x4080000000000) 56) 0xfe000000000000)

def w198 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x850a14 56) 0x2850a142850a14) 56) 0x28500000000000) 56) 0x0)

def w199 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3870e1 56) 0xc3870e1c3870e1) 56) 0xc387ffffffff80) 56) 0x7ffffffff)

def w200 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x162c58 56) 0xb162c58b162c58) 56) 0xb162000000007f) 56) 0xfe000000000000)

def w201 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x50a142 56) 0x850a142850a142) 56) 0x850a07f01fc000) 56) 0xfe00000fe03f80)

def w202 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9d3a74 56) 0xe9d3a74e9d3a74) 56) 0xe9d3f800000000) 56) 0x7f0000000)

def w203 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd1a346 56) 0x8d1a3468d1a346) 56) 0x8d1a0000000000) 56) 0x1fff800000000)

def w204 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xefdfbf 56) 0x7efdfbf7efdfbf) 56) 0x7efdffffffffff) 56) 0xffffffffffffff)

def w205 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x78f1e3 56) 0xc78f1e3c78f1e3) 56) 0xc78f07f01fffff) 56) 0xfffc000fe03fff)

def w206 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbd7af5 56) 0xebd7af5ebd7af5) 56) 0xebd7f8001fffff) 56) 0x1fc07f0003fff)

def w207 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf9f3e7 56) 0xcf9f3e7cf9f3e7) 56) 0xcf9f00001fffff) 56) 0x1fff800003fff)

def w208 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc78f1e 56) 0x3c78f1e3c78f1e) 56) 0x3c78ffffe00000) 56) 0xfe03ffffffc000)

def w209 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18 56) 0x3060c183060c18) 56) 0x306000001fc07f) 56) 0xfe000000003f80)

def w210 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c1 56) 0x83060c183060c1) 56) 0x830600001fc07f) 56) 0x1fc0000003f80)

def w211 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d1a34 56) 0x68d1a3468d1a34) 56) 0x68d1f8001fc000) 56) 0x7f0003f80)

def w212 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 56) 0xc183060c18306) 56) 0xc1800001fc000) 56) 0x1fff800003f80)

def w213 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 56) 0xffffffffffffff) 56) 0xffffffffe03fff) 56) 0xffffffffffc07f)

def w214 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xddbb76 56) 0xeddbb76eddbb76) 56) 0xeddbfff01fff80) 56) 0xfe0007ffe03fff)

def w215 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd9b366 56) 0xcd9b366cd9b366) 56) 0xcd9b07f01fff80) 56) 0xfffff80fe03fff)

def w216 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa74e9d 56) 0x3a74e9d3a74e9d) 56) 0x3a74f80fe0007f) 56) 0x1fffff01fc000)

def w217 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe1c38 56) 0x70e1c3870e1c38) 56) 0x70e1000000007f) 56) 0xfe000000000000)

def w218 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3870e1 56) 0xc3870e1c3870e1) 56) 0xc387000000007f) 56) 0x1fc0000000000)

def w219 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x489122 56) 0x44891224489122) 56) 0x448907f01fc000) 56) 0xfe00000fe03f80)

def w220 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc99326 56) 0x4c993264c99326) 56) 0x4c990000000000) 56) 0x1fff800000000)

def w221 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7efdf 56) 0xbf7efdfbf7efdf) 56) 0xbf7effffffffff) 56) 0xffffffffffffff)

def w222 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xddbb76 56) 0xeddbb76eddbb76) 56) 0xeddbf8001fff80) 56) 0x1fffff0003fff)

def w223 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x62c58b 56) 0x162c58b162c58b) 56) 0x162c07ffe0007f) 56) 0xfffff80fffc000)

def w224 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x102040 56) 0x81020408102040) 56) 0x81020000000000) 56) 0x1fc0000000000)

def w225 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x40800001fc000) 56) 0x3f80)

def w226 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x891224 56) 0x48912244891224) 56) 0x48910000000000) 56) 0x0)

def w227 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x264c99 56) 0x3264c993264c99) 56) 0x3264ffffe0007f) 56) 0xfe0007ffffc000)

def w228 : ℕ := (Nat.lor (Nat.shiftLeft 0x7f 56) 0xfe000000000000)

def w229 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x102040 56) 0x81020408102040) 56) 0x810200001fc000) 56) 0x3f80)

def w230 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfdfbf7 56) 0xefdfbf7efdfbf7) 56) 0xefdffff01fc07f) 56) 0xfffc07ffe03f80)

def w231 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x4080000000000) 56) 0x1fc0000000000)

def w232 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf1e3c7 56) 0x8f1e3c78f1e3c7) 56) 0x8f1e07f01fc07f) 56) 0xfffff80fe03f80)

def w233 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8f1e3c 56) 0x78f1e3c78f1e3c) 56) 0x78f1f80fe03f80) 56) 0x3fff01fc07f)

def w234 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40810 56) 0x20408102040810) 56) 0x2040000000007f) 56) 0x0)

def w235 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060 56) 0xc183060c183060) 56) 0xc1830000000000) 56) 0x0)

def w236 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x810204 56) 0x8102040810204) 56) 0x8100000000000) 56) 0x1fc0000000000)

def w237 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfdfbf7 56) 0xefdfbf7efdfbf7) 56) 0xefdff80000007f) 56) 0x1fffff0000000)

def w238 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x42850a 56) 0x142850a142850a) 56) 0x142807ffffff80) 56) 0xfe03f80fffffff)

def w239 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18 56) 0x3060c183060c18) 56) 0x3060000000007f) 56) 0xfffc0000000000)

def w240 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060 56) 0xc183060c183060) 56) 0xc18300001fff80) 56) 0x1fc0000003fff)

def w241 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x40807f01fc000) 56) 0xfffc000fe03f80)

def w242 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d1a34 56) 0x68d1a3468d1a34) 56) 0x68d1f800000000) 56) 0x1fc07f0000000)

def w243 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 56) 0xffffffffffffff) 56) 0xffffffffffffff) 56) 0xfe03ffffffffff)

def w244 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe1c38 56) 0x70e1c3870e1c38) 56) 0x70e1ffffffff80) 56) 0xfe0007ffffffff)

def w245 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40810 56) 0x20408102040810) 56) 0x20400000000000) 56) 0xfe000000000000)

def w246 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x81020 56) 0x40810204081020) 56) 0x408100001fc000) 56) 0x3f80)

def w247 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 56) 0xc183060c18306) 56) 0xc180000000000) 56) 0x0)

def w248 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcd9b36 56) 0x6cd9b366cd9b36) 56) 0x6cd9fff01fc000) 56) 0xffffffffe03f80)

def w249 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3264c9 56) 0x93264c993264c9) 56) 0x9326000fe03fff) 56) 0x1fff8001fc07f)

def w250 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x468d1a 56) 0x3468d1a3468d1a) 56) 0x3468000000007f) 56) 0xfe000000000000)

def w251 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x58b162 56) 0xc58b162c58b162) 56) 0xc58b00001fff80) 56) 0x3fff)

def w252 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c3 56) 0x870e1c3870e1c3) 56) 0x870e000000007f) 56) 0x1fc0000000000)

def w253 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcd9b36 56) 0x6cd9b366cd9b36) 56) 0x6cd9f800000000) 56) 0x7f0000000)

def w254 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf7efd 56) 0xfbf7efdfbf7efd) 56) 0xfbf7ffffffffff) 56) 0xffffffffffffff)

def w255 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e7cf9 56) 0xf3e7cf9f3e7cf9) 56) 0xf3e7f80fe03fff) 56) 0x7f01fc07f)

def w256 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x870e1c 56) 0x3870e1c3870e1c) 56) 0x3870000000007f) 56) 0xfe000000000000)

def w257 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x993264 56) 0xc993264c993264) 56) 0xc99300001fff80) 56) 0x3fff)

def w258 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb162c5 56) 0x8b162c58b162c5) 56) 0x8b16000000007f) 56) 0x1fc0000000000)

def w259 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 56) 0xc183060c18306) 56) 0xc1807f01fc000) 56) 0xfe00000fe03f80)

def w260 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7efdfb 56) 0xf7efdfbf7efdfb) 56) 0xf7efffffffffff) 56) 0xffffffffffffff)

def w261 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3264c9 56) 0x93264c993264c9) 56) 0x932607ffffffff) 56) 0xfe00000fffffff)

def w262 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c1 56) 0x83060c183060c1) 56) 0x83060000000000) 56) 0x1fc0000000000)

def w263 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf9f3e7 56) 0xcf9f3e7cf9f3e7) 56) 0xcf9fffffffffff) 56) 0x1ffffffffffff)

def w264 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x40807f01fc000) 56) 0xfe03f80)

def w265 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf9f3e7 56) 0xcf9f3e7cf9f3e7) 56) 0xcf9fffffffff80) 56) 0xffffffffffffff)

def w266 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x891224 56) 0x48912244891224) 56) 0x4891f800000000) 56) 0x7f0000000)

def w267 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfdfbf7 56) 0xefdfbf7efdfbf7) 56) 0xefdfffffffff80) 56) 0x1ffffffffffff)

def w268 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x204081 56) 0x2040810204081) 56) 0x204000000007f) 56) 0x1fc0000000000)

def w269 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7efdf 56) 0xbf7efdfbf7efdf) 56) 0xbf7effffe0007f) 56) 0xffffffffffc000)

def w270 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x40807f0000000) 56) 0xfe00000fe00000)

def w271 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7cf9f 56) 0x3e7cf9f3e7cf9f) 56) 0x3e7cffffffc07f) 56) 0xffffffffffff80)

def w272 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x850a14 56) 0x2850a142850a14) 56) 0x2850f800000000) 56) 0x7f0000000)

def w273 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xefdfbf 56) 0x7efdfbf7efdfbf) 56) 0x7efdffffe0007f) 56) 0xffffffffffc000)

def w274 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18 56) 0x3060c183060c18) 56) 0x30600000000000) 56) 0xfe000000000000)

def w275 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcf9f3e 56) 0x7cf9f3e7cf9f3e) 56) 0x7cf9ffffffffff) 56) 0xfe03ffffffffff)

def w276 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x81020 56) 0x40810204081020) 56) 0x408100001fff80) 56) 0x3fff)

def w277 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdfbf7e 56) 0xfdfbf7efdfbf7e) 56) 0xfdfbffffffff80) 56) 0xfe03ffffffffff)

def w278 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 56) 0xc183060c18306) 56) 0xc180000000000) 56) 0x3f800000000)

def w279 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcf9f3e 56) 0x7cf9f3e7cf9f3e) 56) 0x7cf9ffffffff80) 56) 0xffffffffffffff)

def w280 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18 56) 0x3060c183060c18) 56) 0x3060000000007f) 56) 0x0)

def w281 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf7efd 56) 0xfbf7efdfbf7efd) 56) 0xfbf7f80fe03fff) 56) 0xfffffff01fc07f)

def w282 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060 56) 0xc183060c183060) 56) 0xc1830000003f80) 56) 0x7f)

def w283 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf7efd 56) 0xfbf7efdfbf7efd) 56) 0xfbf7f80fffffff) 56) 0x1fffff01fffff)

def w284 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x810204 56) 0x8102040810204) 56) 0x8100000000000) 56) 0x1fff800000000)

def w285 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 56) 0xffffffffffffff) 56) 0xfffff80fe03fff) 56) 0x1fffff01fc07f)

def w286 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20408 56) 0x10204081020408) 56) 0x1020000000007f) 56) 0xfe000000000000)

def w287 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x76eddb 56) 0xb76eddbb76eddb) 56) 0xb76e07ffffffff) 56) 0xfffff80fffffff)

def w288 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x102040 56) 0x81020408102040) 56) 0x810200001fff80) 56) 0x3fff)

def w289 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7af5eb 56) 0xd7af5ebd7af5eb) 56) 0xd7af07ffffffff) 56) 0xfffff80fffffff)

def w290 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 56) 0x4081020408102) 56) 0x4080000000000) 56) 0x1fff800000000)

def w291 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf3e7cf 56) 0x9f3e7cf9f3e7cf) 56) 0x9f3e07ffffffff) 56) 0xfffff80fffffff)

def w292 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c1 56) 0x83060c183060c1) 56) 0x8306000000007f) 56) 0x0)

def w293 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e7cf9 56) 0xf3e7cf9f3e7cf9) 56) 0xf3e7ffffffffff) 56) 0xfffc07ffffffff)

def w294 : ℕ := (Nat.lor (Nat.shiftLeft 0x7f01fc000 56) 0xfe00000fe03f80)

def w295 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7efdfb 56) 0xf7efdfbf7efdfb) 56) 0xf7efffffffffff) 56) 0xfe0007ffffffff)

def w296 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc1830 56) 0x60c183060c1830) 56) 0x60c1f800000000) 56) 0x7f0000000)

def w297 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf7efd 56) 0xfbf7efdfbf7efd) 56) 0xfbf7ffffffffff) 56) 0xfe0007ffffffff)

def p0 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x848484 56) 0x84848484848484) 56) 0x8484ff00000000) 56) 0xff000000000000),48,98)

def p1 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa7a7a7 56) 0xa7a7a7a7a7a7a7) 56) 0xa7a7ff00000000) 56) 0xff0000ff0000ff),0,96)

def p2 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbcbcbc 56) 0xbcbcbcbcbcbcbc) 56) 0xbcbcffffff00ff) 56) 0xffff00ff000000),24,98)

def p3 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbbbbbb 56) 0xbbbbbbbbbbbbbb) 56) 0xbbbbffffff00ff) 56) 0xff00ff),0,96)

def p4 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x141414 56) 0x14141414141414) 56) 0x14140000ff0000) 56) 0xff000000000000),48,98)

def p5 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc7c7c7 56) 0xc7c7c7c7c7c7c7) 56) 0xc7c7ff00000000) 56) 0xff00ff0000ff00),8,96)

def p6 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9c9c9c 56) 0x9c9c9c9c9c9c9c) 56) 0x9c9cffffff0000) 56) 0xffff0000000000),40,98)

def p7 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb4b4b4 56) 0xb4b4b4b4b4b4b4) 56) 0xb4b4ff00ff00ff) 56) 0xff0000ff000000),24,98)

def p8 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x222222 56) 0x22222222222222) 56) 0x2222ff00000000) 56) 0xff),0,97)

def p9 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x424242 56) 0x42424242424242) 56) 0x4242ff00000000) 56) 0xff00),8,97)

def p10 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x282828 56) 0x28282828282828) 56) 0x282800ff0000ff) 56) 0x0),56,99)

def p11 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x484848 56) 0x48484848484848) 56) 0x484800ff00ff00) 56) 0x0),64,99)

def p12 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7e7e7 56) 0xe7e7e7e7e7e7e7) 56) 0xe7e7ff00000000) 56) 0xff00ffff00ffff),0,96)

def p13 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7f7f7 56) 0xf7f7f7f7f7f7f7) 56) 0xf7f7ff00ffffff) 56) 0xff00ffff00ffff),0,96)

def p14 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x686868 56) 0x68686868686868) 56) 0x686800ff00ffff) 56) 0x0),56,99)

def p15 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x646464 56) 0x64646464646464) 56) 0x6464ff00000000) 56) 0xffff000000),24,98)

def p16 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6a6a6a 56) 0x6a6a6a6a6a6a6a) 56) 0x6a6affffffffff) 56) 0xffffff),0,97)

def p17 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x626262 56) 0x62626262626262) 56) 0x6262ff00000000) 56) 0xffff),0,97)

def p18 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6c6c6c 56) 0x6c6c6c6c6c6c6c) 56) 0x6c6cffffffffff) 56) 0xffffff000000),24,98)

def p19 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe4e4e4 56) 0xe4e4e4e4e4e4e4) 56) 0xe4e4ff00000000) 56) 0xff00ffff000000),24,98)

def p20 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe4e4e4 56) 0xe4e4e4e4e4e4e4) 56) 0xe4e4ffff000000) 56) 0xffffffff000000),24,98)

def p21 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf4f4f4 56) 0xf4f4f4f4f4f4f4) 56) 0xf4f4ff00ffffff) 56) 0xff00ffff000000),24,98)

def p22 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x666666 56) 0x66666666666666) 56) 0x6666ff00000000) 56) 0xffff00ffff),0,97)

def p23 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x686868 56) 0x68686868686868) 56) 0x6868ffffffffff) 56) 0x0),56,99)

def p24 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc7c7c7 56) 0xc7c7c7c7c7c7c7) 56) 0xc7c7ffff000000) 56) 0xffffff00ffff00),8,96)

def p25 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd7d7d7 56) 0xd7d7d7d7d7d7d7) 56) 0xd7d7ff00ffff00) 56) 0xff00ff0000ff00),8,96)

def p26 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa7a7a7 56) 0xa7a7a7a7a7a7a7) 56) 0xa7a7ffff000000) 56) 0xffff00ffff00ff),0,96)

def p27 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb7b7b7 56) 0xb7b7b7b7b7b7b7) 56) 0xb7b7ff00ff00ff) 56) 0xff0000ff0000ff),0,96)

def p28 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0a0a 56) 0xa0a0a0a0a0a0a) 56) 0xa0a0000ff0000) 56) 0xff0000),16,97)

def p29 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c 56) 0xc0c0c0c0c0c0c) 56) 0xc0c0000ff0000) 56) 0xff0000000000),40,98)

def p30 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x222222 56) 0x22222222222222) 56) 0x2222ffff000000) 56) 0xff00ff),0,97)

def p31 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x242424 56) 0x24242424242424) 56) 0x2424ff00000000) 56) 0xff000000),24,98)

def p32 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x878787 56) 0x87878787878787) 56) 0x8787ffff000000) 56) 0xffff0000ff0000),16,96)

def p33 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f1f1f 56) 0x1f1f1f1f1f1f1f) 56) 0x1f1f0000ff0000) 56) 0xffff0000ff0000),16,96)

def p34 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdcdcdc 56) 0xdcdcdcdcdcdcdc) 56) 0xdcdcffffffff00) 56) 0xffffff00000000),32,98)

def p35 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd4d4d4 56) 0xd4d4d4d4d4d4d4) 56) 0xd4d4ff00ffff00) 56) 0xff00ff00000000),32,98)

def p36 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x444444 56) 0x44444444444444) 56) 0x4444ff00000000) 56) 0xff00000000),32,98)

def p37 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f1f1f 56) 0x1f1f1f1f1f1f1f) 56) 0x1f1f0000ff00ff) 56) 0xffff00ffff00ff),0,96)

def p38 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f1f1f 56) 0x1f1f1f1f1f1f1f) 56) 0x1f1f0000ffff00) 56) 0xffffff00ffff00),8,96)

def p39 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x282828 56) 0x28282828282828) 56) 0x282800ff0000ff) 56) 0xff00ff),0,99)

def p40 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x484848 56) 0x48484848484848) 56) 0x484800ff00ff00) 56) 0xffff00),8,99)

def p41 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb9b9b9 56) 0xb9b9b9b9b9b9b9) 56) 0xb9b900ff0000ff) 56) 0xff00ff),0,96)

def p42 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbfbfb 56) 0xfbfbfbfbfbfbfb) 56) 0xfbfbffffffffff) 56) 0xffffff),0,96)

def p43 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb3b3b3 56) 0xb3b3b3b3b3b3b3) 56) 0xb3b3ff00ff00ff) 56) 0xff),0,96)

def p44 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9b9b9b 56) 0x9b9b9b9b9b9b9b) 56) 0x9b9bffffff0000) 56) 0xff0000),16,96)

def p45 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x191919 56) 0x19191919191919) 56) 0x19190000000000) 56) 0xffff0000ff0000),16,96)

def p46 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x646464 56) 0x64646464646464) 56) 0x6464ff00ffffff) 56) 0xffff000000),24,98)

def p47 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c 56) 0xc0c0c0c0c0c0c) 56) 0xc0c0000ffffff) 56) 0xffffff000000),24,98)

def p48 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x626262 56) 0x62626262626262) 56) 0x6262ff00ffffff) 56) 0xffff),0,97)

def p49 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0a0a 56) 0xa0a0a0a0a0a0a) 56) 0xa0a0000ffffff) 56) 0xffffff),0,97)

def p50 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x141414 56) 0x14141414141414) 56) 0x14140000ffffff) 56) 0xff00ffff000000),24,98)

def p51 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f1f1f 56) 0x1f1f1f1f1f1f1f) 56) 0x1f1f0000ffffff) 56) 0xffffffffffffff),0,96)

def p52 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x686868 56) 0x68686868686868) 56) 0x686800ff00ffff) 56) 0xffffff000000),24,99)

def p53 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6e6e6e 56) 0x6e6e6e6e6e6e6e) 56) 0x6e6effffffffff) 56) 0xffffffffffff),0,97)

def p54 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x686868 56) 0x68686868686868) 56) 0x686800ff00ffff) 56) 0xffffff),0,99)

def p55 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x171717 56) 0x17171717171717) 56) 0x17170000ffffff) 56) 0xff00ffff00ffff),0,96)

def p56 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfcfcfc 56) 0xfcfcfcfcfcfcfc) 56) 0xfcfcffffffffff) 56) 0xffffffff000000),24,98)

def p57 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x141414 56) 0x14141414141414) 56) 0x14140000ffff00) 56) 0xff00ff00000000),32,98)

def p58 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x484848 56) 0x48484848484848) 56) 0x484800ff00ffff) 56) 0x0),56,99)

def p59 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0a0a 56) 0xa0a0a0a0a0a0a) 56) 0xa0a0000ffff00) 56) 0xffff00),8,97)

def p60 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x484848 56) 0x48484848484848) 56) 0x484800ff00ff00) 56) 0xffff00000000),32,99)

def p61 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4e4e4e 56) 0x4e4e4e4e4e4e4e) 56) 0x4e4effffffff00) 56) 0xffff00ffff00),8,97)

def p62 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x464646 56) 0x46464646464646) 56) 0x4646ff00000000) 56) 0xff0000ff00),8,97)

def p63 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x444444 56) 0x44444444444444) 56) 0x4444ff00000000) 56) 0xffff000000),24,98)

def p64 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c 56) 0xc0c0c0c0c0c0c) 56) 0xc0c0000ffff00) 56) 0xffff00000000),32,98)

def p65 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a4a4a 56) 0x4a4a4a4a4a4a4a) 56) 0x4a4affffffff00) 56) 0xffff00),8,97)

def p66 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x424242 56) 0x42424242424242) 56) 0x4242ff00000000) 56) 0xffff),0,97)

def p67 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdbdbdb 56) 0xdbdbdbdbdbdbdb) 56) 0xdbdbffffffff00) 56) 0xffff00),8,96)

def p68 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x626262 56) 0x62626262626262) 56) 0x6262ff00000000) 56) 0xff00),8,97)

def p69 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x646464 56) 0x64646464646464) 56) 0x6464ff00000000) 56) 0xff00000000),32,98)

def p70 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x171717 56) 0x17171717171717) 56) 0x17170000ffff00) 56) 0xff00ff0000ff00),8,96)

def p71 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x686868 56) 0x68686868686868) 56) 0x686800ff00ff00) 56) 0x0),64,99)

def p72 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x141414 56) 0x14141414141414) 56) 0x14140000ff00ff) 56) 0xff0000ff000000),24,98)

def p73 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x282828 56) 0x28282828282828) 56) 0x282800ff00ffff) 56) 0x0),56,99)

def p74 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0a0a 56) 0xa0a0a0a0a0a0a) 56) 0xa0a0000ff00ff) 56) 0xff00ff),0,97)

def p75 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x282828 56) 0x28282828282828) 56) 0x282800ff0000ff) 56) 0xff00ff000000),24,99)

def p76 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e2e2e 56) 0x2e2e2e2e2e2e2e) 56) 0x2e2effffff00ff) 56) 0xff00ffff00ff),0,97)

def p77 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x262626 56) 0x26262626262626) 56) 0x2626ff00000000) 56) 0xff0000ff),0,97)

def p78 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x242424 56) 0x24242424242424) 56) 0x2424ff00000000) 56) 0xffff000000),24,98)

def p79 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c 56) 0xc0c0c0c0c0c0c) 56) 0xc0c0000ff00ff) 56) 0xff00ff000000),24,98)

def p80 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2a2a2a 56) 0x2a2a2a2a2a2a2a) 56) 0x2a2affffff00ff) 56) 0xff00ff),0,97)

def p81 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x222222 56) 0x22222222222222) 56) 0x2222ff00000000) 56) 0xffff),0,97)

def p82 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x626262 56) 0x62626262626262) 56) 0x6262ff00000000) 56) 0xff),0,97)

def p83 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x646464 56) 0x64646464646464) 56) 0x6464ff00000000) 56) 0xff000000),24,98)

def p84 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x171717 56) 0x17171717171717) 56) 0x17170000ff00ff) 56) 0xff0000ff0000ff),0,96)

def p85 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x686868 56) 0x68686868686868) 56) 0x686800ff0000ff) 56) 0x0),56,99)

def p86 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9f9f9f 56) 0x9f9f9f9f9f9f9f) 56) 0x9f9fffffff0000) 56) 0xffff0000ff0000),16,96)

def p87 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e 56) 0xe0e0e0e0e0e0e) 56) 0xe0e0000ff0000) 56) 0xff0000ff0000),16,97)

def p88 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x242424 56) 0x24242424242424) 56) 0x2424ffff000000) 56) 0xff00ff000000),24,98)

def p89 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x161616 56) 0x16161616161616) 56) 0x16160000ff0000) 56) 0xff000000000000),48,97)

def p90 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbfbfbf 56) 0xbfbfbfbfbfbfbf) 56) 0xbfbfffffff00ff) 56) 0xffff00ffff00ff),0,96)

def p91 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbfbfbf 56) 0xbfbfbfbfbfbfbf) 56) 0xbfbfffffff00ff) 56) 0xff00ffff00ff),0,96)

def p92 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2c2c2c 56) 0x2c2c2c2c2c2c2c) 56) 0x2c2cffffff00ff) 56) 0xff00ff000000),24,98)

def p93 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x848484 56) 0x84848484848484) 56) 0x8484ff00000000) 56) 0xff00000000),32,98)

def p94 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x888888 56) 0x88888888888888) 56) 0x8888ff000000ff) 56) 0x0),56,99)

def p95 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcfcfcf 56) 0xcfcfcfcfcfcfcf) 56) 0xcfcfff000000ff) 56) 0xffff00ff00ff),0,96)

def p96 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf4f4f4 56) 0xf4f4f4f4f4f4f4) 56) 0xf4f4ffffffff00) 56) 0xffffff0000),16,98)

def p97 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x242424 56) 0x24242424242424) 56) 0x24240000ff0000) 56) 0xff00000000),32,98)

def p98 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf8f8f8 56) 0xf8f8f8f8f8f8f8) 56) 0xf8f8ffffffffff) 56) 0xffff0000000000),40,99)

def p99 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x282828 56) 0x28282828282828) 56) 0x28280000ff00ff) 56) 0x0),56,99)

def p100 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb4b4b4 56) 0xb4b4b4b4b4b4b4) 56) 0xb4b4ffffff0000) 56) 0xffff000000),24,98)

def p101 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe4e4e4 56) 0xe4e4e4e4e4e4e4) 56) 0xe4e4ff00ffff00) 56) 0xff00ff0000),16,98)

def p102 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x424242 56) 0x42424242424242) 56) 0x4242ff00000000) 56) 0xff),0,97)

def p103 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x505050 56) 0x50505050505050) 56) 0x505000ff00ff00) 56) 0x0),64,100)

def p104 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcbcbcb 56) 0xcbcbcbcbcbcbcb) 56) 0xcbcbffff0000ff) 56) 0xffff000000ffff),0,96)

def p105 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcbcbcb 56) 0xcbcbcbcbcbcbcb) 56) 0xcbcbff000000ff) 56) 0xff00000000ff),0,96)

def p106 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xebebeb 56) 0xebebebebebebeb) 56) 0xebebff00ffffff) 56) 0xff00000000ff),0,96)

def p107 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x121212 56) 0x12121212121212) 56) 0x12120000ff0000) 56) 0xff00),8,97)

def p108 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5c5c5c 56) 0x5c5c5c5c5c5c5c) 56) 0x5c5cffffffff00) 56) 0xffff00ffff0000),16,98)

def p109 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x141414 56) 0x14141414141414) 56) 0x14140000ff0000) 56) 0xff000000),24,98)

def p110 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x181818 56) 0x18181818181818) 56) 0x18180000ff0000) 56) 0xff000000000000),48,99)

def p111 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb8b8b8 56) 0xb8b8b8b8b8b8b8) 56) 0xb8b8ffffff00ff) 56) 0xff000000000000),48,99)

def p112 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x424242 56) 0x42424242424242) 56) 0x4242ffff000000) 56) 0xffff),0,97)

def p113 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x121212 56) 0x12121212121212) 56) 0x1212ffffff0000) 56) 0xff00),8,97)

def p114 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x444444 56) 0x44444444444444) 56) 0x4444ff00000000) 56) 0xff0000),16,98)

def p115 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc7c7c7 56) 0xc7c7c7c7c7c7c7) 56) 0xc7c7ff00000000) 56) 0xff00ff00ff),0,96)

def p116 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x878787 56) 0x87878787878787) 56) 0x8787ffff000000) 56) 0xffff00ff00),8,96)

def p117 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7e7e7 56) 0xe7e7e7e7e7e7e7) 56) 0xe7e7ff00ffff00) 56) 0xff00ff00ff),0,96)

def p118 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f3f3f 56) 0x3f3f3f3f3f3f3f) 56) 0x3f3f0000ff00ff) 56) 0xff00ffff00ff00),8,96)

def p119 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3b3b3b 56) 0x3b3b3b3b3b3b3b) 56) 0x3b3b0000ff00ff) 56) 0xff00000000ff00),8,96)

def p120 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2c2c2c 56) 0x2c2c2c2c2c2c2c) 56) 0x2c2c0000ff00ff) 56) 0xff00000000),32,98)

def p121 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xefefef 56) 0xefefefefefefef) 56) 0xefefff00ffffff) 56) 0xffff00ff00ff),0,96)

def p122 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xececec 56) 0xececececececec) 56) 0xececff00ffffff) 56) 0xffff00ff0000),16,98)

def p123 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8c8c8c 56) 0x8c8c8c8c8c8c8c) 56) 0x8c8cff000000ff) 56) 0xff00000000),32,98)

def p124 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbcbcbc 56) 0xbcbcbcbcbcbcbc) 56) 0xbcbcffffff00ff) 56) 0xff00ffff000000),24,98)

def p125 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c3c3c 56) 0x3c3c3c3c3c3c3c) 56) 0x3c3c0000ff00ff) 56) 0xff00ffff000000),24,98)

def p126 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcccccc 56) 0xcccccccccccccc) 56) 0xccccff000000ff) 56) 0xffff00ff0000),16,98)

def p127 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xacacac 56) 0xacacacacacacac) 56) 0xacacff00ff00ff) 56) 0xff00000000),32,98)

def p128 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x282828 56) 0x28282828282828) 56) 0x28280000ff00ff) 56) 0xff00000000),32,99)

def p129 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x484848 56) 0x48484848484848) 56) 0x4848ff00000000) 56) 0xff0000000000),40,99)

def p130 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x242424 56) 0x24242424242424) 56) 0x24240000ff00ff) 56) 0xff00000000),32,98)

def p131 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf3f3f3 56) 0xf3f3f3f3f3f3f3) 56) 0xf3f3ffffffff00) 56) 0xffff),0,96)

def p132 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x373737 56) 0x37373737373737) 56) 0x37370000ff0000) 56) 0xffff00ff00),8,96)

def p133 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc7c7c7 56) 0xc7c7c7c7c7c7c7) 56) 0xc7c7ffff000000) 56) 0xffffffffff),0,96)

def p134 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x373737 56) 0x37373737373737) 56) 0x37370000ffff00) 56) 0xffffffffff),0,96)

def p135 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3b3b3b 56) 0x3b3b3b3b3b3b3b) 56) 0x3b3b0000ffffff) 56) 0xffff000000ffff),0,96)

def p136 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x505050 56) 0x50505050505050) 56) 0x505000ff00ff00) 56) 0xffff),0,100)

def p137 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf1f1f1 56) 0xf1f1f1f1f1f1f1) 56) 0xf1f100ff00ff00) 56) 0xffff),0,96)

def p138 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe3e3e3 56) 0xe3e3e3e3e3e3e3) 56) 0xe3e3ff00ffff00) 56) 0xff),0,96)

def p139 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb3b3b3 56) 0xb3b3b3b3b3b3b3) 56) 0xb3b3ffffff0000) 56) 0xff00),8,96)

def p140 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe8e8e8 56) 0xe8e8e8e8e8e8e8) 56) 0xe8e8ff00ffffff) 56) 0xff0000000000),40,99)

def p141 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x525252 56) 0x52525252525252) 56) 0x5252ffffffff00) 56) 0xffff),0,97)

def p142 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x242424 56) 0x24242424242424) 56) 0x24240000ffff00) 56) 0xff00ff0000),16,98)

def p143 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x121212 56) 0x12121212121212) 56) 0x12120000ffff00) 56) 0xffff),0,97)

def p144 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c4c4c 56) 0x4c4c4c4c4c4c4c) 56) 0x4c4cff00000000) 56) 0xff0000ff0000),16,98)

def p145 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x505050 56) 0x50505050505050) 56) 0x505000ff00ff00) 56) 0xffff00ffff0000),16,100)

def p146 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5e5e5e 56) 0x5e5e5e5e5e5e5e) 56) 0x5e5effffffff00) 56) 0xffff00ffffffff),0,97)

def p147 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4e4e4e 56) 0x4e4e4e4e4e4e4e) 56) 0x4e4eff00000000) 56) 0xff0000ff00ff),0,97)

def p148 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c1c1c 56) 0x1c1c1c1c1c1c1c) 56) 0x1c1c0000ffff00) 56) 0xffff00ffff0000),16,98)

def p149 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2c2c2c 56) 0x2c2c2c2c2c2c2c) 56) 0x2c2c0000ffffff) 56) 0xffff00ff0000),16,98)

def p150 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x505050 56) 0x50505050505050) 56) 0x505000ff00ff00) 56) 0xffff0000000000),40,100)

def p151 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5a5a5a 56) 0x5a5a5a5a5a5a5a) 56) 0x5a5affffffff00) 56) 0xffff000000ffff),0,97)

def p152 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a4a4a 56) 0x4a4a4a4a4a4a4a) 56) 0x4a4aff00000000) 56) 0xff00000000ff),0,97)

def p153 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x484848 56) 0x48484848484848) 56) 0x4848ff00000000) 56) 0xff0000ff0000),16,99)

def p154 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x585858 56) 0x58585858585858) 56) 0x5858ffffffff00) 56) 0xffff0000000000),40,99)

def p155 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x181818 56) 0x18181818181818) 56) 0x18180000ffff00) 56) 0xffff0000000000),40,99)

def p156 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x505050 56) 0x50505050505050) 56) 0x505000ff00ff00) 56) 0xffff0000),16,100)

def p157 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x565656 56) 0x56565656565656) 56) 0x5656ffffffff00) 56) 0xffffffff),0,97)

def p158 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x464646 56) 0x46464646464646) 56) 0x4646ff00000000) 56) 0xff00ff),0,97)

def p159 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x444444 56) 0x44444444444444) 56) 0x4444ff00000000) 56) 0xff0000ff0000),16,98)

def p160 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x545454 56) 0x54545454545454) 56) 0x5454ffffffff00) 56) 0xffff0000),16,98)

def p161 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x141414 56) 0x14141414141414) 56) 0x14140000ffff00) 56) 0xffff0000),16,98)

def p162 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2b2b2b 56) 0x2b2b2b2b2b2b2b) 56) 0x2b2b0000ffffff) 56) 0xff00000000ff),0,96)

def p163 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbbbbbb 56) 0xbbbbbbbbbbbbbb) 56) 0xbbbbffffff00ff) 56) 0xff00000000ff00),8,96)

def p164 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x272727 56) 0x27272727272727) 56) 0x27270000ffff00) 56) 0xff00ff00ff),0,96)

def p165 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb7b7b7 56) 0xb7b7b7b7b7b7b7) 56) 0xb7b7ffffff0000) 56) 0xffff00ff00),8,96)

def p166 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c1c1c 56) 0x1c1c1c1c1c1c1c) 56) 0x1c1c0000ff0000) 56) 0xff0000ff000000),24,98)

def p167 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbfbfbf 56) 0xbfbfbfbfbfbfbf) 56) 0xbfbfffffff00ff) 56) 0xff00ffff00ff00),8,96)

def p168 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e1e1e 56) 0x1e1e1e1e1e1e1e) 56) 0x1e1e0000ff0000) 56) 0xff0000ff00ff00),8,97)

def p169 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c4c4c 56) 0x4c4c4c4c4c4c4c) 56) 0x4c4cffff000000) 56) 0xffff00ffff0000),16,98)

def p170 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8c8c8c 56) 0x8c8c8c8c8c8c8c) 56) 0x8c8cffff0000ff) 56) 0xff00ffff000000),24,98)

def p171 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1a1a 56) 0x1a1a1a1a1a1a1a) 56) 0x1a1a0000ff0000) 56) 0xff00000000ff00),8,97)

def p172 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x181818 56) 0x18181818181818) 56) 0x18180000ff0000) 56) 0xff0000ff000000),24,99)

def p173 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x484848 56) 0x48484848484848) 56) 0x4848ffff000000) 56) 0xffff0000000000),40,99)

def p174 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x161616 56) 0x16161616161616) 56) 0x16160000ff0000) 56) 0xff00ff00),8,97)

def p175 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x141414 56) 0x14141414141414) 56) 0x14140000ff0000) 56) 0xff0000ff000000),24,98)

def p176 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x444444 56) 0x44444444444444) 56) 0x4444ffff000000) 56) 0xffff0000),16,98)

def p177 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8b8b8b 56) 0x8b8b8b8b8b8b8b) 56) 0x8b8bffff0000ff) 56) 0xff00000000ff00),8,96)

def p178 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xeeeeee 56) 0xeeeeeeeeeeeeee) 56) 0xeeeeff00ffffff) 56) 0xffff00ff00ff),0,97)

def p179 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2a2a2a 56) 0x2a2a2a2a2a2a2a) 56) 0x2a2a0000ff00ff) 56) 0x0),56,97)

def p180 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c1c1c 56) 0x1c1c1c1c1c1c1c) 56) 0x1c1c0000ff0000) 56) 0xff000000000000),48,98)

def p181 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c4c4c 56) 0x4c4c4c4c4c4c4c) 56) 0x4c4cff00000000) 56) 0xff0000000000),40,98)

def p182 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2c2c2c 56) 0x2c2c2c2c2c2c2c) 56) 0x2c2c0000ff00ff) 56) 0x0),56,98)

def p183 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x262626 56) 0x26262626262626) 56) 0x26260000ff0000) 56) 0xff00000000),32,97)

def p184 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c1c1c 56) 0x1c1c1c1c1c1c1c) 56) 0x1c1c0000ff0000) 56) 0xff000000),24,98)

def p185 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c4c4c 56) 0x4c4c4c4c4c4c4c) 56) 0x4c4cff00000000) 56) 0xff0000),16,98)

def p186 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2c2c2c 56) 0x2c2c2c2c2c2c2c) 56) 0x2c2c0000ff0000) 56) 0xff00000000),32,98)

def p187 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7f7f7 56) 0xf7f7f7f7f7f7f7) 56) 0xf7f7ffffffff00) 56) 0xffffffffff),0,96)

def p188 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f3f3f 56) 0x3f3f3f3f3f3f3f) 56) 0x3f3f0000ff00ff) 56) 0xff0000ff00ff00),8,96)

def p189 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbfbfb 56) 0xfbfbfbfbfbfbfb) 56) 0xfbfbffffffffff) 56) 0xffff000000ffff),0,96)

def p190 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f3f3f 56) 0x3f3f3f3f3f3f3f) 56) 0x3f3f0000ff0000) 56) 0xff00ffff00ff00),8,96)

def p191 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c183 56) 0x60c183060c183) 56) 0x60c07ffe00000) 56) 0x1fff80fffc000),14,98)

def p192 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x122448 56) 0x91224489122448) 56) 0x91220000003fff) 56) 0x7f),0,97)

def p193 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf7efd 56) 0xfbf7efdfbf7efd) 56) 0xfbf7f80fe03fff) 56) 0x1fffff01fc07f),0,96)

def p194 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa14285 56) 0xa142850a14285) 56) 0xa14f80fe00000) 56) 0x1fffff01fc000),14,98)

def p195 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x72e5cb 56) 0x972e5cb972e5cb) 56) 0x972e07ffffffff) 56) 0xfffff80fffffff),0,97)

def p196 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x52a54a 56) 0x952a54a952a54a) 56) 0x952a00001fffff) 56) 0xfffff800003fff),0,97)

def p197 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf9f3e7 56) 0xcf9f3e7cf9f3e7) 56) 0xcf9fffffffff80) 56) 0x1ffffffffffff),0,96)

def p198 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb972e5 56) 0xcb972e5cb972e5) 56) 0xcb97f80fe03f80) 56) 0x1fffff01fc07f),0,96)

def p199 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcf9f3e 56) 0x7cf9f3e7cf9f3e) 56) 0x7cf9ffffffff80) 56) 0xfe03ffffffffff),0,96)

def p200 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x224489 56) 0x12244891224489) 56) 0x1224000fe0007f) 56) 0x1fc000),14,98)

def p201 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x42850a 56) 0x142850a142850a) 56) 0x142807ffe00000) 56) 0xfe03f80fffc000),14,99)

def p202 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x62c58b 56) 0x162c58b162c58b) 56) 0x162c07ffe0007f) 56) 0xfffff80fffc000),14,98)

def p203 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3264c9 56) 0x93264c993264c9) 56) 0x9326000fe03fff) 56) 0x1fc07f),0,97)

def p204 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3264c9 56) 0x93264c993264c9) 56) 0x9326000fe03fff) 56) 0x1fff8001fc07f),0,97)

def p205 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x122448 56) 0x91224489122448) 56) 0x91220000003fff) 56) 0x1fff80000007f),0,97)

def p206 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c78f1 56) 0xe3c78f1e3c78f1) 56) 0xe3c7f80000007f) 56) 0x7f0000000),28,96)

def p207 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7cf9f 56) 0x3e7cf9f3e7cf9f) 56) 0x3e7cffffe0007f) 56) 0xffffffffffc000),14,98)

def p208 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c3 56) 0x870e1c3870e1c3) 56) 0x870e07ffffff80) 56) 0x1fff80fffffff),0,97)

def p209 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c183 56) 0x60c183060c183) 56) 0x60c07f0000000) 56) 0x1fc000fe00000),21,98)

def p210 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa14285 56) 0xa142850a14285) 56) 0xa14f800000000) 56) 0x1fc07f0000000),28,98)

def p211 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x62c58b 56) 0x162c58b162c58b) 56) 0x162c07ffe00000) 56) 0xfffff80fffc000),14,98)

def p212 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x42850a 56) 0x142850a142850a) 56) 0x14280000000000) 56) 0xfe03f800000000),35,99)

def p213 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x72e5cb 56) 0x972e5cb972e5cb) 56) 0x972e07ffffff80) 56) 0xfffff80fffffff),0,97)

def p214 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x50a142 56) 0x850a142850a142) 56) 0x850a00001fff80) 56) 0x1fff800003fff),0,97)

def p215 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc99326 56) 0x4c993264c99326) 56) 0x4c99ffffffff80) 56) 0x3ffffffffff),0,96)

def p216 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa74e9d 56) 0x3a74e9d3a74e9d) 56) 0x3a74f80fe0007f) 56) 0x1fffff01fc000),14,98)

def p217 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e7cf9 56) 0xf3e7cf9f3e7cf9) 56) 0xf3e7f80fe03fff) 56) 0x7f01fc07f),0,96)

def p218 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x224489 56) 0x12244891224489) 56) 0x122407ffe0007f) 56) 0xfffc000),14,98)

def p219 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb76edd 56) 0xbb76eddbb76edd) 56) 0xbb76f80fe03fff) 56) 0x1fffff01fc07f),0,97)

def p220 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x264c99 56) 0x3264c993264c99) 56) 0x3264f80fe0007f) 56) 0x7f01fc000),14,98)

def p221 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc78f1e 56) 0x3c78f1e3c78f1e) 56) 0x3c78ffffe00000) 56) 0xfe03ffffffc000),14,99)

def p222 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb162c5 56) 0x8b162c58b162c5) 56) 0x8b16f80fe03f80) 56) 0x1fffff01fc07f),0,97)

def p223 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7efdf 56) 0xbf7efdfbf7efdf) 56) 0xbf7effffffffff) 56) 0xffffffffffffff),0,97)

def p224 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa74e9d 56) 0x3a74e9d3a74e9d) 56) 0x3a74f80fe0007f) 56) 0x3fff01fc000),14,98)

def p225 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc78f1e 56) 0x3c78f1e3c78f1e) 56) 0x3c78f800000000) 56) 0xfe03fff0000000),28,99)

def p226 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x42850a 56) 0x142850a142850a) 56) 0x142807ffffff80) 56) 0xfe03f80fffffff),0,99)

def p227 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x42850a 56) 0x142850a142850a) 56) 0x142800001fff80) 56) 0xfe03f800003fff),0,99)

def p228 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa74e9d 56) 0x3a74e9d3a74e9d) 56) 0x3a74ffffe0007f) 56) 0x1ffffffffc000),14,98)

def p229 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x224489 56) 0x12244891224489) 56) 0x1224000fe03fff) 56) 0x1fc07f),0,98)

def p230 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e7cf9 56) 0xf3e7cf9f3e7cf9) 56) 0xf3e7ffffffffff) 56) 0xfe0007ffffffff),0,96)

def p231 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x366cd9 56) 0xb366cd9b366cd9) 56) 0xb366f80fe03fff) 56) 0x7f01fc07f),0,97)

def p232 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x76eddb 56) 0xb76eddbb76eddb) 56) 0xb76effffffffff) 56) 0xffffffffffffff),0,97)

def p233 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c3 56) 0x870e1c3870e1c3) 56) 0x870e07f01fc000) 56) 0x1fc000fe03f80),7,97)

def p234 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c3 56) 0x870e1c3870e1c3) 56) 0x870effffffff80) 56) 0x1ffffffffffff),0,97)

def p235 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x244891 56) 0x22448912244891) 56) 0x2244f80000007f) 56) 0x7f0000000),28,98)

def p236 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x66cd9b 56) 0x366cd9b366cd9b) 56) 0x366cffffe0007f) 56) 0xffffffffffc000),14,98)

def p237 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe1c387 56) 0xe1c3870e1c387) 56) 0xe1cffffe00000) 56) 0x1ffffffffc000),14,98)

def p238 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe5cb97 56) 0x2e5cb972e5cb97) 56) 0x2e5cfff000007f) 56) 0xfffc07ffe00000),21,98)

def p239 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c3 56) 0x870e1c3870e1c3) 56) 0x870e07f01fff80) 56) 0x1fc000fe03fff),0,97)

def p240 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe1c387 56) 0xe1c3870e1c387) 56) 0xe1cfff0000000) 56) 0x1fc07ffe00000),21,98)

def p241 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa74e9d 56) 0x3a74e9d3a74e9d) 56) 0x3a74ffffe0007f) 56) 0xffffffffffc000),14,98)

def p242 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7cf9f 56) 0x3e7cf9f3e7cf9f) 56) 0x3e7cffffffffff) 56) 0xffffffffffffff),0,98)

def p243 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x264c99 56) 0x3264c993264c99) 56) 0x3264ffffe0007f) 56) 0xfe0007ffffc000),14,98)

def p244 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa54a95 56) 0x2a54a952a54a95) 56) 0x2a54f80000007f) 56) 0x1fc07f0000000),28,98)

def p245 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x264c99 56) 0x3264c993264c99) 56) 0x3264f80fe03fff) 56) 0x7f01fc07f),0,98)

def p246 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x62c58b 56) 0x162c58b162c58b) 56) 0x162c07ffffffff) 56) 0xfffff80fffffff),0,98)

def p247 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x72e5cb 56) 0x972e5cb972e5cb) 56) 0x972e07ffe03fff) 56) 0xfffff80fffc07f),0,97)

def p248 : Plan := some ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x72e5cb 56) 0x972e5cb972e5cb) 56) 0x972e07ffe0007f) 56) 0xfffff80fffc000),14,97)

def b0 : List Record := [(p0,[w0,w1,w2,w3,w4,w5,w6]),(p1,[w7,w1,w2,w3,w4,w5,w6]),(p0,[w0,w7,w8,w3,w4,w5,w6]),(p0,[w7,w1,w3,w9,w4,w5,w6]),(p0,[w0,w7,w1,w3,w10,w5,w6]),(p0,[w7,w1,w3,w4,w10,w5,w6]),(p2,[w0,w1,w11,w4,w5,w6]),(p3,[w0,w7,w1,w11,w4,w5,w6])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v0 : b0.all evalRecord = true := by decide +kernel

def b1 : List Record := [(p0,[w0,w1,w3,w11,w4,w5,w6]),(p4,[w0,w7,w1,w3,w12,w5,w6]),(p4,[w0,w1,w3,w4,w12,w5,w6]),(p1,[w0,w7,w1,w3,w4,w13,w6]),(p5,[w0,w7,w1,w3,w4,w5,w14]),(p6,[w0,w7,w1,w15,w4,w5,w6]),(p0,[w0,w7,w3,w15,w4,w5,w6]),(p7,[w0,w7,w1,w3,w16,w5,w6])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v1 : b1.all evalRecord = true := by decide +kernel

def b2 : List Record := [(p8,[w0,w7,w1,w3,w4,w17,w6]),(p8,[w0,w7,w3,w4,w5,w17,w6]),(p9,[w0,w7,w1,w3,w4,w5,w18]),(p9,[w0,w7,w3,w4,w5,w6,w18]),(p0,[w0,w7,w1,w4,w19,w5,w6]),(p10,[w0,w7,w1,w3,w4,w20,w6]),(p10,[w0,w7,w1,w4,w5,w20,w6]),(p11,[w0,w7,w1,w3,w4,w5,w21])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v2 : b2.all evalRecord = true := by decide +kernel

def b3 : List Record := [(p11,[w0,w7,w1,w4,w5,w6,w21]),(p12,[w0,w7,w1,w3,w4,w22]),(p0,[w0,w7,w1,w3,w4,w5,w22]),(p0,[w0,w7,w1,w3,w4,w6,w22]),(p0,[w7,w1,w3,w4,w5,w6,w23]),(p0,[w0,w1,w3,w4,w5,w6,w24]),(p0,[w0,w7,w3,w4,w5,w6,w25]),(p0,[w0,w7,w1,w4,w5,w6,w26])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v3 : b3.all evalRecord = true := by decide +kernel

def b4 : List Record := [(p0,[w0,w7,w1,w3,w5,w6,w27]),(p0,[w0,w7,w1,w3,w4,w6,w28]),(p0,[w0,w7,w1,w3,w4,w5,w29]),(p13,[w0,w1,w2,w3,w4,w30]),(p12,[w7,w1,w2,w3,w4,w30]),(p14,[w0,w7,w1,w2,w3,w4,w30]),(p14,[w31,w0,w7,w1,w3,w4,w30]),(p14,[w0,w7,w1,w8,w3,w4,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v4 : b4.all evalRecord = true := by decide +kernel

def b5 : List Record := [(p14,[w32,w0,w7,w1,w3,w4,w30]),(none,[w7,w1,w9,w4,w30]),(none,[w0,w7,w1,w9,w4,w30]),(p12,[w7,w1,w3,w9,w4,w30]),(p15,[w0,w7,w1,w3,w9,w4,w30]),(p16,[w0,w7,w1,w3,w10,w30]),(p12,[w7,w1,w3,w4,w10,w30]),(p15,[w0,w7,w1,w3,w4,w10,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v5 : b5.all evalRecord = true := by decide +kernel

def b6 : List Record := [(p14,[w33,w0,w7,w1,w3,w4,w30]),(p12,[w7,w1,w3,w4,w30,w34]),(p14,[w0,w7,w1,w3,w4,w30,w34]),(p14,[w0,w35,w7,w1,w3,w4,w30]),(p14,[w0,w7,w1,w36,w3,w4,w30]),(p14,[w37,w0,w7,w1,w3,w4,w30]),(none,[w0,w1,w11,w4,w30]),(none,[w0,w7,w1,w11,w4,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v6 : b6.all evalRecord = true := by decide +kernel

def b7 : List Record := [(p12,[w0,w1,w3,w11,w4,w30]),(p17,[w0,w7,w1,w3,w11,w4,w30]),(p18,[w0,w7,w1,w3,w12,w30]),(p12,[w0,w1,w3,w4,w12,w30]),(p17,[w0,w7,w1,w3,w4,w12,w30]),(p14,[w38,w0,w7,w1,w3,w4,w30]),(p12,[w0,w7,w1,w3,w4,w39]),(p14,[w0,w7,w1,w3,w4,w30,w39])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v7 : b7.all evalRecord = true := by decide +kernel

def b8 : List Record := [(p16,[w0,w7,w1,w15,w4,w30]),(p12,[w0,w7,w3,w15,w4,w30]),(none,[w0,w7,w1,w3,w15,w4,w30]),(p14,[w40,w0,w7,w1,w3,w4,w30]),(p13,[w0,w7,w3,w16,w30]),(none,[w0,w7,w1,w3,w16,w30]),(p12,[w0,w7,w3,w4,w16,w30]),(none,[w0,w7,w1,w3,w4,w16,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v8 : b8.all evalRecord = true := by decide +kernel

def b9 : List Record := [(p12,[w0,w7,w1,w3,w4,w41]),(p19,[w0,w7,w3,w4,w30,w41]),(p14,[w0,w7,w1,w3,w4,w30,w41]),(p17,[w0,w7,w1,w42,w3,w4,w30]),(p17,[w0,w7,w1,w3,w4,w19,w30]),(p12,[w0,w7,w1,w3,w4,w43]),(p20,[w0,w7,w1,w4,w30,w43]),(p17,[w0,w7,w1,w3,w4,w30,w43])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v9 : b9.all evalRecord = true := by decide +kernel

def b10 : List Record := [(p14,[w0,w7,w1,w3,w44,w4,w30]),(p21,[w0,w7,w1,w3,w30,w45]),(p17,[w0,w7,w1,w3,w4,w30,w45]),(p22,[w7,w1,w3,w4,w30,w23]),(p14,[w0,w7,w1,w3,w4,w30,w23]),(p22,[w0,w1,w3,w4,w30,w24]),(p14,[w0,w7,w1,w3,w4,w30,w24]),(p23,[w0,w7,w3,w4,w30,w25])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v10 : b10.all evalRecord = true := by decide +kernel

def b11 : List Record := [(p14,[w0,w7,w1,w3,w4,w30,w25]),(p12,[w0,w7,w1,w4,w30,w26]),(p17,[w0,w7,w1,w3,w4,w30,w26]),(p12,[w0,w7,w1,w3,w30,w27]),(p17,[w0,w7,w1,w3,w4,w30,w27]),(p13,[w0,w7,w1,w3,w4,w46]),(p14,[w0,w7,w1,w3,w4,w46,w30]),(p11,[w0,w1,w2,w3,w4,w5,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v11 : b11.all evalRecord = true := by decide +kernel

def b12 : List Record := [(p11,[w7,w1,w2,w3,w4,w5,w30]),(p24,[w7,w1,w9,w4,w5,w30]),(p11,[w0,w7,w1,w9,w4,w5,w30]),(p9,[w7,w1,w3,w9,w4,w5,w30]),(p11,[w0,w7,w1,w3,w10,w5,w30]),(p9,[w7,w1,w3,w4,w10,w5,w30]),(p14,[w47,w0,w7,w1,w3,w4,w30]),(p11,[w0,w7,w1,w3,w4,w48,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v12 : b12.all evalRecord = true := by decide +kernel

def b13 : List Record := [(p11,[w7,w1,w3,w4,w5,w30,w34]),(p24,[w0,w1,w11,w4,w5,w30]),(p11,[w0,w7,w1,w11,w4,w5,w30]),(p9,[w0,w1,w3,w11,w4,w5,w30]),(p11,[w0,w7,w1,w3,w12,w5,w30]),(p9,[w0,w1,w3,w4,w12,w5,w30]),(p14,[w49,w0,w7,w1,w3,w4,w30]),(p11,[w0,w7,w1,w3,w4,w13,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v13 : b13.all evalRecord = true := by decide +kernel

def b14 : List Record := [(p11,[w0,w7,w1,w3,w4,w5,w39]),(p11,[w0,w7,w1,w15,w4,w5,w30]),(p9,[w0,w7,w3,w15,w4,w5,w30]),(p25,[w0,w7,w3,w16,w5,w30]),(p11,[w0,w7,w1,w3,w16,w5,w30]),(p9,[w0,w7,w3,w4,w16,w5,w30]),(p11,[w0,w7,w1,w3,w4,w17,w30]),(p11,[w0,w7,w3,w4,w5,w17,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v14 : b14.all evalRecord = true := by decide +kernel

def b15 : List Record := [(p11,[w0,w7,w1,w3,w4,w5,w41]),(p11,[w0,w7,w3,w4,w5,w30,w41]),(p10,[w0,w7,w1,w3,w4,w20,w30]),(p10,[w0,w7,w1,w4,w5,w20,w30]),(p9,[w0,w7,w1,w3,w4,w5,w43]),(p11,[w0,w7,w1,w4,w5,w30,w43]),(p17,[w50,w0,w7,w1,w3,w4,w30]),(p9,[w0,w7,w1,w3,w4,w51,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v15 : b15.all evalRecord = true := by decide +kernel

def b16 : List Record := [(p11,[w0,w7,w1,w3,w5,w30,w45]),(p11,[w0,w7,w1,w3,w4,w5,w52]),(p11,[w0,w7,w1,w3,w4,w30,w52]),(p11,[w7,w1,w3,w4,w5,w30,w23]),(p11,[w0,w1,w3,w4,w5,w30,w24]),(p11,[w0,w7,w3,w4,w5,w30,w25]),(p11,[w0,w7,w1,w4,w5,w30,w26]),(p11,[w0,w7,w1,w3,w5,w30,w27])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v16 : b16.all evalRecord = true := by decide +kernel

def b17 : List Record := [(p11,[w0,w7,w1,w3,w4,w30,w28]),(p11,[w0,w7,w1,w3,w4,w5,w46]),(p10,[w0,w1,w2,w3,w4,w6,w30]),(p10,[w7,w1,w2,w3,w4,w6,w30]),(p26,[w7,w1,w9,w4,w6,w30]),(p10,[w0,w7,w1,w9,w4,w6,w30]),(p8,[w7,w1,w3,w9,w4,w6,w30]),(p10,[w0,w7,w1,w3,w10,w6,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v17 : b17.all evalRecord = true := by decide +kernel

def b18 : List Record := [(p8,[w7,w1,w3,w4,w10,w6,w30]),(p14,[w53,w0,w7,w1,w3,w4,w30]),(p10,[w0,w7,w1,w3,w4,w54,w30]),(p10,[w7,w1,w3,w4,w6,w30,w34]),(p26,[w0,w1,w11,w4,w6,w30]),(p10,[w0,w7,w1,w11,w4,w6,w30]),(p8,[w0,w1,w3,w11,w4,w6,w30]),(p10,[w0,w7,w1,w3,w12,w6,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v18 : b18.all evalRecord = true := by decide +kernel

def b19 : List Record := [(p8,[w0,w1,w3,w4,w12,w6,w30]),(p14,[w55,w0,w7,w1,w3,w4,w30]),(p10,[w0,w7,w1,w3,w4,w14,w30]),(p10,[w0,w7,w1,w3,w4,w6,w39]),(p10,[w0,w7,w1,w15,w4,w6,w30]),(p8,[w0,w7,w3,w15,w4,w6,w30]),(p27,[w0,w7,w3,w16,w6,w30]),(p10,[w0,w7,w1,w3,w16,w6,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v19 : b19.all evalRecord = true := by decide +kernel

def b20 : List Record := [(p8,[w0,w7,w3,w4,w16,w6,w30]),(p10,[w0,w7,w1,w3,w4,w18,w30]),(p10,[w0,w7,w3,w4,w6,w18,w30]),(p10,[w0,w7,w1,w3,w4,w6,w41]),(p10,[w0,w7,w3,w4,w6,w30,w41]),(p11,[w0,w7,w1,w3,w4,w21,w30]),(p10,[w0,w7,w1,w4,w6,w21,w30]),(p8,[w0,w7,w1,w3,w4,w6,w43])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v20 : b20.all evalRecord = true := by decide +kernel

def b21 : List Record := [(p10,[w0,w7,w1,w4,w6,w30,w43]),(p17,[w56,w0,w7,w1,w3,w4,w30]),(p8,[w0,w7,w1,w3,w4,w57,w30]),(p10,[w0,w7,w1,w3,w6,w30,w45]),(p10,[w0,w7,w1,w3,w4,w6,w58]),(p10,[w0,w7,w1,w3,w4,w30,w58]),(p10,[w7,w1,w3,w4,w6,w30,w23]),(p10,[w0,w1,w3,w4,w6,w30,w24])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v21 : b21.all evalRecord = true := by decide +kernel

def b22 : List Record := [(p10,[w0,w7,w3,w4,w6,w30,w25]),(p10,[w0,w7,w1,w4,w6,w30,w26]),(p10,[w0,w7,w1,w3,w6,w30,w27]),(p10,[w0,w7,w1,w3,w4,w30,w29]),(p10,[w0,w7,w1,w3,w4,w6,w46]),(p10,[w0,w1,w2,w4,w5,w6,w30]),(p10,[w7,w1,w2,w4,w5,w6,w30]),(p28,[w0,w7,w1,w10,w5,w6,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v22 : b22.all evalRecord = true := by decide +kernel

def b23 : List Record := [(p28,[w7,w1,w4,w10,w5,w6,w30]),(p10,[w0,w7,w1,w4,w48,w6,w30]),(p10,[w0,w7,w1,w4,w5,w54,w30]),(p10,[w7,w1,w4,w5,w6,w30,w34]),(p29,[w0,w7,w1,w12,w5,w6,w30]),(p29,[w0,w1,w4,w12,w5,w6,w30]),(p10,[w0,w7,w1,w4,w13,w6,w30]),(p10,[w0,w7,w1,w4,w5,w14,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v23 : b23.all evalRecord = true := by decide +kernel

def b24 : List Record := [(p10,[w0,w7,w1,w4,w5,w6,w39]),(p10,[w0,w7,w1,w16,w5,w6,w30]),(p10,[w0,w7,w1,w4,w17,w6,w30]),(p11,[w0,w7,w4,w5,w17,w6,w30]),(p10,[w0,w7,w1,w4,w5,w18,w30]),(p10,[w0,w7,w4,w5,w6,w18,w30]),(p10,[w0,w7,w1,w4,w5,w6,w41]),(p10,[w0,w7,w4,w5,w6,w30,w41])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v24 : b24.all evalRecord = true := by decide +kernel

def b25 : List Record := [(p6,[w0,w7,w1,w5,w6,w45]),(p30,[w0,w7,w1,w4,w5,w6,w45]),(p10,[w0,w7,w1,w5,w6,w30,w45]),(p16,[w0,w7,w1,w4,w22,w30]),(p11,[w0,w7,w1,w4,w5,w22,w30]),(p10,[w0,w7,w1,w4,w6,w22,w30]),(p11,[w0,w7,w1,w4,w5,w6,w52]),(p10,[w0,w7,w1,w4,w6,w30,w52])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v25 : b25.all evalRecord = true := by decide +kernel

def b26 : List Record := [(p10,[w0,w7,w1,w4,w5,w6,w58]),(p10,[w0,w7,w1,w4,w5,w30,w58]),(p10,[w7,w1,w4,w5,w6,w30,w23]),(p10,[w0,w1,w4,w5,w6,w30,w24]),(p10,[w0,w7,w4,w5,w6,w30,w25]),(p10,[w0,w7,w1,w5,w6,w30,w27]),(p10,[w0,w7,w1,w4,w6,w30,w28]),(p10,[w0,w7,w1,w4,w5,w30,w29])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v26 : b26.all evalRecord = true := by decide +kernel

def b27 : List Record := [(p10,[w0,w7,w1,w4,w5,w6,w46]),(p31,[w0,w2,w3,w4,w5,w6,w30]),(p8,[w7,w2,w3,w4,w5,w6,w30]),(p8,[w7,w3,w9,w4,w5,w6,w30]),(p28,[w0,w7,w3,w10,w5,w6,w30]),(p28,[w7,w3,w4,w10,w5,w6,w30]),(p1,[w7,w3,w4,w5,w6,w34]),(p31,[w0,w7,w3,w4,w5,w6,w34])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v27 : b27.all evalRecord = true := by decide +kernel

def b28 : List Record := [(p8,[w7,w3,w4,w5,w6,w30,w34]),(p8,[w0,w3,w11,w4,w5,w6,w30]),(p29,[w0,w7,w3,w12,w5,w6,w30]),(p29,[w0,w3,w4,w12,w5,w6,w30]),(p10,[w0,w7,w3,w4,w20,w6,w30]),(p10,[w0,w7,w4,w5,w20,w6,w30]),(p11,[w0,w7,w3,w4,w5,w21,w30]),(p11,[w0,w7,w4,w5,w6,w21,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v28 : b28.all evalRecord = true := by decide +kernel

def b29 : List Record := [(p8,[w0,w7,w3,w4,w5,w6,w43]),(p8,[w0,w7,w4,w5,w6,w30,w43]),(p8,[w0,w7,w3,w4,w51,w6,w30]),(p8,[w0,w7,w3,w4,w5,w57,w30]),(p8,[w0,w7,w3,w5,w6,w30,w45]),(p16,[w0,w7,w3,w4,w22,w30]),(p9,[w0,w7,w3,w4,w5,w22,w30]),(p8,[w0,w7,w3,w4,w6,w22,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v29 : b29.all evalRecord = true := by decide +kernel

def b30 : List Record := [(p9,[w0,w7,w3,w4,w5,w6,w52]),(p8,[w0,w7,w3,w4,w6,w30,w52]),(p8,[w0,w7,w3,w4,w5,w6,w58]),(p8,[w0,w7,w3,w4,w5,w30,w58]),(p8,[w7,w3,w4,w5,w6,w30,w23]),(p8,[w0,w3,w4,w5,w6,w30,w24]),(p8,[w0,w7,w4,w5,w6,w30,w26]),(p8,[w0,w7,w3,w5,w6,w30,w27])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v30 : b30.all evalRecord = true := by decide +kernel

def b31 : List Record := [(p8,[w0,w7,w3,w4,w6,w30,w28]),(p8,[w0,w7,w3,w4,w5,w30,w29]),(p8,[w0,w7,w3,w4,w5,w6,w46]),(p32,[w7,w1,w9,w4,w5,w6,w30]),(p1,[w7,w1,w3,w4,w5,w6,w34]),(none,[w0,w1,w11,w4,w5,w6,w30]),(p6,[w0,w7,w3,w16,w5,w6,w30]),(p27,[w0,w7,w1,w3,w5,w6,w45])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v31 : b31.all evalRecord = true := by decide +kernel

def b32 : List Record := [(none,[w0,w7,w1,w3,w4,w22,w30]),(p4,[w0,w1,w2,w3,w5,w6,w59]),(p33,[w7,w1,w2,w3,w5,w6,w59]),(p4,[w0,w7,w8,w3,w5,w6,w59]),(p4,[w7,w1,w3,w5,w48,w6,w59]),(p4,[w7,w1,w3,w5,w6,w54,w59]),(p4,[w0,w7,w1,w3,w5,w6,w60]),(p4,[w7,w1,w3,w5,w6,w59,w60])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v32 : b32.all evalRecord = true := by decide +kernel

def b33 : List Record := [(p33,[w0,w7,w1,w11,w5,w6,w59]),(p2,[w0,w1,w3,w13,w6,w59]),(p3,[w0,w7,w1,w3,w13,w6,w59]),(p4,[w0,w1,w3,w5,w13,w6,w59]),(p34,[w0,w1,w3,w5,w14,w59]),(p3,[w0,w7,w1,w3,w5,w14,w59]),(p4,[w0,w1,w3,w5,w6,w14,w59]),(p0,[w0,w7,w1,w3,w5,w6,w61])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v33 : b33.all evalRecord = true := by decide +kernel

def b34 : List Record := [(p4,[w0,w1,w3,w5,w6,w59,w61]),(p28,[w0,w7,w1,w15,w5,w6,w59]),(p28,[w0,w7,w3,w15,w5,w6,w59]),(p7,[w0,w7,w1,w3,w17,w6,w59]),(p4,[w0,w7,w3,w5,w17,w6,w59]),(p35,[w0,w7,w1,w3,w5,w18,w59]),(p4,[w0,w7,w3,w5,w6,w18,w59]),(p6,[w0,w7,w1,w3,w5,w6,w62])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v34 : b34.all evalRecord = true := by decide +kernel

def b35 : List Record := [(p4,[w0,w7,w1,w3,w20,w6,w59]),(p4,[w0,w7,w1,w5,w20,w6,w59]),(p4,[w0,w7,w1,w3,w5,w21,w59]),(p4,[w0,w7,w1,w5,w6,w21,w59]),(p33,[w0,w7,w1,w3,w22,w59]),(p4,[w0,w7,w1,w3,w5,w22,w59]),(p4,[w0,w7,w1,w3,w6,w22,w59]),(p4,[w0,w7,w1,w3,w6,w59,w63])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v35 : b35.all evalRecord = true := by decide +kernel

def b36 : List Record := [(p4,[w0,w7,w1,w3,w5,w59,w64]),(p4,[w7,w1,w3,w5,w6,w59,w23]),(p4,[w0,w1,w3,w5,w6,w59,w24]),(p4,[w0,w7,w3,w5,w6,w59,w25]),(p4,[w0,w7,w1,w5,w6,w59,w26]),(p4,[w0,w7,w1,w3,w6,w28,w59]),(p4,[w0,w7,w1,w3,w5,w29,w59]),(p4,[w0,w7,w1,w3,w65,w5,w6])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v36 : b36.all evalRecord = true := by decide +kernel

def b37 : List Record := [(p27,[w8,w3,w4,w5,w6,w59]),(p4,[w0,w8,w3,w4,w5,w6,w59]),(none,[w1,w8,w3,w4,w5,w6,w59]),(p4,[w1,w3,w9,w4,w5,w6,w59]),(p4,[w0,w1,w3,w10,w5,w6,w59]),(p0,[w1,w3,w4,w10,w5,w6,w59]),(p4,[w1,w3,w4,w5,w48,w6,w59]),(p4,[w1,w3,w4,w5,w6,w54,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v37 : b37.all evalRecord = true := by decide +kernel

def b38 : List Record := [(p4,[w0,w1,w3,w4,w5,w6,w60]),(p4,[w1,w3,w4,w5,w6,w59,w60]),(p29,[w0,w1,w15,w4,w5,w6,w59]),(p29,[w0,w3,w15,w4,w5,w6,w59]),(p31,[w0,w1,w3,w4,w17,w6,w59]),(p4,[w0,w3,w4,w5,w17,w6,w59]),(p36,[w0,w1,w3,w4,w5,w18,w59]),(p4,[w0,w3,w4,w5,w6,w18,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v38 : b38.all evalRecord = true := by decide +kernel

def b39 : List Record := [(p0,[w0,w1,w4,w19,w5,w6,w59]),(p4,[w0,w1,w3,w4,w20,w6,w59]),(p4,[w0,w1,w4,w5,w20,w6,w59]),(p4,[w0,w1,w3,w4,w5,w21,w59]),(p4,[w0,w1,w4,w5,w6,w21,w59]),(p4,[w0,w1,w3,w4,w5,w6,w66]),(p4,[w0,w1,w3,w5,w51,w6,w59]),(p4,[w0,w1,w3,w5,w6,w57,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v39 : b39.all evalRecord = true := by decide +kernel

def b40 : List Record := [(p0,[w0,w1,w3,w4,w5,w6,w67]),(p4,[w0,w1,w3,w5,w6,w59,w67]),(p21,[w0,w1,w3,w4,w22,w59]),(p4,[w0,w1,w3,w4,w5,w22,w59]),(p4,[w0,w1,w3,w4,w6,w22,w59]),(p4,[w0,w1,w3,w4,w6,w59,w63]),(p4,[w0,w1,w3,w4,w5,w59,w64]),(p4,[w1,w3,w4,w5,w6,w59,w23])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v40 : b40.all evalRecord = true := by decide +kernel

def b41 : List Record := [(p4,[w0,w3,w4,w5,w6,w59,w25]),(p4,[w0,w1,w4,w5,w6,w59,w26]),(p4,[w0,w1,w3,w5,w6,w59,w27]),(p4,[w0,w1,w3,w4,w6,w28,w59]),(p4,[w0,w1,w3,w4,w5,w29,w59]),(p4,[w0,w1,w3,w4,w65,w5,w6]),(p33,[w1,w36,w3,w4,w5,w6,w59]),(p26,[w1,w11,w4,w5,w6,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v41 : b41.all evalRecord = true := by decide +kernel

def b42 : List Record := [(p3,[w7,w1,w11,w4,w5,w6,w59]),(p1,[w1,w3,w11,w4,w5,w6,w59]),(p4,[w7,w1,w3,w12,w5,w6,w59]),(p4,[w1,w3,w4,w12,w5,w6,w59]),(p37,[w1,w3,w4,w13,w6,w59]),(p3,[w7,w1,w3,w4,w13,w6,w59]),(p33,[w1,w3,w4,w5,w13,w6,w59]),(p38,[w1,w3,w4,w5,w14,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v42 : b42.all evalRecord = true := by decide +kernel

def b43 : List Record := [(p3,[w7,w1,w3,w4,w5,w14,w59]),(p33,[w1,w3,w4,w5,w6,w14,w59]),(p0,[w7,w1,w3,w4,w5,w6,w61]),(p0,[w1,w3,w4,w5,w6,w59,w61]),(p28,[w7,w1,w15,w4,w5,w6,w59]),(p28,[w7,w3,w15,w4,w5,w6,w59]),(p8,[w7,w1,w3,w4,w17,w6,w59]),(p8,[w7,w3,w4,w5,w17,w6,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v43 : b43.all evalRecord = true := by decide +kernel

def b44 : List Record := [(p9,[w7,w1,w3,w4,w5,w18,w59]),(p9,[w7,w3,w4,w5,w6,w18,w59]),(p1,[w7,w1,w4,w19,w5,w6,w59]),(p39,[w7,w1,w3,w4,w20,w6,w59]),(p39,[w7,w1,w4,w5,w20,w6,w59]),(p40,[w7,w1,w3,w4,w5,w21,w59]),(p40,[w7,w1,w4,w5,w6,w21,w59]),(p1,[w7,w1,w3,w4,w5,w6,w66])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v44 : b44.all evalRecord = true := by decide +kernel

def b45 : List Record := [(p33,[w7,w1,w3,w5,w51,w6,w59]),(p33,[w7,w1,w3,w5,w6,w57,w59]),(p41,[w7,w1,w3,w4,w5,w6,w67]),(p41,[w7,w1,w3,w5,w6,w59,w67]),(p42,[w7,w1,w3,w4,w22,w59]),(p33,[w7,w1,w3,w4,w5,w22,w59]),(p33,[w7,w1,w3,w4,w6,w22,w59]),(p33,[w7,w1,w3,w4,w6,w59,w63])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v45 : b45.all evalRecord = true := by decide +kernel

def b46 : List Record := [(p33,[w7,w1,w3,w4,w5,w59,w64]),(p33,[w1,w3,w4,w5,w6,w59,w24]),(p33,[w7,w3,w4,w5,w6,w59,w25]),(p33,[w7,w1,w4,w5,w6,w59,w26]),(p43,[w7,w1,w3,w5,w6,w59,w27]),(p1,[w7,w1,w3,w4,w6,w28,w59]),(p5,[w7,w1,w3,w4,w5,w29,w59]),(p44,[w7,w1,w3,w4,w65,w5,w6])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v46 : b46.all evalRecord = true := by decide +kernel

def b47 : List Record := [(p27,[w7,w8,w3,w4,w5,w6,w59]),(none,[w7,w1,w8,w3,w4,w5,w6,w59]),(p45,[w0,w35,w1,w3,w4,w5,w6,w59]),(p7,[w0,w1,w36,w3,w4,w5,w6,w59]),(none,[w0,w1,w11,w4,w5,w6,w59]),(none,[w0,w1,w3,w4,w13,w6,w59]),(none,[w0,w1,w3,w4,w5,w14,w59]),(p4,[w0,w7,w1,w3,w16,w5,w6,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v47 : b47.all evalRecord = true := by decide +kernel

def b48 : List Record := [(p0,[w0,w7,w1,w3,w4,w5,w6,w62]),(p6,[w0,w7,w1,w19,w5,w6,w59]),(none,[w0,w7,w1,w3,w4,w22,w59]),(p7,[w0,w7,w1,w3,w4,w6,w63]),(p35,[w0,w7,w1,w3,w4,w5,w64]),(p41,[w0,w7,w1,w3,w4,w5,w6,w59,w25]),(p18,[w0,w1,w2,w3,w30,w59]),(p16,[w7,w1,w2,w3,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v48 : b48.all evalRecord = true := by decide +kernel

def b49 : List Record := [(p14,[w0,w7,w1,w2,w3,w30,w59]),(p14,[w31,w0,w7,w1,w3,w30,w59]),(p14,[w0,w7,w1,w8,w3,w30,w59]),(p14,[w32,w0,w7,w1,w3,w30,w59]),(p18,[w0,w7,w1,w9,w30,w59]),(p46,[w0,w7,w1,w3,w9,w30,w59]),(p14,[w33,w0,w7,w1,w3,w30,w59]),(p16,[w7,w1,w3,w30,w34,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v49 : b49.all evalRecord = true := by decide +kernel

def b50 : List Record := [(p14,[w0,w7,w1,w3,w30,w34,w59]),(p18,[w0,w7,w1,w3,w30,w60]),(p16,[w7,w1,w3,w30,w59,w60]),(p47,[w0,w7,w1,w3,w30,w59,w60]),(p14,[w0,w35,w7,w1,w3,w30,w59]),(p14,[w0,w7,w1,w36,w3,w30,w59]),(p14,[w37,w0,w7,w1,w3,w30,w59]),(p16,[w0,w7,w1,w11,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v50 : b50.all evalRecord = true := by decide +kernel

def b51 : List Record := [(p48,[w0,w7,w1,w3,w11,w30,w59]),(p14,[w38,w0,w7,w1,w3,w30,w59]),(p16,[w0,w7,w1,w3,w39,w59]),(p14,[w0,w7,w1,w3,w30,w39,w59]),(p16,[w0,w7,w1,w3,w30,w61]),(p21,[w0,w1,w3,w30,w59,w61]),(p49,[w0,w7,w1,w3,w30,w59,w61]),(p49,[w0,w7,w1,w15,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v51 : b51.all evalRecord = true := by decide +kernel

def b52 : List Record := [(p21,[w0,w7,w3,w15,w30,w59]),(none,[w0,w7,w1,w3,w15,w30,w59]),(p50,[w0,w7,w1,w3,w41,w59]),(p16,[w0,w7,w3,w30,w41,w59]),(p14,[w0,w7,w1,w3,w30,w41,w59]),(p14,[w68,w0,w7,w1,w3,w30,w59]),(p16,[w0,w7,w1,w3,w30,w62]),(none,[w0,w7,w1,w3,w30,w59,w62])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v52 : b52.all evalRecord = true := by decide +kernel

def b53 : List Record := [(p21,[w0,w7,w1,w3,w43,w59]),(p16,[w0,w7,w1,w30,w43,w59]),(p48,[w0,w7,w1,w3,w30,w43,w59]),(p48,[w69,w0,w7,w1,w3,w30,w59]),(p50,[w0,w7,w1,w3,w30,w59,w66]),(p14,[w0,w7,w1,w3,w70,w30,w59]),(p42,[w0,w7,w1,w3,w71]),(p16,[w0,w7,w1,w3,w30,w71])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v53 : b53.all evalRecord = true := by decide +kernel

def b54 : List Record := [(p51,[w0,w7,w1,w3,w59,w71]),(p49,[w0,w7,w1,w3,w30,w59,w71]),(p18,[w7,w1,w3,w30,w59,w23]),(p14,[w0,w7,w1,w3,w30,w59,w23]),(p16,[w0,w1,w3,w30,w59,w24]),(p14,[w0,w7,w1,w3,w30,w59,w24]),(p16,[w0,w7,w3,w30,w59,w25]),(p14,[w0,w7,w1,w3,w30,w59,w25])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v54 : b54.all evalRecord = true := by decide +kernel

def b55 : List Record := [(p21,[w0,w7,w1,w30,w59,w26]),(p48,[w0,w7,w1,w3,w30,w59,w26]),(p16,[w0,w7,w1,w3,w46,w59]),(p14,[w0,w7,w1,w3,w46,w30,w59]),(p16,[w0,w7,w1,w3,w65,w30]),(p49,[w0,w7,w1,w3,w65,w30,w59]),(p15,[w31,w0,w1,w3,w4,w30,w59]),(p13,[w1,w8,w3,w4,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v55 : b55.all evalRecord = true := by decide +kernel

def b56 : List Record := [(p52,[w0,w1,w8,w3,w4,w30,w59]),(p15,[w32,w0,w1,w3,w4,w30,w59]),(p53,[w1,w9,w4,w30,w59]),(p18,[w0,w1,w9,w4,w30,w59]),(p21,[w1,w3,w9,w4,w30,w59]),(p15,[w0,w1,w3,w9,w4,w30,w59]),(p18,[w0,w1,w3,w10,w30,w59]),(none,[w1,w3,w4,w10,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v56 : b56.all evalRecord = true := by decide +kernel

def b57 : List Record := [(p15,[w0,w1,w3,w4,w10,w30,w59]),(p53,[w33,w1,w3,w4,w30,w59]),(p15,[w33,w0,w1,w3,w4,w30,w59]),(p15,[w0,w1,w3,w4,w30,w34,w59]),(p22,[w0,w1,w3,w4,w30,w60]),(p13,[w1,w3,w4,w30,w59,w60]),(p47,[w0,w1,w3,w4,w30,w59,w60]),(none,[w0,w1,w15,w4,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v57 : b57.all evalRecord = true := by decide +kernel

def b58 : List Record := [(p21,[w0,w3,w15,w4,w30,w59]),(p21,[w0,w1,w3,w15,w4,w30,w59]),(p15,[w40,w0,w1,w3,w4,w30,w59]),(p18,[w0,w3,w4,w16,w30,w59]),(none,[w0,w1,w3,w4,w16,w30,w59]),(none,[w0,w1,w3,w4,w41,w59]),(p19,[w0,w3,w4,w30,w41,w59]),(p52,[w0,w1,w3,w4,w30,w41,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v58 : b58.all evalRecord = true := by decide +kernel

def b59 : List Record := [(p52,[w68,w0,w1,w3,w4,w30,w59]),(none,[w0,w1,w3,w4,w30,w59,w62]),(p15,[w0,w1,w42,w3,w4,w30,w59]),(p15,[w0,w1,w3,w4,w19,w30,w59]),(p21,[w0,w1,w3,w4,w43,w59]),(p18,[w0,w1,w4,w30,w43,w59]),(p15,[w0,w1,w3,w4,w30,w43,w59]),(p15,[w69,w0,w1,w3,w4,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v59 : b59.all evalRecord = true := by decide +kernel

def b60 : List Record := [(p21,[w0,w1,w3,w4,w30,w66]),(p50,[w0,w1,w3,w4,w30,w59,w66]),(p15,[w0,w1,w3,w44,w4,w30,w59]),(p15,[w0,w1,w3,w4,w30,w45,w59]),(p52,[w0,w1,w3,w4,w30,w67]),(none,[w0,w1,w3,w30,w59,w67]),(none,[w0,w1,w3,w4,w30,w59,w67]),(p15,[w0,w1,w3,w4,w70,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v60 : b60.all evalRecord = true := by decide +kernel

def b61 : List Record := [(none,[w0,w1,w3,w4,w59,w71]),(p47,[w0,w1,w3,w4,w30,w59,w71]),(p18,[w1,w3,w4,w30,w59,w23]),(p15,[w0,w1,w3,w4,w30,w59,w23]),(none,[w0,w3,w4,w30,w59,w25]),(p52,[w0,w1,w3,w4,w30,w59,w25]),(p21,[w0,w1,w4,w30,w59,w26]),(p15,[w0,w1,w3,w4,w30,w59,w26])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v61 : b61.all evalRecord = true := by decide +kernel

def b62 : List Record := [(p21,[w0,w1,w3,w30,w59,w27]),(p15,[w0,w1,w3,w4,w30,w59,w27]),(p18,[w0,w1,w3,w4,w46,w59]),(p15,[w0,w1,w3,w4,w46,w30,w59]),(none,[w0,w1,w3,w4,w65,w30]),(p47,[w0,w1,w3,w4,w65,w30,w59]),(p17,[w35,w7,w1,w3,w4,w30,w59]),(none,[w1,w36,w3,w4,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v62 : b62.all evalRecord = true := by decide +kernel

def b63 : List Record := [(p54,[w7,w1,w36,w3,w4,w30,w59]),(p17,[w37,w7,w1,w3,w4,w30,w59]),(p53,[w1,w11,w4,w30,w59]),(p16,[w7,w1,w11,w4,w30,w59]),(none,[w1,w3,w11,w4,w30,w59]),(p17,[w7,w1,w3,w11,w4,w30,w59]),(p16,[w7,w1,w3,w12,w30,w59]),(p55,[w1,w3,w4,w12,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v63 : b63.all evalRecord = true := by decide +kernel

def b64 : List Record := [(p17,[w7,w1,w3,w4,w12,w30,w59]),(p53,[w38,w1,w3,w4,w30,w59]),(p17,[w38,w7,w1,w3,w4,w30,w59]),(p16,[w7,w1,w3,w4,w39,w59]),(p17,[w7,w1,w3,w4,w30,w39,w59]),(p22,[w7,w1,w3,w4,w30,w61]),(p12,[w1,w3,w4,w30,w59,w61]),(p49,[w7,w1,w3,w4,w30,w59,w61])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v64 : b64.all evalRecord = true := by decide +kernel

def b65 : List Record := [(p16,[w7,w1,w15,w4,w30,w59]),(p49,[w7,w3,w15,w4,w30,w59]),(none,[w7,w1,w3,w15,w4,w30,w59]),(p17,[w40,w7,w1,w3,w4,w30,w59]),(p16,[w7,w3,w4,w16,w30,w59]),(none,[w7,w1,w3,w4,w16,w30,w59]),(p12,[w7,w1,w3,w4,w41,w59]),(p16,[w7,w3,w4,w30,w41,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v65 : b65.all evalRecord = true := by decide +kernel

def b66 : List Record := [(p54,[w7,w1,w3,w4,w30,w41,w59]),(p54,[w68,w7,w1,w3,w4,w30,w59]),(p16,[w7,w1,w3,w4,w30,w59,w62]),(p17,[w7,w1,w42,w3,w4,w30,w59]),(p17,[w7,w1,w3,w4,w19,w30,w59]),(p42,[w7,w1,w3,w4,w43,w59]),(p16,[w7,w1,w4,w30,w43,w59]),(p17,[w7,w1,w3,w4,w30,w43,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v66 : b66.all evalRecord = true := by decide +kernel

def b67 : List Record := [(p17,[w69,w7,w1,w3,w4,w30,w59]),(p16,[w7,w1,w3,w4,w30,w66]),(none,[w7,w1,w3,w4,w30,w59,w66]),(p17,[w7,w1,w3,w44,w4,w30,w59]),(p16,[w7,w1,w3,w30,w45,w59]),(p17,[w7,w1,w3,w4,w30,w45,w59]),(p54,[w7,w1,w3,w4,w30,w67]),(p16,[w7,w1,w3,w30,w59,w67])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v67 : b67.all evalRecord = true := by decide +kernel

def b68 : List Record := [(none,[w7,w1,w3,w4,w30,w59,w67]),(p17,[w7,w1,w3,w4,w70,w30,w59]),(p42,[w7,w1,w3,w4,w71]),(p16,[w7,w1,w3,w4,w30,w71]),(none,[w7,w1,w3,w4,w59,w71]),(p49,[w7,w1,w3,w4,w30,w59,w71]),(p16,[w1,w3,w4,w30,w59,w24]),(p17,[w7,w1,w3,w4,w30,w59,w24])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v68 : b68.all evalRecord = true := by decide +kernel

def b69 : List Record := [(p16,[w7,w3,w4,w30,w59,w25]),(p54,[w7,w1,w3,w4,w30,w59,w25]),(p16,[w7,w1,w4,w30,w59,w26]),(p17,[w7,w1,w3,w4,w30,w59,w26]),(p16,[w7,w1,w3,w30,w59,w27]),(p17,[w7,w1,w3,w4,w30,w59,w27]),(p16,[w7,w1,w3,w4,w46,w59]),(p17,[w7,w1,w3,w4,w46,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v69 : b69.all evalRecord = true := by decide +kernel

def b70 : List Record := [(p12,[w7,w1,w3,w4,w65,w30]),(p49,[w7,w1,w3,w4,w65,w30,w59]),(none,[w0,w1,w2,w3,w4,w30,w59]),(none,[w7,w1,w2,w3,w4,w30,w59]),(p54,[w31,w7,w1,w3,w4,w30,w59]),(none,[w7,w1,w8,w3,w4,w30,w59]),(p17,[w32,w7,w1,w3,w4,w30,w59]),(none,[w7,w1,w9,w4,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v70 : b70.all evalRecord = true := by decide +kernel

def b71 : List Record := [(none,[w0,w7,w1,w9,w4,w30,w59]),(none,[w7,w1,w3,w9,w4,w30,w59]),(p49,[w0,w7,w1,w3,w10,w30,w59]),(p49,[w7,w1,w3,w4,w10,w30,w59]),(p17,[w33,w7,w1,w3,w4,w30,w59]),(none,[w7,w1,w3,w4,w30,w34,w59]),(p17,[w0,w7,w1,w3,w4,w30,w60]),(p17,[w7,w1,w3,w4,w30,w59,w60])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v71 : b71.all evalRecord = true := by decide +kernel

def b72 : List Record := [(p52,[w0,w35,w1,w3,w4,w30,w59]),(none,[w0,w1,w36,w3,w4,w30,w59]),(p15,[w37,w0,w1,w3,w4,w30,w59]),(none,[w0,w1,w11,w4,w30,w59]),(none,[w0,w7,w1,w11,w4,w30,w59]),(none,[w0,w1,w3,w11,w4,w30,w59]),(p47,[w0,w7,w1,w3,w12,w30,w59]),(p47,[w0,w1,w3,w4,w12,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v72 : b72.all evalRecord = true := by decide +kernel

def b73 : List Record := [(p15,[w38,w0,w1,w3,w4,w30,w59]),(p56,[w0,w1,w3,w4,w39,w59]),(none,[w0,w7,w1,w3,w4,w39,w59]),(none,[w0,w1,w3,w4,w30,w39,w59]),(p15,[w0,w7,w1,w3,w4,w30,w61]),(p15,[w0,w1,w3,w4,w30,w59,w61]),(none,[w0,w7,w1,w15,w4,w30,w59]),(none,[w0,w7,w3,w15,w4,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v73 : b73.all evalRecord = true := by decide +kernel

def b74 : List Record := [(none,[w0,w7,w1,w3,w15,w4,w30,w59]),(p14,[w40,w0,w7,w1,w3,w30,w59]),(none,[w0,w7,w3,w16,w30,w59]),(none,[w0,w7,w1,w3,w16,w30,w59]),(none,[w0,w7,w3,w4,w16,w30,w59]),(none,[w0,w7,w1,w3,w4,w41,w59]),(p19,[w0,w7,w3,w4,w30,w41,w59]),(p14,[w68,w0,w7,w1,w3,w4,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v74 : b74.all evalRecord = true := by decide +kernel

def b75 : List Record := [(none,[w0,w7,w1,w3,w4,w30,w62]),(p48,[w0,w7,w1,w42,w3,w30,w59]),(none,[w0,w7,w1,w3,w19,w30,w59]),(none,[w0,w7,w1,w3,w4,w43,w59]),(none,[w0,w7,w1,w4,w30,w43,w59]),(p17,[w69,w0,w7,w1,w3,w4,w30]),(none,[w0,w7,w1,w3,w4,w30,w66]),(p14,[w0,w7,w1,w3,w44,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v75 : b75.all evalRecord = true := by decide +kernel

def b76 : List Record := [(none,[w0,w7,w1,w3,w30,w45,w59]),(p14,[w0,w7,w1,w3,w4,w30,w67]),(p14,[w0,w7,w1,w3,w30,w59,w67]),(p14,[w0,w7,w1,w3,w4,w70,w30]),(none,[w0,w7,w1,w3,w4,w71]),(none,[w0,w7,w1,w3,w4,w30,w71]),(none,[w0,w7,w1,w3,w4,w59,w71]),(none,[w7,w1,w3,w4,w30,w59,w23])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v76 : b76.all evalRecord = true := by decide +kernel

def b77 : List Record := [(none,[w0,w1,w3,w4,w30,w59,w24]),(none,[w0,w7,w3,w4,w30,w59,w25]),(none,[w0,w7,w1,w4,w30,w59,w26]),(none,[w0,w7,w1,w3,w30,w59,w27]),(none,[w0,w7,w1,w3,w4,w46,w59]),(none,[w0,w7,w1,w3,w4,w65,w30]),(p11,[w0,w1,w2,w3,w5,w30,w59]),(p11,[w7,w1,w2,w3,w5,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v77 : b77.all evalRecord = true := by decide +kernel

def b78 : List Record := [(p11,[w0,w7,w1,w9,w5,w30,w59]),(p14,[w47,w0,w7,w1,w3,w30,w59]),(p16,[w7,w1,w3,w48,w30,w59]),(p11,[w0,w7,w1,w3,w48,w30,w59]),(p11,[w7,w1,w3,w5,w48,w30,w59]),(p11,[w7,w1,w3,w5,w30,w34,w59]),(p11,[w0,w7,w1,w3,w5,w30,w60]),(p9,[w7,w1,w3,w5,w30,w59,w60])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v78 : b78.all evalRecord = true := by decide +kernel

def b79 : List Record := [(p11,[w0,w7,w1,w11,w5,w30,w59]),(p14,[w49,w0,w7,w1,w3,w30,w59]),(p18,[w0,w1,w3,w13,w30,w59]),(p11,[w0,w7,w1,w3,w13,w30,w59]),(p11,[w0,w1,w3,w5,w13,w30,w59]),(p11,[w0,w7,w1,w3,w5,w39,w59]),(p11,[w0,w7,w1,w3,w5,w30,w61]),(p36,[w0,w1,w3,w5,w30,w59,w61])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v79 : b79.all evalRecord = true := by decide +kernel

def b80 : List Record := [(p28,[w0,w7,w1,w15,w5,w30,w59]),(p28,[w0,w7,w3,w15,w5,w30,w59]),(p11,[w0,w7,w1,w3,w17,w30,w59]),(p11,[w0,w7,w3,w5,w17,w30,w59]),(p4,[w0,w7,w1,w3,w5,w41,w59]),(p4,[w0,w7,w3,w5,w30,w41,w59]),(p11,[w0,w7,w1,w3,w5,w30,w62]),(p10,[w0,w7,w1,w3,w20,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v80 : b80.all evalRecord = true := by decide +kernel

def b81 : List Record := [(p10,[w0,w7,w1,w5,w20,w30,w59]),(p57,[w0,w7,w1,w3,w5,w43,w59]),(p11,[w0,w7,w1,w5,w30,w43,w59]),(p11,[w0,w7,w1,w3,w5,w52,w59]),(p11,[w0,w7,w1,w3,w30,w52,w59]),(p58,[w0,w7,w1,w3,w72,w30,w59]),(p59,[w0,w7,w1,w3,w30,w59,w63]),(p35,[w0,w7,w1,w3,w5,w71])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v81 : b81.all evalRecord = true := by decide +kernel

def b82 : List Record := [(p11,[w0,w7,w1,w3,w5,w30,w71]),(p59,[w0,w7,w1,w3,w5,w59,w71]),(p11,[w7,w1,w3,w5,w30,w59,w23]),(p11,[w0,w1,w3,w5,w30,w59,w24]),(p11,[w0,w7,w3,w5,w30,w59,w25]),(p11,[w0,w7,w1,w5,w30,w59,w26]),(p11,[w0,w7,w1,w3,w30,w28,w59]),(p11,[w0,w7,w1,w3,w5,w46,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v82 : b82.all evalRecord = true := by decide +kernel

def b83 : List Record := [(p11,[w0,w7,w1,w3,w65,w5,w30]),(p60,[w1,w8,w3,w4,w5,w30,w59]),(p61,[w1,w9,w4,w5,w30,w59]),(p36,[w0,w1,w9,w4,w5,w30,w59]),(p36,[w1,w3,w9,w4,w5,w30,w59]),(p36,[w0,w1,w3,w10,w5,w30,w59]),(p36,[w1,w3,w4,w10,w5,w30,w59]),(p15,[w47,w0,w1,w3,w4,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v83 : b83.all evalRecord = true := by decide +kernel

def b84 : List Record := [(p35,[w1,w3,w4,w48,w30,w59]),(p36,[w0,w1,w3,w4,w48,w30,w59]),(p36,[w1,w3,w4,w5,w48,w30,w59]),(p62,[w33,w1,w3,w4,w5,w30,w59]),(p9,[w0,w1,w3,w4,w5,w30,w60]),(p9,[w1,w3,w4,w5,w30,w59,w60]),(p29,[w0,w1,w15,w4,w5,w30,w59]),(p29,[w0,w3,w15,w4,w5,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v84 : b84.all evalRecord = true := by decide +kernel

def b85 : List Record := [(p36,[w0,w3,w4,w16,w5,w30,w59]),(p31,[w0,w1,w3,w4,w17,w30,w59]),(p31,[w0,w3,w4,w5,w17,w30,w59]),(p4,[w0,w1,w3,w4,w5,w41,w59]),(p4,[w0,w3,w4,w5,w30,w41,w59]),(p36,[w0,w1,w3,w4,w20,w30,w59]),(p36,[w0,w1,w4,w5,w20,w30,w59]),(p36,[w0,w1,w3,w4,w5,w43,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v85 : b85.all evalRecord = true := by decide +kernel

def b86 : List Record := [(p36,[w0,w1,w4,w5,w30,w43,w59]),(p36,[w0,w1,w3,w4,w5,w30,w66]),(p15,[w50,w0,w1,w3,w4,w30,w59]),(p18,[w0,w1,w3,w51,w30,w59]),(p36,[w0,w1,w3,w4,w51,w30,w59]),(p36,[w0,w1,w3,w5,w51,w30,w59]),(p11,[w0,w1,w3,w4,w5,w30,w67]),(p11,[w0,w1,w3,w5,w30,w59,w67])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v86 : b86.all evalRecord = true := by decide +kernel

def b87 : List Record := [(p36,[w0,w1,w3,w4,w5,w52,w59]),(p36,[w0,w1,w3,w4,w30,w52,w59]),(p63,[w0,w1,w3,w4,w72,w30,w59]),(p64,[w0,w1,w3,w4,w30,w59,w63]),(p64,[w0,w1,w3,w4,w5,w59,w71]),(p36,[w1,w3,w4,w5,w30,w59,w23]),(p36,[w0,w3,w4,w5,w30,w59,w25]),(p36,[w0,w1,w4,w5,w30,w59,w26])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v87 : b87.all evalRecord = true := by decide +kernel

def b88 : List Record := [(p36,[w0,w1,w3,w5,w30,w59,w27]),(p36,[w0,w1,w3,w4,w30,w28,w59]),(p36,[w0,w1,w3,w4,w5,w46,w59]),(p36,[w0,w1,w3,w4,w65,w5,w30]),(p40,[w1,w36,w3,w4,w5,w30,w59]),(p61,[w1,w11,w4,w5,w30,w59]),(p9,[w7,w1,w11,w4,w5,w30,w59]),(p9,[w1,w3,w11,w4,w5,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v88 : b88.all evalRecord = true := by decide +kernel

def b89 : List Record := [(p9,[w7,w1,w3,w12,w5,w30,w59]),(p9,[w1,w3,w4,w12,w5,w30,w59]),(p17,[w49,w7,w1,w3,w4,w30,w59]),(p65,[w1,w3,w4,w13,w30,w59]),(p9,[w7,w1,w3,w4,w13,w30,w59]),(p9,[w1,w3,w4,w5,w13,w30,w59]),(p62,[w38,w1,w3,w4,w5,w30,w59]),(p9,[w7,w1,w3,w4,w5,w39,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v89 : b89.all evalRecord = true := by decide +kernel

def b90 : List Record := [(p9,[w7,w1,w3,w4,w5,w30,w61]),(p36,[w1,w3,w4,w5,w30,w59,w61]),(p28,[w7,w1,w15,w4,w5,w30,w59]),(p28,[w7,w3,w15,w4,w5,w30,w59]),(p9,[w7,w3,w4,w16,w5,w30,w59]),(p8,[w7,w1,w3,w4,w17,w30,w59]),(p8,[w7,w3,w4,w5,w17,w30,w59]),(p5,[w7,w1,w3,w4,w5,w41,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v90 : b90.all evalRecord = true := by decide +kernel

def b91 : List Record := [(p9,[w7,w3,w4,w5,w30,w41,w59]),(p9,[w7,w1,w3,w4,w20,w30,w59]),(p9,[w7,w1,w4,w5,w20,w30,w59]),(p9,[w7,w1,w3,w4,w5,w43,w59]),(p9,[w7,w1,w4,w5,w30,w43,w59]),(p9,[w7,w1,w3,w4,w5,w30,w66]),(p17,[w50,w7,w1,w3,w4,w30,w59]),(p16,[w7,w1,w3,w51,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v91 : b91.all evalRecord = true := by decide +kernel

def b92 : List Record := [(p9,[w7,w1,w3,w4,w51,w30,w59]),(p9,[w7,w1,w3,w5,w51,w30,w59]),(p9,[w7,w1,w3,w5,w30,w45,w59]),(p11,[w7,w1,w3,w4,w5,w30,w67]),(p11,[w7,w1,w3,w5,w30,w59,w67]),(p9,[w7,w1,w3,w4,w5,w52,w59]),(p9,[w7,w1,w3,w4,w30,w52,w59]),(p66,[w7,w1,w3,w4,w72,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v92 : b92.all evalRecord = true := by decide +kernel

def b93 : List Record := [(p59,[w7,w1,w3,w4,w30,w59,w63]),(p67,[w7,w1,w3,w4,w5,w71]),(p9,[w7,w1,w3,w4,w5,w30,w71]),(p59,[w7,w1,w3,w4,w5,w59,w71]),(p9,[w1,w3,w4,w5,w30,w59,w24]),(p9,[w7,w3,w4,w5,w30,w59,w25]),(p9,[w7,w1,w4,w5,w30,w59,w26]),(p9,[w7,w1,w3,w5,w30,w59,w27])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v93 : b93.all evalRecord = true := by decide +kernel

def b94 : List Record := [(p9,[w7,w1,w3,w4,w30,w28,w59]),(p9,[w7,w1,w3,w4,w5,w46,w59]),(p9,[w7,w1,w3,w4,w65,w5,w30]),(none,[w7,w1,w9,w4,w5,w30,w59]),(p68,[w47,w7,w1,w3,w4,w30,w59]),(none,[w7,w1,w3,w4,w48,w30,w59]),(none,[w0,w1,w11,w4,w5,w30,w59]),(p69,[w49,w0,w1,w3,w4,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v94 : b94.all evalRecord = true := by decide +kernel

def b95 : List Record := [(none,[w0,w1,w3,w4,w13,w30,w59]),(none,[w0,w1,w3,w4,w5,w39,w59]),(p70,[w0,w7,w3,w16,w5,w30,w59]),(p71,[w50,w0,w7,w1,w3,w30,w59]),(none,[w0,w7,w1,w3,w51,w30,w59]),(p58,[w0,w7,w1,w3,w4,w72,w30]),(none,[w0,w7,w1,w3,w4,w30,w63]),(p35,[w0,w7,w1,w3,w4,w5,w71])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v95 : b95.all evalRecord = true := by decide +kernel

def b96 : List Record := [(p10,[w0,w1,w2,w3,w6,w30,w59]),(p10,[w7,w1,w2,w3,w6,w30,w59]),(p10,[w0,w7,w1,w9,w6,w30,w59]),(p14,[w53,w0,w7,w1,w3,w30,w59]),(p16,[w7,w1,w3,w54,w30,w59]),(p10,[w0,w7,w1,w3,w54,w30,w59]),(p10,[w7,w1,w3,w6,w54,w30,w59]),(p10,[w7,w1,w3,w6,w30,w34,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v96 : b96.all evalRecord = true := by decide +kernel

def b97 : List Record := [(p10,[w0,w7,w1,w3,w6,w30,w60]),(p8,[w7,w1,w3,w6,w30,w59,w60]),(p10,[w0,w7,w1,w11,w6,w30,w59]),(p14,[w55,w0,w7,w1,w3,w30,w59]),(p18,[w0,w1,w3,w14,w30,w59]),(p10,[w0,w7,w1,w3,w14,w30,w59]),(p10,[w0,w1,w3,w6,w14,w30,w59]),(p10,[w0,w7,w1,w3,w6,w39,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v97 : b97.all evalRecord = true := by decide +kernel

def b98 : List Record := [(p10,[w0,w7,w1,w3,w6,w30,w61]),(p31,[w0,w1,w3,w6,w30,w59,w61]),(p28,[w0,w7,w1,w15,w6,w30,w59]),(p28,[w0,w7,w3,w15,w6,w30,w59]),(p10,[w0,w7,w1,w3,w18,w30,w59]),(p10,[w0,w7,w3,w6,w18,w30,w59]),(p4,[w0,w7,w1,w3,w6,w41,w59]),(p4,[w0,w7,w3,w6,w30,w41,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v98 : b98.all evalRecord = true := by decide +kernel

def b99 : List Record := [(p10,[w0,w7,w1,w3,w6,w30,w62]),(p11,[w0,w7,w1,w3,w21,w30,w59]),(p10,[w0,w7,w1,w6,w21,w30,w59]),(p72,[w0,w7,w1,w3,w6,w43,w59]),(p10,[w0,w7,w1,w6,w30,w43,w59]),(p10,[w0,w7,w1,w3,w6,w58,w59]),(p10,[w0,w7,w1,w3,w30,w58,w59]),(p73,[w0,w7,w1,w3,w73,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v99 : b99.all evalRecord = true := by decide +kernel

def b100 : List Record := [(p74,[w0,w7,w1,w3,w30,w59,w64]),(p7,[w0,w7,w1,w3,w6,w71]),(p10,[w0,w7,w1,w3,w6,w30,w71]),(p74,[w0,w7,w1,w3,w6,w59,w71]),(p10,[w7,w1,w3,w6,w30,w59,w23]),(p10,[w0,w1,w3,w6,w30,w59,w24]),(p10,[w0,w7,w3,w6,w30,w59,w25]),(p10,[w0,w7,w1,w6,w30,w59,w26])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v100 : b100.all evalRecord = true := by decide +kernel

def b101 : List Record := [(p10,[w0,w7,w1,w3,w30,w29,w59]),(p10,[w0,w7,w1,w3,w6,w46,w59]),(p10,[w0,w7,w1,w3,w65,w6,w30]),(p75,[w1,w8,w3,w4,w6,w30,w59]),(p76,[w1,w9,w4,w6,w30,w59]),(p31,[w0,w1,w9,w4,w6,w30,w59]),(p31,[w1,w3,w9,w4,w6,w30,w59]),(p31,[w0,w1,w3,w10,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v101 : b101.all evalRecord = true := by decide +kernel

def b102 : List Record := [(p31,[w1,w3,w4,w10,w6,w30,w59]),(p15,[w53,w0,w1,w3,w4,w30,w59]),(p7,[w1,w3,w4,w54,w30,w59]),(p31,[w0,w1,w3,w4,w54,w30,w59]),(p31,[w1,w3,w4,w6,w54,w30,w59]),(p77,[w33,w1,w3,w4,w6,w30,w59]),(p8,[w0,w1,w3,w4,w6,w30,w60]),(p8,[w1,w3,w4,w6,w30,w59,w60])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v102 : b102.all evalRecord = true := by decide +kernel

def b103 : List Record := [(p29,[w0,w1,w15,w4,w6,w30,w59]),(p29,[w0,w3,w15,w4,w6,w30,w59]),(p31,[w0,w3,w4,w16,w6,w30,w59]),(p36,[w0,w1,w3,w4,w18,w30,w59]),(p31,[w0,w3,w4,w6,w18,w30,w59]),(p4,[w0,w1,w3,w4,w6,w41,w59]),(p4,[w0,w3,w4,w6,w30,w41,w59]),(p31,[w0,w1,w3,w4,w21,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v103 : b103.all evalRecord = true := by decide +kernel

def b104 : List Record := [(p31,[w0,w1,w4,w6,w21,w30,w59]),(p31,[w0,w1,w3,w4,w6,w43,w59]),(p31,[w0,w1,w4,w6,w30,w43,w59]),(p31,[w0,w1,w3,w4,w6,w30,w66]),(p15,[w56,w0,w1,w3,w4,w30,w59]),(p18,[w0,w1,w3,w57,w30,w59]),(p31,[w0,w1,w3,w4,w57,w30,w59]),(p31,[w0,w1,w3,w6,w57,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v104 : b104.all evalRecord = true := by decide +kernel

def b105 : List Record := [(p10,[w0,w1,w3,w4,w6,w30,w67]),(p10,[w0,w1,w3,w6,w30,w59,w67]),(p31,[w0,w1,w3,w4,w6,w58,w59]),(p31,[w0,w1,w3,w4,w30,w58,w59]),(p78,[w0,w1,w3,w4,w73,w30,w59]),(p79,[w0,w1,w3,w4,w30,w59,w64]),(p79,[w0,w1,w3,w4,w6,w59,w71]),(p31,[w1,w3,w4,w6,w30,w59,w23])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v105 : b105.all evalRecord = true := by decide +kernel

def b106 : List Record := [(p31,[w0,w3,w4,w6,w30,w59,w25]),(p31,[w0,w1,w4,w6,w30,w59,w26]),(p31,[w0,w1,w3,w6,w30,w59,w27]),(p31,[w0,w1,w3,w4,w30,w29,w59]),(p31,[w0,w1,w3,w4,w6,w46,w59]),(p31,[w0,w1,w3,w4,w65,w6,w30]),(p39,[w1,w36,w3,w4,w6,w30,w59]),(p76,[w1,w11,w4,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v106 : b106.all evalRecord = true := by decide +kernel

def b107 : List Record := [(p8,[w7,w1,w11,w4,w6,w30,w59]),(p8,[w1,w3,w11,w4,w6,w30,w59]),(p8,[w7,w1,w3,w12,w6,w30,w59]),(p8,[w1,w3,w4,w12,w6,w30,w59]),(p17,[w55,w7,w1,w3,w4,w30,w59]),(p80,[w1,w3,w4,w14,w30,w59]),(p8,[w7,w1,w3,w4,w14,w30,w59]),(p8,[w1,w3,w4,w6,w14,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v107 : b107.all evalRecord = true := by decide +kernel

def b108 : List Record := [(p77,[w38,w1,w3,w4,w6,w30,w59]),(p8,[w7,w1,w3,w4,w6,w39,w59]),(p8,[w7,w1,w3,w4,w6,w30,w61]),(p31,[w1,w3,w4,w6,w30,w59,w61]),(p28,[w7,w1,w15,w4,w6,w30,w59]),(p28,[w7,w3,w15,w4,w6,w30,w59]),(p8,[w7,w3,w4,w16,w6,w30,w59]),(p9,[w7,w1,w3,w4,w18,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v108 : b108.all evalRecord = true := by decide +kernel

def b109 : List Record := [(p8,[w7,w3,w4,w6,w18,w30,w59]),(p1,[w7,w1,w3,w4,w6,w41,w59]),(p8,[w7,w3,w4,w6,w30,w41,w59]),(p8,[w7,w1,w3,w4,w21,w30,w59]),(p8,[w7,w1,w4,w6,w21,w30,w59]),(p8,[w7,w1,w3,w4,w6,w43,w59]),(p8,[w7,w1,w4,w6,w30,w43,w59]),(p8,[w7,w1,w3,w4,w6,w30,w66])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v109 : b109.all evalRecord = true := by decide +kernel

def b110 : List Record := [(p17,[w56,w7,w1,w3,w4,w30,w59]),(p16,[w7,w1,w3,w57,w30,w59]),(p8,[w7,w1,w3,w4,w57,w30,w59]),(p8,[w7,w1,w3,w6,w57,w30,w59]),(p8,[w7,w1,w3,w6,w30,w45,w59]),(p10,[w7,w1,w3,w4,w6,w30,w67]),(p10,[w7,w1,w3,w6,w30,w59,w67]),(p8,[w7,w1,w3,w4,w6,w58,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v110 : b110.all evalRecord = true := by decide +kernel

def b111 : List Record := [(p8,[w7,w1,w3,w4,w30,w58,w59]),(p81,[w7,w1,w3,w4,w73,w30,w59]),(p74,[w7,w1,w3,w4,w30,w59,w64]),(p3,[w7,w1,w3,w4,w6,w71]),(p8,[w7,w1,w3,w4,w6,w30,w71]),(p74,[w7,w1,w3,w4,w6,w59,w71]),(p8,[w1,w3,w4,w6,w30,w59,w24]),(p8,[w7,w3,w4,w6,w30,w59,w25])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v111 : b111.all evalRecord = true := by decide +kernel

def b112 : List Record := [(p8,[w7,w1,w4,w6,w30,w59,w26]),(p8,[w7,w1,w3,w6,w30,w59,w27]),(p8,[w7,w1,w3,w4,w30,w29,w59]),(p8,[w7,w1,w3,w4,w6,w46,w59]),(p8,[w7,w1,w3,w4,w65,w6,w30]),(none,[w7,w1,w9,w4,w6,w30,w59]),(p82,[w53,w7,w1,w3,w4,w30,w59]),(none,[w7,w1,w3,w4,w54,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v112 : b112.all evalRecord = true := by decide +kernel

def b113 : List Record := [(none,[w0,w1,w11,w4,w6,w30,w59]),(p83,[w55,w0,w1,w3,w4,w30,w59]),(none,[w0,w1,w3,w4,w14,w30,w59]),(none,[w0,w1,w3,w4,w6,w39,w59]),(p84,[w0,w7,w3,w16,w6,w30,w59]),(p85,[w56,w0,w7,w1,w3,w30,w59]),(none,[w0,w7,w1,w3,w57,w30,w59]),(p73,[w0,w7,w1,w3,w4,w73,w30])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v113 : b113.all evalRecord = true := by decide +kernel

def b114 : List Record := [(none,[w0,w7,w1,w3,w4,w30,w64]),(p7,[w0,w7,w1,w3,w4,w6,w71]),(p29,[w0,w1,w2,w5,w6,w30,w59]),(p28,[w7,w1,w2,w5,w6,w30,w59]),(p37,[w7,w1,w48,w6,w30,w59]),(p29,[w0,w7,w1,w48,w6,w30,w59]),(p28,[w7,w1,w5,w48,w6,w30,w59]),(p38,[w7,w1,w5,w54,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v114 : b114.all evalRecord = true := by decide +kernel

def b115 : List Record := [(p29,[w0,w7,w1,w5,w54,w30,w59]),(p28,[w7,w1,w5,w6,w54,w30,w59]),(p28,[w7,w1,w5,w6,w30,w34,w59]),(p29,[w0,w7,w1,w5,w6,w30,w60]),(p28,[w7,w1,w5,w6,w30,w59,w60]),(p37,[w0,w1,w13,w6,w30,w59]),(p28,[w0,w7,w1,w13,w6,w30,w59]),(p28,[w0,w1,w5,w13,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v115 : b115.all evalRecord = true := by decide +kernel

def b116 : List Record := [(p38,[w0,w1,w5,w14,w30,w59]),(p28,[w0,w7,w1,w5,w14,w30,w59]),(p28,[w0,w1,w5,w6,w14,w30,w59]),(p28,[w0,w7,w1,w5,w6,w39,w59]),(p28,[w0,w7,w1,w5,w6,w30,w61]),(p28,[w0,w1,w5,w6,w30,w59,w61]),(p10,[w0,w7,w1,w17,w6,w30,w59]),(p28,[w0,w7,w5,w17,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v116 : b116.all evalRecord = true := by decide +kernel

def b117 : List Record := [(p10,[w0,w7,w1,w5,w18,w30,w59]),(p28,[w0,w7,w5,w6,w18,w30,w59]),(p4,[w0,w7,w1,w5,w6,w41,w59]),(p28,[w0,w7,w5,w6,w30,w41,w59]),(p86,[w0,w7,w5,w6,w30,w62]),(p10,[w0,w7,w1,w5,w6,w30,w62]),(p28,[w0,w7,w5,w6,w30,w59,w62]),(p33,[w0,w7,w1,w22,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v117 : b117.all evalRecord = true := by decide +kernel

def b118 : List Record := [(p28,[w0,w7,w1,w5,w22,w30,w59]),(p28,[w0,w7,w1,w6,w22,w30,w59]),(p28,[w0,w7,w1,w5,w6,w52,w59]),(p28,[w0,w7,w1,w6,w30,w52,w59]),(p28,[w0,w7,w1,w5,w6,w58,w59]),(p28,[w0,w7,w1,w5,w30,w58,w59]),(p28,[w0,w7,w1,w5,w6,w30,w71]),(p28,[w7,w1,w5,w6,w30,w59,w23])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v118 : b118.all evalRecord = true := by decide +kernel

def b119 : List Record := [(p28,[w0,w1,w5,w6,w30,w59,w24]),(p28,[w0,w7,w5,w6,w30,w59,w25]),(p28,[w0,w7,w1,w6,w30,w28,w59]),(p28,[w0,w7,w1,w5,w30,w29,w59]),(p28,[w0,w7,w1,w5,w6,w46,w59]),(p28,[w0,w7,w1,w65,w5,w6,w30]),(p29,[w0,w2,w3,w5,w6,w30,w59]),(p28,[w7,w2,w3,w5,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v119 : b119.all evalRecord = true := by decide +kernel

def b120 : List Record := [(p28,[w7,w3,w5,w48,w6,w30,w59]),(p28,[w7,w3,w5,w6,w54,w30,w59]),(p33,[w7,w3,w5,w6,w34,w59]),(p29,[w0,w7,w3,w5,w6,w34,w59]),(p28,[w7,w3,w5,w6,w30,w34,w59]),(p29,[w0,w7,w3,w5,w6,w30,w60]),(p28,[w7,w3,w5,w6,w30,w59,w60]),(p28,[w0,w3,w5,w13,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v120 : b120.all evalRecord = true := by decide +kernel

def b121 : List Record := [(p28,[w0,w3,w5,w6,w14,w30,w59]),(p28,[w0,w7,w3,w5,w6,w30,w61]),(p28,[w0,w3,w5,w6,w30,w59,w61]),(p4,[w0,w7,w3,w20,w6,w30,w59]),(p28,[w0,w7,w5,w20,w6,w30,w59]),(p4,[w0,w7,w3,w5,w21,w30,w59]),(p28,[w0,w7,w5,w6,w21,w30,w59]),(p4,[w0,w7,w3,w5,w6,w43,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v121 : b121.all evalRecord = true := by decide +kernel

def b122 : List Record := [(p28,[w0,w7,w5,w6,w30,w43,w59]),(p28,[w0,w7,w5,w6,w30,w59,w66]),(p16,[w0,w7,w3,w22,w30,w59]),(p28,[w0,w7,w3,w5,w22,w30,w59]),(p28,[w0,w7,w3,w6,w22,w30,w59]),(p28,[w0,w7,w3,w5,w6,w52,w59]),(p28,[w0,w7,w3,w6,w30,w52,w59]),(p28,[w0,w7,w3,w5,w6,w58,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v122 : b122.all evalRecord = true := by decide +kernel

def b123 : List Record := [(p28,[w0,w7,w3,w5,w30,w58,w59]),(p28,[w0,w7,w3,w5,w6,w30,w71]),(p28,[w7,w3,w5,w6,w30,w59,w23]),(p28,[w0,w3,w5,w6,w30,w59,w24]),(p28,[w0,w7,w5,w6,w30,w59,w26]),(p28,[w0,w7,w3,w6,w30,w28,w59]),(p28,[w0,w7,w3,w5,w30,w29,w59]),(p28,[w0,w7,w3,w5,w6,w46,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v123 : b123.all evalRecord = true := by decide +kernel

def b124 : List Record := [(p28,[w0,w7,w3,w65,w5,w6,w30]),(p84,[w7,w1,w3,w48,w6,w30,w59]),(p70,[w7,w1,w3,w5,w54,w30,w59]),(p33,[w7,w1,w3,w5,w6,w34,w59]),(none,[w0,w1,w3,w13,w6,w30,w59]),(none,[w0,w1,w3,w5,w14,w30,w59]),(p7,[w0,w7,w3,w5,w6,w30,w62]),(none,[w0,w7,w1,w3,w22,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v124 : b124.all evalRecord = true := by decide +kernel

def b125 : List Record := [(p86,[w0,w7,w1,w3,w5,w6,w71]),(p75,[w1,w8,w4,w5,w6,w30,w59]),(p28,[w0,w1,w10,w5,w6,w30,w59]),(p28,[w1,w4,w10,w5,w6,w30,w59]),(p76,[w1,w4,w48,w6,w30,w59]),(p29,[w0,w1,w4,w48,w6,w30,w59]),(p29,[w1,w4,w5,w48,w6,w30,w59]),(p6,[w1,w4,w5,w54,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v125 : b125.all evalRecord = true := by decide +kernel

def b126 : List Record := [(p29,[w0,w1,w4,w5,w54,w30,w59]),(p29,[w1,w4,w5,w6,w54,w30,w59]),(p87,[w33,w1,w4,w5,w6,w30,w59]),(p29,[w0,w1,w4,w5,w6,w30,w60]),(p29,[w1,w4,w5,w6,w30,w59,w60]),(p31,[w0,w1,w4,w17,w6,w30,w59]),(p29,[w0,w4,w5,w17,w6,w30,w59]),(p36,[w0,w1,w4,w5,w18,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v126 : b126.all evalRecord = true := by decide +kernel

def b127 : List Record := [(p29,[w0,w4,w5,w6,w18,w30,w59]),(p4,[w0,w1,w4,w5,w6,w41,w59]),(p29,[w0,w4,w5,w6,w30,w41,w59]),(p29,[w0,w4,w5,w6,w30,w59,w62]),(p29,[w0,w1,w5,w51,w6,w30,w59]),(p29,[w0,w1,w5,w6,w57,w30,w59]),(p88,[w0,w1,w4,w5,w6,w45,w59]),(p10,[w0,w1,w4,w5,w6,w30,w67])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v127 : b127.all evalRecord = true := by decide +kernel

def b128 : List Record := [(p29,[w0,w1,w5,w6,w30,w59,w67]),(p6,[w0,w1,w4,w22,w30,w59]),(p29,[w0,w1,w4,w5,w22,w30,w59]),(p29,[w0,w1,w4,w6,w22,w30,w59]),(p29,[w0,w1,w4,w5,w6,w52,w59]),(p29,[w0,w1,w4,w6,w30,w52,w59]),(p29,[w0,w1,w4,w5,w6,w58,w59]),(p29,[w0,w1,w4,w5,w30,w58,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v128 : b128.all evalRecord = true := by decide +kernel

def b129 : List Record := [(p29,[w1,w4,w5,w6,w30,w59,w23]),(p29,[w0,w4,w5,w6,w30,w59,w25]),(p29,[w0,w1,w5,w6,w30,w59,w27]),(p29,[w0,w1,w4,w6,w30,w28,w59]),(p29,[w0,w1,w4,w5,w30,w29,w59]),(p29,[w0,w1,w4,w5,w6,w46,w59]),(p29,[w0,w1,w4,w65,w5,w6,w30]),(p39,[w1,w36,w4,w5,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v129 : b129.all evalRecord = true := by decide +kernel

def b130 : List Record := [(p28,[w7,w1,w12,w5,w6,w30,w59]),(p29,[w1,w4,w12,w5,w6,w30,w59]),(p76,[w1,w4,w13,w6,w30,w59]),(p28,[w7,w1,w4,w13,w6,w30,w59]),(p28,[w1,w4,w5,w13,w6,w30,w59]),(p61,[w1,w4,w5,w14,w30,w59]),(p28,[w7,w1,w4,w5,w14,w30,w59]),(p28,[w1,w4,w5,w6,w14,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v130 : b130.all evalRecord = true := by decide +kernel

def b131 : List Record := [(p87,[w38,w1,w4,w5,w6,w30,w59]),(p28,[w7,w1,w4,w5,w6,w39,w59]),(p28,[w7,w1,w4,w5,w6,w30,w61]),(p28,[w1,w4,w5,w6,w30,w59,w61]),(p8,[w7,w1,w4,w17,w6,w30,w59]),(p28,[w7,w4,w5,w17,w6,w30,w59]),(p9,[w7,w1,w4,w5,w18,w30,w59]),(p28,[w7,w4,w5,w6,w18,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v131 : b131.all evalRecord = true := by decide +kernel

def b132 : List Record := [(p33,[w7,w1,w4,w5,w6,w41,w59]),(p28,[w7,w4,w5,w6,w30,w41,w59]),(p28,[w7,w4,w5,w6,w30,w59,w62]),(p28,[w7,w1,w5,w51,w6,w30,w59]),(p28,[w7,w1,w5,w6,w57,w30,w59]),(p3,[w7,w1,w5,w6,w45,w59]),(p30,[w7,w1,w4,w5,w6,w45,w59]),(p28,[w7,w1,w5,w6,w30,w45,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v132 : b132.all evalRecord = true := by decide +kernel

def b133 : List Record := [(p10,[w7,w1,w4,w5,w6,w30,w67]),(p28,[w7,w1,w5,w6,w30,w59,w67]),(p16,[w7,w1,w4,w22,w30,w59]),(p28,[w7,w1,w4,w5,w22,w30,w59]),(p28,[w7,w1,w4,w6,w22,w30,w59]),(p28,[w7,w1,w4,w5,w6,w52,w59]),(p28,[w7,w1,w4,w6,w30,w52,w59]),(p28,[w7,w1,w4,w5,w6,w58,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v133 : b133.all evalRecord = true := by decide +kernel

def b134 : List Record := [(p28,[w7,w1,w4,w5,w30,w58,w59]),(p28,[w7,w1,w4,w5,w6,w30,w71]),(p28,[w1,w4,w5,w6,w30,w59,w24]),(p28,[w7,w4,w5,w6,w30,w59,w25]),(p28,[w7,w1,w5,w6,w30,w59,w27]),(p28,[w7,w1,w4,w6,w30,w28,w59]),(p28,[w7,w1,w4,w5,w30,w29,w59]),(p28,[w7,w1,w4,w5,w6,w46,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v134 : b134.all evalRecord = true := by decide +kernel

def b135 : List Record := [(p28,[w7,w1,w4,w65,w5,w6,w30]),(none,[w7,w1,w4,w48,w6,w30,w59]),(none,[w7,w1,w4,w5,w54,w30,w59]),(none,[w0,w1,w4,w13,w6,w30,w59]),(none,[w0,w1,w4,w5,w14,w30,w59]),(p33,[w0,w1,w4,w5,w6,w39,w59]),(p32,[w0,w7,w4,w5,w6,w30,w62]),(none,[w0,w7,w1,w5,w6,w45,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v135 : b135.all evalRecord = true := by decide +kernel

def b136 : List Record := [(none,[w0,w7,w1,w4,w22,w30,w59]),(p4,[w3,w9,w4,w5,w6,w30,w59]),(p28,[w0,w3,w10,w5,w6,w30,w59]),(p28,[w3,w4,w10,w5,w6,w30,w59]),(p29,[w3,w4,w5,w48,w6,w30,w59]),(p29,[w3,w4,w5,w6,w54,w30,w59]),(p87,[w33,w3,w4,w5,w6,w30,w59]),(p29,[w0,w3,w4,w5,w6,w34,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v136 : b136.all evalRecord = true := by decide +kernel

def b137 : List Record := [(p29,[w0,w3,w4,w5,w6,w30,w60]),(p29,[w3,w4,w5,w6,w30,w59,w60]),(p4,[w0,w3,w4,w20,w6,w30,w59]),(p29,[w0,w4,w5,w20,w6,w30,w59]),(p4,[w0,w3,w4,w5,w21,w30,w59]),(p29,[w0,w4,w5,w6,w21,w30,w59]),(p4,[w0,w3,w4,w5,w6,w43,w59]),(p29,[w0,w4,w5,w6,w30,w43,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v137 : b137.all evalRecord = true := by decide +kernel

def b138 : List Record := [(p6,[w0,w4,w5,w6,w30,w66]),(p4,[w0,w3,w4,w5,w6,w30,w66]),(p29,[w0,w4,w5,w6,w30,w59,w66]),(p7,[w0,w3,w51,w6,w30,w59]),(p31,[w0,w3,w4,w51,w6,w30,w59]),(p29,[w0,w3,w5,w51,w6,w30,w59]),(p35,[w0,w3,w5,w57,w30,w59]),(p31,[w0,w3,w4,w5,w57,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v138 : b138.all evalRecord = true := by decide +kernel

def b139 : List Record := [(p29,[w0,w3,w5,w6,w57,w30,w59]),(p31,[w0,w3,w4,w5,w6,w30,w67]),(p29,[w0,w3,w5,w6,w30,w59,w67]),(p21,[w0,w3,w4,w22,w30,w59]),(p29,[w0,w3,w4,w5,w22,w30,w59]),(p29,[w0,w3,w4,w6,w22,w30,w59]),(p29,[w0,w3,w4,w5,w6,w52,w59]),(p29,[w0,w3,w4,w6,w30,w52,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v139 : b139.all evalRecord = true := by decide +kernel

def b140 : List Record := [(p29,[w0,w3,w4,w5,w6,w58,w59]),(p29,[w0,w3,w4,w5,w30,w58,w59]),(p29,[w3,w4,w5,w6,w30,w59,w23]),(p29,[w0,w4,w5,w6,w30,w59,w26]),(p29,[w0,w3,w5,w6,w30,w59,w27]),(p29,[w0,w3,w4,w6,w30,w28,w59]),(p29,[w0,w3,w4,w5,w30,w29,w59]),(p29,[w0,w3,w4,w5,w6,w46,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v140 : b140.all evalRecord = true := by decide +kernel

def b141 : List Record := [(p29,[w0,w3,w4,w65,w5,w6,w30]),(p8,[w3,w11,w4,w5,w6,w30,w59]),(p28,[w7,w3,w12,w5,w6,w30,w59]),(p29,[w3,w4,w12,w5,w6,w30,w59]),(p28,[w3,w4,w5,w13,w6,w30,w59]),(p28,[w3,w4,w5,w6,w14,w30,w59]),(p87,[w38,w3,w4,w5,w6,w30,w59]),(p28,[w7,w3,w4,w5,w6,w30,w61])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v141 : b141.all evalRecord = true := by decide +kernel

def b142 : List Record := [(p28,[w3,w4,w5,w6,w30,w59,w61]),(p8,[w7,w3,w4,w20,w6,w30,w59]),(p28,[w7,w4,w5,w20,w6,w30,w59]),(p8,[w7,w3,w4,w5,w21,w30,w59]),(p28,[w7,w4,w5,w6,w21,w30,w59]),(p8,[w7,w3,w4,w5,w6,w43,w59]),(p28,[w7,w4,w5,w6,w30,w43,w59]),(p86,[w7,w4,w5,w6,w30,w66])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v142 : b142.all evalRecord = true := by decide +kernel

def b143 : List Record := [(p8,[w7,w3,w4,w5,w6,w30,w66]),(p28,[w7,w4,w5,w6,w30,w59,w66]),(p27,[w7,w3,w51,w6,w30,w59]),(p8,[w7,w3,w4,w51,w6,w30,w59]),(p28,[w7,w3,w5,w51,w6,w30,w59]),(p25,[w7,w3,w5,w57,w30,w59]),(p8,[w7,w3,w4,w5,w57,w30,w59]),(p28,[w7,w3,w5,w6,w57,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v143 : b143.all evalRecord = true := by decide +kernel

def b144 : List Record := [(p28,[w7,w3,w5,w6,w30,w45,w59]),(p8,[w7,w3,w4,w5,w6,w30,w67]),(p28,[w7,w3,w5,w6,w30,w59,w67]),(p12,[w7,w3,w4,w22,w30,w59]),(p28,[w7,w3,w4,w5,w22,w30,w59]),(p28,[w7,w3,w4,w6,w22,w30,w59]),(p28,[w7,w3,w4,w5,w6,w52,w59]),(p28,[w7,w3,w4,w6,w30,w52,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v144 : b144.all evalRecord = true := by decide +kernel

def b145 : List Record := [(p28,[w7,w3,w4,w5,w6,w58,w59]),(p28,[w7,w3,w4,w5,w30,w58,w59]),(p28,[w7,w3,w4,w5,w6,w30,w71]),(p28,[w3,w4,w5,w6,w30,w59,w24]),(p28,[w7,w4,w5,w6,w30,w59,w26]),(p28,[w7,w3,w5,w6,w30,w59,w27]),(p28,[w7,w3,w4,w6,w30,w28,w59]),(p28,[w7,w3,w4,w5,w30,w29,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v145 : b145.all evalRecord = true := by decide +kernel

def b146 : List Record := [(p28,[w7,w3,w4,w5,w6,w46,w59]),(p28,[w7,w3,w4,w65,w5,w6,w30]),(none,[w7,w3,w4,w5,w6,w34,w59]),(p6,[w0,w7,w4,w5,w6,w30,w66]),(p7,[w0,w7,w3,w51,w6,w30,w59]),(p35,[w0,w7,w3,w5,w57,w30,w59]),(none,[w0,w7,w3,w4,w22,w30,w59]),(none,[w8,w3,w4,w5,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v146 : b146.all evalRecord = true := by decide +kernel

def b147 : List Record := [(p86,[w1,w9,w4,w5,w6,w30,w59]),(p27,[w1,w3,w4,w48,w6,w30,w59]),(p25,[w1,w3,w4,w5,w54,w30,w59]),(p89,[w33,w1,w3,w4,w5,w6,w59]),(p6,[w0,w1,w4,w5,w6,w30,w66]),(p7,[w0,w1,w3,w51,w6,w30,w59]),(p35,[w0,w1,w3,w5,w57,w30,w59]),(none,[w0,w1,w3,w4,w22,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v147 : b147.all evalRecord = true := by decide +kernel

def b148 : List Record := [(p90,[w36,w3,w4,w5,w6,w30,w59]),(none,[w1,w11,w4,w5,w6,w30,w59]),(none,[w1,w3,w4,w13,w6,w30,w59]),(none,[w1,w3,w4,w5,w14,w30,w59]),(p91,[w38,w1,w3,w4,w5,w6,w59]),(none,[w7,w1,w4,w5,w6,w30,w66]),(none,[w7,w1,w3,w51,w6,w30,w59]),(none,[w7,w1,w3,w5,w57,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v148 : b148.all evalRecord = true := by decide +kernel

def b149 : List Record := [(none,[w7,w1,w3,w5,w6,w45,w59]),(none,[w7,w1,w3,w4,w22,w30,w59]),(none,[w7,w1,w3,w4,w5,w6,w71]),(p80,[w7,w1,w2,w3,w4,w5,w6,w30,w59]),(p80,[w7,w8,w3,w4,w5,w6,w30,w59]),(none,[w0,w7,w8,w3,w4,w5,w6,w30,w59]),(none,[w7,w1,w8,w3,w4,w5,w6,w30,w59]),(p33,[w7,w1,w9,w4,w5,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v149 : b149.all evalRecord = true := by decide +kernel

def b150 : List Record := [(p1,[w7,w1,w3,w4,w48,w6,w30,w59]),(p5,[w7,w1,w3,w4,w5,w54,w30,w59]),(none,[w7,w1,w3,w4,w5,w6,w34,w59]),(none,[w0,w7,w1,w3,w4,w5,w6,w34,w59]),(none,[w7,w1,w3,w4,w5,w6,w30,w34,w59]),(p92,[w0,w36,w3,w4,w5,w6,w30,w59]),(p80,[w0,w7,w36,w3,w4,w5,w6,w30,w59]),(none,[w0,w1,w36,w3,w4,w5,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v150 : b150.all evalRecord = true := by decide +kernel

def b151 : List Record := [(none,[w0,w1,w11,w4,w5,w6,w30,w59]),(none,[w0,w1,w3,w4,w13,w6,w30,w59]),(none,[w0,w1,w3,w4,w5,w14,w30,w59]),(p41,[w38,w0,w7,w1,w3,w4,w5,w6,w59]),(none,[w0,w1,w3,w4,w5,w6,w39,w59]),(p33,[w0,w7,w3,w16,w5,w6,w30,w59]),(p1,[w0,w7,w3,w4,w5,w6,w30,w62]),(p80,[w0,w7,w1,w19,w5,w6,w30,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v151 : b151.all evalRecord = true := by decide +kernel

def b152 : List Record := [(none,[w0,w7,w1,w3,w19,w5,w6,w30,w59]),(none,[w0,w7,w1,w4,w19,w5,w6,w30,w59]),(none,[w0,w7,w1,w3,w4,w5,w6,w43,w59]),(none,[w0,w7,w1,w4,w5,w6,w30,w66]),(none,[w0,w7,w1,w3,w51,w6,w30,w59]),(none,[w0,w7,w1,w3,w5,w57,w30,w59]),(p7,[w0,w7,w1,w3,w5,w6,w45,w59]),(none,[w0,w7,w1,w3,w4,w5,w6,w45,w59])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v152 : b152.all evalRecord = true := by decide +kernel

def b153 : List Record := [(none,[w0,w7,w1,w3,w5,w6,w30,w45,w59]),(none,[w0,w7,w1,w3,w4,w22,w30,w59]),(none,[w0,w7,w1,w3,w4,w5,w22,w30,w59]),(none,[w0,w7,w1,w3,w4,w6,w22,w30,w59]),(none,[w0,w7,w1,w3,w4,w5,w6,w52,w59]),(p80,[w0,w7,w1,w3,w4,w6,w30,w63]),(p35,[w0,w7,w1,w3,w4,w5,w6,w30,w63]),(p80,[w0,w7,w1,w3,w4,w6,w30,w59,w63])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v153 : b153.all evalRecord = true := by decide +kernel

def b154 : List Record := [(none,[w0,w7,w1,w3,w4,w5,w6,w58,w59]),(p65,[w0,w7,w1,w3,w4,w5,w30,w64]),(p7,[w0,w7,w1,w3,w4,w5,w6,w30,w64]),(none,[w0,w7,w1,w3,w4,w5,w30,w59,w64]),(p6,[w0,w7,w1,w3,w4,w5,w6,w71]),(none,[w0,w7,w1,w3,w4,w5,w6,w30,w71]),(none,[w0,w7,w1,w3,w4,w5,w6,w59,w71]),(p93,[w74,w75,w76,w77,w78,w79,w80])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v154 : b154.all evalRecord = true := by decide +kernel

def b155 : List Record := [(p94,[w81,w75,w76,w77,w78,w79,w80]),(p93,[w74,w81,w82,w77,w78,w79,w80]),(p93,[w81,w76,w82,w77,w78,w79,w80]),(p93,[w74,w81,w76,w83,w78,w79,w80]),(p93,[w81,w76,w77,w78,w84,w79,w80]),(p93,[w74,w81,w76,w77,w78,w85,w80]),(p93,[w81,w76,w77,w78,w79,w85,w80]),(p95,[w74,w86,w77,w78,w79,w80])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v155 : b155.all evalRecord = true := by decide +kernel

def b156 : List Record := [(p94,[w74,w81,w86,w77,w78,w79,w80]),(p93,[w74,w76,w86,w77,w78,w79,w80]),(p96,[w74,w76,w77,w87,w79,w80]),(p94,[w74,w81,w76,w77,w87,w79,w80]),(p93,[w74,w76,w77,w78,w87,w79,w80]),(p97,[w74,w81,w76,w77,w78,w88,w80]),(p97,[w74,w76,w77,w78,w79,w88,w80]),(p94,[w74,w81,w76,w77,w78,w79,w89])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v156 : b156.all evalRecord = true := by decide +kernel

def b157 : List Record := [(p98,[w74,w81,w77,w90,w79,w80]),(p93,[w74,w81,w76,w77,w90,w79,w80]),(p93,[w74,w81,w77,w78,w90,w79,w80]),(p99,[w74,w81,w76,w77,w78,w91,w80]),(p99,[w74,w81,w77,w78,w79,w91,w80]),(p93,[w74,w81,w76,w77,w78,w79,w92]),(p100,[w74,w81,w76,w77,w93,w79,w80]),(p93,[w74,w81,w76,w78,w93,w79,w80])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v157 : b157.all evalRecord = true := by decide +kernel

def b158 : List Record := [(p101,[w74,w81,w76,w77,w78,w94,w80]),(p102,[w74,w81,w76,w77,w78,w79,w95]),(p102,[w74,w81,w76,w78,w79,w80,w95]),(p93,[w74,w81,w76,w77,w79,w96,w80]),(p103,[w74,w81,w76,w77,w78,w79,w97]),(p103,[w74,w81,w76,w77,w79,w80,w97]),(p93,[w81,w76,w77,w78,w79,w80,w98]),(p93,[w74,w76,w77,w78,w79,w80,w99])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v158 : b158.all evalRecord = true := by decide +kernel

def b159 : List Record := [(p93,[w74,w81,w77,w78,w79,w80,w100]),(p93,[w74,w81,w76,w78,w79,w80,w101]),(p93,[w74,w81,w76,w77,w79,w80,w102]),(p93,[w74,w81,w76,w77,w78,w80,w103]),(p93,[w74,w81,w76,w77,w78,w79,w104]),(p103,[w74,w75,w76,w77,w78,w79,w105]),(p103,[w81,w75,w76,w77,w78,w79,w105]),(p103,[w74,w81,w82,w77,w78,w79,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v159 : b159.all evalRecord = true := by decide +kernel

def b160 : List Record := [(p103,[w81,w76,w82,w77,w78,w79,w105]),(p104,[w81,w76,w77,w84,w79,w105]),(p103,[w74,w81,w76,w77,w84,w79,w105]),(p102,[w81,w76,w77,w78,w84,w79,w105]),(p103,[w74,w81,w76,w77,w78,w85,w105]),(p102,[w81,w76,w77,w78,w79,w85,w105]),(p103,[w81,w76,w77,w78,w79,w105,w106]),(p95,[w74,w86,w77,w78,w79,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v160 : b160.all evalRecord = true := by decide +kernel

def b161 : List Record := [(p103,[w74,w81,w86,w77,w78,w79,w105]),(p103,[w74,w76,w86,w77,w78,w79,w105]),(p105,[w74,w76,w77,w87,w79,w105]),(p103,[w74,w81,w76,w77,w87,w79,w105]),(p102,[w74,w76,w77,w78,w87,w79,w105]),(p103,[w74,w81,w76,w77,w78,w88,w105]),(p102,[w74,w76,w77,w78,w79,w88,w105]),(p103,[w74,w81,w76,w77,w78,w79,w107])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v161 : b161.all evalRecord = true := by decide +kernel

def b162 : List Record := [(p104,[w74,w81,w77,w90,w79,w105]),(p103,[w74,w81,w76,w77,w90,w79,w105]),(p102,[w74,w81,w77,w78,w90,w79,w105]),(p103,[w74,w81,w76,w77,w78,w91,w105]),(p102,[w74,w81,w77,w78,w79,w91,w105]),(p103,[w74,w81,w76,w77,w78,w79,w108]),(p103,[w74,w81,w76,w77,w93,w79,w105]),(p102,[w74,w81,w76,w78,w93,w79,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v162 : b162.all evalRecord = true := by decide +kernel

def b163 : List Record := [(p106,[w74,w81,w76,w78,w94,w105]),(p103,[w74,w81,w76,w77,w78,w94,w105]),(p102,[w74,w81,w76,w78,w79,w94,w105]),(p103,[w74,w81,w76,w77,w78,w79,w109]),(p103,[w74,w81,w76,w78,w79,w105,w109]),(p102,[w74,w81,w76,w77,w78,w79,w110]),(p103,[w74,w81,w76,w77,w79,w105,w110]),(p103,[w74,w81,w76,w77,w78,w105,w111])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v163 : b163.all evalRecord = true := by decide +kernel

def b164 : List Record := [(p103,[w81,w76,w77,w78,w79,w105,w98]),(p103,[w74,w76,w77,w78,w79,w105,w99]),(p103,[w74,w81,w77,w78,w79,w105,w100]),(p103,[w74,w81,w76,w78,w79,w105,w101]),(p103,[w74,w81,w76,w77,w79,w105,w102]),(p103,[w74,w81,w76,w77,w78,w105,w103]),(p103,[w74,w81,w76,w77,w78,w79,w112]),(p103,[w74,w75,w76,w77,w79,w80,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v164 : b164.all evalRecord = true := by decide +kernel

def b165 : List Record := [(p103,[w81,w75,w76,w77,w79,w80,w105]),(p103,[w74,w81,w82,w77,w79,w80,w105]),(p103,[w81,w76,w82,w77,w79,w80,w105]),(p107,[w74,w81,w76,w77,w85,w80,w105]),(p107,[w81,w76,w77,w79,w85,w80,w105]),(p103,[w74,w81,w76,w77,w79,w113,w105]),(p103,[w81,w76,w77,w79,w80,w105,w106]),(p108,[w74,w86,w77,w79,w80,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v165 : b165.all evalRecord = true := by decide +kernel

def b166 : List Record := [(p103,[w74,w81,w86,w77,w79,w80,w105]),(p103,[w74,w76,w86,w77,w79,w80,w105]),(p109,[w74,w81,w76,w77,w88,w80,w105]),(p109,[w74,w76,w77,w79,w88,w80,w105]),(p103,[w74,w81,w76,w77,w79,w89,w105]),(p103,[w74,w81,w76,w77,w79,w80,w107]),(p110,[w74,w81,w76,w77,w91,w80,w105]),(p110,[w74,w81,w77,w79,w91,w80,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v166 : b166.all evalRecord = true := by decide +kernel

def b167 : List Record := [(p103,[w74,w81,w76,w77,w79,w92,w105]),(p103,[w74,w81,w76,w77,w79,w80,w108]),(p103,[w74,w81,w76,w77,w94,w80,w105]),(p103,[w74,w81,w76,w77,w79,w95,w105]),(p102,[w74,w81,w76,w79,w80,w95,w105]),(p103,[w74,w81,w76,w77,w79,w80,w109]),(p103,[w74,w81,w76,w79,w80,w105,w109]),(p111,[w74,w81,w76,w77,w80,w111])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v167 : b167.all evalRecord = true := by decide +kernel

def b168 : List Record := [(p112,[w74,w81,w76,w77,w79,w80,w111]),(p103,[w74,w81,w76,w77,w80,w105,w111]),(p113,[w74,w81,w76,w77,w79,w80,w114]),(p103,[w74,w81,w76,w77,w79,w105,w114]),(p103,[w81,w76,w77,w79,w80,w105,w98]),(p103,[w74,w76,w77,w79,w80,w105,w99]),(p103,[w74,w81,w77,w79,w80,w105,w100]),(p103,[w74,w81,w76,w79,w80,w105,w101])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v168 : b168.all evalRecord = true := by decide +kernel

def b169 : List Record := [(p103,[w74,w81,w76,w77,w80,w105,w103]),(p103,[w74,w81,w76,w77,w79,w105,w104]),(p103,[w74,w81,w76,w77,w79,w80,w112]),(p114,[w74,w75,w76,w78,w79,w80,w105]),(p102,[w81,w75,w76,w78,w79,w80,w105]),(p114,[w74,w81,w82,w78,w79,w80,w105]),(p102,[w81,w76,w82,w78,w79,w80,w105]),(p102,[w81,w76,w78,w84,w79,w80,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v169 : b169.all evalRecord = true := by decide +kernel

def b170 : List Record := [(p107,[w74,w81,w76,w78,w85,w80,w105]),(p107,[w81,w76,w78,w79,w85,w80,w105]),(p115,[w81,w76,w78,w79,w80,w106]),(p114,[w74,w81,w76,w78,w79,w80,w106]),(p102,[w81,w76,w78,w79,w80,w105,w106]),(p108,[w74,w86,w78,w79,w80,w105]),(p102,[w74,w81,w86,w78,w79,w80,w105]),(p102,[w74,w76,w86,w78,w79,w80,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v170 : b170.all evalRecord = true := by decide +kernel

def b171 : List Record := [(p102,[w74,w76,w78,w87,w79,w80,w105]),(p109,[w74,w81,w76,w78,w88,w80,w105]),(p109,[w74,w76,w78,w79,w88,w80,w105]),(p102,[w74,w81,w78,w90,w79,w80,w105]),(p110,[w74,w81,w76,w78,w91,w80,w105]),(p110,[w74,w81,w78,w79,w91,w80,w105]),(p103,[w74,w81,w76,w78,w79,w97,w105]),(p103,[w74,w81,w76,w79,w80,w97,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v171 : b171.all evalRecord = true := by decide +kernel

def b172 : List Record := [(p102,[w74,w81,w76,w78,w79,w80,w110]),(p102,[w74,w81,w76,w79,w80,w105,w110]),(p102,[w74,w81,w76,w78,w79,w115,w105]),(p102,[w74,w81,w76,w78,w80,w105,w111]),(p93,[w74,w81,w76,w78,w79,w80,w114]),(p102,[w74,w81,w76,w78,w79,w105,w114]),(p102,[w81,w76,w78,w79,w80,w105,w98]),(p102,[w74,w76,w78,w79,w80,w105,w99])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v172 : b172.all evalRecord = true := by decide +kernel

def b173 : List Record := [(p102,[w74,w81,w78,w79,w80,w105,w100]),(p102,[w74,w81,w76,w79,w80,w105,w102]),(p102,[w74,w81,w76,w78,w80,w105,w103]),(p102,[w74,w81,w76,w78,w79,w105,w104]),(p102,[w74,w81,w76,w78,w79,w80,w112]),(p116,[w81,w76,w77,w84,w79,w80,w105]),(p105,[w81,w76,w77,w78,w79,w80,w106]),(none,[w74,w86,w77,w78,w79,w80,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v173 : b173.all evalRecord = true := by decide +kernel

def b174 : List Record := [(none,[w74,w76,w77,w87,w79,w80,w105]),(none,[w74,w81,w77,w90,w79,w80,w105]),(p111,[w74,w81,w76,w78,w94,w80,w105]),(p117,[w74,w81,w76,w77,w78,w80,w111]),(p97,[w74,w75,w76,w77,w78,w80,w116]),(p99,[w81,w75,w76,w77,w78,w80,w116]),(p97,[w74,w81,w82,w77,w78,w80,w116]),(p97,[w81,w76,w82,w77,w78,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v174 : b174.all evalRecord = true := by decide +kernel

def b175 : List Record := [(p97,[w74,w81,w76,w83,w78,w80,w116]),(p97,[w81,w76,w77,w78,w80,w113,w116]),(p97,[w74,w81,w76,w77,w78,w80,w117]),(p97,[w81,w76,w77,w78,w80,w116,w117]),(p118,[w74,w86,w77,w78,w80,w116]),(p99,[w74,w81,w86,w77,w78,w80,w116]),(p97,[w74,w76,w86,w77,w78,w80,w116]),(p99,[w74,w81,w76,w77,w87,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v175 : b175.all evalRecord = true := by decide +kernel

def b176 : List Record := [(p119,[w74,w76,w77,w78,w89,w116]),(p99,[w74,w81,w76,w77,w78,w89,w116]),(p97,[w74,w76,w77,w78,w80,w89,w116]),(p99,[w74,w81,w76,w77,w78,w80,w118]),(p97,[w74,w76,w77,w78,w80,w116,w118]),(p97,[w74,w81,w76,w77,w90,w80,w116]),(p98,[w74,w81,w77,w78,w92,w116]),(p97,[w74,w81,w76,w77,w78,w92,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v176 : b176.all evalRecord = true := by decide +kernel

def b177 : List Record := [(p97,[w74,w81,w77,w78,w80,w92,w116]),(p97,[w74,w81,w76,w77,w78,w80,w119]),(p97,[w74,w81,w77,w78,w80,w116,w119]),(p107,[w74,w81,w76,w77,w93,w80,w116]),(p107,[w74,w81,w76,w78,w93,w80,w116]),(p101,[w74,w81,w76,w77,w78,w95,w116]),(p97,[w74,w81,w76,w78,w80,w95,w116]),(p100,[w74,w81,w76,w77,w78,w80,w120])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v177 : b177.all evalRecord = true := by decide +kernel

def b178 : List Record := [(p97,[w74,w81,w76,w77,w78,w97,w116]),(p97,[w74,w81,w76,w77,w80,w97,w116]),(p97,[w74,w81,w76,w77,w78,w116,w121]),(p97,[w81,w76,w77,w78,w80,w116,w98]),(p97,[w74,w76,w77,w78,w80,w116,w99]),(p97,[w74,w81,w77,w78,w80,w116,w100]),(p97,[w74,w81,w76,w78,w80,w116,w101]),(p97,[w74,w81,w76,w77,w80,w116,w102])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v178 : b178.all evalRecord = true := by decide +kernel

def b179 : List Record := [(p97,[w74,w81,w76,w77,w78,w104,w116]),(p97,[w74,w81,w76,w77,w78,w122,w80]),(p120,[w31,w74,w77,w78,w79,w80,w116]),(p121,[w83,w78,w79,w80,w116]),(p122,[w74,w83,w78,w79,w80,w116]),(none,[w77,w83,w78,w79,w80,w116]),(none,[w74,w77,w83,w78,w79,w80,w116]),(p120,[w53,w74,w77,w78,w79,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v179 : b179.all evalRecord = true := by decide +kernel

def b180 : List Record := [(p122,[w77,w78,w84,w79,w80,w116]),(p120,[w74,w77,w78,w84,w79,w80,w116]),(p122,[w74,w77,w78,w85,w80,w116]),(p118,[w77,w78,w79,w85,w80,w116]),(p123,[w74,w77,w78,w79,w85,w80,w116]),(p120,[w47,w74,w77,w78,w79,w80,w116]),(p124,[w77,w78,w79,w80,w113,w116]),(p120,[w74,w77,w78,w79,w80,w113,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v180 : b180.all evalRecord = true := by decide +kernel

def b181 : List Record := [(p122,[w74,w77,w78,w79,w80,w117]),(p95,[w77,w78,w79,w80,w116,w117]),(p120,[w74,w77,w78,w79,w80,w116,w117]),(p124,[w74,w77,w93,w79,w80,w116]),(p125,[w74,w78,w93,w79,w80,w116]),(p122,[w74,w77,w78,w93,w79,w80,w116]),(p123,[w40,w74,w77,w78,w79,w80,w116]),(none,[w74,w77,w78,w79,w94,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v181 : b181.all evalRecord = true := by decide +kernel

def b182 : List Record := [(p122,[w74,w77,w78,w79,w95,w116]),(p126,[w74,w78,w79,w80,w95,w116]),(p124,[w74,w77,w78,w79,w80,w95,w116]),(p120,[w68,w74,w77,w78,w79,w80,w116]),(none,[w74,w77,w78,w79,w80,w116,w120]),(p120,[w74,w77,w44,w78,w79,w80,w116]),(p124,[w74,w77,w79,w96,w80,w116]),(p123,[w74,w77,w78,w79,w96,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v182 : b182.all evalRecord = true := by decide +kernel

def b183 : List Record := [(p122,[w74,w77,w78,w79,w97,w116]),(p124,[w74,w77,w79,w80,w97,w116]),(p120,[w74,w77,w78,w79,w80,w97,w116]),(p120,[w69,w74,w77,w78,w79,w80,w116]),(p122,[w74,w77,w78,w79,w80,w123]),(p120,[w74,w77,w78,w79,w80,w116,w123]),(p120,[w56,w74,w77,w78,w79,w80,w116]),(p124,[w74,w77,w78,w80,w115,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v183 : b183.all evalRecord = true := by decide +kernel

def b184 : List Record := [(p123,[w74,w77,w78,w79,w80,w115,w116]),(p124,[w74,w77,w78,w79,w80,w124]),(p122,[w74,w77,w78,w80,w116,w124]),(none,[w74,w77,w78,w79,w80,w116,w124]),(p120,[w74,w77,w78,w79,w73,w80,w116]),(p122,[w74,w77,w78,w79,w116,w121]),(p120,[w74,w77,w78,w79,w80,w116,w121]),(p122,[w77,w78,w79,w80,w116,w98])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v184 : b184.all evalRecord = true := by decide +kernel

def b185 : List Record := [(p120,[w74,w77,w78,w79,w80,w116,w98]),(p122,[w74,w78,w79,w80,w116,w101]),(none,[w74,w77,w78,w79,w80,w116,w101]),(p122,[w74,w77,w79,w80,w116,w102]),(p120,[w74,w77,w78,w79,w80,w116,w102]),(p127,[w74,w77,w78,w80,w116,w103]),(p123,[w74,w77,w78,w79,w80,w116,w103]),(p124,[w74,w77,w78,w79,w104,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v185 : b185.all evalRecord = true := by decide +kernel

def b186 : List Record := [(p120,[w74,w77,w78,w79,w80,w104,w116]),(p127,[w74,w77,w78,w79,w122,w80]),(p120,[w74,w77,w78,w79,w122,w80,w116]),(p99,[w74,w75,w77,w78,w79,w80,w116]),(p99,[w81,w75,w77,w78,w79,w80,w116]),(p106,[w81,w83,w78,w79,w80,w116]),(p99,[w74,w81,w83,w78,w79,w80,w116]),(none,[w81,w77,w83,w78,w79,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v186 : b186.all evalRecord = true := by decide +kernel

def b187 : List Record := [(p99,[w81,w77,w78,w84,w79,w80,w116]),(p99,[w74,w81,w77,w78,w85,w80,w116]),(p94,[w81,w77,w78,w79,w85,w80,w116]),(p99,[w81,w77,w78,w79,w80,w113,w116]),(p99,[w74,w81,w77,w78,w79,w80,w117]),(p99,[w81,w77,w78,w79,w80,w116,w117]),(p128,[w74,w35,w77,w78,w79,w80,w116]),(none,[w74,w77,w125,w78,w79,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v187 : b187.all evalRecord = true := by decide +kernel

def b188 : List Record := [(p120,[w49,w74,w77,w78,w79,w80,w116]),(p124,[w74,w77,w87,w79,w80,w116]),(p99,[w74,w81,w77,w87,w79,w80,w116]),(p99,[w74,w77,w78,w87,w79,w80,w116]),(p97,[w74,w81,w77,w78,w88,w80,w116]),(p97,[w74,w77,w78,w79,w88,w80,w116]),(p120,[w32,w74,w77,w78,w79,w80,w116]),(p111,[w74,w77,w78,w79,w89,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v188 : b188.all evalRecord = true := by decide +kernel

def b189 : List Record := [(p99,[w74,w81,w77,w78,w79,w89,w116]),(p99,[w74,w77,w78,w79,w80,w89,w116]),(p99,[w74,w81,w77,w78,w79,w80,w118]),(p99,[w74,w77,w78,w79,w80,w116,w118]),(p110,[w74,w81,w77,w93,w79,w80,w116]),(p110,[w74,w81,w78,w93,w79,w80,w116]),(p129,[w74,w81,w77,w78,w79,w95,w116]),(p99,[w74,w81,w78,w79,w80,w95,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v189 : b189.all evalRecord = true := by decide +kernel

def b190 : List Record := [(p94,[w74,w81,w77,w79,w96,w80,w116]),(p99,[w74,w81,w77,w78,w79,w97,w116]),(p99,[w74,w81,w77,w79,w80,w97,w116]),(p99,[w74,w81,w77,w78,w79,w80,w123]),(p99,[w74,w81,w77,w78,w80,w115,w116]),(p94,[w74,w81,w77,w78,w79,w80,w124]),(p99,[w74,w81,w77,w78,w80,w116,w124]),(p99,[w74,w81,w77,w78,w79,w116,w121])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v190 : b190.all evalRecord = true := by decide +kernel

def b191 : List Record := [(p99,[w81,w77,w78,w79,w80,w116,w98]),(p99,[w74,w77,w78,w79,w80,w116,w99]),(p99,[w74,w81,w78,w79,w80,w116,w101]),(p99,[w74,w81,w77,w79,w80,w116,w102]),(p99,[w74,w81,w77,w78,w80,w116,w103]),(p99,[w74,w81,w77,w78,w79,w104,w116]),(p99,[w74,w81,w77,w78,w79,w122,w80]),(p97,[w74,w82,w77,w78,w79,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v191 : b191.all evalRecord = true := by decide +kernel

def b192 : List Record := [(p97,[w76,w82,w77,w78,w79,w80,w116]),(p117,[w76,w83,w78,w79,w80,w116]),(p97,[w74,w76,w83,w78,w79,w80,w116]),(none,[w76,w77,w83,w78,w79,w80,w116]),(p97,[w76,w77,w78,w84,w79,w80,w116]),(p97,[w74,w76,w77,w78,w85,w80,w116]),(p93,[w76,w77,w78,w79,w85,w80,w116]),(p97,[w76,w77,w78,w79,w80,w113,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v192 : b192.all evalRecord = true := by decide +kernel

def b193 : List Record := [(p97,[w74,w76,w77,w78,w79,w80,w117]),(p97,[w76,w77,w78,w79,w80,w116,w117]),(p130,[w74,w42,w77,w78,w79,w80,w116]),(none,[w74,w77,w126,w78,w79,w80,w116]),(p120,[w38,w74,w77,w78,w79,w80,w116]),(p124,[w74,w77,w90,w79,w80,w116]),(p97,[w74,w76,w77,w90,w79,w80,w116]),(p97,[w74,w77,w78,w90,w79,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v193 : b193.all evalRecord = true := by decide +kernel

def b194 : List Record := [(p97,[w74,w76,w77,w78,w91,w80,w116]),(p99,[w74,w77,w78,w79,w91,w80,w116]),(p120,[w37,w74,w77,w78,w79,w80,w116]),(p122,[w74,w77,w78,w79,w92,w116]),(p97,[w74,w76,w77,w78,w79,w92,w116]),(p97,[w74,w77,w78,w79,w80,w92,w116]),(p97,[w74,w76,w77,w78,w79,w80,w119]),(p97,[w74,w77,w78,w79,w80,w116,w119])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v194 : b194.all evalRecord = true := by decide +kernel

def b195 : List Record := [(p109,[w74,w76,w77,w93,w79,w80,w116]),(p109,[w74,w76,w78,w93,w79,w80,w116]),(p114,[w74,w76,w77,w78,w79,w95,w116]),(p97,[w74,w76,w78,w79,w80,w95,w116]),(p93,[w74,w76,w77,w79,w96,w80,w116]),(p97,[w74,w76,w77,w78,w79,w97,w116]),(p97,[w74,w76,w77,w79,w80,w97,w116]),(p97,[w74,w76,w77,w78,w79,w80,w123])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v195 : b195.all evalRecord = true := by decide +kernel

def b196 : List Record := [(p97,[w74,w76,w77,w78,w80,w115,w116]),(p93,[w74,w76,w77,w78,w79,w80,w124]),(p97,[w74,w76,w77,w78,w80,w116,w124]),(p97,[w74,w76,w77,w78,w79,w116,w121]),(p97,[w76,w77,w78,w79,w80,w116,w98]),(p97,[w74,w77,w78,w79,w80,w116,w100]),(p97,[w74,w76,w78,w79,w80,w116,w101]),(p97,[w74,w76,w77,w79,w80,w116,w102])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v196 : b196.all evalRecord = true := by decide +kernel

def b197 : List Record := [(p97,[w74,w76,w77,w78,w80,w116,w103]),(p97,[w74,w76,w77,w78,w79,w104,w116]),(p97,[w74,w76,w77,w78,w79,w122,w80]),(p131,[w86,w77,w78,w79,w80,w116]),(p119,[w81,w86,w77,w78,w79,w80,w116]),(p132,[w76,w86,w77,w78,w79,w80,w116]),(p132,[w76,w77,w125,w78,w79,w80,w116]),(p133,[w76,w77,w87,w79,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v197 : b197.all evalRecord = true := by decide +kernel

def b198 : List Record := [(p119,[w81,w76,w77,w87,w79,w80,w116]),(p115,[w76,w77,w78,w87,w79,w80,w116]),(p97,[w81,w76,w77,w78,w88,w80,w116]),(p97,[w76,w77,w78,w79,w88,w80,w116]),(p134,[w76,w77,w78,w79,w89,w116]),(p119,[w81,w76,w77,w78,w79,w89,w116]),(p132,[w76,w77,w78,w79,w80,w89,w116]),(p93,[w81,w76,w77,w78,w79,w80,w118])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v198 : b198.all evalRecord = true := by decide +kernel

def b199 : List Record := [(p93,[w76,w77,w78,w79,w80,w116,w118]),(p119,[w81,w77,w126,w78,w79,w80,w116]),(p104,[w81,w77,w90,w79,w80,w116]),(p132,[w81,w76,w77,w90,w79,w80,w116]),(p115,[w81,w77,w78,w90,w79,w80,w116]),(p99,[w81,w76,w77,w78,w91,w80,w116]),(p99,[w81,w77,w78,w79,w91,w80,w116]),(p135,[w81,w77,w78,w79,w92,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v199 : b199.all evalRecord = true := by decide +kernel

def b200 : List Record := [(p132,[w81,w76,w77,w78,w79,w92,w116]),(p132,[w81,w77,w78,w79,w80,w92,w116]),(p94,[w81,w76,w77,w78,w79,w80,w119]),(p94,[w81,w77,w78,w79,w80,w116,w119]),(p107,[w81,w76,w77,w93,w79,w80,w116]),(p107,[w81,w76,w78,w93,w79,w80,w116]),(p102,[w81,w76,w77,w78,w79,w95,w116]),(p102,[w81,w76,w78,w79,w80,w95,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v200 : b200.all evalRecord = true := by decide +kernel

def b201 : List Record := [(p115,[w81,w76,w77,w79,w96,w80,w116]),(p136,[w81,w76,w77,w78,w79,w97,w116]),(p136,[w81,w76,w77,w79,w80,w97,w116]),(p115,[w81,w76,w77,w78,w79,w80,w123]),(p132,[w81,w76,w77,w78,w80,w115,w116]),(p137,[w81,w76,w77,w78,w79,w80,w124]),(p137,[w81,w76,w77,w78,w80,w116,w124]),(p132,[w81,w76,w77,w78,w79,w116,w121])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v201 : b201.all evalRecord = true := by decide +kernel

def b202 : List Record := [(p132,[w76,w77,w78,w79,w80,w116,w99]),(p119,[w81,w77,w78,w79,w80,w116,w100]),(p132,[w81,w76,w78,w79,w80,w116,w101]),(p132,[w81,w76,w77,w79,w80,w116,w102]),(p138,[w81,w76,w77,w78,w80,w116,w103]),(p115,[w81,w76,w77,w78,w79,w104,w116]),(p139,[w81,w76,w77,w78,w79,w122,w80]),(p106,[w81,w76,w83,w78,w79,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v202 : b202.all evalRecord = true := by decide +kernel

def b203 : List Record := [(none,[w81,w76,w77,w83,w78,w79,w80,w116]),(none,[w74,w86,w77,w78,w79,w80,w116]),(p101,[w74,w76,w77,w125,w78,w79,w80,w116]),(none,[w74,w76,w77,w87,w79,w80,w116]),(none,[w74,w76,w77,w78,w79,w89,w116]),(p140,[w74,w81,w77,w126,w78,w79,w80,w116]),(none,[w74,w81,w77,w90,w79,w80,w116]),(none,[w74,w81,w77,w78,w79,w92,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v203 : b203.all evalRecord = true := by decide +kernel

def b204 : List Record := [(p97,[w74,w81,w76,w77,w78,w94,w80,w116]),(p93,[w74,w81,w76,w77,w78,w79,w80,w120]),(p111,[w74,w81,w76,w77,w96,w80,w116]),(p140,[w74,w81,w76,w77,w78,w79,w121]),(p137,[w74,w81,w76,w77,w78,w79,w80,w116,w101]),(p103,[w74,w75,w76,w77,w78,w105,w116]),(p103,[w81,w75,w76,w77,w78,w105,w116]),(p103,[w74,w81,w82,w77,w78,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v204 : b204.all evalRecord = true := by decide +kernel

def b205 : List Record := [(p103,[w81,w76,w82,w77,w78,w105,w116]),(p103,[w74,w81,w76,w77,w84,w105,w116]),(p103,[w81,w76,w77,w78,w105,w106,w116]),(p103,[w74,w81,w76,w77,w78,w105,w117]),(p102,[w81,w76,w77,w78,w105,w116,w117]),(p141,[w74,w86,w77,w78,w105,w116]),(p103,[w74,w81,w86,w77,w78,w105,w116]),(p103,[w74,w76,w86,w77,w78,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v205 : b205.all evalRecord = true := by decide +kernel

def b206 : List Record := [(p103,[w74,w81,w76,w77,w87,w105,w116]),(p103,[w74,w81,w76,w77,w78,w107,w116]),(p103,[w74,w81,w76,w77,w78,w105,w118]),(p114,[w74,w76,w77,w78,w105,w116,w118]),(p103,[w74,w81,w76,w77,w90,w105,w116]),(p103,[w74,w81,w76,w77,w78,w108,w116]),(p103,[w74,w81,w76,w77,w78,w105,w119]),(p129,[w74,w81,w77,w78,w105,w116,w119])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v206 : b206.all evalRecord = true := by decide +kernel

def b207 : List Record := [(p107,[w74,w81,w76,w77,w93,w105,w116]),(p107,[w74,w81,w76,w78,w93,w105,w116]),(p97,[w74,w81,w76,w77,w78,w109,w116]),(p97,[w74,w81,w76,w78,w105,w109,w116]),(p103,[w74,w81,w76,w77,w78,w105,w120]),(p142,[w74,w81,w76,w77,w78,w110,w116]),(p103,[w74,w81,w76,w77,w105,w110,w116]),(p140,[w74,w81,w76,w77,w78,w127])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v207 : b207.all evalRecord = true := by decide +kernel

def b208 : List Record := [(p103,[w74,w81,w76,w77,w78,w105,w127]),(p143,[w74,w81,w76,w77,w78,w116,w127]),(p103,[w81,w76,w77,w78,w105,w116,w98]),(p103,[w74,w76,w77,w78,w105,w116,w99]),(p103,[w74,w81,w77,w78,w105,w116,w100]),(p103,[w74,w81,w76,w78,w105,w116,w101]),(p103,[w74,w81,w76,w77,w105,w116,w102]),(p103,[w74,w81,w76,w77,w78,w112,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v208 : b208.all evalRecord = true := by decide +kernel

def b209 : List Record := [(p103,[w74,w81,w76,w77,w78,w122,w105]),(p144,[w31,w74,w77,w78,w79,w105,w116]),(p121,[w77,w83,w78,w79,w105,w116]),(p145,[w74,w77,w83,w78,w79,w105,w116]),(p144,[w53,w74,w77,w78,w79,w105,w116]),(p146,[w77,w84,w79,w105,w116]),(p108,[w74,w77,w84,w79,w105,w116]),(p122,[w77,w78,w84,w79,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v209 : b209.all evalRecord = true := by decide +kernel

def b210 : List Record := [(p144,[w74,w77,w78,w84,w79,w105,w116]),(p108,[w74,w77,w78,w85,w105,w116]),(none,[w77,w78,w79,w85,w105,w116]),(p144,[w74,w77,w78,w79,w85,w105,w116]),(p146,[w33,w77,w78,w79,w105,w116]),(p144,[w33,w74,w77,w78,w79,w105,w116]),(p144,[w74,w77,w78,w79,w105,w106,w116]),(p147,[w74,w77,w78,w79,w105,w117])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v210 : b210.all evalRecord = true := by decide +kernel

def b211 : List Record := [(p121,[w77,w78,w79,w105,w116,w117]),(p148,[w74,w77,w78,w79,w105,w116,w117]),(none,[w74,w77,w93,w79,w105,w116]),(p122,[w74,w78,w93,w79,w105,w116]),(p122,[w74,w77,w78,w93,w79,w105,w116]),(p144,[w40,w74,w77,w78,w79,w105,w116]),(p108,[w74,w78,w79,w94,w105,w116]),(none,[w74,w77,w78,w79,w94,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v211 : b211.all evalRecord = true := by decide +kernel

def b212 : List Record := [(none,[w74,w77,w78,w79,w109,w116]),(p126,[w74,w78,w79,w105,w109,w116]),(p145,[w74,w77,w78,w79,w105,w109,w116]),(p148,[w68,w74,w77,w78,w79,w105,w116]),(none,[w74,w77,w78,w79,w105,w116,w120]),(p144,[w74,w77,w44,w78,w79,w105,w116]),(p144,[w74,w77,w78,w79,w96,w105,w116]),(p122,[w74,w77,w78,w79,w110,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v212 : b212.all evalRecord = true := by decide +kernel

def b213 : List Record := [(p108,[w74,w77,w79,w105,w110,w116]),(p144,[w74,w77,w78,w79,w105,w110,w116]),(p144,[w69,w74,w77,w78,w79,w105,w116]),(p122,[w74,w77,w78,w79,w105,w123]),(p149,[w74,w77,w78,w79,w105,w116,w123]),(p144,[w74,w77,w78,w72,w79,w105,w116]),(p144,[w74,w77,w78,w79,w105,w111,w116]),(p145,[w74,w77,w78,w79,w105,w124])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v213 : b213.all evalRecord = true := by decide +kernel

def b214 : List Record := [(none,[w74,w77,w78,w105,w116,w124]),(none,[w74,w77,w78,w79,w105,w116,w124]),(p144,[w74,w77,w78,w79,w70,w105,w116]),(none,[w74,w77,w78,w79,w116,w127]),(p148,[w74,w77,w78,w79,w105,w116,w127]),(p108,[w77,w78,w79,w105,w116,w98]),(p144,[w74,w77,w78,w79,w105,w116,w98]),(none,[w74,w78,w79,w105,w116,w101])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v214 : b214.all evalRecord = true := by decide +kernel

def b215 : List Record := [(p145,[w74,w77,w78,w79,w105,w116,w101]),(p122,[w74,w77,w79,w105,w116,w102]),(p144,[w74,w77,w78,w79,w105,w116,w102]),(p122,[w74,w77,w78,w105,w116,w103]),(p144,[w74,w77,w78,w79,w105,w116,w103]),(p108,[w74,w77,w78,w79,w112,w116]),(p144,[w74,w77,w78,w79,w112,w105,w116]),(none,[w74,w77,w78,w79,w122,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v215 : b215.all evalRecord = true := by decide +kernel

def b216 : List Record := [(p148,[w74,w77,w78,w79,w122,w105,w116]),(p129,[w74,w75,w77,w78,w79,w105,w116]),(p129,[w81,w75,w77,w78,w79,w105,w116]),(p150,[w81,w77,w83,w78,w79,w105,w116]),(p151,[w81,w77,w84,w79,w105,w116]),(p129,[w74,w81,w77,w84,w79,w105,w116]),(p129,[w81,w77,w78,w84,w79,w105,w116]),(p129,[w74,w81,w77,w78,w85,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v216 : b216.all evalRecord = true := by decide +kernel

def b217 : List Record := [(p129,[w81,w77,w78,w79,w85,w105,w116]),(p152,[w33,w81,w77,w78,w79,w105,w116]),(p102,[w74,w81,w77,w78,w79,w105,w117]),(p102,[w81,w77,w78,w79,w105,w116,w117]),(p153,[w74,w35,w77,w78,w79,w105,w116]),(p150,[w74,w77,w125,w78,w79,w105,w116]),(p144,[w49,w74,w77,w78,w79,w105,w116]),(p140,[w74,w77,w87,w79,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v217 : b217.all evalRecord = true := by decide +kernel

def b218 : List Record := [(p129,[w74,w81,w77,w87,w79,w105,w116]),(p129,[w74,w77,w78,w87,w79,w105,w116]),(p129,[w74,w81,w77,w78,w88,w105,w116]),(p129,[w74,w77,w78,w79,w88,w105,w116]),(p144,[w55,w74,w77,w78,w79,w105,w116]),(p154,[w74,w77,w78,w79,w107,w116]),(p129,[w74,w81,w77,w78,w79,w107,w116]),(p129,[w74,w77,w78,w79,w105,w107,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v218 : b218.all evalRecord = true := by decide +kernel

def b219 : List Record := [(p114,[w74,w81,w77,w78,w79,w105,w118]),(p114,[w74,w77,w78,w79,w105,w116,w118]),(p110,[w74,w81,w77,w93,w79,w105,w116]),(p110,[w74,w81,w78,w93,w79,w105,w116]),(p129,[w74,w81,w78,w79,w94,w105,w116]),(p99,[w74,w81,w77,w78,w79,w109,w116]),(p99,[w74,w81,w78,w79,w105,w109,w116]),(p129,[w74,w81,w77,w78,w79,w110,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v219 : b219.all evalRecord = true := by decide +kernel

def b220 : List Record := [(p129,[w74,w81,w77,w79,w105,w110,w116]),(p129,[w74,w81,w77,w78,w79,w105,w123]),(p103,[w74,w81,w77,w78,w79,w105,w124]),(p103,[w74,w81,w77,w78,w105,w116,w124]),(p155,[w74,w81,w77,w78,w79,w116,w127]),(p129,[w81,w77,w78,w79,w105,w116,w98]),(p129,[w74,w77,w78,w79,w105,w116,w99]),(p129,[w74,w81,w78,w79,w105,w116,w101])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v220 : b220.all evalRecord = true := by decide +kernel

def b221 : List Record := [(p129,[w74,w81,w77,w79,w105,w116,w102]),(p129,[w74,w81,w77,w78,w105,w116,w103]),(p129,[w74,w81,w77,w78,w79,w112,w116]),(p129,[w74,w81,w77,w78,w79,w122,w105]),(p114,[w74,w82,w77,w78,w79,w105,w116]),(p114,[w76,w82,w77,w78,w79,w105,w116]),(p156,[w76,w77,w83,w78,w79,w105,w116]),(p157,[w76,w77,w84,w79,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v221 : b221.all evalRecord = true := by decide +kernel

def b222 : List Record := [(p114,[w74,w76,w77,w84,w79,w105,w116]),(p114,[w76,w77,w78,w84,w79,w105,w116]),(p114,[w74,w76,w77,w78,w85,w105,w116]),(p114,[w76,w77,w78,w79,w85,w105,w116]),(p158,[w33,w76,w77,w78,w79,w105,w116]),(p102,[w74,w76,w77,w78,w79,w105,w117]),(p102,[w76,w77,w78,w79,w105,w116,w117]),(p159,[w74,w42,w77,w78,w79,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v222 : b222.all evalRecord = true := by decide +kernel

def b223 : List Record := [(p156,[w74,w77,w126,w78,w79,w105,w116]),(p144,[w38,w74,w77,w78,w79,w105,w116]),(p101,[w74,w77,w90,w79,w105,w116]),(p114,[w74,w76,w77,w90,w79,w105,w116]),(p114,[w74,w77,w78,w90,w79,w105,w116]),(p114,[w74,w76,w77,w78,w91,w105,w116]),(p114,[w74,w77,w78,w79,w91,w105,w116]),(p144,[w50,w74,w77,w78,w79,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v223 : b223.all evalRecord = true := by decide +kernel

def b224 : List Record := [(p160,[w74,w77,w78,w79,w108,w116]),(p114,[w74,w76,w77,w78,w79,w108,w116]),(p114,[w74,w77,w78,w79,w105,w108,w116]),(p114,[w74,w76,w77,w78,w79,w105,w119]),(p129,[w74,w77,w78,w79,w105,w116,w119]),(p109,[w74,w76,w77,w93,w79,w105,w116]),(p109,[w74,w76,w78,w93,w79,w105,w116]),(p114,[w74,w76,w78,w79,w94,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v224 : b224.all evalRecord = true := by decide +kernel

def b225 : List Record := [(p97,[w74,w76,w77,w78,w79,w109,w116]),(p97,[w74,w76,w78,w79,w105,w109,w116]),(p114,[w74,w76,w77,w78,w79,w110,w116]),(p114,[w74,w76,w77,w79,w105,w110,w116]),(p114,[w74,w76,w77,w78,w79,w105,w123]),(p103,[w74,w76,w77,w78,w79,w105,w124]),(p103,[w74,w76,w77,w78,w105,w116,w124]),(p161,[w74,w76,w77,w78,w79,w116,w127])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v225 : b225.all evalRecord = true := by decide +kernel

def b226 : List Record := [(p114,[w76,w77,w78,w79,w105,w116,w98]),(p114,[w74,w77,w78,w79,w105,w116,w100]),(p114,[w74,w76,w78,w79,w105,w116,w101]),(p114,[w74,w76,w77,w79,w105,w116,w102]),(p114,[w74,w76,w77,w78,w105,w116,w103]),(p114,[w74,w76,w77,w78,w79,w112,w116]),(p114,[w74,w76,w77,w78,w79,w122,w105]),(p141,[w86,w77,w78,w79,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v226 : b226.all evalRecord = true := by decide +kernel

def b227 : List Record := [(p102,[w81,w86,w77,w78,w79,w105,w116]),(p102,[w76,w86,w77,w78,w79,w105,w116]),(p136,[w76,w77,w125,w78,w79,w105,w116]),(p157,[w76,w77,w87,w79,w105,w116]),(p102,[w81,w76,w77,w87,w79,w105,w116]),(p102,[w76,w77,w78,w87,w79,w105,w116]),(p102,[w81,w76,w77,w78,w88,w105,w116]),(p102,[w76,w77,w78,w79,w88,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v227 : b227.all evalRecord = true := by decide +kernel

def b228 : List Record := [(p158,[w55,w76,w77,w78,w79,w105,w116]),(p102,[w81,w76,w77,w78,w79,w107,w116]),(p102,[w81,w76,w77,w78,w79,w105,w118]),(p114,[w76,w77,w78,w79,w105,w116,w118]),(p136,[w81,w77,w126,w78,w79,w105,w116]),(p151,[w81,w77,w90,w79,w105,w116]),(p102,[w81,w76,w77,w90,w79,w105,w116]),(p102,[w81,w77,w78,w90,w79,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v228 : b228.all evalRecord = true := by decide +kernel

def b229 : List Record := [(p102,[w81,w76,w77,w78,w91,w105,w116]),(p102,[w81,w77,w78,w79,w91,w105,w116]),(p152,[w50,w81,w77,w78,w79,w105,w116]),(p102,[w81,w76,w77,w78,w79,w108,w116]),(p102,[w81,w76,w77,w78,w79,w105,w119]),(p129,[w81,w77,w78,w79,w105,w116,w119]),(p107,[w81,w76,w77,w93,w79,w105,w116]),(p107,[w81,w76,w78,w93,w79,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v229 : b229.all evalRecord = true := by decide +kernel

def b230 : List Record := [(p102,[w81,w76,w78,w79,w94,w105,w116]),(p115,[w81,w76,w77,w78,w79,w109,w116]),(p102,[w81,w76,w78,w79,w105,w109,w116]),(p102,[w81,w76,w77,w78,w79,w110,w116]),(p102,[w81,w76,w77,w79,w105,w110,w116]),(p102,[w81,w76,w77,w78,w79,w105,w123]),(p102,[w81,w76,w77,w78,w105,w111,w116]),(p103,[w81,w76,w77,w78,w79,w105,w124])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v230 : b230.all evalRecord = true := by decide +kernel

def b231 : List Record := [(p103,[w81,w76,w77,w78,w105,w116,w124]),(p131,[w81,w76,w77,w78,w79,w127]),(p102,[w81,w76,w77,w78,w79,w105,w127]),(p143,[w81,w76,w77,w78,w79,w116,w127]),(p102,[w76,w77,w78,w79,w105,w116,w99]),(p102,[w81,w77,w78,w79,w105,w116,w100]),(p102,[w81,w76,w78,w79,w105,w116,w101]),(p102,[w81,w76,w77,w79,w105,w116,w102])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v231 : b231.all evalRecord = true := by decide +kernel

def b232 : List Record := [(p102,[w81,w76,w77,w78,w105,w116,w103]),(p102,[w81,w76,w77,w78,w79,w112,w116]),(p102,[w81,w76,w77,w78,w79,w122,w105]),(none,[w81,w76,w77,w84,w79,w105,w116]),(none,[w74,w86,w77,w78,w79,w105,w116]),(none,[w74,w76,w77,w87,w79,w105,w116]),(p115,[w74,w76,w77,w78,w79,w107,w116]),(none,[w74,w81,w77,w90,w79,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v232 : b232.all evalRecord = true := by decide +kernel

def b233 : List Record := [(p105,[w74,w81,w77,w78,w79,w108,w116]),(p162,[w74,w81,w76,w78,w94,w105,w116]),(none,[w74,w81,w76,w77,w78,w79,w127]),(p109,[w74,w75,w76,w77,w80,w105,w116]),(p107,[w81,w75,w76,w77,w80,w105,w116]),(p109,[w74,w81,w82,w77,w80,w105,w116]),(p107,[w81,w76,w82,w77,w80,w105,w116]),(p135,[w81,w76,w77,w113,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v233 : b233.all evalRecord = true := by decide +kernel

def b234 : List Record := [(p109,[w74,w81,w76,w77,w113,w105,w116]),(p107,[w81,w76,w77,w80,w113,w105,w116]),(p107,[w81,w76,w77,w80,w105,w106,w116]),(p109,[w74,w81,w76,w77,w80,w105,w117]),(p107,[w81,w76,w77,w80,w105,w116,w117]),(p118,[w74,w86,w77,w80,w105,w116]),(p107,[w74,w81,w86,w77,w80,w105,w116]),(p107,[w74,w76,w86,w77,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v234 : b234.all evalRecord = true := by decide +kernel

def b235 : List Record := [(p119,[w74,w76,w77,w89,w105,w116]),(p107,[w74,w81,w76,w77,w89,w105,w116]),(p107,[w74,w76,w77,w80,w89,w105,w116]),(p107,[w74,w81,w76,w77,w80,w107,w116]),(p107,[w74,w81,w76,w77,w80,w105,w118]),(p107,[w74,w76,w77,w80,w105,w116,w118]),(p135,[w74,w81,w77,w92,w105,w116]),(p107,[w74,w81,w76,w77,w92,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v235 : b235.all evalRecord = true := by decide +kernel

def b236 : List Record := [(p107,[w74,w81,w77,w80,w92,w105,w116]),(p107,[w74,w81,w76,w77,w80,w108,w116]),(p107,[w74,w81,w76,w77,w80,w105,w119]),(p107,[w74,w81,w77,w80,w105,w116,w119]),(p103,[w74,w81,w76,w77,w95,w105,w116]),(p107,[w74,w81,w76,w80,w95,w105,w116]),(p97,[w74,w81,w76,w77,w80,w109,w116]),(p107,[w74,w81,w76,w80,w105,w109,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v236 : b236.all evalRecord = true := by decide +kernel

def b237 : List Record := [(p163,[w74,w81,w76,w80,w105,w120]),(p103,[w74,w81,w76,w77,w80,w105,w120]),(p107,[w74,w81,w76,w80,w105,w116,w120]),(p107,[w74,w81,w76,w77,w80,w116,w114]),(p107,[w74,w81,w76,w77,w105,w116,w114]),(p107,[w74,w81,w76,w77,w80,w105,w127]),(p107,[w81,w76,w77,w80,w105,w116,w98]),(p107,[w74,w76,w77,w80,w105,w116,w99])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v237 : b237.all evalRecord = true := by decide +kernel

def b238 : List Record := [(p107,[w74,w81,w77,w80,w105,w116,w100]),(p107,[w74,w81,w76,w80,w105,w116,w101]),(p107,[w74,w81,w76,w77,w105,w104,w116]),(p107,[w74,w81,w76,w77,w80,w112,w116]),(p107,[w74,w81,w76,w77,w122,w80,w105]),(p109,[w74,w75,w76,w78,w80,w105,w116]),(p107,[w81,w75,w76,w78,w80,w105,w116]),(p109,[w74,w81,w82,w78,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v238 : b238.all evalRecord = true := by decide +kernel

def b239 : List Record := [(p107,[w81,w76,w82,w78,w80,w105,w116]),(p107,[w81,w76,w78,w80,w113,w105,w116]),(p132,[w81,w76,w78,w80,w106,w116]),(p109,[w74,w81,w76,w78,w80,w106,w116]),(p107,[w81,w76,w78,w80,w105,w106,w116]),(p109,[w74,w81,w76,w78,w80,w105,w117]),(p107,[w81,w76,w78,w80,w105,w116,w117]),(p108,[w74,w86,w78,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v239 : b239.all evalRecord = true := by decide +kernel

def b240 : List Record := [(p107,[w74,w81,w86,w78,w80,w105,w116]),(p107,[w74,w76,w86,w78,w80,w105,w116]),(p107,[w74,w76,w78,w80,w89,w105,w116]),(p107,[w74,w81,w76,w78,w80,w105,w118]),(p107,[w74,w76,w78,w80,w105,w116,w118]),(p107,[w74,w81,w78,w80,w92,w105,w116]),(p107,[w74,w81,w76,w78,w80,w105,w119]),(p107,[w74,w81,w78,w80,w105,w116,w119])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v240 : b240.all evalRecord = true := by decide +kernel

def b241 : List Record := [(p97,[w74,w81,w76,w78,w97,w105,w116]),(p107,[w74,w81,w76,w80,w97,w105,w116]),(p97,[w74,w81,w76,w78,w80,w110,w116]),(p107,[w74,w81,w76,w80,w105,w110,w116]),(p107,[w74,w81,w76,w80,w105,w116,w123]),(p107,[w74,w81,w76,w78,w80,w116,w114]),(p107,[w74,w81,w76,w78,w105,w116,w114]),(p107,[w74,w81,w76,w78,w80,w105,w127])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v241 : b241.all evalRecord = true := by decide +kernel

def b242 : List Record := [(p107,[w81,w76,w78,w80,w105,w116,w98]),(p107,[w74,w76,w78,w80,w105,w116,w99]),(p107,[w74,w81,w78,w80,w105,w116,w100]),(p107,[w74,w81,w76,w80,w105,w116,w102]),(p107,[w74,w81,w76,w78,w105,w104,w116]),(p107,[w74,w81,w76,w78,w80,w112,w116]),(p107,[w74,w81,w76,w78,w122,w80,w105]),(p164,[w81,w76,w77,w78,w113,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v242 : b242.all evalRecord = true := by decide +kernel

def b243 : List Record := [(p119,[w81,w76,w77,w78,w80,w106,w116]),(none,[w74,w86,w77,w78,w80,w105,w116]),(none,[w74,w76,w77,w78,w89,w105,w116]),(none,[w74,w81,w77,w78,w92,w105,w116]),(p140,[w74,w81,w76,w78,w80,w105,w120]),(p165,[w74,w81,w76,w77,w78,w80,w127]),(p166,[w31,w74,w77,w79,w80,w105,w116]),(p167,[w77,w83,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v243 : b243.all evalRecord = true := by decide +kernel

def b244 : List Record := [(p145,[w74,w77,w83,w79,w80,w105,w116]),(p168,[w74,w77,w85,w80,w105,w116]),(p167,[w77,w79,w85,w80,w105,w116]),(p169,[w74,w77,w79,w85,w80,w105,w116]),(p166,[w47,w74,w77,w79,w80,w105,w116]),(p146,[w77,w79,w113,w105,w116]),(p108,[w74,w77,w79,w113,w105,w116]),(p124,[w77,w79,w80,w113,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v244 : b244.all evalRecord = true := by decide +kernel

def b245 : List Record := [(p166,[w74,w77,w79,w80,w113,w105,w116]),(p146,[w33,w77,w79,w80,w105,w116]),(p166,[w33,w74,w77,w79,w80,w105,w116]),(p166,[w74,w77,w79,w80,w105,w106,w116]),(p108,[w74,w77,w79,w80,w105,w117]),(none,[w77,w79,w80,w105,w116,w117]),(p166,[w74,w77,w79,w80,w105,w116,w117]),(p169,[w40,w74,w77,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v245 : b245.all evalRecord = true := by decide +kernel

def b246 : List Record := [(none,[w74,w77,w79,w94,w80,w105,w116]),(none,[w74,w77,w79,w95,w105,w116]),(p124,[w74,w79,w80,w95,w105,w116]),(p124,[w74,w77,w79,w80,w95,w105,w116]),(none,[w74,w77,w79,w80,w109,w116]),(p125,[w74,w79,w80,w105,w109,w116]),(p145,[w74,w77,w79,w80,w105,w109,w116]),(p166,[w68,w74,w77,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v246 : b246.all evalRecord = true := by decide +kernel

def b247 : List Record := [(p108,[w74,w79,w80,w105,w116,w120]),(none,[w74,w77,w79,w80,w105,w116,w120]),(p166,[w56,w74,w77,w79,w80,w105,w116]),(p124,[w74,w77,w80,w115,w105,w116]),(p170,[w74,w77,w79,w80,w115,w105,w116]),(p166,[w74,w77,w72,w79,w80,w105,w116]),(none,[w74,w77,w79,w80,w111,w116]),(p169,[w74,w77,w79,w80,w105,w111,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v247 : b247.all evalRecord = true := by decide +kernel

def b248 : List Record := [(none,[w74,w77,w79,w80,w105,w124]),(p145,[w74,w77,w80,w105,w116,w124]),(none,[w74,w77,w79,w80,w105,w116,w124]),(p124,[w74,w77,w79,w80,w116,w114]),(p108,[w74,w77,w79,w105,w116,w114]),(p166,[w74,w77,w79,w80,w105,w116,w114]),(p166,[w74,w77,w79,w73,w80,w105,w116]),(p166,[w74,w77,w79,w80,w105,w116,w121])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v248 : b248.all evalRecord = true := by decide +kernel

def b249 : List Record := [(p166,[w74,w77,w79,w80,w70,w105,w116]),(p166,[w74,w77,w79,w80,w105,w116,w127]),(p108,[w77,w79,w80,w105,w116,w98]),(p166,[w74,w77,w79,w80,w105,w116,w98]),(none,[w74,w79,w80,w105,w116,w101]),(p145,[w74,w77,w79,w80,w105,w116,w101]),(none,[w74,w77,w80,w105,w116,w103]),(p169,[w74,w77,w79,w80,w105,w116,w103])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v249 : b249.all evalRecord = true := by decide +kernel

def b250 : List Record := [(p124,[w74,w77,w79,w105,w104,w116]),(p166,[w74,w77,w79,w80,w105,w104,w116]),(p108,[w74,w77,w79,w80,w112,w116]),(p166,[w74,w77,w79,w80,w112,w105,w116]),(p124,[w74,w77,w79,w122,w80,w105]),(p166,[w74,w77,w79,w122,w80,w105,w116]),(p110,[w74,w75,w77,w79,w80,w105,w116]),(p110,[w81,w75,w77,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v250 : b250.all evalRecord = true := by decide +kernel

def b251 : List Record := [(p150,[w81,w77,w83,w79,w80,w105,w116]),(p107,[w74,w81,w77,w85,w80,w105,w116]),(p107,[w81,w77,w79,w85,w80,w105,w116]),(p111,[w81,w77,w79,w113,w105,w116]),(p110,[w74,w81,w77,w79,w113,w105,w116]),(p110,[w81,w77,w79,w80,w113,w105,w116]),(p171,[w33,w81,w77,w79,w80,w105,w116]),(p110,[w74,w81,w77,w79,w80,w105,w117])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v251 : b251.all evalRecord = true := by decide +kernel

def b252 : List Record := [(p110,[w81,w77,w79,w80,w105,w116,w117]),(p172,[w74,w35,w77,w79,w80,w105,w116]),(p150,[w74,w77,w125,w79,w80,w105,w116]),(p109,[w74,w81,w77,w88,w80,w105,w116]),(p109,[w74,w77,w79,w88,w80,w105,w116]),(p166,[w32,w74,w77,w79,w80,w105,w116]),(p111,[w74,w77,w79,w89,w105,w116]),(p110,[w74,w81,w77,w79,w89,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v252 : b252.all evalRecord = true := by decide +kernel

def b253 : List Record := [(p110,[w74,w77,w79,w80,w89,w105,w116]),(p166,[w55,w74,w77,w79,w80,w105,w116]),(p154,[w74,w77,w79,w80,w107,w116]),(p110,[w74,w81,w77,w79,w80,w107,w116]),(p110,[w74,w77,w79,w80,w105,w107,w116]),(p110,[w74,w81,w77,w79,w80,w105,w118]),(p110,[w74,w77,w79,w80,w105,w116,w118]),(p129,[w74,w81,w77,w79,w95,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v253 : b253.all evalRecord = true := by decide +kernel

def b254 : List Record := [(p110,[w74,w81,w79,w80,w95,w105,w116]),(p99,[w74,w81,w77,w79,w80,w109,w116]),(p110,[w74,w81,w79,w80,w105,w109,w116]),(p110,[w74,w81,w79,w80,w105,w116,w120]),(p110,[w74,w81,w77,w80,w115,w105,w116]),(p173,[w74,w81,w77,w79,w80,w111,w116]),(p103,[w74,w81,w77,w79,w80,w105,w124]),(p110,[w74,w81,w77,w80,w105,w116,w124])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v254 : b254.all evalRecord = true := by decide +kernel

def b255 : List Record := [(p110,[w74,w81,w77,w79,w80,w116,w114]),(p110,[w74,w81,w77,w79,w105,w116,w114]),(p110,[w81,w77,w79,w80,w105,w116,w98]),(p110,[w74,w77,w79,w80,w105,w116,w99]),(p110,[w74,w81,w79,w80,w105,w116,w101]),(p110,[w74,w81,w77,w80,w105,w116,w103]),(p110,[w74,w81,w77,w79,w105,w104,w116]),(p110,[w74,w81,w77,w79,w80,w112,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v255 : b255.all evalRecord = true := by decide +kernel

def b256 : List Record := [(p110,[w74,w81,w77,w79,w122,w80,w105]),(p109,[w74,w82,w77,w79,w80,w105,w116]),(p109,[w76,w82,w77,w79,w80,w105,w116]),(p156,[w76,w77,w83,w79,w80,w105,w116]),(p107,[w74,w76,w77,w85,w80,w105,w116]),(p107,[w76,w77,w79,w85,w80,w105,w116]),(p157,[w76,w77,w79,w113,w105,w116]),(p109,[w74,w76,w77,w79,w113,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v256 : b256.all evalRecord = true := by decide +kernel

def b257 : List Record := [(p109,[w76,w77,w79,w80,w113,w105,w116]),(p174,[w33,w76,w77,w79,w80,w105,w116]),(p109,[w74,w76,w77,w79,w80,w105,w117]),(p109,[w76,w77,w79,w80,w105,w116,w117]),(p175,[w74,w42,w77,w79,w80,w105,w116]),(p156,[w74,w77,w126,w79,w80,w105,w116]),(p109,[w74,w76,w77,w91,w80,w105,w116]),(p110,[w74,w77,w79,w91,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v257 : b257.all evalRecord = true := by decide +kernel

def b258 : List Record := [(p166,[w37,w74,w77,w79,w80,w105,w116]),(p100,[w74,w77,w79,w92,w105,w116]),(p109,[w74,w76,w77,w79,w92,w105,w116]),(p109,[w74,w77,w79,w80,w92,w105,w116]),(p166,[w50,w74,w77,w79,w80,w105,w116]),(p160,[w74,w77,w79,w80,w108,w116]),(p109,[w74,w76,w77,w79,w80,w108,w116]),(p109,[w74,w77,w79,w80,w105,w108,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v258 : b258.all evalRecord = true := by decide +kernel

def b259 : List Record := [(p109,[w74,w76,w77,w79,w80,w105,w119]),(p109,[w74,w77,w79,w80,w105,w116,w119]),(p114,[w74,w76,w77,w79,w95,w105,w116]),(p109,[w74,w76,w79,w80,w95,w105,w116]),(p97,[w74,w76,w77,w79,w80,w109,w116]),(p109,[w74,w76,w79,w80,w105,w109,w116]),(p109,[w74,w76,w79,w80,w105,w116,w120]),(p109,[w74,w76,w77,w80,w115,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v259 : b259.all evalRecord = true := by decide +kernel

def b260 : List Record := [(p176,[w74,w76,w77,w79,w80,w111,w116]),(p103,[w74,w76,w77,w79,w80,w105,w124]),(p109,[w74,w76,w77,w80,w105,w116,w124]),(p109,[w74,w76,w77,w79,w80,w116,w114]),(p109,[w74,w76,w77,w79,w105,w116,w114]),(p109,[w76,w77,w79,w80,w105,w116,w98]),(p109,[w74,w77,w79,w80,w105,w116,w100]),(p109,[w74,w76,w79,w80,w105,w116,w101])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v260 : b260.all evalRecord = true := by decide +kernel

def b261 : List Record := [(p109,[w74,w76,w77,w80,w105,w116,w103]),(p109,[w74,w76,w77,w79,w105,w104,w116]),(p109,[w74,w76,w77,w79,w80,w112,w116]),(p109,[w74,w76,w77,w79,w122,w80,w105]),(p141,[w86,w77,w79,w80,w105,w116]),(p107,[w81,w86,w77,w79,w80,w105,w116]),(p107,[w76,w86,w77,w79,w80,w105,w116]),(p136,[w76,w77,w125,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v261 : b261.all evalRecord = true := by decide +kernel

def b262 : List Record := [(p107,[w81,w76,w77,w88,w80,w105,w116]),(p109,[w76,w77,w79,w88,w80,w105,w116]),(p157,[w76,w77,w79,w89,w105,w116]),(p107,[w81,w76,w77,w79,w89,w105,w116]),(p107,[w76,w77,w79,w80,w89,w105,w116]),(p174,[w55,w76,w77,w79,w80,w105,w116]),(p107,[w81,w76,w77,w79,w80,w107,w116]),(p107,[w81,w76,w77,w79,w80,w105,w118])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v262 : b262.all evalRecord = true := by decide +kernel

def b263 : List Record := [(p107,[w76,w77,w79,w80,w105,w116,w118]),(p136,[w81,w77,w126,w79,w80,w105,w116]),(p107,[w81,w76,w77,w91,w80,w105,w116]),(p110,[w81,w77,w79,w91,w80,w105,w116]),(p151,[w81,w77,w79,w92,w105,w116]),(p107,[w81,w76,w77,w79,w92,w105,w116]),(p107,[w81,w77,w79,w80,w92,w105,w116]),(p171,[w50,w81,w77,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v263 : b263.all evalRecord = true := by decide +kernel

def b264 : List Record := [(p107,[w81,w76,w77,w79,w80,w108,w116]),(p107,[w81,w76,w77,w79,w80,w105,w119]),(p107,[w81,w77,w79,w80,w105,w116,w119]),(p102,[w81,w76,w77,w79,w95,w105,w116]),(p107,[w81,w76,w79,w80,w95,w105,w116]),(p132,[w81,w76,w77,w79,w80,w109,w116]),(p107,[w81,w76,w79,w80,w105,w109,w116]),(p107,[w81,w76,w79,w80,w105,w116,w120])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v264 : b264.all evalRecord = true := by decide +kernel

def b265 : List Record := [(p107,[w81,w76,w77,w80,w115,w105,w116]),(p131,[w81,w76,w77,w80,w111,w116]),(p112,[w81,w76,w77,w79,w80,w111,w116]),(p107,[w81,w76,w77,w80,w105,w111,w116]),(p103,[w81,w76,w77,w79,w80,w105,w124]),(p107,[w81,w76,w77,w80,w105,w116,w124]),(p107,[w81,w76,w77,w79,w80,w116,w114]),(p107,[w81,w76,w77,w79,w105,w116,w114])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v265 : b265.all evalRecord = true := by decide +kernel

def b266 : List Record := [(p107,[w81,w76,w77,w79,w80,w105,w127]),(p107,[w76,w77,w79,w80,w105,w116,w99]),(p107,[w81,w77,w79,w80,w105,w116,w100]),(p107,[w81,w76,w79,w80,w105,w116,w101]),(p107,[w81,w76,w77,w80,w105,w116,w103]),(p107,[w81,w76,w77,w79,w105,w104,w116]),(p107,[w81,w76,w77,w79,w80,w112,w116]),(p107,[w81,w76,w77,w79,w122,w80,w105])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v266 : b266.all evalRecord = true := by decide +kernel

def b267 : List Record := [(none,[w81,w76,w77,w79,w113,w105,w116]),(none,[w74,w86,w77,w79,w80,w105,w116]),(none,[w74,w76,w77,w79,w89,w105,w116]),(p132,[w74,w76,w77,w79,w80,w107,w116]),(none,[w74,w81,w77,w79,w92,w105,w116]),(p119,[w74,w81,w77,w79,w80,w108,w116]),(p177,[w74,w81,w76,w79,w80,w105,w120]),(none,[w74,w81,w76,w77,w80,w111,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v267 : b267.all evalRecord = true := by decide +kernel

def b268 : List Record := [(p166,[w53,w74,w78,w79,w80,w105,w116]),(p122,[w78,w84,w79,w80,w105,w116]),(p120,[w74,w78,w84,w79,w80,w105,w116]),(p168,[w74,w78,w85,w80,w105,w116]),(p95,[w78,w79,w85,w80,w105,w116]),(p144,[w74,w78,w79,w85,w80,w105,w116]),(p166,[w47,w74,w78,w79,w80,w105,w116]),(p124,[w78,w79,w80,w113,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v268 : b268.all evalRecord = true := by decide +kernel

def b269 : List Record := [(p166,[w74,w78,w79,w80,w113,w105,w116]),(p178,[w33,w78,w79,w80,w105,w116]),(p166,[w33,w74,w78,w79,w80,w105,w116]),(p122,[w74,w78,w79,w80,w106,w116]),(p166,[w74,w78,w79,w80,w105,w106,w116]),(p147,[w74,w78,w79,w80,w105,w117]),(p118,[w78,w79,w80,w105,w116,w117]),(p166,[w74,w78,w79,w80,w105,w116,w117])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v269 : b269.all evalRecord = true := by decide +kernel

def b270 : List Record := [(p120,[w74,w44,w78,w79,w80,w105,w116]),(p144,[w74,w78,w79,w96,w80,w105,w116]),(p122,[w74,w78,w79,w97,w105,w116]),(p124,[w74,w79,w80,w97,w105,w116]),(p120,[w74,w78,w79,w80,w97,w105,w116]),(p124,[w74,w78,w79,w80,w110,w116]),(p124,[w74,w79,w80,w105,w110,w116]),(p144,[w74,w78,w79,w80,w105,w110,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v270 : b270.all evalRecord = true := by decide +kernel

def b271 : List Record := [(p166,[w69,w74,w78,w79,w80,w105,w116]),(p124,[w74,w79,w80,w105,w123]),(p122,[w74,w78,w79,w80,w105,w123]),(p118,[w74,w79,w80,w105,w116,w123]),(p120,[w74,w78,w79,w80,w105,w116,w123]),(p166,[w56,w74,w78,w79,w80,w105,w116]),(p122,[w74,w78,w115,w105,w116]),(p95,[w74,w78,w79,w115,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v271 : b271.all evalRecord = true := by decide +kernel

def b272 : List Record := [(p124,[w74,w78,w80,w115,w105,w116]),(p123,[w74,w78,w79,w80,w115,w105,w116]),(p166,[w74,w78,w72,w79,w80,w105,w116]),(p144,[w74,w78,w79,w80,w105,w111,w116]),(p95,[w74,w78,w79,w80,w105,w124]),(p118,[w74,w78,w80,w105,w116,w124]),(none,[w74,w78,w79,w80,w105,w116,w124]),(p122,[w74,w78,w79,w80,w116,w114])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v272 : b272.all evalRecord = true := by decide +kernel

def b273 : List Record := [(p122,[w74,w78,w79,w105,w116,w114]),(p166,[w74,w78,w79,w80,w105,w116,w114]),(p166,[w74,w78,w79,w73,w80,w105,w116]),(p166,[w74,w78,w79,w80,w105,w116,w121]),(p166,[w74,w78,w79,w80,w70,w105,w116]),(p166,[w74,w78,w79,w80,w105,w116,w127]),(p122,[w78,w79,w80,w105,w116,w98]),(p166,[w74,w78,w79,w80,w105,w116,w98])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v273 : b273.all evalRecord = true := by decide +kernel

def b274 : List Record := [(p125,[w74,w79,w80,w105,w116,w102]),(p120,[w74,w78,w79,w80,w105,w116,w102]),(p127,[w74,w78,w80,w105,w116,w103]),(p144,[w74,w78,w79,w80,w105,w116,w103]),(p126,[w74,w78,w79,w105,w104,w116]),(p166,[w74,w78,w79,w80,w105,w104,w116]),(p125,[w74,w78,w79,w80,w112,w116]),(p166,[w74,w78,w79,w80,w112,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v274 : b274.all evalRecord = true := by decide +kernel

def b275 : List Record := [(p127,[w74,w78,w79,w122,w80,w105]),(p166,[w74,w78,w79,w122,w80,w105,w116]),(p110,[w74,w75,w78,w79,w80,w105,w116]),(p110,[w81,w75,w78,w79,w80,w105,w116]),(p99,[w81,w78,w84,w79,w80,w105,w116]),(p107,[w74,w81,w78,w85,w80,w105,w116]),(p107,[w81,w78,w79,w85,w80,w105,w116]),(p110,[w81,w78,w79,w80,w113,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v275 : b275.all evalRecord = true := by decide +kernel

def b276 : List Record := [(p171,[w33,w81,w78,w79,w80,w105,w116]),(p110,[w74,w81,w78,w79,w80,w106,w116]),(p110,[w74,w81,w78,w79,w80,w105,w117]),(p110,[w81,w78,w79,w80,w105,w116,w117]),(p120,[w49,w74,w78,w79,w80,w105,w116]),(p99,[w74,w78,w87,w79,w80,w105,w116]),(p109,[w74,w81,w78,w88,w80,w105,w116]),(p109,[w74,w78,w79,w88,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v276 : b276.all evalRecord = true := by decide +kernel

def b277 : List Record := [(p166,[w32,w74,w78,w79,w80,w105,w116]),(p110,[w74,w78,w79,w80,w89,w105,w116]),(p166,[w55,w74,w78,w79,w80,w105,w116]),(p110,[w74,w78,w79,w80,w105,w107,w116]),(p110,[w74,w81,w78,w79,w80,w105,w118]),(p110,[w74,w78,w79,w80,w105,w116,w118]),(p99,[w74,w81,w78,w79,w97,w105,w116]),(p110,[w74,w81,w79,w80,w97,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v277 : b277.all evalRecord = true := by decide +kernel

def b278 : List Record := [(p99,[w74,w81,w78,w79,w80,w110,w116]),(p110,[w74,w81,w79,w80,w105,w110,w116]),(p111,[w74,w81,w79,w80,w105,w123]),(p99,[w74,w81,w78,w79,w80,w105,w123]),(p110,[w74,w81,w79,w80,w105,w116,w123]),(p140,[w74,w81,w78,w115,w105,w116]),(p129,[w74,w81,w78,w79,w115,w105,w116]),(p110,[w74,w81,w78,w80,w115,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v278 : b278.all evalRecord = true := by decide +kernel

def b279 : List Record := [(p129,[w74,w81,w78,w79,w80,w105,w124]),(p110,[w74,w81,w78,w80,w105,w116,w124]),(p110,[w74,w81,w78,w79,w80,w116,w114]),(p110,[w74,w81,w78,w79,w105,w116,w114]),(p110,[w81,w78,w79,w80,w105,w116,w98]),(p110,[w74,w78,w79,w80,w105,w116,w99]),(p110,[w74,w81,w79,w80,w105,w116,w102]),(p110,[w74,w81,w78,w80,w105,w116,w103])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v279 : b279.all evalRecord = true := by decide +kernel

def b280 : List Record := [(p110,[w74,w81,w78,w79,w105,w104,w116]),(p110,[w74,w81,w78,w79,w80,w112,w116]),(p110,[w74,w81,w78,w79,w122,w80,w105]),(p109,[w74,w82,w78,w79,w80,w105,w116]),(p109,[w76,w82,w78,w79,w80,w105,w116]),(p97,[w76,w78,w84,w79,w80,w105,w116]),(p107,[w74,w76,w78,w85,w80,w105,w116]),(p107,[w76,w78,w79,w85,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v280 : b280.all evalRecord = true := by decide +kernel

def b281 : List Record := [(p109,[w76,w78,w79,w80,w113,w105,w116]),(p174,[w33,w76,w78,w79,w80,w105,w116]),(p109,[w74,w76,w78,w79,w80,w106,w116]),(p109,[w74,w76,w78,w79,w80,w105,w117]),(p109,[w76,w78,w79,w80,w105,w116,w117]),(p120,[w38,w74,w78,w79,w80,w105,w116]),(p97,[w74,w78,w90,w79,w80,w105,w116]),(p109,[w74,w76,w78,w91,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v281 : b281.all evalRecord = true := by decide +kernel

def b282 : List Record := [(p110,[w74,w78,w79,w91,w80,w105,w116]),(p166,[w37,w74,w78,w79,w80,w105,w116]),(p109,[w74,w78,w79,w80,w92,w105,w116]),(p166,[w50,w74,w78,w79,w80,w105,w116]),(p109,[w74,w78,w79,w80,w105,w108,w116]),(p109,[w74,w76,w78,w79,w80,w105,w119]),(p109,[w74,w78,w79,w80,w105,w116,w119]),(p97,[w74,w76,w78,w79,w97,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v282 : b282.all evalRecord = true := by decide +kernel

def b283 : List Record := [(p109,[w74,w76,w79,w80,w97,w105,w116]),(p97,[w74,w76,w78,w79,w80,w110,w116]),(p109,[w74,w76,w79,w80,w105,w110,w116]),(p100,[w74,w76,w79,w80,w105,w123]),(p97,[w74,w76,w78,w79,w80,w105,w123]),(p109,[w74,w76,w79,w80,w105,w116,w123]),(p101,[w74,w76,w78,w115,w105,w116]),(p114,[w74,w76,w78,w79,w115,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v283 : b283.all evalRecord = true := by decide +kernel

def b284 : List Record := [(p109,[w74,w76,w78,w80,w115,w105,w116]),(p114,[w74,w76,w78,w79,w80,w105,w124]),(p109,[w74,w76,w78,w80,w105,w116,w124]),(p109,[w74,w76,w78,w79,w80,w116,w114]),(p109,[w74,w76,w78,w79,w105,w116,w114]),(p109,[w76,w78,w79,w80,w105,w116,w98]),(p109,[w74,w78,w79,w80,w105,w116,w100]),(p109,[w74,w76,w79,w80,w105,w116,w102])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v284 : b284.all evalRecord = true := by decide +kernel

def b285 : List Record := [(p109,[w74,w76,w78,w80,w105,w116,w103]),(p109,[w74,w76,w78,w79,w105,w104,w116]),(p109,[w74,w76,w78,w79,w80,w112,w116]),(p109,[w74,w76,w78,w79,w122,w80,w105]),(p118,[w86,w78,w79,w80,w105,w116]),(p107,[w81,w86,w78,w79,w80,w105,w116]),(p107,[w76,w86,w78,w79,w80,w105,w116]),(p102,[w76,w78,w87,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v285 : b285.all evalRecord = true := by decide +kernel

def b286 : List Record := [(p107,[w81,w76,w78,w88,w80,w105,w116]),(p109,[w76,w78,w79,w88,w80,w105,w116]),(p107,[w76,w78,w79,w80,w89,w105,w116]),(p174,[w55,w76,w78,w79,w80,w105,w116]),(p107,[w81,w76,w78,w79,w80,w105,w118]),(p107,[w76,w78,w79,w80,w105,w116,w118]),(p102,[w81,w78,w90,w79,w80,w105,w116]),(p107,[w81,w76,w78,w91,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v286 : b286.all evalRecord = true := by decide +kernel

def b287 : List Record := [(p110,[w81,w78,w79,w91,w80,w105,w116]),(p107,[w81,w78,w79,w80,w92,w105,w116]),(p171,[w50,w81,w78,w79,w80,w105,w116]),(p107,[w81,w76,w78,w79,w80,w105,w119]),(p107,[w81,w78,w79,w80,w105,w116,w119]),(p102,[w81,w76,w78,w79,w97,w105,w116]),(p107,[w81,w76,w79,w80,w97,w105,w116]),(p102,[w81,w76,w78,w79,w80,w110,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v287 : b287.all evalRecord = true := by decide +kernel

def b288 : List Record := [(p107,[w81,w76,w79,w80,w105,w110,w116]),(p163,[w81,w76,w79,w80,w105,w123]),(p102,[w81,w76,w78,w79,w80,w105,w123]),(p107,[w81,w76,w79,w80,w105,w116,w123]),(p106,[w81,w76,w78,w115,w105,w116]),(p102,[w81,w76,w78,w79,w115,w105,w116]),(p107,[w81,w76,w78,w80,w115,w105,w116]),(p107,[w81,w76,w78,w80,w105,w111,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v288 : b288.all evalRecord = true := by decide +kernel

def b289 : List Record := [(p102,[w81,w76,w78,w79,w80,w105,w124]),(p107,[w81,w76,w78,w80,w105,w116,w124]),(p107,[w81,w76,w78,w79,w80,w116,w114]),(p107,[w81,w76,w78,w79,w105,w116,w114]),(p107,[w81,w76,w78,w79,w80,w105,w127]),(p107,[w76,w78,w79,w80,w105,w116,w99]),(p107,[w81,w78,w79,w80,w105,w116,w100]),(p107,[w81,w76,w79,w80,w105,w116,w102])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v289 : b289.all evalRecord = true := by decide +kernel

def b290 : List Record := [(p107,[w81,w76,w78,w80,w105,w116,w103]),(p107,[w81,w76,w78,w79,w105,w104,w116]),(p107,[w81,w76,w78,w79,w80,w112,w116]),(p107,[w81,w76,w78,w79,w122,w80,w105]),(none,[w81,w76,w78,w79,w80,w106,w116]),(none,[w74,w86,w78,w79,w80,w105,w116]),(p111,[w74,w81,w76,w79,w80,w105,w123]),(p140,[w74,w81,w76,w78,w115,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v290 : b290.all evalRecord = true := by decide +kernel

def b291 : List Record := [(p166,[w31,w74,w78,w79,w80,w105,w116]),(none,[w83,w78,w79,w80,w105,w116]),(none,[w74,w83,w78,w79,w80,w105,w116]),(none,[w77,w83,w78,w79,w80,w105,w116]),(p166,[w53,w74,w77,w79,w80,w105,w116]),(p167,[w77,w84,w79,w80,w105,w116]),(none,[w74,w77,w84,w79,w80,w105,w116]),(none,[w77,w78,w84,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v291 : b291.all evalRecord = true := by decide +kernel

def b292 : List Record := [(none,[w74,w77,w78,w85,w80,w105,w116]),(none,[w77,w78,w79,w85,w80,w105,w116]),(p144,[w47,w74,w77,w78,w79,w105,w116]),(p121,[w77,w78,w79,w113,w105,w116]),(none,[w74,w77,w78,w79,w113,w105,w116]),(none,[w77,w78,w79,w80,w113,w105,w116]),(p178,[w33,w77,w78,w79,w80,w116]),(p120,[w33,w74,w77,w78,w79,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v292 : b292.all evalRecord = true := by decide +kernel

def b293 : List Record := [(none,[w33,w77,w78,w79,w80,w105,w116]),(none,[w74,w77,w78,w79,w80,w106,w116]),(none,[w74,w77,w78,w79,w80,w105,w117]),(none,[w77,w78,w79,w80,w105,w116,w117]),(p166,[w74,w77,w93,w79,w80,w105,w116]),(p166,[w74,w78,w93,w79,w80,w105,w116]),(p144,[w40,w74,w78,w79,w80,w105,w116]),(p124,[w74,w78,w79,w94,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v293 : b293.all evalRecord = true := by decide +kernel

def b294 : List Record := [(p144,[w74,w77,w78,w79,w95,w105,w116]),(p144,[w74,w78,w79,w80,w95,w105,w116]),(p120,[w74,w77,w78,w79,w80,w109,w116]),(p120,[w74,w78,w79,w80,w105,w109,w116]),(p166,[w68,w74,w78,w79,w80,w105,w116]),(p122,[w74,w78,w79,w80,w105,w116,w120]),(p169,[w74,w77,w44,w79,w80,w105,w116]),(p108,[w74,w77,w79,w96,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v294 : b294.all evalRecord = true := by decide +kernel

def b295 : List Record := [(p145,[w74,w77,w78,w79,w97,w105,w116]),(p145,[w74,w77,w79,w80,w97,w105,w116]),(none,[w74,w77,w78,w79,w80,w110,w116]),(none,[w74,w77,w79,w80,w105,w110,w116]),(p166,[w69,w74,w77,w79,w80,w105,w116]),(p124,[w74,w77,w79,w80,w105,w123]),(none,[w74,w77,w78,w79,w80,w105,w123]),(none,[w74,w77,w79,w80,w105,w116,w123])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v295 : b295.all evalRecord = true := by decide +kernel

def b296 : List Record := [(p144,[w56,w74,w77,w78,w79,w105,w116]),(p122,[w74,w77,w78,w115,w105,w116]),(none,[w74,w77,w78,w79,w115,w105,w116]),(none,[w74,w77,w78,w80,w115,w105,w116]),(p123,[w74,w77,w78,w72,w79,w80,w116]),(p122,[w74,w77,w78,w79,w80,w111,w116]),(none,[w74,w77,w78,w79,w80,w105,w124]),(none,[w74,w77,w78,w80,w105,w116,w124])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v296 : b296.all evalRecord = true := by decide +kernel

def b297 : List Record := [(none,[w74,w77,w78,w79,w80,w105,w116,w124]),(none,[w74,w77,w78,w79,w80,w116,w114]),(none,[w74,w77,w78,w79,w105,w116,w114]),(p148,[w74,w77,w78,w79,w73,w105,w116]),(p108,[w74,w77,w78,w79,w105,w116,w121]),(p120,[w74,w77,w78,w79,w80,w70,w116]),(p124,[w74,w77,w78,w79,w80,w116,w127]),(none,[w77,w78,w79,w80,w105,w116,w98])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v297 : b297.all evalRecord = true := by decide +kernel

def b298 : List Record := [(none,[w74,w78,w79,w80,w105,w116,w101]),(none,[w74,w77,w79,w80,w105,w116,w102]),(p127,[w74,w77,w78,w80,w105,w116,w103]),(none,[w74,w77,w78,w79,w105,w104,w116]),(none,[w74,w77,w78,w79,w80,w112,w116]),(p127,[w74,w77,w78,w79,w122,w80,w105]),(none,[w81,w83,w78,w79,w80,w105,w116]),(p163,[w81,w77,w84,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v298 : b298.all evalRecord = true := by decide +kernel

def b299 : List Record := [(p106,[w81,w77,w78,w79,w113,w105,w116]),(p179,[w33,w81,w77,w78,w79,w80,w116]),(p172,[w74,w35,w78,w79,w80,w105,w116]),(none,[w74,w125,w78,w79,w80,w105,w116]),(p180,[w49,w74,w77,w79,w80,w105,w116]),(none,[w74,w77,w87,w79,w80,w105,w116]),(p181,[w32,w74,w77,w78,w79,w105,w116]),(none,[w74,w77,w78,w79,w89,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v299 : b299.all evalRecord = true := by decide +kernel

def b300 : List Record := [(p182,[w55,w74,w77,w78,w79,w80,w116]),(none,[w74,w77,w78,w79,w80,w107,w116]),(p111,[w74,w81,w77,w79,w80,w105,w123]),(p140,[w74,w81,w77,w78,w115,w105,w116]),(none,[w76,w83,w78,w79,w80,w105,w116]),(p165,[w76,w77,w84,w79,w80,w105,w116]),(p117,[w76,w77,w78,w79,w113,w105,w116]),(p183,[w33,w76,w77,w78,w79,w80,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v300 : b300.all evalRecord = true := by decide +kernel

def b301 : List Record := [(p175,[w74,w42,w78,w79,w80,w105,w116]),(none,[w74,w126,w78,w79,w80,w105,w116]),(p184,[w38,w74,w77,w79,w80,w105,w116]),(none,[w74,w77,w90,w79,w80,w105,w116]),(p185,[w37,w74,w77,w78,w79,w105,w116]),(none,[w74,w77,w78,w79,w92,w105,w116]),(p186,[w50,w74,w77,w78,w79,w80,w116]),(none,[w74,w77,w78,w79,w80,w108,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v301 : b301.all evalRecord = true := by decide +kernel

def b302 : List Record := [(p100,[w74,w76,w77,w79,w80,w105,w123]),(p101,[w74,w76,w77,w78,w115,w105,w116]),(none,[w86,w77,w78,w79,w80,w105,w116]),(p187,[w76,w125,w78,w79,w80,w105,w116]),(none,[w76,w77,w87,w79,w80,w105,w116]),(none,[w76,w77,w78,w79,w89,w105,w116]),(p188,[w55,w76,w77,w78,w79,w80,w116]),(p189,[w81,w126,w78,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v302 : b302.all evalRecord = true := by decide +kernel

def b303 : List Record := [(none,[w81,w77,w90,w79,w80,w105,w116]),(none,[w81,w77,w78,w79,w92,w105,w116]),(p190,[w50,w81,w77,w78,w79,w80,w116]),(none,[w81,w76,w77,w79,w80,w105,w123]),(none,[w81,w76,w77,w78,w115,w105,w116]),(p131,[w81,w76,w77,w78,w80,w111,w116]),(p131,[w81,w76,w77,w78,w79,w80,w127]),(none,[w81,w75,w76,w77,w78,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v303 : b303.all evalRecord = true := by decide +kernel

def b304 : List Record := [(none,[w81,w76,w82,w77,w78,w79,w80,w105,w116]),(p141,[w81,w76,w83,w78,w79,w80,w105,w116]),(none,[w74,w81,w76,w83,w78,w79,w80,w105,w116]),(none,[w81,w76,w77,w83,w78,w79,w80,w105,w116]),(p119,[w81,w76,w77,w84,w79,w80,w105,w116]),(p105,[w81,w76,w77,w78,w79,w113,w105,w116]),(none,[w81,w76,w77,w78,w79,w80,w106,w116]),(none,[w74,w81,w76,w77,w78,w79,w80,w106,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v304 : b304.all evalRecord = true := by decide +kernel

def b305 : List Record := [(none,[w81,w76,w77,w78,w79,w80,w105,w106,w116]),(none,[w74,w86,w77,w78,w79,w80,w105,w116]),(p140,[w74,w81,w86,w77,w78,w79,w80,w105,w116]),(none,[w74,w76,w86,w77,w78,w79,w80,w105,w116]),(p160,[w74,w76,w125,w78,w79,w80,w105,w116]),(p140,[w74,w81,w76,w125,w78,w79,w80,w105,w116]),(p160,[w74,w76,w77,w125,w78,w79,w80,w105,w116]),(none,[w74,w76,w77,w87,w79,w80,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v305 : b305.all evalRecord = true := by decide +kernel

def b306 : List Record := [(none,[w74,w76,w77,w78,w79,w89,w105,w116]),(p132,[w74,w76,w77,w78,w79,w80,w107,w116]),(p154,[w74,w81,w126,w78,w79,w80,w105,w116]),(none,[w74,w81,w76,w126,w78,w79,w80,w105,w116]),(p154,[w74,w81,w77,w126,w78,w79,w80,w105,w116]),(none,[w74,w81,w77,w90,w79,w80,w105,w116]),(none,[w74,w81,w77,w78,w79,w92,w105,w116]),(p119,[w74,w81,w77,w78,w79,w80,w108,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v306 : b306.all evalRecord = true := by decide +kernel

def b307 : List Record := [(p119,[w74,w81,w76,w78,w94,w80,w105,w116]),(p105,[w74,w81,w76,w78,w79,w80,w105,w120]),(p141,[w74,w81,w76,w77,w96,w80,w105,w116]),(none,[w74,w81,w76,w77,w78,w96,w80,w105,w116]),(none,[w74,w81,w76,w77,w79,w96,w80,w105,w116]),(none,[w74,w81,w76,w77,w78,w79,w80,w110,w116]),(none,[w74,w81,w76,w77,w79,w80,w105,w123]),(none,[w74,w81,w76,w77,w78,w115,w105,w116])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v307 : b307.all evalRecord = true := by decide +kernel

def b308 : List Record := [(p140,[w74,w81,w76,w77,w78,w80,w111,w116]),(none,[w74,w81,w76,w77,w78,w79,w80,w111,w116]),(none,[w74,w81,w76,w77,w78,w80,w105,w111,w116]),(none,[w74,w81,w76,w77,w78,w79,w80,w116,w114]),(p141,[w74,w81,w76,w77,w78,w79,w105,w121]),(none,[w74,w81,w76,w77,w78,w79,w80,w105,w121]),(none,[w74,w81,w76,w77,w78,w79,w105,w116,w121]),(p111,[w74,w81,w76,w77,w78,w79,w80,w127])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v308 : b308.all evalRecord = true := by decide +kernel

def b309 : List Record := [(none,[w74,w81,w76,w77,w78,w79,w80,w105,w127]),(none,[w74,w81,w76,w77,w78,w79,w80,w116,w127]),(p191,[w128,w129,w130,w131,w132,w133,w134]),(none,[w129,w130,w131,w135,w132,w133,w134]),(p192,[w136,w129,w130,w131,w132,w133,w134]),(p193,[w130,w131,w132,w137,w133,w134]),(p194,[w129,w130,w131,w132,w137,w133,w134]),(p192,[w138,w129,w130,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v309 : b309.all evalRecord = true := by decide +kernel

def b310 : List Record := [(none,[w130,w131,w132,w139,w134]),(none,[w129,w130,w131,w132,w139,w134]),(none,[w130,w131,w132,w133,w139,w134]),(p191,[w129,w130,w131,w132,w133,w139,w134]),(p195,[w130,w131,w132,w133,w140]),(none,[w129,w130,w131,w132,w133,w140]),(none,[w130,w131,w132,w133,w134,w140]),(none,[w129,w130,w131,w132,w133,w134,w140])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v310 : b310.all evalRecord = true := by decide +kernel

def b311 : List Record := [(p191,[w129,w141,w130,w131,w132,w133,w134]),(p193,[w129,w131,w142,w132,w133,w134]),(p192,[w129,w130,w131,w142,w132,w133,w134]),(p192,[w143,w129,w130,w131,w132,w133,w134]),(p193,[w129,w131,w132,w144,w133,w134]),(p192,[w129,w130,w131,w132,w144,w133,w134]),(p195,[w129,w145,w131,w132,w133,w134]),(p192,[w129,w145,w130,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v311 : b311.all evalRecord = true := by decide +kernel

def b312 : List Record := [(p192,[w129,w130,w131,w132,w133,w146,w134]),(p196,[w129,w130,w131,w132,w133,w147]),(p196,[w129,w131,w132,w133,w134,w147]),(p192,[w129,w130,w131,w132,w133,w134,w147]),(p197,[w129,w130,w131,w148,w133,w134]),(p193,[w129,w130,w132,w148,w133,w134]),(none,[w129,w130,w131,w132,w148,w133,w134]),(p193,[w129,w130,w131,w132,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v312 : b312.all evalRecord = true := by decide +kernel

def b313 : List Record := [(none,[w129,w130,w132,w133,w149,w134]),(none,[w129,w130,w131,w132,w133,w149,w134]),(p192,[w150,w129,w130,w131,w132,w133,w134]),(p193,[w129,w130,w132,w133,w134,w151]),(none,[w129,w130,w131,w132,w133,w134,w151]),(p193,[w129,w130,w131,w132,w134,w152]),(none,[w129,w130,w131,w133,w134,w152]),(p192,[w129,w130,w131,w132,w133,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v313 : b313.all evalRecord = true := by decide +kernel

def b314 : List Record := [(p192,[w129,w130,w131,w153,w132,w133,w134]),(p192,[w129,w130,w131,w132,w133,w134,w154]),(p192,[w129,w130,w131,w132,w155,w133,w134]),(p192,[w129,w130,w131,w132,w133,w134,w156]),(none,[w130,w131,w132,w133,w134,w157]),(p191,[w129,w130,w131,w132,w133,w134,w157]),(p198,[w129,w131,w132,w133,w134,w158]),(p192,[w129,w130,w131,w132,w133,w134,w158])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v314 : b314.all evalRecord = true := by decide +kernel

def b315 : List Record := [(none,[w129,w130,w132,w133,w134,w159]),(p199,[w129,w130,w131,w132,w133,w134,w159]),(none,[w129,w130,w131,w133,w160,w134]),(p192,[w129,w130,w131,w132,w133,w160,w134]),(none,[w129,w130,w131,w132,w161,w134]),(p192,[w129,w130,w131,w132,w161,w133,w134]),(p193,[w129,w130,w131,w162,w132,w133]),(p192,[w129,w130,w131,w162,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v315 : b315.all evalRecord = true := by decide +kernel

def b316 : List Record := [(p200,[w163,w164,w130,w131,w132,w133,w134]),(p201,[w164,w130,w131,w165,w132,w133,w134]),(p192,[w166,w164,w130,w131,w132,w133,w134]),(p195,[w130,w131,w167,w133,w134]),(p202,[w164,w130,w131,w167,w133,w134]),(p203,[w130,w131,w132,w167,w133,w134]),(p200,[w164,w130,w131,w132,w167,w133,w134]),(p192,[w168,w164,w130,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v316 : b316.all evalRecord = true := by decide +kernel

def b317 : List Record := [(p203,[w130,w131,w132,w133,w169,w134]),(p200,[w164,w130,w131,w132,w133,w169,w134]),(p204,[w130,w131,w132,w133,w170]),(p202,[w164,w130,w131,w132,w133,w170]),(p203,[w130,w131,w132,w133,w134,w170]),(p200,[w164,w130,w131,w132,w133,w134,w170]),(p191,[w141,w164,w130,w131,w132,w133,w134]),(p192,[w164,w130,w131,w142,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v317 : b317.all evalRecord = true := by decide +kernel

def b318 : List Record := [(p192,[w143,w164,w130,w131,w132,w133,w134]),(p203,[w164,w131,w132,w144,w133,w134]),(p192,[w164,w130,w131,w132,w144,w133,w134]),(p192,[w145,w164,w130,w131,w132,w133,w134]),(p192,[w164,w130,w131,w132,w133,w146,w134]),(p205,[w164,w130,w131,w132,w133,w147]),(p203,[w164,w131,w132,w133,w134,w147]),(p192,[w164,w130,w131,w132,w133,w134,w147])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v318 : b318.all evalRecord = true := by decide +kernel

def b319 : List Record := [(p202,[w164,w130,w131,w148,w133,w134]),(p203,[w164,w130,w132,w148,w133,w134]),(p203,[w164,w130,w131,w132,w148,w133,w134]),(p206,[w164,w130,w131,w132,w149,w134]),(p203,[w164,w130,w132,w133,w149,w134]),(p201,[w164,w130,w131,w132,w133,w149,w134]),(p192,[w150,w164,w130,w131,w132,w133,w134]),(p203,[w164,w130,w132,w133,w134,w151])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v319 : b319.all evalRecord = true := by decide +kernel

def b320 : List Record := [(p203,[w164,w130,w131,w132,w133,w134,w151]),(p203,[w164,w130,w131,w132,w134,w152]),(p203,[w164,w130,w131,w133,w134,w152]),(p192,[w164,w130,w131,w132,w133,w134,w152]),(p192,[w164,w130,w131,w153,w132,w133,w134]),(p192,[w164,w130,w131,w132,w133,w134,w154]),(p192,[w164,w130,w131,w132,w155,w133,w134]),(p192,[w164,w130,w131,w132,w133,w134,w156])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v320 : b320.all evalRecord = true := by decide +kernel

def b321 : List Record := [(p202,[w130,w131,w132,w133,w134,w171]),(p200,[w164,w130,w131,w132,w133,w134,w171]),(p202,[w164,w131,w132,w133,w134,w158]),(p192,[w164,w130,w131,w132,w133,w134,w158]),(p203,[w164,w130,w132,w133,w134,w159]),(p201,[w164,w130,w131,w132,w133,w134,w159]),(p203,[w164,w130,w131,w133,w160,w134]),(p192,[w164,w130,w131,w132,w133,w160,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v321 : b321.all evalRecord = true := by decide +kernel

def b322 : List Record := [(p203,[w164,w130,w131,w132,w161,w134]),(p192,[w164,w130,w131,w132,w161,w133,w134]),(p203,[w164,w130,w131,w162,w132,w133]),(p192,[w164,w130,w131,w162,w132,w133,w134]),(p191,[w128,w164,w130,w131,w132,w133,w134]),(p202,[w164,w130,w131,w135,w132,w133,w134]),(p192,[w136,w164,w130,w131,w132,w133,w134]),(p194,[w164,w130,w131,w132,w137,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v322 : b322.all evalRecord = true := by decide +kernel

def b323 : List Record := [(p192,[w138,w164,w130,w131,w132,w133,w134]),(p207,[w164,w130,w131,w132,w139,w134]),(p191,[w129,w164,w130,w131,w132,w139,w134]),(p191,[w164,w130,w131,w132,w133,w139,w134]),(p202,[w164,w130,w131,w132,w133,w140]),(p191,[w129,w164,w130,w131,w132,w133,w140]),(none,[w164,w130,w131,w132,w133,w134,w140]),(p191,[w129,w163,w130,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v323 : b323.all evalRecord = true := by decide +kernel

def b324 : List Record := [(none,[w129,w130,w131,w165,w132,w133,w134]),(p192,[w166,w129,w130,w131,w132,w133,w134]),(none,[w129,w130,w131,w167,w133,w134]),(p191,[w129,w164,w130,w131,w167,w133,w134]),(p194,[w129,w130,w131,w132,w167,w133,w134]),(p192,[w129,w168,w130,w131,w132,w133,w134]),(p191,[w129,w130,w131,w132,w133,w169,w134]),(p208,[w129,w130,w131,w132,w133,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v324 : b324.all evalRecord = true := by decide +kernel

def b325 : List Record := [(p191,[w129,w164,w130,w131,w132,w133,w170]),(none,[w129,w130,w131,w132,w133,w134,w170]),(p191,[w129,w141,w164,w131,w132,w133,w134]),(none,[w129,w164,w131,w142,w132,w133,w134]),(p200,[w143,w129,w164,w131,w132,w133,w134]),(p194,[w129,w164,w131,w132,w144,w133,w134]),(p200,[w129,w145,w164,w131,w132,w133,w134]),(p191,[w129,w164,w131,w132,w133,w146,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v325 : b325.all evalRecord = true := by decide +kernel

def b326 : List Record := [(p202,[w129,w164,w131,w132,w133,w147]),(p191,[w129,w164,w130,w131,w132,w133,w147]),(none,[w129,w164,w131,w132,w133,w134,w147]),(p209,[w129,w164,w130,w131,w148,w133,w134]),(p209,[w129,w164,w130,w132,w148,w133,w134]),(p210,[w129,w164,w130,w131,w132,w149,w134]),(p210,[w129,w164,w130,w132,w133,w149,w134]),(none,[w129,w164,w130,w132,w133,w134,w151])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v326 : b326.all evalRecord = true := by decide +kernel

def b327 : List Record := [(p194,[w129,w164,w130,w131,w132,w134,w152]),(p191,[w129,w164,w130,w131,w133,w134,w152]),(p191,[w164,w130,w131,w132,w133,w134,w157]),(p191,[w129,w130,w131,w132,w133,w134,w171]),(p191,[w129,w164,w131,w132,w133,w134,w158]),(p202,[w129,w164,w130,w132,w133,w134,w159]),(p194,[w129,w164,w130,w131,w133,w160,w134]),(p191,[w129,w164,w130,w131,w132,w161,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v327 : b327.all evalRecord = true := by decide +kernel

def b328 : List Record := [(p191,[w129,w164,w130,w131,w162,w132,w133]),(none,[w129,w172,w131,w132,w133,w134]),(p191,[w128,w129,w172,w131,w132,w133,w134]),(p191,[w129,w164,w172,w131,w132,w133,w134]),(none,[w129,w164,w131,w173,w133,w134]),(p191,[w128,w129,w164,w131,w173,w133,w134]),(p194,[w129,w164,w131,w132,w173,w133,w134]),(none,[w129,w164,w131,w132,w174,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v328 : b328.all evalRecord = true := by decide +kernel

def b329 : List Record := [(p191,[w128,w129,w164,w131,w132,w174,w134]),(p191,[w129,w164,w131,w132,w133,w174,w134]),(none,[w129,w164,w131,w132,w133,w175]),(p191,[w128,w129,w164,w131,w132,w133,w175]),(none,[w129,w164,w131,w132,w133,w134,w175]),(p211,[w128,w164,w135,w132,w133,w134]),(p191,[w128,w129,w164,w135,w132,w133,w134]),(p201,[w128,w164,w131,w135,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v329 : b329.all evalRecord = true := by decide +kernel

def b330 : List Record := [(p194,[w128,w164,w131,w132,w137,w133,w134]),(p191,[w128,w129,w164,w131,w132,w139,w134]),(p212,[w128,w129,w164,w131,w132,w133,w140]),(p212,[w128,w164,w131,w132,w133,w134,w140]),(p201,[w128,w129,w131,w165,w132,w133,w134]),(p213,[w128,w129,w131,w167,w133,w134]),(p191,[w128,w129,w164,w131,w167,w133,w134]),(p194,[w128,w129,w131,w132,w167,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v330 : b330.all evalRecord = true := by decide +kernel

def b331 : List Record := [(p208,[w128,w129,w168,w131,w132,w133,w134]),(p208,[w128,w129,w164,w131,w132,w133,w170]),(p214,[w128,w129,w131,w132,w133,w134,w170]),(p209,[w128,w129,w164,w131,w148,w133,w134]),(p209,[w128,w129,w164,w132,w148,w133,w134]),(p210,[w128,w129,w164,w131,w132,w149,w134]),(p210,[w128,w129,w164,w132,w133,w149,w134]),(p211,[w128,w129,w164,w132,w133,w134,w151])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v331 : b331.all evalRecord = true := by decide +kernel

def b332 : List Record := [(p194,[w128,w129,w164,w131,w132,w134,w152]),(p191,[w128,w129,w164,w131,w133,w134,w152]),(p194,[w128,w129,w164,w131,w132,w133,w134,w154]),(p191,[w129,w164,w131,w132,w133,w134,w176]),(p211,[w128,w164,w131,w132,w133,w134,w157]),(p191,[w128,w129,w131,w132,w133,w134,w171]),(p211,[w128,w129,w164,w132,w133,w134,w159]),(p194,[w128,w129,w164,w131,w133,w160,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v332 : b332.all evalRecord = true := by decide +kernel

def b333 : List Record := [(p191,[w128,w129,w164,w131,w132,w161,w134]),(p191,[w128,w129,w164,w131,w162,w132,w133]),(p202,[w164,w131,w135,w132,w137,w133,w134]),(p207,[w164,w131,w135,w132,w139,w134]),(none,[w129,w164,w131,w135,w132,w139,w134]),(p202,[w164,w131,w135,w132,w133,w139,w134]),(p207,[w164,w131,w135,w132,w133,w140]),(none,[w129,w164,w131,w135,w132,w133,w140])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v333 : b333.all evalRecord = true := by decide +kernel

def b334 : List Record := [(none,[w164,w131,w135,w132,w133,w134,w140]),(none,[w129,w135,w165,w132,w133,w134]),(p202,[w129,w164,w135,w165,w132,w133,w134]),(none,[w129,w131,w135,w165,w132,w133,w134]),(p200,[w129,w163,w164,w131,w132,w133,w134]),(none,[w129,w131,w135,w142,w132,w133,w134]),(none,[w129,w131,w135,w167,w133,w134]),(p202,[w129,w164,w131,w135,w167,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v334 : b334.all evalRecord = true := by decide +kernel

def b335 : List Record := [(none,[w129,w131,w135,w132,w167,w133,w134]),(p195,[w129,w168,w131,w135,w132,w133,w134]),(p208,[w129,w164,w131,w135,w132,w133,w170]),(none,[w129,w131,w135,w132,w133,w134,w170]),(p197,[w129,w164,w135,w148,w133,w134]),(none,[w129,w164,w131,w135,w148,w133,w134]),(none,[w129,w164,w135,w132,w148,w133,w134]),(none,[w129,w164,w131,w135,w132,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v335 : b335.all evalRecord = true := by decide +kernel

def b336 : List Record := [(p202,[w129,w164,w135,w132,w133,w149,w134]),(none,[w129,w164,w135,w132,w133,w134,w151]),(p200,[w136,w129,w164,w131,w132,w133,w134]),(none,[w129,w164,w131,w132,w177,w133,w134]),(p200,[w138,w129,w164,w131,w132,w133,w134]),(p197,[w129,w164,w131,w132,w178,w134]),(none,[w129,w164,w131,w135,w132,w178,w134]),(p202,[w129,w164,w131,w132,w133,w178,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v336 : b336.all evalRecord = true := by decide +kernel

def b337 : List Record := [(p200,[w150,w129,w164,w131,w132,w133,w134]),(p202,[w129,w164,w131,w132,w133,w134,w179]),(none,[w129,w164,w131,w135,w132,w134,w152]),(none,[w129,w164,w131,w135,w133,w134,w152]),(none,[w129,w164,w131,w135,w132,w133,w134,w154]),(none,[w164,w131,w135,w132,w133,w134,w157]),(none,[w129,w131,w135,w132,w133,w134,w171]),(p202,[w129,w164,w135,w132,w133,w134,w159])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v337 : b337.all evalRecord = true := by decide +kernel

def b338 : List Record := [(p202,[w129,w164,w131,w132,w133,w134,w180]),(p215,[w129,w164,w131,w135,w133,w160,w134]),(none,[w129,w164,w131,w135,w132,w161,w134]),(p215,[w129,w164,w131,w135,w162,w132,w133]),(p216,[w129,w181,w131,w132,w133,w134]),(p200,[w136,w129,w181,w131,w132,w133,w134]),(p200,[w129,w164,w181,w131,w132,w133,w134]),(p216,[w129,w164,w182,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v338 : b338.all evalRecord = true := by decide +kernel

def b339 : List Record := [(p200,[w136,w129,w164,w182,w132,w133,w134]),(p216,[w129,w164,w131,w182,w132,w133,w134]),(p216,[w129,w164,w131,w132,w183,w134]),(p200,[w136,w129,w164,w131,w132,w183,w134]),(p200,[w129,w164,w131,w132,w133,w183,w134]),(p216,[w129,w164,w131,w132,w133,w184]),(p200,[w136,w129,w164,w131,w132,w133,w184]),(p200,[w129,w164,w131,w132,w133,w134,w184])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v339 : b339.all evalRecord = true := by decide +kernel

def b340 : List Record := [(p191,[w136,w129,w164,w131,w137,w133,w134]),(p200,[w136,w164,w131,w132,w137,w133,w134]),(p191,[w136,w129,w164,w131,w132,w139,w134]),(p191,[w136,w129,w164,w131,w132,w133,w140]),(p200,[w136,w164,w131,w132,w133,w134,w140]),(p217,[w136,w129,w131,w165,w132,w133,w134]),(p216,[w136,w129,w131,w167,w133,w134]),(p200,[w136,w129,w164,w131,w167,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v340 : b340.all evalRecord = true := by decide +kernel

def b341 : List Record := [(p200,[w136,w129,w131,w132,w167,w133,w134]),(p203,[w136,w129,w168,w131,w132,w133,w134]),(p200,[w136,w129,w164,w131,w132,w133,w170]),(p200,[w136,w129,w131,w132,w133,w134,w170]),(p209,[w136,w129,w164,w131,w148,w133,w134]),(p209,[w136,w129,w164,w132,w148,w133,w134]),(p210,[w136,w129,w164,w131,w132,w149,w134]),(p210,[w136,w129,w164,w132,w133,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v341 : b341.all evalRecord = true := by decide +kernel

def b342 : List Record := [(p200,[w136,w129,w164,w132,w133,w134,w151]),(p200,[w136,w129,w164,w131,w132,w134,w152]),(p200,[w136,w129,w164,w131,w133,w134,w152]),(p218,[w136,w129,w164,w131,w153,w133,w134]),(p200,[w129,w164,w131,w132,w133,w134,w185]),(p200,[w136,w164,w131,w132,w133,w134,w157]),(p200,[w136,w129,w131,w132,w133,w134,w171]),(p200,[w136,w129,w164,w132,w133,w134,w159])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v342 : b342.all evalRecord = true := by decide +kernel

def b343 : List Record := [(p200,[w136,w129,w164,w131,w133,w160,w134]),(p200,[w136,w129,w164,w131,w132,w161,w134]),(p200,[w136,w129,w164,w131,w162,w132,w133]),(p200,[w163,w164,w131,w132,w137,w133,w134]),(p193,[w131,w165,w132,w137,w133,w134]),(none,[w164,w131,w165,w132,w137,w133,w134]),(p200,[w166,w164,w131,w132,w137,w133,w134]),(p195,[w131,w137,w167,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v343 : b343.all evalRecord = true := by decide +kernel

def b344 : List Record := [(p216,[w164,w131,w137,w167,w133,w134]),(p216,[w131,w132,w137,w167,w133,w134]),(p200,[w164,w131,w132,w137,w167,w133,w134]),(p193,[w131,w132,w137,w144,w133,w134]),(p194,[w164,w131,w132,w137,w144,w133,w134]),(p219,[w168,w131,w132,w137,w133,w134]),(p200,[w168,w164,w131,w132,w137,w133,w134]),(p200,[w164,w131,w132,w137,w133,w169,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v344 : b344.all evalRecord = true := by decide +kernel

def b345 : List Record := [(p216,[w164,w131,w132,w137,w133,w170]),(none,[w131,w132,w137,w133,w134,w170]),(p200,[w164,w131,w132,w137,w133,w134,w170]),(p207,[w164,w137,w148,w133,w134]),(none,[w164,w131,w137,w148,w133,w134]),(p216,[w164,w132,w137,w148,w133,w134]),(p216,[w164,w131,w132,w137,w148,w133,w134]),(none,[w164,w131,w132,w137,w177,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v345 : b345.all evalRecord = true := by decide +kernel

def b346 : List Record := [(p207,[w164,w131,w132,w137,w149,w134]),(p220,[w164,w132,w137,w133,w149,w134]),(p202,[w164,w131,w132,w137,w133,w149,w134]),(p200,[w150,w164,w131,w132,w137,w133,w134]),(p216,[w164,w132,w137,w133,w134,w151]),(none,[w164,w131,w132,w137,w133,w134,w151]),(p216,[w164,w131,w132,w137,w134,w152]),(p202,[w164,w131,w137,w133,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v346 : b346.all evalRecord = true := by decide +kernel

def b347 : List Record := [(p200,[w164,w131,w132,w137,w133,w134,w152]),(p200,[w164,w131,w153,w132,w137,w133,w134]),(p202,[w164,w131,w137,w133,w134,w154]),(p200,[w164,w131,w132,w137,w133,w134,w154]),(p200,[w138,w164,w131,w132,w137,w133,w134]),(p207,[w164,w131,w132,w137,w134,w186]),(p202,[w164,w131,w132,w137,w133,w134,w186]),(p201,[w164,w131,w132,w133,w134,w187])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v347 : b347.all evalRecord = true := by decide +kernel

def b348 : List Record := [(none,[w164,w131,w132,w137,w133,w134,w187]),(p200,[w164,w131,w132,w137,w155,w133,w134]),(p200,[w164,w131,w132,w137,w133,w134,w156]),(p216,[w131,w132,w137,w133,w134,w171]),(p200,[w164,w131,w132,w137,w133,w134,w171]),(p216,[w164,w132,w137,w133,w134,w159]),(p221,[w164,w131,w132,w137,w133,w134,w159]),(p216,[w164,w131,w137,w133,w160,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v348 : b348.all evalRecord = true := by decide +kernel

def b349 : List Record := [(p200,[w164,w131,w132,w137,w133,w160,w134]),(p216,[w164,w131,w132,w133,w188,w134]),(p194,[w164,w131,w132,w137,w133,w188,w134]),(p202,[w164,w131,w132,w137,w161,w134]),(p200,[w164,w131,w132,w137,w161,w133,w134]),(p216,[w164,w131,w162,w132,w137,w133]),(p200,[w164,w131,w162,w132,w137,w133,w134]),(p207,[w164,w131,w132,w137,w139,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v349 : b349.all evalRecord = true := by decide +kernel

def b350 : List Record := [(p194,[w129,w164,w131,w132,w137,w139,w134]),(none,[w164,w131,w132,w137,w133,w139,w134]),(p194,[w129,w164,w131,w132,w137,w133,w140]),(none,[w164,w131,w132,w137,w133,w134,w140]),(none,[w129,w131,w165,w132,w137,w133,w134]),(none,[w129,w131,w137,w167,w133,w134]),(p194,[w129,w164,w131,w137,w167,w133,w134]),(p194,[w129,w131,w132,w137,w167,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v350 : b350.all evalRecord = true := by decide +kernel

def b351 : List Record := [(p200,[w166,w129,w164,w131,w132,w133,w134]),(p194,[w129,w131,w132,w137,w144,w133,w134]),(p222,[w129,w168,w131,w132,w137,w133,w134]),(p194,[w129,w164,w131,w132,w137,w133,w170]),(none,[w129,w131,w132,w137,w133,w134,w170]),(p191,[w129,w164,w137,w148,w133,w134]),(none,[w129,w164,w131,w137,w148,w133,w134]),(p194,[w129,w164,w132,w137,w148,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v351 : b351.all evalRecord = true := by decide +kernel

def b352 : List Record := [(p191,[w128,w129,w164,w131,w132,w133,w134]),(p210,[w129,w164,w131,w132,w137,w149,w134]),(p210,[w129,w164,w132,w137,w133,w149,w134]),(p198,[w129,w164,w132,w137,w133,w134,w151]),(none,[w129,w164,w131,w132,w137,w133,w134,w151]),(p194,[w129,w164,w131,w132,w137,w134,w152]),(none,[w129,w164,w131,w137,w133,w134,w152]),(none,[w129,w164,w131,w137,w133,w134,w154])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v352 : b352.all evalRecord = true := by decide +kernel

def b353 : List Record := [(none,[w129,w164,w131,w132,w134,w186]),(p194,[w129,w164,w131,w132,w137,w134,w186]),(none,[w129,w164,w131,w132,w133,w134,w186]),(p200,[w129,w164,w131,w153,w132,w133,w134]),(none,[w129,w164,w131,w132,w133,w134,w187]),(p194,[w164,w131,w132,w137,w133,w134,w157]),(p194,[w129,w131,w132,w137,w133,w134,w171]),(none,[w129,w164,w132,w137,w133,w134,w159])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v353 : b353.all evalRecord = true := by decide +kernel

def b354 : List Record := [(p194,[w129,w164,w131,w137,w133,w160,w134]),(p194,[w129,w164,w131,w132,w133,w188,w134]),(p198,[w129,w164,w131,w132,w137,w161,w134]),(p194,[w129,w164,w131,w162,w132,w137,w133]),(p202,[w129,w189,w131,w132,w133,w134]),(p200,[w138,w129,w189,w131,w132,w133,w134]),(p200,[w129,w164,w189,w131,w132,w133,w134]),(p202,[w129,w164,w190,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v354 : b354.all evalRecord = true := by decide +kernel

def b355 : List Record := [(p200,[w138,w129,w164,w190,w132,w133,w134]),(p201,[w129,w164,w131,w190,w132,w133,w134]),(p202,[w129,w164,w131,w191,w133,w134]),(p200,[w138,w129,w164,w131,w191,w133,w134]),(p200,[w129,w164,w131,w132,w191,w133,w134]),(p202,[w129,w164,w131,w132,w133,w192]),(p200,[w138,w129,w164,w131,w132,w133,w192]),(p200,[w129,w164,w131,w132,w133,w134,w192])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v355 : b355.all evalRecord = true := by decide +kernel

def b356 : List Record := [(p191,[w138,w129,w164,w131,w132,w139,w134]),(p200,[w138,w164,w131,w132,w133,w139,w134]),(p212,[w138,w129,w164,w131,w132,w133,w140]),(p212,[w138,w164,w131,w132,w133,w134,w140]),(p201,[w138,w129,w131,w165,w132,w133,w134]),(p197,[w138,w129,w131,w167,w133,w134]),(p200,[w138,w129,w164,w131,w167,w133,w134]),(p200,[w138,w129,w131,w132,w167,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v356 : b356.all evalRecord = true := by decide +kernel

def b357 : List Record := [(p203,[w138,w129,w168,w131,w132,w133,w134]),(p200,[w138,w129,w164,w131,w132,w133,w170]),(p200,[w138,w129,w131,w132,w133,w134,w170]),(p209,[w138,w129,w164,w131,w148,w133,w134]),(p209,[w138,w129,w164,w132,w148,w133,w134]),(p210,[w138,w129,w164,w131,w132,w149,w134]),(p210,[w138,w129,w164,w132,w133,w149,w134]),(p200,[w138,w129,w164,w132,w133,w134,w151])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v357 : b357.all evalRecord = true := by decide +kernel

def b358 : List Record := [(p200,[w138,w129,w164,w131,w132,w134,w152]),(p200,[w138,w129,w164,w131,w133,w134,w152]),(p200,[w129,w164,w131,w132,w133,w134,w193]),(p200,[w138,w164,w131,w132,w133,w134,w157]),(p200,[w138,w129,w131,w132,w133,w134,w171]),(p200,[w138,w129,w164,w132,w133,w134,w159]),(p200,[w138,w129,w164,w131,w133,w160,w134]),(p200,[w138,w129,w164,w131,w132,w161,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v358 : b358.all evalRecord = true := by decide +kernel

def b359 : List Record := [(p200,[w138,w129,w164,w131,w162,w132,w133]),(p207,[w164,w131,w132,w139,w140]),(none,[w129,w164,w131,w132,w139,w140]),(none,[w164,w131,w132,w139,w134,w140]),(none,[w129,w164,w131,w132,w139,w134,w140]),(p191,[w129,w163,w164,w131,w132,w139,w134]),(p197,[w129,w131,w165,w132,w139,w134]),(none,[w129,w164,w131,w165,w132,w139,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v359 : b359.all evalRecord = true := by decide +kernel

def b360 : List Record := [(p191,[w166,w129,w164,w131,w132,w139,w134]),(none,[w129,w131,w167,w139,w134]),(p207,[w129,w164,w131,w167,w139,w134]),(none,[w129,w131,w132,w167,w139,w134]),(p194,[w129,w164,w131,w132,w167,w139,w134]),(p223,[w129,w168,w131,w132,w139,w134]),(p191,[w129,w168,w164,w131,w132,w139,w134]),(p191,[w129,w164,w131,w132,w139,w146,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v360 : b360.all evalRecord = true := by decide +kernel

def b361 : List Record := [(p208,[w129,w164,w131,w132,w139,w170]),(none,[w129,w131,w132,w139,w134,w170]),(none,[w129,w164,w131,w132,w139,w134,w170]),(p197,[w129,w164,w131,w148,w139,w134]),(p191,[w129,w164,w132,w148,w139,w134]),(none,[w129,w164,w131,w132,w148,w139,w134]),(none,[w129,w164,w131,w132,w139,w178,w134]),(p224,[w150,w129,w164,w131,w132,w139,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v361 : b361.all evalRecord = true := by decide +kernel

def b362 : List Record := [(p216,[w129,w164,w132,w139,w134,w151]),(none,[w129,w164,w131,w132,w139,w134,w151]),(none,[w129,w164,w131,w132,w139,w134,w186]),(p194,[w129,w164,w131,w153,w132,w139,w134]),(p217,[w129,w164,w131,w132,w139,w134,w154]),(p191,[w129,w164,w131,w132,w155,w139,w134]),(p225,[w129,w164,w131,w132,w139,w134,w194]),(none,[w164,w131,w132,w139,w134,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v362 : b362.all evalRecord = true := by decide +kernel

def b363 : List Record := [(p191,[w129,w164,w131,w132,w139,w134,w157]),(p198,[w129,w131,w132,w139,w134,w171]),(p191,[w129,w164,w131,w132,w139,w134,w171]),(p207,[w129,w164,w132,w139,w134,w159]),(p221,[w129,w164,w131,w132,w139,w134,w159]),(p207,[w129,w164,w131,w139,w160,w134]),(p194,[w129,w164,w131,w132,w139,w160,w134]),(p217,[w129,w164,w131,w132,w195,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v363 : b363.all evalRecord = true := by decide +kernel

def b364 : List Record := [(p191,[w129,w164,w131,w132,w195,w139,w134]),(p216,[w129,w164,w131,w162,w132,w139]),(p217,[w129,w164,w131,w162,w132,w139,w134]),(p202,[w164,w131,w132,w133,w139,w140]),(p191,[w129,w164,w131,w132,w133,w139,w140]),(none,[w164,w131,w132,w133,w139,w134,w140]),(none,[w129,w131,w165,w132,w133,w139,w134]),(none,[w129,w131,w167,w133,w139,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v364 : b364.all evalRecord = true := by decide +kernel

def b365 : List Record := [(p191,[w129,w164,w131,w167,w133,w139,w134]),(none,[w129,w131,w132,w167,w133,w139,w134]),(p208,[w129,w168,w131,w132,w133,w139,w134]),(p191,[w129,w164,w131,w132,w139,w169,w134]),(p195,[w129,w168,w131,w132,w133,w134]),(p200,[w129,w168,w164,w131,w132,w133,w134]),(p208,[w129,w164,w131,w132,w133,w139,w170]),(p214,[w129,w131,w132,w133,w139,w134,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v365 : b365.all evalRecord = true := by decide +kernel

def b366 : List Record := [(p209,[w129,w164,w131,w148,w133,w139,w134]),(p209,[w129,w164,w132,w148,w133,w139,w134]),(none,[w129,w164,w131,w132,w139,w149,w134]),(p191,[w129,w164,w132,w133,w139,w149,w134]),(p202,[w129,w164,w132,w133,w139,w134,w151]),(none,[w129,w164,w131,w132,w139,w134,w152]),(p191,[w129,w164,w131,w133,w139,w134,w152]),(none,[w129,w164,w131,w132,w139,w134,w156])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v366 : b366.all evalRecord = true := by decide +kernel

def b367 : List Record := [(p200,[w129,w164,w131,w132,w155,w133,w134]),(none,[w129,w164,w131,w132,w133,w134,w194]),(p191,[w164,w131,w132,w133,w139,w134,w157]),(p191,[w129,w131,w132,w133,w139,w134,w171]),(p202,[w129,w164,w132,w133,w139,w134,w159]),(none,[w129,w164,w131,w133,w139,w160,w134]),(p191,[w129,w164,w131,w132,w161,w139,w134]),(p191,[w129,w164,w131,w132,w195,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v367 : b367.all evalRecord = true := by decide +kernel

def b368 : List Record := [(p191,[w129,w164,w131,w162,w132,w133,w139]),(p212,[w129,w163,w164,w131,w132,w133,w140]),(p199,[w129,w131,w165,w132,w133,w140]),(p212,[w129,w164,w131,w165,w132,w133,w140]),(p212,[w166,w129,w164,w131,w132,w133,w140]),(none,[w129,w131,w167,w133,w140]),(p202,[w129,w164,w131,w167,w133,w140]),(none,[w129,w131,w132,w167,w133,w140])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v368 : b368.all evalRecord = true := by decide +kernel

def b369 : List Record := [(p194,[w129,w164,w131,w132,w167,w133,w140]),(p195,[w129,w168,w131,w132,w133,w140]),(p212,[w129,w168,w164,w131,w132,w133,w140]),(p212,[w129,w164,w131,w132,w133,w169,w140]),(p196,[w129,w131,w132,w133,w140,w147]),(p212,[w129,w164,w131,w132,w133,w140,w147]),(p197,[w129,w164,w131,w148,w133,w140]),(p191,[w129,w164,w132,w148,w133,w140])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v369 : b369.all evalRecord = true := by decide +kernel

def b370 : List Record := [(none,[w129,w164,w131,w132,w148,w133,w140]),(p197,[w129,w164,w131,w132,w149,w140]),(p202,[w129,w164,w132,w133,w149,w140]),(p212,[w129,w164,w131,w132,w133,w149,w140]),(p212,[w196,w129,w164,w131,w132,w133,w140]),(p212,[w129,w164,w131,w132,w133,w140,w179]),(none,[w129,w164,w131,w132,w140,w152]),(p202,[w129,w164,w131,w133,w140,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v370 : b370.all evalRecord = true := by decide +kernel

def b371 : List Record := [(p202,[w129,w164,w131,w132,w133,w140,w152]),(p202,[w129,w164,w131,w197,w133,w140]),(p194,[w129,w164,w131,w197,w132,w133,w140]),(p212,[w129,w164,w131,w132,w133,w140,w187]),(p212,[w129,w164,w131,w132,w198,w133,w140]),(p212,[w129,w164,w131,w132,w133,w140,w194]),(none,[w164,w131,w132,w133,w140,w157]),(p191,[w129,w164,w131,w132,w133,w140,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v371 : b371.all evalRecord = true := by decide +kernel

def b372 : List Record := [(p202,[w129,w131,w132,w133,w140,w171]),(p212,[w129,w164,w131,w132,w133,w140,w171]),(none,[w129,w164,w132,w133,w140,w159]),(p212,[w129,w164,w131,w132,w133,w140,w159]),(none,[w129,w164,w131,w133,w160,w140]),(p194,[w129,w164,w131,w132,w133,w160,w140]),(p202,[w129,w164,w131,w132,w161,w140]),(p212,[w129,w164,w131,w132,w161,w133,w140])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v372 : b372.all evalRecord = true := by decide +kernel

def b373 : List Record := [(p202,[w129,w164,w131,w199,w132,w133]),(p212,[w129,w164,w131,w199,w132,w133,w140]),(p212,[w163,w164,w131,w132,w133,w134,w140]),(p201,[w131,w165,w132,w133,w134,w140]),(p212,[w164,w131,w165,w132,w133,w134,w140]),(p212,[w166,w164,w131,w132,w133,w134,w140]),(p199,[w131,w167,w133,w134,w140]),(p201,[w164,w131,w167,w133,w134,w140])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v373 : b373.all evalRecord = true := by decide +kernel

def b374 : List Record := [(p216,[w131,w132,w167,w133,w134,w140]),(p200,[w164,w131,w132,w167,w133,w134,w140]),(p226,[w168,w131,w132,w133,w134,w140]),(p212,[w168,w164,w131,w132,w133,w134,w140]),(p212,[w164,w131,w132,w133,w169,w134,w140]),(p193,[w131,w132,w133,w140,w170]),(p201,[w164,w131,w132,w133,w140,w170]),(none,[w131,w132,w133,w134,w140,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v374 : b374.all evalRecord = true := by decide +kernel

def b375 : List Record := [(p200,[w164,w131,w132,w133,w134,w140,w170]),(p227,[w131,w132,w133,w134,w140,w147]),(p212,[w164,w131,w132,w133,w134,w140,w147]),(p201,[w164,w131,w148,w133,w134,w140]),(p216,[w164,w132,w148,w133,w134,w140]),(p201,[w164,w131,w132,w148,w133,w134,w140]),(p201,[w164,w131,w132,w149,w134,w140]),(p220,[w164,w132,w133,w149,w134,w140])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v375 : b375.all evalRecord = true := by decide +kernel

def b376 : List Record := [(p212,[w164,w131,w132,w133,w149,w134,w140]),(p212,[w150,w164,w131,w132,w133,w134,w140]),(p193,[w164,w132,w133,w140,w151]),(p201,[w164,w131,w132,w133,w140,w151]),(none,[w164,w132,w133,w134,w140,w151]),(p201,[w164,w131,w132,w133,w134,w140,w151]),(p212,[w196,w164,w131,w132,w133,w134,w140]),(p212,[w164,w131,w132,w133,w134,w140,w179])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v376 : b376.all evalRecord = true := by decide +kernel

def b377 : List Record := [(p216,[w164,w131,w132,w134,w140,w152]),(p201,[w164,w131,w133,w134,w140,w152]),(p200,[w164,w131,w132,w133,w134,w140,w152]),(p200,[w164,w131,w153,w132,w133,w134,w140]),(p200,[w164,w131,w132,w133,w134,w154,w140]),(p201,[w164,w131,w197,w133,w134,w140]),(p200,[w164,w131,w197,w132,w133,w134,w140]),(p212,[w164,w131,w132,w133,w134,w140,w187])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v377 : b377.all evalRecord = true := by decide +kernel

def b378 : List Record := [(p212,[w164,w131,w132,w155,w133,w134,w140]),(p201,[w164,w131,w132,w133,w140,w156]),(p200,[w164,w131,w132,w133,w134,w140,w156]),(p212,[w164,w131,w132,w198,w133,w134,w140]),(p212,[w164,w131,w132,w133,w134,w140,w194]),(p201,[w131,w132,w133,w134,w140,w171]),(p212,[w164,w131,w132,w133,w134,w140,w171]),(p201,[w164,w132,w133,w134,w140,w159])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v378 : b378.all evalRecord = true := by decide +kernel

def b379 : List Record := [(p212,[w164,w131,w132,w133,w134,w140,w159]),(p216,[w164,w131,w133,w160,w134,w140]),(p200,[w164,w131,w132,w133,w160,w134,w140]),(p201,[w164,w131,w132,w161,w134,w140]),(p212,[w164,w131,w132,w161,w133,w134,w140]),(p202,[w164,w131,w162,w132,w133,w140]),(p200,[w164,w131,w162,w132,w133,w134,w140]),(p193,[w164,w131,w199,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v379 : b379.all evalRecord = true := by decide +kernel

def b380 : List Record := [(p212,[w164,w131,w199,w132,w133,w134,w140]),(none,[w129,w131,w165,w132,w133,w134,w140]),(none,[w129,w131,w167,w133,w134,w140]),(none,[w129,w164,w131,w167,w133,w134,w140]),(none,[w129,w131,w132,w167,w133,w134,w140]),(none,[w129,w168,w131,w132,w133,w134,w140]),(none,[w129,w131,w132,w133,w140,w170]),(none,[w129,w164,w131,w132,w133,w140,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v380 : b380.all evalRecord = true := by decide +kernel

def b381 : List Record := [(none,[w129,w131,w132,w133,w134,w140,w170]),(none,[w129,w131,w132,w133,w134,w140,w147]),(none,[w129,w164,w131,w148,w133,w134,w140]),(p191,[w129,w164,w132,w148,w133,w134,w140]),(none,[w129,w164,w131,w132,w148,w133,w134,w140]),(none,[w129,w164,w131,w132,w149,w134,w140]),(p220,[w129,w164,w132,w133,w149,w134,w140]),(p212,[w150,w129,w164,w131,w132,w133,w140])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v381 : b381.all evalRecord = true := by decide +kernel

def b382 : List Record := [(none,[w129,w164,w132,w133,w140,w151]),(none,[w129,w164,w131,w132,w133,w140,w151]),(none,[w129,w164,w132,w133,w134,w140,w151]),(p201,[w196,w129,w164,w131,w132,w133,w134]),(none,[w129,w164,w131,w132,w134,w140,w152]),(none,[w129,w164,w131,w133,w134,w140,w152]),(p194,[w129,w164,w131,w153,w132,w133,w140]),(none,[w129,w164,w131,w132,w133,w154,w140])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v382 : b382.all evalRecord = true := by decide +kernel

def b383 : List Record := [(p228,[w129,w164,w131,w197,w133,w134]),(p200,[w129,w164,w131,w197,w132,w133,w134]),(none,[w129,w164,w131,w197,w133,w134,w140]),(p212,[w129,w164,w131,w132,w155,w133,w140]),(none,[w129,w164,w131,w132,w133,w140,w156]),(p200,[w129,w164,w131,w132,w198,w133,w134]),(none,[w164,w131,w132,w133,w134,w140,w157]),(none,[w129,w131,w132,w133,w134,w140,w171])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v383 : b383.all evalRecord = true := by decide +kernel

def b384 : List Record := [(none,[w129,w164,w132,w133,w134,w140,w159]),(none,[w129,w164,w131,w133,w160,w134,w140]),(none,[w129,w164,w131,w132,w161,w134,w140]),(none,[w129,w164,w131,w162,w132,w133,w140]),(none,[w129,w164,w131,w199,w132,w133,w134]),(p202,[w200,w164,w131,w132,w133,w134]),(p191,[w129,w200,w164,w131,w132,w133,w134]),(p200,[w163,w200,w164,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v384 : b384.all evalRecord = true := by decide +kernel

def b385 : List Record := [(p202,[w129,w164,w131,w201,w133,w134]),(p200,[w129,w163,w164,w131,w201,w133,w134]),(p200,[w129,w164,w131,w132,w201,w133,w134]),(p202,[w129,w164,w131,w132,w202,w134]),(p200,[w129,w163,w164,w131,w132,w202,w134]),(p200,[w129,w164,w131,w132,w133,w202,w134]),(p202,[w129,w164,w131,w132,w133,w203]),(p200,[w129,w163,w164,w131,w132,w133,w203])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v385 : b385.all evalRecord = true := by decide +kernel

def b386 : List Record := [(p200,[w129,w164,w131,w132,w133,w134,w203]),(p200,[w129,w163,w164,w165,w132,w133,w134]),(p201,[w129,w163,w131,w165,w132,w133,w134]),(p216,[w129,w163,w131,w167,w133,w134]),(p200,[w129,w163,w164,w131,w167,w133,w134]),(p200,[w129,w163,w131,w132,w167,w133,w134]),(p229,[w129,w168,w163,w131,w132,w133,w134]),(p200,[w129,w163,w164,w131,w132,w133,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v386 : b386.all evalRecord = true := by decide +kernel

def b387 : List Record := [(p200,[w129,w163,w131,w132,w133,w134,w170]),(p209,[w129,w163,w164,w131,w148,w133,w134]),(p209,[w129,w163,w164,w132,w148,w133,w134]),(p210,[w129,w163,w164,w131,w132,w149,w134]),(p210,[w129,w163,w164,w132,w133,w149,w134]),(p200,[w129,w163,w164,w132,w133,w134,w151]),(p200,[w129,w163,w164,w131,w132,w134,w152]),(p200,[w129,w163,w164,w131,w133,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v387 : b387.all evalRecord = true := by decide +kernel

def b388 : List Record := [(p200,[w163,w164,w131,w132,w133,w134,w157]),(p200,[w129,w164,w131,w132,w133,w134,w204]),(p200,[w129,w163,w131,w132,w133,w134,w171]),(p200,[w129,w163,w164,w132,w133,w134,w159]),(p200,[w129,w163,w164,w131,w133,w160,w134]),(p200,[w129,w163,w164,w131,w132,w161,w134]),(p200,[w129,w163,w164,w131,w162,w132,w133]),(none,[w129,w131,w165,w142,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v388 : b388.all evalRecord = true := by decide +kernel

def b389 : List Record := [(none,[w129,w131,w165,w148,w133,w134]),(p193,[w129,w165,w132,w148,w133,w134]),(none,[w129,w131,w165,w132,w148,w133,w134]),(none,[w129,w165,w132,w149,w134]),(none,[w129,w131,w165,w132,w149,w134]),(none,[w129,w165,w132,w133,w149,w134]),(p201,[w129,w131,w165,w132,w133,w149,w134]),(p201,[w150,w129,w131,w165,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v389 : b389.all evalRecord = true := by decide +kernel

def b390 : List Record := [(p193,[w129,w165,w132,w133,w134,w151]),(none,[w129,w131,w165,w132,w133,w134,w151]),(p201,[w166,w129,w131,w165,w132,w133,w134]),(none,[w129,w131,w205,w133,w134]),(none,[w129,w131,w165,w205,w133,w134]),(p193,[w129,w131,w132,w205,w133,w134]),(none,[w129,w131,w165,w132,w205,w133,w134]),(p201,[w129,w168,w131,w165,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v390 : b390.all evalRecord = true := by decide +kernel

def b391 : List Record := [(p201,[w129,w131,w165,w132,w133,w206,w134]),(none,[w129,w131,w132,w133,w134,w207]),(none,[w129,w131,w165,w132,w133,w134,w207]),(p193,[w129,w131,w165,w132,w134,w152]),(none,[w129,w131,w165,w133,w134,w152]),(none,[w129,w131,w165,w132,w133,w134,w152]),(p217,[w129,w131,w165,w153,w132,w133,w134]),(p217,[w129,w131,w165,w132,w133,w134,w154])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v391 : b391.all evalRecord = true := by decide +kernel

def b392 : List Record := [(p201,[w129,w131,w165,w132,w155,w133,w134]),(none,[w129,w131,w165,w132,w133,w134,w156]),(none,[w131,w165,w132,w133,w134,w157]),(p198,[w129,w131,w165,w132,w133,w134,w157]),(none,[w129,w165,w132,w133,w134,w159]),(p201,[w129,w131,w165,w132,w133,w134,w159]),(p217,[w129,w131,w132,w133,w134,w208]),(p201,[w129,w131,w165,w132,w133,w134,w208])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v392 : b392.all evalRecord = true := by decide +kernel

def b393 : List Record := [(none,[w129,w131,w165,w133,w160,w134]),(p217,[w129,w131,w165,w132,w133,w160,w134]),(none,[w129,w131,w165,w132,w161,w134]),(p201,[w129,w131,w165,w132,w161,w133,w134]),(p193,[w129,w131,w165,w162,w132,w133]),(p217,[w129,w131,w165,w162,w132,w133,w134]),(none,[w129,w131,w165,w167,w133,w134]),(p201,[w129,w164,w131,w165,w167,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v393 : b393.all evalRecord = true := by decide +kernel

def b394 : List Record := [(none,[w129,w131,w165,w132,w167,w133,w134]),(p201,[w129,w131,w165,w132,w133,w169,w134]),(p201,[w129,w164,w131,w165,w132,w133,w170]),(none,[w129,w131,w165,w132,w133,w134,w170]),(p201,[w129,w164,w131,w165,w148,w133,w134]),(none,[w129,w164,w165,w132,w148,w133,w134]),(p207,[w129,w164,w165,w132,w149,w134]),(p201,[w129,w164,w131,w165,w132,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v394 : b394.all evalRecord = true := by decide +kernel

def b395 : List Record := [(p201,[w129,w164,w165,w132,w133,w149,w134]),(none,[w129,w164,w165,w132,w133,w134,w151]),(p202,[w129,w164,w131,w205,w133,w134]),(p201,[w129,w164,w131,w165,w205,w133,w134]),(none,[w129,w164,w131,w132,w205,w133,w134]),(p201,[w129,w164,w131,w132,w133,w206,w134]),(none,[w129,w164,w131,w132,w133,w134,w207]),(none,[w129,w164,w131,w165,w132,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v395 : b395.all evalRecord = true := by decide +kernel

def b396 : List Record := [(p201,[w129,w164,w131,w165,w133,w134,w152]),(none,[w164,w131,w165,w132,w133,w134,w157]),(p201,[w129,w131,w165,w132,w133,w134,w171]),(p201,[w129,w164,w165,w132,w133,w134,w159]),(p201,[w129,w164,w131,w132,w133,w134,w208]),(p201,[w129,w164,w131,w165,w133,w160,w134]),(p201,[w129,w164,w131,w165,w132,w161,w134]),(p221,[w129,w164,w131,w165,w162,w132,w133])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v396 : b396.all evalRecord = true := by decide +kernel

def b397 : List Record := [(p202,[w209,w164,w131,w132,w133,w134]),(p200,[w166,w209,w164,w131,w132,w133,w134]),(p191,[w129,w209,w164,w131,w132,w133,w134]),(p202,[w129,w164,w210,w132,w133,w134]),(p200,[w166,w129,w164,w210,w132,w133,w134]),(p201,[w129,w164,w131,w210,w132,w133,w134]),(p202,[w129,w164,w131,w132,w211,w134]),(p200,[w166,w129,w164,w131,w132,w211,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v397 : b397.all evalRecord = true := by decide +kernel

def b398 : List Record := [(p200,[w129,w164,w131,w132,w133,w211,w134]),(p202,[w129,w164,w131,w132,w133,w212]),(p200,[w166,w129,w164,w131,w132,w133,w212]),(p200,[w129,w164,w131,w132,w133,w134,w212]),(p216,[w166,w129,w131,w167,w133,w134]),(p200,[w166,w129,w164,w131,w167,w133,w134]),(p200,[w166,w129,w131,w132,w167,w133,w134]),(p203,[w166,w129,w168,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v398 : b398.all evalRecord = true := by decide +kernel

def b399 : List Record := [(p200,[w166,w129,w164,w131,w132,w133,w170]),(p200,[w166,w129,w131,w132,w133,w134,w170]),(p209,[w166,w129,w164,w131,w148,w133,w134]),(p209,[w166,w129,w164,w132,w148,w133,w134]),(p210,[w166,w129,w164,w131,w132,w149,w134]),(p210,[w166,w129,w164,w132,w133,w149,w134]),(p200,[w166,w129,w164,w132,w133,w134,w151]),(p200,[w166,w129,w164,w131,w132,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v399 : b399.all evalRecord = true := by decide +kernel

def b400 : List Record := [(p200,[w166,w129,w164,w131,w133,w134,w152]),(p200,[w129,w164,w131,w132,w133,w134,w213]),(p200,[w166,w164,w131,w132,w133,w134,w157]),(p200,[w166,w129,w131,w132,w133,w134,w171]),(p200,[w166,w129,w164,w132,w133,w134,w159]),(p200,[w166,w129,w164,w131,w133,w160,w134]),(p200,[w166,w129,w164,w131,w132,w161,w134]),(p200,[w166,w129,w164,w131,w162,w132,w133])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v400 : b400.all evalRecord = true := by decide +kernel

def b401 : List Record := [(p195,[w131,w167,w144,w133,w134]),(none,[w129,w131,w167,w144,w133,w134]),(none,[w129,w131,w167,w205,w133,w134]),(none,[w129,w131,w167,w149,w134]),(p230,[w129,w167,w133,w149,w134]),(none,[w129,w131,w167,w133,w149,w134]),(p199,[w150,w129,w131,w167,w133,w134]),(none,[w129,w167,w133,w134,w151])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v401 : b401.all evalRecord = true := by decide +kernel

def b402 : List Record := [(none,[w129,w131,w167,w133,w134,w151]),(p216,[w129,w168,w131,w167,w133,w134]),(none,[w129,w131,w167,w133,w134,w214]),(p216,[w129,w131,w153,w167,w133,w134]),(none,[w129,w131,w167,w133,w134,w215]),(p195,[w129,w131,w167,w155,w133,w134]),(p195,[w129,w131,w167,w133,w134,w156]),(none,[w131,w167,w133,w134,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v402 : b402.all evalRecord = true := by decide +kernel

def b403 : List Record := [(p197,[w129,w131,w167,w133,w134,w157]),(none,[w129,w167,w133,w134,w159]),(p199,[w129,w131,w167,w133,w134,w159]),(p230,[w129,w131,w133,w216,w134]),(p216,[w129,w131,w167,w133,w216,w134]),(p195,[w129,w131,w167,w161,w134]),(p195,[w129,w131,w167,w161,w133,w134]),(p195,[w129,w131,w162,w167,w133])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v403 : b403.all evalRecord = true := by decide +kernel

def b404 : List Record := [(p230,[w129,w131,w162,w167,w133,w134]),(p216,[w164,w131,w167,w144,w133,w134]),(p194,[w129,w164,w131,w167,w144,w133,w134]),(p200,[w129,w168,w164,w131,w167,w133,w134]),(p202,[w129,w131,w167,w133,w169,w134]),(p200,[w129,w164,w131,w167,w133,w169,w134]),(p202,[w129,w164,w131,w167,w133,w170]),(none,[w129,w131,w167,w133,w134,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v404 : b404.all evalRecord = true := by decide +kernel

def b405 : List Record := [(p200,[w129,w164,w131,w167,w133,w134,w170]),(none,[w129,w164,w131,w167,w205,w133,w134]),(p207,[w129,w164,w131,w167,w149,w134]),(p220,[w129,w164,w167,w133,w149,w134]),(p201,[w129,w164,w131,w167,w133,w149,w134]),(p200,[w150,w129,w164,w131,w167,w133,w134]),(p202,[w129,w164,w167,w133,w134,w151]),(none,[w129,w164,w131,w167,w133,w134,w151])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v405 : b405.all evalRecord = true := by decide +kernel

def b406 : List Record := [(p202,[w129,w164,w131,w133,w134,w214]),(p200,[w129,w164,w131,w167,w133,w134,w214]),(p200,[w129,w164,w131,w153,w167,w133,w134]),(p200,[w129,w164,w131,w167,w133,w134,w215]),(p200,[w129,w164,w131,w167,w155,w133,w134]),(p200,[w129,w164,w131,w167,w133,w134,w156]),(p202,[w164,w131,w167,w133,w134,w157]),(p191,[w129,w164,w131,w167,w133,w134,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v406 : b406.all evalRecord = true := by decide +kernel

def b407 : List Record := [(p202,[w129,w131,w167,w133,w134,w171]),(p200,[w129,w164,w131,w167,w133,w134,w171]),(p202,[w129,w164,w167,w133,w134,w159]),(p201,[w129,w164,w131,w167,w133,w134,w159]),(p216,[w129,w164,w131,w133,w216,w134]),(p200,[w129,w164,w131,w167,w133,w216,w134]),(p202,[w129,w164,w131,w167,w161,w134]),(p200,[w129,w164,w131,w167,w161,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v407 : b407.all evalRecord = true := by decide +kernel

def b408 : List Record := [(p216,[w129,w164,w131,w162,w167,w133]),(p200,[w129,w164,w131,w162,w167,w133,w134]),(p203,[w131,w132,w167,w144,w133,w134]),(p194,[w129,w131,w132,w167,w144,w133,w134]),(none,[w129,w131,w167,w148,w133,w134]),(p216,[w129,w132,w167,w148,w133,w134]),(p216,[w129,w131,w132,w167,w148,w133,w134]),(none,[w129,w131,w132,w167,w205,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v408 : b408.all evalRecord = true := by decide +kernel

def b409 : List Record := [(p193,[w129,w131,w132,w167,w149,w134]),(p220,[w129,w132,w167,w133,w149,w134]),(none,[w129,w131,w132,w167,w133,w149,w134]),(p200,[w150,w129,w131,w132,w167,w133,w134]),(p216,[w129,w132,w167,w133,w134,w151]),(none,[w129,w131,w132,w167,w133,w134,w151]),(p216,[w129,w131,w132,w167,w134,w152]),(none,[w129,w131,w167,w133,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v409 : b409.all evalRecord = true := by decide +kernel

def b410 : List Record := [(p200,[w129,w131,w132,w167,w133,w134,w152]),(p200,[w129,w131,w153,w132,w167,w133,w134]),(none,[w129,w131,w167,w133,w134,w154]),(p200,[w129,w131,w132,w167,w133,w134,w154]),(p200,[w129,w168,w131,w132,w167,w133,w134]),(p200,[w129,w131,w132,w167,w133,w134,w214]),(none,[w129,w131,w132,w133,w134,w215]),(p200,[w129,w131,w132,w167,w133,w134,w215])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v410 : b410.all evalRecord = true := by decide +kernel

def b411 : List Record := [(p200,[w129,w131,w132,w167,w155,w133,w134]),(p200,[w129,w131,w132,w167,w133,w134,w156]),(p216,[w131,w132,w167,w133,w134,w157]),(p194,[w129,w131,w132,w167,w133,w134,w157]),(p216,[w129,w132,w167,w133,w134,w159]),(none,[w129,w131,w132,w167,w133,w134,w159]),(p216,[w129,w131,w167,w133,w160,w134]),(p200,[w129,w131,w132,w167,w133,w160,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v411 : b411.all evalRecord = true := by decide +kernel

def b412 : List Record := [(p216,[w129,w131,w132,w133,w216,w134]),(p200,[w129,w131,w132,w167,w133,w216,w134]),(none,[w129,w131,w132,w167,w161,w134]),(p200,[w129,w131,w132,w167,w161,w133,w134]),(p216,[w129,w131,w162,w132,w167,w133]),(p200,[w129,w131,w162,w132,w167,w133,w134]),(p200,[w164,w131,w132,w167,w144,w133,w134]),(p200,[w129,w131,w132,w167,w133,w169,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v412 : b412.all evalRecord = true := by decide +kernel

def b413 : List Record := [(p200,[w129,w164,w131,w132,w167,w133,w170]),(p200,[w129,w131,w132,w167,w133,w134,w170]),(p216,[w129,w164,w131,w167,w148,w133,w134]),(p200,[w129,w164,w132,w167,w148,w133,w134]),(p210,[w129,w164,w131,w132,w167,w149,w134]),(p210,[w129,w164,w132,w167,w133,w149,w134]),(p200,[w129,w164,w132,w167,w133,w134,w151]),(p200,[w129,w164,w131,w132,w167,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v413 : b413.all evalRecord = true := by decide +kernel

def b414 : List Record := [(p200,[w129,w164,w131,w167,w133,w134,w152]),(p200,[w129,w164,w131,w167,w133,w134,w154]),(p200,[w129,w164,w131,w132,w133,w134,w214]),(p200,[w129,w164,w131,w132,w133,w134,w215]),(p200,[w164,w131,w132,w167,w133,w134,w157]),(p200,[w129,w131,w132,w167,w133,w134,w171]),(p200,[w129,w164,w132,w167,w133,w134,w159]),(p200,[w129,w164,w131,w167,w133,w160,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v414 : b414.all evalRecord = true := by decide +kernel

def b415 : List Record := [(p200,[w129,w164,w131,w132,w133,w216,w134]),(p200,[w129,w164,w131,w132,w167,w161,w134]),(p200,[w129,w164,w131,w162,w132,w167,w133]),(p195,[w217,w131,w132,w133,w134]),(p195,[w129,w217,w131,w132,w133,w134]),(p195,[w168,w217,w131,w132,w133,w134]),(p208,[w129,w168,w217,w131,w132,w133,w134]),(p195,[w129,w218,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v415 : b415.all evalRecord = true := by decide +kernel

def b416 : List Record := [(p195,[w129,w168,w218,w132,w133,w134]),(none,[w129,w131,w218,w132,w133,w134]),(p226,[w129,w168,w131,w218,w132,w133,w134]),(p195,[w129,w131,w219,w133,w134]),(p195,[w129,w168,w131,w219,w133,w134]),(p219,[w129,w131,w132,w219,w133,w134]),(p203,[w129,w168,w131,w132,w219,w133,w134]),(p195,[w129,w131,w132,w133,w220])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v416 : b416.all evalRecord = true := by decide +kernel

def b417 : List Record := [(p195,[w129,w168,w131,w132,w133,w220]),(p195,[w129,w131,w132,w133,w134,w220]),(p203,[w129,w168,w131,w132,w133,w134,w220]),(p195,[w129,w168,w131,w148,w133,w134]),(p219,[w129,w168,w132,w148,w133,w134]),(p219,[w129,w168,w131,w132,w148,w133,w134]),(p223,[w129,w168,w131,w132,w149,w134]),(p231,[w129,w168,w132,w133,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v417 : b417.all evalRecord = true := by decide +kernel

def b418 : List Record := [(p226,[w129,w168,w131,w132,w133,w149,w134]),(p203,[w150,w129,w168,w131,w132,w133,w134]),(p195,[w129,w168,w132,w133,w134,w151]),(none,[w129,w168,w131,w132,w133,w134,w151]),(p219,[w129,w168,w131,w132,w134,w152]),(p195,[w129,w168,w131,w133,w134,w152]),(p203,[w129,w168,w131,w132,w133,w134,w152]),(p203,[w129,w168,w131,w153,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v418 : b418.all evalRecord = true := by decide +kernel

def b419 : List Record := [(p203,[w129,w168,w131,w132,w133,w134,w154]),(p232,[w129,w168,w131,w132,w155,w134]),(p203,[w129,w168,w131,w132,w155,w133,w134]),(p203,[w129,w168,w131,w132,w133,w134,w156]),(p195,[w168,w131,w132,w133,w134,w157]),(p208,[w129,w168,w131,w132,w133,w134,w157]),(p195,[w129,w131,w132,w133,w134,w221]),(p203,[w129,w168,w131,w132,w133,w134,w221])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v419 : b419.all evalRecord = true := by decide +kernel

def b420 : List Record := [(p195,[w129,w168,w132,w133,w134,w159]),(p226,[w129,w168,w131,w132,w133,w134,w159]),(p219,[w129,w168,w131,w133,w160,w134]),(p203,[w129,w168,w131,w132,w133,w160,w134]),(p195,[w129,w168,w131,w132,w161,w134]),(p203,[w129,w168,w131,w132,w161,w133,w134]),(p219,[w129,w168,w131,w162,w132,w133]),(p203,[w129,w168,w131,w162,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v420 : b420.all evalRecord = true := by decide +kernel

def b421 : List Record := [(p202,[w217,w164,w131,w132,w133,w134]),(p191,[w129,w217,w164,w131,w132,w133,w134]),(p200,[w168,w217,w164,w131,w132,w133,w134]),(p202,[w129,w164,w218,w132,w133,w134]),(p200,[w129,w168,w164,w218,w132,w133,w134]),(p201,[w129,w164,w131,w218,w132,w133,w134]),(p202,[w129,w164,w131,w219,w133,w134]),(p200,[w129,w168,w164,w131,w219,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v421 : b421.all evalRecord = true := by decide +kernel

def b422 : List Record := [(p200,[w129,w164,w131,w132,w219,w133,w134]),(p202,[w129,w164,w131,w132,w133,w220]),(p200,[w129,w168,w164,w131,w132,w133,w220]),(p200,[w129,w164,w131,w132,w133,w134,w220]),(p202,[w129,w168,w131,w132,w169,w134]),(p200,[w129,w168,w164,w131,w132,w169,w134]),(p200,[w129,w168,w131,w132,w133,w169,w134]),(p200,[w129,w168,w164,w131,w132,w133,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v422 : b422.all evalRecord = true := by decide +kernel

def b423 : List Record := [(p200,[w129,w168,w131,w132,w133,w134,w170]),(p209,[w129,w168,w164,w131,w148,w133,w134]),(p209,[w129,w168,w164,w132,w148,w133,w134]),(p210,[w129,w168,w164,w131,w132,w149,w134]),(p210,[w129,w168,w164,w132,w133,w149,w134]),(p200,[w129,w168,w164,w132,w133,w134,w151]),(p200,[w129,w168,w164,w131,w132,w134,w152]),(p200,[w129,w168,w164,w131,w133,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v423 : b423.all evalRecord = true := by decide +kernel

def b424 : List Record := [(p220,[w129,w168,w164,w131,w132,w155,w134]),(p200,[w168,w164,w131,w132,w133,w134,w157]),(p200,[w129,w164,w131,w132,w133,w134,w221]),(p200,[w129,w168,w131,w132,w133,w134,w171]),(p200,[w129,w168,w164,w132,w133,w134,w159]),(p200,[w129,w168,w164,w131,w133,w160,w134]),(p200,[w129,w168,w164,w131,w132,w161,w134]),(p200,[w129,w168,w164,w131,w162,w132,w133])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v424 : b424.all evalRecord = true := by decide +kernel

def b425 : List Record := [(p208,[w129,w131,w132,w133,w169,w170]),(p200,[w129,w164,w131,w132,w133,w169,w170]),(p200,[w129,w131,w132,w133,w169,w134,w170]),(p209,[w129,w164,w131,w148,w133,w169,w134]),(p209,[w129,w164,w132,w148,w133,w169,w134]),(p220,[w129,w164,w132,w169,w149,w134]),(p201,[w129,w164,w131,w132,w169,w149,w134]),(p200,[w129,w164,w132,w133,w169,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v425 : b425.all evalRecord = true := by decide +kernel

def b426 : List Record := [(p200,[w129,w164,w132,w133,w169,w134,w151]),(p200,[w129,w164,w131,w132,w169,w134,w152]),(p200,[w129,w164,w131,w133,w169,w134,w152]),(p200,[w129,w164,w131,w133,w169,w134,w214]),(p200,[w129,w164,w131,w132,w169,w134,w156]),(p200,[w129,w164,w131,w132,w133,w134,w222]),(p200,[w164,w131,w132,w133,w169,w134,w157]),(p200,[w129,w131,w132,w133,w169,w134,w171])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v426 : b426.all evalRecord = true := by decide +kernel

def b427 : List Record := [(p200,[w129,w164,w132,w133,w169,w134,w159]),(p200,[w129,w164,w131,w133,w169,w160,w134]),(p200,[w129,w164,w131,w132,w161,w169,w134]),(p200,[w129,w164,w131,w132,w223,w133,w134]),(p200,[w129,w164,w131,w162,w132,w133,w169]),(p201,[w164,w131,w132,w133,w170,w147]),(p214,[w129,w164,w131,w132,w133,w170,w147]),(p233,[w129,w164,w131,w148,w133,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v427 : b427.all evalRecord = true := by decide +kernel

def b428 : List Record := [(p233,[w129,w164,w132,w148,w133,w170]),(none,[w129,w164,w131,w132,w148,w133,w170]),(p207,[w129,w164,w131,w132,w149,w170]),(p220,[w129,w164,w132,w133,w149,w170]),(p201,[w129,w164,w131,w132,w133,w149,w170]),(p200,[w129,w224,w164,w131,w132,w133,w170]),(p214,[w129,w164,w131,w132,w133,w170,w207]),(p216,[w129,w164,w131,w132,w152,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v428 : b428.all evalRecord = true := by decide +kernel

def b429 : List Record := [(p208,[w129,w164,w131,w133,w152,w170]),(p200,[w129,w164,w131,w132,w133,w152,w170]),(p200,[w129,w164,w131,w225,w132,w133,w170]),(p200,[w129,w164,w131,w132,w133,w170,w215]),(p234,[w129,w164,w131,w132,w226,w170]),(p200,[w129,w164,w131,w132,w226,w133,w170]),(p200,[w129,w164,w131,w132,w133,w170,w222]),(p202,[w164,w131,w132,w133,w170,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v429 : b429.all evalRecord = true := by decide +kernel

def b430 : List Record := [(p208,[w129,w164,w131,w132,w133,w170,w157]),(p202,[w129,w131,w132,w133,w170,w171]),(p200,[w129,w164,w131,w132,w133,w170,w171]),(p202,[w129,w164,w132,w133,w159,w170]),(p201,[w129,w164,w131,w132,w133,w159,w170]),(p216,[w129,w164,w131,w133,w160,w170]),(p200,[w129,w164,w131,w132,w133,w160,w170]),(p208,[w129,w164,w131,w132,w161,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v430 : b430.all evalRecord = true := by decide +kernel

def b431 : List Record := [(p200,[w129,w164,w131,w132,w161,w133,w170]),(p216,[w129,w164,w227,w131,w132,w133]),(p200,[w129,w164,w227,w131,w132,w133,w170]),(p203,[w131,w132,w133,w134,w170,w147]),(p214,[w129,w131,w132,w133,w134,w170,w147]),(none,[w129,w131,w148,w133,w134,w170]),(p214,[w129,w132,w148,w133,w134,w170]),(none,[w129,w131,w132,w148,w133,w134,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v431 : b431.all evalRecord = true := by decide +kernel

def b432 : List Record := [(none,[w129,w131,w132,w149,w134,w170]),(p220,[w129,w132,w133,w149,w134,w170]),(none,[w129,w131,w132,w133,w149,w134,w170]),(p200,[w150,w129,w131,w132,w133,w134,w170]),(p193,[w129,w132,w133,w134,w170,w151]),(none,[w129,w131,w132,w133,w134,w170,w151]),(p200,[w129,w224,w131,w132,w133,w134,w170]),(p214,[w129,w131,w132,w133,w134,w170,w207])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v432 : b432.all evalRecord = true := by decide +kernel

def b433 : List Record := [(none,[w129,w131,w132,w134,w152,w170]),(none,[w129,w131,w133,w134,w152,w170]),(p200,[w129,w131,w132,w133,w134,w152,w170]),(p200,[w129,w131,w153,w132,w133,w134,w170]),(p200,[w129,w131,w132,w133,w134,w154,w170]),(p200,[w129,w131,w225,w132,w133,w134,w170]),(p200,[w129,w131,w132,w133,w134,w170,w215]),(p200,[w129,w131,w132,w155,w133,w134,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v433 : b433.all evalRecord = true := by decide +kernel

def b434 : List Record := [(none,[w129,w131,w132,w133,w156,w170]),(p200,[w129,w131,w132,w133,w134,w156,w170]),(p232,[w129,w131,w132,w226,w134]),(p195,[w129,w131,w132,w226,w133,w134]),(none,[w129,w131,w132,w226,w134,w170]),(p200,[w129,w131,w132,w226,w133,w134,w170]),(p200,[w129,w131,w132,w133,w134,w170,w222]),(none,[w131,w132,w133,w134,w170,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v434 : b434.all evalRecord = true := by decide +kernel

def b435 : List Record := [(p214,[w129,w131,w132,w133,w134,w170,w157]),(none,[w129,w132,w133,w134,w159,w170]),(p199,[w129,w131,w132,w133,w134,w159,w170]),(none,[w129,w131,w133,w160,w134,w170]),(p200,[w129,w131,w132,w133,w160,w134,w170]),(none,[w129,w131,w132,w161,w134,w170]),(p200,[w129,w131,w132,w161,w133,w134,w170]),(none,[w129,w131,w162,w132,w133,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v435 : b435.all evalRecord = true := by decide +kernel

def b436 : List Record := [(p200,[w129,w131,w162,w132,w133,w134,w170]),(p217,[w129,w227,w131,w132,w133,w134]),(p200,[w129,w227,w131,w132,w133,w134,w170]),(p200,[w164,w131,w132,w133,w134,w170,w147]),(p202,[w129,w164,w131,w148,w133,w134,w170]),(p200,[w129,w164,w132,w148,w133,w134,w170]),(p235,[w129,w164,w131,w132,w149,w134,w170]),(p200,[w129,w164,w132,w133,w149,w134,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v436 : b436.all evalRecord = true := by decide +kernel

def b437 : List Record := [(p200,[w150,w129,w164,w131,w132,w133,w170]),(p202,[w129,w164,w132,w133,w170,w151]),(none,[w129,w164,w131,w132,w133,w170,w151]),(p200,[w129,w164,w132,w133,w134,w170,w151]),(p200,[w129,w224,w164,w131,w132,w133,w134]),(p200,[w129,w164,w131,w132,w134,w152,w170]),(p200,[w129,w164,w131,w133,w134,w152,w170]),(p200,[w129,w164,w131,w153,w132,w133,w170])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v437 : b437.all evalRecord = true := by decide +kernel

def b438 : List Record := [(p200,[w129,w164,w131,w132,w133,w154,w170]),(p200,[w129,w164,w131,w225,w132,w133,w134]),(p200,[w129,w164,w131,w132,w155,w133,w170]),(p200,[w129,w164,w131,w132,w133,w156,w170]),(p236,[w129,w164,w131,w132,w226,w134]),(p200,[w129,w164,w131,w132,w226,w133,w134]),(p220,[w129,w164,w131,w132,w226,w134,w170]),(p200,[w164,w131,w132,w133,w134,w170,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v438 : b438.all evalRecord = true := by decide +kernel

def b439 : List Record := [(p200,[w129,w131,w132,w133,w134,w170,w171]),(p200,[w129,w164,w132,w133,w134,w159,w170]),(p200,[w129,w164,w131,w133,w160,w134,w170]),(p200,[w129,w164,w131,w132,w161,w134,w170]),(p200,[w129,w164,w131,w162,w132,w133,w170]),(p200,[w129,w164,w227,w131,w132,w133,w134]),(p209,[w228,w129,w164,w131,w148,w133,w134]),(p209,[w129,w164,w131,w148,w177,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v439 : b439.all evalRecord = true := by decide +kernel

def b440 : List Record := [(p209,[w129,w229,w164,w131,w148,w133,w134]),(none,[w129,w131,w148,w205,w133,w134]),(p209,[w129,w164,w131,w148,w205,w133,w134]),(p237,[w129,w164,w148,w149,w134]),(none,[w129,w164,w131,w148,w149,w134]),(p202,[w129,w164,w148,w133,w149,w134]),(p201,[w129,w164,w131,w148,w133,w149,w134]),(p201,[w150,w129,w164,w131,w148,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v440 : b440.all evalRecord = true := by decide +kernel

def b441 : List Record := [(none,[w129,w164,w131,w148,w133,w134,w151]),(p238,[w129,w164,w131,w148,w134,w230]),(p202,[w129,w164,w131,w133,w134,w230]),(p209,[w129,w164,w131,w148,w133,w134,w230]),(p202,[w129,w164,w131,w231,w148,w133,w134]),(p209,[w129,w164,w131,w148,w133,w134,w232]),(p209,[w129,w164,w131,w148,w155,w133,w134]),(p202,[w129,w164,w131,w148,w133,w134,w156])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v441 : b441.all evalRecord = true := by decide +kernel

def b442 : List Record := [(none,[w164,w131,w148,w133,w134,w157]),(p209,[w129,w164,w131,w148,w133,w134,w157]),(p202,[w129,w131,w148,w133,w134,w171]),(p209,[w129,w164,w131,w148,w133,w134,w171]),(none,[w129,w164,w148,w133,w134,w159]),(p201,[w129,w164,w131,w148,w133,w134,w159]),(p202,[w129,w164,w131,w133,w233,w134]),(p209,[w129,w164,w131,w148,w133,w233,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v442 : b442.all evalRecord = true := by decide +kernel

def b443 : List Record := [(p202,[w129,w164,w131,w148,w161,w134]),(p209,[w129,w164,w131,w148,w161,w133,w134]),(none,[w129,w164,w131,w162,w148,w133]),(none,[w129,w164,w131,w162,w148,w133,w134]),(p209,[w228,w129,w164,w132,w148,w133,w134]),(p209,[w129,w164,w132,w148,w177,w133,w134]),(p209,[w129,w229,w164,w132,w148,w133,w134]),(p239,[w129,w132,w148,w205,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v443 : b443.all evalRecord = true := by decide +kernel

def b444 : List Record := [(p209,[w129,w164,w132,w148,w205,w133,w134]),(p207,[w129,w164,w148,w134,w152]),(p216,[w129,w164,w132,w148,w134,w152]),(p191,[w129,w164,w148,w133,w134,w152]),(p200,[w129,w164,w132,w148,w133,w134,w152]),(p200,[w129,w164,w153,w132,w148,w133,w134]),(p200,[w129,w164,w132,w148,w133,w134,w154]),(p240,[w129,w164,w132,w148,w134,w230])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v444 : b444.all evalRecord = true := by decide +kernel

def b445 : List Record := [(p220,[w129,w164,w132,w133,w134,w230]),(p209,[w129,w164,w132,w148,w133,w134,w230]),(p200,[w129,w164,w231,w132,w148,w133,w134]),(p191,[w129,w164,w132,w133,w134,w232]),(p209,[w129,w164,w132,w148,w133,w134,w232]),(p209,[w129,w164,w132,w148,w155,w133,w134]),(p200,[w129,w164,w132,w148,w133,w134,w156]),(p191,[w164,w132,w148,w133,w134,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v445 : b445.all evalRecord = true := by decide +kernel

def b446 : List Record := [(p209,[w129,w164,w132,w148,w133,w134,w157]),(p191,[w129,w132,w148,w133,w134,w171]),(p209,[w129,w164,w132,w148,w133,w134,w171]),(p216,[w129,w164,w148,w133,w160,w134]),(p200,[w129,w164,w132,w148,w133,w160,w134]),(p216,[w129,w164,w132,w133,w233,w134]),(p209,[w129,w164,w132,w148,w133,w233,w134]),(p191,[w129,w164,w132,w148,w161,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v446 : b446.all evalRecord = true := by decide +kernel

def b447 : List Record := [(p209,[w129,w164,w132,w148,w161,w133,w134]),(p216,[w129,w164,w162,w132,w148,w133]),(p200,[w129,w164,w162,w132,w148,w133,w134]),(p191,[w228,w129,w164,w131,w132,w133,w134]),(p200,[w129,w229,w164,w131,w132,w133,w134]),(none,[w129,w131,w132,w148,w205,w133,w134]),(p193,[w129,w164,w132,w148,w149,w134]),(none,[w129,w164,w131,w132,w148,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v447 : b447.all evalRecord = true := by decide +kernel

def b448 : List Record := [(none,[w129,w164,w132,w148,w133,w149,w134]),(p200,[w150,w129,w164,w132,w148,w133,w134]),(none,[w129,w164,w132,w148,w133,w134,w151]),(none,[w129,w164,w131,w148,w134,w152]),(none,[w129,w164,w131,w132,w148,w134,w152]),(none,[w129,w164,w131,w148,w133,w134,w152]),(p241,[w129,w164,w131,w153,w148,w133,w134]),(p202,[w129,w164,w131,w148,w133,w134,w154])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v448 : b448.all evalRecord = true := by decide +kernel

def b449 : List Record := [(p238,[w129,w164,w131,w132,w134,w230]),(none,[w129,w164,w131,w132,w148,w134,w230]),(none,[w129,w164,w131,w132,w133,w134,w230]),(p200,[w129,w164,w131,w231,w132,w133,w134]),(none,[w129,w164,w131,w132,w133,w134,w232]),(p216,[w164,w131,w132,w148,w133,w134,w157]),(none,[w129,w131,w132,w148,w133,w134,w171]),(none,[w129,w164,w132,w148,w133,w134,w159])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v449 : b449.all evalRecord = true := by decide +kernel

def b450 : List Record := [(p216,[w129,w164,w131,w148,w133,w160,w134]),(none,[w129,w164,w131,w132,w133,w233,w134]),(none,[w129,w164,w131,w132,w148,w161,w134]),(p216,[w129,w164,w131,w162,w132,w148,w133]),(p210,[w234,w129,w164,w131,w132,w149,w134]),(p210,[w129,w164,w131,w132,w149,w178,w134]),(p242,[w129,w235,w131,w132,w149,w134]),(p210,[w129,w235,w164,w131,w132,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v450 : b450.all evalRecord = true := by decide +kernel

def b451 : List Record := [(p210,[w129,w164,w131,w132,w149,w206,w134]),(p235,[w150,w129,w164,w131,w132,w149,w134]),(none,[w129,w164,w131,w132,w149,w134,w151]),(p243,[w129,w164,w131,w149,w134,w230]),(p210,[w129,w164,w131,w132,w149,w134,w230]),(p210,[w129,w164,w131,w153,w132,w149,w134]),(p235,[w129,w164,w131,w132,w149,w134,w154]),(p235,[w129,w164,w131,w132,w236,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v451 : b451.all evalRecord = true := by decide +kernel

def b452 : List Record := [(p210,[w129,w164,w131,w132,w149,w134,w237]),(p244,[w164,w131,w132,w149,w134,w157]),(p210,[w129,w164,w131,w132,w149,w134,w157]),(p207,[w129,w131,w132,w149,w134,w171]),(p210,[w129,w164,w131,w132,w149,w134,w171]),(none,[w129,w164,w132,w149,w134,w159]),(p201,[w129,w164,w131,w132,w149,w134,w159]),(none,[w129,w164,w131,w149,w160,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v452 : b452.all evalRecord = true := by decide +kernel

def b453 : List Record := [(p210,[w129,w164,w131,w132,w149,w160,w134]),(p216,[w129,w164,w131,w132,w238,w134]),(p210,[w129,w164,w131,w132,w238,w149,w134]),(p244,[w129,w164,w131,w162,w132,w149]),(p235,[w129,w164,w131,w162,w132,w149,w134]),(p210,[w234,w129,w164,w132,w133,w149,w134]),(p210,[w129,w164,w132,w133,w149,w178,w134]),(p245,[w129,w235,w132,w133,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v453 : b453.all evalRecord = true := by decide +kernel

def b454 : List Record := [(p210,[w129,w235,w164,w132,w133,w149,w134]),(p210,[w129,w164,w132,w133,w149,w206,w134]),(p243,[w129,w164,w149,w134,w152]),(p220,[w129,w164,w132,w149,w134,w152]),(p202,[w129,w164,w133,w149,w134,w152]),(p200,[w129,w164,w132,w133,w149,w134,w152]),(p240,[w129,w164,w133,w149,w134,w230]),(p210,[w129,w164,w132,w133,w149,w134,w230])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v454 : b454.all evalRecord = true := by decide +kernel

def b455 : List Record := [(p210,[w129,w164,w153,w132,w133,w149,w134]),(p200,[w129,w164,w132,w133,w149,w134,w154]),(p200,[w129,w164,w132,w155,w133,w149,w134]),(p200,[w129,w164,w132,w133,w149,w134,w156]),(p200,[w129,w164,w132,w236,w133,w149,w134]),(p220,[w129,w164,w132,w133,w134,w237]),(p210,[w129,w164,w132,w133,w149,w134,w237]),(p244,[w164,w132,w133,w149,w134,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v455 : b455.all evalRecord = true := by decide +kernel

def b456 : List Record := [(p210,[w129,w164,w132,w133,w149,w134,w157]),(p220,[w129,w132,w133,w149,w134,w171]),(p210,[w129,w164,w132,w133,w149,w134,w171]),(p220,[w129,w164,w133,w149,w160,w134]),(p210,[w129,w164,w132,w133,w149,w160,w134]),(p202,[w129,w164,w132,w161,w149,w134]),(p200,[w129,w164,w132,w161,w133,w149,w134]),(p202,[w129,w164,w132,w238,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v456 : b456.all evalRecord = true := by decide +kernel

def b457 : List Record := [(p210,[w129,w164,w132,w238,w133,w149,w134]),(p244,[w129,w164,w162,w132,w133,w149]),(p200,[w129,w164,w162,w132,w133,w149,w134]),(p191,[w234,w129,w164,w131,w132,w133,w134]),(p246,[w129,w235,w131,w132,w133,w134]),(p200,[w129,w235,w164,w131,w132,w133,w134]),(p226,[w129,w235,w131,w132,w133,w149,w134]),(p200,[w150,w129,w164,w132,w133,w149,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v457 : b457.all evalRecord = true := by decide +kernel

def b458 : List Record := [(none,[w129,w164,w132,w133,w149,w134,w151]),(p243,[w129,w164,w131,w149,w134,w152]),(none,[w129,w164,w131,w132,w149,w134,w152]),(p201,[w129,w164,w131,w133,w149,w134,w152]),(p201,[w129,w164,w131,w133,w149,w134,w230]),(p235,[w129,w164,w131,w132,w155,w149,w134]),(none,[w129,w164,w131,w132,w149,w134,w156]),(p200,[w129,w164,w131,w132,w236,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v458 : b458.all evalRecord = true := by decide +kernel

def b459 : List Record := [(none,[w129,w164,w131,w132,w133,w134,w237]),(p202,[w164,w131,w132,w133,w149,w134,w157]),(p201,[w129,w131,w132,w133,w149,w134,w171]),(p201,[w129,w164,w132,w133,w149,w134,w159]),(p201,[w129,w164,w131,w133,w149,w160,w134]),(p201,[w129,w164,w131,w132,w161,w149,w134]),(p201,[w129,w164,w131,w132,w238,w133,w134]),(none,[w129,w164,w131,w162,w132,w133,w149])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v459 : b459.all evalRecord = true := by decide +kernel

def b460 : List Record := [(none,[w239,w164,w131,w132,w133,w134]),(p200,[w150,w239,w164,w131,w132,w133,w134]),(none,[w129,w239,w164,w131,w132,w133,w134]),(none,[w129,w240,w131,w132,w133,w134]),(p200,[w150,w129,w240,w131,w132,w133,w134]),(p200,[w129,w164,w240,w131,w132,w133,w134]),(none,[w129,w164,w131,w241,w133,w134]),(p200,[w150,w129,w164,w131,w241,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v460 : b460.all evalRecord = true := by decide +kernel

def b461 : List Record := [(p200,[w129,w164,w131,w132,w241,w133,w134]),(none,[w129,w164,w131,w132,w242,w134]),(p200,[w150,w129,w164,w131,w132,w242,w134]),(p200,[w129,w164,w131,w132,w133,w242,w134]),(p201,[w150,w129,w164,w131,w132,w133,w151]),(p200,[w150,w129,w164,w132,w133,w134,w151]),(p200,[w150,w129,w164,w131,w132,w134,w152]),(p200,[w150,w129,w164,w131,w133,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v461 : b461.all evalRecord = true := by decide +kernel

def b462 : List Record := [(p200,[w129,w164,w131,w132,w133,w134,w243]),(p200,[w150,w164,w131,w132,w133,w134,w157]),(p200,[w150,w129,w131,w132,w133,w134,w171]),(p200,[w150,w129,w164,w132,w133,w134,w159]),(p200,[w150,w129,w164,w131,w133,w160,w134]),(p200,[w150,w129,w164,w131,w132,w161,w134]),(p200,[w150,w129,w164,w131,w162,w132,w133]),(p202,[w129,w164,w132,w133,w134,w151,w179])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v462 : b462.all evalRecord = true := by decide +kernel

def b463 : List Record := [(p193,[w129,w132,w133,w134,w151,w207]),(none,[w129,w164,w132,w133,w134,w151,w207]),(p216,[w129,w164,w132,w134,w152,w151]),(p202,[w129,w164,w133,w134,w152,w151]),(p200,[w129,w164,w132,w133,w134,w152,w151]),(p200,[w129,w164,w153,w132,w133,w134,w151]),(p216,[w129,w164,w132,w133,w154,w151]),(p200,[w129,w164,w132,w133,w134,w154,w151])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v463 : b463.all evalRecord = true := by decide +kernel

def b464 : List Record := [(p216,[w129,w164,w132,w133,w134,w151,w232]),(p200,[w129,w164,w132,w155,w133,w134,w151]),(p202,[w129,w164,w132,w133,w156,w151]),(p200,[w129,w164,w132,w133,w134,w156,w151]),(none,[w129,w164,w132,w133,w134,w151,w237]),(p202,[w164,w132,w133,w134,w151,w157]),(p198,[w129,w164,w132,w133,w134,w151,w157]),(p217,[w129,w132,w133,w134,w171,w151])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v464 : b464.all evalRecord = true := by decide +kernel

def b465 : List Record := [(p200,[w129,w164,w132,w133,w134,w171,w151]),(p216,[w129,w164,w133,w160,w134,w151]),(p200,[w129,w164,w132,w133,w160,w134,w151]),(p202,[w129,w164,w132,w161,w134,w151]),(p200,[w129,w164,w132,w161,w133,w134,w151]),(p202,[w129,w164,w162,w132,w133,w151]),(p200,[w129,w164,w162,w132,w133,w134,w151]),(p202,[w129,w244,w164,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v465 : b465.all evalRecord = true := by decide +kernel

def b466 : List Record := [(none,[w129,w244,w164,w132,w133,w134,w151]),(none,[w129,w131,w132,w133,w134,w151,w207]),(none,[w129,w164,w131,w132,w134,w152,w151]),(none,[w129,w164,w131,w133,w134,w152,w151]),(none,[w129,w164,w131,w132,w133,w154,w151]),(none,[w129,w164,w131,w132,w133,w156,w151]),(none,[w164,w131,w132,w133,w134,w151,w157]),(none,[w129,w131,w132,w133,w134,w171,w151])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v466 : b466.all evalRecord = true := by decide +kernel

def b467 : List Record := [(none,[w129,w164,w132,w133,w134,w159,w151]),(none,[w129,w164,w131,w133,w160,w134,w151]),(none,[w129,w164,w131,w132,w161,w134,w151]),(none,[w129,w164,w131,w162,w132,w133,w151]),(none,[w129,w244,w164,w131,w132,w133,w134]),(p200,[w245,w129,w164,w131,w132,w134,w152]),(none,[w129,w164,w131,w132,w134,w152,w186]),(p219,[w129,w246,w131,w132,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v467 : b467.all evalRecord = true := by decide +kernel

def b468 : List Record := [(p200,[w129,w246,w164,w131,w132,w134,w152]),(p200,[w129,w164,w131,w132,w134,w152,w214]),(p220,[w129,w164,w132,w134,w152,w230]),(none,[w129,w164,w131,w132,w134,w152,w230]),(p200,[w129,w164,w131,w153,w132,w134,w152]),(none,[w129,w164,w131,w134,w154,w152]),(p200,[w129,w164,w131,w132,w134,w154,w152]),(p200,[w129,w164,w131,w132,w247,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v468 : b468.all evalRecord = true := by decide +kernel

def b469 : List Record := [(p200,[w129,w164,w131,w132,w134,w152,w248]),(p216,[w164,w131,w132,w134,w152,w157]),(p194,[w129,w164,w131,w132,w134,w152,w157]),(p216,[w129,w131,w132,w134,w152,w171]),(p200,[w129,w164,w131,w132,w134,w152,w171]),(p216,[w129,w164,w132,w134,w152,w159]),(none,[w129,w164,w131,w132,w134,w152,w159]),(p216,[w129,w164,w131,w160,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v469 : b469.all evalRecord = true := by decide +kernel

def b470 : List Record := [(p200,[w129,w164,w131,w132,w160,w134,w152]),(p216,[w129,w164,w131,w162,w132,w152]),(p200,[w129,w164,w131,w162,w132,w134,w152]),(p216,[w129,w164,w131,w249,w132,w134]),(p200,[w129,w164,w131,w249,w132,w134,w152]),(p200,[w245,w129,w164,w131,w133,w134,w152]),(none,[w129,w164,w131,w133,w134,w152,w186]),(p247,[w129,w246,w131,w133,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v470 : b470.all evalRecord = true := by decide +kernel

def b471 : List Record := [(p200,[w129,w246,w164,w131,w133,w134,w152]),(p200,[w129,w164,w131,w133,w134,w152,w214]),(p191,[w129,w164,w133,w134,w152,w230]),(none,[w129,w164,w131,w133,w134,w152,w230]),(p200,[w129,w164,w131,w155,w133,w134,w152]),(p243,[w129,w164,w131,w134,w156,w152]),(p200,[w129,w164,w131,w133,w134,w156,w152]),(p200,[w129,w164,w131,w133,w247,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v471 : b471.all evalRecord = true := by decide +kernel

def b472 : List Record := [(p200,[w129,w164,w131,w133,w134,w152,w248]),(p202,[w164,w131,w133,w134,w152,w157]),(p191,[w129,w164,w131,w133,w134,w152,w157]),(p202,[w129,w131,w133,w134,w152,w171]),(p200,[w129,w164,w131,w133,w134,w152,w171]),(p202,[w129,w164,w133,w134,w152,w159]),(p201,[w129,w164,w131,w133,w134,w152,w159]),(p202,[w129,w164,w131,w161,w134,w152])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v472 : b472.all evalRecord = true := by decide +kernel

def b473 : List Record := [(p200,[w129,w164,w131,w161,w133,w134,w152]),(p243,[w129,w164,w131,w162,w133,w152]),(p200,[w129,w164,w131,w162,w133,w134,w152]),(p202,[w129,w164,w131,w249,w133,w134]),(p200,[w129,w164,w131,w249,w133,w134,w152]),(p200,[w245,w129,w164,w131,w132,w133,w134]),(p247,[w129,w246,w131,w132,w133,w134]),(p200,[w129,w246,w164,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v473 : b473.all evalRecord = true := by decide +kernel

def b474 : List Record := [(p203,[w129,w246,w131,w132,w133,w134,w152]),(p200,[w129,w164,w132,w133,w134,w152,w230]),(p200,[w129,w164,w131,w153,w133,w134,w152]),(p200,[w129,w164,w131,w133,w134,w154,w152]),(p200,[w129,w164,w131,w132,w155,w134,w152]),(p200,[w129,w164,w131,w132,w134,w156,w152]),(p200,[w129,w164,w131,w132,w133,w247,w134]),(p200,[w129,w164,w131,w132,w133,w134,w248])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v474 : b474.all evalRecord = true := by decide +kernel

def b475 : List Record := [(p200,[w164,w131,w132,w133,w134,w152,w157]),(p200,[w129,w131,w132,w133,w134,w152,w171]),(p200,[w129,w164,w132,w133,w134,w152,w159]),(p200,[w129,w164,w131,w133,w160,w134,w152]),(p200,[w129,w164,w131,w132,w161,w134,w152]),(p200,[w129,w164,w131,w162,w132,w133,w152]),(p200,[w129,w164,w131,w249,w132,w133,w134]),(p216,[w164,w131,w132,w250,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v475 : b475.all evalRecord = true := by decide +kernel

def b476 : List Record := [(p194,[w129,w164,w131,w132,w250,w133,w134]),(p200,[w164,w131,w153,w132,w250,w133,w134]),(p216,[w129,w131,w132,w251,w133,w134]),(p200,[w129,w164,w131,w132,w251,w133,w134]),(p200,[w129,w131,w153,w132,w251,w133,w134]),(p216,[w129,w164,w132,w252,w133,w134]),(p216,[w129,w164,w131,w132,w252,w133,w134]),(p200,[w129,w164,w153,w132,w252,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v476 : b476.all evalRecord = true := by decide +kernel

def b477 : List Record := [(p216,[w129,w164,w131,w132,w134,w253]),(p200,[w129,w164,w131,w153,w132,w134,w253]),(p200,[w129,w164,w131,w132,w133,w134,w253]),(p241,[w129,w164,w131,w153,w133,w154]),(p200,[w129,w164,w131,w153,w132,w133,w154]),(p200,[w129,w164,w131,w153,w133,w134,w154]),(p200,[w164,w131,w153,w132,w133,w134,w157]),(p200,[w129,w131,w153,w132,w133,w134,w171])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v477 : b477.all evalRecord = true := by decide +kernel

def b478 : List Record := [(p200,[w129,w164,w153,w132,w133,w134,w159]),(p200,[w129,w164,w131,w132,w133,w254,w134]),(p200,[w129,w164,w131,w153,w133,w160,w134]),(p200,[w129,w164,w131,w153,w132,w161,w134]),(p200,[w129,w164,w131,w162,w153,w132,w133]),(p200,[w164,w131,w132,w133,w134,w154,w187]),(p200,[w129,w131,w132,w133,w134,w154,w215]),(p200,[w129,w164,w132,w133,w134,w154,w232])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v478 : b478.all evalRecord = true := by decide +kernel

def b479 : List Record := [(p200,[w129,w164,w131,w132,w133,w154,w156]),(p200,[w164,w131,w132,w133,w134,w154,w157]),(p200,[w129,w131,w132,w133,w134,w154,w171]),(p200,[w129,w164,w132,w133,w134,w154,w159]),(p200,[w129,w164,w131,w133,w160,w134,w154]),(p200,[w129,w164,w131,w132,w161,w134,w154]),(p200,[w129,w164,w131,w162,w132,w133,w154]),(p200,[w129,w164,w131,w255,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v479 : b479.all evalRecord = true := by decide +kernel

def b480 : List Record := [(p202,[w164,w131,w132,w256,w133,w134]),(p191,[w129,w164,w131,w132,w256,w133,w134]),(p200,[w164,w131,w132,w155,w256,w133,w134]),(p202,[w129,w131,w132,w133,w257,w134]),(p200,[w129,w164,w131,w132,w133,w257,w134]),(p200,[w129,w131,w132,w155,w133,w257,w134]),(p202,[w129,w164,w132,w133,w258,w134]),(p201,[w129,w164,w131,w132,w133,w258,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v480 : b480.all evalRecord = true := by decide +kernel

def b481 : List Record := [(p200,[w129,w164,w132,w155,w133,w258,w134]),(p202,[w129,w164,w131,w133,w134,w259]),(p200,[w129,w164,w131,w132,w133,w134,w259]),(p200,[w129,w164,w131,w155,w133,w134,w259]),(p236,[w129,w164,w131,w132,w155,w156]),(p200,[w129,w164,w131,w132,w155,w133,w156]),(p200,[w129,w164,w131,w132,w155,w134,w156]),(p200,[w164,w131,w132,w155,w133,w134,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v481 : b481.all evalRecord = true := by decide +kernel

def b482 : List Record := [(p200,[w129,w131,w132,w155,w133,w134,w171]),(p200,[w129,w164,w132,w155,w133,w134,w159]),(p200,[w129,w164,w131,w155,w133,w160,w134]),(p200,[w129,w164,w131,w132,w260,w133,w134]),(p200,[w129,w164,w131,w132,w161,w155,w134]),(p200,[w129,w164,w131,w162,w132,w155,w133]),(p200,[w129,w164,w132,w133,w134,w156,w237]),(p200,[w164,w131,w132,w133,w134,w156,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v482 : b482.all evalRecord = true := by decide +kernel

def b483 : List Record := [(p200,[w129,w131,w132,w133,w134,w156,w171]),(p200,[w129,w164,w132,w133,w134,w156,w159]),(p200,[w129,w164,w131,w133,w160,w134,w156]),(p200,[w129,w164,w131,w132,w161,w134,w156]),(p200,[w129,w164,w131,w162,w132,w133,w156]),(p200,[w129,w164,w131,w261,w132,w133,w134]),(none,[w164,w262,w131,w132,w133,w134,w157]),(p191,[w164,w131,w132,w133,w134,w157,w263])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v483 : b483.all evalRecord = true := by decide +kernel

def b484 : List Record := [(p200,[w164,w131,w264,w132,w133,w134,w157]),(p216,[w164,w131,w132,w133,w134,w265]),(p191,[w164,w131,w132,w133,w134,w157,w265]),(none,[w164,w131,w132,w266,w134,w157]),(p200,[w164,w131,w132,w266,w133,w134,w157]),(p191,[w164,w131,w132,w133,w134,w157,w267]),(p202,[w131,w132,w133,w134,w171,w157]),(p200,[w164,w131,w132,w133,w134,w171,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v484 : b484.all evalRecord = true := by decide +kernel

def b485 : List Record := [(p202,[w164,w132,w133,w134,w159,w157]),(p199,[w164,w131,w132,w133,w134,w159,w157]),(p216,[w164,w131,w133,w160,w134,w157]),(p200,[w164,w131,w132,w133,w160,w134,w157]),(p202,[w164,w131,w132,w161,w134,w157]),(p200,[w164,w131,w132,w161,w133,w134,w157]),(p202,[w164,w131,w162,w132,w133,w157]),(p200,[w164,w131,w162,w132,w133,w134,w157])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v485 : b485.all evalRecord = true := by decide +kernel

def b486 : List Record := [(p202,[w129,w164,w131,w132,w133,w134]),(p191,[w129,w164,w131,w132,w133,w134,w157]),(p201,[w129,w164,w262,w131,w132,w133,w134]),(p191,[w129,w164,w131,w132,w133,w134,w263]),(p200,[w129,w164,w131,w264,w132,w133,w134]),(p191,[w129,w164,w131,w132,w133,w134,w265]),(none,[w129,w164,w131,w132,w266,w134]),(p200,[w129,w164,w131,w132,w266,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v486 : b486.all evalRecord = true := by decide +kernel

def b487 : List Record := [(p191,[w129,w164,w131,w132,w266,w134,w157]),(p191,[w129,w164,w131,w132,w133,w134,w267]),(p191,[w129,w131,w132,w133,w134,w171,w157]),(p197,[w129,w164,w132,w133,w134,w159,w157]),(p194,[w129,w164,w131,w133,w160,w134,w157]),(p191,[w129,w164,w131,w132,w161,w134,w157]),(p191,[w129,w164,w131,w162,w132,w133,w157]),(p201,[w129,w268,w131,w132,w133,w134,w171])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v487 : b487.all evalRecord = true := by decide +kernel

def b488 : List Record := [(p217,[w129,w131,w132,w133,w134,w269]),(p200,[w129,w131,w132,w133,w134,w171,w269]),(p202,[w129,w131,w270,w133,w134,w171]),(p200,[w129,w131,w270,w132,w133,w134,w171]),(p216,[w129,w131,w132,w133,w134,w271]),(p200,[w129,w131,w132,w133,w134,w171,w271]),(p195,[w129,w131,w132,w272,w133,w134]),(p200,[w129,w131,w132,w272,w133,w134,w171])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v488 : b488.all evalRecord = true := by decide +kernel

def b489 : List Record := [(p200,[w129,w131,w132,w133,w134,w171,w273]),(p202,[w129,w132,w133,w134,w159,w171]),(p201,[w129,w131,w132,w133,w134,w159,w171]),(p202,[w129,w131,w133,w160,w134,w171]),(p200,[w129,w131,w132,w133,w160,w134,w171]),(p202,[w129,w131,w132,w161,w134,w171]),(p200,[w129,w131,w132,w161,w133,w134,w171]),(p216,[w129,w131,w162,w132,w133,w171])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v489 : b489.all evalRecord = true := by decide +kernel

def b490 : List Record := [(p200,[w129,w131,w162,w132,w133,w134,w171]),(p200,[w129,w164,w131,w132,w133,w134,w171]),(p201,[w129,w164,w268,w131,w132,w133,w134]),(p200,[w129,w164,w131,w132,w133,w134,w269]),(p202,[w129,w164,w131,w270,w133,w134]),(p200,[w129,w164,w131,w270,w132,w133,w134]),(p200,[w129,w164,w131,w270,w133,w134,w171]),(p200,[w129,w164,w131,w132,w133,w134,w271])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v490 : b490.all evalRecord = true := by decide +kernel

def b491 : List Record := [(p200,[w129,w164,w131,w132,w272,w133,w134]),(p200,[w129,w164,w131,w132,w133,w134,w273]),(p200,[w129,w164,w132,w133,w134,w159,w171]),(p200,[w129,w164,w131,w133,w160,w134,w171]),(p200,[w129,w164,w131,w132,w161,w134,w171]),(p200,[w129,w164,w131,w162,w132,w133,w171]),(p197,[w274,w129,w164,w132,w133,w134,w159]),(p201,[w129,w164,w132,w133,w134,w159,w275])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v491 : b491.all evalRecord = true := by decide +kernel

def b492 : List Record := [(none,[w129,w276,w132,w133,w134,w159]),(p200,[w129,w276,w164,w132,w133,w134,w159]),(p201,[w129,w164,w132,w133,w134,w159,w277]),(p200,[w129,w164,w132,w133,w278,w134,w159]),(p202,[w129,w164,w132,w133,w134,w279]),(p201,[w129,w164,w132,w133,w134,w159,w279]),(p216,[w129,w164,w133,w160,w134,w159]),(p200,[w129,w164,w132,w133,w160,w134,w159])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v492 : b492.all evalRecord = true := by decide +kernel

def b493 : List Record := [(p202,[w129,w164,w132,w161,w134,w159]),(p200,[w129,w164,w132,w161,w133,w134,w159]),(none,[w129,w164,w162,w132,w133,w159]),(p200,[w129,w164,w162,w132,w133,w134,w159]),(p201,[w129,w164,w131,w132,w133,w134,w159]),(p191,[w274,w129,w164,w131,w132,w133,w134]),(p201,[w129,w164,w131,w132,w133,w134,w275]),(p248,[w129,w276,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v493 : b493.all evalRecord = true := by decide +kernel

def b494 : List Record := [(p200,[w129,w276,w164,w131,w132,w133,w134]),(p201,[w129,w276,w131,w132,w133,w134,w159]),(p201,[w129,w164,w131,w132,w133,w134,w277]),(p200,[w129,w164,w131,w132,w133,w278,w134]),(p201,[w129,w164,w131,w132,w133,w134,w279]),(p201,[w129,w164,w131,w133,w160,w134,w159]),(p201,[w129,w164,w131,w132,w161,w134,w159]),(p221,[w129,w164,w131,w162,w132,w133,w159])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v494 : b494.all evalRecord = true := by decide +kernel

def b495 : List Record := [(p216,[w280,w164,w131,w133,w160,w134]),(p194,[w280,w129,w164,w131,w133,w160,w134]),(p200,[w129,w164,w131,w133,w160,w281,w134]),(p216,[w129,w282,w131,w133,w160,w134]),(p200,[w129,w282,w164,w131,w133,w160,w134]),(p202,[w129,w164,w131,w133,w283,w134]),(p200,[w129,w164,w131,w133,w160,w283,w134]),(p200,[w129,w164,w131,w284,w133,w160,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v495 : b495.all evalRecord = true := by decide +kernel

def b496 : List Record := [(p200,[w129,w164,w131,w133,w160,w134,w285]),(p202,[w129,w164,w131,w161,w160,w134]),(p200,[w129,w164,w131,w161,w133,w160,w134]),(p200,[w129,w164,w131,w132,w133,w160,w134]),(p216,[w129,w164,w131,w162,w133,w160]),(p200,[w129,w164,w131,w162,w133,w160,w134]),(p216,[w280,w164,w131,w132,w133,w134]),(p191,[w280,w129,w164,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v496 : b496.all evalRecord = true := by decide +kernel

def b497 : List Record := [(p200,[w280,w164,w131,w132,w133,w160,w134]),(p200,[w129,w164,w131,w132,w133,w281,w134]),(p216,[w129,w282,w131,w132,w133,w134]),(p200,[w129,w282,w164,w131,w132,w133,w134]),(p200,[w129,w282,w131,w132,w133,w160,w134]),(p200,[w129,w164,w131,w132,w133,w283,w134]),(p200,[w129,w164,w131,w132,w284,w133,w134]),(p200,[w129,w164,w131,w132,w133,w134,w285])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v497 : b497.all evalRecord = true := by decide +kernel

def b498 : List Record := [(p200,[w129,w164,w131,w132,w161,w160,w134]),(p200,[w129,w164,w131,w162,w132,w133,w160]),(p191,[w286,w129,w164,w131,w132,w161,w134]),(p216,[w129,w164,w131,w132,w287,w134]),(p200,[w129,w164,w131,w132,w161,w287,w134]),(p200,[w129,w288,w164,w131,w132,w161,w134]),(p195,[w129,w131,w132,w161,w289,w134]),(p200,[w129,w164,w131,w132,w161,w289,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v498 : b498.all evalRecord = true := by decide +kernel

def b499 : List Record := [(p200,[w129,w164,w131,w290,w132,w161,w134]),(p200,[w129,w164,w131,w132,w161,w134,w291]),(p200,[w129,w164,w131,w132,w161,w133,w134]),(p217,[w129,w164,w131,w162,w132,w161]),(p200,[w129,w164,w131,w162,w132,w161,w134]),(p191,[w286,w129,w164,w131,w132,w133,w134]),(p200,[w129,w164,w131,w132,w287,w133,w134]),(p200,[w129,w288,w164,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v499 : b499.all evalRecord = true := by decide +kernel

def b500 : List Record := [(p195,[w129,w131,w132,w289,w133,w134]),(p200,[w129,w164,w131,w132,w289,w133,w134]),(p203,[w129,w131,w132,w161,w289,w133,w134]),(p200,[w129,w164,w131,w290,w132,w133,w134]),(p200,[w129,w164,w131,w132,w133,w134,w291]),(p200,[w129,w164,w131,w162,w132,w161,w133]),(p202,[w129,w164,w292,w162,w132,w133]),(p221,[w129,w164,w292,w131,w162,w132,w133])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v500 : b500.all evalRecord = true := by decide +kernel

def b501 : List Record := [(p200,[w129,w164,w131,w162,w293,w132,w133]),(p200,[w294,w129,w164,w131,w162,w132,w133]),(p200,[w129,w164,w131,w162,w132,w295,w133]),(p200,[w129,w296,w164,w131,w162,w132,w133]),(p200,[w129,w164,w131,w162,w132,w133,w297]),(p200,[w129,w164,w131,w162,w132,w133,w134]),(p202,[w129,w164,w292,w132,w133,w134]),(p201,[w129,w164,w292,w131,w132,w133,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v501 : b501.all evalRecord = true := by decide +kernel

def b502 : List Record := [(p200,[w129,w164,w292,w162,w132,w133,w134]),(p200,[w129,w164,w131,w293,w132,w133,w134]),(p200,[w294,w129,w164,w131,w132,w133,w134]),(p200,[w129,w164,w131,w132,w295,w133,w134]),(p200,[w129,w296,w164,w131,w132,w133,w134]),(p200,[w129,w164,w131,w132,w133,w297,w134])]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma v502 : b502.all evalRecord = true := by decide +kernel

def h0 : List (List Record) := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15]

lemma a0 : h0.all (fun b => b.all evalRecord) = true := by
  simp only [h0, List.all_cons, List.all_nil, v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] <;> rfl

def h1 : List (List Record) := [b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31]

lemma a1 : h1.all (fun b => b.all evalRecord) = true := by
  simp only [h1, List.all_cons, List.all_nil, v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31] <;> rfl

def h2 : List (List Record) := [b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47]

lemma a2 : h2.all (fun b => b.all evalRecord) = true := by
  simp only [h2, List.all_cons, List.all_nil, v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47] <;> rfl

def h3 : List (List Record) := [b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63]

lemma a3 : h3.all (fun b => b.all evalRecord) = true := by
  simp only [h3, List.all_cons, List.all_nil, v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63] <;> rfl

def h4 : List (List Record) := [b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79]

lemma a4 : h4.all (fun b => b.all evalRecord) = true := by
  simp only [h4, List.all_cons, List.all_nil, v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79] <;> rfl

def h5 : List (List Record) := [b80,b81,b82,b83,b84,b85,b86,b87,b88,b89,b90,b91,b92,b93,b94,b95]

lemma a5 : h5.all (fun b => b.all evalRecord) = true := by
  simp only [h5, List.all_cons, List.all_nil, v80,v81,v82,v83,v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95] <;> rfl

def h6 : List (List Record) := [b96,b97,b98,b99,b100,b101,b102,b103,b104,b105,b106,b107,b108,b109,b110,b111]

lemma a6 : h6.all (fun b => b.all evalRecord) = true := by
  simp only [h6, List.all_cons, List.all_nil, v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111] <;> rfl

def h7 : List (List Record) := [b112,b113,b114,b115,b116,b117,b118,b119,b120,b121,b122,b123,b124,b125,b126,b127]

lemma a7 : h7.all (fun b => b.all evalRecord) = true := by
  simp only [h7, List.all_cons, List.all_nil, v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125,v126,v127] <;> rfl

def h8 : List (List Record) := [b128,b129,b130,b131,b132,b133,b134,b135,b136,b137,b138,b139,b140,b141,b142,b143]

lemma a8 : h8.all (fun b => b.all evalRecord) = true := by
  simp only [h8, List.all_cons, List.all_nil, v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143] <;> rfl

def h9 : List (List Record) := [b144,b145,b146,b147,b148,b149,b150,b151,b152,b153,b154,b155,b156,b157,b158,b159]

lemma a9 : h9.all (fun b => b.all evalRecord) = true := by
  simp only [h9, List.all_cons, List.all_nil, v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159] <;> rfl

def h10 : List (List Record) := [b160,b161,b162,b163,b164,b165,b166,b167,b168,b169,b170,b171,b172,b173,b174,b175]

lemma a10 : h10.all (fun b => b.all evalRecord) = true := by
  simp only [h10, List.all_cons, List.all_nil, v160,v161,v162,v163,v164,v165,v166,v167,v168,v169,v170,v171,v172,v173,v174,v175] <;> rfl

def h11 : List (List Record) := [b176,b177,b178,b179,b180,b181,b182,b183,b184,b185,b186,b187,b188,b189,b190,b191]

lemma a11 : h11.all (fun b => b.all evalRecord) = true := by
  simp only [h11, List.all_cons, List.all_nil, v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,v187,v188,v189,v190,v191] <;> rfl

def h12 : List (List Record) := [b192,b193,b194,b195,b196,b197,b198,b199,b200,b201,b202,b203,b204,b205,b206,b207]

lemma a12 : h12.all (fun b => b.all evalRecord) = true := by
  simp only [h12, List.all_cons, List.all_nil, v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,v202,v203,v204,v205,v206,v207] <;> rfl

def h13 : List (List Record) := [b208,b209,b210,b211,b212,b213,b214,b215,b216,b217,b218,b219,b220,b221,b222,b223]

lemma a13 : h13.all (fun b => b.all evalRecord) = true := by
  simp only [h13, List.all_cons, List.all_nil, v208,v209,v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,v220,v221,v222,v223] <;> rfl

def h14 : List (List Record) := [b224,b225,b226,b227,b228,b229,b230,b231,b232,b233,b234,b235,b236,b237,b238,b239]

lemma a14 : h14.all (fun b => b.all evalRecord) = true := by
  simp only [h14, List.all_cons, List.all_nil, v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,v238,v239] <;> rfl

def h15 : List (List Record) := [b240,b241,b242,b243,b244,b245,b246,b247,b248,b249,b250,b251,b252,b253,b254,b255]

lemma a15 : h15.all (fun b => b.all evalRecord) = true := by
  simp only [h15, List.all_cons, List.all_nil, v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251,v252,v253,v254,v255] <;> rfl

def h16 : List (List Record) := [b256,b257,b258,b259,b260,b261,b262,b263,b264,b265,b266,b267,b268,b269,b270,b271]

lemma a16 : h16.all (fun b => b.all evalRecord) = true := by
  simp only [h16, List.all_cons, List.all_nil, v256,v257,v258,v259,v260,v261,v262,v263,v264,v265,v266,v267,v268,v269,v270,v271] <;> rfl

def h17 : List (List Record) := [b272,b273,b274,b275,b276,b277,b278,b279,b280,b281,b282,b283,b284,b285,b286,b287]

lemma a17 : h17.all (fun b => b.all evalRecord) = true := by
  simp only [h17, List.all_cons, List.all_nil, v272,v273,v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v285,v286,v287] <;> rfl

def h18 : List (List Record) := [b288,b289,b290,b291,b292,b293,b294,b295,b296,b297,b298,b299,b300,b301,b302,b303]

lemma a18 : h18.all (fun b => b.all evalRecord) = true := by
  simp only [h18, List.all_cons, List.all_nil, v288,v289,v290,v291,v292,v293,v294,v295,v296,v297,v298,v299,v300,v301,v302,v303] <;> rfl

def h19 : List (List Record) := [b304,b305,b306,b307,b308,b309,b310,b311,b312,b313,b314,b315,b316,b317,b318,b319]

lemma a19 : h19.all (fun b => b.all evalRecord) = true := by
  simp only [h19, List.all_cons, List.all_nil, v304,v305,v306,v307,v308,v309,v310,v311,v312,v313,v314,v315,v316,v317,v318,v319] <;> rfl

def h20 : List (List Record) := [b320,b321,b322,b323,b324,b325,b326,b327,b328,b329,b330,b331,b332,b333,b334,b335]

lemma a20 : h20.all (fun b => b.all evalRecord) = true := by
  simp only [h20, List.all_cons, List.all_nil, v320,v321,v322,v323,v324,v325,v326,v327,v328,v329,v330,v331,v332,v333,v334,v335] <;> rfl

def h21 : List (List Record) := [b336,b337,b338,b339,b340,b341,b342,b343,b344,b345,b346,b347,b348,b349,b350,b351]

lemma a21 : h21.all (fun b => b.all evalRecord) = true := by
  simp only [h21, List.all_cons, List.all_nil, v336,v337,v338,v339,v340,v341,v342,v343,v344,v345,v346,v347,v348,v349,v350,v351] <;> rfl

def h22 : List (List Record) := [b352,b353,b354,b355,b356,b357,b358,b359,b360,b361,b362,b363,b364,b365,b366,b367]

lemma a22 : h22.all (fun b => b.all evalRecord) = true := by
  simp only [h22, List.all_cons, List.all_nil, v352,v353,v354,v355,v356,v357,v358,v359,v360,v361,v362,v363,v364,v365,v366,v367] <;> rfl

def h23 : List (List Record) := [b368,b369,b370,b371,b372,b373,b374,b375,b376,b377,b378,b379,b380,b381,b382,b383]

lemma a23 : h23.all (fun b => b.all evalRecord) = true := by
  simp only [h23, List.all_cons, List.all_nil, v368,v369,v370,v371,v372,v373,v374,v375,v376,v377,v378,v379,v380,v381,v382,v383] <;> rfl

def h24 : List (List Record) := [b384,b385,b386,b387,b388,b389,b390,b391,b392,b393,b394,b395,b396,b397,b398,b399]

lemma a24 : h24.all (fun b => b.all evalRecord) = true := by
  simp only [h24, List.all_cons, List.all_nil, v384,v385,v386,v387,v388,v389,v390,v391,v392,v393,v394,v395,v396,v397,v398,v399] <;> rfl

def h25 : List (List Record) := [b400,b401,b402,b403,b404,b405,b406,b407,b408,b409,b410,b411,b412,b413,b414,b415]

lemma a25 : h25.all (fun b => b.all evalRecord) = true := by
  simp only [h25, List.all_cons, List.all_nil, v400,v401,v402,v403,v404,v405,v406,v407,v408,v409,v410,v411,v412,v413,v414,v415] <;> rfl

def h26 : List (List Record) := [b416,b417,b418,b419,b420,b421,b422,b423,b424,b425,b426,b427,b428,b429,b430,b431]

lemma a26 : h26.all (fun b => b.all evalRecord) = true := by
  simp only [h26, List.all_cons, List.all_nil, v416,v417,v418,v419,v420,v421,v422,v423,v424,v425,v426,v427,v428,v429,v430,v431] <;> rfl

def h27 : List (List Record) := [b432,b433,b434,b435,b436,b437,b438,b439,b440,b441,b442,b443,b444,b445,b446,b447]

lemma a27 : h27.all (fun b => b.all evalRecord) = true := by
  simp only [h27, List.all_cons, List.all_nil, v432,v433,v434,v435,v436,v437,v438,v439,v440,v441,v442,v443,v444,v445,v446,v447] <;> rfl

def h28 : List (List Record) := [b448,b449,b450,b451,b452,b453,b454,b455,b456,b457,b458,b459,b460,b461,b462,b463]

lemma a28 : h28.all (fun b => b.all evalRecord) = true := by
  simp only [h28, List.all_cons, List.all_nil, v448,v449,v450,v451,v452,v453,v454,v455,v456,v457,v458,v459,v460,v461,v462,v463] <;> rfl

def h29 : List (List Record) := [b464,b465,b466,b467,b468,b469,b470,b471,b472,b473,b474,b475,b476,b477,b478,b479]

lemma a29 : h29.all (fun b => b.all evalRecord) = true := by
  simp only [h29, List.all_cons, List.all_nil, v464,v465,v466,v467,v468,v469,v470,v471,v472,v473,v474,v475,v476,v477,v478,v479] <;> rfl

def h30 : List (List Record) := [b480,b481,b482,b483,b484,b485,b486,b487,b488,b489,b490,b491,b492,b493,b494,b495]

lemma a30 : h30.all (fun b => b.all evalRecord) = true := by
  simp only [h30, List.all_cons, List.all_nil, v480,v481,v482,v483,v484,v485,v486,v487,v488,v489,v490,v491,v492,v493,v494,v495] <;> rfl

def h31 : List (List Record) := [b496,b497,b498,b499,b500,b501,b502]

lemma a31 : h31.all (fun b => b.all evalRecord) = true := by
  simp only [h31, List.all_cons, List.all_nil, v496,v497,v498,v499,v500,v501,v502] <;> rfl

def shelf : List (List (List Record)) := [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31]

lemma shelf_ok : shelf.all (fun h => h.all (fun b => b.all evalRecord)) = true := by
  simp only [shelf, List.all_cons, List.all_nil,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31] <;> rfl

theorem getD_pass {α : Type} (f : α → Bool) (d : α) (hd : f d = true)
    (l : List α) (hl : l.all f = true) (i : ℕ) : f (l.getD i d) = true := by
  induction l generalizing i with
  | nil => simpa [List.getD] using hd
  | cons a t ih =>
    have good : f a = true ∧ t.all f = true := by simpa only [List.all_cons, Bool.and_eq_true] using hl
    cases i with
    | zero => exact good.1
    | succ i => exact ih good.2 i

def pickEntry (i : ℕ) : Record := (((shelf.getD (i/128) []).getD (i/8%16) []).getD (i%8) (none,[]))
lemma entry_pass (i : ℕ) : evalRecord (pickEntry i) = true := by
  have hg := getD_pass (fun h : List (List Record) => h.all (fun b => b.all evalRecord)) [] rfl shelf shelf_ok (i/128)
  have hb := getD_pass (fun b : List Record => b.all evalRecord) [] rfl _ hg (i/8%16)
  exact getD_pass evalRecord (none,[]) (by decide +kernel) _ hb (i%8)

def pickWires (i : ℕ) := (pickEntry i).2
lemma selected_safe (ids : List ℕ) : NoLive 8 (ids.map pickWires) := by
  intro l hl hn bad
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  exact record_sound (entry_pass i) hn bad
def frontier_s := expand 9 roots_s

def ir0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79]

def ir1 : List ℕ := [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159]

def ir2 : List ℕ := [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239]

def ir3 : List ℕ := [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319]

def ir4 : List ℕ := [320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399]

def ir5 : List ℕ := [400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479]

def ir6 : List ℕ := [480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559]

def ir7 : List ℕ := [560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639]

def ir8 : List ℕ := [640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719]

def ir9 : List ℕ := [720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799]

def ir10 : List ℕ := [800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879]

def ir11 : List ℕ := [880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959]

def ir12 : List ℕ := [960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039]

def ir13 : List ℕ := [1040,1041,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119]

def ir14 : List ℕ := [1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,1151,1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167,1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,1199]

def ir15 : List ℕ := [1200,1201,1202,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,1215,1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231,1232,1233,1234,1235,1236,1237,1238]

def ids_r : List ℕ := List.flatten [ir0,ir1,ir2,ir3,ir4,ir5,ir6,ir7,ir8,ir9,ir10,ir11,ir12,ir13,ir14,ir15]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma table_r : expand 8 roots_r = ids_r.map pickWires := by decide +kernel

lemma row_cert : NoLive 9 roots_r := by
  apply downLayer 7 roots_r (by decide +kernel)
  rw [table_r]
  exact selected_safe _

def ic0 : List ℕ := [1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1249,1250,1251,1252,1253,1254,1255,1256,1257,1258,1259,1260,1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279,1280,1281,1282,1283,1284,1285,1286,1287,1288,1289,1290,1291,1292,1293,1294,1295,1296,1297,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1310,1311,1312,1313,1314,1315,1316,1317,1318]

def ic1 : List ℕ := [1319,1320,1321,1322,1323,1324,1325,1326,1327,1328,1329,1330,1331,1332,1333,1334,1335,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373,1374,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1393,1394,1395,1396,1397,1398]

def ic2 : List ℕ := [1399,1400,1401,1402,1403,1404,1405,1406,1407,1408,1409,1410,1411,1412,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1423,1424,1425,1426,1427,1428,1429,1430,1431,1432,1433,1434,1435,1436,1437,1438,1439,1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1450,1451,1452,1453,1454,1455,1456,1457,1458,1459,1460,1461,1462,1463,1464,1465,1466,1467,1468,1469,1470,1471,1472,1473,1474,1475,1476,1477,1478]

def ic3 : List ℕ := [1479,1480,1481,1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,1495,1496,1497,1498,1499,1500,1501,1502,1503,1504,1505,1506,1507,1508,1509,1510,1511,1512,1513,1514,1515,1516,1517,1518,1519,1520,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531,1532,1533,1534,1535,1536,1537,1538,1539,1540,1541,1542,1543,1544,1545,1546,1547,1548,1549,1550,1551,1552,1553,1554,1555,1556,1557,1558]

def ic4 : List ℕ := [1559,1560,1561,1562,1563,1564,1565,1566,1567,1568,1569,1570,1571,1572,1573,1574,1575,1576,1577,1578,1579,1580,1581,1582,1583,1584,1585,1586,1587,1588,1589,1590,1591,1592,1593,1594,1595,1596,1597,1598,1599,1600,1601,1602,1603,1604,1605,1606,1607,1608,1609,1610,1611,1612,1613,1614,1615,1616,1617,1618,1619,1620,1621,1622,1623,1624,1625,1626,1627,1628,1629,1630,1631,1632,1633,1634,1635,1636,1637,1638]

def ic5 : List ℕ := [1639,1640,1641,1642,1643,1644,1645,1646,1647,1648,1649,1650,1651,1652,1653,1654,1655,1656,1657,1658,1659,1660,1661,1662,1663,1664,1665,1666,1667,1668,1669,1670,1671,1672,1673,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1684,1685,1686,1687,1688,1689,1690,1691,1692,1693,1694,1695,1696,1697,1698,1699,1700,1701,1702,1703,1704,1705,1706,1707,1708,1709,1710,1711,1712,1713,1714,1715,1716,1717,1718]

def ic6 : List ℕ := [1719,1720,1721,1722,1723,1724,1725,1726,1727,1728,1729,1730,1731,1732,1733,1734,1735,1736,1737,1738,1739,1740,1741,1742,1743,1744,1745,1746,1747,1748,1749,1750,1751,1752,1753,1754,1755,1756,1757,1758,1759,1760,1761,1762,1763,1764,1765,1766,1767,1768,1769,1770,1771,1772,1773,1774,1775,1776,1777,1778,1779,1780,1781,1782,1783,1784,1785,1786,1787,1788,1789,1790,1791,1792,1793,1794,1795,1796,1797,1798]

def ic7 : List ℕ := [1799,1800,1801,1802,1803,1804,1805,1806,1807,1808,1809,1810,1811,1812,1813,1814,1815,1816,1817,1818,1819,1820,1821,1822,1823,1824,1825,1826,1827,1828,1829,1830,1831,1832,1833,1834,1835,1836,1837,1838,1839,1840,1841,1842,1843,1844,1845,1846,1847,1848,1849,1850,1851,1852,1853,1854,1855,1856,1857,1858,1859,1860,1861,1862,1863,1864,1865,1866,1867,1868,1869,1870,1871,1872,1873,1874,1875,1876,1877,1878]

def ic8 : List ℕ := [1879,1880,1881,1882,1883,1884,1885,1886,1887,1888,1889,1890,1891,1892,1893,1894,1895,1896,1897,1898,1899,1900,1901,1902,1903,1904,1905,1906,1907,1908,1909,1910,1911,1912,1913,1914,1915,1916,1917,1918,1919,1920,1921,1922,1923,1924,1925,1926,1927,1928,1929,1930,1931,1932,1933,1934,1935,1936,1937,1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953,1954,1955,1956,1957,1958]

def ic9 : List ℕ := [1959,1960,1961,1962,1963,1964,1965,1966,1967,1968,1969,1970,1971,1972,1973,1974,1975,1976,1977,1978,1979,1980,1981,1982,1983,1984,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,1995,1996,1997,1998,1999,2000,2001,2002,2003,2004,2005,2006,2007,2008,2009,2010,2011,2012,2013,2014,2015,2016,2017,2018,2019,2020,2021,2022,2023,2024,2025,2026,2027,2028,2029,2030,2031,2032,2033,2034,2035,2036,2037,2038]

def ic10 : List ℕ := [2039,2040,2041,2042,2043,2044,2045,2046,2047,2048,2049,2050,2051,2052,2053,2054,2055,2056,2057,2058,2059,2060,2061,2062,2063,2064,2065,2066,2067,2068,2069,2070,2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106,2107,2108,2109,2110,2111,2112,2113,2114,2115,2116,2117,2118]

def ic11 : List ℕ := [2119,2120,2121,2122,2123,2124,2125,2126,2127,2128,2129,2130,2131,2132,2133,2134,2135,2136,2137,2138,2139,2140,2141,2142,2143,2144,2145,2146,2147,2148,2149,2150,2151,2152,2153,2154,2155,2156,2157,2158,2159,2160,2161,2162,2163,2164,2165,2166,2167,2168,2169,2170,2171,2172,2173,2174,2175,2176,2177,2178,2179,2180,2181,2182,2183,2184,2185,2186,2187,2188,2189,2190,2191,2192,2193,2194,2195,2196,2197,2198]

def ic12 : List ℕ := [2199,2200,2201,2202,2203,2204,2205,2206,2207,2208,2209,2210,2211,2212,2213,2214,2215,2216,2217,2218,2219,2220,2221,2222,2223,2224,2225,2226,2227,2228,2229,2230,2231,2232,2233,2234,2235,2236,2237,2238,2239,2240,2241,2242,2243,2244,2245,2246,2247,2248,2249,2250,2251,2252,2253,2254,2255,2256,2257,2258,2259,2260,2261,2262,2263,2264,2265,2266,2267,2268,2269,2270,2271,2272,2273,2274,2275,2276,2277,2278]

def ic13 : List ℕ := [2279,2280,2281,2282,2283,2284,2285,2286,2287,2288,2289,2290,2291,2292,2293,2294,2295,2296,2297,2298,2299,2300,2301,2302,2303,2304,2305,2306,2307,2308,2309,2310,2311,2312,2313,2314,2315,2316,2317,2318,2319,2320,2321,2322,2323,2324,2325,2326,2327,2328,2329,2330,2331,2332,2333,2334,2335,2336,2337,2338,2339,2340,2341,2342,2343,2344,2345,2346,2347,2348,2349,2350,2351,2352,2353,2354,2355,2356,2357,2358]

def ic14 : List ℕ := [2359,2360,2361,2362,2363,2364,2365,2366,2367,2368,2369,2370,2371,2372,2373,2374,2375,2376,2377,2378,2379,2380,2381,2382,2383,2384,2385,2386,2387,2388,2389,2390,2391,2392,2393,2394,2395,2396,2397,2398,2399,2400,2401,2402,2403,2404,2405,2406,2407,2408,2409,2410,2411,2412,2413,2414,2415,2416,2417,2418,2419,2420,2421,2422,2423,2424,2425,2426,2427,2428,2429,2430,2431,2432,2433,2434,2435,2436,2437,2438]

def ic15 : List ℕ := [2439,2440,2441,2442,2443,2444,2445,2446,2447,2448,2449,2450,2451,2452,2453,2454,2455,2456,2457,2458,2459,2460,2461,2462,2463,2464,2465,2466,2467,2468,2469,2470,2471,2472,2473]

def ids_c : List ℕ := List.flatten [ic0,ic1,ic2,ic3,ic4,ic5,ic6,ic7,ic8,ic9,ic10,ic11,ic12,ic13,ic14,ic15]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma table_c : expand 8 roots_c = ids_c.map pickWires := by decide +kernel

lemma col_cert : NoLive 9 roots_c := by
  apply downLayer 7 roots_c (by decide +kernel)
  rw [table_c]
  exact selected_safe _

def is20 : List ℕ := [2474,2475,2476,2477,2478,2479,2480,2481,2482,2483,2484,2485,2486,2487,2488,2489,2490,2491,2492,2493,2494,2495,2496,2497,2498,2499,2500,2501,2502,2503,2504,2505,2506,2507,2508,2509,2510,2511,2512,2513,2514,2515,2516,2517,2518,2519,2520,2521,2522,2523,2524,2525,2526,2527,2528,2529,2530,2531,2532,2533,2534,2535,2536,2537,2538,2539,2540,2541,2542,2543,2544,2545,2546,2547,2548,2549,2550,2551,2552,2553]

def is21 : List ℕ := [2554,2555,2556,2557,2558,2559,2560,2561,2562,2563,2564,2565,2566,2567,2568,2569,2570,2571,2572,2573,2574,2575,2576,2577,2578,2579,2580,2581,2582,2583,2584,2585,2586,2587,2588,2589,2590,2591,2592,2593,2594,2595,2596,2597,2598,2599,2600,2601,2602,2603,2604,2605,2606,2607,2608,2609,2610,2611,2612,2613,2614,2615,2616,2617,2618,2619,2620,2621,2622,2623,2624,2625,2626,2627,2628,2629,2630,2631,2632,2633]

def is22 : List ℕ := [2634,2635,2636,2474,2580,2637,2638,2639,2640,2641,2642,2643,2644,2645,2646,2647,2648,2649,2650,2651,2652,2653,2654,2655,2656,2657,2658,2659,2660,2661,2662,2663,2664,2665,2475,2581,2637,2638,2639,2666,2667,2668,2669,2670,2671,2672,2673,2674,2675,2676,2489,2603,2677,2678,2679,2680,2681,2682,2683,2684,2685,2686,2687,2688,2689,2690,2691,2692,2693,2694,2695,2696,2697,2698,2699,2700,2701,2702,2703,2704]

def is23 : List ℕ := [2705,2706,2707,2708,2709,2710,2711,2712,2713,2714,2715,2716,2717,2718,2719,2476,2582,2720,2721,2722,2723,2724,2725,2726,2727,2728,2729,2730,2731,2732,2733,2734,2735,2736,2737,2738,2739,2740,2741,2742,2743,2744,2745,2746,2747,2748,2749,2750,2751,2752,2753,2754,2750,2545,2755,2756,2757,2758,2759,2760,2761,2762,2763,2764,2765,2766,2640,2767,2768,2769,2770,2771,2772,2773,2774,2775,2776,2777,2778,2779]

def is24 : List ℕ := [2780,2781,2782,2777,2783,2784,2785,2786,2787,2788,2789,2790,2791,2792,2793,2794,2795,2796,2797,2798,2477,2478,2583,2640,2666,2720,2721,2780,2799,2800,2801,2802,2803,2804,2805,2806,2807,2808,2492,2605,2809,2810,2811,2812,2813,2814,2815,2816,2691,2817,2818,2819,2820,2821,2822,2823,2692,2824,2825,2826,2827,2828,2829,2830,2831,2832,2833,2834,2835,2836,2837,2838,2839,2840,2841,2842,2843,2844,2845,2846]

def is25 : List ℕ := [2847,2479,2584,2780,2848,2849,2850,2851,2852,2853,2854,2855,2856,2857,2858,2859,2860,2861,2862,2863,2864,2865,2866,2867,2868,2869,2870,2871,2872,2480,2481,2585,2586,2641,2667,2668,2722,2799,2800,2873,2874,2875,2876,2877,2878,2879,2880,2881,2882,2883,2884,2885,2886,2887,2888,2889,2890,2891,2892,2893,2641,2693,2894,2895,2896,2897,2722,2824,2898,2899,2900,2901,2902,2903,2904,2905,2906,2907,2908,2909]

def is26 : List ℕ := [2910,2911,2912,2913,2914,2482,2483,2587,2669,2801,2848,2849,2915,2916,2917,2918,2919,2920,2921,2885,2886,2922,2923,2924,2925,2922,2607,2926,2927,2928,2929,2930,2931,2816,2695,2932,2933,2934,2690,2826,2901,2935,2936,2937,2938,2939,2940,2941,2942,2943,2944,2484,2485,2588,2589,2642,2670,2671,2723,2802,2850,2873,2874,2915,2916,2945,2946,2947,2948,2949,2950,2951,2952,2953,2954,2955,2608,2956,2957,2958]

def is27 : List ℕ := [2959,2960,2961,2962,2963,2964,2965,2966,2967,2968,2969,2970,2971,2972,2973,2974,2975,2976,2977,2978,2979,2980,2981,2982,2983,2984,2985,2986,2987,2988,2989,2990,2991,2992,2993,2994,2995,2996,2997,2998,2999,3000,2550,3001,3002,3003,3004,3005,3006,3007,3008,3009,3010,3011,3012,3013,3014,3015,3016,3017,3018,3019,3020,3021,3022,2783,3023,3024,3025,3026,3027,3028,3029,3030,3031,3032,3033,3034,3035,3036]

def is28 : List ℕ := [3037,3038,3039,3040,2486,2487,2590,2643,2672,2724,2803,2851,2875,2876,2917,3041,3042,3043,3044,3045,3046,3047,3048,2498,2610,3049,3050,3051,3052,3053,3054,3055,3056,3057,3058,3059,2697,3060,3061,3062,3063,3064,3065,3066,2828,3067,3068,3069,2937,3070,3071,3072,3073,3074,3075,3076,3077,3078,3079,2591,2528,2747,2877,2945,2986,3080,3081,3082,3083,3084,3085,3086,3087,3088,3089,3090,3091,3092,3093,3094]

def is29 : List ℕ := [3095,3096,3097,3098,3099,3100,3101,3102,3103,3104,3105,3106,3107,3108,3109,3110,2644,2673,2675,2644,2489,3111,2725,2748,2804,2852,2878,2918,2946,2987,3041,3112,3113,3114,3115,3116,3117,3118,3119,3120,3121,3122,3123,3124,3125,3126,2924,3127,3128,3119,3129,3130,3131,3132,3133,3134,3135,3136,3137,3138,3139,3140,3141,3142,3143,3144,3145,3146,3147,3148,3149,2592,2529,2674,2816,2603,2749,2879,2947,2988]

def is210 : List ℕ := [3089,3090,3122,3150,3151,3152,3127,3153,3154,3155,3156,3157,3158,3159,3160,3161,2808,3162,3163,3164,2925,3165,2696,3166,3167,3168,3169,3170,3171,3172,3173,3174,3175,3176,3177,3178,3179,3180,3181,3182,3183,3184,3185,3186,3187,2593,2530,2750,2880,2948,2989,3122,3188,3189,3190,3191,3192,3193,3194,3195,3196,3197,3198,3199,3200,3201,3202,3203,3204,3205,3206,3207,2645,2678,2726,3208,3209,2853,2881,2919]

def is211 : List ℕ := [2949,2990,3042,3091,3123,3210,3211,3212,3213,3214,3215,3216,3217,3218,3219,3220,3221,3222,3223,3224,3225,3226,3227,3228,3229,3230,3231,3232,2531,2594,2532,2595,2646,2679,2727,3233,3234,2854,2882,2920,2950,2991,3043,3091,3092,3150,3151,3217,3235,3236,3237,3238,3239,3240,3092,3162,3241,3242,3243,3244,3245,3246,3247,3235,3248,3249,3250,3251,3252,3253,3254,3255,3256,3257,3258,3259,3260,3261,3262,3263]

def is212 : List ℕ := [3264,3265,2647,2680,2726,2728,2751,2805,2753,2807,2728,2492,3266,3267,2855,2883,2921,2951,2992,3044,3268,3269,3270,3093,3125,3271,3272,3273,3274,3275,3276,3277,3278,3279,3280,3219,3281,3282,3283,2924,3284,3285,3281,3286,3287,3288,3289,3290,3291,3292,3293,3294,3295,3296,3297,3298,3299,3300,3301,2533,2596,2534,2727,2752,2806,2754,2690,2545,2605,3302,2884,2952,2993,3093,3152,3188,3189,3190,3284,3303]

def is213 : List ℕ := [3304,3305,3306,3307,2676,3164,3308,3309,3310,3311,3312,3250,3313,2925,3314,2827,3315,3316,3317,3318,3319,3320,3321,3322,3323,3324,3325,3326,2648,2681,2729,2757,2810,2856,2885,2922,2953,2994,3045,3327,3328,3329,3330,3331,3332,3333,3334,3335,3336,3337,3338,3339,3340,3341,3342,3343,3344,3345,3346,3347,3348,3349,3350,3351,3352,3353,3354,3355,3356,3357,3358,3359,3360,3361,3362,3363,3364,3365,3366,3367]

def is214 : List ℕ := [3368,3369,3370,2597,2535,2758,2886,2954,2995,3371,3372,3373,3374,3375,3376,3377,3378,3379,3094,3127,3191,3217,3235,3284,3380,3381,3382,3383,3384,3385,3386,3387,3388,3389,3390,3391,3392,3393,3394,3395,3396,3397,3398,3399,2536,2598,2537,2759,2923,2692,2607,2955,2996,3153,3236,3237,3303,3380,3381,3382,3400,3401,3402,3403,3404,3405,3406,3407,2676,3165,3408,3409,3410,2808,3248,3314,3411,3412,2936,3413]

def is215 : List ℕ := [3414,3415,3416,3417,3418,3419,3420,2538,2599,2539,2600,2649,2682,2730,2760,2811,2857,2888,2926,2608,3421,3422,3095,3154,3192,3238,3304,3383,3400,3401,3423,3424,3425,3426,3427,3428,3429,3430,3431,3432,3433,3434,3435,3436,3437,3438,3439,3440,3441,3442,3443,3444,3445,3446,3447,3448,3449,3450,2650,2683,2731,2761,2812,2858,2889,2927,2997,3046,2999,3048,2498,3451,3452,3453,3454,3455,3456,3457,3458,3459]

def is216 : List ℕ := [3460,3461,3462,3129,3463,3464,3465,3466,3467,3468,3469,3286,3470,3471,3472,3473,3474,3475,3476,3477,3478,3479,3480,3481,3482,3483,3484,3485,3486,3487,3488,3489,3490,2540,2601,2541,2762,2890,2998,3047,3000,2550,2610,3491,3096,3155,3193,3239,3240,3305,3384,3402,3492,3493,3494,3495,3496,3497,3498,3499,3500,3166,3501,3502,3503,3504,3505,3315,3506,3507,3508,3509,3510,3413,3511,3512,3513,3514,3515,3516]

def is217 : List ℕ := [3517,2500,2552,2611,2651,2684,2685,3518,3519,2859,2891,2928,2958,3003,3050,3097,3112,3156,3520,3123,3162,3521,3522,3339,3385,3403,3423,3453,3492,3523,3524,3525,3526,3527,3528,3529,3530,3531,3532,3533,3534,3535,3536,3537,3538,3539,3540,3541,3542,3543,3544,3545,3546,3547,2501,2553,2612,2733,2763,2813,2765,2815,3548,3549,2860,2892,2929,2959,3004,3051,3195,3269,3307,3550,3551,3552,3340,3386,3404,3424]

def is218 : List ℕ := [3454,3493,3553,3554,3555,3556,3557,3558,3559,3560,3561,3562,3563,3564,3565,3566,3567,3568,3569,3570,3571,3572,3573,3574,3575,3576,3577,3578,2502,2554,2652,2686,2732,2764,2814,2766,3579,2691,2893,2960,3005,3052,3098,3113,3157,3114,3194,3268,3306,3270,3580,3125,3164,3581,3341,3425,3455,3582,3583,3584,3585,3586,3587,3588,3589,3590,3591,3592,3593,3594,3595,3596,3597,3598,3599,3600,3601,3602,3603,2503]

def is219 : List ℕ := [2555,2613,2653,2687,2734,2768,2817,3604,2693,3605,2961,3006,3053,3099,3115,3158,3116,3159,3196,3211,3242,3272,3308,3606,3607,3608,3426,3456,3494,3523,3524,3582,3583,3609,3610,3592,3611,3612,3613,3614,3615,3616,3617,3618,3619,3620,3621,3622,3623,3624,3625,3626,3627,3628,2504,2556,2614,2735,2769,2818,2862,2931,3629,3630,2962,3007,3054,3197,3212,3243,3273,3309,3343,3388,3405,3407,3631,3632,3633,3427]

def is220 : List ℕ := [3457,3495,3634,3635,3636,3637,3560,3638,3639,3640,3641,3642,3643,3644,3645,3646,3647,3648,3649,3650,3651,3652,3653,3654,3655,3656,3657,3658,2505,2557,2654,2688,2770,2861,2930,3659,2695,2963,3008,3100,3117,3160,3118,3213,3244,3274,3342,3387,3344,3406,3660,3661,3662,3165,3428,3458,3525,3526,3584,3663,3664,3665,3666,3667,3530,3594,3668,3669,3670,3671,3672,3673,3674,3675,3676,3677,3678,3679,3680,3681]

def is221 : List ℕ := [3682,3683,3684,3685,3686,3687,3688,3689,3690,3691,2506,2558,2771,2895,3055,3009,3119,3214,3245,3275,3345,3496,3459,3527,3585,3609,3663,3692,3693,3694,3695,3696,3697,3698,3699,3700,3701,3702,2507,2559,2615,2736,2772,2819,2863,2896,2932,3010,3056,3012,3058,2655,3703,3198,3215,3246,3276,3310,3346,3389,3408,3497,3460,3499,3101,3704,3705,3706,3707,3708,3709,3710,3711,3709,3563,3712,3713,3714,3715,3713]

def is222 : List ℕ := [3645,3716,3717,3718,3719,3720,3721,3722,3723,3724,3725,3726,3727,3728,2508,2560,2655,2689,2773,2820,2897,3011,3057,3013,2816,2697,3101,3120,3161,3121,3216,3247,3277,3347,3498,3461,2676,3129,3166,3729,3528,3586,3610,3664,3692,3693,3730,3731,3732,2827,3596,3733,2936,3672,3734,3735,3736,3737,3738,3739,3740,2509,2561,2616,2656,2698,2737,2774,2821,2966,3016,3060,3741,2824,3742,3102,3131,3167,3199,3278]

def is223 : List ℕ := [3311,3431,3464,3501,3743,3744,3745,3553,3587,3554,3588,3694,3706,3730,3592,3746,3747,3748,3749,3750,3751,3752,3753,3754,3755,3756,3757,3758,3759,3760,3761,3762,3763,3764,2510,2562,2617,2657,2699,2865,2934,2967,3017,3061,3765,3766,3103,3132,3168,3349,3391,3410,3432,3465,3502,3767,3768,3248,3769,3634,3665,3636,3667,3695,3707,3731,3530,3770,3771,3772,3773,3774,3775,3776,3777,3778,3779,3780,3781,3782]

def is224 : List ℕ := [3783,3784,3785,3786,3787,3788,2511,2563,2738,2775,2822,2776,2864,2933,2968,3018,3789,2826,3133,3200,3279,3312,3280,3348,3390,3350,3409,3433,3466,3790,3791,3792,3314,3555,3589,3556,3635,3666,3637,3708,3560,3594,3793,3794,3795,3796,3797,3798,3799,3800,3801,3802,3803,3804,3805,3806,2512,2564,3807,3808,3809,2739,2777,2899,3062,3019,3134,3810,3811,3812,3219,3250,3281,3351,3503,3467,3813,3814,3815,3590]

def is225 : List ℕ := [3557,3613,3640,3709,3816,3817,3818,3748,3794,3819,3820,3821,3822,3823,3824,3825,3826,3827,3828,2513,2565,2658,2700,2778,2823,2779,2900,3063,3020,2690,2783,2828,3829,3135,3282,3313,3283,3352,3504,3468,2808,3286,3315,3830,3591,3558,3614,3641,3710,3732,3711,2696,3563,3596,3831,3749,3750,3795,3819,3820,3821,3832,2936,3799,3833,3834,3835,3836,3837,3838,3839,2514,2566,2785,3840,3841,3842,2901,3067,3024]

def is226 : List ℕ := [3136,3221,3252,3288,3843,3844,3845,3353,3392,3354,3506,3471,3534,3565,3846,3847,3848,3669,3642,3713,3849,3850,3851,3796,3772,3852,3853,3854,3855,3856,3857,3858,3859,3860,3861,2515,2567,2786,2935,3025,3068,3026,2692,2937,3137,3222,3253,3289,3355,3412,3472,3507,3473,2924,2925,3355,3413,3535,3566,3670,3643,3714,3733,3715,2696,3645,3672,3862,3773,3797,3774,3832,2827,3799,3852,3853,3854,3863,3864,3865]

def is227 : List ℕ := [3866,3867,3868,3869,3104,3138,3169,3202,3223,3254,3290,3316,3356,3393,3414,3439,3479,3511,3536,3567,3597,3617,3647,3673,3697,3717,3734,3870,3871,3753,3777,3800,3822,3833,3872,3873,3874,3855,3863,3875,3876,3877,3878,3879,3880,3881,3882,3883,3884,3885,3886,3887,3888,3889,2516,2517,2618,2660,2701,2741,2829,2867,2903,2904,2938,2974,2975,3070,3139,3224,3255,3291,3357,3440,3480,3537,3568,3618,3648,3718]

def is228 : List ℕ := [3890,3891,3754,3778,3892,3893,3894,3895,3896,3897,3898,3899,3900,3901,3902,2661,2702,2742,2787,2830,2868,2905,2939,2976,3029,3071,3538,3569,3598,3619,3649,3674,3698,3719,3735,3903,3904,3905,3755,3779,3801,3823,3834,3906,3907,3908,3909,3856,3864,3910,3911,3912,3878,3898,3913,3914,3915,3916,3917,3918,3919,3920,3888,3921,2568,2619,2569,2788,2906,2977,3030,3106,3170,3203,3256,3257,3317,3395,3415,3441]

def is229 : List ℕ := [3442,3512,3539,3570,3620,3650,3720,3922,3923,3756,3780,3924,3925,3926,3927,3928,3929,3879,3930,3931,3932,3933,2520,2572,2621,2743,2789,2831,2869,2907,2940,2978,3031,3072,3934,3935,3204,3225,3258,3292,3318,3360,3396,3416,3443,3481,3513,3936,3937,3938,3757,3781,3802,3824,3835,3857,3865,3939,3940,3941,3880,3899,3913,3930,3942,3943,3944,3945,3946,3947,3888,3948,2521,2573,2662,2703,2790,2908,2979,3032]

def is230 : List ℕ := [3949,3950,3107,3140,3171,3141,3226,3259,3293,3361,3444,3482,3951,3952,3953,3954,3540,3541,3599,3621,3622,3675,3699,3736,3758,3782,3955,3956,3881,3914,3957,3958,3959,2522,2574,2622,2663,2705,2870,2909,2941,3960,3961,3962,2980,3033,3073,3108,3144,3173,3362,3397,3417,3963,3964,3965,3966,3445,3483,3514,3623,3651,3676,3700,3721,3737,3858,3866,3967,3968,3882,3900,3915,3931,3942,3957,3969,3970,3888,3971]

def is231 : List ℕ := [3972,3973,2523,2575,2744,2791,2832,2792,2910,3974,3975,3976,3977,2981,3034,3145,3205,3294,3319,3295,3363,3978,3979,3980,3981,3446,3484,3571,3600,3572,3624,3652,3722,3759,3760,3803,3826,3836,3982,3983,3883,3916,3943,3984,3985,2524,2576,2623,2664,2706,2745,2795,2834,3986,3987,3988,2982,3035,3074,3109,3146,3174,3206,3229,3262,3298,3321,3989,3990,3991,3447,3485,3515,3544,3575,3602,3701,3723,3738,3827]

def is232 : List ℕ := [3837,3992,3993,3884,3901,3917,3932,3944,3958,3969,3984,3888,3994,3995,3996,2525,2577,2796,3997,3998,2871,2942,2983,3036,3147,3230,3263,3299,3999,4000,4001,4002,3364,3398,3365,3418,3448,3486,3545,3576,3653,3677,3654,3724,3783,3804,3784,4003,4004,3860,3867,3885,3918,3945,3970,4005,2526,2578,2624,2665,2707,2746,2797,2835,2872,2913,2944,3110,3148,3175,3207,3231,3264,3300,3322,3366,3399,3420,4006,4007]

def is233 : List ℕ := [4008,3546,3577,3603,3627,3657,3679,4009,4010,4011,4012,3761,3785,3805,3886,3902,3919,3933,3946,3959,3888,4013,3972,3985,3995,4005,2527,2579,2798,2914,3037,3075,3038,3149,3232,3265,3301,3367,3487,3516,3488,4014,4015,4016,4017,3547,3578,3628,3658,3702,3725,3739,3726,4018,4019,4020,4021,3762,3786,3828,3838,3861,3868,3887,3920,3947,3973,3996]

def ids_s2 : List ℕ := List.flatten [is20,is21,is22,is23,is24,is25,is26,is27,is28,is29,is210,is211,is212,is213,is214,is215,is216,is217,is218,is219,is220,is221,is222,is223,is224,is225,is226,is227,is228,is229,is230,is231,is232,is233]

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma table_s2 : expand 8 frontier_s = ids_s2.map pickWires := by decide +kernel

lemma rest_layer : NoLive 9 frontier_s := by
  apply downLayer 7 frontier_s (by decide +kernel)
  rw [table_s2]
  exact selected_safe _

lemma rest_cert : NoLive 10 roots_s := downLayer 8 roots_s (by decide +kernel) rest_layer

end CircP

def wit_circuit : Circuit :=
  ⟨[⟨.or, [3, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.not, [17]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [19, 18]⟩], 20⟩

theorem wit_gates : FanInTwo wit_circuit := by
  intro g hg
  simp only [wit_circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem wit_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit_circuit := by
  decide +kernel

theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609959 (5 * i.val + j.val)) wit_circuit := by
  decide +kernel

end PEqualNP.Outside.V_meta_123928__k11

theorem PEqualNP.Outside.V_meta_123928__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609959 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609959 (5 * i.val + j.val)) C →
  11 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_123928__k11.wit_circuit, PEqualNP.Outside.V_meta_123928__k11.wit_gates, PEqualNP.Outside.V_meta_123928__k11.wit_reads, by decide, PEqualNP.Outside.V_meta_123928__k11.wit_rep⟩,
   fun C hC _ hrep => by
    have hno : ¬ C.size ≤ 10 := fun hs =>
      PEqualNP.Outside.V_meta_123928__k11.restrict_bound PEqualNP.Outside.V_meta_123928__k11.row_cert PEqualNP.Outside.V_meta_123928__k11.col_cert PEqualNP.Outside.V_meta_123928__k11.rest_cert C hC hs hrep
    omega⟩
