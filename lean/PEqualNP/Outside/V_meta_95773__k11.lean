import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95773__k11

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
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
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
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
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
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

def asg (n a : Nat) (i : Fin n) : Bool := a.testBit i.val

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 28 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 16 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def f_U : BFn 6 := fun x : Fin 6 → Bool => (240757273825597303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows_U : List ℕ := [3, 3, 7, 7, 11, 11, 13, 13, 13, 15, 19, 19, 23, 23, 27, 27, 28, 28, 28, 29, 29, 30, 30, 30, 35, 35, 39, 39, 43, 43, 45, 45, 45, 47, 51, 51, 53, 53, 53, 53, 55, 58, 58, 58, 58, 59, 60, 60, 60, 61, 62, 62, 1, 2, 5, 6, 9, 10, 5, 9, 12, 14, 17, 18, 21, 22, 25, 26, 12, 20, 24, 21, 25, 14, 22, 26, 33, 34, 37, 38, 41, 42, 37, 41, 44, 46, 49, 50, 21, 37, 49, 52, 54, 26, 42, 50, 56, 57, 44, 52, 56, 57, 46, 54]
def xs_U : List ℕ := [0x22074d51854d5221ffff18ffff, 0xc0f0a2ae0aa2ac3f0e3fe0fe3f, 0xcc1b34c6b334cfc1f3ccff33cc, 0x77603b0b5c3b0ffe03f0ffc3f0, 0xbbbdc00defc00ffffc00fffc00, 0xffdefff000000fffffff000000]
def pool_U : List ℕ := []
def NN_U : ℕ → ℕ
  | 4 => 0x4
  | 5 => 0xbd
  | 6 => 0x429
  | 7 => 0x356
  | 8 => 0x32
  | 9 => 0x1
  | _ => 0
def HT_U : ℕ → ℕ
  | 4 => 0xd0afd3afae2c82891c4d670f036030b7
  | 5 => 0xfcfbe39cfc66e5c0fb9d4ef0f9dae36cf91b6835f758651ef57f6a06f41c6b60f203febaf17ad962ef555526ee875740ec62053eebda87ece69e37ebe4573921e3a7b36be0974e2ce054f58fe012dc84dd3464b6dd2d5d4cdb726415da053b4fd89d831ad71ad85bd6d6dfb8d68c1326d5d461cbd5cba767d2304b6ad113c2b9d07bf77acf30988bccd10ab2ca368e89c6ff2f3bc3ac5070c2c1d8d2c27ca013c14dcf11c0aef023bf9c857dbc28e2ebbb7027a7bb36255db7e09331b5508a64b4bf7434af12c5f0addc8c67acc529d2ac797ae9abd80620ab940d7daae60b4ea9bd615ca4724e4ba41fd5979f7ba1189f00af069d4633449d3a07e99c69d0109b43f0849ab370f29a45dd479813e60897711ec5956f049e950e4da394b980089280871a8f67f82a8dffc17a8cc432918c1d21d78929da5f87b8af4e856fffec82aae7bd8299ba2c81a7bf5a81a79ec6802afd9c7b4894a57b3bebf477fe7a5877d8233e779970bc7510311b7436587e73c3fd1572a35c97713353727107915370f5b52d709073e87082f9d1704c7b456f9660c46f9260496eac9e206cc04ad16c6018dc6b3d0bb46b31a1d16aeb6c006aad8e736a40640a6a0fe77f65e0451e6574ebf76066daee5d37b5255c41f1775bef90ca5adc905f5903383e57ffe93156fff6855543718053b7fad55390becd52ffac8f52e9e1ad526064314e5b24c84d65fa9e4cbc18564bd9868e4b68edb1489f89b84811cb8a475227f4472d965047043ecf4682ac48465814d045740c5045402796444e2cc44208a3eb3c6c405a3b19b421374f20523713365a3709fdba3632923934d3de49347026b533adfebd334386182d7849ce2a8efe59280f5bf32669cfb3265bfeb5247c95c323efc1e42069bce01d31f19d1b8225f61a2f41eb1a0dd013196fcacd18766cc617bdee12157f86db137e009513759019132df4661296265d11bd212c1101923210553feb0fd7a2020fb129a40e4270cb0cd146e20c494e6f09f8955e08fe823a07e8544d0790b25706d2e81402f2393e01dbcf13013709a9
  | 6 => 0xfffb73cdffd72d55ff127dcdfec850ddfe2cd00dfe123df1fe03eb81fdcfeac4fdc31b43fdbe8bbefd8b0478fd81addffcad293bfc5c814bfbaa9077fb170f4efaae7477fa5209dbfa3c6fdffa16166efa0d7925f9edc795f9a2b96bf97e7d7cf9595cf0f957d099f948d0f4f8f2bed8f8f036e2f8d5ce4af8ceb276f7de00c3f75304bdf6acfeaef6a03881f65c3fdef5f94da0f5d970abf59d5580f5222aa0f5215a85f50acc12f4f1c148f49c4bc2f47a7d65f473ac25f471e468f446325ef42debc5f42dc11bf42ac268f41f578cf4128e6ff40239bbf36aaccff2bc0c9ff22746e7f1a565d7f0e842c8f09b3f0bf0967b8af05f5c40f0558780f0456dd8f02693c5f0063e85ef9b6f15ef7b1a12ef76d6e3ef72eed0ef6990c9ef5d5947ef58e0cbef53d362ef512bfbef3911e6ef1960a4eebc0559ee553a86ede90364ed0cf68deced27f6ec9952e6ec307557ebfd80feebec7cb4ebe3e001ebac07d8eb58c2eceb070a5aeaad1d72eaa03fbfea85c575ea5ed306ea07e478e9e288abe9afa9e4e991482be97167f0e969fccde944a6c1e92c4342e8e204ece8b8ec2ee894da87e8157f60e7fbb894e704a808e6c273a9e67a21e5e64a40c2e60e3c89e602a50fe5fe2c93e5f189b0e5e59939e5dec87ce5c230a5e5beac6ce5a93391e5852242e5246136e4e24af2e4dcc583e4ca29ebe498cce0e49053a8e45fd2efe41bda4ce3af9f91e3993fa3e32ff3aae2ea0855e2bb8525e254cef2e210d64fe20ac0c9e13dd1e4e1110b7ce0fae656dfe34224df4709d3df258567df18183aded83274de7bd1a9de6def73de505f7fde37d906de01f602de01ace8ddefd1adddba1135dda74a96dd86b812dd6339addc7e7426dc4e1a71dc1fbc2adb9dd5e2daf0c805da5285d6da238f2bd9be1f25d96cd66dd9490c7ad91ae2ced8f9852ed89a9972d88be35fd88b28dfd865f5fad847eabcd7e32932d7e0322cd7c32df1d7989679d7941dfdd78389c2d755d779d7549dd6d71cffd4d71ad85bd6ed4e7bd6d0c4c3d600c26dd57d7e3cd553321dd5315b75d4805b6dd46f8677d4579eb0d4236b27d346cac5d323bfeed2facbf3d2e2a5e9d25e5710d1fde062d177c7fbd12500dbd06448f5d03e13b4d01b10fccfcc9576cfab4c21cf9f1f8ecf77cb73cf489e0bcf38d7ddcec878b6ce8e6dddce512219cdf3f0bacdc3d060cd7fd7bdcd5ccc02cd58aa12cd15f0b9cc5f098ccc03d881cbcdc1f8cba2cc5ccb7b3427cb339874cb2f1ff8cb1b9173cb0e4a79cb07e66acb036deecafcfa4ccaf98a17caef9fd1cada86dacab7b3e7caad3641ca894051c9b75040c9b1bc02c8745e5bc827da94c740a57dc735dfc2c7136fa6c6a31112c671e13ec66fd222c6610244c62982f9c61aa00dc598f3d8c54f0b06c54c01b2c4b9b158c49634ffc4585c69c406d1a6c3d6f6a2c373327cc32359d3c290124cc28bc800c27651ecc1ed8c87c1c6af39c1b8540dc19d9900c1630eadc15eafffc14658bac10b4aaac0ec9ddec0c75207c071c7c6c0065acdbfbb8518bf9842d6befd34bebe6e1ee8be3b86b7bd6cea96bcf6c5d2bcc13da8bc7ad490bc799226bc6ae79dbbef3e5ebbbe2f0fbb889c1dbb4ba73dbb3341d4bb074d72baef52dcb9df2e73b9c53065b93978dab91682feb8747336b86caacbb85d9fd5b807d2a8b7f5be28b7d41ea0b7774568b737c049b7255baeb6d32130b6c5c4f6b6b84959b695b1bbb690fdfbb63514f2b62ba778b5f819d3b5997243b53d85b5b51f4ba7b51ded9eb5134079b4f98d12b4e20fafb49007d1b4486c1eb36fc15fb329a63db3202058b2e5ad9ab2b1f227b29a4e0ab203c6b1b1fa40ccb1bfce0eb1b5505ab1774469b16b80beb107b584b0d6a0bfb08f70ceb05f965caf4d976baf3fc506aefbcc63aed63b5fae61ea80ae343fedaddf5332adb507dbad7bf6daad5d9521ad538adcad3649c3ad2622d8ad24ed20acd0f340acbdd564ac56174eac37b595ac106a37abd80620abab13b4aba2d4a3ab7c2e92ab7760adab772299ab4a53fdab38dbeaaae60b4eaae11263aad78c7eaaa6a330aa2cf13ba9f3913fa8f21e58a8b6a6c4a8a91279a8a2a37ca86519d6a8032007a7c4a59ea77bec87a6bd853fa620865ca5b509f9a5ab4f91a55a71d8a51eadb0a51db211a512d625a4bf97a7a4b611c2a4aaa0aba485846ca47b9f04a467b17aa43cb85aa3fd9ef1a3eba855a3b58c69a36f1d03a34b41c4a30289a0a295c003a256972ba246114fa2129e88a0f6cce9a0ef12dea0aa4f46a079044ca072d6f9a0607e9f9f182e039f11e8449ef3868b9ee4b85a9ecc3b2d9e7875dd9e66e4aa9e4c91199dbd69239d8e933a9d42122a9d1c97e79cc2d7099ca3557e9c0f93a69beee54e9bbe10ff9b9ff2989a45dd479a3f03e399fb0b4099f179b199860aba991aeff29911ddf198dbd647985a99a29816a0ff980df6fc9807da8e97ccfeb69779995896f6e52a96ae75ae95737df6950a57c994e5774094a17e9d9461638f94460461943f796893f005d893e2529c93aa5dcd9340ddd392fce53092ed865c92c17e6692acea3f9291ebdc928e888692673d28924a50299243bc3b920e5ae49201e6a591f5458c91d6349b911633ca9068ce85904494d4902b56829018f36e8f4192218f0576f68effe56a8ed433608ebbecc78e88f4f98e53e7108e48e5528e04ecaf8df2a0fb8dda05de8dae53d48daa82838d960d3b8d92892d8d85de3b8d2d5bfb8ce0485c8ca1894a8c9a8fdd8c56973a8bb906188b6068ec8b168a068ad426868a07922389eb5a4989e7711489a3787188c57abd88b65fdd88924e5a881af6f387e9fc1087c2f1e3877ef940874d9fda86b75190864a539a863d842c86017912851c96b78423623883e7d6e483d2a7c383a37eb5832d427b83284e8a82e455e782d446a382acc83782657c30826486e382208e4081f6c58981c147ec816f6d4c8165e76781046dab80982d4c8095d6d4806a24ca8051de31803734937fa0d2f77f8887207f6ac6857f2931a77f1155077eedd3f17e53498f7e44f71f7e0f50ec7e00fe7c7dc7f4657cd7dc517ca374df7c7498997c5f7c3c7c53e7207c5229cb7bf6f69a7bbcf0687b814bb37b4fefab7b036a457ab37dd27a9505d27a9315797a4f1cd6798e9747795fe6ea7918515778e60bdc78dc100078b08e087893a8d77855e220784bfd777807d26d77e5d9d977e3f31f779ffa7c779970bc76eed98876caadf076813c1f75a66c667597f2a67568992d755c49e7753edbd37535081975186f04750db61574dcde9a74b867f474b2f006747ae627746ef7637416831d740526c57396fdc67319e46172aeea9c72a45e76729e1451727de67d72772317726e26b47251626e72491ca57239d75371f404d571cd25fd71730081712dee9b7100b7ef70fbf95a70c577a57096931e709073e87083c55b7073d0c170529a7b6f9660c46f8452716f1c4dae6dc6e7426d6c7a406d1a65086cb91f376cb8fc136cb64ea96be0747e6ba72b4c6b53d29d6b5090cd6a25a07b6a0291df69c667cb695e3cd069286efa691c6edf69039b2868df231b68568afe6851d162684b2cd96814ce606812925b67fd1af267f68f5367b9438f67646d6f6756c5ea665462ab65c19976656827f8650a995e64f3ffe464afd5cb649bb9ea641ec75663a09080637b315d63155c41630e034562bd18d26213c359617d9ac861398469612a74ac60c9f62a60b6959e609f8bd260857d2d5f8d8d5f5f8c1ce15f8815715f7151575f67cb725f6691055e8d729e5e84a5ef5e802d735e7161305e3ac6105df6cd6d5def41ff5db97ea85d45ac795d1600425b3603b95ab260495aa5f1475a7514855a736c2059ea029659e7c2cc5995faaf59878766597674db596be1a0595d7fce58d9d73558bc14ce58b1ff90585fe6da57578ae0572e5a1957241c8c571091c056ea617656e1262156169d1f55e92a42557228745514fd9b5506ab2b54ed191554b0b1ac54a92072545afeb85442d4d953287a40522bb43d518ccc2a51661b2b515c4df45154c985511df2ff510ed81250a4716b4fecfe204f79e37b4f35ead84ed3576a4e4d62444e22e60b4e1016804dcfca7d4dce09454d9dd7a04d82c4c74d7a511f4d6dbbcd4d5c69244d1367ed4ccfc7434c91c7b34c76a70b4c32ae684bf4ff634bbc3fc54b7847224b74a4124b702b964b30ab6f4b2c32f34b0f65e54ad27d214ad1f5114a616a3b49e4feec49cdc6084983d24149150b5348a7e67c486e8cd4481db6774809dec247b690e547b423da47ac8e89478eb9dc4764531e4758472a473584cd4729ef0446a8bdb0469383bd468e444e463f4c654635c68045eb1c60455e5bfa451ffd9744f9218e44dae54c4427be6443ab7a044399cb204358687d4343d5ca42e3471142def41b426c3e7a4256a530425586174236187a421b807840ca3f11407ec0574053479e3ffc30093fb629bb3ef3e21e3ea4cd1b3e654ec53e43af073e27b91d3e12c2213dd9dbdc3d0249463ce4982d3c75a8393c6c405a3bbeb8a13baefb913b7ca25d3b63b7723b4790843b2d45f73aef7d3f3aab849c3a4af11139cfb75139ad027f397a8478396fae68394a154439368bd53895bef13881b7f6387965b33851c64e382f4f8a37a75d79378fe9a1375cdb543729930d3649c97d362845113606c70e35b53d2a35744f143561892435605745351c5ea234bfa47f34b4911c349c04533458f3873424f00933df625f33de907d33ad22b23347c4683303ba6632e89aa432d1c56432319a8c31f54d8e31d9e82031c2bb18318fa0cb317265693161600930fd881c30dfa0b530c6a9eb3008616b2f8fddc02f8b2be72f7378422f0fc0ae2e7a89972e4d98b62e43ce2d2e4059b62e25a09c2df868fe2df00e252de2d1c82dae25d72d73fc422cd1bd3d2ca8ff492beb7a2f2be3e0412bba3cf12baecd212baba71d2baa54a52a7f6fd02a799cf4296d0fe229267cb028a897a9286806e027b106c8279d1e8827620278271103c426fe90dd26a81637263b9787247e8c0e247dc3f82454fbce23afc44b238ea461236ea226236ae45c235f820723385b17232aa98322871ced227df3d122784d0f223bfec9222dac5922158b922202baae21dd200c212b1359211d3378210969ac201c2f151fa79f9b1f96bca81f48c2601ee129111e8d9cb71e7bcab31e49a4141e2ba3871dfe1f701dd868e21dcf9ed81dcccee61d8ba6351d8b83ae1d5da3851d3540991d19aae21cce2bf11c9070001c8e4f661c6e26421be4ae041b7fe5251a39f5271a0700ff19fdf84a19f3b0c219daa0331983b9d1192f266918fcd2c318e14a9118ab7795189ba54018921f5b1857ac9d184e26b817d81e1a17c9596317ad189517919a021732a05f17274f5d16e356ba16acdd6f165242f216240a0415f7a22315e01e0814e4ae9414a46ba71473b62313eb696b13a770c8132fdcbb12ffd23a12f43b9c12edf5dd12ea6bfb12cf942412a9fd3a12a848c61242f243123253fe1226299512102cea11fef9a011b1314b112c1671108a7516103c38841037c0080fc69ebe0f7833a60f660a5f0f40f1080efcf8650e8bebde0e1b117c0e07d9b90dd718d90dc4d6680db213410d0d332b0d00fef20cedeb8a0ca9f2e70c92cd3c0c6de3ee0c593f830c3f40380c220b510c1e09500c170c120bd82ab00b5c76900b4d24130b2a5f3c0acaea550aa38a280a773bfb0a46cf2809feb49409a9770408bd0072086601e70850a56507d29493078eab780781e64a0770e0db0756344007540ae0074ab2d506f85d2e06b4648b069190d5061cc36d0558bc8d04e83e1d04db48aa0412b4090407298f0390d1cf0370caab034f463f032c03920329b05002e48c0002a5944d02a11bd1028faeb40237d12701f3d88401dbcf1301beac740186901c00fd1d7300d6e27200d3ca500092e9cf
  | 7 => 0xffd596e5ffd3ae15ff40f5c8fefdef1efeacfbe9fe9e2c0bfe90270bfe690346fe521d20fe4c2e68fe34ec22fe2b9089fd2aee79fcd20246fc9fbf1afc902a98fb79df8ef98bdc14f97a98e6f9595cf0f8c40fc1f846ca89f7d91db4f797bfc9f77d1d9df72f766cf6fc1b44f6aeac54f657f60ef61f6e66f5e1c102f59d5580f583cb8ef542e2fbf4dbb7d3f4b016b6f47b1417f471e468f446325ef4371b74f42debc5f41e1775f3a55776f3615ed3f25f570ff1c69284f1b10c81f1903641f1246aa0ef67e516ef5d5947ee8a3183ee3d0b91ee35b084ee226965ed859b1bed172c05ed0a59baecfc89d9ec5115cbeb9c1581eb741fafeb581cdeeb55627eeaca52c1ea971d3fea2f82f2e98cf9b6e944a6c1e7ebf5abe7a7fd08e795b83ce7836ce8e75a7db2e7503e38e7400508e6e0e8efe6c60094e6c324c1e6a52086e6771e3ee67023d5e633259be602a50fe5cf5600e5a93391e587ba4de52d8a95e51ca35ee4dcc583e45fd2efe3d1adabe2fc2397e2c26e68e254cef2e1d0b27fe190042ee16f9e89e049befde02d088be0177193dfe90fe8dfd2fcfbdfb85acfdf75253bdf695c86df2d7ae9decdfa8ade7bd1a9de3b0404de37d906de1e57d7de1dca60dd86b812dd152478dcfcc16edceb53e8dcb8c8cbdc74d028dbecdcfbdb9698cedb5cd18edb200847db103a20da5707e7da1ab936d9e46abfd967ba30d915e1efd88be35fd882604cd841daa4d7a22024d7989679d704eaccd6f60cedd6b969a4d625980dd61a7103d5e0917bd57f3bf1d5734652d56eaff5d551db17d53b434ed533c55cd4f49177d4667ea8d44d66c6d41d1083d3df8085d3d7078bd387508cd36dfef6d3535ccad3058ff3d2c19a9fd2903223d15de252d149e90cd08655e3cfd0f56ecf7096b3cf2e9851cf2c9e10ceb7ce38ce8e6dddce604676ce512219cdd99f8bcdc3d060cdb314c6cd7d0d71cba1be43cb978ee2cb8f997acb5dc5a0cb5c3626cb3cc823cb339874cafdab9aca8c00e8ca670b82c9f90374c975f74cc91306f7c8dccb63c8b06d4dc7f8440bc7d1e6d9c7b0626dc77423bcc70937bcc6a091eec5d8e654c56dcbb7c41cd295c36bf769c25dc98dc1f5e801c10b4aaac0ff9994c09e4f3cc023525fc019bce3bf786fb0bef3592dbeada9b7be98ad95bdd0b68cbd43c7e0bd3f657ebd38d24abd3459cebcf4d9a7bce27299bc66eb21bc4b0fb5bc13177fbbf78107bbef3ea1bb889c1dbb4b6468baed37f3baa439b7ba315ae8b9ac9713b97042a1b9689e70b92c49feb8380e28b7b061d8b75f400bb71b4768b716a706b6798bc6b66deb85b6359323b5ef2ef5b5811f13b4aa6e16b48bd4fbb485c0a4b47ec86cb45aca20b3ed9e41b3be757ab3a968c3b37a7cd7b329a63db2aebb7bb26ac2d8b23440a6b203c6b1b1c599b4b1573a76b13a6598b0d6a6b0b092ae0db04a9f94b04451dcafb0c724af84f87faf6e4ecdaf3fc506aeeab0eaaea6b847ae03e5efadbfed4cada908e9ad2622d8ad010c18acddbfcbac754742ac40effdab4fb9deaad647b1aa59ed29aa29da52a9540743a9246120a9202f24a91b902ea8a91279a88e12d6a82e27b7a7c5bcd1a7bf351aa781c42ea72e495fa72c90e8a71e4048a6e89845a5cf42a1a58e32c1a4bf97a7a45c3275a42e2242a3cd86cfa295b123a286e145a278dc45a26c981aa263724fa256972ba2289f77a1440ae49f7822fe9f44387c9ebb67ae9eb1a7019e91bf499e776f0b9e5526629cf67f749ce5ab489c97a6c79c6396449c6039df9be164199bd279789aef129d9ae9f8ad9a3f03e3996e9c80994b091b993afceb991e280d989f71279863c951985a99a298151d5f97f84881978e0cb096079a1594e5774094d0e08394b8c45394af5a1b942db1a99411de6d93fa86569340ddd3931c73159272e6bd925af3f391967f239102c47a90becbd790b5e6d290ad6f689080ad43907701ec906e4b1f9051caef903b7b488f93cd108f84cabb8f0915198effe56a8e84faa88e59489e8e48e5528e3358788e213d688e20f4178e1c7b9b8e00bd4c8de3358d8dda05de8d0d78ec8bd4aae58ad0ee558ac6922a8ab419778aaeb5ce8a5fd3788a3d5ad9899dcc1289706f878910c7d588e3b465887b652987c2f1e387985abc8739cf4e86f5d6ab86ae5dbf862a1683860f0018860436ec85d8901b85ac64f6855ea41e850436f784c599fb8407207b83ea849f83a81b5583284e8a82e36440827fae608279f6ad81fffb618154172181051f4080ee426380e576a880d07fac80aa49c080a17e05809f06838095d6d4808e00e7808d907b80637691801187567fdf3fb47fd592357fcd8eb37fc949e27fbc49d17f3efabc7f2868a17f1c6dbf7ecfa4ac7e8770dd7e72e92f7e6bf0507e53498f7e4f1b727e44f71f7dee44f47c5e85127b19658c7af21a2e7a96e00e7a9315797967f12b79445cda792e4c26792990d178e8b60a78e3648578abcb62785d0ae877c007ed77bca45c778ac2707746c9cd772c902a769901ac76692fc17664e2e4765509097622cca07620ea4175ded3fd75c4d72c75b1ee197580de89753440887500ab1774b2f006746ef763743a087e740fe81773a3e2f1738675e9737e701e73644bdd733899d37321ddcb72a0a91b72a062ad729b10aa72079e2271c3a57f71843d72713ced897096931e700d3cf36fe3be976f8a737d6ee75d676ea547236dad66576ca80c866bd31b646bb52b4d6b7132aa6b5b09e86ad828dd6ab20a826a94303a6920b3da68dcbb3768c67b7f688e96986880fca168568afe67d6e6a067c4788667aaea1266fd2f54663612a5662fbf45662b2aad65b1b4e66509dfb964c635726402721d63e9a4f3637e28446319ff5962a100576211be1d61cdc57a61a32e5d61884636612187845ffaf9f75f8815715f6691055efd86535eec97e95dfb835a5de80c655de726ed5d954c4d5d8bc6685cbbb5d55c9a44275c77bd325c20c3625c20ab575b562f975b47f5455af74b005915896a57c6d34c57c5b0af57aff66f573f51b3572e5a195729494656fa754256dcfc3056a0f3c0569770b55624012c553e305854ed191554e5936554bf5bea543a9815540fd6c453af0a9453946868536b11f153629a4f53549b3353506fc55314b88952e8f3b952d3662452d2a2455220c2bc51ed410d51ec9b29518e782e50c76181508368de5081f7154f9a3b8f4f79e37b4e7e58684df304fe4d5ab5b84d3cbc7d4ce480ac4c868b384c76a70b4c16dcf14c06310d4bf2043b4bbd8cf84bbc3fc54bae720b4b74a4124b702b964b64a7b24b60b2aa4b30ab6f4b1546224a4829f54a3ec8264978b1ec495cc4b648c9522e4891e6f1486f61b44852d2604827e2bd476c0765475b0df546e19d8c469da4e94681aa734658d88946554d5445d0897f45b5d6d544004c1e43ad03074383327743690a644288509a4280c8084276df594253bdd341bc4a6141ba91ea41b4dc684199dce9412dde474094b25e40529c1a3fdca9fe3f248f933ef654373ed9b9333ed2ade73e95c0903e33f13b3d587b4a3d02bc473cfa991c3cf7c6b13cd8b1923c9e50fb3bd4b9903b9241393b8c70063b4877633b0ea3563aef7d3f3ae545553aa14cb23a3d48e1397a8478396b8b7a393bdf4338d372293895bef137509dff371e347236e1870636d83f4a369af38635cbb7ba3591c0a135605745354dc7fe3545187035323a0234eb79b434e4d5dd34e1f3cf34d693803479b80333e9af3d33b96aef33b50e1a337723d133508354334b9e8e333e8777326dafe231f1b88631b6c2f730959b17301546812fe482cd2fde9aff2fc5707f2ef88d802ea9a5512e908a862dff1fbc2dc2da562d8bfa2c2d4801892c70c4e32be3e0412ba3b03e2b90c57c2b2284882b0502ee2a82e3292a70bea02a6ae5f02a561c7429a030202958a790293dbffe29027a67289e513e282850c427aed9ad2789158d2784b138277380f126eb854f26286d1a26104e3f25cc559c253ff05b24d6f79d24d08d0b24be043723d26d8a23b498dd22871ced222b8c8121d8ea2421c7d05021b9e0c42185168221411ddf20b9cd6420a1f0c4205154db1fdaaccc1f85e5ab1e8d9cb71e812ef41e7885a11e50b3b01dcf9ed81da351981d82676a1d5da3851d26b6e61d1e14dd1ccd96a31cb8b8381c28cb261b7c43651b1a68031a81b6e61a6eb7131a5663d91a3ba42f1a38a1221a0b81da1a07910519ad8c661909fd82189ba54018921f5b1857ac9d17f0972f17d4da921748e80617274f5d1686471d164e762c1648a5b31639668d1604ad1015f0535c15aca5e0159b6d3f156ff445155b4605141ac56813eb696b13b5c8a2135dc1ba12fefc0d12edf5dd12cf942412a848c6129d1ad1124e24121242f243123133fb122c48cb11a6f961112702ae10c1b8e110b0cda2107dc03e1070206a1052d82e1038b528100123220ffcf6e20fd151370f9de0870f8aee160f40f1080f2cf8a20f1a0f8f0efcf8650ec606460ec0de170e820da30e1b117c0e1109680dd718d90d9ff8950d1234cf0cedeb8a0c959f240b6fbf980aa9a95e0a980f5e0a6638b7096873dd08ecf2ec07edec06078eab7806f8c3b506f85d2e06b55958069f7bf50687248b065949210645428a06432c4f05fa73570592eee3056629df051d4cc3046cefaf044cea4904404a530428f70c03d67fe503246fde0314239a02f8186e02d02af70246bf0c0237d12701e8c99801dccae50144973500fc46b200d6e27200ad36ca0092e9cf
  | 8 => 0xfeacfbe9fe90270bf47b1417f471e468f3a55776eb9c1581e7ebf5abe6771e3edcfcc16edcb8c8cbd57f3bf1cba1be43bd38d24ab9ac9713b75f400bb2aebb7bb0d6a6b0aeeab0eaa7c5bcd1a72c90e8a26c981a9102c47a8739cf4e80ee42637622cca075c4d72c74b2f006746ef76372079e226bb52b4d6ad828dd6211be1d53af0a945394686850c761814b74a41246e19d8c43ad03073ed9b9333b8c70063ae5455526104e3f21851682189ba5401648a5b310c1b8e10f40f1080ec606460e1b117c00d6e272
  | 9 => 0x74b2f006
  | _ => 0
def PT_U : ℕ → ℕ
  | 4 => 0xbb2140049214008d3120074204
  | 5 => 0x2c210002e53400379251036f25100d62140371205002a224007d2140384231017d215017b22502982500409203006420504112250412225027f21002e832000fd10401f420402803010017250030521500a735103d921401c2214037210400ae21502de25100e931000cc205020b205027b1000264210032b32001ec215014123201c11000339204003a21000066400367204006621502ba10003e7301040420400a022502f130203353300278213012521403193010263231026122102c210403b1214002f2050213251004b21502c273001e71000361301002b225000610402d7214028531002c921400cc20401d4252000610001cb310035820102c2710026d21401b0251018e3400404205032921002e5215027020403ed22501af221030b2140265224015b20101f420303c3224029b205033c3010168205036a215003a214037210001ed214008a205022321400fd100021f214002621401c1104038e21503e4301041b3130190301012a3400134205015d2020236205040d20100e6210011e25300be30200892100252310002c20501ec3030115221010e214017330201e535001fd205018c301009b301031021501a621400c225100cf20500bb205042730102c261402bb205006721500c6212011e232017421402eb22403c023100ca21302e622502ba10400b6221020a2140409204006a25200ca251026c20502f721001c82250379213027b10400c2231012021400db231003920502d623200bf21400ef225034e25000e6214000321000e122502f1313041920501f42050412205014530101bd10000d621000ae2140113203021522500fd10300fb21500cf20203ec20501d220503d425101a6210010e213036c3020089214007a21401e621503f720500d4205037e21003992510062214035a201
  | 6 => 0x48100030a22101362060245206024f350029421301a6104035323102fd21502d726100c12210155203031a33002d32610135a05030e360000710001a010300eb330014b105015520600543300058750032c23202c926201fc30302c7261002710002f3205012d10302c322100143210341212001d20302f236002f03600301331022f205015120601b83030149216009f6500144210010a100016165402573600186102032b340033010402fa33000102400147206031f210032f104017561401fd2600045204001a20502cc205011f26002e3360009c205032822100042500187360034d2210143215012d10502ae221028222301de22101081030107103005d10302dd20602cc2600323104005a20501e333002c622102c2216014a6140202231000b36001a86240009360001f304029826102b923101fb26001112600350260021636000a43500347215034620500712040047103028d10000fe206034f205030b2320345205024e24002cf250029034000f8206010f10501ac3500042206010a105031521001081050107105005f2210057340007a2050097210010410501d4221033f3300122205011f225002c101007673002fc10401a810000de22102fb10400271020211205034d30300fa303028da210033a5002e710001c2206032c216012d654034920601356050294215027722101b734000cf10402e03600182221001e1030185750005da52010c2160187350001c1030054360027326200cb10400c710300bf610012d1000116625026b261000424000a4360000422102b9260022e10001332300071260004a226017920502fb100026426102d4105008836100f222600c225001086540107654008271302ab750025d26101623600175214029036000c7a13016162400cf1020150210025626102bf3410175a1400123400047650022b31300c7105021d221006526001d220302f322100eb221008d36000d621600452600243262009f104004762102ab100024f360027810002f62050212100018e22102a83500049204012722102ab10400733600247a14002233000c8206027c26001c5221007030300ca21501081020107102020610001f4210032f102010773001d610002ae35002a210400df260024f34001ae2500309221009a26000492050007b0201ffa2100b4206030061400cf6250216340009f105022a261022926200ca21002c2232004710000cfa0501e335000c7654031e26002af1000225a32030720503361000049206001e100014a615007610403006120076612007210400cb60501351000216350009c206023726001622210235260021921202c62050216262005435001d6605012a210013d3500300a1400df20402cd260005d104020d2310147221020a26100db36002732210203360015a2400135a0201b2221026221301b130200cb1030302a500199221012120601d1213020226102c12210062260008635001cb203007610002a4340007a2060047102029d225005220601fc26100431020349204019c260025d36001b9100011f20302bb2100104750000762402e4a1502e4103021c221005e105005d105005c105001a2060205240002c10301222400258104005810502083010328203021e35000271030209221032525100fe2050127240024d10402f323001ae240031831000f8205000c2600048105004710500342600026216023722101d7340004310501d826102f3204031b250002520601ff221031b230009f103005b206001e102017e351002422603123310300214001c10501432610072100010b2120072625014c3500311650002c105034d350002a10500431000153220002710501c526200071040215260032726102ada020325261028f21002ad103005e654005d65201bd26102ab10201bb26101b7261007334001a660502e9a01008272000f6210005865403427130116100027323001a92610225102031b260034c2100046100000426002c221501222600180350004865401a326102fe2050342b01032a3010043654007610302162210072103019f261001d206019b21300db22101a01000255225004520502f32600247214002c654018d26102ad6500015216007f210002765402a92600330103020b10402a9205016333101ab260034620301fb21200cf72401fd22100c22130237205023520500cf100021820601c6703014a10002b92500337260034f26001ff105016e260017126202942140278a1400471040328206027810200b136000d52600043103014b100032f62002163300054221034b2250347216006b20600df20503452060330105032f105032d10502292600300a15033136001eb1050211204002c10201e3340024436001e4104007e204011e36002282050222225005434000a236000a13600058a1402b8204001521000e036001fb205032310502b336002b136002fc10301ba32001412210221203032f100032b36001d6105001e104001c104003d210025ca50024d103000e221019120601ab2210311105021120600fc221015122101c610500a8360020920500cc26001bb360005c7500007102033662002e41050143263006130300486240330654032f65401402610300105013b330012120502fc1050214303007a22102fb10500f720302a836001a810401a610502d2221031110002b3340005220502b1340017c20502f530300f0360023aa500323654011e350013423102a5301006f100031922101a01050072724030b215012e26201f1340017f30100412250307204013623102452210201304009f100018d360002a7500135205012226100d322102ca216027920500a4340011b26102f620601eb60502d410002ae36002a436000d3240000760501860000023206018610401d2205032f103005d100002621500fa360007b206021c2060236221006222101b7350020335002db22102ad1020025205011426101ea301002422502fc654008d3500039203017922101c621402fb65402fe260017510502e4215015b31002a2103004e23202dc225033422101d923100923310129205032723201ab20503252320246321005861402c6260009120600cc204011821502af10501a720502ad10500ef34002ab10500581000296206016110402bf3610034221015835000cc205009b22100b030302a2105001d22102a3360010926002d462502fc1020285221005b2030229221009e20302fe24000db35001eea50027a221012321001e6221027e260013d2210304232001a204014b65001f334000f72050278104014323200d2221012da0101d6102010775002842060140360032d75001c6a14010f10002e410400c9231007262300c3261021722100c226100e426000c822102ab6540019360009f62000e92100000712034d36002cd23000b92630346204017c20402a265400ef360009236000821000135105013830202781050069210007e206007120301a6103032b330032fb32012d104010710001c7203024d10200c7750013620500a2262028422601a0102010b2310109221015936002672210151205011610503222600337221034d34002ad10401cf221010c232021e36002ab103009622100b823201e925102b82050325241025810501d420501d3215033c30302732050271215018610101bf22101081040107104030a36002d330300c6361030a3500036221024d10501dc20600f8203031b240023b303019a34002b82600047a42024710500842610083262016f36000fe22102792600043a3200cb621008b20600e42210225104030b24101ff62100cb10002ad10001b0225002320502403600232330026026001ff10000663030047b32019a30301f133101c9313010920300c7a1201e9261008e260004c10000c2260024d10002613030241361017c2060183303030726002586540063261020226001332600225105001ea42005d2520122230005a261004d313024d654027810300d5231016c34000cf10501eb1000279240005735001bf26002e8310004f26100cb10500f722102cf260020e21000c7104016f2210146260004b231024710002282600071205004422101a3260006d23202cf231020526000021000030b10001c10000d5250030b261024761401ff60501ec2310300100012536002ef3300222226020b105035320601eb1040116720018734001e41030173331022f26002ad64001a862301d6a020073350005126001a610002a722102061050161a41022565200e42050051212002226102a036002962050066360034210000c120601c526002ac3600209260005a260032b3500225100012d10201d6104010772002ec205001a21300142610155205001ca4201e410501e536002f421002ab74001c6104000c261027922100c8205020b654021e340028420301a0a12022f20402b335000c7a140086221014720502b1350035126101f4215035026101a810301a61020225103007273002cd22101e336000b420500b6226012920401f7221026822100d030301c610000ce22101a0104007610500b322502ec2060168221031920301ae2600072105003620601d4206005a23101d321602be35003452210118214007e205034920501b736001d220600df22101e465402cc2040018330009a250034120600be22101a8105027d22101861030273240005e104005d102035322100cfa04015836002913300023204034f2210058104020334000573600346206010b26001b022602a4350008e2050121204018e260018c260011422501a7260030c35000f7204008d34001272500048104017920601272300344225008522502e4100004310400ea34001ad226016110000cb10200f1232002223100512050129260018610501851050175a15018610001eb102002c1040262260017510003443600095213018b221002710400da3400170260029b330030e34002d010002bf35102f536002c221400f43500342b02030b263005873001c661401a86540178210002522102e461501ef310017621201e9232006d216012726001d610302b4302017e36100da303001e1050273260001c10200487100256303005b2050018231013d36001c6a1502f2262009a240031521502ed22102ec20400863600161105009f1020107740004f22500f72600007105005821402e3340007936000c71000186654018826002e0261
  | 7 => 0x1b6040026b400011705002ee500017e240022b500017f230028a41000d100003010500246210015626000970500256140012102002d1000001f52000d6240003e200027262000cb6000071030014626001110500101020027a5200136650003e3000046100021b40002ef2400122060018102000ef010015605000f1040017e210017102002d340002f105002e104001f6600017e10002d105002ee30002ef530010650002c60600106300011100000e1030022b3000111020012626001010600317050001e52000e405000fb4100116250017f500014104002c106000f106000d10400131020001400001260500302050017e50002b1060022a41000e50200146060024630003010000091000022b400018704002f70400174010010660002a105000e1050024605001b221000e4030025b50000da040001101000b221000ca610012a060022b310003a500004b610001e02000d1060001f210028a50001a6050016e40001162600106650006f54000d7050025b3000091050028360000c106001675000096030021b2000242620001e230017404000f665001750400164000022a500020b500024a420018100001aa60001a604000cb400018605000b1060021b60001520500136250001f130006e30000e6540007b50001d100002ef01001a705000a1020015a050017e430009102000ee24000ef23002710200267600001f54000d6600001f510030604002d730001160600096250004a610010104000d6650013b40001a7040020b40000f702000f103000c6650028a30001f6040016e20001a6030019221001210000263500003e100010221001ab6000261000017e300006f500010a4000261050006e200025a31000e102000b6650026a50002d1020022a31001fa21000a605001ea410004b30001fa05000d605000a62100147250009626000d1020001e5000071050031a610004614002c1030004a50001f260000d60300081060009a2100226020001e13001b606002b103002ef2300127250004a30002c6210017501001aa210025105002f1000003f40002f7050007106000b100000ef400024221002ef54000fa51000910400064050017f400028a6000241020016e500022a60002fa6000174000023105000b6050028b5000156030016f40000ef200019a600004104000d6250007b400027b50002d6250031b40000e4040031703000e50400061050017503002210500086650001103002f604000c6250030621001750500165050027b40000a60300014050013a40001d70300102400017e530020106000f70100287100007662001f221000d6040000f050000e02000ee430004106002d750000d621000150200021060010a60000f604001462400011050024a6000014030017f240006f010028b410021a500017e14002da310028a31002ee23000f70300066540012603002c604000da600006e340006f400022b410017e54002610300242300028a6100071040012621000d7140028b40000a60600046020016f300000f40001e10000046650031b60000f7050001f03002410000087030027a6200026650001654000b7050004b60003110600301060020b60002f104002e1030001e240001f23002d104002e405001f205000c100002ca03002da50002db500000e05000e4000030260001eb600006f200026a52001eb400017402001c1050024a050003f30002e4000021b30002410300096210025a50002c603002c105002f106002e105002e403002db40002f360002d10600106400023102001a6210000f300001e210001102000fa21002b10500316610025a6000306650006f30002a10400127060013a50000e503002bb3000311000010a42002d360000e5050017f43001b1020009724002c102002bb40002ef300025b60000ee53001f603000fb6100257100010a300021a600010b320012221002ef400013b60002b102001b706000fa61002a1060017f100006404000f605001a1050006504002f665002e654002b625000ca50000ba600028b6000014010006e400016f50002d665001b6210004a6000277030024a620014605000ef24000b6210004615000d20300047140026360002561500156040010a5000156060011703002c2210022a510008b60000ee540013b300027b60002da620003f100014703002c626002560200291060028106000a604000f601000fb60000140400286100017f1400015040028b310017f20000f6020018105001e703002da4000170000017104002f102002b6260003f500025a300000e30002d103002d7400030a05000d7040004a40002a6650017f5300151060009605002db3000152210027106002c60500261020001e430027b42001a1000008b5000147050017e510014106002c1040017e200001f01001310500296600028661001b60500096040019100000c3400010a21000e402002b104000ee40002a10300261060020703002f605000fa4100117040006e010024725001b6030000500001fa600017f5200121060027662000ee5000251040000e40000d205000a221001ba050021a30000ef430007b30001260600241050024640002e404000ef50002e5040006e500021a40001f10000231040008a410018a6000251060026665001a1020014b40000c360002bb600004702001310000015010006400000ba21002ee43002d330000da2100065050024106002db320017e520017f3000111060026a600026b300010105000fb510010b500022a610024b32000b60300231060022b0100306050017500000f105000da0300186210012205000ee01001ba210025610002210600257150018103001b205000150300201000024660000cb5000242050006f340017101001a22100034000026104000e1040006e24000ee20000150500201020025665000ef530021710002ef200001e53000f603000fb01002c7250017f21000d105002876000116050006e540024662001a660000b6040017e230023665000c1050001e03002c1000025a61001f1060003e40001e106002ee4000131030001f240001e140019a210013a6000186040001f020017f130022665000b105001b100002b623002ee20001d10200251030012a05002bb500001e540000f020017f540028b61002062600143400017f510009106001a703001a26000241040014706000ef52000d221000c7400023103003060300196210026b500001f04002870200001000016f0100071000019605001c104001e7050024a400030a60000c703001f6610022a40002b7240030a21001e6610021a20002d624002e5030014740000da05002e5050019604001ba06002fb600025a40001f605002ee530000400002da6000047100028a400016e30000fa60002d3500018723001c1060022b510003f200025b40000ee5200014020010103000a100002db600018a21002c624001860300307050022b60000f10200047150022a30002ee24000c7600017e1300081050026750001a10400151000012a210024a2100271000031261002ee540021b50001b1060018b600017e400007102001d7060001f430007a600026b600012604000922100257020003e50002ee01002c2030025b310013624001b206001c66500306600007b600012705002ca21001a10600196030022a01000ee23000fb2100081000001e040006f2400076250018104002ef50001710300242400006104000db620013b5000096060030221002da30002f7030017405001010000164050022b610008b400025714001f62100196600024a3000192600011706001b6620010b60000d204001025000152060018705000ef540010230001db500015a210025b61002161000175020019106000410500106210018106002c723000fa010015a060001f5000141050001f140017105000fb310001e0100161050017403001310400021050017100002f76000011040008a50001a665001822100151020001f530015621000db60000ca51002b10000097060027a600010260002ef430024260002d7600024b60000ee3000116150004b4000141020012105000ba5100131060001e510028b300014100000fa310016f2000227020004b500028602000f7040016e010019661000d2600018665001db40000ef30000aa210017654001a1030028261
  | 8 => 0xe240000f230000e2100001020000e100000f500000e500000401000040400005040000e430000e3000005010000f400000400000050300005050000e530000f240000e140000e5400004020000f430000f100000f140000f20000000000001040000f530000e510000e200000f520000e520000f30000050000001010000f210000e230000f130000f540000f510000e130000e400000103000040500005020000105000040300001000000654
  | _ => 0
def Z_U (s : ℕ) := bar 52 (Sgen 52 9 xs_U PT_U) NN_U (idxGen NN_U HT_U) id pool_U s
theorem z_U_0 : span (Z_U 0) 0 0 = true := rfl
theorem z_U_1 : span (Z_U 1) 0 0 = true := rfl
theorem z_U_2 : span (Z_U 2) 0 0 = true := rfl
theorem z_U_3 : span (Z_U 3) 0 0 = true := rfl
theorem h_U_4_0 : span (Z_U 4) 4 0 = true := by decide +kernel
theorem z_U_4 : span (Z_U 4) 4 0 = true := h_U_4_0
theorem h_U_5_0 : span (Z_U 5) 12 0 = true := by decide +kernel
theorem h_U_5_12 : span (Z_U 5) 12 12 = true := by decide +kernel
theorem h_U_5_24 : span (Z_U 5) 12 24 = true := by decide +kernel
theorem h_U_5_36 : span (Z_U 5) 12 36 = true := by decide +kernel
theorem h_U_5_48 : span (Z_U 5) 12 48 = true := by decide +kernel
theorem h_U_5_60 : span (Z_U 5) 12 60 = true := by decide +kernel
theorem h_U_5_72 : span (Z_U 5) 12 72 = true := by decide +kernel
theorem h_U_5_84 : span (Z_U 5) 12 84 = true := by decide +kernel
theorem h_U_5_96 : span (Z_U 5) 12 96 = true := by decide +kernel
theorem h_U_5_108 : span (Z_U 5) 12 108 = true := by decide +kernel
theorem h_U_5_120 : span (Z_U 5) 12 120 = true := by decide +kernel
theorem h_U_5_132 : span (Z_U 5) 12 132 = true := by decide +kernel
theorem h_U_5_144 : span (Z_U 5) 12 144 = true := by decide +kernel
theorem h_U_5_156 : span (Z_U 5) 12 156 = true := by decide +kernel
theorem h_U_5_168 : span (Z_U 5) 12 168 = true := by decide +kernel
theorem h_U_5_180 : span (Z_U 5) 9 180 = true := by decide +kernel
theorem z_U_5 : span (Z_U 5) 189 0 = true := (@span_join (Z_U 5) 96 0 93 (@span_join (Z_U 5) 48 0 48 (@span_join (Z_U 5) 24 0 24 (@span_join (Z_U 5) 12 0 12 h_U_5_0 h_U_5_12) (@span_join (Z_U 5) 12 24 12 h_U_5_24 h_U_5_36)) (@span_join (Z_U 5) 24 48 24 (@span_join (Z_U 5) 12 48 12 h_U_5_48 h_U_5_60) (@span_join (Z_U 5) 12 72 12 h_U_5_72 h_U_5_84))) (@span_join (Z_U 5) 48 96 45 (@span_join (Z_U 5) 24 96 24 (@span_join (Z_U 5) 12 96 12 h_U_5_96 h_U_5_108) (@span_join (Z_U 5) 12 120 12 h_U_5_120 h_U_5_132)) (@span_join (Z_U 5) 24 144 21 (@span_join (Z_U 5) 12 144 12 h_U_5_144 h_U_5_156) (@span_join (Z_U 5) 12 168 9 h_U_5_168 h_U_5_180))))
theorem h_U_6_0 : span (Z_U 6) 12 0 = true := by decide +kernel
theorem h_U_6_12 : span (Z_U 6) 12 12 = true := by decide +kernel
theorem h_U_6_24 : span (Z_U 6) 12 24 = true := by decide +kernel
theorem h_U_6_36 : span (Z_U 6) 12 36 = true := by decide +kernel
theorem h_U_6_48 : span (Z_U 6) 12 48 = true := by decide +kernel
theorem h_U_6_60 : span (Z_U 6) 12 60 = true := by decide +kernel
theorem h_U_6_72 : span (Z_U 6) 12 72 = true := by decide +kernel
theorem h_U_6_84 : span (Z_U 6) 12 84 = true := by decide +kernel
theorem h_U_6_96 : span (Z_U 6) 12 96 = true := by decide +kernel
theorem h_U_6_108 : span (Z_U 6) 12 108 = true := by decide +kernel
theorem h_U_6_120 : span (Z_U 6) 12 120 = true := by decide +kernel
theorem h_U_6_132 : span (Z_U 6) 12 132 = true := by decide +kernel
theorem h_U_6_144 : span (Z_U 6) 12 144 = true := by decide +kernel
theorem h_U_6_156 : span (Z_U 6) 12 156 = true := by decide +kernel
theorem h_U_6_168 : span (Z_U 6) 12 168 = true := by decide +kernel
theorem h_U_6_180 : span (Z_U 6) 12 180 = true := by decide +kernel
theorem h_U_6_192 : span (Z_U 6) 12 192 = true := by decide +kernel
theorem h_U_6_204 : span (Z_U 6) 12 204 = true := by decide +kernel
theorem h_U_6_216 : span (Z_U 6) 12 216 = true := by decide +kernel
theorem h_U_6_228 : span (Z_U 6) 12 228 = true := by decide +kernel
theorem h_U_6_240 : span (Z_U 6) 12 240 = true := by decide +kernel
theorem h_U_6_252 : span (Z_U 6) 12 252 = true := by decide +kernel
theorem h_U_6_264 : span (Z_U 6) 12 264 = true := by decide +kernel
theorem h_U_6_276 : span (Z_U 6) 12 276 = true := by decide +kernel
theorem h_U_6_288 : span (Z_U 6) 12 288 = true := by decide +kernel
theorem h_U_6_300 : span (Z_U 6) 12 300 = true := by decide +kernel
theorem h_U_6_312 : span (Z_U 6) 12 312 = true := by decide +kernel
theorem h_U_6_324 : span (Z_U 6) 12 324 = true := by decide +kernel
theorem h_U_6_336 : span (Z_U 6) 12 336 = true := by decide +kernel
theorem h_U_6_348 : span (Z_U 6) 12 348 = true := by decide +kernel
theorem h_U_6_360 : span (Z_U 6) 12 360 = true := by decide +kernel
theorem h_U_6_372 : span (Z_U 6) 12 372 = true := by decide +kernel
theorem h_U_6_384 : span (Z_U 6) 12 384 = true := by decide +kernel
theorem h_U_6_396 : span (Z_U 6) 12 396 = true := by decide +kernel
theorem h_U_6_408 : span (Z_U 6) 12 408 = true := by decide +kernel
theorem h_U_6_420 : span (Z_U 6) 12 420 = true := by decide +kernel
theorem h_U_6_432 : span (Z_U 6) 12 432 = true := by decide +kernel
theorem h_U_6_444 : span (Z_U 6) 12 444 = true := by decide +kernel
theorem h_U_6_456 : span (Z_U 6) 12 456 = true := by decide +kernel
theorem h_U_6_468 : span (Z_U 6) 12 468 = true := by decide +kernel
theorem h_U_6_480 : span (Z_U 6) 12 480 = true := by decide +kernel
theorem h_U_6_492 : span (Z_U 6) 12 492 = true := by decide +kernel
theorem h_U_6_504 : span (Z_U 6) 12 504 = true := by decide +kernel
theorem h_U_6_516 : span (Z_U 6) 12 516 = true := by decide +kernel
theorem h_U_6_528 : span (Z_U 6) 12 528 = true := by decide +kernel
theorem h_U_6_540 : span (Z_U 6) 12 540 = true := by decide +kernel
theorem h_U_6_552 : span (Z_U 6) 12 552 = true := by decide +kernel
theorem h_U_6_564 : span (Z_U 6) 12 564 = true := by decide +kernel
theorem h_U_6_576 : span (Z_U 6) 12 576 = true := by decide +kernel
theorem h_U_6_588 : span (Z_U 6) 12 588 = true := by decide +kernel
theorem h_U_6_600 : span (Z_U 6) 12 600 = true := by decide +kernel
theorem h_U_6_612 : span (Z_U 6) 12 612 = true := by decide +kernel
theorem h_U_6_624 : span (Z_U 6) 12 624 = true := by decide +kernel
theorem h_U_6_636 : span (Z_U 6) 12 636 = true := by decide +kernel
theorem h_U_6_648 : span (Z_U 6) 12 648 = true := by decide +kernel
theorem h_U_6_660 : span (Z_U 6) 12 660 = true := by decide +kernel
theorem h_U_6_672 : span (Z_U 6) 12 672 = true := by decide +kernel
theorem h_U_6_684 : span (Z_U 6) 12 684 = true := by decide +kernel
theorem h_U_6_696 : span (Z_U 6) 12 696 = true := by decide +kernel
theorem h_U_6_708 : span (Z_U 6) 12 708 = true := by decide +kernel
theorem h_U_6_720 : span (Z_U 6) 12 720 = true := by decide +kernel
theorem h_U_6_732 : span (Z_U 6) 12 732 = true := by decide +kernel
theorem h_U_6_744 : span (Z_U 6) 12 744 = true := by decide +kernel
theorem h_U_6_756 : span (Z_U 6) 12 756 = true := by decide +kernel
theorem h_U_6_768 : span (Z_U 6) 12 768 = true := by decide +kernel
theorem h_U_6_780 : span (Z_U 6) 12 780 = true := by decide +kernel
theorem h_U_6_792 : span (Z_U 6) 12 792 = true := by decide +kernel
theorem h_U_6_804 : span (Z_U 6) 12 804 = true := by decide +kernel
theorem h_U_6_816 : span (Z_U 6) 12 816 = true := by decide +kernel
theorem h_U_6_828 : span (Z_U 6) 12 828 = true := by decide +kernel
theorem h_U_6_840 : span (Z_U 6) 12 840 = true := by decide +kernel
theorem h_U_6_852 : span (Z_U 6) 12 852 = true := by decide +kernel
theorem h_U_6_864 : span (Z_U 6) 12 864 = true := by decide +kernel
theorem h_U_6_876 : span (Z_U 6) 12 876 = true := by decide +kernel
theorem h_U_6_888 : span (Z_U 6) 12 888 = true := by decide +kernel
theorem h_U_6_900 : span (Z_U 6) 12 900 = true := by decide +kernel
theorem h_U_6_912 : span (Z_U 6) 12 912 = true := by decide +kernel
theorem h_U_6_924 : span (Z_U 6) 12 924 = true := by decide +kernel
theorem h_U_6_936 : span (Z_U 6) 12 936 = true := by decide +kernel
theorem h_U_6_948 : span (Z_U 6) 12 948 = true := by decide +kernel
theorem h_U_6_960 : span (Z_U 6) 12 960 = true := by decide +kernel
theorem h_U_6_972 : span (Z_U 6) 12 972 = true := by decide +kernel
theorem h_U_6_984 : span (Z_U 6) 12 984 = true := by decide +kernel
theorem h_U_6_996 : span (Z_U 6) 12 996 = true := by decide +kernel
theorem h_U_6_1008 : span (Z_U 6) 12 1008 = true := by decide +kernel
theorem h_U_6_1020 : span (Z_U 6) 12 1020 = true := by decide +kernel
theorem h_U_6_1032 : span (Z_U 6) 12 1032 = true := by decide +kernel
theorem h_U_6_1044 : span (Z_U 6) 12 1044 = true := by decide +kernel
theorem h_U_6_1056 : span (Z_U 6) 9 1056 = true := by decide +kernel
theorem z_U_6 : span (Z_U 6) 1065 0 = true := (@span_join (Z_U 6) 528 0 537 (@span_join (Z_U 6) 264 0 264 (@span_join (Z_U 6) 132 0 132 (@span_join (Z_U 6) 60 0 72 (@span_join (Z_U 6) 24 0 36 (@span_join (Z_U 6) 12 0 12 h_U_6_0 h_U_6_12) (@span_join (Z_U 6) 12 24 24 h_U_6_24 (@span_join (Z_U 6) 12 36 12 h_U_6_36 h_U_6_48))) (@span_join (Z_U 6) 36 60 36 (@span_join (Z_U 6) 12 60 24 h_U_6_60 (@span_join (Z_U 6) 12 72 12 h_U_6_72 h_U_6_84)) (@span_join (Z_U 6) 12 96 24 h_U_6_96 (@span_join (Z_U 6) 12 108 12 h_U_6_108 h_U_6_120)))) (@span_join (Z_U 6) 60 132 72 (@span_join (Z_U 6) 24 132 36 (@span_join (Z_U 6) 12 132 12 h_U_6_132 h_U_6_144) (@span_join (Z_U 6) 12 156 24 h_U_6_156 (@span_join (Z_U 6) 12 168 12 h_U_6_168 h_U_6_180))) (@span_join (Z_U 6) 36 192 36 (@span_join (Z_U 6) 12 192 24 h_U_6_192 (@span_join (Z_U 6) 12 204 12 h_U_6_204 h_U_6_216)) (@span_join (Z_U 6) 12 228 24 h_U_6_228 (@span_join (Z_U 6) 12 240 12 h_U_6_240 h_U_6_252))))) (@span_join (Z_U 6) 132 264 132 (@span_join (Z_U 6) 60 264 72 (@span_join (Z_U 6) 24 264 36 (@span_join (Z_U 6) 12 264 12 h_U_6_264 h_U_6_276) (@span_join (Z_U 6) 12 288 24 h_U_6_288 (@span_join (Z_U 6) 12 300 12 h_U_6_300 h_U_6_312))) (@span_join (Z_U 6) 36 324 36 (@span_join (Z_U 6) 12 324 24 h_U_6_324 (@span_join (Z_U 6) 12 336 12 h_U_6_336 h_U_6_348)) (@span_join (Z_U 6) 12 360 24 h_U_6_360 (@span_join (Z_U 6) 12 372 12 h_U_6_372 h_U_6_384)))) (@span_join (Z_U 6) 60 396 72 (@span_join (Z_U 6) 24 396 36 (@span_join (Z_U 6) 12 396 12 h_U_6_396 h_U_6_408) (@span_join (Z_U 6) 12 420 24 h_U_6_420 (@span_join (Z_U 6) 12 432 12 h_U_6_432 h_U_6_444))) (@span_join (Z_U 6) 36 456 36 (@span_join (Z_U 6) 12 456 24 h_U_6_456 (@span_join (Z_U 6) 12 468 12 h_U_6_468 h_U_6_480)) (@span_join (Z_U 6) 12 492 24 h_U_6_492 (@span_join (Z_U 6) 12 504 12 h_U_6_504 h_U_6_516)))))) (@span_join (Z_U 6) 264 528 273 (@span_join (Z_U 6) 132 528 132 (@span_join (Z_U 6) 60 528 72 (@span_join (Z_U 6) 24 528 36 (@span_join (Z_U 6) 12 528 12 h_U_6_528 h_U_6_540) (@span_join (Z_U 6) 12 552 24 h_U_6_552 (@span_join (Z_U 6) 12 564 12 h_U_6_564 h_U_6_576))) (@span_join (Z_U 6) 36 588 36 (@span_join (Z_U 6) 12 588 24 h_U_6_588 (@span_join (Z_U 6) 12 600 12 h_U_6_600 h_U_6_612)) (@span_join (Z_U 6) 12 624 24 h_U_6_624 (@span_join (Z_U 6) 12 636 12 h_U_6_636 h_U_6_648)))) (@span_join (Z_U 6) 60 660 72 (@span_join (Z_U 6) 24 660 36 (@span_join (Z_U 6) 12 660 12 h_U_6_660 h_U_6_672) (@span_join (Z_U 6) 12 684 24 h_U_6_684 (@span_join (Z_U 6) 12 696 12 h_U_6_696 h_U_6_708))) (@span_join (Z_U 6) 36 720 36 (@span_join (Z_U 6) 12 720 24 h_U_6_720 (@span_join (Z_U 6) 12 732 12 h_U_6_732 h_U_6_744)) (@span_join (Z_U 6) 12 756 24 h_U_6_756 (@span_join (Z_U 6) 12 768 12 h_U_6_768 h_U_6_780))))) (@span_join (Z_U 6) 132 792 141 (@span_join (Z_U 6) 60 792 72 (@span_join (Z_U 6) 24 792 36 (@span_join (Z_U 6) 12 792 12 h_U_6_792 h_U_6_804) (@span_join (Z_U 6) 12 816 24 h_U_6_816 (@span_join (Z_U 6) 12 828 12 h_U_6_828 h_U_6_840))) (@span_join (Z_U 6) 36 852 36 (@span_join (Z_U 6) 12 852 24 h_U_6_852 (@span_join (Z_U 6) 12 864 12 h_U_6_864 h_U_6_876)) (@span_join (Z_U 6) 12 888 24 h_U_6_888 (@span_join (Z_U 6) 12 900 12 h_U_6_900 h_U_6_912)))) (@span_join (Z_U 6) 72 924 69 (@span_join (Z_U 6) 36 924 36 (@span_join (Z_U 6) 12 924 24 h_U_6_924 (@span_join (Z_U 6) 12 936 12 h_U_6_936 h_U_6_948)) (@span_join (Z_U 6) 12 960 24 h_U_6_960 (@span_join (Z_U 6) 12 972 12 h_U_6_972 h_U_6_984))) (@span_join (Z_U 6) 36 996 33 (@span_join (Z_U 6) 12 996 24 h_U_6_996 (@span_join (Z_U 6) 12 1008 12 h_U_6_1008 h_U_6_1020)) (@span_join (Z_U 6) 12 1032 21 h_U_6_1032 (@span_join (Z_U 6) 12 1044 9 h_U_6_1044 h_U_6_1056)))))))
theorem h_U_7_0 : span (Z_U 7) 12 0 = true := by decide +kernel
theorem h_U_7_12 : span (Z_U 7) 12 12 = true := by decide +kernel
theorem h_U_7_24 : span (Z_U 7) 12 24 = true := by decide +kernel
theorem h_U_7_36 : span (Z_U 7) 12 36 = true := by decide +kernel
theorem h_U_7_48 : span (Z_U 7) 12 48 = true := by decide +kernel
theorem h_U_7_60 : span (Z_U 7) 12 60 = true := by decide +kernel
theorem h_U_7_72 : span (Z_U 7) 12 72 = true := by decide +kernel
theorem h_U_7_84 : span (Z_U 7) 12 84 = true := by decide +kernel
theorem h_U_7_96 : span (Z_U 7) 12 96 = true := by decide +kernel
theorem h_U_7_108 : span (Z_U 7) 12 108 = true := by decide +kernel
theorem h_U_7_120 : span (Z_U 7) 12 120 = true := by decide +kernel
theorem h_U_7_132 : span (Z_U 7) 12 132 = true := by decide +kernel
theorem h_U_7_144 : span (Z_U 7) 12 144 = true := by decide +kernel
theorem h_U_7_156 : span (Z_U 7) 12 156 = true := by decide +kernel
theorem h_U_7_168 : span (Z_U 7) 12 168 = true := by decide +kernel
theorem h_U_7_180 : span (Z_U 7) 12 180 = true := by decide +kernel
theorem h_U_7_192 : span (Z_U 7) 12 192 = true := by decide +kernel
theorem h_U_7_204 : span (Z_U 7) 12 204 = true := by decide +kernel
theorem h_U_7_216 : span (Z_U 7) 12 216 = true := by decide +kernel
theorem h_U_7_228 : span (Z_U 7) 12 228 = true := by decide +kernel
theorem h_U_7_240 : span (Z_U 7) 12 240 = true := by decide +kernel
theorem h_U_7_252 : span (Z_U 7) 12 252 = true := by decide +kernel
theorem h_U_7_264 : span (Z_U 7) 12 264 = true := by decide +kernel
theorem h_U_7_276 : span (Z_U 7) 12 276 = true := by decide +kernel
theorem h_U_7_288 : span (Z_U 7) 12 288 = true := by decide +kernel
theorem h_U_7_300 : span (Z_U 7) 12 300 = true := by decide +kernel
theorem h_U_7_312 : span (Z_U 7) 12 312 = true := by decide +kernel
theorem h_U_7_324 : span (Z_U 7) 12 324 = true := by decide +kernel
theorem h_U_7_336 : span (Z_U 7) 12 336 = true := by decide +kernel
theorem h_U_7_348 : span (Z_U 7) 12 348 = true := by decide +kernel
theorem h_U_7_360 : span (Z_U 7) 12 360 = true := by decide +kernel
theorem h_U_7_372 : span (Z_U 7) 12 372 = true := by decide +kernel
theorem h_U_7_384 : span (Z_U 7) 12 384 = true := by decide +kernel
theorem h_U_7_396 : span (Z_U 7) 12 396 = true := by decide +kernel
theorem h_U_7_408 : span (Z_U 7) 12 408 = true := by decide +kernel
theorem h_U_7_420 : span (Z_U 7) 12 420 = true := by decide +kernel
theorem h_U_7_432 : span (Z_U 7) 12 432 = true := by decide +kernel
theorem h_U_7_444 : span (Z_U 7) 12 444 = true := by decide +kernel
theorem h_U_7_456 : span (Z_U 7) 12 456 = true := by decide +kernel
theorem h_U_7_468 : span (Z_U 7) 12 468 = true := by decide +kernel
theorem h_U_7_480 : span (Z_U 7) 12 480 = true := by decide +kernel
theorem h_U_7_492 : span (Z_U 7) 12 492 = true := by decide +kernel
theorem h_U_7_504 : span (Z_U 7) 12 504 = true := by decide +kernel
theorem h_U_7_516 : span (Z_U 7) 12 516 = true := by decide +kernel
theorem h_U_7_528 : span (Z_U 7) 12 528 = true := by decide +kernel
theorem h_U_7_540 : span (Z_U 7) 12 540 = true := by decide +kernel
theorem h_U_7_552 : span (Z_U 7) 12 552 = true := by decide +kernel
theorem h_U_7_564 : span (Z_U 7) 12 564 = true := by decide +kernel
theorem h_U_7_576 : span (Z_U 7) 12 576 = true := by decide +kernel
theorem h_U_7_588 : span (Z_U 7) 12 588 = true := by decide +kernel
theorem h_U_7_600 : span (Z_U 7) 12 600 = true := by decide +kernel
theorem h_U_7_612 : span (Z_U 7) 12 612 = true := by decide +kernel
theorem h_U_7_624 : span (Z_U 7) 12 624 = true := by decide +kernel
theorem h_U_7_636 : span (Z_U 7) 12 636 = true := by decide +kernel
theorem h_U_7_648 : span (Z_U 7) 12 648 = true := by decide +kernel
theorem h_U_7_660 : span (Z_U 7) 12 660 = true := by decide +kernel
theorem h_U_7_672 : span (Z_U 7) 12 672 = true := by decide +kernel
theorem h_U_7_684 : span (Z_U 7) 12 684 = true := by decide +kernel
theorem h_U_7_696 : span (Z_U 7) 12 696 = true := by decide +kernel
theorem h_U_7_708 : span (Z_U 7) 12 708 = true := by decide +kernel
theorem h_U_7_720 : span (Z_U 7) 12 720 = true := by decide +kernel
theorem h_U_7_732 : span (Z_U 7) 12 732 = true := by decide +kernel
theorem h_U_7_744 : span (Z_U 7) 12 744 = true := by decide +kernel
theorem h_U_7_756 : span (Z_U 7) 12 756 = true := by decide +kernel
theorem h_U_7_768 : span (Z_U 7) 12 768 = true := by decide +kernel
theorem h_U_7_780 : span (Z_U 7) 12 780 = true := by decide +kernel
theorem h_U_7_792 : span (Z_U 7) 12 792 = true := by decide +kernel
theorem h_U_7_804 : span (Z_U 7) 12 804 = true := by decide +kernel
theorem h_U_7_816 : span (Z_U 7) 12 816 = true := by decide +kernel
theorem h_U_7_828 : span (Z_U 7) 12 828 = true := by decide +kernel
theorem h_U_7_840 : span (Z_U 7) 12 840 = true := by decide +kernel
theorem h_U_7_852 : span (Z_U 7) 2 852 = true := by decide +kernel
theorem z_U_7 : span (Z_U 7) 854 0 = true := (@span_join (Z_U 7) 432 0 422 (@span_join (Z_U 7) 216 0 216 (@span_join (Z_U 7) 108 0 108 (@span_join (Z_U 7) 48 0 60 (@span_join (Z_U 7) 24 0 24 (@span_join (Z_U 7) 12 0 12 h_U_7_0 h_U_7_12) (@span_join (Z_U 7) 12 24 12 h_U_7_24 h_U_7_36)) (@span_join (Z_U 7) 24 48 36 (@span_join (Z_U 7) 12 48 12 h_U_7_48 h_U_7_60) (@span_join (Z_U 7) 12 72 24 h_U_7_72 (@span_join (Z_U 7) 12 84 12 h_U_7_84 h_U_7_96)))) (@span_join (Z_U 7) 48 108 60 (@span_join (Z_U 7) 24 108 24 (@span_join (Z_U 7) 12 108 12 h_U_7_108 h_U_7_120) (@span_join (Z_U 7) 12 132 12 h_U_7_132 h_U_7_144)) (@span_join (Z_U 7) 24 156 36 (@span_join (Z_U 7) 12 156 12 h_U_7_156 h_U_7_168) (@span_join (Z_U 7) 12 180 24 h_U_7_180 (@span_join (Z_U 7) 12 192 12 h_U_7_192 h_U_7_204))))) (@span_join (Z_U 7) 108 216 108 (@span_join (Z_U 7) 48 216 60 (@span_join (Z_U 7) 24 216 24 (@span_join (Z_U 7) 12 216 12 h_U_7_216 h_U_7_228) (@span_join (Z_U 7) 12 240 12 h_U_7_240 h_U_7_252)) (@span_join (Z_U 7) 24 264 36 (@span_join (Z_U 7) 12 264 12 h_U_7_264 h_U_7_276) (@span_join (Z_U 7) 12 288 24 h_U_7_288 (@span_join (Z_U 7) 12 300 12 h_U_7_300 h_U_7_312)))) (@span_join (Z_U 7) 48 324 60 (@span_join (Z_U 7) 24 324 24 (@span_join (Z_U 7) 12 324 12 h_U_7_324 h_U_7_336) (@span_join (Z_U 7) 12 348 12 h_U_7_348 h_U_7_360)) (@span_join (Z_U 7) 24 372 36 (@span_join (Z_U 7) 12 372 12 h_U_7_372 h_U_7_384) (@span_join (Z_U 7) 12 396 24 h_U_7_396 (@span_join (Z_U 7) 12 408 12 h_U_7_408 h_U_7_420)))))) (@span_join (Z_U 7) 216 432 206 (@span_join (Z_U 7) 108 432 108 (@span_join (Z_U 7) 48 432 60 (@span_join (Z_U 7) 24 432 24 (@span_join (Z_U 7) 12 432 12 h_U_7_432 h_U_7_444) (@span_join (Z_U 7) 12 456 12 h_U_7_456 h_U_7_468)) (@span_join (Z_U 7) 24 480 36 (@span_join (Z_U 7) 12 480 12 h_U_7_480 h_U_7_492) (@span_join (Z_U 7) 12 504 24 h_U_7_504 (@span_join (Z_U 7) 12 516 12 h_U_7_516 h_U_7_528)))) (@span_join (Z_U 7) 48 540 60 (@span_join (Z_U 7) 24 540 24 (@span_join (Z_U 7) 12 540 12 h_U_7_540 h_U_7_552) (@span_join (Z_U 7) 12 564 12 h_U_7_564 h_U_7_576)) (@span_join (Z_U 7) 24 588 36 (@span_join (Z_U 7) 12 588 12 h_U_7_588 h_U_7_600) (@span_join (Z_U 7) 12 612 24 h_U_7_612 (@span_join (Z_U 7) 12 624 12 h_U_7_624 h_U_7_636))))) (@span_join (Z_U 7) 108 648 98 (@span_join (Z_U 7) 48 648 60 (@span_join (Z_U 7) 24 648 24 (@span_join (Z_U 7) 12 648 12 h_U_7_648 h_U_7_660) (@span_join (Z_U 7) 12 672 12 h_U_7_672 h_U_7_684)) (@span_join (Z_U 7) 24 696 36 (@span_join (Z_U 7) 12 696 12 h_U_7_696 h_U_7_708) (@span_join (Z_U 7) 12 720 24 h_U_7_720 (@span_join (Z_U 7) 12 732 12 h_U_7_732 h_U_7_744)))) (@span_join (Z_U 7) 48 756 50 (@span_join (Z_U 7) 24 756 24 (@span_join (Z_U 7) 12 756 12 h_U_7_756 h_U_7_768) (@span_join (Z_U 7) 12 780 12 h_U_7_780 h_U_7_792)) (@span_join (Z_U 7) 24 804 26 (@span_join (Z_U 7) 12 804 12 h_U_7_804 h_U_7_816) (@span_join (Z_U 7) 12 828 14 h_U_7_828 (@span_join (Z_U 7) 12 840 2 h_U_7_840 h_U_7_852)))))))
theorem h_U_8_0 : span (Z_U 8) 12 0 = true := by decide +kernel
theorem h_U_8_12 : span (Z_U 8) 12 12 = true := by decide +kernel
theorem h_U_8_24 : span (Z_U 8) 12 24 = true := by decide +kernel
theorem h_U_8_36 : span (Z_U 8) 12 36 = true := by decide +kernel
theorem h_U_8_48 : span (Z_U 8) 2 48 = true := by decide +kernel
theorem z_U_8 : span (Z_U 8) 50 0 = true := (@span_join (Z_U 8) 24 0 26 (@span_join (Z_U 8) 12 0 12 h_U_8_0 h_U_8_12) (@span_join (Z_U 8) 12 24 14 h_U_8_24 (@span_join (Z_U 8) 12 36 2 h_U_8_36 h_U_8_48)))
theorem h_U_9_0 : span (Z_U 9) 1 0 = true := by decide +kernel
theorem z_U_9 : span (Z_U 9) 1 0 = true := h_U_9_0
theorem base_U : ∀ s : ℕ, HasCircuitSize 6 f_U s → 10 ≤ s := by
  refine prove_base 6 52 9 f_U rows_U xs_U pool_U NN_U HT_U PT_U
    ⟨pt 6 3, pt 6 0, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_U_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_9 i (Nat.zero_le i) hi
    )

end Leaf927

theorem lowerAll (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113480071548980983519157047268290297727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  obtain ⟨s0, hs0, q0⟩ := q70 6 (fun x : Fin 7 → Bool => (113480071548980983519157047268290297727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 0 true t
    ⟨asg 7 6, by decide +kernel⟩ ⟨asg 7 7, asg 7 1, by decide +kernel⟩ h
  have m0 := yn (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) _ s0 q0
  have e0 : (fun x : Fin 6 → Bool => (fun x : Fin 7 → Bool => (fun x : Fin 7 → Bool => (113480071548980983519157047268290297727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x 0 true)) (x ∘ (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6))) = (fun x : Fin 6 → Bool => (240757273825597303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by decide +kernel
  rw [e0] at m0
  have hl := Leaf927.base_U s0 m0
  omega

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

end PEqualNP.Outside.V_meta_95773__k11

theorem PEqualNP.Outside.V_meta_95773__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113480071548980983519157047268290297727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113480071548980983519157047268290297727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_95773__k11.C, by simp [PEqualNP.Outside.V_meta_95773__k11.C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_95773__k11.lowerAll⟩
