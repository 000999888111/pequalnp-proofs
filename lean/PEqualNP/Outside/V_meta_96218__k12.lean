import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96218__k12_aux

namespace Elim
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
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∀ b:Bool,∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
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
 have hnc':∀ b:Bool,∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   intro b
   obtain ⟨x,y,hxy⟩:=hnc b
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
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



def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

end Elim

namespace Live
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

def hiM : Nat → Nat
  | 0 => 0x22222222222222222222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f000f000f000f000f0
  | 3 => 0x0000ff000000ff000000ff000000ff00
  | _ => 0x00000000ffff000000000000ffff0000
def loM : Nat → Nat
  | 0 => 0x44444444444444444444444444444444
  | 1 => 0x30303030303030303030303030303030
  | 2 => 0x0f000f000f000f000f000f000f000f00
  | 3 => 0x00ff000000ff000000ff000000ff0000
  | _ => 0x0000ffff000000000000ffff00000000
def keM : Nat → Nat
  | 0 => 0x99999999999999999999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ffff0000ffff0000ff
  | _ => 0xffff00000000ffffffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def sigL (l : List Nat) (r : Row) : Row := l.foldr (fun i r => sig i r) r
theorem sigL_surj (l : List Nat) (hl : ∀ i ∈ l, i < 5) : Function.Surjective (sigL l) := by
  induction l with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons i l ih =>
    have hi : i < 5 := hl i (by simp)
    have ih' := ih (fun j hj => hl j (by simp [hj]))
    intro r
    obtain ⟨r', hr'⟩ := ih' (sig i r)
    exact ⟨r', by change sig i (sigL l r') = r; rw [hr', (swap_facts ⟨i, hi⟩ r).2]⟩
theorem permN_ok (l : List Nat) (hl : ∀ i ∈ l, i < 5) (v : Nat) : W (permN l v) = rename (sigL l) (W v) := by
  induction l generalizing v with
  | nil =>
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    have hi : i < 5 := hl i (by simp)
    have ih' := ih (fun j hj => hl j (by simp [hj])) (swapN i v)
    change W (permN l (swapN i v)) = _
    rw [ih', swap_ok i hi v]
    apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]; rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  obtain ⟨hl, heq⟩ := hT
  intro k' hk run
  have r2 := live_rename run (sigL l) (sigL_surj l hl)
  rw [←permN_ok l hl T, Nat.eq_of_beq_eq_true heq] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigL l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, permN_ok l hl]
  rw [this]
  exact r2

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (List Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.2
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 500 then (match t.seps[i]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 2500 then (match t.cuts[i-500]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 5000 then (match t.kws[i-2500]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-5000]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2) ||
  next.any (beqL (kidN rest a b z kk.1 kk.2))
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (symOK T) = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with (hk | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 500
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 2500
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 5000
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-5000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some l =>
              rw [hg] at hi
              obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
              rw [←kid_fin]
              apply perm_sound l (List.all_eq_true.mp ht.p l (List.mem_of_getElem? hg))
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset := by
                rw [←beqL_ok e]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-2500]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.cuts[i-500]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
      · rw [h1,cond_true] at hi
        cases hg : t.seps[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
    · obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hk
      rw [←kid_fin, beqL_ok e]
      exact hn s hs'
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this

theorem bool_le_and {a b c d : Bool} (h1 : a ≤ c) (h2 : b ≤ d) : (a && b) ≤ (c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
theorem bool_le_or {a b c d : Bool} (h1 : a ≤ c) (h2 : b ≤ d) : (a || b) ≤ (c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
theorem foldr_prime_le (d : Bool) (r : Row) (l : List Sig) (hl : ∀ x ∈ l, bit 0 x ≤ bit r x) (z : Sig) (hz : bit 0 z ≤ bit r z) :
    bit 0 (l.foldr (prime d) z) ≤ bit r (l.foldr (prime d) z) := by
  induction l with
  | nil => exact hz
  | cons a t ih =>
    simp only [List.foldr_cons, bit_prime]
    have ha := hl a (by simp)
    have ht := ih (fun x hx => hl x (by simp [hx]))
    cases d
    · exact bool_le_and ha ht
    · exact bool_le_or ha ht
theorem gv_bit_le (r : Row) (w : List Sig) (hw : ∀ x ∈ w, bit 0 x ≤ bit r x) (g : Gate)
    (hl : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hm : isNot g = false) :
    bit 0 (gv w g) ≤ bit r (gv w g) := by
  have hget : ∀ i, bit 0 (w.getD i zero) ≤ bit r (w.getD i zero) := by
    intro i
    cases h : w[i]? with
    | none => simp [List.getD, h, bit_zero]
    | some v =>
      simp only [List.getD, h, Option.getD_some]
      exact hw v (List.mem_of_getElem? h)
  have hxs : ∀ x ∈ g.inputs.map (fun i => w.getD i zero), bit 0 x ≤ bit r x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hget i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with hop | hop | hop
  · simp only [gv, hop]
    exact foldr_prime_le false r _ hxs one (by simp [bit_one])
  · simp only [gv, hop]
    exact foldr_prime_le true r _ hxs zero (by simp [bit_zero])
  · simp [isNot, hop] at hm
theorem exec_bit_le (r : Row) (gs : List Gate) (w : List Sig)
    (hl : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hm : ∀ g ∈ gs, isNot g = false)
    (hw : ∀ x ∈ w, bit 0 x ≤ bit r x) :
    ∀ x ∈ execute gs w, bit 0 x ≤ bit r x := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (w ++ [gv w g]) (fun q hq => hl q (by simp [hq])) (fun q hq => hm q (by simp [hq]))
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_bit_le r w hw g (hl g (by simp)) (hm g (by simp))

def w0 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w5 : Nat := 0xffffffff00000000ffffffff00000000
def w6 : Nat := 0xff000000ff000000ff000000ff000000
def w7 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w8 : Nat := 0x44444444444444444444444444444444
def w9 : Nat := 0x55005500550055005500550055005500
def w10 : Nat := 0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w11 : Nat := 0xffffffff44444444ffffffff44444444
def w12 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w13 : Nat := 0x50505050505050505050505050505050
def w14 : Nat := 0xf000f000f000f000f000f000f000f000
def w15 : Nat := 0xcccccc00cccccc00cccccc00cccccc
def w16 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def w17 : Nat := 0x40404040404040404040404040404040
def w18 : Nat := 0x88888888888888888888888888888888
def w19 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w20 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w21 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w22 : Nat := 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
def w23 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w24 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w25 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w26 : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w27 : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w28 : Nat := 0x3f003f003f003f003f003f003f003f00
def w29 : Nat := 0x3f00ff003f00ff003f00ff003f00ff00
def w30 : Nat := 0x44004400440044004400440044004400
def w31 : Nat := 0x8888cccc8888cccc8888cccc8888cccc
def w32 : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w33 : Nat := 0xbb00bb00bb00bb00bb00bb00bb00bb00
def w34 : Nat := 0xbb00ff00bb00ff00bb00ff00bb00ff00
def w35 : Nat := 0xc000c000c000c000c000c000c000c000
def w36 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w37 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w38 : Nat := 0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w39 : Nat := 0xaaaaaaaa00000000aaaaaaaa
def w40 : Nat := 0xffaaaaaa00000000ffaaaaaa
def w41 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w42 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w43 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def w44 : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def w45 : Nat := 0x3300ff003300ff003300ff003300ff00
def w46 : Nat := 0x55550000555500005555000055550000
def w47 : Nat := 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w48 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w49 : Nat := 0xf555f000f555f000f555f000f555f000
def w50 : Nat := 0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w51 : Nat := 0xffffffff00f0f0f0ffffffff00f0f0f0
def w52 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w53 : Nat := 0xff00ff0000000000ff00ff00
def w54 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w55 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w56 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w57 : Nat := 0x444444004444440044444400444444
def w58 : Nat := 0x505050005050500050505000505050
def w59 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w60 : Nat := 0xc0c0c000c0c0c000c0c0c000c0c0c0
def w61 : Nat := 0xf000f000f000f000f000f000f000f0
def w62 : Nat := 0xff000000ff000000ff000000ff0000
def w63 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa
def w64 : Nat := 0xffffff00aaaaaa00ffffff00aaaaaa
def w65 : Nat := 0x4044444040444440404444404044444
def w66 : Nat := 0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w67 : Nat := 0xfff00000fff00000fff00000fff0000
def w68 : Nat := 0x10105050101050501010505010105050
def w69 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w70 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w71 : Nat := 0x30f0f0f030f0f0f030f0f0f030f0f0f0
def w72 : Nat := 0x3f3f00003f3f00003f3f00003f3f0000
def w73 : Nat := 0x4040f0f04040f0f04040f0f04040f0f0
def w74 : Nat := 0x4444cccc4444cccc4444cccc4444cccc
def w75 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w76 : Nat := 0x4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c0c
def w77 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w78 : Nat := 0x50005000500050005000500050005000
def w79 : Nat := 0x5000f0f05000f0f05000f0f05000f0f0
def w80 : Nat := 0x55000000550000005500000055000000
def w81 : Nat := 0x5500ff005500ff005500ff005500ff00
def w82 : Nat := 0x5f005f005f005f005f005f005f005f00
def w83 : Nat := 0x77007700770077007700770077007700
def w84 : Nat := 0x8080c0c08080c0c08080c0c08080c0c0
def w85 : Nat := 0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w86 : Nat := 0xa0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0
def w87 : Nat := 0xaa00ff00aa00ff00aa00ff00aa00ff00
def w88 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w89 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w90 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w91 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w92 : Nat := 0xaafafafaaafafafaaafafafaaafafafa
def w93 : Nat := 0xaaff0000aaff0000aaff0000aaff0000
def w94 : Nat := 0xafaaffaaafaaffaaafaaffaaafaaffaa
def w95 : Nat := 0xafaf0000afaf0000afaf0000afaf0000
def w96 : Nat := 0xb0b0f0f0b0b0f0f0b0b0f0f0b0b0f0f0
def w97 : Nat := 0xbabafafababafafababafafababafafa
def w98 : Nat := 0xbbaaffaabbaaffaabbaaffaabbaaffaa
def w99 : Nat := 0xbfaabfaabfaabfaabfaabfaabfaabfaa
def w100 : Nat := 0xc000f0f0c000f0f0c000f0f0c000f0f0
def w101 : Nat := 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w102 : Nat := 0xc888c888c888c888c888c888c888c888
def w103 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w104 : Nat := 0xcc000000cc000000cc000000cc000000
def w105 : Nat := 0xcc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0c
def w106 : Nat := 0xcc888888cc888888cc888888cc888888
def w107 : Nat := 0xd5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0
def w108 : Nat := 0xdd55cc00dd55cc00dd55cc00dd55cc00
def w109 : Nat := 0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0
def w110 : Nat := 0xeca0eca0eca0eca0eca0eca0eca0eca0
def w111 : Nat := 0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa
def w112 : Nat := 0xeeaacc00eeaacc00eeaacc00eeaacc00
def w113 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w114 : Nat := 0xf0000000f0000000f0000000f0000000
def w115 : Nat := 0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
def w116 : Nat := 0xf444f444f444f444f444f444f444f444
def w117 : Nat := 0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa
def w118 : Nat := 0xfafafafafafafafafafafafafafafafa
def w119 : Nat := 0xfcccf000fcccf000fcccf000fcccf000
def w120 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w121 : Nat := 0xff000000ffaaaaaaff000000ffaaaaaa
def w122 : Nat := 0xff00ff000000ff00ff00ff000000ff00
def w123 : Nat := 0xff00ff0055005500ff00ff0055005500
def w124 : Nat := 0xff00ff00aa00aa00ff00ff00aa00aa00
def w125 : Nat := 0xff0cff0cff0cff0cff0cff0cff0cff0c
def w126 : Nat := 0xff444444ff444444ff444444ff444444
def w127 : Nat := 0xff50ff50ff50ff50ff50ff50ff50ff50
def w128 : Nat := 0xff888888ff888888ff888888ff888888
def w129 : Nat := 0xff88ff88ff88ff88ff88ff88ff88ff88
def w130 : Nat := 0xffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
def w131 : Nat := 0xffaaaaaa00000000ffaaaaaa00000000
def w132 : Nat := 0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def w133 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w134 : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00
def w135 : Nat := 0xffff00ccffff00ccffff00ccffff00cc
def w136 : Nat := 0xffff4400ffff4400ffff4400ffff4400
def w137 : Nat := 0xffff8888ffff8888ffff8888ffff8888
def w138 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def w139 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w140 : Nat := 0xffffc000ffffc000ffffc000ffffc000
def w141 : Nat := 0xffffffffff000000ffffffffff000000

namespace S0
def s1_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by intro s hs; cases hs
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[(5,4),(14,12),(3,1),(9,1),(14,10),(5,1),(14,6),(3,2),(9,8),(5,6),(3,0),(7,1),(7,6),(9,0),(11,1)],[],[[2],[1,2],[1],[2,1],[1,2,1]])
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGood s1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s1_D5 : List StD := [
([w2,w1,w0,w3],[[1,0,2,7,5001],[5002,4,7,5,0,5000],[5003,6,0,3,8],[5,2,4,1,5000,5001],[5000,3,2,6,1,5004],[5001,3,5,6,4,5002,5003]])]
noncomputable def s1_D4 : List StD := [
([w18,w2,w1,w0,w3],[[7],[2],[4,5000,5001],[6,5004],[9,1,0],[4,0,5],[0,3,6],[5,1,4],[3,1,6],[5,4]]),
([w2,w1,w48,w0,w3],[[9,7,2],[0],[7,5,4],[7,3,6],[1],[2,4,5],[2,6,3],[5002,4,5000],[5003,6],[5,4]]),
([w41,w2,w1,w0,w3],[[0],[1,2],[4,5],[3],[1,2],[4,5],[6,8,13],[2,1],[2,1],[5,4]]),
([w8,w2,w1,w0,w3],[[7],[1],[5,4],[3,6],[0,2,10],[4,0,5],[0,3,6],[2,4,5],[2,6,3],[5,4]]),
([w2,w7,w1,w0,w3],[[0,12],[0,2,7],[7,0],[0,3,6],[1],[4],[3,6],[5,2],[2,6,3],[5,6,3]]),
([w2,w1,w0,w37,w3],[[1,7,0],[7,0],[8,0],[0,3,6],[1,4],[2],[3,1,6],[5],[3,4,6],[3,6]]),
([w42,w2,w1,w0,w3],[[0,7],[2],[4,5000,5001],[6],[1,7,0],[7,0],[0,3,8],[5,1,4],[3,1,14],[5,4]])]
noncomputable def s1_D3 : List StD := [
([w2,w1,w0,w129],[[1,9,0],[4,0,5],[0,3,7],[5,1,4],[3,1,2],[5,4]]),
([w75,w2,w0,w3],[[1,2],[2,1],[2,1],[7,0],[0,3,6],[5,4]]),
([w2,w103,w0,w3],[[1,2],[8,0],[0,3,6],[2,1],[2,1],[5,6,3]]),
([w43,w2,w1,w0],[[6,7,0],[1,2],[4,5],[1,2],[7,5,4],[2,1]]),
([w2,w7,w37,w3],[[1,9,0],[8,0],[0,3,6],[11],[3,1,6],[2,6,3]]),
([w2,w1,w0,w125],[[1,7,0],[7,0],[0,7],[5,1,4],[3,1,2],[5,4]]),
([w2,w101,w0,w3],[[1,2],[7,0],[0,3,6],[2,1],[2,1],[5,6,3]])]
def s1_D2 : List StD := []
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C3x0 : levelOK true s1_T s1_t 2 (s1_D2.map Prod.fst) ((s1_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep s1_B s1_W s1_I2 (chunks 32 s1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C3x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C4x0 : levelOK true s1_T s1_t 3 (s1_D3.map Prod.fst) ((s1_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s1_I4 : LevelN true s1_T 4 s1_D4 := levelStep s1_B s1_W s1_I3 (chunks 32 s1_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C5x0 : levelOK true s1_T s1_t 4 (s1_D4.map Prod.fst) ((s1_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s1_I5 : LevelN true s1_T 5 s1_D5 := levelStep s1_B s1_W s1_I4 (chunks 32 s1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C5x0
  ))
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_I5 (by decide +kernel)
def s2_T : Nat := 0xeaa8c000eaa8c000eaa8c000eaa8c000
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (0xffff000000000000ffff0000,6,[0,1,2,3]) := mkSlice (w:=16) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(0xffff000000000000ffff0000,6,[0,1,2,3])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_S0,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[])
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGood s2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s2_D6 : List StD := [
([w2,w1,w0,w3,w4],[[500],[500],[500],[500],[500],[500],[500],[500],[500],[500]])]
def s2_D5 : List StD := []
theorem s2_I5 : LevelN true s2_T 5 s2_D5 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C6x0 : levelOK true s2_T s2_t 5 (s2_D5.map Prod.fst) ((s2_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I6 : LevelN true s2_T 6 s2_D6 := levelStep s2_B s2_W s2_I5 (chunks 32 s2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C6x0
  ))
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_I6 (by decide +kernel)
def s3_T : Nat := 0xeae8eaa8eae8eaa8eae8eaa8eae8eaa8
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,6,22)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_S0 : SliceN true s3_R s3_T (0xffff000000000000ffff,6,[0,1,2,3]) := mkSlice (w:=0) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(0xffff000000000000ffff,6,[0,1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_S0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[])
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGood s3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s3_D6 : List StD := [
([w2,w1,w0,w3,w4],[[500],[500],[500],[500],[500],[500],[500],[500],[500],[500]])]
def s3_D5 : List StD := []
theorem s3_I5 : LevelN true s3_T 5 s3_D5 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_C6x0 : levelOK true s3_T s3_t 5 (s3_D5.map Prod.fst) ((s3_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s3_I6 : LevelN true s3_T 6 s3_D6 := levelStep s3_B s3_W s3_I5 (chunks 32 s3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C6x0
  ))
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_I6 (by decide +kernel)
def s4_T : Nat := 0xeeeaeac8eeeaeac8eeeaeac8eeeaeac8
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_S0 : SliceN true s4_R s4_T (0xf0f0f0f000000000f0f0f0f,6,[0,1,3,4]) := mkSlice (w:=0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(0xf0f0f0f000000000f0f0f0f,6,[0,1,3,4])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_S0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[])
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGood s4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s4_D6 : List StD := [
([w2,w1,w0,w3,w4],[[500],[500],[500],[500],[500],[500],[500],[500],[500],[500]])]
def s4_D5 : List StD := []
theorem s4_I5 : LevelN true s4_T 5 s4_D5 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C6x0 : levelOK true s4_T s4_t 5 (s4_D5.map Prod.fst) ((s4_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s4_I6 : LevelN true s4_T 6 s4_D6 := levelStep s4_B s4_W s4_I5 (chunks 32 s4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C6x0
  ))
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_I6 (by decide +kernel)
def s5_T : Nat := 0xeee0eac0eee0eac0eee0eac0eee0eac0
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by intro s hs; cases hs
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[(26,18),(6,2),(6,4),(9,8),(26,10),(21,5),(9,1),(21,20),(7,5),(7,3),(21,17),(13,5),(26,24),(11,10),(13,12),(14,10),(6,5),(6,3),(9,24),(21,19),(21,28),(6,18),(9,0),(9,17),(11,1),(11,3),(13,1),(21,4),(22,20),(25,1),(25,17)],[],[[0,2],[1,2,0,1],[0,1,2,0,1,0]])
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGood s5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s5_D6 : List StD := [
([w2,w1,w0,w3,w4],[[2,3,8,13,5001,5002],[1,3,9,14,5000,5002],[0,7,5000,6,3,5002],[4,3,5,7,5002],[5000,10,12,1,2,5001],[5000,6,2,0,12,5001],[5000,5,2,4,12,5001],[5001,0,1,11,15,5000],[5001,4,1,5,10,5000],[5002,5,6,4,0]])]
noncomputable def s5_D5 : List StD := [
([w18,w2,w1,w0,w3,w4],[[13],[8],[1,9],[0,25],[4,5001],[16,2,3],[3,9,1],[0,3,7],[3,7],[10,2,1],[2,0,6],[2,4,5],[1,11,0],[1,5,4],[6,0]]),
([w2,w1,w48,w0,w3,w4],[[16,13,8],[3],[13,9,1],[0,13,6],[13,5,4],[2],[10,8,1],[8,0,6],[8,4,5],[5001,1,5000],[5002,0],[4],[1,11,0],[1,5,4],[6,0]]),
([w61,w2,w1,w0,w3,w4],[[3,7],[12,2],[1],[11],[4,5],[2,8],[3,14],[0,3,7],[3,7],[12,2],[2,0,6],[2,4,5],[0,15,26],[4,5],[6,0]]),
([w20,w2,w1,w0,w3,w4],[[14],[2,8],[9],[0,11],[4,5],[2,8],[17,1,3],[0,3,6],[3,5,4],[12,2],[2,0,6],[2,4,5],[1,11,0],[1,5,4],[6,0]]),
([w2,w1,w0,w118,w3,w4],[[2,8],[17,14,9],[3],[0,14,7],[14,7],[10,2,9],[12,2],[2,0,6],[2,4,5],[1],[9,11,0],[9,5,4],[0,6],[4,5],[6,0]]),
([w42,w2,w1,w0,w3,w4],[[3,5002],[2],[10,1],[0],[4,5002],[3,13],[3,9,1],[7,3],[3,7],[10,1],[6,12,24],[5,4],[1,11,6],[1,5,4],[6,4,5]]),
([w21,w2,w1,w0,w3,w4],[[3],[2,5001,5000],[1,5000,5001],[6],[4,5000],[2,8],[1,9],[20,0,7],[4,7,5],[10,2,1],[2,0,12],[2,4,5],[1,15],[1,5,4],[5,0,4]]),
([w2,w1,w0,w37,w3,w4],[[2,8],[3,9,1],[3,13],[0,3,7],[3,7],[19,2,1],[12],[2,0,6],[2,4,5],[10],[1,11,0],[1,5,4],[6,0],[4],[6,0]]),
([w41,w2,w1,w0,w3,w4],[[7],[2,8],[1,9],[6],[4,5],[2,8],[3,9,1],[0,3,22],[3,5,4],[10,2,1],[2,0,12],[2,4,5],[1,15],[1,5,4],[5,0,4]]),
([w90,w2,w1,w0,w3,w4],[[7],[2,5001,5002],[1,10],[0,30],[5],[2,8],[3,9,1],[0,3,6],[18,4,3],[10,2,1],[2,0,6],[2,4,12],[1,11,0],[1,10],[6,0]]),
([w2,w1,w0,w3,w4,w139],[[2,8],[1,9],[0,6],[18,7,5],[3],[10,2,1],[2,0,6],[2,12],[2,8],[1,11,0],[1,5,10],[1,9],[6,0],[5002,0],[4]]),
([w54,w2,w1,w0,w3,w4],[[3],[2,8],[1,9],[0,6],[5],[2,8],[1,9],[0,6],[4,7,27],[10,2,1],[2,0,6],[2,4,12],[1,11,0],[1,10],[6,0]]),
([w62,w2,w1,w0,w3,w4],[[3,7],[2,28],[1,10],[0],[5],[2,8],[3,9,1],[7,3],[3,7],[10,2,1],[2,12],[2,4,12],[1,11,6],[1,10],[6,4,29]])]
noncomputable def s5_D4 : List StD := [
([w2,w1,w0,w3,w137],[[2,16,3],[3,9,1],[0,3,7],[3,7],[10,2,1],[2,0,6],[2,4,8],[1,11,0],[1,9],[6,0]]),
([w67,w2,w1,w0,w3],[[3,7],[2,4,5],[1,5,4],[6,0],[2,8],[3,9,1],[0,3,7],[10,2,1],[2,0,6],[1,11,0]]),
([w89,w1,w0,w3,w4],[[2,8],[3,14],[0,3,7],[3,7],[12,2],[2,0,12],[2,4,5],[1,11,0],[1,5,4],[5,0,4]]),
([w43,w2,w1,w0,w4],[[3,6,0],[6,8,2],[0,1,11],[6,0],[3,8,13],[3,9,1],[3,5,4],[10,8,1],[8,4,5],[1,5,4]]),
([w2,w1,w113,w0,w3],[[2,8],[3,5,7],[3,9,1],[0,3,6],[2,4,5],[10,2,1],[2,0,6],[1,5,4],[6,0],[1,11,0]]),
([w55,w2,w1,w0,w3],[[7,13],[5,8,2],[4,1,5],[0,6],[7,8,13],[13,9,1],[0,13,7],[10,8,1],[8,0,6],[1,11,0]]),
([w2,w1,w0,w127,w4],[[2,8],[3,9,14],[0,3,6],[3,5,4],[10,2,9],[8,2],[2,4,5],[9,11,1],[9,5,4],[6,0]]),
([w88,w1,w0,w3,w4],[[2,8,3],[3,14],[0,3,7],[3,7],[10,2,1],[2,0,6],[2,4,5],[1,11,0],[1,5,4],[6,0]]),
([w2,w1,w0,w3,w135],[[3,13],[3,9,1],[0,3,7],[3,7],[10,1],[6,0],[5,4],[1,11,0],[4,1,5],[6,0]]),
([w2,w95,w1,w0,w3],[[3,5,7],[2,8],[3,9,1],[0,3,6],[2,4,5],[1,5,4],[6,0],[10,2,1],[2,0,6],[1,11,0]]),
([w2,w1,w0,w133,w4],[[3,13],[3,14],[0,3,7],[3,7],[10,15],[6,0],[5,4],[0,11],[4,5],[6,0]]),
([w70,w1,w0,w3,w4],[[2,8,3],[3,9,1],[0,3,7],[3,7],[10,2,1],[2,0,6],[2,4,5],[1,11,0],[1,5,4],[6,0]]),
([w2,w1,w0,w3,w138],[[2,8],[1,9],[0,20,7],[4,7,3],[10,2,1],[2,0,12],[2,4,5],[1,15],[1,5,4],[5,0,6]]),
([w72,w2,w1,w0,w3],[[3,7],[2,4,5],[1,5,4],[6,0],[2,8],[3,9,1],[0,3,7],[10,2,1],[2,0,6],[1,11,0]]),
([w2,w1,w0,w120,w3],[[2,8],[3,9,1],[3,7],[0,3,7],[19,2,1],[2,4,5],[2,0,6],[1,5,4],[1,11,0],[6,0]]),
([w56,w2,w1,w0,w3],[[3,13],[5,2,4],[4,1,5],[0,4,5],[2,8],[3,9,1],[0,3,7],[10,2,1],[2,0,6],[1,11,0]]),
([w2,w1,w0,w134,w4],[[2,8],[3,9,1],[0,3,6],[3,7],[12,2],[2,0,6],[2,4,12],[1,11,0],[1,21,4],[6,0]]),
([w16,w2,w1,w3,w4],[[3,9,1],[10,2,1],[1,11,0],[1,5,4],[2,8],[0,3,7],[3,7],[2,0,6],[2,4,5],[6,0]]),
([w91,w1,w0,w3,w4],[[2,13,3],[3,14],[0,3,7],[3,7],[10,2,1],[2,0,12],[2,4,12],[1,15],[1,10],[23,0,4]]),
([w63,w2,w1,w0,w4],[[3,7],[2,8],[1,9],[6,0],[2,8],[3,9,1],[3,7],[10,2,1],[2,4,5],[1,5,4]])]
def s5_D3 : List StD := []
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_C4x0 : levelOK true s5_T s5_t 3 (s5_D3.map Prod.fst) ((s5_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := levelStep s5_B s5_W s5_I3 (chunks 32 s5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s5_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_C5x0 : levelOK true s5_T s5_t 4 (s5_D4.map Prod.fst) ((s5_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s5_I5 : LevelN true s5_T 5 s5_D5 := levelStep s5_B s5_W s5_I4 (chunks 32 s5_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s5_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_C6x0 : levelOK true s5_T s5_t 5 (s5_D5.map Prod.fst) ((s5_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s5_I6 : LevelN true s5_T 6 s5_D6 := levelStep s5_B s5_W s5_I5 (chunks 32 s5_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s5_C6x0
  ))
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_I6 (by decide +kernel)
def s6_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by intro s hs; cases hs
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[(3,1),(3,2),(5,1),(5,4),(6,2),(6,4)],[],[])
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGood s6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s6_D3 : List StD := [
([w2,w1,w0],[[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
def s6_D2 : List StD := []
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s6_C3x0 : levelOK true s6_T s6_t 2 (s6_D2.map Prod.fst) ((s6_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep s6_B s6_W s6_I2 (chunks 32 s6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s6_C3x0
  ))
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_I3 (by decide +kernel)
def s7_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_S0 : SliceN true s7_R s7_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_S0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[(6,2),(6,4),(3,1),(3,2),(5,1),(5,4),(9,1)],[],[])
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGood s7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s7_D4 : List StD := [
([w2,w1,w0,w3],[[1,5,2,3],[0,3,4,5],[500],[4,2,0,1],[6,1,500],[6,0,500]])]
def s7_D3 : List StD := []
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C4x0 : levelOK true s7_T s7_t 3 (s7_D3.map Prod.fst) ((s7_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := levelStep s7_B s7_W s7_I3 (chunks 32 s7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C4x0
  ))
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_I4 (by decide +kernel)
def s8_T : Nat := 0xeae8ea00eae8ea00eae8ea00eae8ea00
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_S0 : SliceN true s8_R s8_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(0xffff000000000000ffff0000,5,[0,1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_S0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[(9,8),(14,6),(14,10),(14,12),(19,17),(21,17),(22,6),(9,1),(19,3),(19,18),(11,10),(13,12),(21,5)],[],[])
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGood s8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s8_D5 : List StD := [
([w2,w1,w0,w3,w4],[[3,0,4,10],[2,0,5,11],[1,9,7,0],[6,0,8,9],[5,4,2,3],[7,4,1,3],[12,3,6,4],[7,5,1,2],[8,2,6,5],[6,1,500]])]
def s8_D4 : List StD := []
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s8_C5x0 : levelOK true s8_T s8_t 4 (s8_D4.map Prod.fst) ((s8_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s8_I5 : LevelN true s8_T 5 s8_D5 := levelStep s8_B s8_W s8_I4 (chunks 32 s8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s8_C5x0
  ))
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_I5 (by decide +kernel)
def s9_T : Nat := 0xa880a880a880a880a880a880a880a880
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_S0 : SliceN true s9_R s9_T (0xaaaa000000000000aaaa,4,[1,2,3]) := mkSlice (w:=1) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(0xaaaa000000000000aaaa,4,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_S0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[(7,3),(7,5),(11,3),(11,9),(13,5),(13,9)],[],[])
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGood s9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s9_D4 : List StD := [
([w2,w1,w0,w3],[[500],[500],[500],[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
def s9_D3 : List StD := []
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_C4x0 : levelOK true s9_T s9_t 3 (s9_D3.map Prod.fst) ((s9_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s9_I4 : LevelN true s9_T 4 s9_D4 := levelStep s9_B s9_W s9_I3 (chunks 32 s9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C4x0
  ))
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_I4 (by decide +kernel)
def s10_T : Nat := 0xa8808880a8808880a8808880a8808880
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(0xffff000000000000ffff0000,5,[0,1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_S0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[(11,9),(7,3),(7,5),(11,3),(29,21),(29,25),(29,13)],[],[])
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGood s10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s10_D5 : List StD := [
([w2,w1,w0,w3,w4],[[500],[500],[500],[500],[5,0,1,2],[4,2,3,0],[6,0,500],[3,1,4,5],[500],[500]])]
def s10_D4 : List StD := []
theorem s10_I4 : LevelN true s10_T 4 s10_D4 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_C5x0 : levelOK true s10_T s10_t 4 (s10_D4.map Prod.fst) ((s10_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := levelStep s10_B s10_W s10_I4 (chunks 32 s10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s10_C5x0
  ))
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_I5 (by decide +kernel)
def s11_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_S0 : SliceN true s11_R s11_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(0xff00000000000000ff00,4,[0,1,2])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_S0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[(5,4),(3,1),(3,2),(5,1),(14,10),(14,12),(14,6)],[],[])
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGood s11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s11_D4 : List StD := [
([w2,w1,w0,w3],[[5,0,1,2],[4,2,3,0],[6,0,500],[3,1,4,5],[500],[500]])]
def s11_D3 : List StD := []
theorem s11_I3 : LevelN true s11_T 3 s11_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C4x0 : levelOK true s11_T s11_t 3 (s11_D3.map Prod.fst) ((s11_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s11_I4 : LevelN true s11_T 4 s11_D4 := levelStep s11_B s11_W s11_I3 (chunks 32 s11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s11_C4x0
  ))
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_I4 (by decide +kernel)
def s12_T : Nat := 0xa888a080a888a080a888a080a888a080
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by intro s hs; cases hs
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[(7,5),(13,12),(13,9),(19,18),(13,5),(19,3),(7,1),(7,3),(7,4),(7,21),(13,21),(13,25),(19,1),(19,25)],[],[])
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGood s12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s12_D4 : List StD := [
([w2,w1,w0,w3,w4],[[1,0,8],[3,1],[3,1],[1,3],[2,0,6],[0,13,4],[0,9,12],[7,2],[2,11,5],[4,10,5]])]
def s12_D3 : List StD := []
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_C4x0 : levelOK true s12_T s12_t 3 (s12_D3.map Prod.fst) ((s12_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep s12_B s12_W s12_I3 (chunks 32 s12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s12_C4x0
  ))
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_I4 (by decide +kernel)
def s13_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by intro s hs; cases hs
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[(6,4),(3,1),(3,2),(6,2),(9,1),(3,10),(6,10),(6,12),(9,0),(9,12)],[],[])
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGood s13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s13_D3 : List StD := [
([w2,w1,w0,w3],[[0,1],[2,9,3],[2,5,8],[1,0],[0,7,4],[3,6,4]])]
def s13_D2 : List StD := []
theorem s13_I2 : LevelN true s13_T 2 s13_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C3x0 : levelOK true s13_T s13_t 2 (s13_D2.map Prod.fst) ((s13_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s13_I3 : LevelN true s13_T 3 s13_D3 := levelStep s13_B s13_W s13_I2 (chunks 32 s13_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s13_C3x0
  ))
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_I3 (by decide +kernel)
def stopT : Nat := 0xfac8c888eac0c080fac8c888eac0c080
def stopR : List Nat := [0,1,2,3,4,5]
def stopE : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,6,22),(5,3,35)]
theorem stopB : baseOK stopT stopR stopE = true := by decide +kernel
theorem stopS0 : SliceN true stopR stopT (0xffffffff00000000ffffffff,7,[1,0,3,4,2]) := mkSlice (w:=0) stopB s2_B s2_L (by decide +kernel)
theorem stopS1 : SliceN true stopR stopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,3,4,0,5]) := mkSlice (w:=4) stopB s3_B s3_L (by decide +kernel)
theorem stopS2 : SliceN true stopR stopT (0xcccccccccccccccccccccccccccccccc,7,[2,0,5,3,4]) := mkSlice (w:=2) stopB s4_B s4_L (by decide +kernel)
theorem stopS3 : SliceN true stopR stopT (0xffff0000ffff0000ffff0000ffff0000,7,[0,2,1,3,5]) := mkSlice (w:=16) stopB s5_B s5_L (by decide +kernel)
theorem stopS4 : SliceN true stopR stopT (0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,2,1,4,5]) := mkSlice (w:=8) stopB s5_B s5_L (by decide +kernel)
theorem stopS5 : SliceN true stopR stopT (0xffffffff00000000ffffffff00000000,6,[1,3,4,0,2]) := mkSlice (w:=32) stopB s8_B s8_L (by decide +kernel)
theorem stopS6 : SliceN true stopR stopT (0x55555555555555555555555555555555,6,[2,1,3,4,5]) := mkSlice (w:=0) stopB s10_B s10_L (by decide +kernel)
theorem stopS7 : SliceN true stopR stopT (0xf0f0f0f000000000f0f0f0f0,6,[1,0,3,4]) := mkSlice (w:=4) stopB s1_B s1_L (by decide +kernel)
theorem stopS8 : SliceN true stopR stopT (0xcccccccc00000000cccccccc,6,[2,0,3,4]) := mkSlice (w:=2) stopB s1_B s1_L (by decide +kernel)
theorem stopS9 : SliceN true stopR stopT (0xf0f0f0f000000000f0f0f0f000000000,5,[1,3,4,0]) := mkSlice (w:=36) stopB s7_B s7_L (by decide +kernel)
theorem stopS10 : SliceN true stopR stopT (0x55555555000000005555555500000000,5,[2,1,3,4]) := mkSlice (w:=32) stopB s9_B s9_L (by decide +kernel)
theorem stopS11 : SliceN true stopR stopT (0x50505050505050505050505050505050,5,[1,3,4,5]) := mkSlice (w:=4) stopB s11_B s11_L (by decide +kernel)
theorem stopS12 : SliceN true stopR stopT (0xffff0000ffff0000ffff0000ffff,5,[1,0,2,3,5]) := mkSlice (w:=0) stopB s12_B s12_L (by decide +kernel)
theorem stopS13 : SliceN true stopR stopT (0xff00ff00ff00ff00ff00ff00ff00ff,5,[1,0,2,4,5]) := mkSlice (w:=0) stopB s12_B s12_L (by decide +kernel)
theorem stopS14 : SliceN true stopR stopT (0x50505050000000005050505000000000,4,[1,3,4]) := mkSlice (w:=36) stopB s6_B s6_L (by decide +kernel)
theorem stopS15 : SliceN true stopR stopT (0xcccc0000cccc0000cccc0000cccc,4,[0,2,3,5]) := mkSlice (w:=2) stopB s13_B s13_L (by decide +kernel)
theorem stopS16 : SliceN true stopR stopT (0xcc00cc00cc00cc00cc00cc00cc00cc,4,[0,2,4,5]) := mkSlice (w:=2) stopB s13_B s13_L (by decide +kernel)
def stopZ : List SliceD := [(0xffffffff00000000ffffffff,7,[1,0,3,4,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,3,4,0,5]),(0xcccccccccccccccccccccccccccccccc,7,[2,0,5,3,4]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,2,1,3,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,2,1,4,5]),(0xffffffff00000000ffffffff00000000,6,[1,3,4,0,2]),(0x55555555555555555555555555555555,6,[2,1,3,4,5]),(0xf0f0f0f000000000f0f0f0f0,6,[1,0,3,4]),(0xcccccccc00000000cccccccc,6,[2,0,3,4]),(0xf0f0f0f000000000f0f0f0f000000000,5,[1,3,4,0]),(0x55555555000000005555555500000000,5,[2,1,3,4]),(0x50505050505050505050505050505050,5,[1,3,4,5]),(0xffff0000ffff0000ffff0000ffff,5,[1,0,2,3,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[1,0,2,4,5]),(0x50505050000000005050505000000000,4,[1,3,4]),(0xcccc0000cccc0000cccc0000cccc,4,[0,2,3,5]),(0xcc00cc00cc00cc00cc00cc00cc00cc,4,[0,2,4,5])]
theorem stopY : ∀ s ∈ stopZ, SliceN true stopR stopT s := by
  unfold stopZ
  simp only [List.forall_mem_cons]
  exact ⟨stopS0,stopS1,stopS2,stopS3,stopS4,stopS5,stopS6,stopS7,stopS8,stopS9,stopS10,stopS11,stopS12,stopS13,stopS14,stopS15,stopS16,by simp⟩
def stopC : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(13,[]),(5,[]),(4,[]),(12,[]),(0,[]),(1,[]),(2,[]),(3,[]),(11,[]),(16,[]),(7,[]),(10,[]),(15,[]),(8,[]),(1,[(3,3,0)]),(3,[(3,0,3)]),(2,[(3,1,3)]),(0,[(0,0,4)]),(4,[(3,0,2)]),(0,[(0,2,3)]),(2,[(0,3,4)]),(0,[(3,1,2)]),(1,[(0,1,2)]),(1,[(1,0,4)]),(14,[]),(2,[(2,1,2)]),(4,[(0,2,1)]),(0,[(3,1,0)]),(1,[(3,3,1)]),(0,[(0,1,4)]),(2,[(1,0,2)]),(0,[(0,1,2)]),(1,[(1,3,4)]),(3,[(0,2,3)]),(3,[(1,0,3)]),(3,[(3,0,2)]),(0,[(0,0,2)]),(0,[(0,4,2)]),(2,[(1,1,3)]),(3,[(0,1,3)]),(9,[]),(0,[(0,1,0)]),(0,[(1,1,2)]),(0,[(3,1,4)]),(2,[(0,0,3)]),(2,[(0,1,3)]),(2,[(3,1,0)]),(3,[(0,0,1)]),(3,[(0,2,1)]),(4,[(0,0,2)]),(0,[(0,2,1)]),(0,[(2,1,2)]),(0,[(3,3,2)]),(1,[(0,0,1)]),(2,[(3,1,4)]),(3,[(0,0,2)]),(3,[(0,0,3)]),(3,[(3,0,1)]),(4,[(3,0,1)]),(6,[(1,1,4)]),(7,[(3,1,0)]),(8,[(3,1,2)]),(1,[(1,3,1)]),(1,[(2,0,2)]),(1,[(3,2,1)]),(2,[(0,1,0)]),(2,[(0,1,4)]),(2,[(3,4,3)]),(3,[(3,0,2),(1,5,4)]),(4,[(0,0,1)]),(6,[(0,1,0)]),(0,[(1,2,3)]),(1,[(0,0,2)]),(1,[(0,0,3)]),(1,[(1,3,0)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(1,[(3,3,2)]),(2,[(1,1,0)]),(2,[(2,1,3)]),(3,[(0,0,1),(1,5,4)]),(3,[(0,2,1),(1,5,4)]),(3,[(1,0,4)]),(3,[(2,1,3)]),(4,[(0,2,1),(1,0,5)]),(4,[(1,0,1)]),(4,[(1,0,2)]),(4,[(1,0,4)]),(4,[(3,0,2),(1,5,4)]),(6,[(0,0,2)]),(8,[(0,1,2)]),(0,[(3,1,4),(0,0,4)]),(1,[(0,0,1),(1,3,5)]),(1,[(1,0,3)]),(1,[(2,1,2)]),(1,[(3,0,3)]),(1,[(3,1,3)]),(2,[(0,0,3),(1,1,5)]),(2,[(0,1,0),(1,5,2)]),(2,[(1,1,4)]),(2,[(2,3,4)]),(2,[(3,0,3)]),(3,[(2,0,3)]),(3,[(2,0,4)]),(3,[(2,2,1)]),(3,[(3,2,1)]),(4,[(0,0,1),(1,5,4)]),(4,[(0,2,1),(1,5,4)]),(4,[(0,2,3)]),(4,[(1,0,3)]),(4,[(2,0,4)]),(4,[(2,1,3)]),(4,[(3,0,3)]),(6,[(3,1,0)]),(7,[(0,0,2)]),(7,[(0,2,1)]),(7,[(0,2,3)]),(7,[(1,1,2)]),(7,[(3,1,2)]),(8,[(0,2,1)]),(8,[(0,2,3)]),(8,[(3,3,2)]),(0,[(0,0,1)]),(0,[(0,0,4),(0,4,2)]),(0,[(0,2,4)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(3,0,1)]),(0,[(3,1,3),(3,5,2)]),(1,[(0,0,1),(3,5,2)]),(1,[(0,0,2),(3,5,1)]),(1,[(0,2,3)]),(1,[(0,3,0)]),(1,[(0,3,0),(3,5,1)]),(1,[(0,3,1)]),(1,[(1,0,1)]),(1,[(1,1,2)]),(1,[(1,1,3)]),(1,[(1,2,3)]),(1,[(1,3,4),(0,1,5)]),(1,[(2,0,3)]),(1,[(2,1,3)]),(1,[(2,1,4)]),(1,[(2,2,4),(3,5,1)]),(1,[(3,0,2)]),(1,[(3,1,2)]),(1,[(3,3,0),(1,5,4)]),(2,[(0,0,1)]),(2,[(0,0,4),(3,5,3)]),(2,[(0,1,0),(3,5,3)]),(2,[(1,0,1)]),(2,[(1,1,2)]),(2,[(1,3,4)]),(2,[(2,0,3)]),(2,[(2,1,4)]),(2,[(3,1,4),(3,5,3)]),(2,[(3,3,4)]),(2,[(3,4,0)]),(3,[(0,2,1),(1,0,5)]),(3,[(0,2,1),(1,5,3)]),(3,[(0,2,1),(3,5,3)]),(3,[(0,4,3)]),(3,[(1,0,3),(2,5,4)]),(3,[(1,0,4),(0,3,5)]),(3,[(1,0,4),(3,3,5)]),(3,[(1,3,4)]),(3,[(2,1,3),(1,5,4)]),(3,[(2,2,3)]),(3,[(3,0,2),(1,5,3)]),(3,[(3,0,2),(3,5,3)]),(3,[(3,1,3)]),(3,[(3,2,3)]),(4,[(0,0,3),(3,5,2)]),(4,[(2,0,2)]),(4,[(2,2,3)]),(5,[(3,3,4)]),(6,[(3,2,0)]),(6,[(3,3,0)]),(7,[(0,0,2),(1,1,4)]),(7,[(0,0,3),(3,4,2)]),(7,[(0,1,0)]),(7,[(0,1,2)]),(7,[(1,1,0)]),(7,[(2,0,2)]),(7,[(3,0,2)]),(7,[(3,1,3)]),(7,[(3,3,2)]),(8,[(1,1,2)]),(8,[(3,1,3),(3,4,2)]),(10,[(0,1,0)])]
def stopt : Tabs := (stopC.map (mkCut true stopZ),[(60,28),(35,3),(22,6),(25,24),(14,10),(25,9),(25,17),(14,6),(14,12),(7,5),(7,6),(7,3),(60,56),(35,33),(35,34),(22,20),(27,19),(54,38),(29,21),(22,18),(60,52),(46,38),(29,28),(60,44),(29,13),(30,28),(27,11),(15,13),(54,50),(57,56),(27,26),(43,11),(46,44),(51,50),(23,21),(43,41),(15,11),(51,49),(57,49),(43,42),(35,37),(51,19),(7,4),(15,6),(30,26),(7,13),(7,21),(39,38),(7,2),(14,11),(14,42),(23,19),(54,52),(7,11),(7,19),(14,13),(57,41),(60,53),(22,4),(27,18),(35,42),(7,38),(14,8),(14,26),(15,12),(22,2),(22,19),(22,21),(22,26),(22,58),(23,6),(25,0),(27,10),(27,28),(35,2),(39,37),(43,2),(43,45),(60,45),(61,53)],[],[[3]])
theorem stopW : TabsP true stopR stopT stopt := ⟨cutsGood stopY (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def stopD9 : List StD := [
([w2,w1,w0,w3,w4,w5],[[8,3,507,9],[4,3,506,11],[7,10,503,6],[5000,2,10,508,5],[505,0,1,14],[12,13,506,4,507],[6,9,507,8,503],[5000,5,8,507,15,508],[505,0,507,13,514,8],[6,11,506,4,503],[5000,5,4,506,12,508],[505,1,506,12,511,4],[2,7,508,5,503],[505,1,503,21,7],[505,1,508,17,5000,2]])]
noncomputable def stopD8 : List StD := [
([w18,w2,w1,w0,w3,w4,w5],[[507],[507,500,9],[500,506,509,11],[500,503,16],[500,508,5000,26],[542,0,500,502,1],[507,500,3],[500,22,3],[500,3,6],[500,3,5000,5],[542,0,500,29,3],[507,509,12],[507,15,8],[507,8,15],[542,0,507,32],[509,11,4],[509,4,12],[542,1,634,12,682,4],[2,7,556,5,550],[542,1,550,21,514],[542,1,556,17,514]]),
([w8,w2,w1,w0,w3,w4,w5],[[507],[507,500],[11,515,4],[6,519,7],[5000,5,536,2],[528,0,514],[507,500,3],[500,3,515,11,4,509],[500,7,519,6],[500,5000,2,536,5],[528,0,514,1],[507,13,9],[507,9,27],[507,9,34],[528,0,507,13],[6,11,515,4,519],[5000,5,4,515,12,536],[528,1,515,12,561,4],[2,7,536,5,519],[528,1,519,21,514],[528,1,536,17,514]]),
([w20,w2,w1,w0,w3,w4,w5],[[506],[500,507,9],[506,500,11],[500,503,18],[500,508,5000,24],[530,0,500,502,505],[500,14,3],[506,500,3],[500,3,14],[500,3,14],[530,0,500,14,3],[506,12,4],[6,9,566,8,570],[5000,5,8,566,15,548],[530,0,566,13,511],[506,19,4],[506,4,12],[530,1,506,12],[2,7,548,5,570],[530,1,570,21,511],[530,1,548,17,511]]),
([w13,w2,w1,w0,w3,w4,w5],[[506],[509,9,507],[506,500],[509,6,503],[509,5000,5,508],[544,1,511,0],[500,3,547,9,8,509],[506,500,3],[500,14,559,6,3,509],[500,14,558,5,3,509],[544,0,511,1],[506,13,11],[6,9,547,8,559],[5000,5,8,547,15,558],[544,0,547,13,511],[506,11,36],[506,11,51],[544,1,506,511],[2,7,558,5,559],[544,1,559,21,511],[544,1,558,17,511]]),
([w21,w2,w1,w0,w3,w4,w5],[[503],[500,507,5000,27],[500,506,509,36],[503,500,6],[500,508,5000,5],[532,0,500,502,31],[500,10,9],[500,10,14],[503,500,10],[500,33,10],[532,0,500,14,10],[509,12,4],[503,20,7],[5,8,546,15,557],[532,0,546,13,591,8],[503,509,11],[509,4,12],[532,1,636,12,683,4],[503,7,20],[532,1,503,21],[532,1,557,17,512,2]]),
([w9,w2,w1,w0,w3,w4,w5],[[503],[501,9,517,8,510,5000],[501,11,529,4,5000],[503,500],[501,2,516,23,5000],[522,1,512,0],[500,8,517,9],[500,14,529,11,4,509],[503,500,10],[500,10,516,5,2],[522,0,512,1,14],[12,13,529,4,517],[503,6,16],[5,8,517,15,516],[522,0,517,13,562,8],[503,6,18],[5,4,529,12,516],[522,1,529,12,619,4],[503,2,6],[522,1,503,38],[522,1,516,17,512,2]]),
([w2,w1,w0,w3,w4,w5,w52],[[500,29,653,9,8,514],[500,14,533,11,4,511],[500,14,588,6,7,512],[500,14,583,5,2,512],[505,502],[505],[511,12,4],[514,9,8],[514,8,15],[505,1,502],[502,514,8],[511,11,4],[511,4,12],[505,533,12,1],[502,511,4],[2,7,583,5,588],[505,31,1],[502,7,503],[505,41,1],[502,5000,2,508],[505,502,0]]),
([w39,w2,w1,w0,w3,w4,w5],[[505],[502,507,514,9],[502,506,511,11],[502,503,6],[502,508,5000,5],[505,502,1],[500,14,29],[500,47,14],[500,29,14],[500,29,14],[505,502],[511,12,4],[514,9,8],[514,8,15],[505,526,13,0],[511,11,4],[511,4,12],[505,0,502],[2,7,604,5,611],[505,0,502],[505,0,502]]),
([w2,w7,w1,w0,w3,w4,w5],[[509,3,10],[507,509,3,13],[506,12,3],[509,10,527,6,3],[509,10,549,5,3,5000],[518,0,511,1],[506],[506,507],[6,527,7],[5000,5,549,2],[518,0,511],[506,507],[507,13,35],[507,13,37],[518,0,507,13],[506,6,12],[506,5000,5,12],[518,1,506,12],[2,7,549,5,527],[518,1,527,21,511],[518,1,549,17,511]]),
([w2,w12,w1,w0,w3,w4,w5],[[501,500,3,30,5000],[507,15,9],[4,3,554,11],[503,20,6],[5000,2,10,534,5],[537,0,514,1],[507,503],[501,11,554,4,5000],[507],[501,2,534,26,5000],[537,0,514,31],[507,13,9],[507,503],[507,9,15],[537,0,507,13],[503,6,18],[5,4,554,12,534],[537,1,554,12,615,4],[503,2,6],[537,1,503,20],[537,1,534,17,514]]),
([w2,w1,w14,w0,w3,w4,w5],[[509,3,545,9,8],[509,3,22,501],[506,19,11],[503,509,10,6],[509,10,540,5,3,5000],[538,0,511,1],[501,9,545,8,510,5000],[506,13,11],[503,6,16],[5000,5,8,545,15,540],[538,0,545,13,511],[506,503],[506],[501,2,540,24,5000],[538,1,511,0],[506,503],[506,11,19],[538,1,506,28],[503,2,6],[538,1,503,38],[538,1,540,17,511]]),
([w2,w1,w0,w6,w3,w4,w5],[[8,3,521,9],[4,3,523,11],[504,500,10,3],[503,7,10],[508,2,5000,10],[520,0,1,14],[12,13,523,4,521],[504,8,521,25,513],[503,9,7],[508,5000,8,2],[520,0,521,13,621,8],[504,4,523,12],[503,11,7],[508,5000,4,2],[520,1,523,12,617,4],[508],[508,503],[520,1,0,502,504],[508,503],[520,1,503,21],[520,1,508,17]]),
([w53,w2,w1,w0,w3,w4,w5],[[502,512,3],[502,507,514,8],[502,506,511,4],[505],[502,508,5000,5],[505,503],[514,8,9],[511,4,11],[503,21,38],[512,3,10],[505,1,502],[511,12,4],[503,20,21],[514,8,15],[505,1,502],[503,38,21],[511,4,12],[505,644,12,1],[503,21,20],[505,503],[505,41,1]])]
noncomputable def stopD7 : List StD := [
([w83,w2,w1,w0,w3,w4,w5],[[10,517,3,543],[9,517,8],[11,509,4],[500],[2,504,5,508],[1,505,0,502],[8,3,9,10],[4,3,11,10],[500,3,10],[2,10,5,3],[0,3,1,14],[12,13,4,8],[517,9,8],[5,8,2,15],[0,8,1,13],[16,11,635,4],[5,4,2,12],[1,4,0,12],[2,501,16,550],[1,16,0,550,562],[1,2,0,17]]),
([w9,w18,w1,w0,w3,w4,w5],[[675,539],[15,3,8,517],[11,3,4,22],[500],[2,513,23,3],[1,3,0,29],[500,517,9],[4,14,11,10],[6,10,16,550],[2,10,26,33],[0,10,1,14],[12,509,4],[6,15,16,8],[5,8,2,15],[0,8,1,32],[6,11,18,4],[5,4,2,12],[1,4,0,12],[2,510,6,550],[1,6,0,38],[1,2,0,17]]),
([w18,w2,w1,w0,w6,w3,w4,w5],[[10],[9],[4,11],[500,504],[7,503,501],[2,508,504],[0,1],[55,8,3],[3,11,4],[500,3,513],[7,3,510],[2,3,513],[3,1,0],[12,8,4],[8,25],[15,8],[8,2,15],[8,1,0],[4,12],[11,4],[4,2,12],[4,0,1],[6],[5],[1,0],[556,7],[7,0,1],[2,0,1]]),
([w17,w8,w2,w1,w0,w3,w4,w5],[[515],[652],[509],[4],[6,7],[5,2],[0,512,528],[14],[571],[515],[6,7],[5,2],[0,525,561],[3,9,42],[3,11,12],[7,3,6],[2,3,5],[3,1,0],[12,9,11],[9,7,6],[9,2,5],[9,1,0],[11,7,6],[11,2,5],[11,0,1],[7,6],[7,0,1],[2,0,1]]),
([w17,w2,w1,w0,w3,w4,w5],[[594],[509],[515,4],[6,501,7,503],[5,504,2,508],[0,505,525,561],[571,3,9,14],[12,3,11,22],[7,14,6,3],[2,14,5,3],[0,3,1,14],[12,13,11,9],[6,9,7,27],[5,9,2,34],[0,9,1,13],[6,11,7,12],[5,11,2,12],[1,11,0,12],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w8,w2,w32,w1,w0,w3,w4,w5],[[14],[515],[614],[4,515],[6,7],[5,2],[0,525,561],[3,22],[3,9,42],[3,22],[7,3,6],[2,3,5],[3,1,0],[13,9],[11],[7,18],[2,24],[1,0],[13,9],[9,7,6],[9,2,5],[9,1,0],[6,4,7],[4,2,5],[4,0,1],[7,6],[7,0,1],[2,0,1]]),
([w2,w32,w1,w0,w3,w4,w5],[[530,3,515,594],[614,3,9,14],[4,3,515,509],[7,14,6,3],[2,14,5,3],[0,3,1,14],[13,574,9,515],[515,11],[7,501,18,503],[2,504,24,508],[1,505,0,502],[566,13,9],[6,9,7,27],[5,9,2,34],[0,9,1,13],[6,19,7,4],[5,4,2,19],[1,4,0,28],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w30,w8,w2,w1,w0,w3,w4,w5],[[539],[539],[5000],[11,4],[7],[2,536,5000],[0,512,528],[10],[15],[11,4],[519,501],[5,2],[0,562],[3,9,42],[3,11,4],[20,3,6],[2,3,5],[3,1,0],[12,9,4],[9,16,6],[9,2,5],[9,1,0],[11,4],[4,2,5],[4,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w30,w2,w1,w0,w3,w4,w5],[[501,539],[501,517,8],[11,501,506,5000,4],[501,7],[2,504,501,508,5000],[0,505,501,502],[15,3,9,10],[4,3,11,10],[20,10,6,3],[2,10,5,3],[0,3,1,14],[12,13,4,9],[6,9,16,27],[5,9,2,15],[0,9,1,13],[6,11,18,4],[5,4,2,12],[1,4,0,12],[2,501,6,519],[1,6,0,20],[1,2,0,17]]),
([w8,w2,w33,w1,w0,w3,w4,w5],[[10],[580],[15],[11,4],[501,7,519],[5,2],[0,591],[546,3],[3,9,42],[3,11,4],[7,3,510],[2,3,5],[3,1,0],[9,27],[4,12],[6],[2,5],[1,0],[12,9,4],[9,7,27],[9,2,5],[9,1,0],[11,4],[4,2,5],[4,0,1],[7,5,2],[7,0,1],[2,0,1]]),
([w2,w33,w1,w0,w3,w4,w5],[[532,10,507,3,552],[15,3,9,10],[4,3,11,10],[7,10,519,501],[2,10,5,3],[0,3,1,14],[9,546,27],[4,501,506,5000,12],[501,6],[2,504,5,508],[1,505,0,502],[12,13,4,9],[546,9,27],[5,9,2,15],[0,9,1,13],[501,7,519],[5,4,2,12],[1,4,0,12],[2,7,5,671],[1,7,0,21],[1,2,0,17]]),
([w8,w2,w1,w0,w3,w4,w11],[[526],[560],[11,525,4],[6,7,589],[5,5000,2,569],[528],[560,3,9,526],[4,3,11,22],[7,512,3,6],[2,512,3,5000,5],[0,3,1,29],[12,13,4,9],[6,9,7,27],[5,9,2,34],[0,9,1,13],[6,11,7,4],[5,4,2,12],[1,11,0,4],[2,7,5,6],[1,6,0,7],[1,5,0,2]]),
([w2,w1,w0,w3,w4,w11],[[526,32,9],[560,3,648,11,4,541],[560,14,589,6,3,512],[560,14,569,5,3,512],[528,526],[526,13,9],[526,9,32],[526,9,34],[526,9,13],[541,11,4],[541,4,12],[502,1,0],[2,7,569,5,589],[502,1,0],[502,1,0]]),
([w8,w21,w1,w0,w3,w4,w5],[[580,587],[500],[11,14,4,10],[20,10,7,519],[5,10,2,33],[0,10,512,591],[9,3,27,546],[4,3,36,22],[500,517],[2,500,3,513,5],[0,3,31,29],[12,13,4,9],[20,9,7,27],[5,9,2,34],[0,9,1,13],[509,11,4],[5,4,2,12],[1,4,0,12],[2,7,5,20],[1,7,0,21],[1,2,0,17]]),
([w8,w9,w2,w1,w0,w3,w4,w5],[[517,539],[10],[8],[11,4],[6,503,501],[5,2],[0,512,522],[3],[9,507,5000],[11,4],[7],[2,23],[1,0],[500,9],[4,11],[500,6],[2,5],[0,1],[12,9,4],[9,16,6],[9,2,5],[9,1,0],[11,4],[4,2,5],[4,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w8,w9,w1,w0,w3,w4,w5],[[3,10,507,517,519],[500],[11,14,4,10],[6,10,519,510],[5,10,2,33],[0,10,14,562],[9,3,517,510],[11,3,4,22],[500],[2,513,23,3],[1,3,0,29],[12,13,4,9],[6,9,16,27],[5,9,2,34],[0,9,1,13],[6,11,18,4],[5,4,2,12],[1,4,0,12],[2,510,6,519],[1,6,0,38],[1,2,0,17]]),
([w8,w2,w1,w14,w0,w3,w4,w5],[[10],[8],[501,5000],[11,19],[6,503,501],[5,2],[0,541,625],[3,9,42],[3,22],[3,11,22],[509,3,6],[2,3,5],[3,1,0],[9,27],[13,9],[9,16,6],[9,2,5],[9,1,0],[4],[7],[2,24],[1,0],[53,6,11],[11,2,5],[11,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w8,w2,w1,w0,w6,w3,w4,w5],[[10],[8],[11,4],[504],[501,7,503],[504,2,508],[0,520],[3,9,42],[3,11,4],[500,3,513],[7,3,510],[2,3,513],[3,1,0],[12,9,4],[9,507],[9,7,27],[9,2,34],[9,1,0],[4,12],[11,4],[4,2,12],[4,0,1],[6],[5],[1,0],[536,7],[7,0,1],[2,0,1]]),
([w77,w2,w1,w0,w3,w4,w5],[[3,515,14,626],[500],[12,515,4],[6,501,7,503],[5,504,2,508],[0,505,1,502],[500,14,3],[4,3,515,500],[7,14,6,3],[2,14,5,3],[0,3,1,14],[12,515,4],[6,9,7,27],[5,9,2,34],[0,9,1,75],[6,19,7,4],[5,4,2,12],[1,4,0,12],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w82,w2,w1,w0,w3,w4,w5],[[10,529,3,543],[9,501,507,510,8],[11,529,4],[500],[2,504,5,508],[1,505,0,502],[8,3,9,10],[4,3,11,10],[500,3,10],[2,10,5,3],[0,3,1,14],[12,13,4,8],[18,9,651,8],[5,8,2,15],[0,8,1,13],[529,11,4],[5,4,2,12],[1,4,0,12],[2,501,18,570],[1,18,0,79],[1,2,0,17]]),
([w2,w1,w0,w3,w4,w38],[[500,14,3],[533,4,500,3],[500,3,14],[500,3,14],[533,530],[533,12,4],[6,9,599,8,607],[5000,5,8,599,15,581],[502,0,1],[533,19,4],[533,4,12],[533,4,12],[2,7,581,5,607],[502,1,0],[502,1,0]]),
([w20,w2,w12,w1,w0,w3,w4,w5],[[10],[500,501],[13,9],[11],[6,18],[2,24],[0,537],[3,30],[3,9,14],[49,4,3],[14,3],[2,3,5],[3,1,0],[8],[12,4],[7],[2,26],[0,31],[12,9,4],[45,6,9],[9,2,5],[9,1,0],[6,4,18],[4,2,5],[4,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w20,w2,w1,w0,w6,w3,w4,w5],[[10],[8,9],[11],[500,504],[7,503,501],[2,508,504],[0,520],[8,9],[49,4,3],[14,3],[7,3,14],[2,3,14],[3,1,0],[12,8,4],[8,25],[9,8],[8,2,15],[8,1,0],[4,12],[19,4],[4,2,12],[4,0,1],[6],[5],[1,0],[548,7],[7,0,1],[2,0,1]]),
([w78,w2,w1,w0,w3,w4,w5],[[501,639],[9,501,507,510,8],[501,529,4],[509],[2,504,23,508],[1,505,0,502],[8,3,9,10],[19,3,11,10],[590,10,6,3],[2,10,5,3],[0,3,1,14],[510,13,8],[6,9,16,8],[5,8,2,15],[0,8,1,13],[6,11,18,36],[5,11,2,19],[1,11,0,28],[2,501,6,559],[1,6,0,38],[1,2,0,17]]),
([w13,w2,w7,w1,w3,w4,w5],[[506],[11,12,547,500],[13,12,547,509],[6,510,7,12],[5,513,2,12],[1,592,0,12],[500,3,11,509],[571,3,13,14],[7,14,6,3],[2,14,5,3],[0,3,1,14],[506],[6,11,7,36],[5,11,2,51],[0,11,525,511],[6,13,7,35],[5,13,2,37],[0,592,1,13],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w13,w2,w12,w1,w0,w3,w4,w5],[[10],[501,509,5000],[9,15],[4],[6,20],[5,2],[1,0],[3,30],[3,9,14],[3,11,48],[14,3],[2,3,5],[3,1,0],[8],[11,36],[7],[2,26],[0,31],[13,9],[45,6,9],[9,2,5],[9,1,0],[11,18,6],[11,2,5],[11,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w13,w2,w1,w0,w6,w3,w4,w5],[[10],[9,8],[4],[504,509],[501,7,503],[504,2,508],[1,0],[8,9],[3,11,48],[14,3],[7,3,14],[2,3,14],[3,1,0],[13,8],[8,25],[9,8],[8,2,15],[8,1,0],[11,506],[11,7,36],[11,2,51],[11,0,1],[6],[5],[1,0],[558,7],[7,0,1],[2,0,1]]),
([w74,w2,w1,w0,w3,w4,w5],[[3,656,10,567],[500],[12,509,4],[6,501,7,503],[5,555,2,567],[0,505,1,502],[500,10,3],[4,3,11,10],[7,10,6,3],[2,10,5,3],[0,3,1,14],[12,37,4,34],[6,34,7,567,674],[5,536,2],[0,34,1,37],[6,11,7,4],[5,4,2,12],[1,4,0,12],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w81,w2,w1,w0,w3,w4,w5],[[10,516,39,543],[9,501,507,510,8],[11,509,4],[500],[2,516,23],[1,505,0,502],[8,500,10,510,9],[4,14,11,10],[500,39,10],[2,10,516,500],[0,10,1,14],[12,13,4,8],[6,9,16,8],[23,8,2,15],[0,8,1,13],[6,11,18,4],[509,4,12],[1,4,0,12],[2,516,23],[1,6,0,38],[1,2,0,17]]),
([w21,w2,w19,w1,w0,w3,w4,w5],[[3],[500,5000,504],[8,27],[4,36],[6],[23,5],[0,31],[10,33],[8,9],[4,11],[60,7,10],[10,5,33],[10,1,0],[15],[4,19],[7,503,501],[2],[0,41],[12,8,4],[9,8],[46,5,8],[8,1,0],[11,4],[4,12],[4,0,1],[7,5,20],[7,0,1],[5,0,1]]),
([w31,w2,w1,w0,w3,w4,w5],[[3,623,10,555,600],[504],[12,4,506,513],[6,501,7,503],[5,567,26,555],[0,505,1,502],[15,3,555],[4,3,11,10],[7,10,6,3],[23,10,5,3],[0,3,1,14],[12,4,15,555],[6,15,7,25],[5,556,26],[0,15,1,52],[6,11,7,4],[5,4,24,12],[1,4,0,12],[513,5,556],[1,7,0,21],[1,5,0,23]]),
([w9,w85,w2,w1,w0,w3,w4,w5],[[529],[3],[9,8],[501,4],[678],[2,23],[1,0],[14,10],[8,9],[11],[6,18],[5,2],[0,512,522],[8,9],[4,10,14],[10,6,43],[10,5,2],[10,1,0],[12,8,4],[9,8],[8,2,5],[8,1,0],[6,4,18],[4,2,5],[4,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w47,w2,w1,w0,w3,w4,w5],[[3,530,10,578,640],[13,8,507,5000],[504],[6,501,7,503],[5,633,24,578],[0,505,525,687],[8,3,9,10],[12,3,578,509],[7,10,6,3],[679,10,5,3],[0,3,1,14],[12,13,19,8],[6,9,7,8],[5,8,26,15],[0,8,1,13],[6,19,7,12],[5,548,24],[1,19,0,12],[7,5,6,548],[1,7,0,21],[1,5,0,56]]),
([w80,w2,w1,w0,w3,w4,w5],[[504,535],[8,504,507,513,25],[4,504,506,12],[504,557],[504,23],[1,505,0,502],[8,513,9],[4,14,11,10],[7,10,6,39],[2,10,5,33],[0,10,1,14],[12,13,4,8],[6,9,7,8],[5,8,2,15],[0,8,1,13],[6,11,7,4],[5,4,2,12],[1,4,0,12],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w9,w2,w93,w1,w0,w3,w4,w5],[[39],[516],[9,8],[11,4],[7],[504,23,516],[1,0],[10,33],[8,9],[4,11],[10,6,43],[10,33],[10,1,0],[8,15],[4,19],[500,6,516],[2],[0,41],[12,8,4],[9,8],[8,15],[8,1,0],[11,4],[4,12],[4,0,1],[501,6,23],[6,0,1],[1,0]]),
([w87,w2,w1,w0,w3,w4,w5],[[10,532,39,508,552],[9,501,507,510,8],[11,501,506,5000,4],[504],[2,557,5],[0,505,31,502],[8,510,9],[4,14,11,10],[20,10,613,501],[2,10,5,33],[0,10,1,14],[12,13,4,8],[20,9,657,8],[5,8,2,15],[0,8,1,13],[501,20,613],[5,4,2,12],[1,4,0,12],[2,557,5],[1,630,0,20],[1,2,0,17]]),
([w9,w46,w2,w1,w0,w3,w4,w5],[[516,535],[39],[9,8],[11,4],[7],[5,508,504],[1,0],[33],[8,15],[4,12],[6,503,501],[2],[1,0],[8,9],[4,11],[10,6,43],[10,5,70],[10,1,0],[12,8,4],[9,8],[8,15],[8,1,0],[11,4],[4,12],[4,0,1],[6,5],[6,0,1],[5,0,1]]),
([w9,w2,w7,w1,w0,w3,w4,w5],[[3],[501,5000],[13,507,5000],[510,12],[7],[2,23],[1,0],[14,10],[509,10,13],[14,10],[10,6,43],[10,5,2],[10,1,0],[8],[4],[6,503,501],[5,2],[0,512,522],[40,12,13],[6,16],[5,2],[0,1],[6,12,18],[5,2],[1,0],[2,6,5],[6,0,1],[2,0,1]]),
([w9,w2,w19,w1,w0,w3,w4,w5],[[3],[504,5000,501],[9,8],[11,4],[7],[5,23],[1,0],[10,33],[8,9],[4,11],[10,6,43],[10,5,33],[10,1,0],[15],[4,19],[6,16],[2],[0,41],[12,8,4],[9,8],[46,5,8],[8,1,0],[11,4],[4,12],[4,0,1],[510,6,5],[6,0,1],[5,0,1]]),
([w9,w2,w1,w24,w0,w3,w4,w5],[[3],[9,8],[504,5000,501],[11,4],[7],[5,508,504],[1,0],[8,9],[10,500],[4,11],[10,6,43],[10,5,33],[10,1,0],[8,15],[13,8],[9,8],[8,15],[8,1,0],[12],[6,18],[2],[1,0],[11,4],[54,5,4],[4,0,1],[6,5],[6,0,1],[5,0,1]]),
([w9,w2,w1,w0,w6,w4,w5],[[503],[9,501,7,510,8],[11,501,7,5000,4],[6,7,516,500],[2,7,516,501],[1,7,0,21],[8,510,9],[4,14,11,10],[500,10,6,501],[2,10,516],[0,10,1,14],[12,13,4,8],[6,8,16,25],[510,8,15],[0,8,1,13],[6,4,18,12],[4,2,12,516],[1,4,0,12],[503],[1,6,0,38],[1,2,0,17]]),
([w2,w1,w0,w6,w3,w4,w5,w52],[[8,9],[4,11],[14,29],[7,29,14],[2,29,14],[61,14,1],[3],[12,8,4],[8,25],[9,8],[8,2,15],[8,1,13],[8,9],[4,12],[11,4],[4,2,12],[4,12],[4,11],[6],[5],[1,502,505],[504,502],[583,7],[7,21],[7,21],[2,17],[2,17],[0]]),
([w2,w1,w0,w124,w3,w4,w5],[[8,29,9,10],[4,14,11,10],[551,552,29],[7,10,588,512],[2,10,5,29],[551,1,502],[12,13,4,8],[620,8,32],[620,9,8],[5,8,2,15],[551,1,502],[616,4,12],[616,11,4],[5,4,2,12],[1,4,641,12],[502],[2,504,5,508],[1,551,31],[2,7,5,665],[1,7,31,551],[1,2,41,17]]),
([w2,w1,w0,w123,w3,w4,w5],[[8,29,9,10],[4,14,11,10],[522,543,29],[500,29,10],[2,10,5,29],[0,10,1,14],[12,13,4,8],[562,9,8],[6,9,16,8],[5,8,2,15],[0,8,1,13],[619,11,4],[6,11,18,4],[5,4,2,12],[1,4,0,12],[502],[2,504,23,508],[1,522,0],[2,501,6,611],[1,6,0,522],[1,2,0,17]]),
([w39,w2,w1,w0,w6,w3,w4,w5],[[3],[8,9],[4,11],[502,504],[7,503,501],[2,508,504],[1],[8,9],[4,11],[14,29],[7,29,14],[2,29,14],[0,14,74],[12,8,4],[8,25],[9,8],[8,2,15],[8,13],[4,12],[11,4],[4,2,12],[4,0,12],[6],[5],[505,0,502],[604,7],[7,0,21],[2,0,17]]),
([w2,w7,w1,w23,w0,w3,w4,w5],[[509],[509,10,13],[3],[12,10],[7,6],[10,5,2],[10,1,0],[9],[596],[11],[6,7],[5,2],[0,525,684],[506,13,596],[40,12,13],[6,7],[5,2],[0,1],[12,506,579],[20,7],[23,2],[0,1],[6,7],[5,2],[1,0],[7,6],[7,0,1],[2,0,1]]),
([w2,w1,w23,w0,w3,w4,w5],[[571,579,55,9],[642],[12,575,11],[7,10,6,585],[2,10,5,660],[0,10,1,47],[506,575,629,579],[12,13,11,9],[6,9,7,27],[5,9,2,34],[0,9,1,13],[12,575,11],[20,501,7,503],[23,504,2,508],[0,505,1,502],[6,11,7,12],[5,11,2,12],[1,11,0,12],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w17,w2,w7,w1,w0,w3,w4,w5],[[10],[574],[574],[649],[6,7],[5,2],[0,541,518],[3,509],[3,14],[3,22],[7,3,6],[2,3,5],[3,1,0],[9],[11],[6,7],[5,2],[0,525,561],[40,12,13],[6,7],[5,2],[0,1],[6,7],[5,2],[1,0],[7,6],[7,0,1],[2,0,1]]),
([w2,w35,w7,w1,w0,w3,w4,w5],[[3,509],[3,10],[3,10],[3,10],[10,3],[10,3],[3,1,0],[576],[576],[655],[7],[2,549,5000],[0,541,518],[9],[11],[527,501],[5,2],[0,615],[40,12,13],[6,16],[5,2],[0,1],[6,12,18],[5,2],[1,0],[2,6,5],[6,0,1],[2,0,1]]),
([w2,w35,w1,w0,w3,w4,w5],[[500,3,501],[15,3,9,10],[12,3,11,10],[20,10,6,3],[2,10,5,3],[0,3,1,14],[501,576],[501,554,4],[501,7],[2,504,501,508,5000],[0,505,501,502],[12,13,11,9],[6,9,16,35],[5,9,2,15],[0,9,1,13],[6,11,18,12],[5,11,2,12],[1,11,0,12],[2,501,6,527],[1,6,0,20],[1,2,0,17]]),
([w28,w2,w7,w1,w0,w3,w4,w5],[[10,3],[637],[13,35],[602,12],[6],[2,5],[1,0],[3,10],[3,10],[3,10],[7,3,10],[10,3],[3,1,0],[9],[11],[501,7,527],[5,2],[0,686],[40,12,13],[13,7,35],[5,2],[0,1],[510,7,12],[5,2],[1,0],[7,5,2],[7,0,1],[2,0,1]]),
([w28,w2,w1,w0,w3,w4,w5],[[10,500,3,501],[9,577,35,627],[11,577,12],[501,6],[2,504,5,508],[1,505,0,502],[15,3,9,10],[12,3,11,10],[7,10,527,501],[2,10,5,3],[0,3,1,14],[12,13,11,9],[602,9,35],[5,9,2,15],[0,9,1,13],[577,11,12],[5,11,2,12],[1,11,0,12],[2,7,5,662],[1,7,0,21],[1,2,0,17]]),
([w2,w7,w1,w0,w3,w4,w10],[[512,3,525,10],[691,3,13,10],[12,3,524,525],[7,10,6,3],[2,10,5,3],[0,3,1,10],[524],[531],[6,7,608],[5,5000,2,582],[518],[524,531],[6,13,7,35],[5,13,2,37],[0,524,1,518],[6,7,12,524],[5,5000,2,12,524],[1,531,0,518],[2,7,5,6],[1,6,0,7],[1,5,0,2]]),
([w2,w1,w0,w3,w4,w10],[[531,32,13],[524,12,512,3],[512,3,10],[512,3,10],[502,0,1],[524,12,28],[531,13,32],[531,13,37],[524,518],[524,28,12],[524,50,12],[524,531],[2,7,582,5,608],[502,1,0],[502,1,0]]),
([w2,w7,w1,w14,w3,w4,w5],[[19,3,11,10],[509,3,13,10],[12,3,22,510],[509,10,6,3],[2,10,5,3],[0,3,1,14],[506],[12,11,507,545,527],[6,11,527,510],[5,11,2,19],[0,11,28,511],[12,13,545,510],[6,13,16,35],[5,13,2,37],[0,624,1,13],[506],[2,513,24,12],[1,518,0,12],[2,510,6,527],[1,6,0,38],[1,2,0,17]]),
([w2,w7,w1,w0,w6,w3,w4,w5],[[3,10],[3,10],[3,10],[10,3],[7,3,10],[10,3],[3,1,0],[8],[4],[504],[501,7,503],[504,2,508],[0,520],[40,12,13],[13,507],[13,7,35],[13,2,37],[0,1],[513,12],[510,7,12],[513,2,12],[1,0],[6],[5],[1,0],[549,7],[7,0,1],[2,0,1]]),
([w2,w12,w1,w36,w0,w3,w4,w5],[[501,30],[15,9],[3],[4,11],[20,6],[2,5],[0,1],[27],[580],[11,4],[16],[2,26],[0,31],[15,9],[12,9,4],[45,6,9],[9,2,5],[9,1,0],[12,4],[20,6],[2,5],[0,1],[11,4],[4,2,5],[4,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w2,w1,w36,w0,w3,w4,w5],[[15,539,9],[517,501],[4,30,11,593],[20,587,6],[2,39,5,30],[0,30,1,39],[539,15,9],[12,13,4,9],[6,9,16,27],[5,9,2,15],[0,9,1,13],[12,4,506,5000],[20,507,6,543,552],[2,504,5,508],[0,505,1,502],[6,11,18,4],[5,4,2,12],[1,4,0,12],[2,5,6,587],[1,6,0,20],[1,2,0,17]]),
([w69,w2,w19,w1,w0,w3,w4,w5],[[3],[600],[8,9],[4,11],[7,6],[23,5],[0,1],[500,33,504],[8,9],[4,11],[7,6],[23,5],[0,1],[15],[4,19],[7,16],[2],[0,41],[12,8,4],[9,8],[46,5,8],[8,1,0],[11,4],[4,12],[4,0,1],[7,6],[7,0,1],[5,0,1]]),
([w27,w2,w19,w1,w0,w3,w4,w5],[[3,10],[573],[13,8],[4],[6,7],[5,24],[1,0],[3,33],[8,9],[3,10],[7,3,10],[10,3],[3,1,0],[37],[504,19],[7,16],[26],[0,41],[13,8],[9,8],[46,5,8],[8,1,0],[6,7],[5,24],[1,0],[7,6],[7,0,1],[5,0,1]]),
([w27,w2,w1,w0,w3,w4,w5],[[3,500,10],[13,564,8,573],[504],[6,501,7,503],[5,646,24,573],[1,505,0,502],[8,3,9,10],[19,3,51,10],[7,10,6,3],[23,10,5,3],[0,3,1,14],[659,13,8],[6,9,7,8],[5,8,26,37],[0,8,1,13],[6,19,7,44],[5,606,24],[1,19,0,28],[7,5,6,606],[1,7,0,21],[1,5,0,23]]),
([w2,w104,w1,w0,w3,w4,w5],[[500,3,30,504],[8,3,9,10],[4,3,11,10],[7,10,6,3],[2,10,5,3],[0,3,1,14],[504,521,25],[4,504,506,44],[504,601],[504,26],[0,505,504,502],[12,13,4,8],[6,9,7,8],[5,8,2,15],[0,8,1,13],[6,11,7,4],[5,4,2,12],[1,4,0,12],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w45,w2,w19,w1,w0,w3,w4,w5],[[10,3],[654],[9,8],[11,4],[7],[568,5],[1,0],[3,33],[8,9],[3,11,4],[10,3],[10,3],[3,1,0],[15],[4,19],[504,16],[2],[0,41],[12,8,4],[9,8],[46,5,8],[8,1,0],[11,4],[4,12],[4,0,1],[504,5,16],[1,0],[5,0,1]]),
([w45,w2,w1,w0,w3,w4,w5],[[10,500,3,501],[9,568,8],[11,501,506,5000,4],[504],[2,568,5,572],[1,505,0,502],[8,3,9,10],[4,3,11,10],[501,16,609],[2,10,5,3],[0,3,1,14],[12,13,4,8],[568,9,8],[5,8,2,15],[0,8,1,13],[16,11,632,4],[5,4,2,12],[1,4,0,12],[2,673,5],[1,16,0,609,622],[1,2,0,17]]),
([w2,w12,w1,w24,w0,w3,w4,w5],[[3,30],[3,9,10],[3,22],[3,11,4],[10,3],[10,3],[3,1,0],[8],[504,5000,501],[11,4],[7],[5,26],[0,31],[9,15],[13,9],[45,6,9],[9,15],[9,1,0],[12],[6,18],[2],[1,0],[11,4],[54,5,4],[4,0,1],[513,6],[6,0,1],[5,0,1]]),
([w2,w12,w1,w0,w6,w4,w5],[[7,3,30,501],[15,3,9,10],[4,3,11,10],[20,10,6,3],[2,10,534,513],[0,3,1,14],[503],[11,501,7,5000,4],[6,7,507,521,534],[2,7,534,501],[0,7,31,21],[12,13,4,9],[6,9,521,501],[521,9,15],[0,9,1,13],[6,4,18,12],[513,2,534],[1,4,0,12],[503],[1,6,0,20],[1,2,0,17]]),
([w2,w1,w14,w0,w25,w3,w4,w5],[[8,9],[509,501],[19,11],[3],[509,6],[2,5],[0,1],[9,8],[13,8],[15,8],[9,8],[8,2,5],[8,1,0],[36],[597],[18],[2,24],[1,0],[19,11],[53,6,11],[11,2,5],[11,0,1],[506,6,597],[2,5],[538,0,541],[2,6,5],[6,0,1],[2,0,1]]),
([w2,w1,w0,w25,w3,w4,w5],[[8,22,9,598],[19,563,11],[643,501],[590,586,57,6],[2,509,22,5000,5],[0,22,1,618],[13,11,8,563],[15,507,8,5000],[6,9,16,8],[5,8,2,15],[0,8,1,13],[563,19,11],[6,11,18,36],[5,11,2,19],[1,11,0,28],[563,586],[2,504,5,508],[618,0,525],[2,5,6,586],[1,6,0,38],[1,2,0,17]]),
([w66,w2,w1,w0,w3,w4,w5],[[3,500,10,513],[504],[12,564,4],[6,501,7,503],[5,564,26,628],[0,505,1,502],[15,3,34,10],[4,3,11,10],[7,10,6,3],[23,10,5,3],[0,3,1,14],[12,564,4],[6,15,7,25],[5,605,26],[0,15,1,52],[6,11,7,4],[5,4,24,12],[1,4,0,12],[513,5,605],[1,7,0,21],[1,5,0,23]]),
([w2,w1,w114,w0,w3,w4,w5],[[8,3,9,10],[500,3,22,504],[4,3,11,10],[7,10,6,3],[2,10,5,3],[0,3,1,14],[504,507,513,25],[513,13,8],[6,9,7,8],[5,8,2,15],[0,8,1,13],[504,523,12],[504,595],[504,24],[1,505,0,502],[6,11,7,4],[5,4,2,19],[1,4,0,28],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w44,w2,w1,w24,w0,w3,w4,w5],[[10,3],[9,8],[638],[11,4],[7],[565,5],[0,31],[8,9],[3,22],[3,11,4],[10,3],[10,3],[3,1,0],[8,15],[13,8],[9,8],[8,15],[8,1,0],[19],[504,18],[2],[1,0],[11,4],[54,5,4],[4,0,1],[504,5,18],[1,0],[5,0,1]]),
([w44,w2,w1,w0,w3,w4,w5],[[10,500,3,501],[9,501,507,510,8],[11,565,4],[504],[2,565,5,572],[0,505,31,502],[8,3,9,10],[4,3,11,10],[20,10,18,3],[2,10,5,3],[0,3,1,14],[510,13,8],[18,9,650,8],[5,8,2,15],[0,8,1,13],[565,11,4],[5,4,2,19],[1,4,0,28],[2,672,5],[1,18,0,20],[1,2,0,17]]),
([w2,w1,w14,w0,w6,w4,w5],[[8,3,9,10],[7,3,22,501],[19,3,11,10],[590,10,6,3],[2,10,540,5000],[0,3,1,14],[501,7,510,8],[510,13,8],[6,8,16,25],[510,8,15],[0,8,1,13],[503],[6,7,506,523,540],[2,7,540,501],[1,7,0,21],[6,11,523,501],[523,11,19],[1,11,0,28],[503],[1,6,0,38],[1,2,0,17]]),
([w2,w1,w0,w6,w3,w26,w4,w5],[[8,9],[3,11,4],[504,3],[7,3,501],[10],[2,3,504],[3,1,0],[12,8,4],[8,25],[9,8],[8,9],[8,2,15],[8,1,0],[4,12],[11,4],[4,11],[4,2,12],[4,0,1],[6],[603],[5],[1,0],[7,535],[535,7],[7,0,1],[2,508,610],[520,0],[2,0,1]]),
([w2,w1,w0,w3,w26,w4,w5],[[8,3,9,30],[4,3,11,22],[7,610,6],[516,504],[2,535,5],[0,3,1,29],[12,13,4,8],[6,9,7,8],[8,507,9],[5,8,2,15],[0,8,1,13],[6,11,7,4],[4,506,11],[5,4,2,12],[1,4,0,12],[508,7,543,6,552],[2,7,5,6],[1,7,0,21],[2,535,5],[505,0,502],[1,2,0,17]]),
([w59,w2,w1,w0,w6,w3,w4,w5],[[10],[8,9],[4,11],[535],[7,535],[2,508,503],[0,1],[8,9],[3,11,4],[500,3,504],[7,3,501],[2,3,504],[3,1,0],[12,8,4],[8,25],[9,8],[8,2,15],[8,1,0],[4,12],[11,4],[4,2,12],[4,0,1],[20],[23],[1,0],[603,7],[7,0,1],[2,0,1]]),
([w15,w2,w1,w0,w3,w4,w5],[[3,500,10,513],[504],[12,4,506,513],[6,601,7,521],[5,658,2,521],[0,505,1,502],[25,3,521],[4,3,11,10],[7,10,6,3],[2,10,5,3],[0,3,1,14],[12,4,25,521],[6,676,7],[5,669,2],[0,25,1,521,621],[6,11,7,4],[5,4,2,12],[1,4,0,12],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w16,w2,w1,w0,w6,w3,w4,w5],[[3,10],[13,8],[4],[523],[584,7],[612,2],[0,520],[8,9],[3,10],[10,3],[7,3,10],[10,3],[3,1,0],[12,8,13],[8,25],[9,8],[8,2,15],[8,1,0],[504,12],[501,7,12],[504,2,12],[1,0],[6],[5],[1,0],[584,7],[7,0,1],[2,0,1]]),
([w16,w2,w1,w0,w3,w4,w5],[[3,500,10],[13,8,507],[504],[6,595,7,523],[5,647,2,523],[0,505,502,617],[8,3,9,10],[12,3,523],[7,10,6,3],[2,10,5,3],[0,3,1,14],[12,13,44,8],[6,9,7,8],[5,8,2,15],[0,8,1,13],[6,612,7],[5,584,2],[1,44,0,12],[2,7,5,6],[1,7,0,21],[1,2,0,17]]),
([w2,w1,w0,w6,w3,w4,w5,w141],[[8,9],[3,11,4],[10,3],[7,3,10],[10,3],[3,14],[10,3],[12,8,4],[8,25],[9,8],[8,2,15],[8,13],[8,13],[4,12],[11,4],[4,2,12],[4,0,12],[4,12],[20],[23],[520,502],[520],[667,7],[7,0,21],[7,21],[2,0,17],[2,17],[1]]),
([w2,w1,w0,w122,w3,w4,w5],[[8,3,9,10],[4,3,11,10],[500,3,512,29],[512,3,10],[2,10,56,3],[553,1,502],[12,13,4,8],[622,9,8],[6,9,16,8],[23,8,2,15],[553,1,502],[688,11,4],[6,11,18,4],[56,4,2,12],[1,4,645,12],[502],[2,553,23,572],[1,553,31],[2,663,23],[1,6,31,553],[1,2,41,17]])]
noncomputable def stopD6 : List StD := [
([w2,w1,w0,w3,w128,w4,w5],[[8,30,3],[3,11,4],[7,3,16],[507,3,10],[2,3,26],[3,1,0],[12,8,4],[15,8],[8,25],[8,2,15],[8,1,0],[11,4],[4,11],[4,2,12],[4,0,1],[7,16],[7,16],[7,0,1],[2,26],[505,0,502],[2,0,1]]),
([w17,w2,w32,w1,w3,w4,w5],[[49],[505],[62],[6,4,7],[4,2,5],[4,28],[3,11,12],[3,9,14],[7,3,6],[2,3,5],[3,1,0],[12,9,11],[11,12],[11,12],[11,0,1],[9,7,6],[9,2,5],[9,1,0],[7,6],[7,0,1],[2,0,1]]),
([w17,w1,w23,w0,w3,w4,w5],[[55],[505],[49],[10,7,6],[10,2,5],[10,47],[3,9,14],[12,9,11],[9,7,6],[9,2,5],[9,1,0],[3,11,12],[14,3],[14,3],[3,1,0],[11,7,6],[11,2,5],[11,0,1],[7,6],[7,0,1],[2,0,1]]),
([w8,w31,w2,w0,w3,w4,w5],[[9,505,8],[10],[11,4],[6,7],[5,15,58],[0,52,15],[3,9,42],[12,9,4],[9,7,6],[9,2,5],[9,1,0],[3,11,4],[7,3,6],[23,3,5],[3,1,0],[11,4],[4,12],[4,0,1],[7,6],[7,0,1],[5,0,1]]),
([w8,w2,w34,w1,w0,w4,w5],[[10],[6,7],[8],[11,4],[5,2],[0,690],[7,3,6],[3,9,42],[3,11,4],[2,3,5],[3,1,0],[9,7,6],[11,4],[7,6],[7,0,1],[12,9,4],[9,2,5],[9,1,0],[4,2,5],[4,0,1],[2,0,1]]),
([w30,w2,w1,w0,w3,w4,w11],[[39],[32],[11,4],[7],[2,5000],[689],[3,9,14],[3,11,4],[14,3],[2,3,5],[3,10,0],[12,9,4],[9,16,6],[9,2,5],[9,1,0],[11,4],[4,2,5],[11,4],[2,6,5],[6,0,1],[5,2]]),
([w2,w96,w1,w0,w3,w4,w5],[[3,10],[8,9],[3,10],[7,3,10],[10,3],[3,1,0],[13,8],[4],[6,7],[2,5,24],[1,0],[13,8],[9,8],[8,26,5],[8,1,0],[6,7],[5,24],[1,0],[7,6],[7,0,1],[5,0,1]]),
([w2,w34,w1,w0,w4,w5],[[7,10,6,3],[8,3,9,10],[4,3,11,10],[2,10,5,3],[0,3,1,14],[9,6,8,7],[11,6,4,7],[2,7,5,6],[1,7,0,21],[12,13,4,8],[5,8,2,15],[0,8,1,13],[5,4,2,12],[1,4,0,12],[1,2,0,17]]),
([w2,w33,w1,w0,w3,w4,w11],[[14,3],[3,9,14],[3,11,4],[7,3,14],[2,3,5],[3,10,0],[9,32,27],[4,12],[6],[2,5],[1,0],[12,9,4],[9,7,27],[9,2,5],[9,1,0],[11,4],[4,2,5],[11,4],[7,5,2],[1,7,0],[5,2]]),
([w73,w2,w1,w0,w3,w4,w5],[[3,10],[13,8],[4],[6,7],[5,2],[0,502,505],[8,9],[3,10],[7,3,10],[10,3],[3,1,0],[12,8,13],[9,8],[8,2,5],[8,1,0],[6,7],[5,2],[1,0],[7,6],[7,0,1],[2,0,1]]),
([w8,w9,w1,w0,w3,w4,w11],[[3,526],[32],[11,4],[6,76,14],[5,2],[10],[3,64,9],[3,4,11],[7],[2,3,23],[3,0,1],[12,9,4],[9,16,6],[9,2,5],[9,1,0],[11,4],[4,2,5],[11,4],[2,6,5],[6,0,1],[5,2]]),
([w2,w1,w0,w6,w3,w4,w11],[[3,9,14],[3,11,4],[14,3],[7,3,14],[2,3,14],[3,10,0],[12,9,4],[9,526],[9,7,32],[9,2,34],[9,1,8],[4,12],[11,4],[4,2,12],[11,4],[6],[5],[1,0],[569,7],[1,7,0],[1,2,0]]),
([w2,w1,w0,w116,w3,w4,w5],[[8,9],[3,11,4],[3,10,22],[7,3,6],[2,3,5],[3,1,0],[13,8],[9,8],[9,8],[8,2,5],[8,1,0],[11,4],[11,4],[4,2,5],[4,0,1],[6,7],[5,2],[1,0],[7,6],[7,0,1],[2,0,1]]),
([w65,w2,w1,w0,w3,w4,w5],[[10],[8],[11,4],[6,7],[2,5,506],[0,502,505],[3,9,15],[3,11,4],[7,3,6],[23,3,5],[3,1,0],[12,9,4],[9,7,6],[9,15],[9,1,0],[11,4],[4,12],[4,0,1],[7,6],[7,0,1],[5,0,1]]),
([w2,w1,w0,w3,w126,w4,w5],[[3,9,30],[3,11,4],[7,3,59],[10,3,507],[2,3,72],[3,1,0],[12,9,4],[9,7,27],[9,25],[9,2,34],[9,1,0],[11,4],[11,4],[4,2,12],[4,0,1],[508,7,6],[7,670],[7,0,1],[503,2,5],[1,0],[2,0,1]]),
([w57,w2,w1,w0,w3,w4,w5],[[10],[8],[11,4],[6,7],[5,2],[0,502,505],[3,9,30],[3,11,4],[7,3,6],[2,3,5],[3,1,0],[12,9,4],[9,7,6],[9,2,5],[9,1,0],[11,4],[4,2,5],[4,0,1],[7,6],[7,0,1],[2,0,1]]),
([w15,w8,w2,w0,w3,w4,w5],[[9,500],[3,9,42],[12,9,4],[9,7,6],[9,2,5],[9,1,0],[10],[11,4],[6,7],[5,2],[0,25],[3,11,4],[7,3,6],[2,3,5],[3,1,0],[11,4],[4,2,5],[4,0,1],[7,6],[7,0,1],[2,0,1]]),
([w2,w12,w1,w0,w3,w4,w38],[[3,30],[3,9,14],[3,47],[14,3],[2,3,5],[3,1,10],[8],[12,4],[7],[2,26],[0,31],[12,9,4],[45,6,9],[9,2,5],[0,9,1],[6,4,18],[4,2,5],[4,0,11],[2,6,5],[6,0,1],[2,0,1]]),
([w2,w1,w0,w6,w3,w4,w38],[[8,9],[3,47],[14,3],[7,3,14],[2,3,14],[3,1,10],[12,8,4],[8,25],[9,8],[8,2,15],[8,9],[4,12],[19,4],[4,2,12],[4,0,11],[6],[5],[1,0],[581,7],[7,0,1],[2,0,1]]),
([w2,w1,w110,w0,w3,w4,w5],[[3,9,14],[3,30],[3,36,4],[14,3],[2,3,5],[3,1,0],[13,9],[12,9,4],[9,27],[9,2,5],[9,1,0],[12,4],[6,18],[2,26],[0,31],[6,4,18],[4,2,5],[4,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w2,w1,w0,w3,w130,w4,w5],[[8,9],[3,22],[7,3,14],[14,3],[2,3,14],[3,1,0],[12,8,4],[9,8],[8,9],[8,2,15],[8,1,0],[19,4],[4,12],[4,2,12],[4,0,1],[7,18],[7,18],[7,0,1],[2,24],[1,0],[2,0,1]]),
([w13,w7,w1,w23,w3,w4,w5],[[11,10,12],[12,10],[3,10,12],[10,7,6],[10,2,5],[10,0,1],[9],[48],[11,7,6],[11,2,5],[11,525],[3,14],[6,7],[5,2],[0,1],[14,3],[14,3],[3,1,0],[7,6],[7,0,1],[2,0,1]]),
([w68,w2,w1,w0,w3,w4,w5],[[10],[9,8],[4],[6,7],[2,5,23],[1,0],[8,9],[3,11,19],[7,3,6],[14,3],[3,1,0],[13,8],[9,8],[8,26,5],[8,1,0],[11,7,6],[11,24,5],[11,0,1],[7,6],[7,0,1],[5,0,1]]),
([w58,w2,w1,w0,w3,w4,w5],[[10],[9,8],[4],[6,7],[5,2],[0,502,505],[8,9],[3,11,12],[7,3,6],[2,3,5],[3,1,0],[12,8,11],[9,8],[8,2,5],[8,1,0],[11,7,6],[11,2,5],[11,0,1],[7,6],[7,0,1],[2,0,1]]),
([w16,w13,w2,w1,w3,w4,w5],[[11,500],[3,11,48],[13,8],[11,7,6],[11,2,5],[11,677],[10],[9,8],[6,7],[5,2],[1,0],[8,9],[7,3,6],[2,3,5],[3,1,0],[9,8],[8,2,5],[8,1,0],[7,6],[7,0,1],[2,0,1]]),
([w2,w1,w112,w0,w3,w4,w5],[[15,9],[10,30],[4,11],[10,6,20],[10,26,2],[10,1,0],[9,34],[12,9,4],[9,16,6],[9,2,15],[9,1,0],[11,4],[20,6],[2,26],[0,31],[11,4],[4,2,12],[4,0,1],[2,6,26],[6,0,1],[2,0,1]]),
([w84,w2,w1,w0,w3,w4,w5],[[3,10],[8],[4],[6,7],[2,5,500],[0,502,505],[3,10],[3,10],[7,3,10],[10,3],[3,1,0],[12,15,13],[6,7],[5,15,13],[0,1],[6,7],[5,12,24],[1,0],[7,6],[7,0,1],[5,0,1]]),
([w31,w2,w7,w0,w3,w4,w5],[[3,10],[13,506],[12,40,13],[6,7],[2,5,13],[0,1],[3,10],[3,10],[7,3,10],[10,3],[3,1,0],[4],[6,7],[5,15,58],[0,52,15],[6,7],[5,12,24],[1,0],[7,6],[7,0,1],[5,0,1]]),
([w76,w2,w1,w0,w3,w4,w5],[[3,14],[8],[11,12,4],[6,16],[2,26],[0,1],[3,9,10],[3,10],[10,3],[10,3],[3,1,0],[12,9,4],[9,16,6],[9,2,5],[9,1,0],[6,4,18],[4,2,5],[4,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w47,w2,w1,w0,w6,w3,w5],[[3,10],[13,8],[4],[2,24,5],[2,7,503],[2,17],[8,9],[3,10],[10,3],[7,3,10],[3,1,0],[12,8,13],[8,26,5],[9,8],[8,1,0],[5,12,24],[19,7,12],[1,0],[6],[5,0,1],[7,0,1]]),
([w86,w2,w1,w0,w3,w4,w5],[[3,10],[13,8],[4],[6,7],[5,2],[0,502,505],[8,9],[3,10],[7,3,10],[10,3],[3,1,0],[12,8,13],[9,8],[8,2,5],[8,1,0],[6,7],[5,2],[1,0],[7,6],[7,0,1],[2,0,1]]),
([w79,w2,w1,w0,w3,w4,w5],[[3,10],[13,8],[4],[6,7],[2,5,23],[1,0],[8,9],[3,10],[7,3,10],[10,3],[3,1,0],[13,8],[9,8],[8,15],[8,1,0],[6,7],[5,19,23],[1,0],[7,6],[7,0,1],[5,0,1]]),
([w9,w46,w2,w1,w0,w6,w5],[[7,508],[39],[9,8],[11,4],[7,508],[7,0,1],[33],[8,2,15],[4,2,12],[6,503,2],[2,0,1],[8,9],[4,11],[10,6,71],[10,1,0],[12,8,4],[8,16,6],[8,1,0],[4,12],[4,0,1],[6,0,1]]),
([w2,w1,w107,w0,w3,w4,w5],[[8,10,13],[3,10,14],[4,10,14],[7,6],[10,5,2],[10,1,0],[13,8],[12,8,4],[6,8,7],[8,2,5],[8,1,0],[507,4,11],[6,7],[5,2],[1,0],[6,4,7],[4,2,5],[4,0,1],[7,6],[7,0,1],[2,0,1]]),
([w2,w1,w108,w0,w3,w4,w5],[[15,9],[3,30,10],[4,11],[10,6,20],[10,5,30],[10,1,0],[9,15],[12,9,4],[9,25],[9,15],[9,1,0],[11,4],[6,20],[5,26],[1,0],[11,4],[4,12],[4,0,1],[513,6],[6,0,1],[5,0,1]]),
([w2,w1,w0,w49,w3,w4,w5],[[8,9],[14,11,10],[3,22,10],[10,6,22],[10,5,22],[10,1,0],[12,8,11],[9,8],[9,8],[8,15],[8,1,0],[11,12],[11,12],[11,12],[11,0,1],[6,20],[5,24],[1,0],[6,5],[6,0,1],[5,0,1]]),
([w9,w1,w0,w50,w3,w4,w5],[[9,8],[11,4],[3,10,503],[7],[5,22,78],[1,0],[13,8],[8,9],[9,8],[8,15],[8,1,0],[4,11],[11,4],[4,24,5],[4,0,1],[10,6,43],[10,5,2],[10,0,14],[6,5],[6,0,1],[5,0,1]]),
([w9,w2,w1,w24,w0,w6,w5],[[3],[9,8],[7,5000,2],[11,4],[7,508],[7,0,1],[8,9],[10,2],[4,11],[10,6,59],[10,1,0],[8,2,15],[13,8],[8,16,6],[8,1,0],[12],[6,18],[2,0,1],[4,18,6],[4,0,1],[6,0,1]]),
([w64,w2,w1,w0,w3,w4,w5],[[3,14],[8,9],[4,11],[7,6,21],[2,5,17],[0,1],[8,9],[3,11,4],[7,3,14],[2,3,14],[3,1,0],[12,8,4],[9,8],[8,2,15],[8,1,0],[11,4],[4,2,12],[4,0,1],[7,666],[7,0,1],[2,0,1]]),
([w2,w1,w0,w121,w3,w4,w5],[[8,9],[3,11,4],[14,3],[7,3,6],[2,3,5],[3,14],[12,8,4],[8,9],[9,8],[8,2,5],[8,13],[4,11],[11,4],[4,2,5],[4,0,12],[7,6],[2,5],[1,502,0],[7,6],[7,0,21],[2,0,17]]),
([w7,w1,w22,w0,w3,w4,w5],[[9],[3,10],[11],[6,585,501],[5,2],[0,680],[3,10],[40,12,13],[6,16],[5,2],[0,1],[3,10],[10,3],[10,3],[3,1,0],[6,12,18],[5,2],[1,0],[2,6,5],[6,0,1],[2,0,1]]),
([w29,w2,w7,w1,w0,w4,w5],[[7,3,10],[6,7],[6,7],[6,7],[7,6],[7,0,1],[3,10],[3,10],[3,10],[10,3],[3,1,0],[8],[4],[5,2],[0,681],[40,12,13],[5,2],[0,1],[5,2],[1,0],[2,0,1]]),
([w2,w35,w1,w0,w3,w4,w10],[[3,512],[3,10],[3,10],[10,3],[10,3],[3,10],[32],[50],[7],[2,5000],[685],[12,28],[6,16],[5,2],[0,1],[6,12,18],[5,2],[1,0],[2,6,5],[6,0,1],[5,2]]),
([w2,w1,w22,w0,w3,w4,w5],[[15,9],[3],[12,11],[20,6],[2,5],[0,1],[15,9],[12,9,11],[9,16,6],[9,2,5],[9,1,0],[12,11],[20,6],[2,5],[0,1],[11,12],[11,2,5],[11,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w1,w22,w0,w3,w4,w5],[[3,15,10,9],[12,13,11,9],[6,9,16,27],[5,9,2,15],[0,9,1,13],[12,3,11,10],[20,10,6,3],[2,10,5,3],[0,3,1,14],[6,11,18,12],[5,11,2,12],[1,11,0,12],[2,501,6,585],[1,6,0,20],[1,2,0,17]]),
([w29,w2,w1,w0,w4,w5],[[10,7,3,6],[9,6,8,7],[11,6,4,7],[2,7,5,6],[1,7,0,21],[8,3,9,10],[4,3,11,10],[2,10,5,3],[0,3,1,14],[12,13,4,8],[5,8,2,15],[0,8,1,13],[5,4,2,12],[1,4,0,12],[1,2,0,17]]),
([w28,w2,w1,w0,w3,w4,w10],[[10,3],[13,32,35],[28,12],[6],[2,5],[1,0],[3,10],[3,10],[7,3,10],[10,3],[3,10],[12,28],[13,7,35],[5,2],[0,1],[28,7,12],[5,2],[1,0],[7,5,2],[1,7,0],[5,2]]),
([w2,w99,w1,w0,w3,w4,w5],[[10],[3,9,15],[3,11,12],[7,3,6],[2,3,5],[3,1,0],[8,15,9],[4,19,11],[7,6],[2,5],[505,0,502],[12,9,11],[9,7,6],[9,2,5],[9,1,0],[11,7,6],[11,2,5],[11,0,1],[7,6],[7,0,1],[2,0,1]]),
([w2,w7,w1,w14,w3,w4,w10],[[3,10],[3,10],[3,22],[10,3],[10,3],[3,10],[32],[12,531],[6,69,28],[5,2],[11],[12,77,13],[6,16],[5,2],[0,1],[7],[2,12,24],[1,0],[2,6,5],[6,0,1],[5,2]]),
([w2,w1,w0,w6,w3,w4,w10],[[3,10],[3,10],[10,3],[7,3,10],[10,3],[3,10],[12,32,13],[13,531],[13,7,32],[13,2,37],[0,1],[28,12],[28,7,12],[50,2,12],[1,0],[6],[5],[1,0],[582,7],[1,7,0],[1,2,0]]),
([w2,w7,w1,w25,w3,w4,w5],[[22,11,19],[22,13,73],[3],[57,22,6],[2,5],[0,1],[8],[12,11,4],[11,36],[11,2,5],[11,28],[12,13,507],[6,16],[5,2],[0,1],[506,6,7],[2,5],[518,0,12],[2,6,5],[6,0,1],[2,0,1]]),
([w2,w1,w0,w3,w132,w4,w5],[[3,10],[3,10],[7,3,10],[14,3],[10,3],[3,1,0],[12,25,13],[13,7,35],[13,25],[13,2,37],[0,1],[68,12,7],[507,12,4],[63,12,2],[1,0],[508,7,6],[7,661],[7,0,1],[503,2,5],[1,0],[2,0,1]]),
([w60,w2,w1,w0,w3,w4,w5],[[3,10],[8],[4],[6,7],[5,2],[0,502,505],[3,10],[3,10],[7,3,10],[10,3],[3,1,0],[12,25,13],[6,7],[5,2],[0,1],[6,7],[5,2],[1,0],[7,6],[7,0,1],[2,0,1]]),
([w15,w2,w7,w0,w3,w4,w5],[[3,10],[13,506],[12,40,13],[6,7],[5,2],[0,1],[3,10],[3,10],[7,3,10],[10,3],[3,1,0],[4],[6,7],[5,2],[0,25],[6,7],[5,2],[1,0],[7,6],[7,0,1],[2,0,1]]),
([w2,w1,w109,w0,w3,w4,w5],[[3,9,14],[3,593],[3,66,12],[14,3],[2,3,5],[3,1,0],[13,9],[12,9,13],[9,16,6],[9,2,5],[9,1,0],[4],[6,18],[2,24],[0,502,505],[6,12,18],[5,2],[1,0],[2,6,5],[6,0,1],[2,0,1]]),
([w2,w1,w36,w0,w6,w4,w5],[[15,9],[3],[4,11],[20,6],[2,30,39],[0,1],[15,9],[12,9,4],[9,16,6],[9,2,15],[9,1,0],[12,4],[7,6,20],[7,508],[7,1,0],[4,12],[4,2,12],[4,0,1],[5],[6,0,1],[2,0,1]]),
([w2,w97,w1,w0,w3,w4,w5],[[3],[8,9],[19,11],[7,6],[10,5,22],[10,1,0],[15,506,8],[19,11],[501,7,503],[2,506,5],[505,0,502],[13,8],[9,8],[8,26,5],[8,1,0],[11,7,6],[11,24,5],[11,0,1],[7,6],[7,0,1],[5,0,1]]),
([w27,w2,w1,w0,w6,w3,w5],[[3,10],[13,8],[4],[2,24,5],[2,7,503],[2,0,1],[8,9],[3,10],[10,3],[7,3,10],[3,1,0],[13,8],[8,26,5],[9,8],[8,1,0],[5,24],[19,7,44],[1,0],[6],[5,0,1],[7,0,1]]),
([w2,w1,w111,w0,w3,w4,w5],[[8,9],[3],[4,11],[7,6],[2,5],[0,1],[8,9],[12,8,4],[9,8],[8,2,5],[8,1,0],[4,11],[7,6],[2,5],[0,1],[11,4],[4,2,5],[4,0,1],[7,6],[7,0,1],[2,0,1]]),
([w71,w2,w1,w0,w3,w4,w5],[[3,10],[13,8],[4],[6,7],[5,2],[1,0],[8,9],[3,10],[7,3,10],[10,3],[3,1,0],[13,8],[9,8],[8,2,5],[8,1,0],[6,7],[5,2],[1,0],[7,6],[7,0,1],[2,0,1]]),
([w2,w98,w1,w0,w3,w4,w5],[[10],[8,9],[3,11,4],[60,3,6],[2,3,5],[3,1,0],[15,8],[19,4],[504,6,7],[2,5],[505,0,502],[12,8,4],[9,8],[8,2,5],[8,1,0],[11,4],[4,2,5],[4,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w2,w100,w1,w0,w3,w4,w5],[[3,10],[8,9],[3,10],[7,3,10],[10,3],[3,1,0],[13,8],[4],[6,7],[2,5,631],[0,502,505],[12,8,13],[9,8],[8,15],[8,1,0],[6,7],[5,12,65],[1,0],[7,6],[7,0,1],[5,0,1]]),
([w2,w1,w0,w119,w3,w4,w5],[[8,9],[3,11,10],[3,22],[10,3],[10,3],[3,1,0],[13,8],[9,8],[9,8],[8,25],[8,1,0],[11,19],[11,53,6],[11,24,5],[11,0,1],[6,16],[5,24],[1,0],[510,6,5],[6,0,1],[5,0,1]]),
([w2,w102,w1,w0,w3,w4,w5],[[3,598],[3,67,15],[3,11,12],[20,3,6],[2,3,5],[3,1,0],[8],[12,11],[6,16],[2,26],[0,1],[12,11],[6,16],[5,2],[0,1],[11,12],[11,2,5],[11,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w2,w1,w0,w25,w6,w4,w5],[[8,9],[19,11],[3],[57,22,6],[2,22,5000],[0,1],[13,8],[15,8],[8,16,6],[8,2,15],[8,1,0],[19,11],[11,18,6],[11,2,19],[11,0,1],[7,6,20],[7,508],[7,0,21],[5],[6,0,1],[2,0,1]]),
([w2,w1,w0,w117,w3,w4,w5],[[8,9],[4,11],[3],[7,6],[2,5],[0,1],[13,8],[8,9],[9,8],[8,2,5],[8,1,0],[4,11],[11,4],[4,2,5],[4,0,1],[7,6],[2,5],[505,0,502],[7,6],[7,0,1],[2,0,1]]),
([w2,w94,w1,w0,w3,w4,w5],[[10],[8,9],[3,11,4],[20,3,6],[2,3,5],[3,1,0],[15,8],[12,19,4],[20,6],[2,5],[0,1],[13,8],[9,8],[8,2,5],[8,1,0],[11,4],[4,2,5],[4,0,1],[2,6,5],[6,0,1],[2,0,1]]),
([w40,w2,w1,w0,w6,w3,w4],[[0,3,10],[8,9],[4,11],[1,0],[7,0,1],[2,0,1],[8,9],[3,11,4],[14,3],[7,3,14],[2,3,14],[12,8,4],[8,25],[9,8],[8,2,15],[4,12],[11,4],[4,2,12],[6],[5],[664,7]]),
([w2,w106,w1,w0,w3,w4,w5],[[3,30],[8,30,3],[3,11,4],[7,3,6],[2,3,5],[3,1,0],[9],[4,11],[7,16],[2,26],[0,1],[12,8,4],[6,8,7],[8,2,5],[8,1,0],[11,4],[4,2,5],[4,0,1],[7,6],[7,0,1],[2,0,1]]),
([w2,w1,w115,w0,w3,w4,w5],[[8,9],[3,22],[3,22],[7,3,6],[2,3,5],[3,1,0],[8,9],[13,8],[9,8],[8,2,5],[8,1,0],[11],[7,18],[2,24],[1,0],[6,4,7],[4,2,5],[4,0,1],[7,6],[7,0,1],[2,0,1]]),
([w2,w1,w0,w3,w131,w26,w4],[[8,9],[3,11,4],[7,3,6],[3,1,0],[10],[2,3,5],[12,8,4],[9,8],[8,1,0],[8,9],[8,2,5],[11,4],[4,0,1],[4,11],[4,2,5],[7,0,1],[7,6],[7,6],[502],[2,0,1],[2,5]]),
([w40,w2,w1,w0,w3,w26,w4],[[0,3,1],[8,9],[4,11],[7,6],[505],[2,5],[8,9],[3,11,4],[7,3,6],[14],[2,3,5],[12,8,4],[9,8],[8,9],[8,2,5],[11,4],[4,11],[4,2,5],[7,6],[7,6],[2,5]]),
([w2,w1,w0,w6,w3,w4,w51],[[8,9],[3,10],[10,3],[7,3,10],[10,3],[3,10],[12,8,13],[8,25],[9,8],[8,2,15],[0,8,1],[28,12],[28,7,12],[50,2,12],[1,0],[6],[5],[1,0],[668,7],[1,7,0],[1,2,0]]),
([w2,w92,w1,w0,w3,w4,w5],[[3],[8,9],[12,11],[7,6],[10,5,2],[10,1,0],[25,8],[12,11],[20,506,7],[23,506,2],[0,1],[12,8,11],[9,8],[8,2,5],[8,1,0],[11,7,6],[11,2,5],[11,0,1],[7,6],[7,0,1],[2,0,1]]),
([w2,w105,w1,w0,w3,w4,w5],[[3,14],[8,9],[3,10],[7,3,10],[10,3],[3,1,0],[13],[4,12,44],[7,16],[2,26],[0,1],[12,8,44],[9,8],[8,2,5],[8,1,0],[6,7],[5,2],[1,0],[7,6],[7,0,1],[2,0,1]]),
([w16,w2,w1,w0,w3,w4,w51],[[3,10],[13,8],[28],[6,7],[5,2],[505],[8,9],[3,10],[7,3,10],[10,3],[3,10],[12,8,13],[9,8],[8,2,5],[0,8,1],[6,7],[5,2],[1,0],[7,6],[6,7],[5,2]])]
noncomputable def stopD5 : List StD := [
([w2,w34,w1,w0,w4,w11],[[7,3,6],[3,9,14],[3,11,4],[2,3,5],[3,10,0],[9,7,6],[11,4],[7,6],[6,7],[12,9,4],[9,2,5],[9,1,8],[4,2,5],[11,4],[5,2]]),
([w2,w1,w0,w3,w136,w11],[[3,9,14],[3,11,4],[14,3],[2,3,5],[3,10,0],[12,9,4],[9,16,6],[9,2,5],[9,1,0],[11,4],[11,4],[11,4],[2,6,7],[6,0,1],[5,2]]),
([w15,w2,w0,w3,w4,w11],[[3,9,14],[12,9,4],[9,7,6],[9,2,5],[9,1,8],[3,11,4],[7,3,6],[2,3,5],[3,10,0],[11,4],[4,2,5],[11,4],[7,6],[6,7],[5,2]]),
([w2,w1,w0,w49,w6,w5],[[8,9],[14,11,10],[3,7,10],[10,6,22],[10,1,0],[12,8,11],[9,8],[8,16,6],[8,1,0],[11,7,4],[11,12],[11,0,1],[7,24,6],[7,0,1],[6,0,1]]),
([w9,w1,w0,w50,w6,w5],[[9,8],[11,4],[3,10,7],[7,22],[7,0,1],[13,8],[8,9],[8,16,6],[8,1,0],[4,11],[4,18,6],[4,0,1],[10,6,23],[10,0,14],[6,0,1]]),
([w1,w22,w0,w3,w4,w10],[[3,10],[12,28],[6,16],[5,2],[0,1],[3,10],[10,3],[10,3],[3,10],[6,12,18],[5,2],[1,0],[2,6,5],[6,0,1],[5,2]]),
([w29,w2,w1,w0,w4,w10],[[7,3,10],[6,7],[6,7],[7,6],[6,7],[3,10],[3,10],[10,3],[3,10],[12,32,13],[5,2],[0,1],[5,2],[1,0],[5,2]]),
([w2,w1,w0,w3,w140,w10],[[3,10],[3,10],[10,3],[10,3],[3,10],[12,28],[6,16],[5,2],[0,1],[6,12,18],[5,2],[1,0],[2,6,7],[6,0,1],[5,2]]),
([w15,w2,w0,w3,w4,w10],[[3,10],[12,32,13],[6,7],[5,2],[0,1],[3,10],[7,3,10],[10,3],[3,10],[6,7],[5,2],[1,0],[7,6],[6,7],[5,2]])]
def stopD4 : List StD := []
theorem stopI4 : LevelN true stopT 4 stopD4 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC5x0 : levelOK true stopT stopt 4 (stopD4.map Prod.fst) ((stopD5.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI5 : LevelN true stopT 5 stopD5 := levelStep stopB stopW stopI4 (chunks 32 stopD5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC6x0 : levelOK true stopT stopt 5 (stopD5.map Prod.fst) ((stopD6.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC6x1 : levelOK true stopT stopt 5 (stopD5.map Prod.fst) ((stopD6.drop (1*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC6x2 : levelOK true stopT stopt 5 (stopD5.map Prod.fst) ((stopD6.drop (2*32)).take 32) = true := by decide +kernel
theorem stopI6 : LevelN true stopT 6 stopD6 := levelStep stopB stopW stopI5 (chunks 32 stopD6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC6x0
  · exact stopC6x1
  · exact stopC6x2
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC7x0 : levelOK true stopT stopt 6 (stopD6.map Prod.fst) ((stopD7.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC7x1 : levelOK true stopT stopt 6 (stopD6.map Prod.fst) ((stopD7.drop (1*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC7x2 : levelOK true stopT stopt 6 (stopD6.map Prod.fst) ((stopD7.drop (2*32)).take 32) = true := by decide +kernel
theorem stopI7 : LevelN true stopT 7 stopD7 := levelStep stopB stopW stopI6 (chunks 32 stopD7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC7x0
  · exact stopC7x1
  · exact stopC7x2
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC8x0 : levelOK true stopT stopt 7 (stopD7.map Prod.fst) ((stopD8.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI8 : LevelN true stopT 8 stopD8 := levelStep stopB stopW stopI7 (chunks 32 stopD8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC8x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC9x0 : levelOK true stopT stopt 8 (stopD8.map Prod.fst) ((stopD9.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI9 : LevelN true stopT 9 stopD9 := levelStep stopB stopW stopI8 (chunks 32 stopD9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC9x0
  ))
theorem stopL : LowN true stopR stopT 10 := lowSearch stopB stopI9 (by decide +kernel)
def target (x : Fin 6 → Bool) : Bool := (18070913995203723392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def antiTarget (x : Fin 6 → Bool) : Bool := (375830078505828223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theAntiTable : ∀ r : Row, bit r (neg graph) = antiTarget (sample r) := by unfold antiTarget; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physicalNeg (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = antiTarget x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theAntiTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W stopT) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_neg, nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stopT 10) : ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem rOne_true : bit ⟨7, by decide⟩ graph = true := by decide +kernel
theorem lower6 (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 antiTarget t) : 11 ≤ t := by
  classical
  by_contra hlt
  obtain ⟨C, legal, hs, correct⟩ := h
  have hasNot : ¬ ∀ g ∈ C.gates, isNot g = false := by
    intro hmono
    have b := baseOK_ok stopB
    have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      let r : Row := ⟨j,hj⟩
      exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theAntiTable r).symm)
    have hplain : ∀ x ∈ theInputs, bit 0 x = false := by
      intro x hx
      have := List.all_eq_true.mp b.plainR x hx
      unfold plainWord at this
      simpa using this
    let r1 : Row := ⟨7, by decide⟩
    have hall := exec_bit_le r1 C.gates theInputs (fun g hg => (legal g hg).1) hmono (fun x hx => by rw [hplain x hx]; exact Bool.false_le _)
    have hout : bit 0 ((execute C.gates theInputs).getD C.output zero) ≤ bit r1 ((execute C.gates theInputs).getD C.output zero) := by
      cases hg : (execute C.gates theInputs)[C.output]? with
      | none => simp [List.getD, hg, bit_zero]
      | some v => simp only [List.getD, hg, Option.getD_some]; exact hall v (List.mem_of_getElem? hg)
    rw [goalEq] at hout
    have pg : bit 0 graph = false := by
      change bit 0 (W stopT) = false
      have := b.plain
      unfold plainWord at this
      simpa using this
    rw [bit_neg, bit_neg, pg, rOne_true] at hout
    revert hout; decide
  push Not at hasNot
  obtain ⟨g, hg, hop⟩ := hasNot
  have hs' : C.gates.length ≤ t := hs
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [hop] at eq
  obtain ⟨k', hk, run⟩ := physicalNeg C legal correct
  exact excludes stopL k' (by omega) run
end S0

end Live

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def tableFn (m : Nat) (a : Nat) (x : Fin m → Bool) : Bool := a.testBit (tableIndex x)
def asgn (m : Nat) (a : Nat) (i : Fin m) : Bool := a.testBit i.val
set_option maxHeartbeats 0 in
theorem lower (t : ℕ) (h : HasCircuitSize 7 (tableFn 7 6932841273399182314285111929919733631) t) : 12 ≤ t := by
  obtain ⟨s, hs, reduced⟩ := Elim.q70 6 (tableFn 7 6932841273399182314285111929919733631) 6 true t ⟨asgn 7 14, by decide +kernel⟩ ⟨asgn 7 71, asgn 7 70, by decide +kernel⟩ h
  let r : Fin 7 → Fin 6 := ![0, 1, 2, 3, 4, 5, 0]
  have mapped := Elim.yn r (fun x : Fin 7 → Bool => tableFn 7 6932841273399182314285111929919733631 (Function.update x 6 true)) s reduced
  have eq : (fun x : Fin 6 → Bool => tableFn 7 6932841273399182314285111929919733631 (Function.update (x ∘ r) 6 true)) = Live.S0.antiTarget := by funext x; revert x; unfold Live.S0.antiTarget tableFn; decide +kernel
  rw [eq] at mapped
  have hl := Live.S0.lower6 s mapped
  omega

def witnessCirc : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩], 18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6932841273399182314285111929919733631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨witnessCirc, by simp [PEqualNP.MetaComplexity.FanInTwo, witnessCirc], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96218__k12_aux

theorem PEqualNP.Outside.V_meta_96218__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6932841273399182314285111929919733631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6932841273399182314285111929919733631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_96218__k12_aux.upper, PEqualNP.Outside.V_meta_96218__k12_aux.lower⟩
