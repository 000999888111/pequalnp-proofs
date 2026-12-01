import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_112387__k11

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

def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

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
    let e := fld (PT s) 24 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 10 0 (NN s)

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

def f_B : BFn 6 := fun x => (16764834917784791040 : ℕ).testBit (tableIndex x)
def rows_B : List ℕ := [58, 9, 9, 20, 5, 46, 7, 60, 49, 34, 54, 44, 5, 49, 58, 30, 3, 30, 19, 12, 57, 57, 54, 30, 19, 10, 37, 57, 37, 57, 54, 7, 19, 60, 7, 54, 7, 54, 14, 42, 7, 28, 37, 3, 19, 25, 30, 41, 7, 14, 25, 37, 41, 57, 57, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 5, 7, 8, 8, 9, 17, 19, 19, 25, 28, 33, 37, 37, 38, 41, 42, 52, 50, 59, 13, 11, 21, 13, 62, 39, 62, 53, 35, 62, 13, 21, 51, 62, 62, 11, 11, 51, 13, 21, 35, 53, 23, 23, 11, 39, 27, 21, 45, 39, 21, 27, 61, 35, 51, 13, 23, 13, 35, 11, 13, 45, 35, 21, 27, 31, 45, 23, 11, 21, 35, 35, 11, 13, 11, 13, 21, 35, 11, 35, 27, 39, 43, 51, 21, 23, 15, 11, 13, 15, 21, 11, 35, 29, 21, 35, 13, 53, 39, 43, 11, 11, 11]
def pool_B : List ℕ := [0x280f0405d15859, 0x28050105715459, 0x140f0185d15c59, 0x1c000045515859, 0xa0485715859, 0x4040485715855, 0x241003c591585d, 0xc040145917457, 0x28050685715459, 0x4100685d15456, 0x280f0485d15859, 0x64100285915c56, 0x640101c5915456, 0x4c010005915855, 0xf0485d15c59, 0x148040145915857, 0x140f0185a15c59, 0x140f0185d1ac59, 0x241003c5915c5d, 0x14c1003c591585d, 0xc040145915857, 0x28040145915857, 0x281003c591585d, 0x241203c591585d, 0xc040145915457, 0xa0045515859, 0x1c0a0045515859]
def xs_B : List ℕ := [0xfffffffffffffffff3b5f177cde7fdbd15bd353156, 0xf935dfcbb69ad4fa7e6e5a8309f80359fdc3c7c661, 0xecee4345d672f5d8ddfa4e80e000b477ed4ca9cf8, 0xf2578a9e2e7532a0bccb730c700076e2c22abac8a7, 0x4c872205702b99d4f5a9c0f800064722b69f6e589, 0x1d201d4188c8e6464e7e1ff000007884aa7c706fa1]
def NN_B : ℕ → ℕ
  | 4 => 16
  | 5 => 98
  | 6 => 898
  | 7 => 885
  | 8 => 51
  | 9 => 1
  | _ => 0
def HT_B : ℕ → ℕ
  | 4 => 0xf54b9778ce2c1278aecc3c0c95ebced48bd6e71d739bb4986b3a6e6e635917625caa2e26583f518e57aed9a941a5cc2d3b52825c1eb0773e1b57de4212f58c45
  | 5 => 0xfd4babf3fca3ea69f8d9e00ff8cb4613f6570544f52a1b22f3732c5df2aa1d7cedf4b347eaa54846ea1cd646e9b3d147e862af01e234faadd3106509d2a639ced1e1a3c1cfe29715cfde2dcfcf617970c9805d97c475e64fc19f068bc003518bbd37698bbaf01d4fb88200d4b68540b7b5f4c8d2b1a035bfb0df53b2aecc3c0cae90dde3ab0c9ca6a92b397fa3f7f948a3a2daeaa20c2253a1ee36c49febbb569bf2d98c992f36d397a77943931c6d5892aece138f7d7a8a8b33214a89cb6313889e78f18707c05a7f487d147cf666677ca3174a7c8d6168799dcd6b718d51a2713b7b6e70eaf5db6fd3c94c6787b74c65e9f52a65a92402657fc9ef62508b065fd08d605d24af7f551b1a8e4e9adb9f4aff2da04639957541a5cc2d3e583e693e09e87137a9552d36d1896932ae00b0319c56333181168e2fea5df72f3df6782ecc69ad29aeec472585b4e722f70ba11d746a731ca4f3341bb74dc718f3ab0e1651a9631524bf411449d8c41388e55d0f05339c0e286e1f0d122b3a0958108b0757952d0042dd3c
  | 6 => 0xff663e2dff53cec4fe946eebfe912fbbfe2e157ffdfcd70cfcc1768bfbd9f8e5fb9da21efb136b32fa38c8b5f9f5b086f9d9d32ef9c9c3f4f90e7276f8739175f82f5e2df814cb16f8137f9af8037060f8006cd7f7dff16bf766b8a7f74abf07f72edb2bf703e935f6ea374bf6c85ffdf6a945c2f6430d13f6120a58f5898aa7f57a896bf55129fff467c35af41bff54f3e0b4a9f34d6681f313d4c7f3098d01f2fd3550f25526fbf250dba8f250960ff247f34df243e0b2f201b585f16dbd41f14fb612f127b19ff1210080f09ee0d5f03d6ef5f023e643ef904911ef5272adef1513e5ef021ef6ee749925ee20b39dee1fe4f5edc31944ecdbdcfdeccd4c07ecbdcf17ec979f61ec04167eeb96fe00eb84448cea94c6a2ea8f9381ea7684e2ea4a6a17e98e2900e9791073e9744874e9651a1ce9260196e8aec75ce8a3b7a6e8800f41e85c3823e811523ce80f38eee79dbc02e744d63be6e4681ae6dc224ee5ed549de558765fe52eb207e529ef1de46db636e43e0fd2e430fa34e331d08de329b386e2f8ce18e2efe77ce2b2914ae2a79757e28d38d4e28a1e15e256bc2fe1d1ac68e1c9846ce18a21ace16961ace15096f7e1478329e137ff07e0c7b312e0900b37e0139686dfdd3a66df70edb7df38c9ffdea9df2ede409f6bddbe9d5add2afc34dce9ad85dc79eeafdc6800aedc56b398dc19d310dc041969dbfe814edbcc08bddbc57f12db76c1f8db42043edb0be600dad35091da6ce4dada20dc39da151a1cd9e2d178d9613786d8f54e87d8a34127d87e6185d84ad2fad7a31170d7775872d750c502d73f960dd6f10f34d67e16c8d676274ed65a6588d634c1aad60d53cad50ad868d4fa366ed4df6eb7d4d09dbbd32195ced30dec68d2f43b48d299d678d270e6acd2463fbdd23f789dd1d08fc7d1b96d1ed1a2413ad1350103d05bae36d0294229d0143812d0122fedcfff0bb2cfd340cbcf9dd111cf6c9222cec5a462cebfb5bcce9cfb2fce07fc7acdebb5cbcdea2094cda94483cd4f4fabcd4d948dccd1176dccbe938bcc747ef9cc5c4bf0cc3b1da4cbcde2b2cb4fe82ccb0eab28cafa0aeccad500b4ca9d6c56ca72aec3ca414c1ec9cf3933c969543dc814a04ec7a3355ec685bfb3c630aca7c6204368c6020cf8c5e5b699c5e52bb3c5cda675c58eeae1c576f1bfc4fcdb06c4d555d4c4bb2a3ec4b96fc4c42fe453c4108440c3ef132bc3e3a1f1c3c5b918c3860e2cc25bd518c20fc3c7c1547249c1061086c0fa1f55c0d38f84c0967a2fc0725fffc0497033bfeddc30bfc3fc88bf16a0e1be3114e3bdc0893ebd9dfb13bd5da34fbd3421b4bce7ff85bca77c5dbc9a063fbc73f555bc1fef86bba29014bb50c503bb4f8cd4bb34151fbad79ed3bad3e760ba8df320b932d847b8a09cccb76c84b3b7681f6db741ddc4b722851bb69db7d0b69c1fc7b6981dc4b6673874b656e1a4b5f8f225b5e6570bb584e822b4e39dbeb42373deb3ec13b2b3a6b96db3a31201b39709d5b37a2235b35d3eaeb2e5be9bb2de0cccb2c3f0f2b2c2cb63b270aba0b1f97a92b1f56f93b1b107a0b18be480b13bab5eafb7603aafb2fd93af9faf9aaf29907faeb56e8dae803ed6ae276509adc72cfead256e4dad14dc09ace2a1eeace0cac8acb5d4d0ac7876b3ac71f44eab56af66aadd54d6aa9d36b5aa728fc6aa352495aa230636aa088847a9f8790da9c01aeda96545cfa9496b33a93fc7b4a91a9a72a8f72947a8e5fe06a8df3ff8a8703379a773cd58a7567ab6a7362b3ca70b61cea6efdf01a6501050a6137140a586e21aa5450e3aa4b05507a47f849ea4339b0aa3d17baca2d800cda2bc2745a299991aa1e39d8ca1c5e25da182ed58a17e7f8da16f935ca0e940faa0e74047a0e60dfda04b2adba03daef29febbb569fad1c299f8991279f7559df9f750d569f3b83819e8ca80e9e0182419d6c3eb79c9e2d929c6da8bd9c0ff1fa9bec2a9e9be22e899b6339179b4981cf9ab905469a9aa5a99a9531979a3c13d09a19338399cef1fa99ba27c499827a569980c25298b5c56f988058139875c03c985a37e59836909297d9fdee9798a474973d51629702829296ef802996ea2d7896e2fb02966ef16b95ef445695ecd94795bf21e79576fdce952b924294ec20a1948560569421b42e93ff8aa893e75a82937bdcdd92d1d95992ba4329925e53c192089f33918a1b089165f664914be9d79146057e913611ff9101529090f3efd990b0fff1907d1a6f906403da9035a8188fc705b78e497ac48e1638798dc18c6d8d1258d68c9f5cc68c7ceb1d8c0c51238beb7d088be9c4768bde7ab98ba874d68b1cdfc18ad0ed628a20322b89ef5b1489cb6313894c105988cd5bc288a7a75e889e78f18871094a87fef1e487c38f97877db4a1877a4de58707c05a86d3816986b97add86200c79860d99d1860b5fe285e4df01855a673884f85ea084ed7c308465ef598442f59484243e91835abb61832a09b081619acf813cfaca8130382a80f23e6f80a15bf8802ee5bd800bcfa97f1c2f0a7ef7204f7ea201f17e1f51097df9b5227df001327dca362d7da677247d803aa47d55d5ec7ca3174a7c6c5cd87c3213857c22044b7bde99097bd6c68f7bc441e07bba599c7b6952f27b5b239d7b08cb367aeae25d7a59a4fc7a0f819979fd3cf07980fe5d79534c8e7936ee257915910378ce856277e1175f777f861e7773a7967729591b76f4a2697670a7c276058ced75c5167175aafd8e75563e2875488b11752a0e4975159e3a74fd878c74a34f2474937dc47431a4a77407c86f73cf7b9873a80acb734518cb728c67727255ee64723e78e0723bb40971fcc81871f15775710c1c5471061519708687ee7085d2fb70465f70701697906ffc07f66fc29ad16fa044e46f16e6e86f0f4b0b6e53eb626e47ae606e1b945f6df0041d6d6208306d45cdb06c43a7076bbdbc2d6b6111766acb1f4b6a95a5796a7ca1916a0b028e69e91a3769dcbcf269d9aff869c9a0be699fc11669618d60695c2a5b6954fd9c692c0dd0691ea3d768f6281968adf72368880f4d6886f02a67d947cc671708fe664040ec66324851659d8456656f2ae2652d7a1a64edca8d64d98e9964b6624f64af7a2d6437951e64322a7164008c19639d9ff8638f81a263518201633ee019633c462062ee1aaa627bd8ab625f335661786062612db18c611da2526092ba326064f0f9604f225060490d1d602660e66004693d5fe615535fbc35ab5e8903715d829d985d6688265d19cc395c923f625c5cbea65b919b215b67a90e5a5885a05a208c8859573751593ff21858a3a8d25883b8f757f0a9e757dfed68573a16e7571fcf3d571135415691995e55d8e80555b1d153558f0e1c5581307d555394ee549cf472545e638e54496b2453a79a07538b260d53700a505359c36853351b3f52e60a0952db16aa525e4ab352355ae751c1dd9551841da3515fa120515c7e1a514ab7545114b9d550f335b84fedff6b4fc8dd324fa58e8d4f71e6aa4f32aded4e60ccde4e27abd74dedcd1e4caa05eb4c8c78a94c76a96e4c543d264c3aa2754b9ec4e24b3961bc4aae3a8d4a7cd7e84a7865ad4a6ac8e94a5230f9492dc87848e28355488b1fa9486c2ec4482f182b47f9c075476c067b475ad15d46c73b774606023a45faa510459c4d4b4510e19e44d519a243e613ca4376487642e0abfc4286de53427b697841b2815d41b04c5b4175a59841585dd94143c03240de472040d910d540c88425407ae9db3fc50e0b3f96328f3f522cab3e4a16993df12fe13d53f8063d4fb20d3d35de633d310bf73d3089273cc630683cbf30b73c5e7a7a3c37760d3c210f493c17ca013be463c13bbbd1ab3b8b189e3b6b2aff3ad2a8dc3acfb4673a8b835f3a6f29563a61f51d3a4f32f53a39d0633a16511339a2ca4539872ec43901248c38f74c8238abb0703886c4143855616f384207c937366de33730f8ee36f8d61636e0df34369df00436926d6e366f5f3a365b27f235e815b135ae49a735a4086534ce1aa534a811f9342b71d633e24537335b7e10332f9ba732f4c0da32e96b2532948c803252509e320fa09131e5c0e931757bdb31565437312b529030ec28fc301a41952fe95e5f2f651c492f559f222f4e41ec2ee5abc22ec77c9e2ebbcaa02ea4af632df692d42d608c742d2ab6322cd026d32bf487a52b919b232b40bd4f2a61aaf029e0f22929d811742963a2252932b5112837983b2774bcee26e696d826e3d3ca267844d4263873892605d2f425a5ea20253adc582504a1e824fc068c24c136a62497a746246af6f523d30cc523ada8e122d14b1b22639bfa21d51b9e21bacebe21a0e82a211368082086b6a5202c4e4e2002232d1fe6c1821f7ccc241ed799311e68d5d11e38dbc51e0cabe61d3da5d01d1975e01cd5363d1ccaad141cb0a4ce1ca4f3341c9454271c27b6681ba2b7761b87add91b7d58b91b21167d1adf65b51ad0bd611a61978919deee0119b01568199591b918a2af50179ba8f7172a4bfd170b3e9816e15ef016ca72a715faadb115c9c0d2151ef3851499be1f1449dff3143ba3ff13e6b40613cade0013b768a713b0174f13ab948913799a6d1334dfe41330c22a1307d25e12cbb7d412c4671c127810d11251778712442afd11d0b0701130a23910b8a639107e0c1e106e57d21066cc7010589c5d100fc7570fb15dda0f2542e00eae2c5d0e901b680e5f402c0e0deeff0dc1317a0d122b3a0cd6cd110c9b7d3a0c803d950c5fb68e0c3c0c3b0b6e93180b6ce9110b5e76480b22d8d90b11a6580abc2f9a0aab4f5d0a3bf09a0a2ae6de0a25f1360a1210f20a104f290a0c08360a003fef09d4f615094d36bf09478e96092446f308e706da08e2962b08a946e8082adb31074228dc073d2e2c0727552006224f1105eaf572052d7c7304efc8ae0467ebbe042a639403e8b2cc03d337380373056b0340795901ebe6f001e8ca1801c4501c01c0cd6a018ff22e0186466f00cee84a007577a90068d3c500475b73001cb484
  | 7 => 0xfffe0f8affc46eb6ffc0ef7ffe961832fe912fbbfe89bf79fdd0721dfd4f97e5fcfd6ae0fcb74bccfc7cff4cfbc176c9fb78d07afb2ff650fb152445fb0b11fbfa59dd07f942113ff909924af8e094d2f8d68ebef84a3e23f81fa990f8037060f7d0276af7b71008f75b5c92f749857df6bbaf65f680254af67c7fbbf62d766bf5b0f5e2f4a6340ef432c870f3d90974f36c0c7af31d3dc0f31cbc97f3098d01f305fbeff2bd2ca9f29be4faf2694adbf1ddeb5ef1c5b38df1c1cc06f18d1b3ef0dad9dcf076519cef4741b9eed408aeee22d938ee1fe4f5edad7d3aed997906ed509e89ecd40a62ec86f59cebe75e5beba32c0deaea8c92ead5f467eacd605aeaca32adea45ae60ea378ba6ea2469e2e9ec6167e993ad3ce9701c46e95e286de9260196e9227084e892592fe859785ae82c32bbe811523ce7e45183e6e4681ae690e0e6e6891e67e66dba1ae64defc2e64d6e99e5ca9e11e56e13ffe54cb5f3e485ec0be465fba2e3fe6c8ae329b386e322c0bce2e53e10e24fe13de1538b3ae0e6a742e0ca2b08e0a4f67ae0746e81e052d294df9fb4e9df93b5d1df4f473bdf298a96de5c9990de25fa05de06a669dd2afc34dd1e69fddce7f11adc654032dc38942ddbede6d6dbd5c20ddbce87acdbc629cddbb0adb0db8606c1db548cdfdae54378daac93e9da982af7da737946da06e56dd93f3551d8cb6ca5d82e810dd6b6ca51d6b37258d64c9f16d5e8658dd5d3cf2ed5ab95c2d573eb28d4f07729d49596dad46db874d460843bd40d997dd40b059ad3a52083d2e93e4dd2aba8aad2463fbdd1edf9f4d145904cd1008b47d05729d7d04f0749cfc5d0b4cfb50c15cfa8e127cfa0029fcf5e02e6cf1e98d8ce320dfcce0dd971ce08b408ce0304aecdf41c51cddd45ebcdcaabdecd9236b9cd5ac1b9cd4dfa09cd27d0c2cd2368f5cc99da8bcc65dc8ccb396a86cac6a455ca9b7ffcca94394dca90d0dbca2a0e12c9f9b2a8c9f1a9a9c9893737c969543dc9110e74c87ef156c8377700c826580bc817cd9ec80a15e3c7d760adc7a3355ec758acbac6cfbf4cc691c7f1c6739e6cc6157fc2c5e24549c59597b8c584f699c522037bc48f53d8c478377ac459ffb5c425289dc41090e6c408d9fac407769cc3cc0a00c33b6fe7c3052fd8c29fdcdac270e8eac263b4b1c259df91c1e38f21c17b5cd0c1271802c11cc728c0fe861ec0fa1f55c0d16014c0c1c7d4c0a216a4c0925b1ac0725fffc05882c4c0497033bfdacdbcbf681d53bdf2d3ccbd77058bbd69d152bd61335cbd59c056bcb8ac38bc8948b3bc723432bc5ea335bc353e72bc1109e7bb4f8cd4bb4bfbc2bb2a8b1cba054e02b9e87e95b9c2f15ab9a90635b927ef6ab8c9d4cbb8674ffdb7c005dab797d165b76c84b3b755da9fb741ddc4b73b5b13b7172688b6e997fbb6558cd4b5b51d35b5144123b4d78389b4846ed7b4605e8db3f279d6b3cff16cb38fa420b35d8020b3103280b294437db26f1042b1754e55b0538708b02fa605afc57acaaf3b75b6af3924e1af2fd49caf2b8930af2a4878aef550afae3c9f56adb3fbbbacd9323fac32bd94abcb5d53ab68c08faafe32b9aad267d2aa9135bfaa728fc6aa334700aa306519aa2907feaa1a49fda9f8790da9ac18b5a97f50e5a90314a3a8eadcd2a8df3ff8a8b5c5e8a8b0b812a79b7ae1a753a98ba72b1fe0a70b61cea683af19a67b572fa6501050a5f931f3a5450e3aa511c544a4b122b9a3e23c74a2ee5cd9a2bc2745a28bd50fa22602b1a199fee9a198ebeca184e6baa1774766a16f935ca1254a0ba0cccd7ca04b2adba04799c9a022c2069fce26c79fb782749f9e4d029f8991279f5aae649f403d7c9f1014089efc0f559dc1e7c19ca55a609c5399509c33c6a59bca002a9b95a1369b071c0e9acc2ce3995c6730989d29aa9875c03c98453dc698427746980efe34980bd087978941c89766b4699741bea096f938e796cd5cbe968e4f6f967c16a39671e94e9669440b964eb3db963a1c2496333c26958422719581c2d5957484fa9554b161941ace3c93db1d3f93b89204937bdcdd93784bcb9376add093132557928bd75d92878e59925f9f5c920da538916a824790645e96904cfa0a901825d78fc662e58fc03e2a8f2ee5078e82a0948e2d43348e1638798da5b65d8da17d788d71c85b8d6889a88d5d30a48d13447e8c704e838c1209d38beb7d088be7ebf68b3c82898b3386968aae65528a7de3e78a2acf4a8a28b78689cc029a89c15ca389570c1e8921d05a88a79a198826e1528819611f865e7271862d0fcc8617225685e4df0185da8ce48571da898561cb4f853f651b84c9c4ce84bfad8d84b7d538847f47198448923a83f5103283e2a9fb83951098838f3186835cabf883351e53831e4c0f81ef060881ec5e0881d05aa581bbc27a814f375781434ba480f3f01880e4712380c1198280b515e48095d0b28002ba157f8563ba7e6438987e497d027e3c48c97d98c7b17d6eec7a7d55d5ec7d419bb37d076e8e7cc1df1b7c22044b7bde99097bd5a3f37bab7d107b7e3fe47b4a51e27b35ba2b7b1a23ed7b19a4647b12556d7b02648f7aeae25d7ada43507a97196079ff1e9079d03c3779b8f98879a77a667980fe5d797b154a7939c77479121a887900a948780dd28a77e99dff775a3c94773b508276e272fb768f1fb8764efe11760a6e5f75f3787075c08f3075a7fb4b75563e2874a268e3747fe9597465f1977458bd5e73d165c9737e1d99734518cb72f8b87372605935723e78e071fd57d071fcc81871eea730719261fc712571df710da7da70fa6b3b70c979b370be48ee703820906f927d1b6f563c096ebcfaaa6e7b03e46e666c2d6e5e65026e47ae606e4260b26e2a471f6e0612946d71f1756d65b3876d07c63a6cef89846ccf48a66c987e9d6c7dcd006b9efa5a6b02dc906ac62cbe6abedd786a6c02846a1a6bc169ebb65a69e91a3769e123bb69a46571696b49de69618d60695795816881dfc368543bfc66eaa40f66d6276f65d3f269656d4449651f5932650f528a6486ac0d645623e1643e59dc640d9ed5639d9ff8633da1366303b3f8627bd8ab61edacac61d7d25b618f1704612db18c611f5125611da25260d141fa608e5e5e6064f0f96031d6196004693d5fd5e1575fcf419b5fcc35985f46ac6d5f39e4bd5f13bb765e23cad75dfd983e5cf423a95c6622b05c36ee895b7521eb5b0af6b05b0765b95ac37cab5a94ff345a1fe8135a1b56115926794f5920288d58c95d3458a3a8d257d7ee4c57a795e7573a16e756f2561b56b980a3567b3e8c561f272f5611f2f65611135155b1d15354b9e5a154adfaf054796524545e0beb5401f3fc53f690a053cf79d5539ac05b5373d35c5306935952e03e6652adb2885261ee825226a3d751e5b24051d37c12507e187e5026f4b25014c5414fb98c594f67a08b4f30ed054ee4d0034e66e7e54e27abd74e18d2344dcf660e4da7cb224d4cfe664d47972c4ce3a2364c68de1d4c5ff0a54c28a9ce4bc1dae94a6ac8e9497a1190492dc878492a376648ebd89648d582af488b1fa94770eef2475ad15d4744be2e468f7cd54682489c45db1ec245774fbc44cadfa24497c324443f829743a45804434bbe4e43048c7a42b12b664298528d419799e7417fc747417703d240ee6e2440e13b63409cab5d4057db314053d25d402f9dd23fe8e2b63f9686253f5a185a3f4a46283f29b6c03f084d2b3e8148f43e618e383e2b87243db748073db291553da785793da55d1c3d9456923d872c2f3ce868b63c7d20733bf15bbb3b8b189e3b2587ed3aeeff573aadefdc3a7570303a691e863a5fc23e3a4f45dd3a4f32f5398765953946fc3338a2dbc73886c4143855616f37fb91a437dd60293776e6dd3752b2523730f8ee372d67dc36de7b0136b1412a36a5c9dc3690c22836744fc6366c35f63557aca734d3d2b734ae5350340b7d363407f92633f9061933b0cb273385e99d334fd9433348dc633332d0ac32efd0ee32e96b2532a36929327a1f533233847d31fa3643316f31ab312447d530183a142ef19e9a2ea19d642e6f31572d998d012d6af6142d2ab6322d0240472b8b1adc2b7de6a32b49b3cb2b0e122b2a6bf0e32a31d4f42a25e94129f7bb3b29b362c92963a225294f454127d893d6274a2ca92722e00e267b654e2625690325ea0c2b25d41b2b25bc0bd5254f7064252b3bd925072504246af6f5244b8a10242e302e242cef7f241857c823a2c8f723876aa9226cc84b2250494a220b839621e406bd21cbfd5a21bacebe211303a32086b6a5207246f520594e6820079e6d1ff642271fe632ed1ebbccde1eae98a51daddfff1d7a907f1d3da5d01c9454271bcc9a4e1bb2b57f1bafc2451b7a10e21b67d3fd1b6378441b2deeb319f0457719e87f4219cf70be19ac175018deb49c18802266185beddb18447a6a1835056a18108ea117d57e7d179f9847174db603172b4fcf170b3e9816f5d44a16e38ac816e15ef016c73c2516c6256f166d9576161986431602a78215ddbacf15ca51b3156e505d15611c241514b8bf14e12f9814a1f14c147e95c414194cee13f6738913ed3ca113b768a7138029ff133b220b12301ff5122c4618121b883e11e9012f11c011631157a17c1131d869104551d20fcd41ac0f84b2650f68e5440ef359420ed1cdb70e5f402c0dccee7e0d6a2a980d363c960d3288790d21a4df0cffff5d0cd27f9d0c74a2e20b752c6c0b28911c0abe65e10ab7a9dc0a003fef09e4d2c909b3df9709b118ee09a7fa26099c9e940948395a08e325e308b87ef408a946e8089ddb040854ece908144daf07ff445307f375ed07e9fd700656164a05da566505a2c8bd052bb03a05198c2604d417d604461efd03d3373802f9928e0276992201b3b2da018ff22e00dc5e3500a8e55e0080e65b003a035f00298cba001cb4840016cb4c
  | 8 => 0xf6bbaf65f62d766bed997906ead5f467e0746e81daac93e9cd27d0c2c48f53d8c425289dc1e38f21c0c1c7d4b741ddc4b6e997fbaef550afabcb5d53aa9135bfa90314a3a79b7ae1a5450e3aa04b2adba04799c9980bd08790645e96814f37577d98c7b17d076e8e7b4a51e27b35ba2b710da7da6ebcfaaa66eaa40f611da25260d141fa5fd5e1575c36ee89573a16e74f67a08b4e66e7e544cadfa232a369292b8b1adc2b7de6a32963a225267b654e254f7064252b3bd921e406bd2086b6a518447a6a0e5f402c018ff22e
  | 9 => 0xe5f402c
  | _ => 0
def PT_B : ℕ → ℕ
  | 4 => 0x1220400820300021000a22302420400122401c21401a21401822400e20401422400122300820401b100022224029214
  | 5 => 0x13722503361403e22412b2140db21411f2350072230c52141052240812040331020db21522a2040e22250a52350a322415a21401f2040ca3251b310403310002d22422422523c3150642150092040e62241b36130331030b12140392250332140322152412040691020331010092151d310102a2230322231982051d310414920317723513b20316e23515b21503122002d2310022100b620422d1000f62032a522411f2241082250642041d3a310cb2050ec2150696141823310691010db2250331041d82400a221525c2140f42041dd1000692140691001d310006910304222503021402d22503022516b21421831506910426d2241b31020153151ac2350690001a521511c2051dd1020753130e02401b310302120320a2250330001b310015a225033a14
  | 6 => 0x19220413820412210203b2022b720421620413421513121524b1051be2142e820515431607021406f2042421051272252b72050db3401491041471032992032592033562051441041b635000ba351353601a223214b2050ee20613e22311b2161b8215292204116216115225026224001a2400ba2105521000f3500b4206144a311a82251992140c63302992040f8103053a0421920531b36010b2250f610215010207234029220536920314d10206b3051962251291022413600132150b635028c2061221010eb30418b2153742051221000f92160a22230de3050f660311622400bb4106a10002d21009aa3015c205095a400f125006520319b306122a3514910002521016a2140993402bd3600c820512c1020cd1023473600d530302261310f210019a0424430615b2232b72060ff2311831000e32150d62030f53602877120c11030de2152223400c010206aa212082060bb1031822060ba2160392061ea1050f610401910009e2100c73052992060ca2162041010c72250eb3060f43150a71033742042971042732050e320607721419fa2123d3602047130f6a030bb6200652061d810529c6040b621526820523520606420623a2030fe1011ff2152682162272040ab25009a1021be2160c93600302050d72050d53061562061323602971010cd10408f1010821000902042362063233060c010009e21209d2251b51052bd3402582261ea7140f81000c11010902051d81011b010110b30524c22628c2050442042a32100821020c63402cc2062c62062b91000c5a3531620424510006ab31241226162a210761030c1a420bbb050a710107410118f10402e20209131215e71006a1033532032b02050d72040f9242053a210691031851040a7a251831011b010202522408c2151b571318575002421307722617121524510122421604420603030116a21522123603921008f10305310205010207a22618f1010f321504c26033c20606522506222516210503f10303830515e10506021208210408fa250fc7201831032272060e0214245105076101074103162100001101024216122a21319a050531001f3a01082a310f12061ff2140802040d320606a10406f206076a4503921601b3060382151d81002362051922051621030513601a82043512051a42140bc20401910216a216158214297a210c110006aa0118f100069a4501f20405010319f1001ae2050252360e320400b1020242251a820501d21504832501b2160071022d02052e120504b2061291041083062b020402d31208e206069101053a351042050293601221041932050a0225332204041210091213033221297b4120820401032101321632710030a2050ab20617121009720536626000221536120622ba050fea420c01011d810416920402210300533203f1011a622513e20602721010b30609d2152e820312210319b2161013501a61001552140fe750022a2530d20324c3600f810500b10321cb30019a15245a340f610515420410e20629220318d2162223601482100071011b510414db302572050ce3061582150011021822161a82061b01051552151a610306d22100ba011512052d220406c2260e02152622150d7206222330007a3507721605b2042223500fc1020802050f8102297a0513436013b20621c70116720419820313c2062f62040f61030fc7230cd1050071001e72051a61050472250eb3501202030312121d8a211506030bc2061d12061441001562260bb10515020417410400f3600e021015021534735036a3401c620518f10529ca0429c204183a2131910006e20412020432a3600132102703051333600e02160cd1031e72061831051b5a210c510307c2060f66140c01031ba2052082050132140bb10213022612d214069b4212c1001b42062ed30412d2262c3206069a320ac3210f62030c820614910108f1040582100a710002421512723614410518fa2114210409d2102fa2060ea20411b2050842050c63602d02041cc20600022511721632a3501ba2060821050892050a521609a10103fb4210c2400483202be30624e2050d620409522103fa323352061512031c62062e230512c10107410514410103b20508f10213b20503020236820323b10019e2051b5a3512020608020614d71206a1050761001e62140d62051b0a41204b030053021a6a142ed3060f53400821030412062a62052cb30403fa520761041a661419921008020329c1020702150531040501050741020a92031e02041091032582051b561422b1001b630618fa340bc20500420420c20614d6130e3226069104183a4131f30509b2302b72032ca20628d2030fc104316206007b310f810129c10036b30600f3301a2a40007a210f4316174a150682020083100c93400662021091053233500ac22004930104b2040501010ea206072330082b0105b20603f10401f2050b62260191040053120bc20306a614104204007a413493600a821629c10400110006a62431b34000b1050a52140842041ae2033081000c510409d214149a4522a2050b63400c110509d2360c0104142a352913260011041862040bb1040017510191010702162c32042b0206332205026204193203291320144a211382050932160682051090000a71043322061303040c510513b20435620423b10305e3300c11020c010522a20400710322c30507f21605b2050f800022b10209a10407721504b205073302032214144b513562060fe6200a71051b930133520504b2030e320512ca4106b21607235001f20606f20321c1021a82032501032ee20503221506521624b10324c35009a1051672031512040b6330150a040592261b561022d3601dc3120761020fca3528420613e2050622050512160f8a450741042692030ca20604420506e3060482160472160c50003062032971000442261a136006a6150412161f820600d2100c000006a10217410003c2161f310237010034136008210122b10131f30631910136330608d20603423623ba450f86210761051de30609aa2122a2060602022bd3300f610005310105010402721602522508e20302421419b30430810106a1010ea2030622600212260c320603f10522d3502e12062a620408d2020122400b636000b1000322161de2161dd2122c320501131005310503b2061e62151d120509a1000723600fc1013081032fa2050032160221041f3101119216183b010682030442030191030bb62419f10221920607600031620500220501731003b2041f3a352db35013820600b1042ed3500c320411520505a20408c21000f34008c2160902061502030071040221050682062a62061163400011031202050191052b91012f12152e12043282051a0304082a4516720605300005000006820400b10106e3033182030be2120022600bb10113d3212bd3500071051d1204082a210952230c82040a92051b11041621020e62060a521527e31200110512d21337420630d2062b910302620619f1010272060f5350149a21325603019a211e72040022011b1a352d020632520411b20422121515010301962108c21432223619fa3505e21313e20414d1001922061fa21415c21518810408926003fa4014910220131202200018c31508e2041441021851031421020ea20501900019b30507a22528e21506e2142fa20410322312d216245a051c62042871010d620600b0000c63500c93501432152877141b01001ba20400700012c1031621011d922331b35015e103001000
  | 7 => 0x9b3000fe3200cb3102aa6002c205024101014104023101003e23004a50002100013f43008f15000e4001d70500ca20021101013e04027e50032b30014a2600e103017a6001310300f50401210401ca0400d10300150202ea05028b30001e35008f5300ff1400960500ff2002310200ea40010104013a25013f24012a2600cb2101e10000ff3200fe30011a3603060601b61300fe3403270500fe10010a3600f10200c102001f15007b2000c714027f50024606025b20032b20001e12013f02013504015a5001c706029603000501015b21015100000e4501f10101e10200fe04030a3001db2102920402bb5001f713014706032606029a05000e3000e102020e30004a5100d105007a4000a60401c604024203013f1202262100270600ea4600f503000f35024605001f0500da42017605008e25003f1400850200ff3000ab05000e31024204023604008f2302610001e60500e100008e50002a21008e1300c10400b102028705013e03001f52014b3001ea0600771001c10100570300da4000ca31013f0300350202ea0302ca04004b30016b5001fe2002fb60007614009103013e12003f23000f25003e13012a5000810101d614020e10005704013401012b50013404004b21015a31009100007101000500006103005102013402022606017101000f51004b5000410002bb30014606001f0300ff5001ff03013e02021b40004102007a2001b616028b6001b10100850401e70400b104003101003e43013e1002d10002e100007b50032b01030605024206005605008f14017a3000f401002b3100f403008f24003f05006b40001e1501b62300560400150100ff5402570601d714016101031b4000270501d61500a104009105006b60001f12013e53002103003505007a3000a30501da60001e02016b2102f10002e204000f24008103009a05026b50003f1500aa36009a4600710302ca05003f25008f20016a51022a05006102005101008a2501db31003f4301b70400fe14003e45013e24007610004104007a26000e3500fe52003103000503001100006a46005a36001e32005a03027e40000f31002704031100020e20000e21004a3101210100c706008400011105003f2400eb4200ea3201462601410200d10000260501ca05012b2100210500150402e606015b5000960602da30001f04008f1202ab30014704001f14000102003504002a4101c606000e4100f104012102007b30001f3202aa4000f750003f1000f402001e34014705032a0102c20302560500ea5201b21602aa2000110200f40400a61600fe20012a30009205003f1200e10102b10001210001db3001b70503230500d101014614001a15001f13023606008f1002a605027502005203012b30016721027e3500eb3100eb41003f20008e12000f41005100029a04008e2000ea51020e0400840100010100db6000e10402570300150300c106020f0500d10400d72101710000cb20027f15023a3001bb21008402008f54027f10003f4002ab40021b50026b3001b721006a60027e12000a35000f34003e1202e60502960602ea04015a40017a40002621001f01005a05012721020f2000340100340403010000560600010000c103020400003402027e3000c716020e35004604008e1401422601472100050400eb3001ca0300cb30014b21002604032b05008e53007716032b4001f50302560402ba5102d606020f04005a2101c20601610002c60600b10602b70601db20004721002b30020f2502ab60025704025b01000f23027f5200cb50003e1500da50014101005705020f1002f101001e01007b40017b4000c614029605005a06024a0301da3002bb21000f2000a105009101001400020e0501f10000ab3000140301fe13008104023206008e2400ab2100b103001401001f5400a72100da60009b3101c605029203008403024a0402a71001ff4002310002560300520500a704007105003e2400aa30006101005105020f15008404009a21006a40000e5000771401c704025a20012a3101c204004106000e2300a103009104013e05027e10003105003e2502bb3100810200340302420500eb4002d10100eb60001e04027f4000040202e603000404022605007102001e5200040300eb6100340502920601b706006104005103027e1500db21027501014a3201e60602b714005a0400a706002106027f12004103008e3401fe05006a50005206027e20007613008e5400310202810002c604005621001e13012a3202ca0300a614000f30024a0600ab06000f5000ea31020f13000b3100da31025a01000a21000e51028b40003e3502c206002104001104001e1400c61602e20601e60402a36000140200850502610301ff2001fe4001ff24009b4000461400ff1002fb30001404020e2502050202aa3000a60500460601c603000e3400610002a610029101000a4102510202810100110100340002960401f40000a61500962101f50100520400260600771501ea3000261500ea4101570601ff13013f04023103000f10009a4001fe23027f20002625022103016b40021103007a60024603004704001e2400ff04032a40001e54020101003e40026101008405003e20005706029a2102c60502210001d710028a3100010301350301f10201e103013e4501fe4301e20600fe5000a30600ea3000a101009102020504003f0300150502fb40031705007b6000cb01004a30020f1400040000da51007104020f2401d10201f50501b703013f2500610500510402210100f50202da4000db40003e0300fe35020e34013f1001c70501ff25003e14004616003f45013e2303060400410501ff1500ca5000310400ca3001ff4302b704000e2000db30032a2002410001360301fe4500771200350102d206020b0400050500eb50003f35003f1301f10301e10402b721026b6001460402910002a716008f50015b40008e04009a30004101002616022a3002a61301f50000c704002102013f1501b10002920500140502ea0601ea26008e30029621007b10009a4101d104024604029a03031706013f5301c20500c604001e03001f3401d610000f40002101007612027f3001da3602970600110300ff15016b3001c103002a0400150000a100019102000405008e10001f24001f0202110002e20501fe03015b30018102017103012b6000ff5200ca0101ca16021b60001e05029a06022205025606001105002a3002c100020f3002ca06013f14000e24009a51009a61032a30002204000104031b30006a30016b60026b4001db60006b50008f30007615012b4001d60500050202f705006a21000f21001f3501b103023a06026a31015103013e2501ff0502c20401da40013502003a20013f05015721003e05008f0400ff1302da5002a76000aa31009a42000e25006621013f2301a10302ab2002c603019104000105013e1301ba16018103021b3001710502e60400850300db5001d616007a1001410301aa26024a05019a3600a70500100000470602a616018a06003e10017a4200f400007a50005603000f4502962602910201da20013101014100012103017b30013e4300fe1202360500350301110201c203008f2500ca5101b60300ea5001610401ca0602a705008e2301510101c10001010202da0600c60602e203016a36032605013400000000025705015a4203270602260401db4000f101022a21
  | 8 => 0x502000e35000f15000e12000f05000f52000f03000e15000501000f12000e02000100000e32000504000f04000f14000f32000e34000102000a15000f13000503000f01000e01000400000403000401000f54000e04000e52000e13000104000e14000402000404000101000e24000e54000505000405000e03000f34000103000500000f24000f02000e05000105000f35000000000a24
  | _ => 0
def Z_B (s : ℕ) := bar 84 (Sgen 84 9 xs_B PT_B) NN_B (idxGen NN_B HT_B) id pool_B s
theorem z_B_0 : span (Z_B 0) 0 0 = true := rfl
theorem z_B_1 : span (Z_B 1) 0 0 = true := rfl
theorem z_B_2 : span (Z_B 2) 0 0 = true := rfl
theorem z_B_3 : span (Z_B 3) 0 0 = true := rfl
theorem h_B_4_0 : span (Z_B 4) 12 0 = true := by decide +kernel
theorem h_B_4_12 : span (Z_B 4) 4 12 = true := by decide +kernel
theorem z_B_4 : span (Z_B 4) 16 0 = true := (@span_join (Z_B 4) 12 0 4 h_B_4_0 h_B_4_12)
theorem h_B_5_0 : span (Z_B 5) 12 0 = true := by decide +kernel
theorem h_B_5_12 : span (Z_B 5) 12 12 = true := by decide +kernel
theorem h_B_5_24 : span (Z_B 5) 12 24 = true := by decide +kernel
theorem h_B_5_36 : span (Z_B 5) 12 36 = true := by decide +kernel
theorem h_B_5_48 : span (Z_B 5) 12 48 = true := by decide +kernel
theorem h_B_5_60 : span (Z_B 5) 12 60 = true := by decide +kernel
theorem h_B_5_72 : span (Z_B 5) 12 72 = true := by decide +kernel
theorem h_B_5_84 : span (Z_B 5) 12 84 = true := by decide +kernel
theorem h_B_5_96 : span (Z_B 5) 2 96 = true := by decide +kernel
theorem z_B_5 : span (Z_B 5) 98 0 = true := (@span_join (Z_B 5) 12 0 86 h_B_5_0 (@span_join (Z_B 5) 12 12 74 h_B_5_12 (@span_join (Z_B 5) 12 24 62 h_B_5_24 (@span_join (Z_B 5) 12 36 50 h_B_5_36 (@span_join (Z_B 5) 12 48 38 h_B_5_48 (@span_join (Z_B 5) 12 60 26 h_B_5_60 (@span_join (Z_B 5) 12 72 14 h_B_5_72 (@span_join (Z_B 5) 12 84 2 h_B_5_84 h_B_5_96))))))))
theorem h_B_6_0 : span (Z_B 6) 12 0 = true := by decide +kernel
theorem h_B_6_12 : span (Z_B 6) 12 12 = true := by decide +kernel
theorem h_B_6_24 : span (Z_B 6) 12 24 = true := by decide +kernel
theorem h_B_6_36 : span (Z_B 6) 12 36 = true := by decide +kernel
theorem h_B_6_48 : span (Z_B 6) 12 48 = true := by decide +kernel
theorem h_B_6_60 : span (Z_B 6) 12 60 = true := by decide +kernel
theorem h_B_6_72 : span (Z_B 6) 12 72 = true := by decide +kernel
theorem h_B_6_84 : span (Z_B 6) 12 84 = true := by decide +kernel
theorem h_B_6_96 : span (Z_B 6) 12 96 = true := by decide +kernel
theorem h_B_6_108 : span (Z_B 6) 12 108 = true := by decide +kernel
theorem h_B_6_120 : span (Z_B 6) 12 120 = true := by decide +kernel
theorem h_B_6_132 : span (Z_B 6) 12 132 = true := by decide +kernel
theorem h_B_6_144 : span (Z_B 6) 12 144 = true := by decide +kernel
theorem h_B_6_156 : span (Z_B 6) 12 156 = true := by decide +kernel
theorem h_B_6_168 : span (Z_B 6) 12 168 = true := by decide +kernel
theorem h_B_6_180 : span (Z_B 6) 12 180 = true := by decide +kernel
theorem h_B_6_192 : span (Z_B 6) 12 192 = true := by decide +kernel
theorem h_B_6_204 : span (Z_B 6) 12 204 = true := by decide +kernel
theorem h_B_6_216 : span (Z_B 6) 12 216 = true := by decide +kernel
theorem h_B_6_228 : span (Z_B 6) 12 228 = true := by decide +kernel
theorem h_B_6_240 : span (Z_B 6) 12 240 = true := by decide +kernel
theorem h_B_6_252 : span (Z_B 6) 12 252 = true := by decide +kernel
theorem h_B_6_264 : span (Z_B 6) 12 264 = true := by decide +kernel
theorem h_B_6_276 : span (Z_B 6) 12 276 = true := by decide +kernel
theorem h_B_6_288 : span (Z_B 6) 12 288 = true := by decide +kernel
theorem h_B_6_300 : span (Z_B 6) 12 300 = true := by decide +kernel
theorem h_B_6_312 : span (Z_B 6) 12 312 = true := by decide +kernel
theorem h_B_6_324 : span (Z_B 6) 12 324 = true := by decide +kernel
theorem h_B_6_336 : span (Z_B 6) 12 336 = true := by decide +kernel
theorem h_B_6_348 : span (Z_B 6) 12 348 = true := by decide +kernel
theorem h_B_6_360 : span (Z_B 6) 12 360 = true := by decide +kernel
theorem h_B_6_372 : span (Z_B 6) 12 372 = true := by decide +kernel
theorem h_B_6_384 : span (Z_B 6) 12 384 = true := by decide +kernel
theorem h_B_6_396 : span (Z_B 6) 12 396 = true := by decide +kernel
theorem h_B_6_408 : span (Z_B 6) 12 408 = true := by decide +kernel
theorem h_B_6_420 : span (Z_B 6) 12 420 = true := by decide +kernel
theorem h_B_6_432 : span (Z_B 6) 12 432 = true := by decide +kernel
theorem h_B_6_444 : span (Z_B 6) 12 444 = true := by decide +kernel
theorem h_B_6_456 : span (Z_B 6) 12 456 = true := by decide +kernel
theorem h_B_6_468 : span (Z_B 6) 12 468 = true := by decide +kernel
theorem h_B_6_480 : span (Z_B 6) 12 480 = true := by decide +kernel
theorem h_B_6_492 : span (Z_B 6) 12 492 = true := by decide +kernel
theorem h_B_6_504 : span (Z_B 6) 12 504 = true := by decide +kernel
theorem h_B_6_516 : span (Z_B 6) 12 516 = true := by decide +kernel
theorem h_B_6_528 : span (Z_B 6) 12 528 = true := by decide +kernel
theorem h_B_6_540 : span (Z_B 6) 12 540 = true := by decide +kernel
theorem h_B_6_552 : span (Z_B 6) 12 552 = true := by decide +kernel
theorem h_B_6_564 : span (Z_B 6) 12 564 = true := by decide +kernel
theorem h_B_6_576 : span (Z_B 6) 12 576 = true := by decide +kernel
theorem h_B_6_588 : span (Z_B 6) 12 588 = true := by decide +kernel
theorem h_B_6_600 : span (Z_B 6) 12 600 = true := by decide +kernel
theorem h_B_6_612 : span (Z_B 6) 12 612 = true := by decide +kernel
theorem h_B_6_624 : span (Z_B 6) 12 624 = true := by decide +kernel
theorem h_B_6_636 : span (Z_B 6) 12 636 = true := by decide +kernel
theorem h_B_6_648 : span (Z_B 6) 12 648 = true := by decide +kernel
theorem h_B_6_660 : span (Z_B 6) 12 660 = true := by decide +kernel
theorem h_B_6_672 : span (Z_B 6) 12 672 = true := by decide +kernel
theorem h_B_6_684 : span (Z_B 6) 12 684 = true := by decide +kernel
theorem h_B_6_696 : span (Z_B 6) 12 696 = true := by decide +kernel
theorem h_B_6_708 : span (Z_B 6) 12 708 = true := by decide +kernel
theorem h_B_6_720 : span (Z_B 6) 12 720 = true := by decide +kernel
theorem h_B_6_732 : span (Z_B 6) 12 732 = true := by decide +kernel
theorem h_B_6_744 : span (Z_B 6) 12 744 = true := by decide +kernel
theorem h_B_6_756 : span (Z_B 6) 12 756 = true := by decide +kernel
theorem h_B_6_768 : span (Z_B 6) 12 768 = true := by decide +kernel
theorem h_B_6_780 : span (Z_B 6) 12 780 = true := by decide +kernel
theorem h_B_6_792 : span (Z_B 6) 12 792 = true := by decide +kernel
theorem h_B_6_804 : span (Z_B 6) 12 804 = true := by decide +kernel
theorem h_B_6_816 : span (Z_B 6) 12 816 = true := by decide +kernel
theorem h_B_6_828 : span (Z_B 6) 12 828 = true := by decide +kernel
theorem h_B_6_840 : span (Z_B 6) 12 840 = true := by decide +kernel
theorem h_B_6_852 : span (Z_B 6) 12 852 = true := by decide +kernel
theorem h_B_6_864 : span (Z_B 6) 12 864 = true := by decide +kernel
theorem h_B_6_876 : span (Z_B 6) 12 876 = true := by decide +kernel
theorem h_B_6_888 : span (Z_B 6) 10 888 = true := by decide +kernel
theorem z_B_6 : span (Z_B 6) 898 0 = true := (@span_join (Z_B 6) 12 0 886 h_B_6_0 (@span_join (Z_B 6) 12 12 874 h_B_6_12 (@span_join (Z_B 6) 12 24 862 h_B_6_24 (@span_join (Z_B 6) 12 36 850 h_B_6_36 (@span_join (Z_B 6) 12 48 838 h_B_6_48 (@span_join (Z_B 6) 12 60 826 h_B_6_60 (@span_join (Z_B 6) 12 72 814 h_B_6_72 (@span_join (Z_B 6) 12 84 802 h_B_6_84 (@span_join (Z_B 6) 12 96 790 h_B_6_96 (@span_join (Z_B 6) 12 108 778 h_B_6_108 (@span_join (Z_B 6) 12 120 766 h_B_6_120 (@span_join (Z_B 6) 12 132 754 h_B_6_132 (@span_join (Z_B 6) 12 144 742 h_B_6_144 (@span_join (Z_B 6) 12 156 730 h_B_6_156 (@span_join (Z_B 6) 12 168 718 h_B_6_168 (@span_join (Z_B 6) 12 180 706 h_B_6_180 (@span_join (Z_B 6) 12 192 694 h_B_6_192 (@span_join (Z_B 6) 12 204 682 h_B_6_204 (@span_join (Z_B 6) 12 216 670 h_B_6_216 (@span_join (Z_B 6) 12 228 658 h_B_6_228 (@span_join (Z_B 6) 12 240 646 h_B_6_240 (@span_join (Z_B 6) 12 252 634 h_B_6_252 (@span_join (Z_B 6) 12 264 622 h_B_6_264 (@span_join (Z_B 6) 12 276 610 h_B_6_276 (@span_join (Z_B 6) 12 288 598 h_B_6_288 (@span_join (Z_B 6) 12 300 586 h_B_6_300 (@span_join (Z_B 6) 12 312 574 h_B_6_312 (@span_join (Z_B 6) 12 324 562 h_B_6_324 (@span_join (Z_B 6) 12 336 550 h_B_6_336 (@span_join (Z_B 6) 12 348 538 h_B_6_348 (@span_join (Z_B 6) 12 360 526 h_B_6_360 (@span_join (Z_B 6) 12 372 514 h_B_6_372 (@span_join (Z_B 6) 12 384 502 h_B_6_384 (@span_join (Z_B 6) 12 396 490 h_B_6_396 (@span_join (Z_B 6) 12 408 478 h_B_6_408 (@span_join (Z_B 6) 12 420 466 h_B_6_420 (@span_join (Z_B 6) 12 432 454 h_B_6_432 (@span_join (Z_B 6) 12 444 442 h_B_6_444 (@span_join (Z_B 6) 12 456 430 h_B_6_456 (@span_join (Z_B 6) 12 468 418 h_B_6_468 (@span_join (Z_B 6) 12 480 406 h_B_6_480 (@span_join (Z_B 6) 12 492 394 h_B_6_492 (@span_join (Z_B 6) 12 504 382 h_B_6_504 (@span_join (Z_B 6) 12 516 370 h_B_6_516 (@span_join (Z_B 6) 12 528 358 h_B_6_528 (@span_join (Z_B 6) 12 540 346 h_B_6_540 (@span_join (Z_B 6) 12 552 334 h_B_6_552 (@span_join (Z_B 6) 12 564 322 h_B_6_564 (@span_join (Z_B 6) 12 576 310 h_B_6_576 (@span_join (Z_B 6) 12 588 298 h_B_6_588 (@span_join (Z_B 6) 12 600 286 h_B_6_600 (@span_join (Z_B 6) 12 612 274 h_B_6_612 (@span_join (Z_B 6) 12 624 262 h_B_6_624 (@span_join (Z_B 6) 12 636 250 h_B_6_636 (@span_join (Z_B 6) 12 648 238 h_B_6_648 (@span_join (Z_B 6) 12 660 226 h_B_6_660 (@span_join (Z_B 6) 12 672 214 h_B_6_672 (@span_join (Z_B 6) 12 684 202 h_B_6_684 (@span_join (Z_B 6) 12 696 190 h_B_6_696 (@span_join (Z_B 6) 12 708 178 h_B_6_708 (@span_join (Z_B 6) 12 720 166 h_B_6_720 (@span_join (Z_B 6) 12 732 154 h_B_6_732 (@span_join (Z_B 6) 12 744 142 h_B_6_744 (@span_join (Z_B 6) 12 756 130 h_B_6_756 (@span_join (Z_B 6) 12 768 118 h_B_6_768 (@span_join (Z_B 6) 12 780 106 h_B_6_780 (@span_join (Z_B 6) 12 792 94 h_B_6_792 (@span_join (Z_B 6) 12 804 82 h_B_6_804 (@span_join (Z_B 6) 12 816 70 h_B_6_816 (@span_join (Z_B 6) 12 828 58 h_B_6_828 (@span_join (Z_B 6) 12 840 46 h_B_6_840 (@span_join (Z_B 6) 12 852 34 h_B_6_852 (@span_join (Z_B 6) 12 864 22 h_B_6_864 (@span_join (Z_B 6) 12 876 10 h_B_6_876 h_B_6_888))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h_B_7_0 : span (Z_B 7) 12 0 = true := by decide +kernel
theorem h_B_7_12 : span (Z_B 7) 12 12 = true := by decide +kernel
theorem h_B_7_24 : span (Z_B 7) 12 24 = true := by decide +kernel
theorem h_B_7_36 : span (Z_B 7) 12 36 = true := by decide +kernel
theorem h_B_7_48 : span (Z_B 7) 12 48 = true := by decide +kernel
theorem h_B_7_60 : span (Z_B 7) 12 60 = true := by decide +kernel
theorem h_B_7_72 : span (Z_B 7) 12 72 = true := by decide +kernel
theorem h_B_7_84 : span (Z_B 7) 12 84 = true := by decide +kernel
theorem h_B_7_96 : span (Z_B 7) 12 96 = true := by decide +kernel
theorem h_B_7_108 : span (Z_B 7) 12 108 = true := by decide +kernel
theorem h_B_7_120 : span (Z_B 7) 12 120 = true := by decide +kernel
theorem h_B_7_132 : span (Z_B 7) 12 132 = true := by decide +kernel
theorem h_B_7_144 : span (Z_B 7) 12 144 = true := by decide +kernel
theorem h_B_7_156 : span (Z_B 7) 12 156 = true := by decide +kernel
theorem h_B_7_168 : span (Z_B 7) 12 168 = true := by decide +kernel
theorem h_B_7_180 : span (Z_B 7) 12 180 = true := by decide +kernel
theorem h_B_7_192 : span (Z_B 7) 12 192 = true := by decide +kernel
theorem h_B_7_204 : span (Z_B 7) 12 204 = true := by decide +kernel
theorem h_B_7_216 : span (Z_B 7) 12 216 = true := by decide +kernel
theorem h_B_7_228 : span (Z_B 7) 12 228 = true := by decide +kernel
theorem h_B_7_240 : span (Z_B 7) 12 240 = true := by decide +kernel
theorem h_B_7_252 : span (Z_B 7) 12 252 = true := by decide +kernel
theorem h_B_7_264 : span (Z_B 7) 12 264 = true := by decide +kernel
theorem h_B_7_276 : span (Z_B 7) 12 276 = true := by decide +kernel
theorem h_B_7_288 : span (Z_B 7) 12 288 = true := by decide +kernel
theorem h_B_7_300 : span (Z_B 7) 12 300 = true := by decide +kernel
theorem h_B_7_312 : span (Z_B 7) 12 312 = true := by decide +kernel
theorem h_B_7_324 : span (Z_B 7) 12 324 = true := by decide +kernel
theorem h_B_7_336 : span (Z_B 7) 12 336 = true := by decide +kernel
theorem h_B_7_348 : span (Z_B 7) 12 348 = true := by decide +kernel
theorem h_B_7_360 : span (Z_B 7) 12 360 = true := by decide +kernel
theorem h_B_7_372 : span (Z_B 7) 12 372 = true := by decide +kernel
theorem h_B_7_384 : span (Z_B 7) 12 384 = true := by decide +kernel
theorem h_B_7_396 : span (Z_B 7) 12 396 = true := by decide +kernel
theorem h_B_7_408 : span (Z_B 7) 12 408 = true := by decide +kernel
theorem h_B_7_420 : span (Z_B 7) 12 420 = true := by decide +kernel
theorem h_B_7_432 : span (Z_B 7) 12 432 = true := by decide +kernel
theorem h_B_7_444 : span (Z_B 7) 12 444 = true := by decide +kernel
theorem h_B_7_456 : span (Z_B 7) 12 456 = true := by decide +kernel
theorem h_B_7_468 : span (Z_B 7) 12 468 = true := by decide +kernel
theorem h_B_7_480 : span (Z_B 7) 12 480 = true := by decide +kernel
theorem h_B_7_492 : span (Z_B 7) 12 492 = true := by decide +kernel
theorem h_B_7_504 : span (Z_B 7) 12 504 = true := by decide +kernel
theorem h_B_7_516 : span (Z_B 7) 12 516 = true := by decide +kernel
theorem h_B_7_528 : span (Z_B 7) 12 528 = true := by decide +kernel
theorem h_B_7_540 : span (Z_B 7) 12 540 = true := by decide +kernel
theorem h_B_7_552 : span (Z_B 7) 12 552 = true := by decide +kernel
theorem h_B_7_564 : span (Z_B 7) 12 564 = true := by decide +kernel
theorem h_B_7_576 : span (Z_B 7) 12 576 = true := by decide +kernel
theorem h_B_7_588 : span (Z_B 7) 12 588 = true := by decide +kernel
theorem h_B_7_600 : span (Z_B 7) 12 600 = true := by decide +kernel
theorem h_B_7_612 : span (Z_B 7) 12 612 = true := by decide +kernel
theorem h_B_7_624 : span (Z_B 7) 12 624 = true := by decide +kernel
theorem h_B_7_636 : span (Z_B 7) 12 636 = true := by decide +kernel
theorem h_B_7_648 : span (Z_B 7) 12 648 = true := by decide +kernel
theorem h_B_7_660 : span (Z_B 7) 12 660 = true := by decide +kernel
theorem h_B_7_672 : span (Z_B 7) 12 672 = true := by decide +kernel
theorem h_B_7_684 : span (Z_B 7) 12 684 = true := by decide +kernel
theorem h_B_7_696 : span (Z_B 7) 12 696 = true := by decide +kernel
theorem h_B_7_708 : span (Z_B 7) 12 708 = true := by decide +kernel
theorem h_B_7_720 : span (Z_B 7) 12 720 = true := by decide +kernel
theorem h_B_7_732 : span (Z_B 7) 12 732 = true := by decide +kernel
theorem h_B_7_744 : span (Z_B 7) 12 744 = true := by decide +kernel
theorem h_B_7_756 : span (Z_B 7) 12 756 = true := by decide +kernel
theorem h_B_7_768 : span (Z_B 7) 12 768 = true := by decide +kernel
theorem h_B_7_780 : span (Z_B 7) 12 780 = true := by decide +kernel
theorem h_B_7_792 : span (Z_B 7) 12 792 = true := by decide +kernel
theorem h_B_7_804 : span (Z_B 7) 12 804 = true := by decide +kernel
theorem h_B_7_816 : span (Z_B 7) 12 816 = true := by decide +kernel
theorem h_B_7_828 : span (Z_B 7) 12 828 = true := by decide +kernel
theorem h_B_7_840 : span (Z_B 7) 12 840 = true := by decide +kernel
theorem h_B_7_852 : span (Z_B 7) 12 852 = true := by decide +kernel
theorem h_B_7_864 : span (Z_B 7) 12 864 = true := by decide +kernel
theorem h_B_7_876 : span (Z_B 7) 9 876 = true := by decide +kernel
theorem z_B_7 : span (Z_B 7) 885 0 = true := (@span_join (Z_B 7) 12 0 873 h_B_7_0 (@span_join (Z_B 7) 12 12 861 h_B_7_12 (@span_join (Z_B 7) 12 24 849 h_B_7_24 (@span_join (Z_B 7) 12 36 837 h_B_7_36 (@span_join (Z_B 7) 12 48 825 h_B_7_48 (@span_join (Z_B 7) 12 60 813 h_B_7_60 (@span_join (Z_B 7) 12 72 801 h_B_7_72 (@span_join (Z_B 7) 12 84 789 h_B_7_84 (@span_join (Z_B 7) 12 96 777 h_B_7_96 (@span_join (Z_B 7) 12 108 765 h_B_7_108 (@span_join (Z_B 7) 12 120 753 h_B_7_120 (@span_join (Z_B 7) 12 132 741 h_B_7_132 (@span_join (Z_B 7) 12 144 729 h_B_7_144 (@span_join (Z_B 7) 12 156 717 h_B_7_156 (@span_join (Z_B 7) 12 168 705 h_B_7_168 (@span_join (Z_B 7) 12 180 693 h_B_7_180 (@span_join (Z_B 7) 12 192 681 h_B_7_192 (@span_join (Z_B 7) 12 204 669 h_B_7_204 (@span_join (Z_B 7) 12 216 657 h_B_7_216 (@span_join (Z_B 7) 12 228 645 h_B_7_228 (@span_join (Z_B 7) 12 240 633 h_B_7_240 (@span_join (Z_B 7) 12 252 621 h_B_7_252 (@span_join (Z_B 7) 12 264 609 h_B_7_264 (@span_join (Z_B 7) 12 276 597 h_B_7_276 (@span_join (Z_B 7) 12 288 585 h_B_7_288 (@span_join (Z_B 7) 12 300 573 h_B_7_300 (@span_join (Z_B 7) 12 312 561 h_B_7_312 (@span_join (Z_B 7) 12 324 549 h_B_7_324 (@span_join (Z_B 7) 12 336 537 h_B_7_336 (@span_join (Z_B 7) 12 348 525 h_B_7_348 (@span_join (Z_B 7) 12 360 513 h_B_7_360 (@span_join (Z_B 7) 12 372 501 h_B_7_372 (@span_join (Z_B 7) 12 384 489 h_B_7_384 (@span_join (Z_B 7) 12 396 477 h_B_7_396 (@span_join (Z_B 7) 12 408 465 h_B_7_408 (@span_join (Z_B 7) 12 420 453 h_B_7_420 (@span_join (Z_B 7) 12 432 441 h_B_7_432 (@span_join (Z_B 7) 12 444 429 h_B_7_444 (@span_join (Z_B 7) 12 456 417 h_B_7_456 (@span_join (Z_B 7) 12 468 405 h_B_7_468 (@span_join (Z_B 7) 12 480 393 h_B_7_480 (@span_join (Z_B 7) 12 492 381 h_B_7_492 (@span_join (Z_B 7) 12 504 369 h_B_7_504 (@span_join (Z_B 7) 12 516 357 h_B_7_516 (@span_join (Z_B 7) 12 528 345 h_B_7_528 (@span_join (Z_B 7) 12 540 333 h_B_7_540 (@span_join (Z_B 7) 12 552 321 h_B_7_552 (@span_join (Z_B 7) 12 564 309 h_B_7_564 (@span_join (Z_B 7) 12 576 297 h_B_7_576 (@span_join (Z_B 7) 12 588 285 h_B_7_588 (@span_join (Z_B 7) 12 600 273 h_B_7_600 (@span_join (Z_B 7) 12 612 261 h_B_7_612 (@span_join (Z_B 7) 12 624 249 h_B_7_624 (@span_join (Z_B 7) 12 636 237 h_B_7_636 (@span_join (Z_B 7) 12 648 225 h_B_7_648 (@span_join (Z_B 7) 12 660 213 h_B_7_660 (@span_join (Z_B 7) 12 672 201 h_B_7_672 (@span_join (Z_B 7) 12 684 189 h_B_7_684 (@span_join (Z_B 7) 12 696 177 h_B_7_696 (@span_join (Z_B 7) 12 708 165 h_B_7_708 (@span_join (Z_B 7) 12 720 153 h_B_7_720 (@span_join (Z_B 7) 12 732 141 h_B_7_732 (@span_join (Z_B 7) 12 744 129 h_B_7_744 (@span_join (Z_B 7) 12 756 117 h_B_7_756 (@span_join (Z_B 7) 12 768 105 h_B_7_768 (@span_join (Z_B 7) 12 780 93 h_B_7_780 (@span_join (Z_B 7) 12 792 81 h_B_7_792 (@span_join (Z_B 7) 12 804 69 h_B_7_804 (@span_join (Z_B 7) 12 816 57 h_B_7_816 (@span_join (Z_B 7) 12 828 45 h_B_7_828 (@span_join (Z_B 7) 12 840 33 h_B_7_840 (@span_join (Z_B 7) 12 852 21 h_B_7_852 (@span_join (Z_B 7) 12 864 9 h_B_7_864 h_B_7_876)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h_B_8_0 : span (Z_B 8) 12 0 = true := by decide +kernel
theorem h_B_8_12 : span (Z_B 8) 12 12 = true := by decide +kernel
theorem h_B_8_24 : span (Z_B 8) 12 24 = true := by decide +kernel
theorem h_B_8_36 : span (Z_B 8) 12 36 = true := by decide +kernel
theorem h_B_8_48 : span (Z_B 8) 3 48 = true := by decide +kernel
theorem z_B_8 : span (Z_B 8) 51 0 = true := (@span_join (Z_B 8) 12 0 39 h_B_8_0 (@span_join (Z_B 8) 12 12 27 h_B_8_12 (@span_join (Z_B 8) 12 24 15 h_B_8_24 (@span_join (Z_B 8) 12 36 3 h_B_8_36 h_B_8_48))))
theorem h_B_9_0 : span (Z_B 9) 1 0 = true := by decide +kernel
theorem z_B_9 : span (Z_B 9) 1 0 = true := h_B_9_0
theorem base_B : ∀ s : ℕ, HasCircuitSize 6 f_B s → 10 ≤ s := by
  refine prove_base 6 84 9 f_B rows_B xs_B pool_B NN_B HT_B PT_B
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (11 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_B_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_9 i (Nat.zero_le i) hi
    )

end Leaf927

def tableFn (a : Nat) (x : Fin 6 → Bool) : Bool := a.testBit (tableIndex x)

def assignment (a : Nat) (i : Fin 6) : Bool := a.testBit i.val

lemma vectorSix (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i
  fin_cases i <;> rfl

lemma equalSix {f g : BFn 6}
    (h : ∀ a b c d e v : Bool, f ![a, b, c, d, e, v] = g ![a, b, c, d, e, v]) : f = g := by
  funext x
  rw [vectorSix x]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

lemma lo_0 (t : Nat) (h : HasCircuitSize 6 (tableFn 16764834917784791040) t) : 10 ≤ t := by
  let r : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  have eq : (fun x : Fin 6 → Bool => tableFn 16764834917784791040 (x ∘ r)) = (fun x : Fin 6 → Bool => (16764834917784791040 : ℕ).testBit (tableIndex x)) := by decide +kernel
  have mapped := yn r (tableFn 16764834917784791040) t h
  rw [eq] at mapped
  exact Leaf927.base_B t mapped


def tableSeven (x : Fin 7 → Bool) : Bool :=
  ((18373274708889042944 * 2 ^ 64 + 0) : ℕ).testBit (tableIndex x)

def jointCircuit : Circuit := ⟨[
  ⟨.and, [5, 2]⟩,
  ⟨.or, [0, 7]⟩,
  ⟨.and, [4, 8]⟩,
  ⟨.and, [2, 9]⟩,
  ⟨.or, [1, 7]⟩,
  ⟨.and, [3, 11]⟩,
  ⟨.or, [9, 12]⟩,
  ⟨.and, [5, 13]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.and, [16, 6]⟩], 17⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperSeven : HasCircuitSize 7 tableSeven 11 := by
  refine ⟨jointCircuit, by simp [FanInTwo, jointCircuit], by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerSeven (s : ℕ) (hs : HasCircuitSize 7 tableSeven s) : 11 ≤ s := by
  have dep : ∃ x : Fin 7 → Bool,
      tableSeven (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ tableSeven x :=
    ⟨fun _ => true, by decide +kernel⟩
  have varying : ∃ y z : Fin 6 → Bool,
      tableSeven (Fin.snoc y true) ≠ tableSeven (Fin.snoc z true) :=
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  obtain ⟨r, hr, hsmall⟩ := q115 6 tableSeven true s dep varying hs
  let π : Fin 6 → Fin 6 := ![4, 5, 3, 1, 2, 0]
  have mapped := yn π (fun y : Fin 6 → Bool => tableSeven (Fin.snoc y true)) r hsmall
  have same : (fun x : Fin 6 → Bool => tableSeven (Fin.snoc (x ∘ π) true))
      = tableFn 16764834917784791040 := by decide +kernel
  rw [same] at mapped
  have lower := lo_0 r mapped
  omega

end PEqualNP.Outside.V_meta_112387__k11

theorem PEqualNP.Outside.V_meta_112387__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18373274708889042944 * 2 ^ 64 + 0) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18373274708889042944 * 2 ^ 64 + 0) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  exact ⟨PEqualNP.Outside.V_meta_112387__k11.upperSeven, PEqualNP.Outside.V_meta_112387__k11.lowerSeven⟩
