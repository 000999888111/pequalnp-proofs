import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_71535__k7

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

namespace Row
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩], 8⟩

def fn (x : Fin 4 → Bool) : Bool := (863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
92079106883612247889273199641432590108437841251043430071100415005510324265029703533413962542297471461206639883892148470377422023926062827763240234844616148800949138483073627446487934551769033958879082594287446434185000898779436490805903417239389548678455373273953936915807332363874712711648667149375004217345,
89884656743115795509559358376485729260757244473772717885128809153038838852631339317446073717794460300257732875670806505279632186431240742911944695435495597978165798420697103978801033394901363115950425659605336133354473833011342371770755988633570160414746114986274420970196003086002518079707359089330627911731,
96073004692715076221177955630790413471061762816007736971870752155500218707969799016032305121166354665337918404509490182038202532440825119028785204731495118262078427523807047052108919147075658764035126902942166304923377854191372898546097966893080923017731031289147504684624481835364527119528485980682940579840,
97565230440315986861347487831995282318630097303285418356301316195738993791842319505330698928788521720441170353949606999645283315574471844524690768564334337675987197839938705539592707825277100800871211703861711545282671201189132849311664190042073484923196272650662979982576256910341564567956763478349744208014,
99018005395843617359554396991431428487639514807577655020307289172419441430355043120444522867762777771764478422283927398596836355276294865543845870973534136182576019196346405723794278942549046582690779767573196412171039367477080683126361107900527124657743218349119959702551569329507269415138093023898432962560,
89884656743115795658115887607226211049414426318889880448959221492185506671917877385540776476080623040098331211691093030448897081096767677791890204861663229450833024866416839542523676276149967829437884293022397855323697384341827391921316955916378686639145792566446939372291743007593379263762788953982364979409,
89884656743115795686279463947158896095228849636320758261999977118183829789613145863692186494066036721652837634734017764435483497789205480720323118337573127834202114207845329013629262533182637628486826005864511824309975782532881281222685112197310721631497436737829168593487687921919688374691631888456969355264,
89884659652094241014903925864876959012942276367880966524723769481442153281470393021304326076727841737093857529207557702391870678610762985234763755673715203803083330334645867116295981586322358891048068651807228559583091895312201977763102617322531658345049700981815241261931027136536778630391114800869903696119,
89884656743115795759404936538356551647483280921147674400247568337621345603383305184932819486055260577071411034440874775148725437951765563853729523595461927667443746752254056941862670785051336817552796595039068877662723620878903944752704288686647533766104334370547003673922281914304809698247975268397426409472,
89884656743115795782368641252576210274973009830863013035307785639598936198359990876241978598348527321474175508800007670260147804398041341517976560187031536227164866387109008266813854530436437428522179659672924959341757751628791493290786572531147263364150649621089570868754519217056241348030523007969550925824,
89884656743115795386465259539451247906101046517730483131230790485011197424952003396036255357198543308802867177145304276060177312665968510902481984554446995048938638150592632288115842357082314269078478693841376985117896871297009154111487470888562884791212696405896702510566889107746873372113091057510430801920,
105816361040742252454292513956782083429923774221185181091175257432692343718168346892417242382361079318077655415011241506278702663580065919198467135430820199877680961407160711275338889070912169661117416268245600891537542292538920670944404826443922143958229678255214643684653271261949196159683708215741393141760,
89884660897304438964289913242290400264442263768789330556718635699116130839515007571988729443802525288937827681239240149532430338992831163768829361372166526550548563654296016980824536904992485873882206889767734111063874716859439438024042907194311859510481506252463641688007300219397017296935076792391750910316,
89884656743115795386726379708579935393960744548763384909362897585736276818007992805666597554289832893662095813936382415879982540350416602307698356597643920800853953735971849670575096668058583233360010816473858382913466843990960885461864124533989012099998020531696335659749473615652731957403128867482516615168,
89884656743116990395850593452938465934064634855082605807081119129627472542532861488652468167514726434178524405377905144530754840333812141106178039642570100421546901565339357432678461308598553138362426884256755779118643159096505864616118853705799488875514087960394706938664875949586839556502376187678324424704,
112586329249407544342797205013889449572559254045798103113844103755456025020451724622236830111288779390666515382073556197630066452112548217385039277480596269590468604467435679682719954189972365672054205824041158809880122237462816381663342395905966150378766931981505248994621939265228287942955779053558485155840,
113903642245000878022636527720827254560604316470547545828244354228873658464209924041045026923438884662697108089611999473474700919382333794343403879559275017679019195311492871891519504034804745274442656997967540461043586574021445217792686932876251702382909565779767394720160598026492108453528267678216836087808,
89896871941237718833924071585049920890765921879700974631357780885407971192463645464312314066267329163637498330418045605472048549984390028760461391855169804635188828299145608959970453468002756757789167130400758701147971985337929797687347515566044617084117784463023189865216929650983367126122468814604145262592,
116582178672466655442653798026328357094302151960896537865593563302640379825331431478145615018398188618802232273357801549691156948484589659931319581414632349720593556867711973024343213922290550586651844134768099808757070484329814182388270247611404579259059781875042673446418495779365318522605514376458612506624,
119436356829917817242237924959928402164212816758210013870644506301227173081738678971227456627807062920355338457589783849138906672251147195361340571452247440926678123956449708502053358717630542056737121654851726856937005857731131869266087829433249028220896607734899116247430263525447137265843335228783481524833,
89884656743115795386878256703306695646565676849982838274607511802120374468717200875496145730438840426903230427707694467898668421770164751403166988575713568121295165212251701831278510733536487050053533674430005434924130234525481727737121873362069904511618830725598092175011366592100446990904900921603617981090,
89884656743117534262334941664087142295625082292716014903625694971249371997035454987215029496146083155187492398790270768436207887118689622233021103238213981192313202371807696443093668434018712964466349877295085771156139025065010630205565579328739937996827923267200838175823806581527873294590447295536501358592,
89884656743115795386465259539451260314682993832235789454987658604153247129904459118286652577654047027843761717579010126359754274639165967400158133670645640669584368624572937078262850318687959633313236855533948256792250113784498388829039937006138066547868959876159101594770759984424430347383249004006591168512,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
1386334847060407429789207092071541851718218537687908287585239790307310653902812811519987203052069789048695605480701785914487078912]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
120970123720271726194313792021440011261866677883341945225336521611302655017862096786796110331894518989727827004028288866975290608319117840646361968714168568556758755961163411374140113903146480161754336687022956902647111409074432686812278635524337983245073803533668989858406956731601373860706425195798741244603,
174473304008627701444581033992418467308579981188511920273243572558444625505056372275221339473817397155426699591641961095610246131116572807565048861453714206526085353349939908045653808274446460062336337189826859341457488627059531262496528251184906973692987516854695457779785260289406685655268183024013431276466,
97053605791226463752235865904019559205168559038008541301996767662700301261586170280419629861623006266138578125787120205522064201563684683691285767430010395131659229689041881794180864031085771502249802278160887818263290555925520966755924637998136716742193070810504795611031515657215178191837771108788295030784,
119738158030677989792595128058023287190409851105132216590059695103528342016889674293854409278426433645561070884533625740723896250490355185682831930270970214003889193714312414133906687030644742041296416969110610081755584787381713329878076247591350684206789649375947589810744522917511112370050762666059173300926,
131989511644331828549944732063420512579757150381403639818526351262613525602141604786181525944541310559523767130734708774897226463399889858720191567201988850634640839071530055354554391968879405488837851513563930161601287895932058146630919108120165385333591513768447105402174641833058906843506833438476187552165,
121805655813895856895020439499508867996366875857245453100340724109516623126260669634847241567967523289394247712222149101053759566557051009188193319316862819947366355096059283449974731498567306910664680671738743951970470180052641635478118101116283950419768388330723169571548271833331509826475325167178547952340,
94590809409479460168181797623599960942473104329292240963938026107736076915175450713004937216371109726423272848316426466306323773056980932645574714189182856352281371603719136851984511914581177311526479798144285180808241701486138253175025074898277571538594337317267198315082009730065161601065644946777603115698,
117139740730590102676639221974994533344624180712846393875624305829975324378454995279746587909159560734690236608744078960221986708547953216406418308599361593324263698459524935892848864123564996745822657530970855765228733132186407881769325835154390250221108516900760389919417146203564169798603696234213036980226,
108377823826759352311045299032305565796337193320260719241513268981713366213565934757982421785739655122218264621402104053209761645280353205567861648253345850625789278349377940005257979905630408810763650458367682841000603260246440213447640606281104503071248439951694790555097082174907223769472990893628112206141,
92570677742057379053388615142744569089122650756951103322672489929575889979825950594733667939644910182004299681275392355846377271693752302758377268673823918166390166872411180461515448211210891742434538947966991884927575439518732345067799978654245871038322981541496765493032854090124569778921817084169811919012,
121022232817453812447223012447224266016263212238254065614407122696747699811131498246281027093631525391549650614248208837868082180729430102935945686017722990428828269778212782266351567376009059689982947396670285887192684113131548198200256152794090928492031021445267191743817727426407748647011042407188574384137,
96915876460595452493372059325849474331690794074481250530108809377414343143301406211006015206368579563770290858395087938913171692581214448407730891726193472759477701451657602256447849003582229188929736407831408955863784274616493397606375340123403975470117798708403963367699112456278854133513787654434888610741,
98276564123242127341009200666104457399715205677194655871380391051116901868114987563745984898212761061167442311999748151920298541113195559062806537948110558953364017154976116785819309678165825535387494686781517975187521360097499258858508331231757711795935037994905721594601917378553860333733833351048554940837,
128777084260766637215619191984831686403821909101816421926772342821472546748731960415197174756369976908114520906156820800918531042443949520098770080311445979995205619647190052816792570256786608806703560661766202683099265098617574791483824255667175743224180551313018907114926257396890905621417322882998271490477,
98942785332464360106972182412457032492736388785203774393025280629680132986334570594047236323364877950130577709628469615496726882824994138989935335642125646988474215591295370240686427693760185322099121990482331860063899038674798109714106152474443002526498352866301920408181921791747354937562443389177140117673,
96080956606923902741805878702561438458113154961064638057966883723257392114695478527033047573263111213527681646961515235575805432555756175514053357747395138756700433538448772666010085039248737884982095731964151458553498404113994777825127361667407437034728178271835674336663631824119459862580219982359770346275,
101443906597457002738639954603967404910316885522975943708038851441706895049735143498971034316735359814949921957051251145068808284576628952905488290137015518507154769323801008734631010968207591563561498634412055181021193636284456492291192553402977402017299787955175698942521609132169600408961318483769589510517,
90016479801877873426122775196252685682647903107409905493440479739524921765773150150211831591447481058010186043798354421800864808177239800900127310518683213574744963433739977436454489562152713730180848438421441491194877185906273648306013115886893200402149922747442345875411550026529993514061723989762897377288,
99162423314456516304894921095998781474365121698316663183653230040908829702332986166485299207165893310392550037490996951507202595244430836844740552707370837449211192173023986585704480840208587243629498200804362139084629634441459208220660053790465815689762980367273227050757643225280484624870592829393533425828,
122832649668464026440018303221215707072641404703095492822704069594556152543532206792094452839172750981317770133745391397642012877723023175916909121278930961271445604951324318330945506616204196449657816996624435241405090232762249287939987781784784056964046411604317631192087731800638360864379412051042713987878,
97216547330510386068510392765790989731431363074800857269923626696429420523565036987400669660072111802902449165397431563571472778627156729545958174947667998267835320843929777848765812009953375587437437836555575640316654755522090228900804252103762158644126267331896697433399005421356523882750706551504417446576,
138383569403549695713477945636219416198265779716735811566643329025250574415844449271149079584479128083697005800849451675005687886166256212752327356665013206148999132062102889230976734133204485192411824835596297837962807886759681740204660354072582294735051010172707744086945065994074174233338025677493182573431,
121022061331620186993584724253413803077099736708582223036767426947799419200766150758141837949864064954570937927593847207259483458242965007024785612912872633001769796167047220403018901242670333538007076589859782347184519813972871588835125405208641095906975287707007837338312646255131167726943445392501104253087,
118469920136799725561106738441422312039553311725319805400007102547083284798051446454714096040759070012427328962610156042285264311144840137971722152027884858717948018470702274499176369011983062095482321764687835215770342777177621638664510930827293961046948983376151483606269494602381378219774562404328852046773,
108669297240118979494208896165571250461864805575272940815785938977452793915366242788530487206626509558850947013571537764447568071467439067448602299329918213710480188787879568577328718891320374627418667415638124250419490628221028106549186450566746882625966338958281752322528373888479647162672865042578516763257,
95615239929286169603205267672039513805400066126444840666599759495741884474198762737586190212035349966617246022361179868552082615553602804435069934566076512428784933782521888156542227771987193907905106141223944061643945822870673515409481162779012025607554150310022365893828287703473286247029467631746384513549,
104078011453857989587712445977776859180446347028814815328714430262055668429887421446911599755622376084450722559207833020757932327545220196149429626313743369936354862574221133895284131560846439683098718173179661910663560171342201680965595602688796669893483570255652376114321175829502921027304437423189222760815,
121704183541632955709313034407710613892771913616284009663137523030193395722051246071626167996688873089250085608237267043773179888870410932200072358333147408032497805585290241707316829508675180163936350471001331704933577568661427221392458519570536013695278995478234775765367310235771875218236734490277680007229,
104873669630864546927834176504431480492292024047528401780183880763221036961913856862262627870269532684041363240998121048282079066374604139974662400111671149798515866797211071953646853628928954369346060191460634685641344151028853031247908499115117559373373774560277664756655312383500122537141709630137114655099,
117418721714507589414744170906385360911238750993790507696299949494161413938560477190853980135156790145486722317643191520696086322578207759145703518936025750838430857363422438041669870288635570776923474180408813044390831816795797435524687971248504558987702819191076224190830368077970325175461457962918548408327,
118382056410133836657595400799227481805034496663594632727994480421563190161753079921007416316940732987471981248729731432804101865923794304752266900149661695391505856839196914385885819115828318697482555872319298124269436710259393617371255202292673308435897708245788716886782822049743608956609764995858759406363,
119461022206657154457849918755108692156243304617286396447272507670840316235202570817662741228368256072548537562019559411052874724845003030268943505675511239732388107393292823438270791101040234734228145361084305943079954891181729051706647290147180502071826225841011413739447865064512469603945766933430944420469,
131857823173705743832655942158656569560849485070757007608082310162280602110489251789949241512528511157641705594868543861178129128698836074392225815343770429890638903260044991613262762064786855215846540774895882732579373394964828580715928265318338399632030160147136025272653155699567162730380423411081489623471,
97407958847056987131140138564456149746030169025112640463342204100565326165633844427389645837991024609045598265541938607313215145686317414467228499808051256000906550972161623642529333733412254930451667237721756455351001454350051413122423471472247084709140904289171254481677493731559939775264935960382264851155,
125231692632201019398145169969232770492506977325767291824431446236180314031585833244682277252414614529467602093367278925625566480677050129572221819767409018502946089955172916821755469148692713254967642409204043865271773712537279912571438861581848964444115549276709261909366715442319193190726619352543179199665,
106269077394975473979552032316419498686080463659271455481859252211284638460974644098266020405349232965291667840335126048097151010246796802172123188304466994701472109558779682588923581057955949715845740665508153044532043339117012460927761773154119700945318678421222987628895965680233299234928642557953660021057,
94676508656961566144322129008299203013465631801111952282983077471870996828322921051092579072235485859569138844957480493449587041754781064582071958633509597669568764354684253489861935540929456570349440491114521525195617525553246952481766616363623759711152549195360123496949996616207569373606713871146687384202,
97986271114675307952055536707686896186007936609283648496019016130276354394350697447288596795317968358263294174761820261004127956461394476782220428284808559191344338222755121842145151725078012490780949272821951806601601625915303475985151267340030068228827444184025110758918761044489947070049550810512466391413,
128952711638781959106269081791180229150793972264762760539550020404373943111589912039727945800614783854259607584717304566588520577162119198181388221012942250473824979863038171381741651860202169145515590231715513010373409473762413685147722140717260169671054704462776793736120233886444405227162183493083137047735,
120183645307547523402986994637863371418374073207842891940692842312113413954536088142238353442234582967613519537289373893521668068691064214546210993211387995804050144580820450147444516565109886137938617316331870095704733188148912942385691374298053818149447771175774227429434564792128009017349916054475479702311,
99207491023351164668533510892929430458523713169545727050694455603025435758310507834742184534877906431751499334160714612646757502147317247800780212402467742059237058545179591838216726508582493406844011469815587017134250291898679092196144764710812518047970229673316258461444818523494902399586086755149036739331,
176755952690882690226620913848616464765429465153856781394653275417881920650156999116016068348733359996412729114242011036142307081404832322115773473817324381652050252484048821200420056280799737172452720583308090466272238106469731701129981459026674005682847557880316282398321423249633230363223059077965988647771,
122459276213595033401470475501578238700702108256273867138082750169577876235458403358361340423269691578945913405822413211752654428927248219483297693650387724510701461634985474443734153131541114237218855737141371056917393669497326400872644216622769508671722640458955372871251824005413321144548134320011479423677,
89887066302778479436945092484149389461095174531503806343773327981706386767191625510810191669766398208209757589222817152668448781149669526575496732928599141227293160196959816356843686274195278325275019213399463976161008258712716393652982207714047169215020073280463158716807100378094361810394295604313876543909,
122547139940261287601152859249865120748561883034707313357455131880491108523144370956529928862600541182311080762249857790273647681346606300172371451118610055371914579902985141933731305186759610349780220615784876125120543556800855274818395307339508691495392003453570393857191681513282438181439757155485284580051,
94806983025621390335982184394556413691979857964310160276864210364970249247618476112070659100086310393333328706723526673016786303128817676415926455480411157075961995583231815219856227339146848628690747959035029107784758324986908950526331533495673475871237177640288809729083366825970047823902647636948995279273,
127502032537937331456521800685124163451474866761796965350913611404289102884791714371861077915013456081788139093884587871209499909773961783574959728720465162524144575589536477190831958198735076756826313538967596793154727019791443314949041108084662521976696235259921126552562528000034088039962122772215965972540,
108815238987158845911913529615758181623921094165202148323106808879132303700187731929137909880988790350891908214824042465833927921468774224449066535143620813534516276346721452437915569988457527662214193418890827296265775493272663321152714686441617846628639110158776716220836958782952612640004826838413780070409,
112813899152083704178732238763092403762006784187376460523662656046969749898045924911964253508560891422344152384839441577438404434195078799641288575057683165140865963427556513467469240270003887826865451877849514101480785922060117856320589343615710036807802013785539736944374350967782363756394502686347868576485,
92629283778707969766648091853849993490581529294717700724099929109623564612752075744522948778729068502960184490512929052401348074991274033966419330646018840188115846791502634813025549296859405596636877313434748839380421877969835174999069218518173886123478104548172643537639726521615000891766893788683666326970,
124298677330800994447928031147618292069202072144815571672403410774125055173240882128680984320847910899260726746977700269482738352943288263049383595758166361987060249254128723053325904297097419303761607148196191667360860798983997984866136518260471306043360017589609803469188718308046260121941359697894763025483,
92085878358981886953966309106573907329405933461264615989514779312880494274064182405318883696297963484262217737798389823369422300905808153887827780679107237535905316094263136591198387229999998155225956986502663507717395990628528106642627309710197630129130478650610023063806842963058243991284324656812433903852,
104078530213653025081750738335487974728590060434888594679376041478618679268704281496950401005966330553709669572758207151647559458076295942192654135616456542721301183726039854434929526457212282522413135634725022053933034176667638507848327437102795049002224092609377103714446716633739263589892573887286273537095,
115484356189062333692441759659054589476539893996321363832266483329056670406702361202134420521309627677085558740055267696366667479457128008462428185922699144806070133991018033271364173658804003024471505591660871605272515747780954715188498102154121340655501845130219585556690375753004895762992335945697437289276,
121011239072380178104970092412422864201586144238696373952060394087428929377998281117493072098014487178789950308839888437988304444877968494734629381966889176099383057257139270045650213972207389369714375277359734068136495921001911771809830236281601837603006640910416721393891651825514058807409403801601601331027,
90111072645341584037482177829534673185258283584565992331173979442459192969523189399396326620056466215215434996529816041737363570551501603021770277166737180146093718261163750333966088442175553819729113538303066793960675075696983270500016183708837464098333630643936295883658077639260836069277104019402374167477,
121022232817453812447222865778387773912997596748858459065519060213011099033371336427065647798688446354526787038918264410495102224195474717433379519025922208633187994275272272105801503076604892747931241773895419952420990873332714763476894907008492159541090887001866358009281134937750796893458426627659288349511,
90024167217879499391991875629503819678462509653025412758558722842248768528671465610296089034045122919885331198432590949062127635895558361174506468582788176695619492072680552074207984674760095260053516680072952955761979654790308541781752019561369002583824793449364098114981514434807195787565296450701415044021,
140322796751394231526403811830463958399035419730976062331568507570365541021693981546064901241228746443007728994922669936690028419225620204764496502918822409257093089755528441624826256181161940579408318038305051331057806006689082760935300458056057716781005650882194454415933806725410948534294885950617946836992,
106095428584565106626491139354394565689462910023457562743694082311832502761753427651178457885614465861742514062168676247303056612455474554311095927793634882314105296494948266749024131216462159938659880008017923533749278188338191639216150521840324202245803799886548188864827918504563366170886278955484118776266,
100518160666688945511321407708926727685733343167135654790174887541775573178726332431209703600309276919890623010848018413464443857862144700938060978453066400890890016864908590185538172482877170295494188019715033915210359674030337107455286122407209534809518507205708017569197917343794759335634394281718020020959,
106271027456976149676188063499395045773983936426434594853979082423114138335494832398799672925629605168731605926651350394436594952667624767717902175373510110709249403593275350281119103696843113623746990253287287811242046769779841159072057478798340761014416604572335746041548051544302047978730246072190508702277,
104078931359647721541414638516236644598806845494732989778415416785742462007222191843913059114998316811736957245657129511239486157642330397115746519656281979450719142250675061658639060066690241893748404751736857143648649252706441683173151697852449706582812802409844393729005640518872028388595390255423063034546,
99980325132753409942235723363189219478291518987851931098040336672919393830078154423216310646851243235377132353123406609445941392519847992408070315957072052643830835142809937870011668477563121415749552811079760631321336616441526870294273996344836865370284947424367360379305377578791075234170924232216432228178,
140498556666495592649102988185157147821630509710173840356551067960578256158856662391759072500293804210366949047744831312527282704266598679541127883922812470792173372901860324300982354889548907133965243104974514691512581873989042277691127359809506238871921366994091270809393339965463848739053308980348224040267,
116358878007038872188453011665952003435903954304711269367841652537431373979888746368866391622989945613914792504516004850251866141952436989446621485914348007353349007049838227893640973039606538824413648567924000584425072221537292071484307764535133437400549542438959000202496992594426633440247927943549648370121,
105860335752149055336204297945407077347195601846076104995841627067070380342888835177284062070763504257135308310838502190688604613479417541742692829135389151449935802159534692958575251211937011767844178609430932995183186619871514848949751341764294099610819535729740214047747664399673623851546369254684598923901,
112644897900252286054219247939603022393673500915246131244492324279352323048752657109285908357221935994121679392756013441847089123360256941962010595352236194677802636196204846779267532762434317972981729442343777882886764190484918082210839606215009873395161171993450813728059052093346733059275339781138195100709,
124779371619127922349139094597998033541134051379214746387443035453910449850964050822857451542419555636037560253757723014498975206985423250132724766572438247006306567807539013340708574990029666236412522804194168031182343020259282034385815462318423868824439342018853516064229292437018578908529078912695082704051,
108365655946680883854489097509526763155134344562027762355668065256324872339984893391352767184448818920756953823442455722293209246867363101665960157105601821602938996723152950679885067634241281074175159848064202807090621817321918548437333460995345689801822509216694310495733683688912314698739407145028158032017,
120349346675406011138755587363044088773997855018417708198988695652344478544523311530100810153199654734132462704066962043933683087073588192534601125859082242049315038010111786405702065458393854461998480997358039325676402794518056930117296100411230818055634616933560761710699113619035424920910171206278324238517,
115291549210165325415829642758501964781128219653128763074448768965758303807763370396647653830822713710668275675963589419790975694624525759698304148409650607286833587339920137525860007424309316575842916468967212342357937324724337172837653511698633539788355645058455445922962452524695182244601412832843983233293,
131155427830589990044208806296264734662784817371249860451375135911453583685357667880174740885214846157529884293249037375565088289082498625170742390619301356917872138073240646478231400655591861002913568169500750289914404794641290873471047440065356870548999549514694963761773266742695737688875648872625644685318,
119380489248883133134880699388379570186963887282402974958189026214413231633186205446476247483126339088399397577778324355138562194028504072544276867707483946490559233996140688521337404563747039671735086612829785465733754721590708921173300779544995095571744021408827928834520642128986782074004047234162067600066,
108903655209992972760411065907992431557640579023194846010945162302377489801433557810089491112983553225074567704554528196410654216683281468594955629517713513585820953071932155709401694378960244481647871183502355936606320203960370446731526725536043175709071389680031810593626041380156539478791620247232521364145,
108815236769147972735950519923298215219040868433647199841306040437678923213780909926845668573468281134880122716997705400802940652586654925448097427156467514585820758211158189385991750464392069706081766051199082103062996514851792966839320079902246418333453961362781788510824750543575697337107304154987325383361,
141069809737827488275891196816310876239146522593706423989795700650477264117023329917149962931171624804829790330065019788739531625649634006650277115906985096719609884840894900346875813111959995303397226787194568986471692301145490132047397019190098353307226445128469329292271022940743491648953902580492124625637,
123421547519249294254489682269073358545863841717435278199521237282321093513604585862526901837279262508156668714012652340120559254663262958758759946751019422369683682598762464546284222917368540709288527230191182489040859341693209365869024240662035437117778416805903980485152967902027408104285621891755814410689,
106668514821189269805215496307591077490988464431414505541119766058210145470710931024983989077132642553009069413479802483209556781519066246639454275376978405839404995465077564423009683518800171210638766997388313387518075075779417929736039579384229472199592152215739074474488837160512745517699843011876943879015,
124647618920788298919577241421015099014337387031841407113082129598265541592416788192315519309204083242268195572032613653867086143279234173979975878685451720990572282248072392025345239277241198990908789705915661139061019618052153799359919279583312125179614830912729065914714848545287283495377052258063371539787,
97705921342419269903856692837910537952233486413574651564609622999757681558618478454629210079295565147977554670453682613371056742856638104751167063418401926568502027013384891772627283078336456994648078864264831471994634669486987801141368186973073598460436212806954829968993360293880059883632942713228848859281,
131243227266797104499498664930296432072358355662376531907366533914525129693052055961163514747503868451431943710713080142710516257576801887978481500634137163743666059018531121609442533395149746521076411179044711531059154471451606961921757673252932027615768033726558910034794639077891454219939565528083727755693,
109556035208712617362579899300361206577009978238223133519343751580770061630498356047259390790130626724653216144139413198622513285690476039849515896407554306278694631243938210505134833940654705745672244165421070551500587747855159052454649309932428548320120982121104125461258108259238851251578871322716197982916,
127323240693589022587642640891456455957940075212699050427662864162685062414038433476891078085667792647972180327985754409289073496770624039762982681737986232685352547103619950922776995268732114492267969688669692104656832267532906258411229707402499819131427189768050597328104733388220808667444773431218941212785,
108757081944369051046075144259191802711276253260604784201230587553371730363963906341065800973201618891292927666405002565654233361234194827084002049093355643154366697382275759002800354783696011491133508038023547768809237426811100085874847456388167676653140915708097916650747424349316280352855781427360373901637,
123438206978545353859490261168892823239048871004271604874783936350972355303112797890575176286493917689147735173443877400092496361431887789885978938743209803811255292062734016435168769238178465829495410655697480805129964889098142399501730175866869469149915597499254654774126994629512764856123794561833654127264,
106096821504199396100199529661581365577970449808800335370066010926166441357116925790241416874121102297327094798103144933959097203179673985368665694999202107110932798613422372831443467749832812275182984097484078283250330800143427867848107236081039376464665920833251331866418800531298532381717251191525056616453,
121022232817433369435241845526791715305775506498517607372530801779008253783016778288505602369444995563179046806316246733225709554622681444201050289494921948544919421560823912140104074631311948993577984966897424774310455774482591093187642164885694417528081640201986628256513505478131351575683993807930788653859,
138339693679003132157941602999971253582556366441508745197521585386537493299398760262615984983135800041288911821079781800049405376246677277074117187628706809600055826442993530156294318990383527772200158402257647703587929201095116920682895342996428467390333026963393300008034899725133136597487828021264751424437,
106307202216157331768749339251248463182226608770990528263596618244226219251262096960486410555988820277186720440866586603700085902157218602097374961236504210982273532570761373859830497525198222866937044650982211455720561429984433802666014305283867826694109400563500948450966585150215178898011580234194556756071,
137995337664002698714681597724795473042472035910291849324986409132765700505800382715092291480454473609807762246438987382913674685025379551617086930279471755699647764396983888745927596220950615947857966703983326431394923103506521762757254804178393575254459883007853792379757534082656327225085010181320789633024,
119392854163591334570389005720284493964926801493364486415828708170543999989902569001389850516689338344951911467202671810416518799241194390308605142288199851174784221993270366053425790874578452717270356744735597281193985259438143783786814306627039876259696717547974517077853890781825932867969595509488206080056,
97171429608230197784818266729709325320174664544599259789557357459230822488969136140182833657498806034249039434184554556339347026278581458987937446955864461488618197523558516734913784090335704800300580501916605210222945749862234114491153106217020324338678059885261887504450312695169751427556319311276625169073,
127383943453426065060116095351999835287988212962252066820916428177855075639587638509124224566895581970463086724303344862014570144749106157692956363927884571255051367190605707809117310633150344264758066791039064965297336231950335109791505384380657886278577315774430741232243345819371932853865024251024990282926,
120194383632524229907042332722058345370745527481476348557782361282764629855969591907610931485264036534282716048045616044488318364018404100351808592308226369475555619004818254905707906645433728199215739703007097126089061919315743142514151886613841521345899900112561763746973286344295067786074904027720396682110,
131067618597347478430016863042024830808153646349527427545188943140413798313442503485207572043062735665988049296342607667778949173918713099823720766632767867798846378067462293442002386141602672907059337012945603226552351516196722589017457339388472736021312802774702496290688606325986081099251588604374606954927,
108776684161416984904489938968762664441437009084101675631162517626044692780479727537198240216757824011920740041822070102742721303867214740426785375134189185961505787381954677628635539433550166236014690415873325191597003057009578622599647850846142559659005154465330118356543225536568615830043646035902746426254,
142702701963080377518142700035330549260231139829833237064691277447490440147738850755170668619274776355081855620983687357893232077397181719515950541571475751518263626079097308325424277263015319035076444230082087401350180301470989449419813206238370133540806893327603077697059948929329741785805642956973465268224,
109417582748189234123273753293569923194775898470428116258713742659390721038628112208134218837067123172151227766186925818596576430369281798471805032423652171016051032830095952295932203220107698238226345924019086006980504227417971336335746283808162506425781889094690242287042785269611081464931398205522045662106,
89884859618890014522916267021351187313558701920109412021030663760720403093759279912821573302084610901590065531615030404140595113861805912894103872691146994921660675656491402599374995691414253938966280403096837502076846272296758444291196157570574354125924824792669976231968706711779894636561408674887641590705,
115360867460647642209297261539744003422403251670437652366352998085501343466329587188365173285183967306187768397202807004225435930855716006095244935934398432703576293282154038344698561045120455743533305366042172862569528467737365820987952650108359693786310510656412956619548863939213087379349404639132391611311,
125280039890665201865752978431722908241449878697615369099897072862865652221263331630578951240441881841150116685258922416597782674141311810175257762254936199796426211798015965659700882329362608842141463055582644355983824384249871742393444761401208860596070237912304504463614749216409375755487535159246451513973,
71705908183898894306196123614294819213615621537052922870518219633979410346197977088]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

end Row

theorem lowerAll (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2026915326066687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 7 ≤ t := by
  obtain ⟨s0, hs0, q0⟩ := q70 5 (fun x : Fin 6 → Bool => (2026915326066687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 0 false t
    ⟨asg 6 34, by decide +kernel⟩ ⟨asg 6 42, asg 6 0, by decide +kernel⟩ h
  have m0 := yn (![0, 0, 1, 2, 3, 4] : Fin 6 → Fin 5) _ s0 q0
  have e0 : (fun x : Fin 5 → Bool => (fun x : Fin 6 → Bool => (fun x : Fin 6 → Bool => (2026915326066687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x 0 false)) (x ∘ (![0, 0, 1, 2, 3, 4] : Fin 6 → Fin 5))) = (fun x : Fin 5 → Bool => (56623103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by decide +kernel
  rw [e0] at m0
  obtain ⟨s1, hs1, q1⟩ := q70 4 (fun x : Fin 5 → Bool => (56623103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 true s0
    ⟨asg 5 5, by decide +kernel⟩ ⟨asg 5 21, asg 5 16, by decide +kernel⟩ m0
  have m1 := yn (![0, 1, 2, 3, 0] : Fin 5 → Fin 4) _ s1 q1
  have e1 : (fun x : Fin 4 → Bool => (fun x : Fin 5 → Bool => (fun x : Fin 5 → Bool => (56623103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x 4 true)) (x ∘ (![0, 1, 2, 3, 0] : Fin 5 → Fin 4))) = (fun x : Fin 4 → Bool => (863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by decide +kernel
  rw [e1] at m1
  have hl := Row.lower s1 m1
  omega

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩], 12⟩

end PEqualNP.Outside.V_meta_71535__k7

theorem PEqualNP.Outside.V_meta_71535__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2026915326066687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2026915326066687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_71535__k7.C, by simp [PEqualNP.Outside.V_meta_71535__k7.C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_71535__k7.lowerAll⟩
