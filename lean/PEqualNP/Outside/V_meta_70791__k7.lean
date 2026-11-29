import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70791__k7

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

def asg (a : Nat) (i : Fin 6) : Bool := a.testBit i.val

namespace Row
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩], 8⟩

def fn (x : Fin 4 → Bool) : Bool := (43136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
92430218907767548679116394438464805455548533486424825392627883853518225367517307235745456238473127348104180174564544646639643670610069562145115800972462376422247749103110721065430816275110555060762504524866743001788444857707125974015544141549242788366708888650593649246432957886413047111216197422436226961409,
94187857744287307909866194485259712667266782681435486705405994977737723159461778581871174847919336928241347447180170645606969325916414095002892398125588511439812972947867832548088074639111566761038755227311064232077126639880208338413568069502473937182793386918530016177847002578060408880669273899800635498555,
89884656743115795386556904238826962972536490018133242515382472453237718786739640517084411192139798516619096583813234913750003748898998195009914076700444202672175643045263767378571937085450357225251408834042196985700748923987561338235206359320752831765299128023157374699577668741068919003316987581335171235840,
98618566260635841980663677425219636144807379924914838631603136529554478384826035937008421578189180363664859634035501668351716345767495821935922030968246310200488360041005348930819117310937892514936614047208782836406596097611971387720031357697217966171974606934419669297964878174262207253998589153885194346651,
89889885705118864667005400949982386906077336770262831294310634693344005552149136485953949459702260826232750145555985112096639726206760710146504230724735556945685357094039052402156805076110124157713028453809763088110712190120775743079944019109219836125089009600491158459657253140452935750406459445178590560256,
89890681551394529983924646532986836750709869393398586108568139325055732240774066744858546990956117836127827662608274542504498368194322246825069271134580093980855411491515282885612079199438654170554402629277657144634902114130801731550113791801629730104423889316288796901950875833326565226281909583993685147893,
89884660049724387875524525605180375985755849619092198506702718571826382136462427046170580701837728800104139808015695991746797845436477881511956520056000739551111656154103963001093870662374585784237510553994430298508563195983098320496243463789420333019059992905018208646654264407858238295895631926978961997824,
105201918786416614489395938206763787284981092215491069197233063519584342118400004716023273471325332104870372636975869722834561117201951004760817704851577310257498032526333850704545991017544845819886315724311932690685499191064409680326592522170728065968379483666377835485690735571355427726560317207148129943869,
89884660761273072801524732337248664787938611622782296993926647181760508766121474979911705923363383197109037370807968940789628187522890695205615725338823113535793063385061926105482134880521093309034241733453151445080815434597257225869238469729091413341710034575181936086853599962518265666431456264695610800478,
89884656743115795889567215036368043275748049252763573373840382332444298636963195939338857314214688380238725692469633501887091741222842159611626102080004580067607545506540123640878699850783595656321938300354130700936336919647444554862164394870953825361742155278709651881645056015470685078146524910001861693825,
89884656743115795386465259539451251192819435161879855156518766519220297479987101403295169954407424317394243369132590852429881773034404425901638812320718660822156257213305917279701309317337730054637563245880233272916409496948177841547109589664698288951366900094523557109467376504315325003820551334769943642112,
110688039211982642913954782274010134320435179996729288763922059291856835051723270629411437484227984205613982170849488249722117836083771879165430263740972367679628615274975796500192102337604175900952092309460454636669774465389275449273265844341931656301441748793451918740065561183697552065395232352003946447278,
112718055128640134394918146194645223588546636361775930515972264658380929819732994919442367655842473861711130600841798512334007818029254947731923022395243141500910474946933037025765729093077394615117724159638220218214022504308714404614196607661682641426448987016161000303732074464308587765275122931523005710811,
89896764793260078852328421654435024062605460879515289726945232408786560563444905716548660952449064181872248349741367387586051947847703361518743155654155260672853846490135651718204503783794044854997175980949369343484331552109921722629094819707614421755744256276191381202303155556785642218787642316942587482633,
89884663199375248530812330145553967201781860399180516427854315258522801969252990241690893722020705451138687161868102301981745580866894443469489598047493724426571842736561218311440385844389638791776224089556017487337437990225688037241362150042978372344009972225782885776547185828391427682530514205190505103360,
89884656746503295227426302928547199338293808258170171344663529614528360926513663567624981676739938167620980170768492708296605541247729933881670221762292173058487249257654378232155043354003903387428275578689394107632577189314562620584335546606403117316849879607887846430721613873426648469014434011135993928298,
120797580255272661744509415618669676236840326877225790705971819019939888593058650724237786979421902239322286786365477866096182683204988215181572624617422872543459831453814674745231603388177664683121426538710619327726609767794830250479234611761763369574406846289028930839516845127259063094013973715576084023960,
89900407919641433516083414565487032514695372799000366331028064453464014387318158002447264320695642129763146660591791077645264865229795600826410998452614912814140028174199505873424293008302445618910997087850704220882579689979218991708754375576555263764523020065348474976273949910990307134055267659070847320064,
124749519246096132455605141640476388048088042305042837629659181920187698102335880921549626694406050270877542414563389844551300321868279907299909226760491338486328280565554535949318071963285270757911413444856031128178818357909254755648865054164232279324695614486953482082851672455447102909200714238349950320640,
127453634366214976531440558792057236330886477283990882102949219826640353246371015744470693414166308425273314941646201516072756374118750812122239757335959082776031515064688055309689244450154132031965454111072900157652214299294873980477489366991266348284428826676876202235788208457474295308038474587545745810203,
89884656743115795386465259539451236695344402532856175216661831619300095776946154222020760252613228165644325831130322365186682048020637550532199415825840359405600390110696038837075629210065911123660068363291400678802584879129393479782402633759343250746652855501879793060776868912896911567658918130986648261465,
89903524492415415456245349414705494702428709002610227758323637920238681252525416563387967307371851804545148789185746989611704838896510962358106648890598823711366208012570285080634842055501400737893795456945160135925875073495326382634638726272733258311660379006754371566792582442047778165257392231068259581952,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056942018061227460978068024570789047541617194572604679814145496316947091280658647970090388813584639874699571781797170594487346451734310403656665221342438082472361193452358350781465055655537501083187281920,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
11150372599265311570767859136324180752990208]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
129400281978807110948189702682401617818809596406413182432763153031966199837649104636140021585395095483684875844436193763914624026745317577466560196486637850868309533383001633498944684817189935614540094156084369280880422387862550841825127862359518174845089510954227224101983909017052970745750107206452378459003,
108818775509870223834317656860678456826508599421306379807081269288704339665554299390388934279622226350950512909579568294537721273893754966738241062805231116322451525361919051730322892497299630627880163605597694561910939768699119273867427425446489465382513879228334789997803909127833929518580337313662910858163,
127610981576212065528001341633452901834249916929789555592814114448362956357487755742295246375378792129389621830935823118002416121297705301857319962030361560896571048840989649903231705604422204318212349891713782457019347941604514328169085579965944695601373909066003976790839215547179463025316549317725789163527,
174478361251246827175068860713484057143087240931541109792544076549475728698937014358605424699757560179247529209760862672666166342751013810033106898326602458636933129536848624739594818722512382061483417674062225368744867063521831650873702863713606837131829466373891724566282879683513475464224841866079026995619,
117798276955367930802814029460049462005663899649861777254872137457659568945090982330951504402437098239474977355266012455280395068736230606622563192942186379141011977315369396975560415309698801997440170578538499450593206510222983490484995659374080298941653026492816738705047225148860468692104361924903901688655,
90082654750891900297813030552277023060278917844141383279740399491704987422751489569928726022485157236407607668607927305004276597291508848441794553518853457805702631847501550990523195050701757012571232969596298809161792194010926766768530037957123224161334638382845252471378237180534677635086954931894532947974,
94811611116729470512133447049323125167382769156572349463307161133306012511424257733257817891121039656755211963639089302973938568376874945384347680012898684291815284355679100615017654277976728603456636530448550505890612165151613447444354902548441295534360082939898863774583203336992257993531364797696717134088,
136320036268508106069982217982808174192806860215380071229021714414148778939735431503780301522627438338064926981081127576313656149475859733082651923519531364825215947012697741347583338160288102036302464684094016207777548835786603466303736541559092691732496509693749255382643160952768168685230794134239041534734,
94593092003761287026670235931137981823230788674673742220622999951514149758625064740128585209990512401004244640528810132217631183486714663564441296736566423155125736378077090675912102716105211121361570405961675412640413190936236036299196189611173044246508857233386896410146059261735136469648606485807919325654,
143839542552361592230728509924883645407490619391235516497550898814054411152829691122731151486194767930994962102537476643705975801861161341734776511029951090391301991291434229448241914906578071898421295599969039470773162112788872541002375584272889367744451305492911332825954086071889344279639418256361252940391,
131069188503178560975266023469741495449557260793142798437926326280305677367138290439739592291092719398373455345908284370379287962742199641812367047069643424908597170648794624452288277166049421336189120860634367829797436233399532515007093872867520409566887211844571672139755104731918130219834707068074835807077,
104063051505250929842834806799089792012334131433343367010137845740987652327936659286200447676741607605175531966848336580898880376352392123483480603889418676361215235387425772818202703120054680592002530407408073221969026783613831302807891715233303065160022031020688661783442896739587090786854210594558159388941,
114931051695530200491367746841099085654670721170986165070806449162113992700378925955805380991013390130275271214604633708247066784057350083843579140463219402437930046945184381747124987138739461723234084831401098312443583879601936808237958386287219563455867114163150463790615254929822978664331032255390933961273,
101740428116853693864399674243559890128373182901010020953653891758100902139781751885964102155255247422822486756450201372936495900796258293359030263348720266600887389154615263957943873887397019779072783768358778131224397090465885363715547263109061851018038546980870389432938934525148856011788392778545512671289,
101561517095598269163715836753275438652930613373054554750941140625984933634370156800562246694334291347288289074138190138135834793831183962327375020395547550504151161190778398505017764208563631613944442234011146261318486116375229824886089282520758451124296843238040352191597926441938595812265439508962783986039,
129317147241594793437180103568611081912231099754200651521502881152412343255056956751826712379636433142986592439330204619004012258858074939843496873697668493222871178015768065838936263985596430037720245839541386950151571651016618595327999546594643610028470399035597323845637431042686340792540916692099030134039,
117499218817488588056451956390566147083915024959669655577839433981074013307115855165271312075023666610234875762049095661810971261026392713902424131008336034247505578516727752963384527834359803958956812778799348059788225337492151414123413879640806364831450603459852790253741435908302188576178821590155421031343,
101515518362576463555235229112751161203273542761607109211795080158975330594690599730047374768032886973666843950350809598977510627965822880765019984961089700903877791659551044645916747235593969643112335661068458403597243164004726028062915627352476015115056006134103619561018777744578889991485147905348731124104,
131990750154020007736138804060647185508729597558503244117658603700934912776277668833712243361923123322433071805838413352673946356835848320563122404387891857636723475877610753807119742018220457643165281213950773002763119967300962799267029425561365178189897362713256552478624269221572968861047370970026843068430,
172133920614491681890681876875082871373910190824556936564459185847303770655941026921557959584165529735347360863324555487517458657175873582442316744792333925173685054007546520151987992679285157937331964715475003399869478171622686256286565701098387823182324418170422142462622245972851254550291610536322261015433,
112181465059079623135190310115374242021726509527581326062234315969609047578144891621051112289185411863920408829135854138475181034478638440953499665164636044191285697834255782287882253233315808193019483125821352492769822030737268355425241855251361637252496672979865906149394687014590160451779854024997774854144,
117586126934406437806302894829194187745743758381346966928753475341044997301198289671157976492728689892668781591560096052561085020296955485244639750102839955333875179640332759312177527543577889369838519101311112005152244603552595402209775973712053897128017870904721950963434655771311198591158104528684654382150,
117949416049526172356349732662994554051971583812934941758046197841193565443814967457273455117556842946866765271143475840492637550855650636023064996523955646856631095383601016602836819884160472393135969990474004444282117255519814327989897008145672609620313337332555675295947523793309467779470874948652141627743,
108907769804025565664152018191801126901909091817397691030794959343664337903128435562778278132375311695656609145179694930284914924519334764226814471285512300544369963745618468557628453059102403806490424530726237455521959874288884033442594271145256738290529725871723626250200269823349680998955847747679047359273,
120149981554537629283417955021900404363295696275190334726930454025787504502198711052688433264824427832294659354327586180315408322213399623738662303899239800125076555660650845099891322757296463264846554879049450392363814811268260217930541366811384276516559640548383298480316976326409254976890543041286550412160,
119211613737182120937706488965525376398897629132899802324409813729762575356961419941465271821359950691001040162236549581039887536466026614439222458170293829058450579785107064904419479275631335552146360467141869644407868547934507594276675971729951174717482131647579582951603472332474534098861937116773633862846,
103906289849682517544426697345768502881346660490130043018023971815431423153946000036391535257658853207992515896559421416179011071567239229076898266401146233588336527368929041392212273786364304004450697851231065051355555378014946948062557069221472925111488187517112980553979750370796697003763714783647393169569,
127164786086733341418815158754283482616155442077571899760935971105545571744962046079710128355283057404253277672565433710244661124256229616200445501106108168817985687739958865710643565086067914559622440451747766053019839086674143118809362309649087906893213694307173039631425340756525983345237168523262065495376,
111851616495165696658635323149327403182632718918200698478512978653114758631043929408185685142935041795558874922673417611863410657716136315045134312087463844134420379246848930084699997073048829413366374049392886477670727762748645781155473784349488933027605821649541827285163049499728745727780168061283141849923,
108827157691264904730087960590581448808050774357152763216605294083721737173756199906343567383317965361499438316916349039299270861924987264786276476357623765404238230032726480706253575016670380813926177047048979070576064683864471218965606771472019655286755219118464615295039053921491240141826320582820289891377,
129536677936684441593846727668805598086360709235678716128657741034548333165583932728066402611683206133218144597142382646362150514427728817558828041524508858733480662910485111550216787944467175378625232943783579144304139687711457752929344328845182209273720732242339204864158519838622465089829888170470519722673,
96964857995135212727700997754336332699660947378240365332125493424924379974094208494195982272380978137370491317400783090534740283246535492016521007816802134025492833114824551884174486040568145605951190576101771682524580674677987933752243496678613192910698055603603195036821549044252843305281980511025415109560,
128782721811184344067369680644277141895540531278224891918826345541597799824119081215693036513399854069095760956373631129244350171394047931841741218191190103095428970297691005803780781577770282128077654242522300039006274395874512631471604474530645526819099114694025806689041825638613183895106916927788672588768,
127816955648564997221818628041214804389314070341303554961966984977377061175995023324948181159712364048251319464296339954613063570474287129461134784360505208459816636477220456682714421191823172694204316014925763658426733396494522753709243349835348345645704687377098213117192403167318564653479116349533095627184,
89901427836746620621928959427601554925008165095306832124021550539278249258712923026948111891871803041882914581152430292000953102097620799128631474415470738566488469688195335284580755131738734336323343302497043658004862395645624133566840465497546264274644875795114377749399864441870431169204916951603654468016,
152039220760990138608013219819979612766316034787986989069404361687395220012001489203638317926490991728273885190332290416907463137161655955761772780771602622393009467636679829944531441059272038163292982041433354135685200834500419017068276938313435075734095520159162709518535820137629993618202193564155537586942,
150287839985550474366768336120166946472819942500852673514875855139077904844779219170939204283048075883964161806643191566152433062745683960216651177632161257467809948275245246701956988545721943262266365211346424626852508367702100302208437081396239852357640305067808649496154161146919975185427812200007849370130,
127810370557026799158436005407624520128451069888069981685458170651958483132852547013405874571654120922535552521066402324879111029416662277725069451757416655135373773481375024095133368841753919509276493732390165071223199486977920234311551471567717597877680215085452469070334168194901761852718212979437502327770,
119539132296811800211109728080980351600084504323699728311880961559369751056221052254142224880977853624957877390119236318557745200950260579184185050593361086179852177969170967551520893019332643301829483295072413579175249194991024692258126780432759200322056730622196023093750564341521174827588827752079629548261,
138876666818187875102987882553333553737640559188359161166296326033000918108058854343536304781513489394074220744663073559677277736197807276961686244762528125404402422355398433220135798949199695337094092790952371313795650878325004497711131791725037668013265640786991685162652562142846588994415352000925628704189,
147872249198924373374765737842636787064764086695796959321433546277521912885268718153170287564246889901555053843134310743694861110951696096888257146809419053104731443032753781882883028401256268577974211853580062448549144932657137673641690853208116614199364313604885351103388965577305007792834417705379718431276,
104081958956166178037034624099680031119178107405594587032394943688372175206336099006234693226626730586202276995687734193592813047677535841678402261939111420085065804595527827967012377919136688833266430051491033851959744262290352247525048767695737359537369933304073002763982053661727875509212999678167039376103,
90331475898331324136628924425938204640844412655775784959542667415190777326963769022533982445274936216291384363988009857457611169018582224912370501764835132188958990245417421001148895894819028489030782373463284631224076002634192969114406959243100872617251488984611245695016601885970259064451841708699433947141,
98200151613740949507555098020158499679887640938982089541305439575849903432196042115089992875372436512735362747762889188042091663539184684126719123664245488148493960696559450169147559911980465484419149612189800412432761468679162365927144720825373918217249558342984677342114798190379268565117484881740058673782,
124517516105229567062542808051318246081217352499072672258417776175054921454978230336676541667656575323615612827331840785315596346423488423170835074255683512937174166341540127074100249660298815181415782470463697289006114977611734359432734504423148622572103067198665990880311748497318943322693453792107771143343,
116805605588163185124929473773173136977268189710568864575960146627240340161266126935841690818683777526908605429375921590935485663902665793619591285119804050600796334785424787205819154712769421448950255304684757587601055391453081425795224935863330896176269619057595700894125887661121301147546733743500766529754,
154723543794112539839619438722223579511453818095853433055267777996390485888747448162732352110966720474939831766961610300320021888999525744793279481273296027140546364657327163824877042645608225815508434088463658589152259117250204564569978936435413204321228959071325428937104505639259511819122228466165096782725,
103590390822626235275465289606436093825024667158724486717598140776183896116091695294401580585411647907489417507532643777510332866020570694926499618781490977608228494206763747377549992352949564757863380332444121534046604496040416653992530328186574139083436690067856765434672693225082983965952769947567558032126,
134922758251040036845875326368147951912024225786577879699800076474591490100022579282873191237782522953659812906329504123521117549940015680898300261884953569715411758760370120407152502281924987421192686251674646812664759742593361530849278379177891103365634763875896343282546116406846700107865312459196920252995,
89987231165305588311132918045300081668434957702151794696966884943785527904051887278804229203560643835513441502146417426767841009371623712260402181251299888597919586029751187649487931042818576279412802158797620956699175455852449459421428525779112931038891372427793329455675592225429797138683093134688617757047,
140589358870052588454304804116606041480486707666877429370594726585840862266239205419534965630115441767596891009220685093785260810701051588307469323993363198704753171147699445146396066736749548508833100917606374933868517786767505734907254901261083899568801895333995165614339676188495985341227328019053384677484,
93622058089833665883408475749694719989221778562635037417005478821460044513862124686629755644167941650800859481046274198116072157120618358695993580370754064201133504261404844414567022789964982795839003483129231426492439631488234452223800663962340722804595905250478505055773525492193843618109834599676312271877,
116506358914573180933638424231265436608200276838237880365248764277795148093000300978199977892917111827903037836172273239748676349198905938606172282353720946470204189238147603680654043984012312639037464799270171837775262907869395628726860753382120948765944691272981624489548730315531607342787635596805325990209,
112774653118812426392078375252872642871806808445243967675145862401818135358589307921108417969903598731301001202198387854147767844400564879732815194256138630301306766878658330021555929653413787980958460428600900079213189059563205246006038574423677598717169205425512855909953971160789374225006188177772027506057,
94813885800455847688937274979330667648687656795657098225057111166916851572696658033961406382101031597952321352801799028037540336547051879008741633576581528108065952049583601254279758489480526983298362870907149219422099065715572567278226570223336481805718996278171970961310259456031753172954860990485209348936,
172136039518415908828508909268150486831184191797147516742858484263297757796857076131723297640159779715984289681487088077318179887256087941649582043014810922450378951344694025897916583377401432600696678515100714428416873673706867441458114702522487080407856308261128730821817378475139115251587128307804622589960,
129712383963962621200915513431945530184175056419651672772917798104008569080515406278932320322365450119288858750495326629845038666506528493465731871783083978281707128599767164039368616016611587875749437466906724492401685429231494915341320781284477277299983518943084947101052449144793396529399557627107247667200,
108630854243661742599307052158260057662167241612244281828660318494893996642668265256887049637062603984073730761148790325634874095894652129847228241272698463271350500988848703206628558770880888397622843528230787544637715193742241968506033457832965374084548619290544879316074427221893798618805140168670392904640,
100743413049608152514549029367026493148061868720934312147694985556043982804838857977484427420952365932544152646719944520627170996725550288204879619318973258446513239600521897821123910179105023628914185962793940126792507276708464920710008364361116176201543036472459943260109620876754867264683768405831166269656,
124478837468957550097004857818017730715106992509269944526670579266278752938638370962824299922847177451932263079126506030567417161575113270567467258864894755988502173192763647450628427556975038326028655703040866783218479263860225944800659132850517019479909814010598402611294086592574003380109624218654186406744,
106301479697262659780358060639130032465084265933553592445392579064820339088690927739827985982565352280466369705726540600864211544781369204075758758679497226160060106502496946186737362529784924608293993783189928572720591534955191415007170245531566417214881470421011956566249204916557954685604621148138770055629,
101402005422496710499693023015290319833870627832155665346578603934318014131315036131985835228443942545947888802328133579490787639826951594893453653044483156442350671018279095073562041371372829110677489676060512559577248857753391645495952728780482429283361446428341764085859029952917183126077039804639298019964,
90110981839140712182405798525393590372978454300436805418989298779617957878986313406035604003236241463020727631775968762476222272136288357887973683100095961283241042255525827436330819203004147251188128948653992820404134846478188339394027636661146467220586868386501570644294615950752114473991743384269910616928,
108735645571952386397029558657858369658359382517321465583940068626401757430406762283252479126722944194118201551214660130312441403014594786120407568269287495290041888770851604499859525165837636404674628258644537189346825598408271792421884111394193792258670379355669072722840038106421756099131373787667373341726,
96800132050932502476277323126771870452406828961160949443334230714062534665488777739213427016981673158947297797643519633030519630098297427811810663935567565215105033795689291379271554603281859120510033613813175123791900724874102932072658337679201189637322677854834843301634391752970112011898134367252764832970,
125132733675720340840390793291940970744418892508623905704033753607942903676955359408458765309574026544928117169093219183109035217896260385246959608571999764512912218637787542151866768972515919280151528512003140930202694390394926299536426490623908643583608225121082058965031739442940236823591009032488882607244,
90065892243961105842754480490628762611572101117053482911168740906780024077377300680605602805032503318891588115891531992498494594675991614086491942493664131886372758123645537813324508348348302496160287710690040115869998077531939898904789042607333445197059462680326201083562094647555370453228246532572331981051,
129525705635393114132984289658244686556930398672515883018353493713439692383705549919517072690703938550915071515388351312806720477065956226954155841392303793627085436310687585240614270391839706130238650400531513652730213276174745629287992382288869819491466648362011163377619772010357864157849776064310943288354,
90207785393880241584217423158786098071703205418761897798961174337963838885602735127181755053575265627376147671030185473822691007942444532537834510620190727282983493436696226236363156136487590488609147502648001705749662465979339525595625247815836194568653522798140230653891631905559694734108180800224777493432,
90065986576473389965273664786032227531879040204421178901458605855288212421690345118967509902316899991009034060875386574370668617309720781719695034263754712373014499665454577025495109269987082537894232081637016382025161132691984763651155321452923037172691722718510193295129762871591040198393986247164055550695,
89929772721958737256388525129111388267267268943974610971438554885469585993177996665433633531765807126004361503314491298234103237518806754708942082252144349270780448590618057546703789861889929889739562013865551256944382536436030352083643136269018495203993692736825866990764340962416971071116579426819192697094,
94597756032188289490509738999530396699216345058515981773739520816682289072843499394603070750323330658092609692495692639095226376806834739285265362299533112611313715222753264100077175834696410780004949433235349257266646549260078642481837886461534541653834619503044851750236602068352766442454379839306027028534,
89924817517583615893510453162420273337731790169287952721581070679577445935219244333102264379916950663783631455503671511882591923038110548988975014675559086142354645365161345384916611949297460589490809799112605588793238036677506158226919582562870322845636968398045871831802016270390846436991454906678961225105,
92583024481295031521915245496972145281999161241989795584177779134367196364848536530785059907162189111972246439236822099308555463140565067275507700601588427558327600406015080137092880143439380833833590622796829632436456391440307980348768076199510237999355402374986719198998266027574499788951618005750415813158,
90286537694228398236998652681412107948625066020877110374509385700748887180835362278998238562309508418261037322749813331104687916943837178385590745390817421908361192554985930958987213760452190741838021097485439603227915000449539735701977075224871108561387278729775879863385191602384309734154406022311844650023,
97934862186197226112419458645401339793455671501563775476557467585743311778771232839987850424117634667229935174527587865379068613306079689273661927477385647787510487366459538288334347421906998477989115009545623883044948747975224604838107908165248765107340597354007446938390220866442163670317382857614476454464,
132213135638161131381376319675145690720034091440592374553289907000958868860281341849513207654554982120436448164723762694176204809288966081537063235183093694132540291852603876794932592023018483797123642128078568616670320285639103782783321939035562180944518000999259218830035147005309224411241404295033619665708,
106535495495707011173038956352267607018356558873493389468710843238120559109655027646461129039288368381554310430560711060988453353695136156952514230392129119859813398860216388342391741738465659594710627466652198551642266620817922141121032821492049630521556062907265278522305511606125893042102360193112754504591,
135713883464235831702706227269742557484389275332059946459341573982826659815953877773708817425123872067682759536576950166223730030031214401859783348940099780058394146525329831971524316382997170699222270072357518933803482122177442760642454647770389888358804889025148149342586498659800484443829289304766156200792,
147692481819609690921749154211755999388282575110703464231562289865167485843662412646934513172493799522350817127933754095182568555647923861890908025430865911018800044907082661273728008921452076110117739111499328486838555647362296409320471538295598367577026575852661751070097430978521038868340765920790791076000,
130086982179851414111656310624577696836700199184325777413846691183208274781229451974334737692352483704472685284352237806239978052702012000741392677606955175341403372941331860139831411666511124050058496394696892045528426897044718263627358457658405081854319708344370595937358558952689470908761382760066090302224,
108105561274332444992638648490068440981142721470974638755068501234395513720689295320602920750894628872960752975726579701131113375128864263569039194506572825598519260426237400344241577839586547280854026859405993003925836356612173988332809554312324954650256428322226511332475026618910816629009760232656975601775,
174478364118443573069669324401253468525039766103324754658841396945943684913773312149437719812819127061181169308955208252769529602956590878916156166221471504369261880869706044068229472680400402839812215849168196584274271751252584526836308662570890621518577089782848000322533283310508334514031905080823516052356,
107762273148197139644882151499147540120436821088898983245771347760713282132613633311070911607817270082088849459836004547384029819308385401103807381244337333212082733044100666556394918966733111593579156359659635724753312389103151928843653340396593209826086520342883142296662712428468256498053471630075478899604,
154146885967112823726119348157562651122392612432480670329036585567358743018820145991870638963114680169784563979373620119839958974353641293078449715302287469207246431487197254619465086131990067813268691509747851195800998364451850063766213971325246432665208249395644742289510631004359523945254551090890244861369,
120187766064818857869177756335002084833373648819414914895690667580870097288936198038576115972649228962831832562950968185421597780274385393728518213224734815127142043752704503046062330274456044382250283175931069693815012974325963499439100176216759312624037094967867829116857700822201858982551367796020620930003,
92399970324192605619531998151364825803184384247602579380069640110054451244844994083245895222704667571860029421967814851961024294898904832629229378466383335916377273032794293561914372482516029736742399205109777693585201651212039279906045062578188359685202320111633092568395261052666984556928554134032043212927,
90019869914158957047391196797567740916887142139203667609920337238263485384627779446963138898903032073906427418734663626017430199272859037443841953573997934993696723763214714554080632766107608800363697928890146675157411140795271472686909219739014982208008013014900022616428551807013501807069290862853130680901,
127001236757077817939974577663815734535835784040869478088929772847708555691747648770168189677726801204259978878581806341224526555240051480348332884387919812615413984312513989275768519183653895599884363805691164298973844118944621056774625927880915473364912835973592010542789314732974489613153705292814001504414,
126718607552506778145332548899324488584612917164101313610806444245817411483048749659016392132169650690335954175372224329170060617493787753666702631745044091085547923661209776761560353298762005459822195420333262979049620992995922995233557261617585954753782562564108111483794388558359812788341095321710664154962,
126990066315068656009078742311606471636211136188927495519286766533202409162957300233744501136651213818630723291175694481392729234324885954290921017124174204172443934245804647106256422139068421259906471419851886439994820794281640293373947965257142217646095064685694851834245949684603730042254119242393478622277,
97414363358339924317167316233315565201350043743352124940416496781094415439281196191487318737984208967508146350799200145000735503999296122535161699786206757339487442957210621671554430290336425513369243118451658405027054494272724680242363833963776694026273133690892013851258843615509327588703044003671673143930,
114869825935777618494356966160639605454555658337431342427661427565088551407695660844626441678410608605946113711086263451266570347757080833161985914252434132998159862464017230183066596671229505383938095761075756837686056254116138289716659635765756100805611707289998189899078454184980305769206704225458249266325,
142521597253346386759986786617263499593441345175356510373687630262965817829323221349428297683644015330575567276571457748478954750950796716575261161046822543717865739778316024090804255187836874160888007028214805457664486453019347641907548574068820775923320355242390361448367008890406997771441141910581597382713,
108853726276880823384484876064421048366777443083281832866457013113028831622381918817350549610720841321453964385766446990593027682943807303248415690833284948610635179824446479645656314682756547976477096502989337683071336938199397749667241174664667488319647498015033781517800405409804473746927834335087394921104,
101691655740076472176836170154924177750582345377546932344013517856605289470138836747270796688296268298380015952977860534184540143319412726918932709540217906636774594546469195732049843555737537134908772610174970625967251310912295181330996472649897792157228944130372539984674092958243321716421475643951226704788,
117860300845186645540130200954828078998778802934866050023467477126015333852387913634010656442917681650183196151953610169025281652726880261211038982750571064256327584782575343553436742473214117154892714765267230794618548401627964840758253546772262962886630478746712075523761803410813844192804644079530328365060,
131918125128828466238247036282405768339483115760150576523612978899873675655063041275360798306126223092240731127624806314863614859371095913398976448482387061777890041846407369927223436042661349206609792076665123240883140950440324506850179708356607993761793129035844166605682283521675051243603098539511005907051,
134093326490046106587875190319116444368522862132490203606303814969954475317807167227833547973057702364170655847813168382124941451487138360476813357619534603944200269883496534584778485341640633681343835105483191117716912612522173454730608106817830394044604804792351407812116337019452398288127334394510618737423,
129876646251664212328564699612580585915881569638393260260403389671658271717133208933179275276876940977513540489403489774958291147489515543382833703513302166897813826347959332833742752545503890619739777977591176356519516326561119741183485927673602176564620853729515817353448294007209971763063226586255814837324,
117821366134372838677044671038801917123401537490878451662799001476651903981085168127934554276008139310284249619119701648182536014548143030817778865692836322874767462658220273142328608552963651601461562150422465793780534723090450385849113123518265260819556362815296021586310459254153045119915339975734900538385,
103887223067748594651447880508490571870785678089400576649603376860803759822224217516102754781033707091444461549473077336145355434425231565538287486951613845096116080692099956792855669922808174962791208040442482040724866096309965981702975815578400421551703369296124893620722614427044181614007292122825158805905,
105824375989310325659790568913328995094560399338547802100458744625885554501081239531472933299728392376413685305919539139812332796332858621557215943088474071222652953975914540140248692327220494828028019119271631027785316277766792397863451645172523204850217415793207644685839279387816430604978792718294137837893,
106454531323239819716628728731541111241080693794955597621001205653908217316960075956669042511665211706498813381816237656996660114895482686199906825430465487370984417036176081836260959805119729211125673983319735893750324555474410791031609930637965650129928719975142072291532542291901936658793655765491435990408,
136407835631422263760147200677642060186160427640674906644856055281673752495170629893420862793497106290868733233972486902236179868712010938013159511843383587248664950410240763253961133657732413908575101464338438884955604848184595240456187410576981755014119742900072770156462605568039967886214249954545626892957,
119453350939551595440220871880211341547613103503850104745333102090581291142815732108359241146660030328824752752178769439428807334168066167977502415870109210884713632637315258992920606032813300490420356457776899775994703793283080516160580474666199942663266756599886144157187009679026150655468726293496119450372,
89972434785692243468559840036012155361209241402099223402734780614087340545768329582114581898763749355385121429307091160378211762598835731932622615370159053116704078802404187516129542966542147972320675635303133933132250514617702300517336741902771008154247699836490048878040848417112670214492252059615488191931,
100743413047686602708387685575514837928092700395522300366070886792992495755771119781193959777129132533209107651566750825579869538177291854080981843163054542678131724501032617581617999827132919716699763501758793779645563704266927183558387397264524076516052151825409658983611935764099841256807107948248060943460,
136953888498274940330160020502093289302262880804094738979571976194834296555642348003540291507891709271707974462679723347734407149446934250504581329157957687012783770696614066952906891580387894110868471653543582536118568579996814462814764373911579290160803282180985338647800349166719200531940565122049613759320,
125772312564963196945703375544824007170725990438966950829340852549946288998954091693730351673840114347829725319883643919763226934517392537803860487347418294840233820490782690418801675958080624351357407374276684429999095538240038395494705932602709920408098655571892550709920820666606226471553952496417442997148,
104083587631560399988044151869575396593862006673281575602699146690473143403200921080313082109660127325666864580688972762025139838543883494414145045940416952081514791237234002794827711004412887777416272827184846289969179479779004301399999790715485987913249965452240355127995623756696741936950703162766558366071,
139431629955146261241412118795301689557258317033640381144099266412982930922189611813418634396606144648702363806955188627130658968600536886279510476062713345686482193670690549000995095779611761195202783282900085428225147773987971491460666176089781135618811305916675720420145220497606559048910787214429627990017,
140623314796941342555545779729229210135310389087963698517528340016512891322639585072043130385057436502809606569564181235189914501846314793159598208684904801947201988532989537421966397695626416635182100305147175077200504509016198371934664255410778852695715236033237185949193898672326738811472158943828083152951,
96009958544793055639242661807401445150469140106703453195001901777348556104848052428022867405787222007565820794464987411253998619449580180427349778693130642900500300723661157231535271682506515346337344015071530624394627233965254623151698249646793088061976747527031265912219596452765248293108092466881366364328,
117822361770915021233979985031580367827117099385243604224131125048229422024287506032026546889462653470823547310859748656477482810299762582291209430555144899405480743450027485637203047378206597836188839120799533265124396981376649462930713273470453493589780952871945117985083554594814516248409260661429210793092,
172192740492374677596858378664448992715416456339033636331301384960592223691803963998402354875867026297874458394093533710034144185532011748956787104716539093362211341385230933912859329244555820878759069136442506727999183231318587784629548818474356150791219315067993471460475798520583836390113217590038783811586,
108036644272682240312689311443726861162206471264845256489928945619029354615064316062256263217696393666255885953973242139227106397695850009771663967715058541272375013593510294764715006189559867734179939934292137055185798972593645645753573726480683119790307953950247757470546324903467920451053500579100464837660,
125064546679643171613960918091785928997579109160049634518591466937321736531248337487259963910572133331614295963464734073340517489121572858803448258736354785060637042809415854773664163963185364558561954164108387153780664425315938186118668499237128689634404091380073475214690144368240688458061324121313653892542,
136550988250183681398594485399385071831212675712239185757511786290944438853846627784764399039646484111207691360483280525121768520945728403893391657563987410342008674696830260795357795440603987908455112414731106046225079063153223837017515625590607623186670558633066632624011654042799895649794958372678500834073,
140029292452761770768128642521738769636090637677436673008904081877593385340086938529574040785096749586799936526862485519754189988224937366990580122926386515662430133487959826367936324748579107022503184849615366595111475756034696976863400473471530775425292231025074515260631634325784286681258042659460220023107,
122494335984859065035381358626918932149270834877081831414795491688627186748326624156302755115200897795121919779993363426413236148488610231901924077353270730378501783513486878565598015392222261117607070959319284252585487431838225884016839809405875777193722446329826989037278094550524898839049875951939913775367,
94867821896520517029029727154947395519534780202873912811980379596168767603546381376666554451275995208877905514100595283896380718337769582699543559908649609855191832999026098284752222569305738849981336244812823170568975963550118213153639908203511495994781539732012885555934299721822546133200314519787278909711,
133178816498962683572254112086294688794468243843179805882339274712053258379754689799569055986847527427915306604991467410093359879378594818259748941439170304842238228948663523793845248531495915860319482045866259852401711774344448794426277444620600945440004911016069777976252548594415601450327626754237617729811,
107498939190959954110644715181824471123918338796580859345466478369517836909663047008908484952742036519856560879301962437043462344630718399241228297410725213965795069743406126211543347111535010173910116765490814246457589098380657082510993796838717492386250868848507015027117791111235498271746624408568951130173,
129980298993939406684550038721887838061139451107368889168938043584674008242506063133299254252667518455831126959836529432202633412094270708703691344589796492297465280635411250663098230602806067329940424160829697396330649538770469669509479780135479577703713262639630599956144603711924378372163866718883421084801,
154295687372680140627643162844154491530913412706962060143461370825543510512249705764019800285369036809343353693361191013569986254624753955634678236489266377458309828681400525043342152992030989188484432865642006888212819429876987673462344009806150981735508915661508101316240006534615417260953385201127957464524,
120012980906465137873046972449933220215729869929819857706197087786263095354031026389051038769838479148127647320371708238856823148351216058191324855094890216787736870882657470948852691325675685881954875120326608236699043821820364754285250882911999573847427257932712194378502417047661062445665818295351107387551,
129735863671109472365965051206661570011343180332292015429111574638798827046064735914648266613460081141902380532734984308610127112171265396083413229863693104096891975098907030289120417055509315049205669819838612994728220513292165532310874554656421718761391589607056590063845618569125281596871808508730339630248,
125217728938577467672175783908794411050367651727786920999996277691921296459561396277514080994065348195994041350991025602399889151926148655841332920058499131322190260902942566602563069266859131432014930012389735428591306434653878119344722805605583005527584653056193844648353835305205057122725832310198120086467,
106454530137040472332133859515523579682437258007856860769871406748619936951637962541573378274513507903468809160664399497075048122683989091360236046022484969755179699095157705326709405392573760373970765259873883645523511257888917454789527672364005327361986247473677674917354657361980753593779500650785451781313,
125234870872271610162646762856568373298126615151792994657719209656124836879720300805254565589964837751795412115581636062795720684442115950468426613170279686955689196894250791949433814079471781781008628491077285376893559495505338598032430422582968845448766584461351071970896685975477666349540680036559433915251,
127511110719773863783535472175176975255565362504623902591782202667777162042035811917808442228675620412993014728513835987690234234907900903510866315772240123061322558901079741156071736951815357029543909913728666329523031310272976097954840919031443430232715696919960698447400982084343642331809784656923079733256,
134087709430555420775937780039789737193660678689963300576245439273836443780395156260071518267046545037387702429923419042246724671983567558776756897503503712621658380641346480088421376949909932637794054494452036312976652600671156880251398574758249621990675600279719683949176212742938944530933031646484727837521,
140677195770093185960107301971882614145367688093470357289626076798497448939423169542029548713442865988869278284189955936208585051619515139609750628343487625787670767169968539522519637390687810599111911566102862447961840729407652795506276692416070487967849115836205894910987793828358388993824554430748511005922,
144769497509256650195003238510245218487527329739490591681127388833423525841091331489405477859901528124941234569891307996063694657593556034540435875284594133756624748247592609726430767123560036368109245072258613573912353456579711352293574067555878994201576533740362858716210277613796287243694229125466786868440,
129235932828478526887762817711790875247155794246840999495986792692244029339413567875243482338174114405102922719935559637163659254517121950372040187954470380794323249201979844234882357721078928947594338468070072231177249799379180973161752413612107283636308318316727969511724990152696773737228258549760328675757,
106083366158311726320001908706726614044810313364368423868047250260038608635996121196844632116748213127724538505261072472050011869465320302134480861488496815265532131634805906050041678488067289456648266126068206956882771361473032741134744226884575472602283985254119727294554770211793087134739876007402068605332,
113207761513019764281621431163481485760292330642620386970159985062794516357421817052330476394383701841348037059254175597045488327295179826103629699511129030891557490830230404983324620562901559583416327607318424973260449736861781823761851158464051567776498737964041337438433748356620652833978540204396238842239,
106194464632693065582428786132791710082297594048697031135884779907230246756149999228277812718941124147574068981669278443917404312365526747479747826521523485263900842963275225635189254213275379823929289432054320676567894007413045601206648089091617705275158196873814181434659486103122109597984375320292963175244,
125352414401798390411261693196242334955847448635467500878414102158507601817842934193593938084631218958424616178621497012444838067971230707775074441194132284885809387836858917050473568079519778201672951597917637740765651570744126806444932096683260421427166010911053481405783335126646398042792472620704297134189,
135448311028558453117780609356009759821445603722278001072284211557773017362512190152626592105915868108826109488939816511890783281632918756876277638162378321352080890647329948952568675661746592987453570830852953688203655609998789461199447163578936784308232028681573330451370411688818218214002336279966779445248,
89923702613873395340776034200385130390205322102778630289948530239402923802635746816820705325485548694944293289909063372833931730721539407359073376254245404473755007560305438420856363782718436263292111403595644385180390394751011183548985009580724091424024975148830691419990420460181633799994869670836614874350,
106370225472196771673675884735734344313925228452148116232120787653027614582078211927682318558528053365765090893135669700867535361060425126005327395927208585573245378926002364108459147498943390886255568348339537826659921084786985870879294917545223111254415486098860590303869144503321054271124897890727151933746,
94594443281472448294091216738329146661180179709403625156199190791729333131466058625929078078573763557244703456072100003481614533107172412526575281228666571694115303519855262487389076613327868573637891406642713887433409513429190480074303016551926564165987631604517562572756917100313539566092320544582256515709,
132180301090690264640876015063920992759975007840025508336807154464249127781173860455197236891001619764892131971977808934871346268718674152660348019833986689660599447979959155234595445119718763591643164991413780786539988504134932334510035477265383661352326035643572579077104840776172302846545658518575868019107,
127691453870947708197630317267699183061542015144402622929893679735846516833456868311313917840711020886162768016472739583406792698708440679077963847787163234792995163804693138869189345416758710775911569466981488548305792727171618282182652775055450076592911487099505256256178416836253779926519784309232737794623,
109657252759817633203250834004766431459555611107583698068948333652632946548771107547906343648519888046597617910062539445503111578528419914041230599486990232393127046379084010920597452733911845458270438154453626709052797364426639793416581222343858690523451251612971076652185365756262229540175918590818459578142,
125178422750819741219461692770373020911925680379334877461475949711707474638586054812643587229730044376344787286308537634453669224090543742005914659077124653797621655879923772647856703258964852238906362835861441954351077839811858078555924445685889571506665613524919321203142902459074935955083591126826202610712,
127691445568559426515136158717589682304485772085223374052831450029597362501188712035284638295805350614377603645101366479654968391293214441284989143901417065434725771875723630050435992360595227929797563016548513849582976602647863542391548853691337624178560834675748645731383655259717303512826865263316324401482,
144602070679889419624047615235858968034928104707612292689635953430343582233935535792424334489721192768860353760768628061937570591629284213907808381010050023929460548275093821877171566752174708876642653539683953015061248758133571603927877700829113579704808665782994970571605695091235625861874013853415051512657,
141523916098743520698070900137769707457178268744626596036434749809118166486484652681449555615640620094874459502019795634315010763695855322946010778093995228500131926111671821360104218586765239358395202232520527571727563890579572339279803470363419240521679354616688790263140379382246721621232895807165806366085,
169910174383184487817321522394527880016877504672641450505557286363775863747525356485142990647352173149885781101841596070426916011705079783280432970213353079480763605586267406036704769650517630671121964037337131153381586921321947851064121922752663405000877404447277623738972102647623192891341444795442846032033,
117609048319205076035197690874100915590757589160765621830251614268498311791592996060176965550109007947978311616727195359465907005137284211646181817024117110911386277747442934741715815604814544765312076003304862962537561268655103851185541971066008623935175488722143895279467122025390501591215000493983189591227,
140765610952151387649737175892613392794693376532536019018177685162300402702612978191809271357908410308085170799475722295930283636365708215496416000939057900538108240717911749209152835253949643866609801811625570721125399853081882051602783493618397659354837589814325185910629731413743343144826123507233910422932,
113079606335942174464599060294071302288264148829626052298646264819340672539179854067629616958869792953877051811352338176185976145641968187482517336576190509536140856181946751948020937230680811322670070682996931152288248653193915932967848767171428937749090692562100226534110479776170845278462850531102661520260,
142620486940261568705892499770465770861810562506289840275311937706231361186618535536208934943773176630862902456667082549143951013903671390312927673484809340554690940171920896427397587196970829878568559152845396589096703013761181149599776224388738011992272987912981035063906983574028283607538828627678666969092,
90163874386288032564425312002919884967085745984723827094817750261150257785869226491808935885251143040304289704630560887946849118560107518908217657319352759380739593728379263598959493499545215507106534630505318745000774767405382213784849565367081386758198561503411456369062520647439777765816550286981406764184,
117316477194464882895567638254456403220901876928770241729637728616670345979282865086206680862882097884804116391246962702329703979749463866437973674736993987163212987250637704584628898778988194569360335163809032974490788157384279076456137659237539747675463026548205508200304450858576400235774546517456748944120,
123328205403457050101001504837627990616907979664242863398051362757209350593722459523376226761422751682902432499428687315841592095887185273480490809987683269290216747257977093790597298604476287086861308617936015797520575860969134234813907863350138436577764693853775822617241983011860938046311143256413392905096,
140326729162856905595506026239193177015791031350172112052958856243028114449575179053921620541978580904354105310205652135525739140672863482013203071727516071072678278178119152258228333311751350575596088836718473788144990757218205118993427343766869692080410544900705365517583945564276246594074425815726313435511,
129409592071459071062972970824146203873857437822513128136724535429041571607933808458223984502074431780867904462460058477276623708236340753180092525537625325127325534525797440841540107251994569845274519770627033889329533263434779816047060577486482694253941546754330756745476088951846130447908289019143220822442,
132350087299615577159168245419164017984648575557644471637173030521587583182737021382852261786261944821744909934315521148255165608891320550546006842220495025273934416548734756058260627264505962450329276273160348731456752449778945828611036950277472537620838475095300489741297694861425324488762690222093705700491,
129409603184500617156815095288498613883862106480879917808511969895355537318328861471747360327041407498222689833766804494646409274451349097009683935373357198719664012916110241310932505849280804121120782765672207927135978445909773285644407480549905741917897491521261557442630864795968434302497195549356793586788,
142047763444793903113390518834959729163649706061362115204202290273274679911811584788169596085339889338813888023761348377025863627900505539031528062224863352982539193143643947941641772820886830402557131794853974861069340768664235508256253783768533652228105170115035384095669558239810271787050636763114485081227,
106018941592129622163273313783037081642163007922754487133401583399409377479260420772484993062219668456172214637965209028393939224984930534656557410362860631023264486331476744272772262671625738856364536813205461420233798390154728329761863734869798225486136277149356664048682657599335416186911738907100444982460,
142555642179885966652911646868138005931601970243961161747920606541693607458461235249591435902175238329506338663321576221883389611887318590955777381535325316239769212676956653826613220596152319064825567493797264192153429313746492438249573678601999699498590852766315934190009019211812556875328489904954661383402,
92589916901289696050594971513968696740855477755457093490703325656928708594352981165363327522387347213542054888285625572247984039005137448236234497859373455044235586379050145982952204050955222891976187845368479885044048735892032126514560668788859431235517810532025610972399453789709072089476730166488649285848,
140213107061034133341512359488353664932945358311616636025773394225305899262123758417987330907289825799644812012418853935399330992836635899853968064516180239719188249397724793354930901259474512050777283520813447984191953050627947517972686777571508226366990290658324384689774548203533602725417040028212466852689,
172204270471933973385256383070379938206410264959737933916850489926600045419096307573860562975712972962903898103639919499739267708495079317234067291333284060802496423327638782913537731582723421163241091974052290620674907657167773838677867464013744829868288171153202038648075035667994266992978110168840818301036,
109909385191941277181507737366069971630209193439339760142827630327039576382700167576395555969481148741725941353479326371199765023663176455258208366071508582576470239456325247089796306001716186941950543603647740711310478800000522981468781229569878851578968592990467822823223609233791997248136915616466909932816,
146896643227821985953198607442467493498612751816733890709010397160173415061778239162620213310784199317294880405518339121998471968312243419610959895251388675647027549246167166028160771772566446046164903610987222507156206454143785415762562080110394407547185125982802791221011933368680926583116236125002567473945,
101383661285032484988002000641888354805186138044795846635038174792657046675136753521285434254783414113108645679391822747762383157470376419410719246620366121826193757318817422235837427694175264946732872414863162236186220916188300577632683303979435571324518011424344048849991381645672870239727241800214388991775,
89929737769716709617073205762656539050528404074682089043113209086139557619735396300802449700847483212427958073267821239655401182456448373523394806761077872718187382767657099640824977065892065756086481378762375760986697341700832374569114313503115436875034684984463284101033221499917485642466605938552682381345,
106323750220516990885365046622472333828223789646029068717194717134640221737937527153103957636121113201656213687279823324799313947365922255324867746066633778966217296803222003367490414388014635700936310836887548444060163532406906240973640385327051662387885848981471950302410444751180091783468277312209768435768,
125526448714136586731775449724340155686798244076086898271812851482810578628107873198618218591256906509748545345238067063081944227449088871804928934023533792570721554264549577006165210269429313400213326698515061832714837091958611376406660998921933025577438582749934431740964142341844858556787517149967450443942,
136546512295047350018605758511225267430995845070019692966870526392882081309073222524116803422281747282220509228177636157827904044206455352756592707053294187303650720128466289811559324640839324267188293300195069125294731895869174607696052288477737502552571334927549622726812054970567605548766421628911795904678,
109082050988664646712360842312296450157403372556675503395861160573979779256525057863348442426692326167801044896612033797386103272937600349729247282585241386030741524329865514377411226537056695349638732062799349211776386667406903421108991566847342034347971079206279242119950588739655862293647235604488733608259,
125543842301269904512545388567238111454620711184173623703845831306945340633646505123737629509886571744803041083956828437906142559656360698807012500355829438856209398144814431116138995202553437149269594090523194367881874876442391236989080224949821486774770264375874224370823205612154493137913996926321278567182,
154473900754870179660843523616671953676500063528580588012555526806655282647384941993408925112693784458832504542287092837553810646915891685807533810131702897256701610392053281454876761736689948115474138294097210372721197713307256537232389120623772502993143661865128591288340692572955512943812116542746843028519,
154210425812034272859785858531053427048730175266765277717803054063679944026191177459369908048031379931848975740351987092354216285877407306026204644969715428116937127914753989488049495367540545553974310145102380196989896258241479372688272107305834799276503246552242291203227493691102887771783206438812827332608,
105961628951545648691687453755897002124659602959136234316392912628312702821201514117814785299472657773071799687240161302819131132793149000029182519328853912379233833242094139055895800882177983682411519156066176213782406299830696551676750575762949565907800988975675418774673401704913966800310280418677098159235,
150370731974026815114939584674280000436064517690181739273318723349921782192100331112241055387623577406686567455691399933457998209014826678975474968938368548545566238825513500442379661118528268782267587404700096993581044047906279814184841220418873895584510990652075787698730915251240806937123102432090593157488,
142974914133133524819098455212366404264513347120995669615771814076249127374288256833737082189155402852164200318580571091458805391175974825711334336968399894419007055137995525910538747642369426886575893521691851789420121378956930008423625637319306293332957289055705042445049688639133794902680358401760815359153,
93946146649968018584473230996975227038626136941388151306497918880909531688250837529266903026417794886390356761870498123232142593871734967288391743370553687043251416972971298401016204175931046717023830664883191412865589409019319250386386201282093314492399815147961830922504161009905311519165711632213461032242,
124519706032223299688939981388454682109037962520282390443581260774074080947256865753417777589699394852871352146270422701465247685123297157737236523208806556197894997511611364745500643190974588517296468809943896393945547001428871744565701276513771786900526184735357005290806259839776059584679412657359485971549,
103886711566310833770337818767247459355265319754190980672267469895642862719663587230137992795772378580927748772754813999018206856836362726942676255678298452863216914443504850429592266614963352319317209112939512389325669399141652426104706811739933322833640920419602387803474326522823681065425184409122449791169,
149628725933555238970172431585486771346408443757002412376120164921191603986866827143813680810849937211671725133485280373398092157142956958655216525419255951323057387369251139514916994017051843571999058086133663478761249222315856627277755129811446180360976183507931035759633844122971555819585627675227780155461,
125352408745274587674804919314254771123268802886664210762423565148960587389290098170821306416300848974045012727944996128290875775910752141512686789341884931431565199690328088808919900251966772737718847117860983952731751431297629692494151201187307270967903169634292453786162512684011082029407951336765534645591,
135328196668858910212664102939852131230451453442614618056632794457326564317390575861428346710956874768005203400648105341756232800344087142264217906857300113284010707081216645643597866634397415414100793800689631811880124052775618301923657434852886336982623810107950866644564636248501636893570531849752404824064,
143267121121974495084286875357529811881354163295805768356426998842461983933074550651121375187210699060546568852935155691333573585378673243085940500700485555678913661786845274168605058611180287322254130179295191612257850818968727740025158839386361596185024130558252361864076804285513710046416554381400818546745,
108478576384979106296716214121671965634209747413647219150099601316050319916733738823825352187873553081789213494893669216641296304673786464764645676659320001182101006445345109286345940613883856155904493787415043662853934780578635405498209418692060630454304785310503653728280332100269466011012042044373861829237,
140959133855105447421510171205044551206827438980863138549812544145135982262242519075677535458644637618261656622096022881966487110943276111705208820869623419818053843851416298017017801028596150203381819203663905599556444824863737690915528547259015889497264172178465522678253715753029018749851104725826860227910,
148282939812321862570949641129786621060488116127124664054801137858565573742258594541484938472004665539818829303779201575983061811730902317791725560226150602485773896533534201796532071839660729587157898438169297612542917806628194262342950489630124554929213568655417083569200632512771964956020399278841900905929,
127849956960671014057420210050457342707917310897678113947889867797082559958424763007519713780590045626755087443844038398277070413974682833610680821691956567748071403997222291573467548885859874788428559292146023160167744527995530681592963709785664302368439195154537642870736232648207525972017663024110490008763,
135681341878254613846594035152136304248447059941073645583081428799513107410632910574351827000160625274287073168810361099291214723039693456641554898811454416578457484664507987122735636066352811416397133157802726413797148264891788354347599220457560413764316834137069356792731759559755870000737330328322655144780,
117805956775360987742660870917374443059050461161492930351829829111094188436754563442786142146261857508400369647327065477519264229838466997927495902370215108329329073722896352717647274419197177833883230946026353662679584966381957752776885167322506607268559704646579838646818908526406912207205788008902882853858,
148853668212361624885356697826019897040658501805322931302634734070749552222636549659489179013816605979985604555320970500923531726540433629080035981987563176257689484854845096417380848235048429538717201837833123120792472689619166983554718978759709092768302981256601533304135557193316020913823825868175383801856,
127634685339594446554370133282067040742137194839720336046478295280136354875708344177422705841983789188640932609151961733210722478675487221432000272337928476184487159757570046069294709578301316429171086747663691495417982858049069416324668149069289238224364738152852989131598425077641880765739091117208676997539,
143062741508245483934684949865100572439431688339038544929096244201110025927001465045671768881848341983845180299121298364451970943300506670771217907950161461132137853733278435962936541913621382125244886178260689229970505630393606644419564647546757728834351212240530120529158903393020071616652089404530819720553,
101794496419206647370717931593243057182242855399402740721351184899340943476352522691285145497722619965916691434712146013842105922896059407242861701462900116410948526420277654873564300423943651813923729650818748153927176828919739186611880378413614474964624335256115543109164307460169501643571850376485791993141,
150898278638376018788151698350756815148346366397002856499818392695976935622267743963492226073151848658984551933064473362001636506862450109365533681607733772712771242569481040100968678214597264710604114007508484354805282436468246606209245147133284902088549483494038286009561707590993536942720298709962690960104,
151573297024195903818215555273076332230879284598125059269887112430990719846982166897436427891132493010463567521070262490731017840208823375679999791598213011963692795055384638989485689692417254282329686888532769558726057289431348852327182993185664556954682001234138609411277798882687870336507216017091316848747,
151939998340346803290565478551450753832352759068145476728107651180564659282610811894581323313459938736012820370047880316898138652223231507803898691588515993551661817688317853719072017160340679024883117600822774260464507623055685047064733611738682215104718792870523511182103536438487151409854398682493085548815,
21788953637966343255470720567296502452044982076665911377259180950805830252605]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (43136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

end Row

theorem lowerAll (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 7 ≤ t := by
  obtain ⟨s1, hs1, r1⟩ := q70 5 (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 0 true t
    ⟨asg 2, by decide +kernel⟩ ⟨asg 0, asg 2, by decide +kernel⟩ h
  obtain ⟨s2, hs2, r2⟩ := q70 5 (fun x : Fin 6 → Bool => (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x 0 true)) 1 false s1
    ⟨asg 0, by decide +kernel⟩ ⟨asg 0, asg 28, by decide +kernel⟩ r1
  have m := yn (![0, 0, 0, 1, 2, 3] : Fin 6 → Fin 4) _ s2 r2
  have e : (fun x : Fin 4 → Bool => (fun x : Fin 6 → Bool => (fun x : Fin 6 → Bool => (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x 0 true)) (Function.update x 1 false)) (x ∘ (![0, 0, 0, 1, 2, 3] : Fin 6 → Fin 4))) = (fun x : Fin 4 → Bool => (43136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by decide +kernel
  rw [e] at m
  have hl := Row.lower s2 m
  omega

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩], 12⟩

end PEqualNP.Outside.V_meta_70791__k7

theorem PEqualNP.Outside.V_meta_70791__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_70791__k7.C, by simp [PEqualNP.Outside.V_meta_70791__k7.C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_70791__k7.lowerAll⟩
