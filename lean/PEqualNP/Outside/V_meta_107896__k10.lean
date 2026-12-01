import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107896__k10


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
    let e := fld (PT s) 36 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 24 0 (NN s)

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

def rows_I : List ℕ := [10, 11, 11, 12, 13, 13, 14, 15, 15, 19, 19, 20, 21, 21, 22, 23, 23, 24, 25, 25, 25, 26, 26, 28, 28, 28, 30, 30, 30, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 50, 56, 56, 57, 57, 57, 58, 58, 58, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 72, 73, 73, 73, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 96, 96, 97, 97, 97, 104, 104, 104, 105, 105, 105, 74, 27, 75, 76, 29, 77, 78, 31, 79, 27, 51, 52, 29, 53, 54, 31, 55, 88, 27, 29, 89, 27, 90, 29, 60, 92, 31, 62, 94, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 51, 53, 113, 51, 54, 114, 60, 120, 59, 61, 121, 59, 62, 122, 74, 98, 75, 99, 76, 100, 77, 101, 78, 102, 79, 103, 74, 76, 88, 75, 77, 89, 88, 112, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 98, 100, 112, 99, 101, 113, 106, 108, 120, 107, 109, 121]
def xs_I : List ℕ := [0x38e333338ccc3c3cccd99897b6f6dc719999c6660e0e666ccc01db7b6, 0x927c3c09f0fe4e4f0fe1f8cb8f8e001e1e00787f070787f0fc61c7c7, 0x124bfc012ff04949ff1fe3f13f3f0001fe0007f800007f8ff1f81f9f8, 0x3f015557f555ff00ffe003ffd27fff800001f8007f807ff001ffe01ff, 0x2493fffe4000ffff554aabffffd24001fffe00007fff800001ffffe00, 0x3ffeaaa80aaafffffffffd202d801ffe000000007ffffffffe0000000, 0x3fffffffffff9292aab5564a402dbfffffffffff80000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x3
  | 3 => 0x12
  | 4 => 0x4b
  | 5 => 0x108
  | 6 => 0x47c
  | 7 => 0x3e7
  | 8 => 0x44
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xd5e239fd7f5164964e9b91e0
  | 3 => 0xf40d1c05f05c104be1788829d3931fa7c607f7aea769ad38a48f3ff27e8efd227d024a40721f61126d2bdcc558fea8db4408f0d8274c176523f6f06f0fb8415c066707cb0448f262
  | 4 => 0xffd0daadf6c53fa0f6ab2c15f61b8fb1f4efe35bef1cb55fee0cf5f5ecc6a9dbe3b8ae50e1710302de36887ad91b4371d795f51fd487dce4cdec6449c5c5ddb0c193bdccbf3f03e0bee1bc7bbe368edebb10f217b904bbc6b5139c8db2aa9ef5acdbe6c1ab4b1966aa781170a877a99a9e52019899a4598498bc335997315ece96070c658dbe6d4d8b876baa8864109288372f47851a93ce84a3ec087faa88187d739c617c66f57f7a1de8e377437b9d76f29a2375539e17749f544b6f4ca90c684eb895655e0fe96144911b5fc42ad15cae9b365994fbfa54eb97a05475395d4c623f2645996bc9452d8e2d45133b8e4408f0d8417b0cff4147b6b53e39fd6636ce08a0367e2a8634948a9630eedf1a29047bff2581a7f722519a2f1fdccd551da64eaf1a13421d0e05e608
  | 5 => 0xffda6704fec91902fd81c057fd3ea899fbb8b7a5fb38e86afa03f959f9bf3389f8c415c7f8a3d6d6f835e39df7cf8a56f6253f83f5ae97bdf4226396f370cf9ef2a0c905f0f64c2ef0c77309f0c71827edab52dcecc77dc3eca5e809eb5698f0e9c203b8e9894c90e73b8790e67dff84e64ce86de5aa0000e39ac9cfe38186bbe30d75c7e2264e54df3696b1dec8bc3cdc93c99fd9b5d7efd90e0d0dd7ac43a6d795f51fd6b49dcfd4d4bafcd32b4372d283ed41d166b5e5ceffec20cdf5a79acd2346dcccfc3340cba5db6ecb893373c9797b4bc9384e36c8cfcb5cc877cf2dc82237f8c8218eddc5e9d599c57fe512c4950254c48866efc3808da3c3191ae7c2c41a21c281b868c1e8629bc1bd053dc107de60c0ce1d97c035c5fbbfefb8ddbf3d2fabbe960858be93d2a9bbcaa6a6bad109d5b76c4957b66ce9fbb61de743b5ca10dbb5139c8db4c2d5bfb4253eadb369d19cb2041ba8b124939eb0fb28fab0cffb01af44a91baebade34aea96e11ae151e8faa8ccc6ba919da4ba90480d9a89ba183a877a99aa85d9efca7dc5da7a70f056da5a32dbfa59f364ba5367c90a5300cc0a3eebefea2f5b9c6a192ea4fa112bd9aa0a09ff4a00ae7f79f7d50599df0b0349cea6ab79cb6370c9bb2ed819b457d449ab65ef0990b517299034358987a195b9861a504983e0a7297e6d2b893df04c2935c45e4930fb8e292fc3cc392a1de6d924ffd7d9195f82690ff5f6390eaca899035e19c9030db118e9f4b398e72d43d8bdbbfe18a5243ec8a1d6c28889bcc5388041eda87e7373f87e0309a873a2c5c86d5948786c4b84f864cde8d863fb5ea84c86879846f90aa82a9b9ab827b2ed980d555717fc6c7d87f1091bd7dadcdb67b2be5457a93b46277e308b7778db01f75c184cc731651dc72749eca7193730371063d436ec811516d07acfc6c64860869c7970667d74d886758a139671165a56460620263da4e6961ee40c061b396aa60f0102d5f0238a05ee88f105e8aeb6b5e4128fb5e3ba7555c37e3655a79ba7558f31c42580605fb5784afb955b20ca95568ab105444d41d4f3c457f4f351e234e9df6634e0b64ef4df639c94cdbba5d4afbbc484949b7d748a0a0d945b9d8f94549168643bc0c1840803dd8407c8b423ed81db23e52f99f3cf9b73a3b49dfdb3b02f44038e6cbf538cf25ec386dc5ec360269b835af744334447acd340e53943362656432fd52c63281e12931d3748d3049af9a2c7126e12c4937a52c1b9dd128e407f625eafa4420e7180b1f7f1e061f1b00c11f167ad11ea458fb1c70b11c1c6d20151bf114de1bdec9121bc433931b0b803c1a0dd9e319ef05f4194189461832992817e1c9d81768cdf917522d74146867bd142f48aa13fbf260116b6e160f6ab2fd0f3b8e1c0ed785290da4c7900d559e3f0bebad0a0b42022009649c7f09326631082c58970653c2fb05ce4d71056f0fd6033e441500b4dc8e
  | 6 => 0xffff59faff7fd894ff2a6de4ff25b699fee5d965fec09fa4fe8fffdefe30eca4fe1c83bcfd5a571ffd1c9f48fcfc4c08fcf251b5fcd2a9c5fbd62c95fb40476dfb2794d6fb07f982fa03f959f9304afff8f280b2f8412956f820a75af80aedbef7edea76f7c76311f7b2cce5f6f7b367f6b162f0f6a2724ff5ddcdcaf5ae7c9ef573d0acf564e13cf52c23fef51eca62f4db641ef4d471d4f4787a1ff4618f00f3afc166f393c4f4f3103a22f27ec60ef26d81e0f2246897f21125f0f1ccfec7f1b87662f1b7a3e9f1785e39f16bbea6f1120026f0916b03efce33a6efb27997ef5575e2ef2c4558ef14db55eef6dd54eec88eb9ee32d0feedf01c3cedcaf96ced5ef835ed02423decc9860becaae155eca8c340eca3419aec668de3eb238b86eb14e5d8eaf2cf9eeadd0e8eea905c8fea8f9317ea7f7f1bea63a0afea42ba8dea06691ae9fffed9e9b988ede995b2c6e982955fe96485dce94b7ad0e8e6efffe84f0f67e7207357e71ca363e643cadde5e643e9e5debeb5e4f42d93e4b1559ae4a9fb75e4978844e4172d69e3d348f9e3c72a56e350bfd1e3308c32e31f0059e30c607ce2ac6e62e2039babe1c6f274e1b982ffe18bc0cfe142ec4ee0ebd662e0c56181e0a77029e0a4a326e0803f61e073cd69e06d7755e06a0db3e02d9d36e009d9e5dfefde70dfe5a8dedfd2bd06df64e60fdf2d75a9deeb0209de70852dde6709dbde61c4d9de46e421dd923d9edd6b9305dc9d6b55dc8d4912dc1ae766dc18d825dc07a793dba65188db6bce7adb37d3dadb1aa5d0db15dbaddad27344da772003da430a9cda3be514da3685ded9e064c5d9dbfb0dd9d77dadd9906e99d910a3d3d8e39e92d8a224b9d84d867bd8274054d7e2f5f0d7e1e386d7cc05a9d7916f9cd6d3a0bcd68d8af6d666a699d665c647d6449a09d60be1ecd60a39dfd5fbe069d5e644e1d5da66bad5671a25d4f4af74d49d6567d47f598bd40d421fd40d295ed39abdced38e37f7d351d0b2d2da3f03d2b88a92d2a1c988d21bd9e8d20698bfd1fa4c8bd18e0123d169ae54d14b1a0dd1486ed8d1400b03d0fdbd60cff17bf2cfe4eeeccf99e705cf96b74ccf6ccab5cf58ecffcf577344cf4bbc4dcf3ef9dbcecfe865ce8713a7ce715a0bcded2415cdbd8e2ccd7819a3cd5e1fb4ccb83504ccb4f9cfccb2afc4cca4c278cc85ea86cc686a82cc40417ccc3ae502cc1412decbce2cf3cbb2eeb3cb3ff980ca83c601ca70a446ca3b1e97c9fa3141c9e92fb8c9d4df35c9d23f41c9cd4422c98f6dffc973fcc1c945dde1c8d80f3dc8c9b1e1c898103ec830d46ec7e039c4c7b441a5c79f8f53c78f2a91c77e9f4dc72a756dc6ff2f38c6f7d750c6bd93b3c6bcb85ec6bad9bdc66d33e0c667a4bfc63f11afc5fff204c5bb7b90c592b1a5c57e1629c5255cbcc4f09c32c4b649a9c4a13970c4993d4bc48866efc430c4ecc3b75797c3aa87d9c39d9b5ac37b53d2c2dc1ddbc2a20411c28b7a71c2703b29c22c7bc6c22a0bcac1e8629bc1bd053dc1680925c13a96aac1312194c107d522c0ff9f32c0f67a51c0983e6bc05e28b4c0445151c02a5713bfefb8ddbfe52f29bfa8a218bf994cb4bf5c97c1bf571312bf274df2befbcb1abeca0b68beb9737dbeb57bb4be8714b0bd86dfa4bce98b3fbce47462bc7c1b02bc4cb036bc3d883bbb9ebebbbb912dccbb48ef78baa8f247ba8f90c6ba394172b99b1ab3b9911bacb9856ca6b97c49bab8fae2e7b8f11d7db8e4f0f8b8dd653eb8d085b5b88accddb84988ebb82d5ec1b82b5e9eb81eb81bb7990b6cb6e6abaeb6d9d538b6bb7d15b6a50151b6687900b63ed377b59f8834b5615ac3b55392edb4faeeefb4529489b4236f1cb400762cb3e2f7adb3b6b45db3680367b332182cb323310bb31dfd24b2f64fc0b2a80508b2a515f9b25a74c3b2489efbb23f2e02b22e6e33b20c949fb1e906f2b1e2fbd1b1cdeeeab138df91b0e0ff31b0d07fc7b0b31028b07b529bb077717fb02fbffdb02d58d3b00d7b65af5f07a6af42150daf21b7b0aeef3ad1ae8daca1ae7c252cae6ef58eae49623dae225a7dade2ad1fadc5c484ad405491acf3f743acecea81ace56715acd59aadac6f4b11ac5d359eabe55d51abc248b8ab5409e6ab3bf8b8ab1cc541aae62f71aacb2e12aac78c6caa656333aa41b791aa0c730fa9ec8fb6a9e9700ca9464918a940ab50a91ff245a91fcc4ba91e5ce3a8c4ef29a86d050ca7e78542a7e0453aa79f82e7a788f6a7a7605fd1a7070a16a6badfcea694fe4da657e83fa5d33702a5b2289aa511bf4aa4ca7244a4c486a2a41af190a3d7de14a3710ca8a353cf24a2d11046a229d676a1da6484a1d919dca1b06d69a15f023ba0a619a8a0a18ae4a04a86f7a038ab8e9fa8339a9f5a31a69f2f74ab9f2de6ec9f1eb6cb9ee46b749eb7f63e9eb409059eb23b9f9eb1b99b9e95d1669e4674629e12e7bd9e0a8d209e088cfd9df0b0349dbfa04d9da14e199d90e1ba9d7bd2969d659b859cdeb2009cd689399ca57dfc9c9efb789c2a723f9be855d59be79fed9be6bb459bca52209b8bc9099b89170a9b2c0ad89b1cb5f69aeb5f319a7180929a4e88189a1dc3e49a137ba09a0407a799836a9d9919a675986e071597b0701e975ce69e9703fe6396e340d096c4950196b499cb96ad62b1968b3e639643656b95bb454f958dba3f956bad249560cad5953370159531698794bcfc449426909c94068779935196339305a12692a3f488929687de928eb7b19280512a922b7e6a91ff39a791f79a19919826cd91940a26910c8c2590c9af2390b81ee39091e03e905bcbe58fd7841c8faef0358f5789ca8f40e2188ec48f138eaa99658e05d5d08dabb3d58d9b23c68d7883698d2d49518ccee54d8caa08038ca125358c162bf18be57d838be557cb8bd5ccda8b8f4bfa8b8114908b6cd0ed8b5aa2e08b584a368b49a3908ac85a5d8ac82f1f8abe26cd8a9b2f1f8a8a99848a5e684b8a2ea90889f8cbd989ecb35889ecae0d89c47e4888ef3ca388d60129887e4c868825b1e487dd7f588777116a875e8aca871b7af386c7269286c151e78673e7b285d8c3ec855a81828518d7258488c6ca845854e183f9cde883cb8e7683a6c0de835356ce82a686d68291b97781ffbb8881e79d0c81ba76338196375e81938db08183318e81742ae1813fa649813b74d280b157e4809a6dab8052fc03804fdc597facb5657f9991cc7f865e927f84c9307f6cf5de7f23ca8a7efb11ab7ed885f17e981f8e7e1f82f37e183cf07e0ee48b7df117577d93c5a87d757e127d450f3e7cf658bf7ca1c3607c7d8c8b7c79bc8a7bdb31cc7b60c0557b30de917b2be5457b11daa77ad34a0b79d9ecb979d778f579d0a03179c3411879630bca7937044c79121ef879057c577873ca6278681f70783f8629782c57d67820b0db781c220b77b3a89a771db87f77053d55769a7a137679bb8b766b6eb07657fda7765371d27602faae75c184cc752206dd74e256f174aa0d6d7479540a7455eab574470cd67407ba667402e36473f17ab973eea77a73c89fc773c5e5d173bfdd7772eb1be172bf23a2729dbdb9729b5e5a72987b9572670fde725607ef724d27927230be6d719373037151cb7e70f016a470b5eb26704cefb0704aef8d7042cd3f703e490a7034c8b56fb9221e6faaef6d6f9b92d76f8012c26f6868796f3e1bed6ee495206ec811516e96a2116e12581b6df19b046dce077a6dc2f3526da1bcc06cd0c9c96c325a066c21b19c6c06d72e6c04b78e6bc737226bc47f916b8aeb816b88e4ea6b86f7be6b2368916b12d14c6a9b0e636a28c42869f1cbb669ef807669e19b0069908bca68b2bbae68795621684cc6f7676b77e5676197ff67287f67668e867d6668f32c666216bc665566e7663df069662302c66610f18d65c5cb06657577a36546c41a646c421d6401901363f1b7c263a745e9639e6b6062df31dc62a7964f629dc055629d3c9c626ec8d86262f1396220bb0a61ddbd9f6127c6c4608ede1e604576d85fec6c3b5fbf13d65f53ab0f5f0238a05ed1e37d5e57dbfe5e43eba55dcb5f9e5dc4f7175d07cde15d067f975cf67f135ccf8ea75c79aba45c6144aa5bfe16df5b8a36c95b5ce2ea5b3b0d235afc1fbd5aee67be5ab85a855a56826959f7f695597e932a5902aff058fc715a58b49f1258156b3b5800482657f9f9fd57da972e57a21ce6578b091e5775d9435717c431566e305c56269152559a70bb558a36d7553ef23e54990322548c327554894c115485ef40544a9109544a640153e7631a53c54738533385c852fc9c9e52de4316528c9e3a527b0383526da3bc5260554052230ca4521a96b251d08cdd51c72ca2511177ad505edb3850348dc9500a0d324ff707624feb97c14fe745a64fdc1c5a4fa177434f8dd25e4f54a4dd4ee425f04d2df90e4d2783864cb33fae4c4c760d4c38f3004c28f1b14bcd40034bc105fd4b9218014b91869d4b778b3f4b71364d4b5a678e4af94da34abf05ed4abc57024a9bedce4a95b72a4a91309b4a1aa5b449ed685849bff7c649a4b4654997978b492e1cbb48a67bf648a0a0d94827c20a482117ef47d7cc2447d6e19e47ce812447b3a7b247736872476d6e10475682f1474200c846dd94f046d71ab646b35bfd46b15bda46a4b55746670432465afd8146592f1e46446a1646277e6e461f8e6b4605b1c74528da7544df44844446c39a44368fec44149dd643f92e5943ced8da439275fc4369e598430803ec4301a81f42ed29de4298c653426ec0c44206d659418a888e4146e879413cd8a0411a87ce4113e9ce40dae5b240c9ddc34053ec263feb5cd43fbe79fc3f774e533f36e9833ed8227d3e9f163a3e80f3203e3237cd3e21d7303cf809d63cf4f2ca3cd9ae8a3ccf5f793c7bd2b13c6295de3c2e40183c2c37533c1a26443beb1f653bdbe3f03b9068333b779d3a3b4ba5d83b38280a3b159c543b10e1e43ab14a663a6a22863a3a6559395939733954ee503951f95f392c3a97390ff95e39092d5a38de126238c50681384ce92737e0424337d4bd5537328e2c3712cabd370cb46e36f7bf6c36b7b07d36a6c2ee368e8a14365ae79f363f2748363194283625802335914fb4355e53a4350664ca34994d79345b868a342c496833f8f88733e5640e33a44bd832e017f132c7b0f732061a913193d2de3185e9263152b0f1313d4f3c3131afe731264a4b311010993104d9fc30bdc3c230b1ccf230a150bb30722bda305e62e230337646301e2a5b3013a36330049f2d2fe4ff772fd05dfd2ea143722e8e3da22e5e772b2e10e3c22e0889332e06839a2d4197cc2cd552602ccc719e2ccb22ba2ca10cb02c80a81a2be077002ba757ed2b7a8abe2b0aacd02aff6f6f2ab0fd562ab0d04e2a9a5cd12a85216e2a7e2e122a754c01293d558e2903a08628ff2dd028a8f01f2860ae77283beaa52836f92a281ce6bb27f8a08a27d72c692752327f270e521026f3ead72695dfc02689410f2674f1b8266e17de264f946c264e6d02255cfa76254a923d2520e085251cd6d3244e48ea23b3a22d23b2c81223a1a471237ab08b22f9c51422b2e25a226f14fc224c6735221e3df42210f1b321dd9d68219fb6852187175e2184601e217c110820dcabc220aecb6320aa7574208ff36d2046524f201e24091fcadbe91f98fa681f854d811ece3ccb1e74f7d61e34ed711e1dd8ca1d30d3211d065eef1cd243671c6a707e1c25ff7d1c1859c61bbdfc4f1b5137a11b2c7e711a4115d71a35452719dbd5dd194e2c5b193a5ba219302cd618f92d9218810cdf184f591f1772d3a6169bd5f51694edc31679826f167047c31641284a1600219b15e151be15ca58c515188b2b1501986914b6b7e1144cf2621438989313c43cdf13bb767613531ca51330c6ed1324ec381316484912d1a5f0129d960912518bb2123b3c5411e9a79711a7b6c011843a78117c08a11178df1d11774e311147e62a1117b6b310a7e9b50fe8f1a70fadf2e50f71c3a30f5fd45c0f0ae4830ef771a70ec7c1fa0eb433290e9a4d500e3de3690e1f80c50dfe1b860d1e1cca0cabbe520c96b8bf0bf5cbb40b7e0a700b68c89e0affb9c60a9d01560a5050ed0a4fb9c409b8c4fe096c50be0944bd4e086e5b760863afee08569d6d0845035e08067a3707fb589107981c34074a9c070747833f0707bd0806d8982706995c81068d4108061824fc05eb43b105b18e71059a09ea057541b5052362240520774f050e317a050238800501889004e5a34204ddfae304d96f0e04d16792049955f7043162f9041df75103a804190397ff390379f87d0366669c036567500363d99a03318f070324b3ee03170dad02afd1eb02868eee0249fe52024261ae022d290d020385d30190fb540171191d013b86cb00c59d75006d3474006bbd4000582d3800017e27
  | 7 => 0xffcb1673ff4aa3a3fef23b2dfeb9189ffea7e097fe94b2a6fe30eca4fdf9b813fd6e0953fd5a571ffd4e9877fd430dbafd0026a2fc6dadebfc5d1fc1fc091102fbe1a5a0fb5d2bc5fb14ea1dfaacdc30fa996266fa97d1b1fa43c874f9fa6f23f9e1f4a2f9cf62a8f97a599bf903d012f902a8a8f88948b7f862a77bf825e09bf7f84ea4f7f5373ef7e72e03f7e42c23f76888b1f7662177f7629b0af753f726f635c216f5d90fe4f5ae7c9ef50ae966f4f24943f4db641ef43b4898f4389bc4f417625bf392a12ef390e768f380d8a0f373812af340976ef3390e85f3209687f24d360ef22e5224f2246897f14f8cf0f10a8382efbdb165efba9a95ef680832ef60a6e1ef4fd6f0ef478768ef07583aeedbfb4eee31fc5bede5f0ddedae37c9ed7ad7d5ed73efaced1e8cceec2c915cec1deab6eba85bb9eb8538a1eaea10f4eae6d2d6e9b988ede8e5319ee8b81a46e8958d64e7e9d238e7d024d2e7cde5f0e7349c56e6c7176fe6befbdde6804565e6444525e63492eae607584be5c71cb1e52a5225e4f42d93e482f261e4749a13e4608378e4304447e42d1ac3e42d0912e33232e2e31f0059e2eabcd2e28c565be26e2829e2460b1ae1e997c2e1ce36eee1bf2029e1b982ffe1ac531ee17999e0e0ded6fee08f7eeae03f89e2dfd2bd06df91ff64df4af465df34303cdf2426fcdefcf241deaa075ade61c4d9dde54323dd834df4dd45b710dd3f16d7dd03f56adcf1fc53dc579251dc3553a6db9eb582db4eb1aedb371c08db22971cdb14abdedad27344daa70328da6a1d64da4522abda2befefd9fed7add9e064c5d9ae911dd99df430d98b9bb8d937c2ecd8d751f5d891a563d877ae75d86b0b7fd7fba1efd7bd4c9cd799dee8d71b11f5d70e163bd6d625f2d6c7bc91d68a30abd688d28fd63182c0d5edf889d5b0c101d59bef16d4fcaef1d4eee00dd4b3d133d4619a82d417ee65d404f092d38942e4d385c839d31a5d11d2cbc9a8d2c0febbd2b5b9cdd2a495bdd26f7d4fd25c2a8bd234143fd1d6f329d1b77375d1aaedd6d195115fd18f0aa5d18e0123d0ffceb3d061cf78d05e56c4d05183e2d035cef5d0108aafcfdc77f9cfc44a5fcfbb6bc3cfa1b9c2cf96b74ccf1d6c7aceed5e97ce715a0bce023dc2cdcc8dc4cda1b630cd5e1fb4cd46212fccd1b98dccb83504cc75d9d3cc72fe32cc326cb3cbc48f78cbaf3a65cba5adf5cb9b7e5fcaf6f358cac3c79cca50b33ec9fa3141c9e744edc9d28406c98702d4c968daaac8f04df0c7bb55c4c788ad7fc73b450dc6f7d750c6ea0124c6d67d4fc6c0fe02c6bd93b3c66f74ebc5f7318bc592b1a5c4e62819c2a7da54c1ed854bc1ce4806c1bb1ce7c1b2046fc16f1d57c098c95cc022510abfbe5753bfab71cebf5f1d00bf57d7debf274df2bed8594ebed5ce0fbeba5a30beb9737dbe9c3943be44ba9fbe34523dbe32ef11bdd81e57bdbb5d3cbce47462bc6dc498bc6ae53cbc3c95e5bbdc3b94bb9b2baabb90be72bb5e5785baec234abab6f6febaa0513cba98351aba85caffba673008ba480699b9989f2fb9864edcb9856ca6b957fffab951291fb8c3262fb8aa3f4db8a79279b82d5ec1b81e28ebb7bd1e23b783710eb75c66dbb7492d71b6ed6c3fb6e6abaeb6a5f62fb68e4d68b5be83a5b556e14bb5558651b53aed43b51a9965b490315bb3d88244b3b67e1db30486ccb301264db2b6abb1b2a41a1bb28d220db22c9ad1b1e1b154b195b12eb138df91b0a4368cb05d4fa3b02a2e49b003bd12afe877baaf8819a0aea7c0efae52a203ae49623dae2ca90eae23b8e9ae0013b5ad870198ad3c923fad1bf589acf09cf8acecea81ac44aa44ac43004aaaa23354aa93976eaa8894eea9f96f3da9efaf31a9cfb236a9578af9a91ad8fca919c274a8d5e99ca8b8f87fa89a808ca7e6a84da6afd98aa688e8fba627c41ca5db8c59a5d33702a5cf8132a582222ea56db38fa51c740ea4d72f15a4d193c3a4a55894a3dd59f5a3c35d9ba388d70fa309a1e3a3007baca29f545ca298d900a1d919dca1ae0d8ca0e8e961a0e35323a057caec9fd139919f73a4879f2de6ec9eef20ad9ed4fbfb9ed2edb19eb755589ea9a4c99df7e4fc9de6ada09d90e1ba9d78843f9d24dff19d009c189ccf15269cc105489ca57dfc9c891ae09c52937c9c4063989c08d59d9b8af6539b1cb5f69a2d343a9a2bf0ec9a2310399a1983c99a0407a799475fb2990e46a198af0fd9989dff9c988cfd229880b6b3986e4f3b985b1ac197fad8a8975b14e49722325596f7ea0496e89dd496c49501965ed0c0959e316795979236958dba3f95133a9195118d429454e4959410b07793f59bce93ea0c3f93d2238393ca07f193426b1b932a498292a4699392a3f488929918529264b39a923c820891e4aa6f91b006c5913b505b911b2bc2910d612b9106bd8990b7bbef901de059901b32de8f98c01e8f5789ca8f32be518f1fe70f8ef6eabd8ee74d808e2222828e05d5d08de37df38dcc9f828d2cc74b8cc3e12e8ca828118ca3ba588c6ff4118c6b23218bc2963d8ba559288b62016e8afdc4968aeb5a978ae19a6c8adf9a498ac426ac8a42ae8b8a0494468957924a88db05dc88abceae887114d1886825e78836b53d880c750387fc1d7b87cea64687c4fef387b6584d87b20f3c87502ebf8732b8638713a21a86a1bad68673e7b2866a295f86577ef18600800185ee85ed8565b21e8519cc0384d5b9e284956ac28488c6ca83f9cde883a6c0de838261d6835356ce833d78f1833c8ed4828924798270442d824c5818822a53f181a7db208196375e8183318e816b8efc815d65f3812331398113a0ef8096e8ca8052fc03804ba8a88019d9d1800a225f7fe323887fd9ea437fc716b97f7a89637f5b6db57f42c8667ea79cfd7e27a5577e0adac77d8d55767d7d84237d40db097d321ce47ce39a0f7c978ebd7ba48a0a7b6472cc7b5ebcc77b30de917ad799d87a4e6d6a7a2597cf79e6d81b79d1955e79b58018798eae4679700e3079630bca792dac2679076d4278df930678b77b62786385057846576d783f862977d9974477647b7e7749bf7076f2510176920ee8768c19bf75f2a81675895d3c7514608874c23f3d74b908b174b25e4b748175e27479540a744d19ed74325a9c73def08c7316b7a472c198b8727a022a72679788724d2792720ecb4c710caed470ea4f9970d34d3370ceee1970c9d03c70c723687074809d704cefb0704bc57d7032505a6f73badc6f237a2f6f157c266eede8866dde14946dcfa23d6d98e6096c710cb46bdba68b6bd60f0c6bb622d86ba84f0c6b77f98f6b3f5e516b2368916abb50e26a0f1d5d6a0d6c5669dcaa446978d0ac68cb1fe7689bca86684b16bc682779d667e7abc067821c756767387766a3ab4366a2732c66819f2b665c3533663df069660f811865dafb50658e849e654db9cd654ac3896504edc864c6ae86646c421d6400fcd763b10243630f4ce96263bafa62632be0620bc57561f912876178eb486151c6e461395363612a92f960d26c5c60c18a315f7a935d5f1c44f65ed7811e5ebd76d35e7f60095dc4f7175d62d5115d58d1a05d2fa65a5d12b1725d0827235ce0e1dc5ca0e9b85c5753c75bcc1e6b5baf62525b2ec4fd5afbd70f5a96c57059fba90c59d896b159cd9e7b59c447cd58d6b07a58b4e7e358411a38583786b758156b3b57f9f9fd57da972e57764b2c56fabb4556c98a2756b214f5567fca21567e6e9a564b3dcc5640569055e0f5b055dfec2b55aa47105542e9e0553ef23e55202d0754f0966c54ddff33548be59b5485ef4054625bc15428668c542238b353f3e1f4535c089f52a30819522959a951a025af511177ad50a553025070dce2504ed188503801ab4ff94ae94ff51a934fd8ab6d4fb2149e4fa3e5144ee425f04e7735d04e43740f4d4afa824cd662e74cba9b914c7e740d4c327e1e4c3041664c2105f14c012b4a4bbf25744b65ba734b1c5b1b4abc57024a877fb24a4ff13349e50e4849da213a4927a69a490c395248feceae48ce03d548a55327486630ec482117ef47f3131d47e3e40447ab8589475682f147524f4047303c89472d8fb546d5891246c9eac646b35bfd46b15bda46a4b557468927214687951f461952b54619211945ca8bfc454bb48844caafc344a106814490eaf2444480e143e9801843e604024339002f42c0efc14293941e4282bc134279d17c423c7b5941afd1be40c81aec4053ec264000ab263f4f2ce43f46908d3eca41c23ebb12d93e11c99d3ded00fb3d8951fa3d47fd963d3ff6023cf4f2ca3ced8efd3ccf5f793c4a1cc23bdbe3f03b6147b63b47f0c03b2d91cc3b01059d3a55ddf63a49e4e039ebcf6339bafadd39762f35392f26b6386d0d823829b34e37f6b18537a5f90a379fbfb0373ef5bb36beec90365b819436464c0e36258023361fd58c35b6dac235b3b3e035745e563551add335205dc134f574ff33c18fa133a2714a33791dbf337535733319675a32f9920132c7b0f732c07573323e847e310c17a930d468a1307f9b49303ae59930340ac82fe4ff772fdbfd052fc59cb82faed4682fae55062f9e68cd2f810f172f8047cb2f2651922ec7501c2de7c7612d563e5d2d4b56f22d0ac13b2cfa33972ccc719e2c677dae2b8699542b68dabd2b3c4c222b3648932b29f1342b12a1f82af7a5932ae129a72acb2be82a98618a2a8ed2d92a88a5002a3ff43f296face328e873e1288679c92882b747281ff8f827c1ec4727ab5043274a864e26baf574267b1a442644e01625c5cf1a25b5f2ac254a923d242fa89e235a9d9e23534ab523488842233ee2a62296adb321fc3b3321f6ef2d21cd4b51218ecaf621627a83215826012130d44120022e0d1fdbbf311f9dbbb21f8ed55f1f7e897a1f38395f1f2295821eabd77f1e6a9fc11e68f0671e4653ac1e34ed711db8bb8d1cff07f01cc206b21c9dd1311c20883a1bf1f32e1be8d9db1bd2e2821b9229e71b69b1fa1af4174d1a4fec651a4bc6b8197b95161913c0b818e11b2018b03e8a188305a317cdbd5217c7deef17c65cf6174612041741d9a9172b6de516c8d98116a27d2c15d62bfb15a4125d15a16589158a910b155622d0150ae36e14bb1204146655aa1437511f1412dbc913fb242413f7d39213b563d1138cab3f13833efb13531ca51337303c12b856b51262ec2a1258c5e112518bb2124fe677117c08a111542a051117b6b3110c08eb11058e8910b0512d10ae510a106278351060ab27104c45bd0fee7e9c0f55541a0f16d1890e901f9b0e5cd2f80e359f0d0dc9d7ff0d1e1cca0cf8da450cdcf0840be28d320bb81a200b84fa5a0b68d6bc0b0bd43c0affb9c60a88496a0a4cb54109a8e24709893538090f234a08d72a7f089a406c08458b5f083ab4060806e32307ea024d07981c34073ceb3207225c7906cc54a906a454a005e1cc9905e1bc8e0520774f04ddfae304a1051f0480e760044096e0043b234703deb66303da85f603a80419033c2dbe0326a0d302e2ba4c02ba2f110280c052023eb5e3020c3ae70207a25f019cb4e00182b8ae0171191d014795f400b25a5200b052d400109ccd
  | 8 => 0xf862a77bef478768e9b988ede6c7176fe4304447daa70328da4522abd63182c0d26f7d4fd0ffceb3d035cef5cdcc8dc4c9e744edc98702d4be34523dbc6dc498bb90be72b9989f2fb951291fb6a5f62fae23b8e9acf09cf8a9efaf31a8d5e99ca298d900a1d919dc990e46a19106bd89866a295f85ee85ed7d8d557679700e30783f8629744d19ed6f157c266b77f98f6abb50e268cb1fe7684b16bc66819f2b654db9cd620bc5756151c6e4612a92f95ed7811e5bcc1e6b5afbd70f58d6b07a503801ab4ff51a9348ce03d547303c89472d8fb546b35bfd444480e1423c7b59379fbfb030340ac82b8699542a8ed2d9254a923d2296adb31db8bb8d10b0512d0e901f9b0bb81a20019cb4e0014795f4
  | 9 => 0x783f8629
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x212000000213000009212
  | 3 => 0x722300001d22300000a33000000ea1000000c21400002033400001f33400001b32100000ea1200002334100002432400001922100000432100001431000000130300000722400000c21200000ea13
  | 4 => 0x7221300003233100001521500000e24300002b2120000703500000aa2230000393300000b932300002d34300009222400001020200000521000000f21200009a31400001334000009220200002a34100008532400004a22400002734000003021400002721000008021400002b21300003a3520000453410000123020000563240000b13300000102050000a662000007532000008e31300001833100001020400001b3520000dfb410000a02150000c135100007333000003522400006220500008f21500007f32000002b22400000535000007531400000734000008c20200002d2200000352020000b234000002831400000f2240000cc3420000213340000132230000153230000293510000b633100001132400001031400004b31400003e2200000063240000a134100006f33000003b32400000735000008a3410000b335000003021500002d22400006c341
  | 5 => 0x3c302000036313000379a0200006332400005d32500003d2130000533240000072020001083600000de32100004c3160000f333200014bb5100006921600007d23100012f3300001f6a010000343340000dc3600001dc21500002232600002521400001733400019f35000008f21300010534100020db430000a42100001f661500021f36100001a2210001833400001f6b4300034d2210000032160002743320002012210000773600000b83430000cc35000014b3300001d73210001dc22400009c3300001c13620002df3240003dc31200027433100001d20200007b2140000f42040002702100001a33620000482260000252160002b13150000893520000fd3400002c263100014b75100017b32300002430100005f36100013120600011c22100015720600007b2100000263010002893600000282060000dc21400001731200036d6250001092320003d53340000c43300002c27230001583610002df2030001fd21400021b30400014b35100024520400002534200015520400020da030001aaa4100025b20200033420300019f34100018022000036160100007b2150001f6a0200033734000039d2160000012410002273230002263240002d33130002213150003962200000fd3620000693400000202150003342060002eb2300000593410000e824100020d61400003423000028d2300000012210003d13320003b32200000042320000012320003213160001aab01000227723000227a04000036350000379a030000a23400000692140000692150001de2130000a636200011c33100026a31300025f2060002f52230000ad2250001062160000053420002b83400002cb23200004420500008f2140002ff2160001aab530000bf3410000a12410001e83600000e93310001502060001aaa5100036c610000227a03000379a050002b63340000752240002b423200019621300008d3400000593600002cc2160000333130001622120002a821600025434000001a2200001612230001343340000213600000e23140000753010002c2b020000012420000d12030001ae313000227a0200005c224000379a040000ef3240001042130002f92300000e23350000bd3020000d42120001612310003113140001d32030002a82150000282040000be3240001c93130001af22100036cb510000ad31400014c3140002e935100007d2210001e6a130000bd31200008b3140001c021300012c3240000f22210000212130002fe2300001f6a0300006a32400002421200005d31400021323000012e23100004c3250000423340001783150001703150000db323000286351000379b430000333240001dc22000012c31300016221500002533500000c3600001f6a050000362210002be3420002ea2050001f6a1300012c32300014c3130000313500002022210003252210000ef33500011a2060002a620500017d3320002ea20400006231300014bb300001df3210000dd3140000a22310000cc3200000b42320000423020001802260000d42430000bf3340000be3150001f67140001f6a040000d42160000d32260000a332500009e32300008633000022e32000015f36000004e20300008b3250001e6613000286331000379a0100002622100010e33200020db21
  | 6 => 0x2a033100004aa2100005a3360000ea3500000a33400000cb2300002162060000af301000135b230000223020002dc2040001482060001193060001c326000021620700004833700020135200010a3300000433240002a93250002b02050000ad2050002eba160002193240000f52420000813040002e7a260000dc3430001ce35000030d3600002afb0100009030100000a2520000303160000202210002143700000783200000e2b310000d720600010eb2300003432100002b31500002934300002c2140000fa30500013f3010000263320001eab4300027e20400014c3040003e0a0300014a2210001fdb2100020134300039f2040001f72030000bf36000001a3130001a320700036736000028e20400029ea13000385a030000923320000f1b6300014820500012b6020001506100000746310001eb2410002a12050001f823200000fa310001bd2120000b43520000092070000073150001a22040000d53040002ac2060002eb62500008132100002933200014a20400015724000012a2320001763050000e2b6300029eb400002eb6300003147300002f9a6200029ea160000233040000563010001d631200025021200008c21400009933000014120400016e22100021e20400006f32100004d31200022d2030003473050000be37000004a6450000442100000a961500024331200029c3300001b923100000fa010000cf204000033321000274a2300008e20400007f2140003b43500003ae34000004363500010132100008da0200012d30500007733100035220500008c21700003a3300000363400000b12030002433030001882030000de3250000653210000543320000d62120002e7a250003b9b600000ad2070002cfb600001042050001eab6000002c3120000fd23000007f21700032c3040002cfa610001b533000013d3300000a9b230000437410000202300002ae2040002863210002ee362000274a2600004a64000021136000029e62400000f63000004d2160002b020700019a3500001fa33100016022100004363000024da20000314b040000fb2210000543410003cc2500001527600002de33200016a341000152a6100022b2120002a6b020002d83600000166240001643700000d420400030434000009b3400003462040002f133000001c30300018d2030002c27200000783210001fe2120002b734000012ba020000046310001a320600001b3020000c934300020f2050000ec205000229a13000168b430003d133000002c21700017030300025b6140000c53120000ad20600003e3210000332200001cf3140000a335000025336000006a2300000473300001fa3210001506160001ce33000014030500007e35000006f3050002b136000011322100029ea1500002b21000016a3320000e2b6100008324000029e723000152b43000151b3200013636000028e2300002243120002762300003546050003296050001aa20500019a34000001b3130000282600001cf352000229a1600015f3210000033210000c0b610001ba20400021c2120002e931300021322400009634300006333000001a3010000cea120003462070001aa2040001a822700010936100004d21400015236000012d3060002072070001a731400012b6260000ec20600004d23200014f312000135b5400004e20400004b33000018d21200035a2130000c033000010235000008b33200023321200024d6200002583120001643400000f834000004ab640001533400002c2b03000043331000010305000017a1300022d212000045b620000cea1600008321000015071300004b3040001993120001f9b40000043b6300024963000008623100014c30200008323100002c2150000333400001023400002b020400012bb210001cba0100002c232000169327000112b4300015b20400001a2020001103230000f933000001122100022962000011db210000de3720000482210000a2221000108b3200021a313000106b4300002f2300002c20000000e67500002e335000009520400013b204000249a610001e93210001693300002af61300001124000034730400030d3160002cb22000014f360000004b060002003600003a02400000ec20400011837000036fb30000017616000017b600002e760500008a3400000253400003342070000d9304000016b620000603120000f1b1400002c21000000920400025733200000fb230000073400000023700000d72070000c7221000206b6400015b2060001533500000e93230002652120002af626000004b230001ed3140000e4b210001fdb6500015061500006933000003b20500020f2070001f9b210002d720600036334200011a2210001093410000fa30600023d724000229a150001c03600000333050002297230002e53300000952130000c3305000274a2400000b2030001eab5200035ab020001a5a060000c437000013b2070001aa2300002072040003833700002a120400022520400016c3060000ceb430000177140000f93120002aa2040000a42120001822120001e320300002130100004d2150000456200001d4b640002dd31300026531400004730200020720600008e20500008e2060000cc37000031a30400000c10000021d3050000b8b430002a9312000366216000045b6100027820300038c3500000be3400000813600000132300001973700001f1a0500031f20200025031400012734000019a3600000e672000004ab6300004ab4100013d304000107b020002eb21600012d37000013b20500001b3030000c0a4100002c21600011da51000106b020000152020002d3340000168a030000b722100039d34100006422100004aa200002a1207000274b600001a561500010c20500034620600010a36000036863000016320700012634200004022000006e230000229a140001c62210000d93210000c43400000a122100006537200008db320002a53130000af2120002202400001cb72100016435000005620200009b32100020720500018a3140000ac221000194b610000e4b010001d636000008923000006121300007e3030000b432100000d20400018036000008222100017937000020f20400015062000038c3300000c524000032721400013f2400000f93420000d7204000183b53000176315000175321000074b0400004c221000135b6000017bb210003123500000832410003342040000dc31400009c2040001f1a030001383040000c071000023f3040002a022700019b3420001837200003843040002db3520002296250000b3307000106b05000031330000374204000074b210000842210003c9305000355330000382230000016b0300021e205000043b310001363700001ee31200000524000011e3040003b520500012ba0300013c221000168b650003822600002dc2050003c93400000da10100019734000026f2210003be2040000603020001eb3120000dd21000014b3140000b220100003f202000046230000041b3200001776000032d3600002e62160001f1000000151b5400006a22000004ab6100010f2210000562040001e52040002bd2060000a120200010ea0200027820700033c33000009c20700016320400032a33000016433000029d332000143b65000032b4300024a316000260b0400031a3600001343140000ba3300000fa3400000773210000d92240000c13240001cf31200002ab130001183600001a5a0400011322000023d32400023820700025230300001761500016320600037420500012b6150001cb0000000cc22400001eb430003df204000045731000043b6100000020100013630500021321200008c2150002d33700002f830400014e221000017b430000c06130000dc3120001173140002a6b6000017923100012b20200000fb410002d02040002d720400010b31300011db6400002123100009c2050000243210000fe23000007f21600002f2210000842040000d4250000004b5400007e31300015a3720002762700001dc20400030e36000030f36000005f3010000fb2200000173600002a12060000a9a010001c8360000013240000107b5300006533000019e2310000522400001643600000e13520002083130002e62150003522040000c822100014c31200036f3300000ad2040000a9a030002d72070000023400001f1a040001a56130000c073000012ba060000c43500000ec31400007834000016320500006434100008820400009b3300000af2040000c830100021534000016871400000d2300002dc20700003430600032d3400000582050000313210000df3120003cc23000013d3210001e92240000773430000e6b640000112500003ae3500003452420000ba210000151b600001526130000a9a0200004aa5100035833000017b0000002782040001db2210000d03140003873620001393500000722040000f934000019a3700001d03120001e13040000e4b0200033d20400014f34000037420700037a3600001c23310000ceb6500032634000024d2200001872300000bd31200014c3140000bb32100001eb200001973500001527140002bb36100038a3300001a5a050000642050002dc2060001973600003a720400036d30500013430400027933000029d34100003d30300012ba040000b8b650000cea140001232120000a6312000061203000032b6000003930100009d31400032f30500011f2040000862300001482040000963620002ac2040003893500000c433000008c21000004aa2400004022400031b60600013e00000035ab0300013b20600022f6200003413610000de3430000e93040000462210000783300003b434000016d2600003007510001aea040001fb6240002b02060001f9635000065320000334205000112a120001893210001f063500012e33200026830600033420600018034000020a230000143b4000006430100022132100007e32400024135000004aa2600012b61600018224000009520600033a2300000753210002ae21200017c21200010e613000354b13000152b010000403210000bd30200026cb620001b72400001622400000a9a0600021135000008332100009b35000029d3150001e4305000347321000017213000260b230001120000002e0b210001cb615000074b650001fe20300021137000021e2060000803200003983600002e53600001e431300000231000003d2100000fc22100037b3400000b33030001273050000f73600002153700000c436000011834000016133500016032600013f2120002a6b4100005b332000085203000229b040002b02210001e92270003163420003bc7510000573140001e32070000ceb0300000a31200001a21200004f3240001553160001d731200037420600025c36000025d3600000f100000031bb430000642300000d42300001193210001f334300024133000006934000004a63100013a30400038435000009d2210000ac20300001b21000013a33500003732100009231400014c313000216204000045b5400003631400031d3700001f422100021134000013b22100003331500012ba0500013731500002ab6000025731400008a3210001b33210000e4b410000176130002d83120001b66200002243030002963400003dd6300000a9a040001e43400000f83300003263210000773620000d7205000032b2500005325000023d6050000253140003503040002733060000ce0000000223120001273130000a961600002ab540002d720500031c24000015b23000035220700011e33600017b63500008a21000032c36000006f30400026cb52000168a0500025033200001eb6500001031500003f2120000eb2600001e52210001fbb6200004aa2500037d7200001e320500004a734000009206000266b6000005e3040000352020000e4a610001033210001f0b630002e0b5400007f2150002903050001b020400000fb650001aea020000a90000001e520700023c2030000f1a010000437310002733040002a6a610000f63170000fb2250002afb0300009c2060000437240000f63070000543150001912140001a822000000133000016e20300027a3210000f323100002434000020f2060000ec20700006a2210003b13400000ed3160002472030002ab3250001e520600015261500004a6300001953620002bf2210001506350003043600000202010001142500002a5325000191217000151a020000582040002362400000352120002003210000fb22700028a6200002382050001b02030000152210000673120000633400001a920300016e314000136340000043a510000352030003cb3400000ea3210002bb33200011323000019a33000000720300005820600003b33000022b2520000543010001d4a510000fd26000033232100001b31200015063000011830500035aa1300026d3720001e93040003522060003be20600017bb0400036f7300001a32040002ac2300000f83050000a9a0500008220400029c2210000892600001e520500009a2210001a636000023820600033422400034620500036032100010e63600004824300026071000013a32100000fb210000233050000a53320000023210000113010002b433000008c2320002893140003b436000029621500003632100004174100033935000016f3300002d93300000073230002d222100017bb6300012d34000004100000004a6350001113050003b43700000e6b030002b73600001b661000007f2320000f163500001c313000391304000064304000266b31000314a2300003200000005c2500002cb2210000de32100024d6250000e662500002a0000003ac6300001ab2120000e263200008032100012ba240001f971000010f33100007e3150001a320500026ca3200007b3160000d636200001e0000001b22120002552600000fb2260002cf72000016a36100025bb210002382040000c0b30000314a26000152b600003cb30500008e2070000170000000ad22100010eb21000221304000150b230000160000000e4b6000037db6000005822100000920500014534200000f00000022c25000026d3520001c92210001eb30500021620500014820700021e2070000fa370000056212000286240000143b2300024971000019460500006631200013eb620000040000000c06150000862270002eba130000e263000008322700022fb21
  | 7 => 0x2af1200002fb30000013b40000002a7100000a62100003f73000003735000002d704000026b7000002730400003b625000013b72000007106000000a60000011b6000002a400000014a4000000a70400003962100002d60400002a506000028a7000002e760000009615000021b3000002af14000028b3000000d605000008636000006a70000023e3400002b104000039a2100003b606000033603000027b14000026b1300002a105000008705000000b2100000ef60000011b7200002e321000043b7000004070300001b230000007f1500000fb72000001a20000007f02000003a6000002ae1300002d100000028a30000030705000036b7100001aa60000040a03000022360000007f1600000663200003ba0600001870500003670600000010000003b723000005702000025b3200000fb40000022760000027704000002b5000001870600003fb04000041e3000000562600000da21000014b4000001ba60000024b41000009101000023b21000025b50000015a6000001f704000032a7000001560400002ae12000016760000023502000042100000013b5000000aa70000011a6000002a404000022b14000033b62000030360000026a6000001fa5000002fb50000023e52000011603000013b6200002af1500002aa0200002a401000028a40000008a2100000ba4000001b630000011b40000013b3000001c221000041f40000008603000043100000021b5400002ae15000007a02000014b7000001060500003a620000004620000040a20000036705000003340000019a6000003ba04000026b03000007505000003632000020b1400002460500001fb43000010a2100001f70300001110000000fb6200003572100002aa06000002b2000003210000001eb30000002632000001a3000002233000003c100000010704000001b50000020a70000027b30000007101000021b7000000f70300001cb5400002fb61000007f1300003260300000ee6000002af0600001bb4100002eb62000010a0300000cb6000002273000000e500000032604000006a30000014b60000015100000030a6100003ab40000040a6000002af1300001ab21000025104000019b43000007f0600001ab30000018b54000023f5300003570300002ae04000010714000000a30000026a4000001060300001b100000016330000005100000010a07000007e02000017b41000023f5200000161500000d604000030726000000635000006b73000026303000042a05000003b4000001830300001f60400002310400002ea72000004321000016b4100003570600002a614000015b5400003da6000002a104000028b50000004a60000004a5000003aa70000039100000005b02000014b3100002d22100001ea6000003c60600000560500000fb60000041e60000039604000003b3000000ab7000001632100002fa2000000ee41000002100000000321000003a7100002060300002e360000015a70000029b2100003960500000fa40000013a30000013b31000012b32000040a7000002670300004060500002e721000016b4000003575000002aa0500001ba3000000fa7000002060500002a71200003ba0500000aa6000000ca60000001a6000001d104000004b72000018306000003b10000036b03000033a60000008704000003b7300000cb40000006100000013a42000006b70000028b15000033a7000002d621000002a30000011b31000023f54000006b5000003b20300003670400000d601000002b73000010b5400000fb1300000eb32000026b60000011705000016721000018b03000000721000030721000039221000023e5400002410000000db54000006630000028b7000000e503000016730000028a5000000470300000cb32000016a40000030b7000000860500000ee5300001c10000002972100000fa4200002af0400003b207000043b60000041100000022100000027b62000017704000026b64000001b71000000b73000041620000027a6100002350300002ba0200003871000000d70600002ae0200000ca4000002aa0300003f750000001a5000002fb70000004b50000015621000035b5000001eb60000042a0300002fb2000000ef1000000bb21000000b2000000ef3200003b605000025103000040705000016b5000000f10000002d606000002321000018b06000012105000007e45000041e4000001fb50000039606000004b62000022b3000003ab20000019a50000024b75000027100000014603000023102000023b5300000ab4300003d10000000ef5400002460300003610000000e50600002a61500000860700003d63000002fa30000014b2000000ef53000033100000022b7500001333000002ae03000008604000009b32000042607000028650000017203000003b7000000740000000a221000008b14000016b30000010205000001b3000000d60300000ee5000000ee40000007605000028a60000023e53000021b7600003677000001062100003010000001870300000ee5200000ee64000004b21000002b70000000b40000001b60000007b3200000272100003aa50000030b2100003b206000017605000020b6200001fb75000006b14000013b60000013623000007503000007500000003b5000001860600001d10200003f330000040b2000001eb6400002010000001db53000008703000007e63000000b50000026b40000012500000006b71000028a2000001cb71000017a6000001a321000005b43000006b7200003510000001bb6500001ba5000002aa04000004b6000003360500000b10400001bb60000004a6200001460500000a70300004260400003fb6000001ab64000010703000032605000019b6500000e40300000f621000018b1600002d605000004b5200001070600000ee02000042605000017b62000036b70000000a7000000ef51000020b60000035b7000000e40500000d621000007405000007f3200001ca21000020a6000002af0500003a220000023e32000037b7000001d70200000c603000016b7500000ee5100001c606000015b6200002130400002825000004020300003b60300003b204000017a0300003cb7100001ab40000014b6400000ef02000004b4300001060600002932100003f304000000a4000003ca7000000862100000910500000860600001520300002ae06000032606000003b1400001a72100002af0300001ba70000007f64000001b1000002da70000008707000037b30000007501000023103000017b70000007f63000002b41000001a7000000e50400003da40000004a52000021b04000016340000007105000012103000001a1000001c607000013b64000014a60000028315000005703000035350000001a4000000ef40000002a60000015a2100000ef52000041e2000000031000002e10000003c60500000e404000007e62000007e1400001470300001bb7100001373000002170400001c703000003b21000003740000037b6000000f31300000560400004060300003b604000001b32000000b41000040b40000011b6400001f32100003f70400000e10300003fb50000021100000026100000010b7600000fb64000006a6000000eb54000011a40000006704000041f5000001960300000560600002960600000db16000026b5000001d103000016b2100001010000000cb6400000d100000016a70000020000000035b71000036303000005602000015703000010a05000041e34000007403000000b10000033b7100001d00000002970400000470400000ee5400003ab50000007f65000017603000005705000007406000011221000016b6000003c603000013a7000001b00000003570400000f713000027b6000003b205000042606000007e65000015a03000000a6100002170500001a00000000b102000027b7000000c70500000bb5300000560700002fa70000041f6200000e50500002460700001700000001674000001861700000eb6000000d71600000660400001160500002a500000015b6000001ab5000003fb3000000ef5000000560300001264000000750400001500000001610000002eb71000013b7000000ab6500004370400001400000001fb70000040b13000002a7000004220500000a32000000831400003da70000007f6200001162100003b607000003721000018707000014a20000017b6000000740400000910300003fb14000012104000010204000009b6400002970600000ee43000022b60000030321000004624000008b7500002af0200003c604000003a50000033604000035b21000022a5000001020600001960400003aa2000000bb6000000c60200002e704000012000000037750000018607000007103000007b64000032a0300003aa30000008100000027a60000013b5100000d607000002b60000006b6500003eb4300000e10400003db01000006b6000003fb70000022304000001b20000015603000041f20000007e06000018605000020621000021b6000000c70200003710000000871400001522100001c60500000ef6200003cb43000036370000005b7500000570600000c70300000aa50000022b0400000422000000f22100000d22100001c604000011b70000007e64000003a7000001060400001f100000000b7000003ab6000001810000000570700003bb54000021a60000013a7100000ee63000040a4000001060700003ab43000001100000039b14000003b6000003f35000001210200001c603000038b3200000ab60000007f03000007506000041e5000000ee61000002b3000000e10000000822100000b10300003d23000001f721000003314000037b4100002270400001b604000036b54000029100000004b6500000ef43000009610000007e03000004a72000007f05000003b65000039a7000003f10000000b00000000e40200000e10200000ef03000040b6000001022100000aa20000007e0400003ab30000020a21000002b6500003670300000ef6400000ef1200003da5000003b100000007e4300001ab60000026b72000042203000018603000003a3000002460400000910400000ee32000011a2100000a00000002133000001f706000004721000019100000035b4300000ee6500001a10000003ab7000002d603000037b50000034b03000041f6000000ef42000033b43000001b4000000d316000003714000009000000002a40000029703000001b64000013a60000032b5400002e705000000b62000031b43000007104000005704000033b6000000ee6200000ef4100002ea61000037b40000030704000030b54000004b7000000b10100000e502000021730000007f1200002eb2100004370500000d703000005302000010a04000030760000042603000028b6000000310000000600000003b61600000ab20000007f0400002ae05000041f30000007e1300000d606000010a0600000fa6000002fb43000029603000016b7000002fa60000006a5000000462300002eb4300000e10500000f603000021305000005000000015704000007100000000a50000007e1500003aa60000019a70000006b3000000910200002db4100000a60300002cb43000001b7000002fb6000003661600002af6200002fa40000007f4300002eb7000002460600001fb21000017a70000004723000028b2000001ab70000030b3000000740200000ef61000004724000030b60000007102000021b05000028b40000002b4000000ab5000004031300000f605000040b7000003ba03000007f1400000a60400002ab43000019b6000000d637000041500000007f5200000332100001c62100003f314000022b50000035321000007e05000000b6000000400000000fa21000043b3000002a504000014a7000000a72000000b105000007e32000003000000019b72000007e1600002ae14000032203000018626000022b70000007f42000002000000027b0400003ba0700002da21000006230000029b5400002fb40000039603000029b7000003aa40000007e12000004a70000017604000002b21000007f4500002fa50000010203000004100000011a7000003da3000002eb60000018704000007502000007a0400002022100002e70300000d70400002a405000000b3000002af4300001560500001636000000910600001470500002a100000013100000028b4300000d70700002060400003da62000001000000027b5000001020700000000000000ee03000017100000029705
  | 8 => 0xe34000000f60000000b21000000502000000e52000000404000000f21000000f50000000f53000000506000000f52000000104000000e51000000e63000000e50000000402000000f30000000f54000000405000000e54000000503000000e30000000f51000000403000000102000000b53000000e53000000505000000e32000000e02000000103000000f61000000000000000e62000000e64000000f32000000e60000000401000000101000000f63000000f41000000e21000000f04000000e65000000f31000000e61000000f34000000501000000e01000000105000000f01000000f64000000f02000000604000000f65000000400000000100000000504000000106000000f62000000b60000000f42000000406000000e04000000e42000000e41000000500000000e31
  | _ => 0
def Z_I (s : ℕ) := bar 113 (Sgen 113 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 3 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 3 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 18 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 18 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 75 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 75 0 = true := h_4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 114 150 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 264 0 = true := (@span_join (Z_I 5) 150 0 114 h_5_0 h_5_150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_0 : span (Z_I 6) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_150 : span (Z_I 6) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_300 : span (Z_I 6) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_450 : span (Z_I 6) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_600 : span (Z_I 6) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_750 : span (Z_I 6) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_900 : span (Z_I 6) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1050 : span (Z_I 6) 98 1050 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1148 0 = true := (@span_join (Z_I 6) 1050 0 98 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_0 : span (Z_I 7) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_150 : span (Z_I 7) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_300 : span (Z_I 7) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_450 : span (Z_I 7) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_600 : span (Z_I 7) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_750 : span (Z_I 7) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_900 : span (Z_I 7) 99 900 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 999 0 = true := (@span_join (Z_I 7) 900 0 99 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 68 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 68 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835716870010042750009700515840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 113 9 (fun x : Fin 7 → Bool => (340282305835716870010042750009700515840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (27 : ℕ).testBit i.val), by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

end Leaf927

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835716870010042750009700515840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [13, 14], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [15, 11]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835716870010042750009700515840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107896__k10

theorem PEqualNP.Outside.V_meta_107896__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835716870010042750009700515840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835716870010042750009700515840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107896__k10.upper, PEqualNP.Outside.V_meta_107896__k10.lower⟩
