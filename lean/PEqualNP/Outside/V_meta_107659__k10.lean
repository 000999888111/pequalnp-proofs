import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107659__k10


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

def rows_I : List ℕ := [18, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 65, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 96, 96, 96, 96, 112, 112, 112, 112, 82, 83, 52, 53, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 56, 53, 57, 113, 54, 58, 114, 55, 59, 115, 97, 82, 98, 83, 99, 100, 101, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 88, 83, 89, 113, 86, 92, 116, 87, 93, 117, 97, 98, 100, 104, 113, 114, 116, 120]
def xs_I : List ℕ := [0x11e3999999678e6666665ccccca00e3999999678e6666665ccccca, 0x2224be1e1e7bf07878786f0f0f300001e1e1e7bf07878786f0f0f3, 0x44fc1fe01f8092ff807f8ff00fc00fc1fe01f80007f807f8ff00fc, 0x88495fffe001257fff800ffff0000001fffe000007fff800ffff00, 0xf0ffeaaaaa2bffaaaaaa8fffffff0ffe0000003ff8000000ffffff, 0xff92155555d7fffffffff55555cff0000000003fffffffff000000, 0xfffffffffffe485555557aaaaa3fffffffffffc000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x2
  | 3 => 0x16
  | 4 => 0xab
  | 5 => 0x4d0
  | 6 => 0xab0
  | 7 => 0x5ab
  | 8 => 0x49
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xe7ba1bea412d4307
  | 3 => 0xfaf64b84f3051e75f08ce80fe8ce28d5e4af4c1ae22730d5dfdefe15df1a7b08c56ced7fbb289a9bb975eba6ae84b054ae04f1c9a55fdbfc6bf9c66767f96e8064a4752b625b7d8513c7b6711139cf8209a6127708061c3c
  | 4 => 0xfca2a537fc672775f8abc92ef86a1a51f7887a44f36dfbeef24979bbf0e8403befc7b1c4edc31490ec3c7febeb4b2d9fea933bdcea70ce50e8f1dab3e67393e1e53b51abe25b99c6e16f6826dfbeda08db383ddcdb2a155cd8ee5808d8517bf4d834e662d59f8b4ed4f2e868d4e4091ed41581fdd2b4ce07ce54f587ce126968cc6476f3cbc74396c9b9508bc947bdb4c940b95ec8f494b3c6f20fa4c56c1a69c3776cb2bff844f5bb90b1b2ba94b56eb9ae2e5eb9412666b740b4bfb5e63c98b59c39bbb52f4459b4d78b10b1dfa629b0d002ebafcee28faf7efb7baf53b1e2ade3c734ad0b7e33ac540fa1ab7d3532a9d8e046a73b78b3a72d5d7aa5e30639a5924805a2fb5977a266b505a0e3b72aa05f54ae9f020db49e549be89e3321789e13aec69bed21ad98c55901980b1ab5979695f19070fe428d929c578c5bec118b289d61894deaa4887a726087791f238342a86381509f38809655b4800c800b7f44401d7e9cffc1793dd04f752f509474cc928c74994f14740f53b8735f27c97316fca77234f5b5716dbf756a72fd1b6a5620926a21349b687c02e5678eceaf61ddc8a75ba123865b9fba3d5b1c76175677bbd7554c99ab5517d7e9519902924d637abc4bbd38ce4b3d0f9449440f8348f235bf4897b7fb45fd5f6e4315f5ca42d2047c429bf55f41a92ad5417677103f2f2d003ba4915f3b79ed1d3a64f0943a1956ef39fe6aba38938b1138838b1a380b08123804e8ee37fd3c6637a2e731379619d73791052b3456175b32435aad31f814bd2b33376528ce660126b1d74f25fa9d122425587e222f408521f4152f2177f30d1f8a647a1ca518261c9670ec1bcc71f71b32a04315e0803912a5ef55120666c410b5af101062cd740d3d4c280bb19ad00a98affd0a68c9f609ab745b0871a06507c68141079d5f5e07468f9700a46b8500346796002800d6
  | 5 => 0xffe6038dff7b3e4dff636261ff2f037afefb9306fedd9d31fed4f08bfe8815affe56cb36fdfa5059fdeadf06fdd4ccb8fd8bc909fd783952fcf11977fcd4c797fcb623d1fc8b4ab5fc39d1f6fbc3720ffbc3569afbab390ffae5a9effae36d75fad35d50facd1d16fa7257b0fa5f450ffa27923dfa202f28fa1e1945fa092c02f99e607df99912a2f98a02c0f93450e5f88b0d02f84bda49f831b78af8131a71f7de673ff7d8ba85f79f1109f79bff0cf769e808f75f76f8f75bba5df6e8ebadf6cffd3af5e47306f5cde4a4f5b94da4f5b391f1f5a89d80f5930fbdf57e4aa7f558a484f5413ecdf53f1789f52b5bf3f5135614f4a17a34f48946b9f4857632f45c1f7ef423d07df318f958f309653cf2da529ef28fcf15f271ece7f2639259f2485305f230eb28f228c706f2224353f21815d1f12562acf1001119f0b200daf085b87defffcd5befe75e09efd4fd62ef739ec1ef68b155ef4b739eef48443cef41ad06ef221d4fef06d5b1eee2724ceee19796eed0cd5fececf6d5eca08c4eec86b489ec6c1310ec578ab0ec4689feec3dcb25ec1ca4f1eb9ce0fceb87bd1feb49a1e5eb494b74eb381937eb321ce1eb303898eb12f4c4eaff481beaf5cf23ea39a284e9b85146e994f6fee941d4dde92314cce9078ddee895caa3e85c6e3be85bb6d9e855475fe82b8e69e798e50fe77caab7e778ecc9e724a951e6a2e925e6892901e680e4ade67343dae65189dde64fd0eae613d3fde5fab7a5e5f8dff4e5beabd5e59eaa17e53e584be534df53e50069dde500177ce4f1057ee473dd8ee4303798e3a2e271e3879b5ee37f48c4e3548800e343b604e32c5ce9e2cc0f61e283cb81e27f1488e1d43afbe188a270e14ef432e0e72271e0e192bfe08300aee06d9fa3e042fb9be01ca739e00fb28cdffc3381df92bb81df841a59df456af4df10f405de6eb82ede4d6846de255e69de2361d3de188ca4dcd55b7edc98716fdc50b5eadbfb1472dbeaa336dbb1a5ccdba14b34db936478db4c2df5db44c247db05e7c1db007cf3da85e95bda2fb3b9da0e1facd9c7a602d9ac2b79d959c80cd939dde9d8de1ae9d8b703a5d8a3dae7d87a30c8d83f5c3bd778f3cbd776031dd7664714d76041c4d6bf5604d6449110d637cd6ed5e2ff05d5b79db3d5b4636dd54c2676d5079a93d4436038d41581fdd406287dd300b6a5d2bcd722d24739cbd2419b2dd23d13c9d204e094d1cb66a7d1b4a2c0d1ae91fdd1a36843d164e4bbd14e0af4d0fa6474d0e28432d0a7df61d09fe18ad01080bed00bed82d005ad48cfd75028cf6c017fcf67ffb7cf520fb9cf50ba58ced914a8ceab3a83ce404fb1ce26da04cdc39d34cd78056acd5c1807cd571479cd4c0d83ccfa6f49cccaaaa0ccbb469bcca1b836cc31f164cc2868edcbed93bbcba084aacb2aa263caea3968cad0003ccace1053ca79106cca3c86b6ca318d38ca2726ddca0ed83cc9cb7732c9c1d6ebc9bdd51fc9938073c94ad764c90bc1bec8eb3546c8dc94e5c8cec37ac8bc731fc87b48bdc813a8ebc7a46e4ec79ebe61c73aecd3c7288e7bc71bae8fc6ef6091c657a19fc64bf1abc6130ef1c608ffd3c5db5c1dc5b84123c57b661ec544786fc4e7aad5c4a25174c4a14187c488bd89c3ffff03c3f2bc0cc3e31063c3d0f531c32a1d77c29c022cc2950412c28fd91dc1e80014c1d384a2c1a1fc65c19aa750c13d829ac0f6e9bdc0b0f936c015018ec002f6ccbff7c0a1bfe0fd7ebfdd78abbfc2ac9dbf4d15c6bf3e34b1bf369d7fbf0a4f5ebf040f24bf027b2bbeb43095bdf2eac9bdefc288bdeb9420bdc1d706bd616478bd3b37aebce76c22bccc3cb5bcc1ff10bc85422ebbf02fb8bbe6bdd2bbdac467bbdab06cbb6ac64abb627b3abafbfcf7baeeb4b7bae91515bae26312ba75da85ba56ba2db9d4598fb9ae2f8bb9adaa0ab8dfc1e7b8c038c7b82e88c7b815e79eb7a61bf4b78a1f6fb7615d26b6e060cbb6bf3b8eb6403bb8b616ab29b5995435b57873c3b544107eb52bbb6fb4e8604cb447619ab41b459bb3eeb838b3d486b4b3a74860b39fa363b2fd559ab2e34cc8b2cd7b5fb2c5ccb7b22818f9b219b871b1e5dca2b1e56b99b1d9282db1cfaf35b1c1406db1bee899b1b498c8b19bb31bb180ca17b16c96aeb1409006b121dab5b0fe8fedb0fca1aab0a61b6cb09cacddaff74279afb490c1af6bed37aed84d30aeb58774ae6ae27cae5fdf6cada878a8ad75022dad3f0e39ad19ff04acef30eaacc57a8bacbe2c92ac540fa1abf17d02ab823bb6ab74316bab6f7df6ab62c854ab2991ffaadc87ebaad45a05aace972daabbef67aaa40002aa49b132aa23c21aa9ff3d52a9db8e5da9c96702a9c8b4d7a9438759a941e787a9011ce0a8fdb033a87a0519a83bca76a81ffb00a8182393a7c6fe2aa7aad14ca78d2d1ba7246b76a7210275a71c1e6fa7103c71a70f540ba70399a7a5e30639a5bd44c0a577bbc3a5107514a50d0008a5020c7da4eedd33a41e34b7a40cf024a3fe0305a3bc1314a3982795a37f107ca371b938a36274eaa323333ba2df9685a2ca63c2a2a5aa3ca22896eba2033ad2a1fa06c2a1c9ca01a1972ea9a1742fe6a1737ba3a1664b8fa132ed73a11cd68ba10e48bca0ec57a7a07420d3a05a786da0581ad8a02a1280a00a5956a005eb319fe022489f7d1aba9f4da2cd9f2e406b9ec94dd39eb278ab9eade3df9eab4e419e9c877b9e8e253d9e3550489e13aec69e0768169e021f909df489b59dc9a7bb9da1bef89ce960169ccd1a4f9ca020f69bed21ad9bdd8a259b8de36d9b6b79399b1f06689b1aad6c9a9ac1329a732aa99a3d36279a13fe3d9a0f8e779a04727b99f90b3b99573e579927bf0b990a25889883490e97bed2529779ed4e9758360d9734b2b996b95bf2967ae9cc965f11ee9647e9a0963c062e959b63f095786e309567a5119565096b952a9f9a94f771d594e56dd594e0e89194a98720946567b7943ad5569398b6d893819408932b7afb92d98e4a92648ddd92461ff79227c4f891e66eaa9196cc0a9191a7f0911adb6691019cae90d3bb1590c8bb4f90a7cc18909756a8904001fe902393aa8fd9f2888fa08ee38f9368f38f4cf1b58ebcbd2a8eb49f768e6927518e51f0398e1b8af48e0e53838e0bc7f08e0220938da3e8b08d4e89978d449cc48d435f758cdd87248ca238a18c4cebac8c001e498be96e738bbd37848b67e4728ae7a8728ad9cfab8ad4d8ff8ac3cde08ab9aaf18a9f74758a70c6bb8a5cfd698a3b5efd8a1c720f89fbf8ae89e013e189846608897ff1cc89245a3a88c4974c88740cda880b612688073f0a878695f2873a97b187232962865e92a6864f16bd864c37f68621909e85d3c20785c97e308494ef468410dd62837faab4837900758372c07d83265e69830d62aa82ef0f4d824df4bb824d1a9c8229dcd78206819581f6bcc481f3616881d62dfe81d1c7db81a1983e818b2a22808d23cf8036dda3802cb95e7fde4fdd7fd80fa37fd3a43a7f7199717f4bc32c7f2498207eb2bde87eb144477e5bf6da7e3293227da92fe17d95ff8f7d6b9f487cfca9bd7cdfe2be7cbdf0c27ca88bcc7c63d2ef7c5f989e7c5b01fd7c1246257c045f017bfd38247b6c81717b3a3d277b2ac4977a94f14e7a785ff87a71432b7a26424679fde5c97994394679376ac9789bc260787e53a8780d5cbc77e626ef7777c5c876a0468776851981764f0a86764eedd4760b52d775ba943e7544ba947473a3e2741ecaa273fcb08173589319733c9f2d733a1e24730f3f3e730237ed72dc251972a629fb72910c847241fa13723910fb720aab7d71dd51c071db143371b8b58b71a75112713f110570f51ea070df1f63709d908a702fd5927011c73d6ff9e2e96ff48e706fb424706edbc4b76e26d76c6e1105c96dfcea9e6d6c774b6d4e7e8e6d2aad3d6cfe522d6c9655cd6c0560c06b659aa16b05a0cf6af95d356af5b0c86adce5736ab3648569f63dce69b1d487698c072f69618a966924c5d568cfe02c68cfdaad68ce094d68bfc1a668983fb568601ba1680f98b167dc007e679599c6674dc722674c89d36743e853672fd90c66d1107d6690a268656cf1d06547db8764d91f1564c5a5cc64a109976479f119646627c7645caecf6420593063c109ce63acc09e6385e4966379aabb631a98b263044ba962ee0b0c62d5e65f62275beb622616e0620099c961eae1d361d8558e61cac3d661b8aeab618f383860f8e96560d4640a608e1c9c6054cb575fe612f65fdffe805fce6e855f79c6a85f5310da5f3c59e35f0f68965ef257065ec1c8605e5aae1a5e2948a35dc11cd95d9bb8915d5923df5cbbbf275c8e9b435c6d5a665c531a905c1bb78b5c0e5ea05bcaad275b518e7d5af7ecbd5a99f7a65a6e4b985a44925f5a2620365a10557f59f0805959a13ac7598ff399594d0d955943cdf7591cbdfe58ef757e58ba398158afb01458ab11df5872d51457fc7ff15765fc0757625a0e5705d41b560f548555f7466655eb4c6b55c341295593ec61551804a554d3b49954b6baa153fe9d2a53d780f153b866f6539f4c1753902bf6536f3e4053135c1f52e3d0b752cfa70b52607a1451f1732e51d59d2d51c6e0cd51b212195192a30d512d8617512745dd50ea27ff50cb1efe50b58fcd50b05b5050a970e54ee535c94ed72c674ebd6ebb4e3e15d04e2840e54e1300124de2aff44d9b140e4d924a6f4d5e95b94d3694474d235d324d1eb7214d125acb4cd8d4654ccc72884cb21a3a4c4f3a554c469c554c0af9bf4bd8d6b94bd871d74bcff4a44bbcd2504bb25d8f4b9751a74b8e2c0a4b8a23284b1b7e574afb18924af503934ae36f804a78f49b4a3e9d1b4a32d41b49e3aae54995b1304951eca149407cf848e3a8ea488e3c30488b30684877b4dc4851257f484e03b1484ac2034846d8fe47c99cb647509d7d46ea9c6c46788002463a730d463645d4462c95e745fb311f45c716ad45c2da1c45462168453f127d451f1ed344f59f1d44dc62f844ccd18644c084aa444703bd43f5350843e1b62a43db223443b9926443707593430a93a342fddd5642d9050b42b3469842a7ed1b429abe1a426d1454421e8d9741fd161941cbb601415870ba40fe0d4b40fb541e40f1fe2740495945402b60f53fdbca963fa7c58a3f9978003f83c9343f7242413f2188193efd998f3edfa1493ed9ec003e40ae103d8daee13d4eeda23d1b28273cd757dc3cce29f83c93d59c3c83a5f53c64521f3c487d5e3c3b409a3c1d18fd3bf40c313bebf7353bcae7213bc4a9d83ae65a233ad738953a8c666c3a09cb1839f6f68d39a6eb64399f346739525427393cdbcc38938b113872354c3852250b3807916337f3ab133796c0ca37597df936d8882136c7fe923699546d3658c99f35f6e08035e70b0a358cede63570189a3568cf16355cc7df351ea32834fab13f34ed3eb034c8e0f5347bf647345214f033e33fbd33c4948633c3095a33b9ed6633a5562d33991df73394fa81335e5c61333f258833085a0432fba4c132f9ad0b32c753cb329df94a3220a0b831c91f1f319611dd318c98e53163ce123110413430b3beec2fd568b82f671faa2f6555952ec21d1a2e9b9b4d2e086f402dfe83952df45fbc2d74ba782d67ba1e2d22225b2cf387b92cc69ae92c9c0f5c2c92b2792c5411e82c53e2b32c449f0b2bcc8bd42bc97b112b38c37f2b16629d2b10e2e42af882c22af0d2532aede5762ac93bed2ab8dc502a83badf2a6292562a52ca442a1ed16b2a1a18102a15993f29ebd78b29bf41cf296eb0292963ca0429629d562948c74628a9ec2528a7ce722886d8182864f9222785dbc527631d822758368526e5115b26a74182269b1aa3265a14c425f6bda825e269d725e20117254b1fe124d09bd5241d0504240c3cb023c6499a23c4c7f023c4987a23615739235b16ff2324d36722e5802a22d49a4822b3b93921f80ee721bd754721b3aa7621a68446217f1ab0217a1ec321650500214b7521211906eb20dcb3c8207a38ca201e67e4200b5748200a76671fe3f5ab1f79081c1f44ba221edb72b81eccba3e1ec3b77f1e2a61bf1e259a5a1def6c5f1dd9265f1d89b5b11d57afef1d1740a21c9ef7531c6553ad1c2205401bc222451b528b261b4d28501aec2ec61ab41e7e19f914dc19bd296c19ad490019a57b4318f0ab2518c9de5818bf0b48186a4a321864ba8618090b3217f6ab3e17e464b617dc55db17a6304e17465d5216a089a616845f5416620221165eeb7016509eb916369d7d160231b715cfa25e15cdd43615c0a5f215a8bd7a15914f54158b617f1506d1e314e062f314d62a0414d3024f14c0f59e14ab8170144d13901422868b13f5709413b6e86d137751e6135bdfeb13561bc413558711134feabb130ad13d12db45d5126ebb65126272bd1242c618120666c411e3b93e11a9873711248767111f2f1110a7d06e101bb2b4101003a40ee6840c0ebcbb4c0eaa76510da7143f0d4204e10d29c3460c88178d0c46af730bf3bf180bd65e680bb39aa50b5b5ff40b529e3e0b4c9f0f0b350f760b2c5fac0afa0ee50aec78b10ab2b2d50aa18a610a8b237f0a819b530a4f8dae09f11a9409ef80c909e4e7fb0907e35d08f776b808f2e50308ef1daf08db1e0808788a950873b58b0859c6f20845fda008366779081c33d2080e9c3707f05e7307d6045707b7ce120792eb700703cde706fcb21706e7be2e06ba31e806980771068c99af06837a6d0622709c05f3254905c399e10534ff59053275f704fb918304f740d104dc05fe04d81db60491db43045bf4a203edc84603b0036803af2de80390247a0382a8b4032b979c0318555902d5f03102aabbb601dedd62012f3d580117a72201032c4200e2841f0022e943001d8c75001a4beb
  | 6 => 0xffdeaa50ff9bcfc1ff9b0b18ff6571cbff61b378ff4d63acff4227f3fefc661efef5d325feea09a7fec00e8cfe8651e5fe65b6befe53ea3bfe4e92f1fe37217afe35c1fcfe2cec21fe1c8059fe172d45fda6d246fd8c0c6efd6c1f21fcfff252fcd52ebbfcd494e5fcce51bafc99a2f2fc697965fc4e81e6fc39edfdfbee12c7fbe34158fbe2f08ffbdf090ffb9d00a7fb8f5550fb525739fb42a065fb2bba73fb082f5ffaca8f38fabdcd4cfaaf8877faaaf54cfaa344ddfa894505fa77f0cbfa64f39efa507422fa3fc5c0fa27923dfa213c44fa12ec67fa0bad13fa067896fa01a969f9bdb643f99b4717f97a3dd3f94e0bc2f92915d8f90b723ef8f5f30bf8e590c7f8cf393cf8b925a4f869a94ef864298ff84ef94cf83b530ff82cacdaf8138c01f7e33495f7db8933f7975c55f7922c79f78ba0aff784519df7839596f77e5e2bf76bfb63f75a2dc9f738cd3af7209fc4f6fd7333f6e23488f6da4199f6a29cf2f696f303f68a4a3bf669c887f65f2a0ff64bad22f648598ff63a8a10f5d36495f5a5579bf5795282f572e92bf56f8ad8f5625b04f5611705f55cf4e2f558a484f54de787f54d7095f4bf357ef49eecadf48e99bef4568807f4501725f44b20d9f4398cc6f424875ef423d07df3ff349cf3e645a1f3c45195f38f5bcbf38d8030f37ede53f36622f8f33f9735f2ebce76f2a9b82af29d2a36f297f2b4f293236ef28c65def26c672ef2666684f254d07ff23d932bf239c630f22624e2f2218d30f1f4fc1cf1df3fbcf1db9c89f1d3d90df1c759f7f1adf8d3f1aa8171f1a0df49f19b7c8bf1408615f1407717f088e247f065f9d3f0582786f057dd68f020ab56f01ce14ceffafa76efe46ca1efe3d58fefd6ff78efaef861ef8fcf1cef89e628ef82b32def7b7eeeef7796cdef7130ceef4e16e6ef3cbe7feeee6f3deee4103eeedd3eebeecd4eeaeec1d8aeeeb98598eeb9503eee69934eee6275d3ee601554ee5d8feaee578c57ee4089cfee26a6afee160419edfc5542edc176ddedaa13f2ed524c17ed030b87ecf8c203ece5bc15ecdd163becd900e2ec7ad5c8ec64338aec616badec60b0e9ec574c3fec341b6cec2fa1c5ec1c7101ec17420eec0c0c7cec0963deebfc55f8ebf0db60ebe79e44ebc8f51febc59f33ebb01561eb7494cfeb68f4c1eb4c7d9beb43caa4eb40a0b9eb374d58eb347427eb33d86eeb2beaa9eb2a8277eb1dcbd1eaff9adaead397e0eacb9b77eacb88a1eaae8e00ea183340ea08f3d0e9ebeb69e9e165cde9d9df1be9d76637e9cec160e9b2705be99473bce966322ae921a865e90dd464e8d9e67ae8a1c42de89ed96be882ce4ae8642129e861c879e85b3034e85997bce854f987e84982e6e8300946e81cbcbce8057886e7df1de9e7cf89e9e7c295dae7bbf59de796cb56e781bb5fe76f761ae731d884e70c41b6e6efc3e7e6ed552be6e459bce6d59812e6c83918e68e35b3e680e4ade65f04d3e62c9081e62956e3e624473ee60447aee5e9f2e2e5e91007e5d9c33be5d8e246e5ca6d19e5c7885ce5c1c7bfe5a917aee5a21879e53e584be53dd409e5358a2ce52a7d11e52632eae51bf7e9e4db3588e4275f91e426757ae3f15ee3e3c7a380e3c5f77de3b83da4e3afa4b6e3695af7e3624e9ee35cbc25e35154d3e34933bfe333f9dce3233180e31925e8e2fd9678e2fd08aae2cc0f61e2c02ecae2bd43c7e2b2fd81e292f912e28db85fe274594de2713e70e260c900e24015b3e1fd056ee1f367ece1e2f283e1b16665e1adaaaee1a84251e170c875e16e0489e15bf9c1e15563d0e134766ce1235632e0e50ec5e0b5f2e4e09519f6e08a503ce066677fe05f01eee05a42f8e03d4c36e0396318e035dc9ee02ea567e01f8f5ae01787afdfef71b3dfede251dfeb6bd7dfd07531dfc628bbdfc57bdadfb6851cdf69dd93df6382d9df578ddcdf5257b6df463575df3d396edf31042cdf17fbefdee2ce7ddeca4c65dea6f0d0de7ddbcade52612bde4dc43bde142971de10ac2ade03e0ceddfabdbeddf271b6ddf2021fddec5527dde6b0ecddd590e1dda83236dd987d7ddd7541badd729c5ddd5986c9dd33523fdd087d61dcfc39e3dce07befdcd55b7edcd2eb5edcd12ca3dccd44dadccb0ee7dcbb64d7dc5c01e2dc5be9b9dc354290dc342010dc25cb17dc1c05a7dc0d7be5dbfe7e38dbf921fddbf06d9adbd716a0dbc9df2fdba6a5e1db9e233ddb9cfe73db8fd2f1db76bdfedb327d48db279322db1f3c65db1ab3e6db13963adaea31afdac6c834dac565ffdabea49fda9eeb3bda8e1300da62557bda5dc44dda54ff68da4987dfda3a63a5da327c22d9f7b1afd9e656f5d9a4fa1fd9947e2dd98afd3cd9889d94d922b4a3d91f9ac5d9145b2ad8de1ae9d8aca796d8ac7b4ad8a2f635d88d9092d878be7dd86cc133d8188915d81572f1d7fb0d27d7ef331ad7a7cce3d7944179d7675e96d7664714d74a53c9d747fb75d727630ad7233613d6fc2eb5d6f92cb3d69c24c0d67b3a99d6729004d6660a56d64dfb3bd6213efbd6179675d5fa459fd5f6ce6fd5e02d7cd5d4e326d5b4636dd5b28ea4d5ae8b09d5a9fff9d5a416f0d59806f2d54debccd54c2676d5466e4bd537b0ced522a91ad4e771e3d4d3b996d4a7a119d4a520e5d48ee0c5d4773008d4299a26d42924fcd41f5933d41058ced3f57273d3d9d825d39e46f0d38509dcd36bb685d357c74ad33928b7d323f853d2eebb25d2e23749d2c0e76dd2b141d9d28ff979d25d2e40d24b72e4d1dde5d1d1cbbbd5d1bb1668d1979506d164e4bbd164a9ecd152f48bd13ab537d0fe674fd0b74c6dd090e021d05e1ba8d04c122dd0395ac2d0384992d022ac87d015f154d01022aacffc057acff7fe31cff590d3cfb454c0cfb0415acfb0320acfa614e1cf8657b4cf85b23ecf72a239cf5d63cacf51ad32cf495a98cf3cbc90cf39e362cf2db0dccf2beacfcf248eb6ceed05d3cea5e533ce920feace70c8e0ce6f794fce647be3ce61a60ace57fae4ce1c9c4fce14a30ecdfbea46cddc9b35cdcbc1e4cd4847facd3d5374cd1c66e0cce23e73ccce43dbccb40eedcca1d6cccc91c35dcc860349cc7af0adcc795620cc552c8ccc46bd89cc3dbd44cc371525cc31f164cc2ab78ecc1ac4bacbed7602cbdbc9ddcb8095fecb4e5f2bcb24b1f8caff864ccafdc6fdcafd6fd2caf78275cadb05d9cad0b754cabbf684caa28606caa264fbca6f2431ca4cab73ca452945ca44068eca343900ca188928c9f7ac30c9e7d275c9d6cf14c9cb7795c9b822bfc9b279fcc9af9947c998f97ac977c421c9664755c960b757c955991fc9521b78c950d30cc94ad764c9413820c9332b43c8fc3bcfc8ef1a1cc8eedfd8c8e6c374c8cf2562c89b04b3c87b48bdc872bdacc862e60fc850232bc839054ac7fe2774c7ecea2dc791d7c9c738e69cc72218d0c7183b3ac6f2efebc6be2998c69d1dc1c6826fc9c67a683fc670ea4ec66d5de8c657a19fc64f5186c645826ec61fd940c5efedf3c5e1c1ccc5dc3081c5d47befc5a9d7cac5a0b996c596e595c5880a35c5337cf9c4e50457c4dcc23ec4a59771c4a498e7c464c8a5c4522d1cc44db31ec4425a57c428914bc3f126a9c3de9ad5c3d20a68c3a6c418c3a4868bc38a1a0fc3893640c38227e3c370c36ac32ad2c3c3221b7dc30cec88c2f4beb5c2f4772ec29ca8ccc28e68edc28bf8a8c26702e2c20ea2e4c1decc64c1d81881c1ca8860c1596a12c1294599c0f5a9d0c0d860abc0c6cd07c09c7a98c095497dc06e19edc06b464dc04906dec0456dd3c0382b0cc024e05bc01588b7c01347c0c00d720cbffbbcf0bfd646f5bfd61f6ebfc9d3a4bf517efdbf4a6c57bf419005bf35e9a3bf140712bf110752bf06cfa1bedb74eabecd03eebec7c485bec06092be4582f5be3737c4be1712e4be151282be13f577be04088ebde5c3debdced318bd9ab4bfbd922c18bd63943fbd6007e6bd4fb82dbd4b8c32bd3fa7afbd26d431bcfb260cbce0bd5dbcc5c6d8bc830ea8bc7cd6ddbc7a68cebc79b8b1bc69f35ebc697235bc514b9cbc1f8ad2bc1ae127bc00c94abbfdf990bb9475c5bb7362b9bb557987bb530900bb192696bae2ab27bacec241bac0e2fabaa5fff8ba97cd1eba79a0fcba4f1b92ba25039dba02bf45b9e2d50fb9ddb0c0b9d90b09b9d7b61eb9a6e3fbb995bf33b92aa744b921264db90542cfb90033b2b8f238ccb86c1072b8639d1db851f5a6b851b61ab849d8c3b82e88c7b812d892b80ee0cab8072012b7d2fe51b77bc6bbb7366428b72aae63b6e3000db6c45dd2b6c1fa4eb6a61113b69fdc8fb69d7d3bb67fe08cb6612f67b62c83fbb62bab97b6253005b603fc6cb6024379b5f395d4b5d40adfb5a9e3d3b5a0a550b58ae363b5889a19b57632f6b5201e95b51ff2ddb4e14840b4adb56cb4a6a6b9b49661cbb48f98bdb4897eaab47a837db4502c2bb43a2377b43838cab42860ffb41b459bb40e51f6b3ef7a09b3d7b899b3ca2d43b38f4bedb37f8201b372055cb35c1d66b3491cbcb34067adb33be54bb328ce09b2be737ab27e81f0b27df340b278221db23a975eb22818f9b221b373b2183a7bb21372f6b2084bf7b1cfca69b1cea7dbb1b12cc0b1afe438b19c1ae6b18c84bfb1725118b16ec594b168e5edb1487cf9b142972cb117003bb0fc4983b0dc3b05b0d5834db0c1ca28b0ac84d5b0572599b04f5286b04be84bb035733db0242072b0186c03b0101a2cb00d8a93afb53ef0afaf79f7afae1ae4afa66d7faf8a8f31af891928af7b41a2af7740deaf747439af41a7f0af395330af368ce8af3415d3af148a4eaf06cbd2ae7cc9d1ae324f5aae2e3afcae264c96ae1a4521ae0da7c6ae0b6184adfdea92adcb65caadbd25ebadae74d0ada28826ad75022dad704440ad537de5ad339d59ad334ffdace6f92bace09335acaa2e3bac93bee2ac6e729fac45bfb2ac2be8ecabf987e8abb9f2b1abb026b5aba20f90ab6d81e6ab5ecb54ab4d8254ab35b98eab2c42bdab12ee46aaff2b26aaf70ff8aaf25416aabb525daa855a9eaa75e840aa052fd8a9e6af8aa9d4b2bea9996c58a97bcc97a973a9bba969221ca94f62eba93c20d8a921bd52a914ddeca91480dca8f50038a8e3fb3da8b99bb0a89a92cda899394ba7fe958ea7ead3b6a7e3d81ba7c4a3c1a7bc6019a78f1d8ea78228c6a75017f6a730b5e7a705251ea7045088a70399a7a6fc1bb4a6f17ad4a6f04670a6ab012aa69f9a4fa696badfa6772286a6704159a668e693a65e6f2ba62ae4e2a61b8637a60be9c9a5f2d874a5d0827fa5b9207ea5a308aba56d0260a566fc72a5599e4ea54b9356a545e88fa53cfe73a5349624a5061d4aa4991963a4329a42a3dff972a3d4a1f3a3d2fa9aa3d196f7a3c72e1da3b8c3a5a3b5625aa3a80981a39f583ca3905325a361d0cda34d3340a34a627ea337a692a3028a3fa2f9d263a2ca63c2a29c1d31a28ec18ba2890e39a282076ea2596b61a2499740a2345578a22920a8a1e12a4da1e0165ba1ba28d6a1a2c173a19559b2a165abaaa15e5be7a12a28dba0f52e54a0ed06ada0d528d2a0c00553a0b6d238a09bf6dea098a48fa091aa32a07420d3a051890fa03f08f8a038167ea01a21b69fdc726a9fbfff1a9fb6cefc9fa6e3d09f6c302c9f5081189f3daa939f2e406b9f1cb44b9ef8ea419ef62d209ee977ec9ee829799eaec1cf9e927dbe9e7f87889e6b9d1a9e53d7ba9e21256d9e1bf8a49df381db9ded30789ddf64049dd2acfc9dc9a7bb9dafee769dadb0e99d8b52419d89a03c9d81d9499d79edc89d6b2f7a9d5212c39d443a2d9d4290939d0aa1da9cfe5f3c9cf3af019c78fa679c702d409c5e16bf9c535ed79c46b8af9c3d5a289c31ff359c2b06819c27d5419c1f2f159c067dc79bfc46739bcee7599bce8bbe9bb0dfa89b9da6c09b9be1ad9b818d579b7aa5499b78609e9b4bd13c9b326af59b1f06689b14d4679b0d0c219add490c9adcd7e29ac09a679a9488d89a8272cb9a6c0d2b9a6906b69a4b72099a2b82fb99fdfec499c08a5d99b21c4999ab86cf9999875c996855ac996322179955eaa6993f140198f679db98ef2cbc98d0eee3989c4958986f066e9867afec985aabaf97eb2a4697eaa5de97e9cfc497d7fd7697cb189697c61b7a979b5676977ea83e9728a02097187b299714e8609704018496ef3cae96d7f52296a8bc0996a5d550969643de9686013b96801438965d2716962d621595f6a99995f185dd95ea0f5b95bbf1eb95bb726295b0301595ae5aa295ae0a9f95a4948c9561f0409561ecb6955ea3e59559075c954fafe89539e7eb95204cf09506598194d57e0294be9ce294a6dbbd947566ba94715f73944416ed943ad556942be9c9940be9a393f702a493e7ffef93e2356793c68871938414ca9372192d935fb6f993591590934d76e99321954b92fa9e2992eb144992e3fd2e92e35df192c77fa392a66b5d927643a2927183e3924b951c92424bac9225fe9f91f2341091ebe7ee91ab64aa91843287917cad259162a1b3915ae7c591500fe891478b69913f8e8691203cf9911909de9111155390c8c34b90c8573090b86e8890ac04cd90932c699088553f907ac69c9051d0f7904d5eef90449f4d90316449902ae1719023e99d902393aa90201526901faf07901574518fdf464c8fde902a8fdc030d8fc961258fc7741d8fc3a0bc8fafc5a08f9ff4458f8feb3a8f7f5d548f6d49bf8f5d93cf8f4a85098f48ca9a8f3bb2e38f36785a8f2835938f235fed8f14c9208eb6dfca8ead89d38e9373628e69332f8e6663908e61b6668e36bf098e1a88d88e04b2f28e0220938de68b558dc13ba68dbd7e898db08db58d9736218d94c6b38d7d06558d7449958d6f19628d646b3e8d5a9c0a8d3fb0448d2b01e68cd9b3918cd5660f8cb2bb418cb0c68b8c7eaf448c55d8c48c3b3b1b8c2e8a438c25f3988b2a58468ae86f968ad89a058aaca2078a7cebb78a5cfd698a34b7d68a2e6b468a1c3f5d8a0b6dfd8a092cbc89e7f19c89d1782d89befc4389b313af89af97dd8993b98f898cea3f898a40978976e4988972c484896a6f07890cd33f890679cf88f7c08688c1154888b81233889279d18881acee8874757d88740cda884b05948849ff3b88479f0088103b3287eba92387d5b57287d56f5087590d8b8754b917871ce9e48718739b8713cfb587085a9b87041e8f8700e41b86d580d286d3965686b04a55869a60c78692d35a8679895b865e9464864f16bd864ddf78863d81338622030c85d90da385c31d0f85b2fa6785aa75d485a6d33585a45576858959b185893ef08540c081853a4b938530e4ff84f7194884eb267a84c31f6384aa700f849ca639848f9de7846bf7238439d09a8419e9cb83dc06a683cdb82a83a296b6838cec4e837882138370a94b83571228833e021682fec96f82cdf38f82b34ce9821e146a820d20f0820bb3f981fd0d6c81cc2b00818741a7817e4fe4817d85ef817d2c7181757912814cd1e1813d4d708134c04e812ec7ed80f8fc7980f4b16e80edd2b380ecdee880e2f78d80c842b3808f033580834c0d8063c088805c5a74804e1643804afec3802fa02a80027f107fe5ec0c7fc2079d7fbdd2147fb5ead97fad1db27fa9b5087f9e682c7f9aae5b7f7582d07f62c8ac7f61dda97f5db9447f55de377f543e9a7f2d33717f212a997f16de4f7f0b7c307ef22be97eeb94b37eeb43757edcf2067ecc40dc7ec244667eb97e467eb15f577ea243c17e9f4e887e8c59f97e81b5477e7ab50c7e6e12ec7e6581b47e643cf77e5bf5ab7e3f7be97e3408657e1d07467e0e68927e0e11637db400757d997d837d96284e7d6b9f487d62526c7d54bb9d7d51405b7d4917f67d3464227d04e3ab7ce830ad7ccc4e5c7ccbfed47cc1f51a7cba44ab7c97ebe97c942eb47c7c04737c77583f7c5032a07c3e12207bfd38247bfb7c7c7bed27157bdb52127bb19b7c7b7acddd7b5d7ac77b294a317b0d98577b0cf2d97b0ac00b7afb4fe07aed10017adc048e7a86b0547a84a0807a6a6fe17a57473b7a5081bf7a4c6ac679fa7b0379f9661a79f5fed579ee374279e59cc879c2f1ad799dec637964e7257956ba0879376ac9792c2ef278f153d778ebbc8a78b38f6f78b1758b78adf2d1785b123b7824c6a07810d1d877d5761677b6740f77a6a466779c7c9377800eca777548717772d759776521e27760ffaa7753119d771f25d97719ba7f770a85db77071d4277038f8076e13c7f76ce90fe76ad31c4769a17ba76668d967662b90d76378e9b7620eda07620c7eb76176b1e761163e67606e5b37606bc77760570d175cc6b9775cb9a7e75bdbbaa759aec417568fa9575634752753b95537520cd317519745f74aef2827498e03a7480bfae74764df97455d5a3743fa0837413e77d73eb008373c1813f73966837733e970d7331830b731b3e7f7317f436730237ed72a8627772a493927275685e727431197260d4bd725ed8d1724c71e1723b8c69722fea4a7224e0c571f3d03c71ea7a4571db1433717218a9716a230371638a7f7148d1ea71481b987114a12c7106053670f8dbdf70df1f6370cdeed970aeffae709f6e3c70974a58708b7a6c7082bfbd707f8326707cb1c07042f4ff70269362700b2f6e700a8d676fe0cfbd6fba852d6fadbeea6f91b6216f4312496f368ef66f2e02066ebadbb26eae7a886ea16f756e9f66496e7a89d16e4efa0a6e41982b6e02876e6e0239206df12a4d6dcfb2cf6db9dc296da0401e6d97f8986d8b949d6d55b4016d4e7e8e6d4b73f56d3278f66d169aa86cec884f6cd0aa016ccd88676cc597a06cbb371c6cacbbed6c85491c6c7f432b6c75cd6e6c53885e6c503ffb6c321bf76c2e8a6d6c0f71fa6c01b8ea6be5ed6b6bd32ba56bce5e086b7defbf6b44f7726b4366476af0c49b6adce5736a939fe56a6ca4456a692cc66a4e16bc6a4d33c16a459b4d6a36290e6a33bc8a6a2c9ec26a013ade69da5e9c69c01d96698c072f69400ee16926324b69000d8168f98ab568f690dc68f64dc368d963b868d2960d68ce094d68af680268a9f49268a0b3976854526e684dc29468381e8068241875680ddd5068000fd567efb5b367d996ab67c6a8e76754d3d7674c89d36745dfd3670aa89c66f85f5a66f1637066eeed0b66df872866a98adb6685288d66850e67666bce8166693db1665f03226628e5e6661f8fef66181c5b660ae40165ee78bd65cbbc9b659de63465933ec3658ce6b265805ac565611ae965606817655e7190655dbc6a652c9e5d65192fcb64d4439564b2698464a4b82d6479f119646627c76448e3f86444d20264370ca164016d6163f06c7c63ed47e563cbf7d063994ae66372f98f634cdb00632a76da630fbea663044cd66303c75562de0aba62cfc653629fb91e62788d37627142c6624e09a2621656126203b370620099c961f6464c61ee4fc961dff09461d78b7961b8aeab61809a83616c04e961219df960f2032160c32e176098a81f608e30cd60887bde605a3ea760568cd56049c9376008ef465fe8dc765fe45ed75fb1e42b5fa487195f95128b5f7086975f47f6365f46344d5ef0a3125eef71805ecc49c15e7168855e4909405e34f0d25e2d4b7e5e1021cb5dff3dc55dcf96035dc11cd95db612295da62d2d5d95960a5d35232b5d228d3a5d05ffb45d00fc265cdd72685cb5eb095c9ea1fa5c5103cd5c4b9fe35c205bfb5bd2509a5bcdd8855bb92f9a5b83ee105b6b5b335b5e30ee5b3bf9ed5b3b88e45b37f24b5b31480b5b175db85b149cd25b029ac25adce5a85ad06f725ab31a745aab99305aa67c115aa490605a96ad515a8c5bbf5a7cb49f5a0505de59fc38b759c6fc7259c3cf0e59ab4147596ecac0596b0807595a97355942614358ff5dd058f4bf1158e77f2e58dc558358ce3e5558c11303589b97b3589569cf5893118e58867c925883a440586eac125846c59c581e2c9c58173bc1581319c157ebe2f457d4475d57c01c5f57bd2ad357b8036e57536b22573e3adf571ab4c45705d41b56fe71b156d2762856cb1f7856c36f095699483e567223455631a219562662e5561449dd560fe1575601894c55f890a0557ce2eb55479a4d553e0086553810a655161d3755082e6a5503426454f94b3e54d4127454ca4eb654ca1e7754c4f81154bfdf8554b6baa15488d59254742e0e546cdbd85457e061544c392154120cb253e6ffd353def64a53ae94d4539e6728537a6bdc53559778533e5d86531f959b53190a6952d4b08052d4052452b71d2f529791aa528002bb52646a20525015ad52304a425212253351ff66bd51e2ce3851d0226451ce282f51a953f25191e7c1516e40de516886b05144b0aa510a0d4950e34a6650c0386950bf16d950aaff7550a970e550a8b708508c79685086a9a050771fc0504a3b33503b0bc55030064d502f5b8d5023270450178a44500a78d94fcece604fbc339d4fbb14e24facde794fabc6654f9f087f4f833e9f4f22dddd4eba8bd44eb81ce04eac62d84eaaee9c4ea2989c4e64bf244e5d7b804e54bd124de65c524dcaab9d4dc132a54dbe92854db2f2c64d93887d4d8b072e4d5e95b94d5cc97c4d5ba2704d3c5d4f4c42eb414c39954a4bf729a44bf62ca44be9a1854be858764b85ed994b67d2da4b59581d4b59040f4b4f65a94b43d87c4b3f131d4b342e854b0fb6284afdc3424adf6e7c4a92fcc24a8ad7034a6d3b5a4a3e6f864a3267cf4a24a6d04a20d0254a08176749e015f149db478449b0585849a03ee4499bf3944965d658495c087c49427e5b492390b5492335b3491892f84905fb5e48996f974885d0fb487d3b9d48417459482d0e0a4811745847e5c95f47bfcf4b47ade5634794befb4757641547552fe447549e53473ba3544720df61471fc506471f3d4a4700782b46da5c1c4689cb72467410074656ef0e4645549646015e7545ec8fed45d1e48745c680ba457b8531456bc8674541b8eb4524c4c144f0de0d44ed601e44844b55446a6729443ce6e843f1494743e263af43e1882e43db223443c947f443a88c75438cd045437e906643761b564375829a4357f387434f28864339d6584333e32843232f7842ffde5042e8144e42d6fe6b42b43a6242b15f1d429a72fe428e97a84281e69d42631b674253f954424f2ada422d0dd742093a3341f71b3441de880441d9665941d1e4af41b6acf541940406418fc44f4189bb5d416b281a415dfe354159c3a1414e0200412ea22d412c4b194114ef9d4103f93240d00a9940b67ff140a2c5624077b5ea4060a7f340500319401cfd3e40079fc53fee9c833fc6ebb83fc6588a3fb0f2853fa534773f96cd453f93f1563f8985233f8890553f72c42c3f442b8b3f3fddf73f2ff62a3f15d4e43f0184893ef836cf3ee179403edd6df33eda8b613eade28b3e80bce53e3705dc3e1cbea13e00266e3de46e233d7c23ed3d66f3673d6653593d6321003d609c2e3d5f07403d5b718f3d41a2be3d2943483d2261df3d1ee9da3d12129f3d03ece43cf9aaf53ceed4233ce6e7773cdfa5cb3cd7b1533cb93ee83cb0c4bc3c7fa1a13c7a6d243c46d8d23c31af833c29f3a23c0b2ec73bbe66713b9bec3f3b7de2433b6176183b5820213b29c8653abee11c3a787eda3a65d7143a57b9f93a4de7af3a25e0983a21cc473a02d7cd3a005f7b39cda9c739c80abe3985760a39853672398179533979b0f539734eaf394dcf8f394440fb393e79be392da8a23916a03538ffd37938ed6f0638e9863e38e0cc3a38b18b8a388a748e386cb476385784333856c2673855e5c738540f4938530da93846d7d83823ecc63821f291381afc3a38194c293819434737ebbf7c37c20b4037bf449c378571913771a83f375dd7ab3745227737292aab37238a7a371a46123704b48436db579a36dabcf636ce532336bf156736987bec3687b20936825151366af243365a2e2b364da5103611f82535f40da135d4821c35bf07bb359e3d54358cede63571016a35341d9b3528184534f692fd34eabd1f34e6446434b7320c34b6e7b534b12e4734adbabe34a4283e349581be3479e70d34779f23344886e5340b5c9b33e67e5a33dbe60633c7c8aa33c3095a33b6d7d133b46ba533991df733917c483390a3ac335f332d33129885330e1f08330295e632f9ad0b32e2d95632da835332bde08a32bb7f0c3296b5a3328cce9e328c6f873283ece232744b6f326db35d326ba637325849db324c730b320571a431f50d5231d3458131a3ee6f31a23b86319611dd318b2c82315d5c553150b23f314d8cb631301b733124d8f131079c0f30e5f72230a7d8d5304d2d043030fee5300202852fef93472fecd4302fc7f9d72fb4e1cd2fa95fbd2f9bd7502f9b0d2c2f2f30ef2f2d9dfb2ed749732ed4a5772ec630912eb97e9e2ea396532e95f4812e9556742e7d586c2e64cfee2e5535ee2e4286c22e3575252e2e9b4e2e200f602deb0c912dd2ff372db7bf322d8f6db62d76203f2d738f682d63cc132d4690a42d0c49bb2cf8ac912ce9ff2a2ccf1dc02ca0c8032c94a6502c762c032c4dd3a92c42ebd02bf92e082bef71022bc7a92d2bc57a422b8771d22b56c24a2b4ddb082b4d49372b4cda0f2b44a35d2b28557e2b27e5262b2479342b23c74d2ad1af6d2a918ec52a5fd7f42a5681fd2a29234b2a0b4ea22a0997c629ecb16529d1d3ba29b9762429a2f2e82982d6a92971f8e22937385c2929b421291b5a0e290d63682905297f28f99c7128d1a6b828c3b63228a1f0ad286da9b12864f922285e6596285de7702835bc4d282740d02822ecee280fb9a127a424f2278eb0d927826c8f278110102779d75a275d456c2757aa4a274b5f0927425bfd273713862724a84a26f3b0a726ec1cda26c1d85926b16f7c2698cd902676c6ca2658856326560db22638fb4626351b682629bb54260fc58e25f2cbe325e2011725d3ece025b4a16225744e6b2570fd382570d9bb255890072553fa4325409de72506eda024f4787e24edada824c9a21624c29ebc24b24834249c3a38249aeea72479880b246faf7c246ecbd524699d4c245c65a02439ee9824293db724214578241c36df2416e55b23fb3c2223eb0e99237fee812369503223615739235b16ff23429e8523319bea23306efe2329a89423207ede22ea569122de53c422d49a4822c814ec22a299f52282199a226364362255743622457ec0221a5e65220ae2ce21f80ee721ead2fd21b70fc12196ad8521938041217e92c8216c15392159af1321586d9e213b8f9d211df407211906eb20d8e67720c4c31320be7dcb20b9145f20a59ef4209c50892077c1c2206011d220262e4f201706762009c20e1fddc1c01fb75d961fa50b1f1f99bd311f975a111f83da351f702e711f4b8ee01f40f5351f3d50a01f08f1511ee182141ec6a46f1ec561011e9e668a1e8fde221e63c9851e5bc50d1e5aec121decee731deab28c1dc572a11d93f41c1d7b355e1d74e7ed1d72a2791d5e263d1d5034951d4a048a1d473cac1d1e713c1d1740a21d03370a1cf448da1cba27c61ca75e041c9972991c5855381c52d5d21c485ffc1c4282c91c2ea4b61c27b7d81c1dbcac1bf70e6d1be232fc1bb5086b1b9df2661b8da5c01b572c5e1b563c9b1b4552981b37de541b2536e51b25201f1b1c21211b11a2841b0be5c21af6b6d51ace14361ac7bac21aabdc741aa3aa341a83b7581a7a491d1a5d8a4f1a4b3beb19fc7afc19fc05d919e546aa19dd1b4819d5f98619c659bc19c1a3fc19a5e05b197c4444197ad5b31929d97918cd52b118bd435918992b51189083b9188e37e0186e7ef91858d8ee18452bf5181dfdd817f6ab3e17f4bc4417eaab3017d2723017a4ce7a179f0aa7178307ab1775048c176f7db7175307e9173ce9cf172201bf1702d55316fb8b3f16f15c1716d1472b16c23fe416b7f74a168a4f2b1680ca881679b907165fd6b516567967162e3e5715fb695415f61fa315dfab1315d3a61515d2184515cdd43615b8660215b46d69159fc404159e1ef615823b78152dd2cc1517671e1508cfb114fe8cdc14e062f3147fb031147f441514594b7a144f7a80144f557f142f0af61423af231422868b13ce9aa2139ea2ac138d94c313561b47135510431322e82212bd769c12b0156c12a228ae12967428125a5faa124968c6123222a2122d2dc01224269812226da512099a51120746c611f9cd2511edad2511ecbd4711e086c511de73eb11d1002611c49f8711bfddc211ba48de11b0694211af88a811a7606411a6eb08115fca681139f81c113511cf1132535b111f2f11111d8d89110028bf10f4afa410ebb71110e6955110b4248c10b1c3d410b07fda10a27493108f58b61082b741107f2c64106f5ae5105862f610508fc3104328a6103773ee102ec5ce10239d210ff8a1250ff7714e0fbcdfa70fae9fc80fa707430f8b49630f74f4890f73acef0f5633010f3e94190f355f690f2192b30f0ff38d0f04aa0b0efe9b950e9eac1c0e95af120e8e926c0e8acb7a0e8a39a90e6148d90e5e01d80e51b1430e4dbe800e3da3880d9cc8660d8d20b60d88de290d5e83e50d4788fe0ce4cf080cde63fd0cdc259d0cca9a5c0c89ca6b0c5fbbaf0c559d690c4866660c4428570c36fa130c3471770c2c03aa0c2366280c202c8a0bb2d6690ba71fd10ba67ec00b9ad7e20b91465a0b7d62b70b7c60c60b72acbf0b56b7140b41780a0b2e72d90b2671c10b20e1210b1c494b0b1055070b0f75060b092ecc0b05fab90af47b2f0aef21800ad8198a0ad4ac440aaf48030a7d0a0a0a661c3c0a4f06b00a3ed8fb0a3d45b70a2381fb0a10faf50a103f1209f5fe8e09e439e709d9aac809d550ef09d107bd09a3458309960e120978aaf9095391cc092acf8308f5d3e208f3b4a608cfe3f308b09e7f08adedaa08a9d328088614040850f5910845fda00843de120840546e0837c8390829f33008283b55080e3f0e07e8e4c4079480e8078ee59507887ade0737a98b0709193806fcb21706c631dc069d3f930649e7ee05f8c54005e6a3a105e4b7f805df8a6705a758ba0529c54e0520ca7204f1ee5d04ea6ded04e0a9ca04c219f904a7abc80467c121045bf4a2044ae53e0447713503e32ace0398210c038ac89f037b84ab036e05570358aa13034918250332de7f0327f9d30316c50802fc8ba202c8024a02ad1ee302ac1f9a02abbe12029fe8790299eb420273007f026a84c5022c13f50208b22601e2f8a801e0ce7501c8f25f01c0b4d6019347da018a3a6e016f034e015b4a06015138bf0127a2fe0115d30600c5e1cf00b1cbbe009b16af00890710005c8fca002951c9
  | 7 => 0xfff1a64cff7fc2f7ff6db48eff57a692ff23c162ff13e8bdfe4a99cffdcd3a7cfdadfda7fd6dedf1fd41e040fcdce6b9fcdc609efca7e6dbfc7462b9fbd71a19fbaba092fba8cc61fb939c1efb86f176fb78b197fb684279fb496be4fb27d767fac4fdb8fac2b1bffab65a5afa654296fa62aba3fa011cbbf9e73b12f9d3deb6f9844644f96bb261f96ba01ef8fd906af8dc7627f8429ed4f7abe743f730e0b7f6fd7333f6ee0150f6e21df2f6d00c88f6a29cf2f6927a95f64bad22f64b4f82f5f22a6bf59f62bef59e144bf59b198cf588bf1df56d5752f55104d4f50b0291f4dc0adff3e645a1f3e0f449f3d779daf3948cccf38d8030f374c2e3f35ecc0af34e9c26f28b4a0af279adfbf23d932bf23af0dff235e306f1f92cc1f1f7f14af1db9c89f1aa8171f1768539f14d6895f144df02f121f7fdf1071cebf06fb603f0629565f014f70defc5800cef1a440eeef6ec06eebd2159ee8df9a8ee810368ee6275d3ee1cd12fee160419ede5a220edc176ddedae06eaeda038d1ed97fe16ed956e60ed61ee53eccc887eecb475edec99b3ccec6a2864ebe79e44ebb01561eba8bc24eb68f4c1eb3869c6eb0dc2d4eaf5a73eeaca0b26eac677f2eaa50de1ea86cd50ea532e97ea36b2fdea2720d3ea232362e9e6922de9c1139be9aeed86e99473bce964c8cee9648c90e93630f5e91fa792e9136d62e90f594ae8f883b4e8f7d33de8aa7fe7e89ed96be89a9f75e898638ee84c5d6fe83f5177e81d5f20e7bd0169e7978b90e767127be7336a9de7250019e6f09044e6e25065e6787f25e6748d7ce62c2b91e62956e3e60f5c2ee60447aee5d59202e5cd55d7e5c0b76fe53e584be4a62166e4856170e47e4b66e47b5b40e41b95c8e401c809e3fa95b6e3f59b16e3cbc8ade3a59b07e39f0a28e37e1b69e34fea28e34e6371e333f9dce2c8a2c1e2b3727ee2b2fd81e2949704e26a0097e251c797e2314565e1d1d61be1c6328ae1c2d1bce1bc0cdbe1ada179e1acdfade1aa2c8fe19703fde17f8690e1780fd7e141dcc2e1286e49e0ecd245e0b3f4f1e09519f6e07f47f1e068fe81e054e71de00ea7a9e0066a26dfee9932dfede251dfd87280dfb1532bdf6dfd05df48f027df3797c0ded475c3dec3e1e8deb5a209dea325e9de58390cde17b4afddf7fc9bddf54de2ddec5527ddbe456ddd99a23add3c9ba0dd14e36add0a7b00dd087d61dcdfc150dcbc7132dcae2b40dca8f22adc5fdc2cdc3a80dcdc399e45dc21ef3cdc0d7be5dbf33fc9dbecd2e9dbd716a0dbcaea5adbc9df2fdba1114cdb790a35db689fc3db5a15c3db2fd541db06d053da9c4eb0da5dc44dda5bec29da0cfcfad9c905bad9852f2cd9728bebd90fcdc3d90a20e1d8ff7d03d8dac78ed8aa47c4d8671f9ed81e096ed8188915d80b6da9d7cda600d7a87f61d731c02ed6e58afcd6c9acaed69cadead66f6e7ed61a2d49d5f20226d5a3f0efd4d3b996d4b21ffdd4961f8dd48f2202d46bd601d38509dcd351e77fd33e106ad32d4311d2f8f792d2eebb25d2eab7b3d2c33379d2991fbbd291fbf6d25b46c5d1f9ddcfd1b3f59cd0e15c93d0ddb87dd0d889d5d0d4ee88d0cc2c50d09109b3d08bb6bed088d15ad0606799d05edfcecff1665fcf9f7697cf9dd2c8cf6f3bc0cf1cabd4cee5ac96ce94e9f0ce8b60e8ce4212a4cd900bdecd67f668cd447cb0cd23829fcc732167cc47e166cc46bd89cc34c3afcc2ab78ecc1433f2cbd55400cba6f865cba4a506cb41ac66cb1a6c16cb104749caa402edca6f2431ca248493ca149b11c9b822bfc9ad7e14c92b60fbc8c64bb7c833cd86c825fb8dc8169c1ec8016bdbc7b10958c7a12874c795a724c786fd29c77ff2b1c71c61bdc6e28b79c6d31253c66d5de8c657a19fc6477181c5f7124bc5575a47c52f3b25c521cebac4e3c306c4bf1b2cc4723e67c4562af0c43edab6c4267c09c3b3a795c3b1c45bc32ad2c3c31ac240c28bf8a8c271eac2c20ea2e4c1eb50cfc1741b1ec1589849c14ad98ac1412454c13e435fc0f5a9d0c0cec099c0a83711c02c04a0c00d720cc00a69aabfe06c71bfdfbe6fbfca8e2cbf8665b8bf5edfaebf5ec975bf29c35bbefd3d24befb4198bed91897beb5faa7be9c34a4be233211bdac499fbd0e69cabce3b209bcb63163bc7a68cebc69f35ebc5af1f5bc17c7c3bb76570dbb6f61eabb557987bb17a123baf5fca3babb3b91baa7df35ba78da5ab9cf17a4b93325e8b921264db912fcedb904bd0eb8ffcc29b8e6c1cab8ac5047b87d3032b80ee0cab80126f9b7fb7895b7a8c673b74e92f1b73e66b0b73362bab727e3e8b7259799b70b7e36b6d00ef0b6cf942fb6b21c88b667cefdb6253005b624c36cb5df0310b5823493b5684b77b55796bdb50b1522b4979550b4651687b45c17ffb448c362b42e36d0b42dd899b407c519b3a0fdd1b393f558b390c93eb3887aa3b359dbc6b306ee9fb301a54eb2f962c9b2eb1051b2d2326cb2883b6cb27e81f0b221b373b2216914b1ade16ab1424691b111688eb0f68476b0d1d85ab092a5f5b0686573aff35cd9afea95bfafe141f1afda06ebafa66d7faf8a8f31af5b401dae5063e4ae4d37bbae324f5aae0ba76cae04d3baadef7a67ada10284acf12454acb7d5fdac033c29ac023ce0ac01281eabe4f19cabdddc1daba6533aab62ebffab56417bab3ec064ab24098daae7f8afaade18e6aac957b4aac608c9aa95141aaa94e11caa5f03fdaa408164aa0771f7a9eaf7bea9ca1661a9b655d8a98b5ea4a97bcc97a934c79ba9120a23a894b011a8528369a84ab620a83187c4a82347e5a80aca7ea7ef139da7c7e580a79ccdc6a795cae8a79237d5a7895865a7729da4a71c4e44a6f17f61a6e5f11fa6c2cd90a6c23c6ca6ab012aa6364e30a6246f05a5fd7dfea5cdf60ba5624daaa5395ea3a52f3ab7a51aa9f6a4fed255a4f31df2a4ed3522a4e27cc1a4a87484a42daef1a407f300a3dff972a37aa2d6a3785283a351c4cba3377c6ba2d86e29a2a93b5aa2a877fda28f2b1aa289aac1a2824d65a259fd14a24c1056a1ea1957a1e0fc9ca1e03feda1d09448a1ba28d6a1a28b7fa1961b32a18afc41a131a67ea0e5660ba03851d3a01cef96a01a6d2da01a21b69fed104e9fe60bd39fe4202a9fd97b879f9801a99f97e2679f9107d19f66c74f9f5887709f132e909ef745909ec94e619ec29e339eaec1cf9e4805149e32ed159dafee769d8b52419d82d8fa9d7aa4a99d79edc89cbf8d5b9c9eead99c78fa679c702d409be940b99bc01d089ba1e7fe9b3e176b9b166a509b009ebc9ae19cf99aafe2619a9faa059a592fab9a4fa02b9a0ae6b199ef0cfa99ce6a1f99adfab399a3e422997f3897997aef65995f0c3b993f140199253a9f990515ac98f209ed98dce11e98d0eee398bf25059892dbca9853527298335c36980ec6ee97f2681a97f070c197a206f9979bae24977e2bb89752728d9750b99a972fe9a09721a9c19718f17897179428971692c59691287b9686013b967e715f9666c5c5965f5284965b1f4995e0c74395cd8b4495abd60795a4948c955ea3e5954535c39542f9dc948a9172948204b89479b9d5942f9bb39421b8c29411a8c9940be9a393f4cce693f158dd93e59cc193e2356793ccf81193c08d8c934208b4932ffc66930291bb92fa9e29929904f5927904b29234d224920e0af391f7e1789150b7b4913eeca191310e4690f9fcfe90debb2490503155901e566390064b138ffbbe108f8891fd8f7f5d548f732d158eb6dfca8ead89d38ea918238e8ba7778e2422a48e1b09588dc668068daa282f8d1606ce8cf43aaf8c7839678c438a9f8c0a71cb8bf7156f8bd71ca38bbdef378ba89b058ba0667c8b8640bd8b46e8548b1a92ec8ae490978a864bdd89af97dd89a223c58993b98f897169de8970990588cc858a889c52c0885d6e178858948e882a0b5f8823a083880a2d0f880015e687b3880b87a67d64878570e08773453d876a9f638759fe198751b44e872e394a87299be08652572e864f16bd861ee33d861a922e861017e585d4cef385c31d0f85b207048597f99c858f8a5785671e4f852d33eb84df291f84dc0add84d5fa3284cfa8dc84c7ecb384c31f63846275508453a8228448d45a84415bb88435188f8421bc3383f9fed283d2753883cdb82a83ae976383a296b683709f4e834f27d08328c60083100aa582c4c39782501f02821e66e18184f5868175791281233e3481166c4f80ea5ec480b3beee80ab0103809e8eab804e1643803f788e8032c9f4800985f48001c5157fde5dad7f80e7257f7035237f62c8ac7f58e00e7f4e93317f04a8547eeba71f7ee6a62c7ea243c17e69ce827e5f978c7e0b43427deb41b37dd9d61a7dc2a0607d09761c7cee1a027cdf18377c92d51f7bea26fa7be44a547b9fb50d7b9b46127aedb2517acde57a7a54849a79ef12fe79e6fd6c79e59cc879376ac97924adde7914919b7882081a784babda77cae76677badd97775943687722025f76bdead676385bbe760c8fc3760570d175ba0b30758d32707570e20574d091db74c788bd746dfeb8744bbec2743e27ff7414110f740ef118740bd8b673e4b13f73c1813f739b4690735d48d67347527d731f02fc7313ee1a730e400a72be378572ac0ea372505d887217f14c71f3d03c71f121fe71f09b37716ec42a715350c470e718a1709f6e3c708434f4707656807018849b7014ce2b6fdfc44b6fcae8c26fb500656fadbeea6f4acc9a6f466e8b6f4312496ef01d226ec93ef16e95e71d6e899a446e7a89d16e57835e6df12a4d6dee21136dcfb2cf6dc9b7ea6dba93d76d8757b26d3c9fd46d065b576cf02dde6cd0aa016ca621906c7f432b6c4a94796c4845fb6c05d1666be5ed6b6bd5d1b16bc5ed546ba865e56ba1a1cf6b80fe4d6a4140276a36aeac6a26393c6a1679c16905884368b926c068b2428168a31462686a245d6850c14068432b5f676bb63e673e1de266eace4066b93f7366ad5c2066a1f68a6685b2fd665f03226621590f6618c7d765cb26a86556e695652c5a34651c2e4b64abbd47646f43e1646627c763d30ca963cef3b763a538dd637c690063632b99635cb2d6634cdb00634a209e634676666342108f62a494c7628c9908626be6eb622ccae16228979161b9ba68610facd560650850603ac7ce5ff5f9da5fe1d47c5fddf9515fcfc5915f3ba6c65f27176c5ee5353b5ee100ae5ed5d27c5ed0de3d5ecc49c15e9eea0c5e3e42ed5e2ae6915d46d50f5d21fffd5d05e3fd5cd3f0935ca4a20f5c9f3a075c8c9c7c5c8c26205be0fcd25bd49f3b5bd4108b5b84b41b5b807f8e5a91f2615a66bc745a53164c5a4c4ca859de6e9c59c6fc7259834eb759620a6c59138f4558f4bf1158d28b9058a60a2f586eac125844ec605803ea1f57f5aa4057cbcabe57bd2ad357b17eaa5793d96b5788af345751018156cb1f7856c36f0956681145565dad3b5650f5ef5601894c55f812ca55a47070558206375554e1be55161d375509d5125508fa2454d477b854a8c45354a39f9f546fc88a545548715404db3b53c2b81d53aa1f23538df2de535c2d16534d053152e8c17b52c452f652bc1af252b71d2f529791aa527538b8525b14b25202f52851edc4e551a953f2519c3f505182002e512b2cbd50d8453f50c7153450bf6b5d500e0eb14ffc88ec4ef925f64edb11254ebdeebf4ebd19bd4eb81ce04e8f00f44e181b764dd667944dcaab9d4c91efb64c7d5ed04c28d4024bef32f34ba391914b8c5cf34b86172b4b7f3df34b6c34544b47981f4b3633a64b209eed4af29b624a2d9bec4a2c731e4a2388a94a186ba94a17bf4a49aca6f24989f7684985b9e349681169493311ab49316e9648ea122148a69e634825b4cd480d84ca47e89b094794befb478c80e2478abb7d4774825347549e53471fc50646fb59df46dcbed246c89248469a57784687111046638ad645cf17b245b3299e457df28c45155c3744eecd8444b7c06044424719443ce6e84433665743e40b2443dd2b9543c22a7643c044314339d658431ae9c342b93f6242a1692d42685e83424c55bd4227daed42093a3341dbda7e419e7b45417b335f417715314167d703415dfe35414c7b46412210e340f264a640ec7ed94024489d402293b04021f2353fd6a71b3f8985233f23ff003edd6df33eade28b3de4e83c3ddc37073ddba4943dd984fd3dcb84053d8207143d7c23ed3d33f46b3ce3533c3c9efade3c7a6d243c77b2963c7511493b08bb303af76a013a61907c3a54be7d3a1ee0963a02221839f0fd3e3979b0f539763271393e79be393d159a38e160e2389ee7e5383c94aa38194c2937f602de37f12cc437c5293a374fff6d373684c236cae35036bf156736b0b95535b04909359cecad3563082b353b876a3510e41f34b261d334adbabe349581be33f3cb0133cd84d633b46ba5338624b83375697c32dbb5ee32c08c52327f65413204177331f50d5231d7ca3931b43e8a31b15fee31a01c863189fe0831550be8314e60d831079c0f30e8ceaa30debd3130d410883054a217301bd3882fcfc7df2fa3fcc32f7dd8122f3dd0da2efa68c52edf5c3b2ea396532e800e0c2e7d586c2e72a75e2db7bf322d738f682d59454e2d23d5752d1f0e8a2d16768c2d05c7df2cea0edc2cdd08972cda06702c7ba9cf2c54e6ba2c1e71c52c16c8b22b963d6d2b503dfe2b4ddb082b3cd6002b09acee2a936abb2a4568d229dee54e296a720a295a5b72295320592944e07a293d6b6d290d09c4290c08242894bd48288350bc285de7702835bc4d2823698227a1e2a6278d3ff2277c6e8c276485dd27473d2826c38b16263e4df82629fbe525ea4bff258bc3d5258a21922570fd38254e7c39254344602506eda024a2f436249c3b6b245f01552436c64a24219607241f4e67241e211d23d53b9323cd784623c1b6af23b5d15023ad6486235ee2a722f33c7f22d0af9122cb7cf822b99e3b22a299f521d5126a21b70fc1217dc71d216f873e2166ef232119277920d62c1520bea75d2072aaf8206256351fe3932a1fc9fcd31fb201bb1fb0902e1f8474b71f702e711f6d88691f0fe47f1ec2879a1e6f91aa1e6849781deab28c1de125f01dd803a71daee21a1d6a04c81d5e263d1d411dce1cff58271cc6e22f1c9f0ecf1c5855381c56a46d1be963cc1be870b81bca4e641bb6f2081bb4f61c1bad702b1b39e0e81a949f491a8cefdf1a80a4d019f1696519e8d58019caa68419be5bd91974eb071910a27818d7ea9e18c2694b188cdc32183bcd4918163fe717f3e6e817b2c1101793f85117931f241702d55317025fd816ee15e316649271160bccb415f7c72515d40ff915cbeab9155cd8cf1557d635154e3d231533415e152948f014fa63c014ed2994149e54ef147e1fa2145254e1142f0af6141b490013e7176513cb8b9a13b110e3138d94c313307be7132f153113023b9212f9471612b6b42112962c2c124fa8001224269812226da511ff2d3c11e7c4ab119f91cb119be4ca1171c9ea10e20f3010508fc310167ae51011abb90fdd67d40fbd09390f5633010f2d069c0f07a0f10ed72c260ec205890eb566fb0e9eac1c0e8f39350e055a6f0df955b20dc0e9760d5de8220d578aac0d270efd0cedd5090cbd77690c92185a0c888f9f0c559d690c2211f80bd5ddb40ba71fd10ba426ed0b56b7140b51e2010b50e24c0b4386500b1c96550b1681460ae8d93b0ad57cdf0a8c448c0a60e7ed0a24fde60a08ba5909ee1e1f099c70ae09771ce10947d4100945391809114e80090cf53608e4cd080850c34d07dafc3a07bd083107b2e39a078342500773b6bc07626fac075e8679075b118f074adc2c06f2c1c206eb8ed006e632f506b104ef06302cf1062af1f006279c23060ca0ba05e4b7f805b0cd600576534404ac7b45048765560476610c045b3aab0442c7e703ffbd5003e9883003e80fac03e65c2c03e1ead903bdcf2a035b2329035a696a034e4d6b03306f190327cd0a02d2631502ac1f9a024f06be024e7b3f023804e402259a72021e18c60218c4e3020abc6a020298a801fa147101d230c00181dcef016fdfdc00d8f1d000aaa79a00a5075900890710008098d4002ca76a0006013b
  | 8 => 0xff57a692fb86f176fb78b197f6d00c88f014f70decb475edeba8bc24e9e6922de93630f5e898638ee767127be3a59b07dfede251dc21ef3cdb790a35d8188915d46bd601cb104749c8c64bb7c825fb8dc7a12874bc5af1f5baf5fca3b8ac5047b80126f9b6b21c88b5823493b4651687b221b373aade18e6a42daef19e48051497179428955ea3e591310e468daa282f8b1a92ec8993b98f852d33eb803f788e7eeba71f7c92d51f7bea26fa7414110f7217f14c6fadbeea68b242815fddf9515ecc49c15e3e42ed5e2ae69159620a6c57cbcabe5601894c55a470704e181b764dcaab9d45cf17b2424c55bd4021f2353ddc37073c751149374fff6d2436c64a2421960723b5d15022f33c7f0e9eac1c0c888f9f0a24fde606e632f506279c2303e80fac
  | 9 => 0xb221b373
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x723100000d231
  | 3 => 0xc22000000623000004331400009020400001532000002f24100008620400005c21200004e20200001d33000005a33000008d20300005922000005420300004e20300008520400001f31200000a32300004a23100004921400000921200000f231
  | 4 => 0x7f3300001922140000653400003b330100016935200042a2050000d623100009d23000010432400018124100011f32100006e22500009433000001e3510001373140001562410001ec30300024d2140003802030002983120002833230000df3520001ff3340003e23120001c13310001132320003b53140002af30300002a330000054b0300009c3430003082130001c43350000273120002cc3310000dc331000116b2000030b3030004ca34000008a31400015b3300001363140000b233000016d32400003d34000029f2150000463030001d23140001553310004173300002203010002583200001bd33400038020500027023000013232100012e32300005933200006733000025b23000023b33100011b3500003232130000c83120003793130002683300000983300000072050000e33300000153120000e43340002982140000cc32000001d3100002a531300013322400000233200034a3200002ae33000029b2320002a321000002f3140000a63300001a73120000723150002213420002e8b030000c433400026223100005b32300022d30300014e3400002dfb0300009132400000b34000013d34000018120300000733200000532100020e2130000d434100005e3340001072020002df6400000f73410000153240001743120000b33300000952210002213020002213400000873300001fe3200000063030003563140001072050001c23140000703200001d33210000d031400018d3400002142300002e7340000181205000318a4100048934000013d3020002b032400004c20300043b31300011600000001b3030003ef33000031b205000054a230001e32050000183200002d32150000553300001a72300001d1304000116a4000015233100002035000014331300020434100035534000009632100032520500002721400012b30300014233000011234000033431500026131400042a2030000153020000ec33000030c3140001592230004932050003233200001032050001012300002dd3140001b93320000ae33000010f2120000b13030000cf2050000d3230
  | 5 => 0x41e22600037734000009334100012f34000017d32400021d2200004363420003a332400008321500076d30400042f30500011d34000044434300041134000007934100043c313000a53305000235b320001153050001083410003a3214000107350000046a500001b422100018aa530003f32320005cf324000181a5000004031000003a21500063535100037333400034335000015534000041d34300033b32300016da530000cf31400017d21200074d350000a9730400037e3210006d13130001483400005ad3460000dba130000783040000a0332000235a5200031d3500009493400000c53400007ad3120002632240000c035000012434000006330100034833400038f30300010ab510001013200003d63130000af3500001523150000b7a230000533010000f73040004e234100003d32000015d22100077fa5000009134000002a30500036533000017421300057b3450002ff35200057a3400005b9b030002323210002e833000055e33500033c314000461a2000007434000010aa230000703400000d330400021e334000222b430008a23600005473320000cf30300054533100008634000033633100004a3400002d521500008130400002d2120000fa216000045330000238213000a763500005eeb400001153040000923050005193340002a734300059e35000037a305000028b0400062122500003234000014c34000037c353000491b4000034ea530005603310001fb3130000d43400002a22050002bd321000028a240005b62040008f835000026632400008831200012a30200015b2120006073150002703300000723420004e03340000ab21600006c3400005f831500094935000000b3200003533410000073500006f735000053f3120000033500000c7341000a723200004ce3350005df3340006d134000003c2200001b1302000079301000990340000244321000461b13000470305000330353000189b540004b03210002283530001f53310001153140000a022000007734000003035000018ab0300021e3300007c83100001c8a4100078621600030d32000004921600021434100070ea500000e431200030735300059a3120000bb3210005963140003d63040008153610004e932100067c320000166324000881a020002fb34100034c3400008b83230002ed3410002e93400000433140004bea500006ae3130000d730100042e34000005433200045a31300011f33000023cb3200007534000019a3120001d13420000a0234000181a400002e734000002033000003a21400018330100017e30100065631300042c33400004633000002422000026434000075234100009232100018aa410003e4340000499350000291343000046b130000dbb2300000a340000204302000416a020000192210003d022000062334000040b34200082b2210001a9b03000189b3200001a31200013534100079e3610002543150009e4312000253a500000b7b130001623410001fa25000019833400036b3410000613140003f034600045631500070ea530004e83150000be34000007c30300002d20200018231400024633000004d3250004d733100055631500013d36100037d20600013935100007e33000023234100023fb1200016b3140001073020001663340000192340009d521000006f31200042a324000688b130003c13340004c13240001e120200003232300011b3410004a121400002e325000189b5300021234300081535100037331300003731200018a6400003113410001073520001063210006bdb2000040a31400063032000051d302000055332000130324000039b54000398b400006a23040003c43250001ae2160000263610001e33500003f23040000e035100037a3150001dd343000a02304000046a530004763120001b533100046ab200000723130003623140000edb030000403400000bc36100002b3500002c822100070c3320001d43050000e3b030001722260000ec31400008e34000070721300013132000067934000009e34200013f32400009634100007332100009335100016da130000ed7130003703240004633400001bc33200092e3400001fa304000253713000371b4200043032100033931300079e3510000c33130000783320002113300004253140000ef314000172330000142a1300007b22100031e3340001b320600005034200004f36100004935200015a34200035f341000a533040004003340006513600007443210006e534100037e3050003013350000083010000433150006f7340000039b3200010aa5300068d22100017a3020008fc3400000e722600046e3010000253500002df3140003e2324000222b40000028b030000a021500011f350000245331000a973050004c33400005523300003d633400027220600001a3520004483130000a13320004f421300000d3520000e3b320001c8a5200032c3150000b621600031d3520000003410009bd304000181b100008613400006bdb0400000f33200031d3200003a93350000e33320003a431200011532100039c3120002f3220000958304000010313000039b530001c721000029331500010b2030001c8a320005532040000d334100023fb02000181a5200028533100072d22100027e3240004712050003672210002e73600001c8b010002dd34000016da5200026c31400071c23200055320600037531500026032100036d334000a5b32400018ab510000923040001e63120002533130006263140005e132400008a34300024b314000553205000223203000142a5200023e3240001fa22100007e3400007baa020005b62030000e3b020002703240001a235200055322100006f3420004f921300084f35100034231400022431200025c32500005b34000062335000068d20500064120500027433100094c3400001eb3400000513310006c90000005f33400002163140007dd351000905a500000752430007c93050001c722000048d3200002812250002e735000002a31200057a3500002033310002fea520006b53210003d02100005ee3400002dd3500002673410000012210001f93340002483400003ce36100086132000054c30400046a3200001e9321000178b020002eb2250003953200005813240007b03130001303120009103030007ff3510001d63350007a93510001d53350002ea3400001cc32100054c3600002e33350002d73150002d533400055231500092d3500008fd22400020023000070f3030005aa321000980a5200018634000047120600001134100046e2130002b93310006552210005753400002b83230004433500002042140002e53120001883410002a33230005c9313000471204000a8e21000051131300029832100074d3510007b134100016f31500016b325000291314000477a530000fa210000502314000791a510005713130001ef32100015c321000501223000158331000046a120000dba5000067332400026b3230000ac33200014c34100047122100039721300013e2030007453500007b6216000346350000453a2300010aa500005a720300089430100068934200076f3410005273030000eda51000433a5100012233200095835000010d34000031b330000219321000433a5300009e30100011c31500011932400011732500020631600006e3040001143240006f933000010c34100008830100047922500022033400088835000045e3400006e030500010aa4100003a2120000f13240004263400003b02130005d2b300001fe32400015331400008a3130000d53130000f336000016db23000688b0300076a34100018b3410004c33500005043340000bf3350001e533100006221200079c3300000f8314000433b020000b933400094e32000069c3600001d43140004b1324000189b520003143050000b9215000301331000142b230003f7b200004fe320000688a510006d53500005d9205000181a410000153010003b2a23000081334000905b130009563400000fc303000659325000477a50000532232000253a4100007632100019c33200065d31400006234300005d3140009b73020004b63430003b27400007993040001833140000232110003e920600004133500022a3320005ae341000630335000371a3400088830400062d34100015f33500004d3020004ee2210005cd30400043832400014933400009031400051734000073b2230003ac20300008a3140000183230005e03050003a834300066e3400005f435100001033400088a3010000ca323000079331000178a120000083130005eea2300011f335000002314000403221000241305000881b3200049174000097830300051030400053c3410003903600008d134000010133400000831200001a3020000f73140007f835100086c341000300341000617350000526a510000a03160001a23420000edb010007e23310008ad34100059e3520000192240002ee3140003b2b0300059335000001a3500000cc31300037c3030005043200005e12140007c83310002172320000b33430001aa3500002503010008733610005843400007893410002782310006d53600001e420200044122100002e3240000e3a520002573010000012230005c5351000477a200005cb3510000ca324000381213000039b520002bb332000453b4000007d31400007a31500051a3320007aa20200006f3140005ae34300006d32400006b31200002232000032a31300005e3250000fa21500005731400034a3230005b9a5300066a34000010a64000004c3340009c63400003b2b4000085ca5000037d20500080b30200076532100051432000007223200050d3300009f533400064830300081f34000067b32400018c3250000543140003f022100002f32400002a32400036b3200000483040004b5b130005ee7300002d52160004ea34000017b2430003903500002a73120004ae2210000153340008e920300000122600014421300019e3040002a220300000e3240004b5b030004bb3240003303030003b20000002a220600059723200002a30400029534300088d30400046ab240006473200001be3100005083400002eb2230007a43140000a134100050220400020e3420009382040003d332400011e32500099336000052e2120002ec31400048f31400041e22500031534100027c32400011624300037e3040002a231400041bb1200012a34200028122400025e324000881a50000046a430002b322000041e2210003f7b3000060eb120001b32040000603210002fea100004c733100041bb020003ec34100010ab030000e72130006642120003d63030000272130002de3210000af3520001a9a5300008321600029a3500000b332000004336100026a3130005eeb430003523300009183340002043120007343300002303140003cf3300000413200006933530004433510000467300000bc2320005b62210002793240002c032300043533000045f3040004b5a2300057421300088221000009c3240004953400005b62050004b6320000421350000433a1200061934100073b3400000b23020001233410001fa31400027220500047534000018c31200003231300063030300065c323000491a130008f621000039720300032c31300000531200023fb100001ed2240005e321300023e3230009343500005b7314000642331000746a5100023ca020001d73350004032050005122030001f73140003f7a530003f23500001b03430007e83040003373040001f3320000182206000371b020006433310000fa2140005002230002603040002d63300001f732100016db030000b92200003ed3030003cb3500004bea200006393130005bb31200018834000087c3500000b7a500005ef351000340351000413340000433a520008bda500000eda530000733400000e3a530005db3420006a7361000039a040006342140003a32320000d23240008563130003f7330000125341000597214000001243000398a230000b23250008deb030004cba410003ed3500004d23310001562230000883140002f82210000b7b1000005c2160001a9b020005532030005b9b13000831335000351332000039b4200034eb2300093f32500019a32400024c23200000f3020003c8350000426350000098210000085325000129324000491b0300000122000035e33000023500000003e2160005b9b0100081631400017e3140000e63200006a734100034f361000039a020001112210006353610002feb0300057235200034d3400006b23400001ca3410000b9216000235a1200032d35000038b3410004a231300000d206000688b010000de343000411321000526b120007933300003403130005c23410007d73240007d33140003c52200005ee7400002feb2300052d3630002c42040005552050002fa3320008cf32500030e213000028a1300006534000062e3530001f73040007c53140005732040001192210002a83200006d93020002373400001f8350000029330000357340000181b2000048735000016db020006353410001733410005fe33000070d3310007a73140007a23250002da32400012b33200051220400034ea130005b9a230004443230000e1313000a253500008752140000ef3310001890000000633140004d93500000d83130007af3400000ae22400077fa0200021a3210005b02010005be32100010aa2100017b220000046b30000142a100001a9a520007653250008243400000a432000029d31200029b321000835310000416b320001af3400005732060003013510002f73400006a13040003a930100028c3600003dc3040002232040000d03120001cd3500002313410001b4250000178b420003343500002fea1300054236000026234200045832000037e3140000e722500055c331000026315000253a2300024d35000036720500076422100030b34000010a0000005132260001f2305000526a420002423210001fd2120004873040007013310005b620600054e343000235a530000813130000fa23200009030100045031300032533000021d24300045433000018ab13000023213000874350000222a230004c53320000e92210000623140000db00000040234000043d341000a7b20600048a33000004d3120003703030006e331500043633000011e3240002073510000d623200021e3040003b234000019122000017b2250002d421200009a30200041f3510001ee341000140301000141332000142b030001dd3130004043300006412060005823310003303050003fa3410004d83140001a83050004563140000103230001bd3400003e435000006c3430000af3020007953210003ee33000004035000067e331000a0230500046c3240001b13300008753120000b23120003ba3300002013500003b13200006423010001b32030003d73500004a732300019933000026d212000046000000746a4200066733400018aa500004ad3320006e13500005f0350000154220000a1a302000039000000189a030003c03510004672260001b32050002c42210003ba35000017a330000085324000178a340001713420001db350000538a500000012250007503240000e72240000280000001d0330000a8030400021c33000016034000010ab13000189a0200073d32400062835000032230400040b330000081303000122301000433b03000836312000212212000344321000263220
  | 6 => 0x30d33500010b3500000883020005172070001c2b320001122210001d73140003b83350000a2221000167b1400026c340000365b030000a13600001d23130000da36000016120500000b20500022f313000304346000130b21000013a600000cc3510003023450004f33040001e42030001eab130003003450002ff32500015cb14000120221000019324000157215000064b040002233530003be2300000f22210004a720500039a31200022034300008430500004e22500038924300021a34200004fa60000079b030001dcb6400009733000036ca600002c831200020d203000090a6200036b3400001ddb6100003d31200004db02000150b4300011e2070001692050001152040002b172100024e3030000c9a6300000131400038b31400019232400023a3300000743050004f232000019d36000019a360000368a510004682120000af3600001983300002e43460001fd3500004542040000ba3040002df34100017d20300004e22000007ea5300010fa50000146b030001923500000e82020000bba130000613040000512100001f93210001662320000242030002dce5000008f20200024e3040004632300000da30400013fb320002e134000013c20300007a3040000f0203000071a6400017474000006430400021d35200018da600002303300002c933500017ab300004c82070002c5321000138b2300044bb410003693350002c3331000189b320001ee702000287340000090b1200003b2210002be3310000c4221000130a51000222f300003443400003fc2020001afb43000064a1400015cb300001dca13000092312000247714000007340000130b4300042f32000012fb340000cc3210003cb2050000312100002852210000edb3200032b3500001abb4200028020300020a214000338b2000012cb020002af315000330a620001232210000796130000863500003c720600041f3300001843140001f22050002ab3350002a833500056b3600004bcb400001d53500004323040001e534000008c2200002a42210002a43310003f731200004fa51000064a50000326a20000440b1300007c3500001eaa6000048b30400001b3010001cc32100015cb400003dd2160001c1a2300012234000009530100010c73000014c210000567b410001bca620002ab30400040133000003b351000069b61000165305000249702000423b5200022250000013720300025a30300015eb3200004d7420001111010000f73140000cbb1200010fb4300030cb130001dda6000013b3210001cc3430003523040001ad20700018db4300014121000003435000029431600023f3400000323600002482210000313400001712160002b22210001c9353000079a6300048b37000032832500002f3300001dda41000003b0300002b36000031f3150000ce21200031e3310003e02120001bf331000500a16000060340000222e02000027a6100003d3020000fdb3200028a3450000cb7020000f82250003d52030004d120400015ba500003ff304000440b4000043ca010003b82210000bf20500012fa620000b92030001a1370000069a6300009330400046db030001b53530001403040004d8b300004b83200000b0b3200006b2070005187040003bcb03000064a630002a63040000bb21200001820300013e34000005ea60000146b130000073030000eeb31000013a530002a9b4000021bb120000d4205000449a500000abb5300031e32100029f3060000cb302000167b13000113204000254b0400036fa5100024d20600029f3040002ca32400043d204000274331000052a23000003a640000362060003e330300015eb4300017f3050000333400002d761600002c30400024d21000003935100004fa63000189a620000e0b4300012f33000034730500015cb1300024b2100000ddb2100015bb130002de303000027b31000027a600000dc32100046920400018e3320001e82050001eeb3000015b704000112204000516b41000167703000154b5300023c2120000b0a5200059020400052c20500012735000006c202000294304000454205000106340000150b4200002222000017121700025f3250000aba5200038b32100012a2050000af3200000102010000a920300030e33000004c205000090a600001d37240000dda50000070a010002582210001a13400002583310003af212000207203000040207000174a630000c432300047e2040002912040001183500000e0a600004c9b0200024e3140000942300001833430000843040004b72140000562020000a331500059420700034730600007eb5100015a304000027742000146b2100036fa61000003a20000079b6100000e320000247314000169212000478a60000561b020000ea221000142304000428b400002443460001c9203000532a6000012932400024133600020233000024033100013fb310002632040000f230200011721000022c32100055a30500018c33000010b3520000b5b4300015ea620003b33300002a3b130004407100001053600000aba4300026a71400028a2030000f4304000138b210003dd21700010db430000ad3200001013600003c720400036020700053134100032a23000022240000003335000006b20300008d23000014232400001820500027121200006720400015c3400002a371400012570300001f304000130b410001e7b61000189a030000072000000f8330000003a230003dd2150000923300000d7330000111a6000026a31400015f35300043231400026ab61000249b420004eb30400019420400021ba02000222e52000224203000222f4200048b36000022833400022bb30000222f530002ca3260000c1350000125b4300045a3130002ed2210000cd2030000c9b40000582b0300018da510000082070002a33140003dd21400028fa2100012835000011db43000209210000111a31000582b05000090b420002972260000f82200002213350000ef206000189a020004c82060002a3a5000028ef320000df3020004a83040001ee71200036b7600003dd23200001020200021ba0300007ea41000282b300004e534000009430400049c2320003ee204000447b0300007eb2300029431500051830400014733100043635000028e1040001512430004d2b0400007971300013420300020e3130001572140000ec20300026ab140000da30500036120400056b35000012a2040001d52140000c83630000eea60000071b140000c736300006b205000259b300003bca240000a83500003ee2070004e7304000543a040000c9b030000d73400002063230000a134300011f22700037722100027230300043432400030b20600040a2210000c9b130003cc204000500a020000e122600028e501000069b410001b433100039f30400028e404000141340000079a510000d031200000d330000278227000282b40000222e500003fb31400010db0500031622100009f303000013b300001f83460001ee33000005eb13000013b6200005b32100011db32000543a030003f2324000289312000249b0400045a1010000ad352000254b1300007ea5000006720500036b7300000e82050001e272000025ca50000250b410002743350002d7a1400012831300012cb03000003b210004002050002c73320003df74100008e30100020e3400003de73000047d360000111b01000518a6400010da130000cbb300003422030000cd20400004d312000423b0400004fb21000247b1300001533000007a2210000ddb230002553300001e634100011d3320003c43040002102230001232200000da3140000e43050002b8a510001fe2120000d03030000b33320004e83300003622270001db335000131312000013a500001ff32000024d216000254b1000007930100009f304000259b200004d434000024b2150003073040002972200001083430000ca3040000463120000c9b410003f734000011a2430005187030003c437000036fa640001db2060003b12210001afa6000010435300008c351000190203000222f0200018020300036020600022132400012f72000026a7130000482030000c7204000027b4100018a3020000e122100036fb2100046820400024633400028ee1200028ee5100001d2040000c832100005ea5000025e3040001ba3310000b5b4200048b35100036020500027120200029b2040000f53400004d53210001ed2040001e922100010fb400003cc203000144a62000013b230003833400004c533000026a10100003530200033c3400000ef20500006d35200021bb420002d7a1600016a3520000cc370000027b400001b134100049eb0300036022100016b340000070b310001053520004573300004edb500000e63300000a5341000003b1400006636300030ca6000028ee320003313400004112050003dfb130000633630000a22040001da33000024032100057ca500002a3a6100007a314000386b0300005d36300030ab130000f822400023c3230001bd24300018330300022210400056a2040000ed612000035312000013a5200004fb03000059323000247b030001d42250001b72120000bba63000090b430004e034000000520300030b20700048320400019b32600021f31300039121300019833600008f203000003a610001982250000f52300004e03410000e0b400002225050000572100001f1204000052b4300031120300022240400018f3410004e83600000623140000c435300041b22100045ab03000013b1000030b20400004036300003d35200056b37000028e5030000d42070000cc340000423b5000042a20400020e312000571a6000010234000001233000022250300002b324000019301000071b13000070b4300003735100017f3120001e820600024132000020731200042870300022132500048b31400005031400013fa6000030aa640000717030002dce1000019d31200017931600010ca120002923300001783210001db20500004730200002734200003e3030002b220400007832400028e1030002972430001363320002912210000a831300010c7340001dcb6300030b221000518b0400028ef5300005eb1200016e3240001a433000017ab400004283030000022010001a13600005073040000a23130003cf20300009a3120004d8b5000046d7120002224030001dda51000188b400002743430002e33320001643260001633320004e035000028ee54000499a600001dd7230002b8b030000333120003c436000000d32300028ef42000052b54000198212000222f5000040020400026aa610001c1b5000009632000028ee4200000735000019721300055f303000499b210000b420200018d7030002b8b4300058720400004db140000843210001c1b5300009134300046e3120000a33020002a3b0300013e32100033231300056a2050000f620400057ca60000070a61000222e15000068227000222e400001dd3230004f020500044074000001e31400003835000003b31400000934100059b3300000953410002743210001c72430000bba03000069a2300027824300049035100035534000002b33000002b31200008e21300018b32100052a3040002dc400000064a130003deb4000027221300028ef510001eeb4000007634100047d35000035b3320000082050002413430001692020003172210003942030002af22300004e2270000fa212000469206000070a310001413140000fda5000049c2170003243050002dcf12000052a130001dca060001a1350000142312000021212000125a6000027020400004fa530000653130003ba20300028ee1000030a31300023f32100038335000007f2130000fb2020002723120003ae2320000bba120000fa20500005833000012d20300004db42000243b020002be3400000e82120004eb3050000873210001b333200005b341000079b410002a9a23000447a140001f220600019b20400005a342000090a520002413260002e22250001363020003f33510002f83240000de2210000313300003f0340000476a62000224206000386b50000330b040002cd34000057eb4300043030500043632300026ab0100029430500004d342000069a6000028ee530001e430400015234000022250200031d3120003122120001a3315000188a620001203420001292020000242050003dfa6100015530400057eb0300011a34500027f20300003620400023034000028020700029b21200032273000045630400004c2040003df3410002a9b3000038222100016db0300005322100028fa230002e33240000de20400011db020001eaa510001133450002f3b4100028ea530001483400002221020001223500003e42030002cc730000089302000064b03000450350000041330000069a5100028020600027570200013a350000222f12000249b5000030731200010c3340000e430200013e33000005a2020003ce31200036b75000010a303000338b3000052a3600000ce2030001dda42000350a5000028ef400000bba020000013020000e621000041ba150002dce540001ba221000139321000003a63000222e1400017f3150002c43130000052210000402040000213300002dc40300001e3040000203050002bf31200028ef52000070b51000280205000144b240003dfb03000440340000035232000012343000179315000070a51000013610000079a6200056322600002823100005b340000247b4300057cb43000449a620000f732500012322400028fa410000a7352000161203000079b0100028022100005e703000428b6200013130200002d3400001423300002ca312000296204000543b430003cb20400026aa6400031720500025d3400000eda0300011a3300003f33140004d4330000125b6100031b21500026c3500003a63300004dd3200003e130400034220400042372000000d35000001d2020000e4315000064a620002c9321000146b230000eea50000222f15000189b13000144b3400039b3500001c1a6000058c3200000df3050001433300003af20600002b33200000a3500001dda62000259a62000459e010005532140002052040001dca050000972700000d733100019822600007e7030003df3130001553150000d2315000065303000027a51000025210000250a630001467210001b82030001a330400043f34000036b7400000cd33500031c0000000717040001c83500003dfa64000249a340001c92070004cc2040001433500005342050001e622100030a7140000e12200000f13200005172060004e835000004f721000528a6000051250500024d23200051250400047d3700002dcf400001be343000330b300000c23240001793040000c131200007420300041ba2300049e713000499b410001dca02000512f200000d73210002b531400017d205000125b130001463210000bf34100017f3040003bf34000034bb400002242070003d331300017930600028a2210000ba31500045e3400003cb212000543b64000020302000076340000311221000338a5000014131300028ee1400011db030002303500002dc10200057eb500002c53200000d8221000049330000477304000070a410001332030002672140000fa20400056b304000512a500002757400000bb612000222e120003453040000af3360005703050000ad33000010c7400000ac3400004182030001373240002242040003f235000049ea610003693040004c820500029b205000528b4100006d2030003d42200002dcf140002e5215000071b040005125020003583500000082060002ae350000222a120001612040002cd3500001eab030001b52210003eda6200011f2260000da315000289342000013a610000ce2020000352020004c82040000cc36000039b30400041921300012832100034c20300006e22100000f203000512e420000473120002dcf430000137230002242210000c93400004477040000943350002dcf500001fd3300001572160001dca01000167a5100053420700037e33200016a3420003de7400001f82070002b6203000125b400004363300001d73040003d1321000070b210005463500002e42210000372210000037140000bb20200008b33500011e20500008931200056da600000682100001b220400001232000013fb30000086335000085321000112335000090b400002762120002c5304000386a14000013a410000b82030000242040001653700000f43070004edb030000fe2130000da3210003bcb5000010a3040001813210000d420600051d37000037732300037da5200049520600010231300048e3200000253400003a7b0400005835000028e10200031b2140001f820500031f2040000f02210000bbb230002052030000cd202000150a60000064b60000512f14000516a600002b1b310004a434000030b2050000c532500006c20400011da620004773600001ba2430001c1b4300030ab030002b03210004d43500002ccb40000006204000069a010003633130001eea020000f13360000e62140001f822100034bb02000447b2400003d3430000923200002d02050000623320000cc350000582b040000bb70400032330500028ef540002dce53000111b400001eaa630001dca030001c92040001992120003dfa510000802030001c834000007230100035830400016334100021220500018f2030001a02210001e7a62000111a6100024b2130001002210000c9b430000e12270000e8325000275b0200005932100034e30500058935000007130400051720500028f713000587205000364720000111b510003ae2170000543340003352040002bb3030001dda630000c730700028e4030000e331400003133100049b32100007f2140001c920500004f32100029b2130000de3140003e630300000b20400030ab510004be2500001ddb520000a331400012fa53000222f1300051d34000051c3400002c930400029b20600028ee03000222e540000d13340000c621600017123200028e5000003bd230000368a50000035340000090702000338a5300003e315000184304000010212000254310000386a230002e93400004f23500000bf2210004d2a630001982430002dcf130003912270000bb60600037db300004c9a620003c720500006c2120000c4325000512f400001c92210002f03400004b922700032430600002f2240000aba500002e521400002c315000090b0200022210000045b3250003822070003af20500003922100002833400031ca230001393500003103060000ba312000250b400000263130002602240000d32100000253250000053310001db204000079b230004d93300001ae2040002f3b03000189b420000b73320001afa6300002031200014f20300008f21200001f31500001e32500001a3340000af33500005a2040000e230400031ca310001db2070002f035000016db400000133230000bc2030000113210002dc10100000e33500000c3350000a533200017d204000512e5000035d30400034035100026a0000000322430002dcb0200047732100018a332000064b230001e130200013c2120004e8340000174b430004b83500000033140002a12030004303300001a022000045ab040002bd330000001325000512f5000009122100034ba620002a8350000194207000079b13000138b3000009a335000019302000111b210000822100003e5224000275b50000414a50000167704000158204000070b410000d2205000079a500005232050002e731500008a2050000a43010000d03020002193500001b8204000079b2100018da630001b6331000423320000030214000330730000188a140002f3a6400007c22500003130500008a20300020d20400029f30500028fa60000001301000089315000282b500001d02120002573030000717130001ca32400008731400001d2030000843140001bc731000188b6300042c3300002e2360000222e5300028eb0200039a30500031ca6100051210000052a370000144b30000222f14000167a6000017aa63000428b030000493500000783150003307200002dca5300007331500004934000006821500007232500022210300022bb4000028ee02000052b5300007131300041e32100007ea6000026a6130003293500001db22100016920400004fb2300047d30400016da630002863500000da370000222402000167a630002493020001b33140001b131500046db0400008632500005c2320000f134300028fb510005a33030000562040003b222400037422300007d2100002bb3600001a434300004da30000423b200003eda520003112070003ae21400011b21200031d34000019231300004d71400059b34000040d33000028e10500049eb040000cb71200015ca230002b8a2400015ba6300032622000009030200013fb2000018435000004e22100000e23000028f7030002a83040001a332400026ab03000154a630000d93210004b43400000c6204000307305000125b410004c6a620000aba410002a9a6100006230400010534200004e31600011db400003c520300004d31400034c2040001393400001aa2020002dcf320000cb31200012cb230000a73420002f3a230003e7324000222e300002392030004cc20500027e30400018f31500015eb120002c3a50000249b020000bd30400023b3040003b530400013a3040001bcb12000146a610002dcf520003822060003473040001912030000123320002f033000020a23200037622500029232300008c203000264a500003942050002dca1200031220500037db32000154b500000e124300028fa61000003b130002e4207000051304000138a6100015f2050002cc740000069b4000010db03000013b510001533400000fe20400006b2060000e0b300000cba6000036cb1400036fb0300043ca6000002333400004da620000af3430001172270000aba610004ab3300001d020400036a34000007ea42000130a610001dda500003332030004692070000193150001912210000b820200016932400012ca610001653240002082050003ca340000282a140002bc2210001abb400002b8a630002423300002ae34000056a315000071a510002d630400000a34000010cb2000048b35000002a30100027c330000185232000286303000459f31000125a63000322b400001e13430001e200000034c20500043933000043833000041d205000222a5000011da630004353400000233010001dc00000030d212000222f1000015a3140002242050000af32600042f35000000370100050a3040001c63210000ba3050005533500001e820700001430100049035000006e2040003e63040001283300001483500002a720700006a2040002653500002753020000b0b5000010fa610002f3a410004c6613000228221000338b1300028c3410000b0a60000040206000069b030000802040003a7b43000440b030003c52060002f3b610001f22070003243700000d22210001ad20400014d2230002632050001a4320000253350000079a6100034220500028ee400000abb0200004da5100006d30100036bb50000322b140002403200000fda610000a63120002943060002dc10500046aa61000459404000249350000071a2100022210100031cb43000188b2000042d21300002521500014a20300028e1000000723320002dcf53000562b040004242320000f13260002322030000cbb400002b8a600004e122100013a314000243a5300012f74000018a3010000b0b400004e730500051250000031120400015ea0300003d30300027034100004a10000051d360000259a5000051c360000449b02000477370000459a51000130a600001f82060000bbb4300023533000012132100046aa410004b12030001e920500033f332000459e520000e0a6100022730500052a3050002757500000ef2040002303600000ed60500025471000005935000006a221000141330000563221000252a5000014c3130004482040001962040003f520300001535000001534000004da610002c93050001e935100022ba63000249750000222e3200012cb21000013a420004c33040000907120005872030000cba620000fdb3000011c2120002f3a510003c5207000264a6100057730400000e3400000c9a6100017ab100004f020300021e35000003030100034e340000171215000116204000219321000003a510002a033000003431300023f3510000362050002dc401000213350000254a63000550a6000028c22100034bb320001093210002162050001c92060002fe302000150b2000003c20300045030400005c2100000af32500033135100005d32100033033000034e33000020b34000051d35000051c3500000dda60000222f43000243a6200004e2430001740000000bc2040002343510002093500003dab610000c1340000496203000406b130001533500001f930500024b22700010fa600003a7a230000aba6300037e21400016d0000003203520004a72040000ef2070001942060003243040002a034000036cb13000254b0300010ca600001670000000f23140003dfb04000019331000256221000570306000397a600000ef3240000abb5100029f37000057d22000032d23000011322100014d21200032e321000070b0100004c20300023f3500000802070000ed602000222f400004313300000cf321000144720000459f510001c2b040000182040001612210002c93140002843050000e92120003fd34000015c0000001e2b1200015b00000031e3400000e3332000069b130000013320004147230001540000001e93140002d02030002a7204000496204000070b610003b33500003a33300004ae303000064b430000f230400008020500016da62000027a300002122040001572320002dc5020000de223000459f5000034bb430000c430300002d3200000bd31200011db4200030cb4300021934000031ca600001023120002e13500001df3500000c33210001de3600001da243000179305000338b120001cc3050002ab31400007ea6100006b20400038f3300001dca15000111b410005993200003eda600001c0204000406b510000b730100004fb130000fda600003873400001440000001d43600004892200000013150001ea70300034925000030ab040000c53200004203400004643150004633150003c63120005a13500000f23240000f13350000802210002a4304000365a53000071a2300013f000000070a23000079b51000322b130000232210003266200001fb33000000c33000013a31200045b31300012c7210002dce0300037634000056db0300011c2040001ba2200000a53010004c6a5000009f313000071b610001262210002e93500003af2070004fb20700002f21300011f22500002c2120003a7b050001ea3030000e431200038521200023420500036bb300001e7a500001bca6300020a2170000e43040000cd2120000d93030000b320400005ea6200034ba1200002523200041e3400002d8350000459e5000015ba600001f220400012c321000248223000009301000090312000282b5400042c31200030cb140002d035100010320300003b3320002cc3400000f73320003ff30500005b3500002f03130001b13400003c43500003563320001e134000035e34200027e3210002c73500002c636000004020500017121400012500000047c2040000893050002dc50000036b33000046920500009a32400003132100004da640001da3500003686200000be213000331350000512e400001582210002e521600012fb300003c92040002d02040001a735000004db310000136200001ed2030000362070001e2a620000b32120001cb34000028d20300030cb030002da20300011100000047730500033d34300010f000000350a60000003b4300011e2060001dca230001c733000022730400018e315000111b610000fa2020000bb6020002dcf0300008b2040002f4204000459e300001e2b5000010632100027d2210000872230001d3a620005703040000832120004a43310004cc20300029d3500004072040002dce020004243340000593300001083200000fd00000018a3510002a3b430001afb6100030ca63000070b4000024d31200023a3500001833130000c53430001833500000653210001c2a620000193250000e122500031a3300002953600001f8203000244321000310303000243b130001bc741000567b0300006d2130001cf203000365b130000e82040002c530500013e3500002cd321000111b3100041432300006732400001c3020000ed00000039a30400045e36000052d2170000d42040003e33040001322210001e920400017aa21000095332000154b300001c1b0300007830400050d20400040134000017335000046db2300028ef0300028ef500003fa340000174a640001a4350000512e300002d7a1300008e31400033522100046820600012920500016d340000247a5100016c3610005a13300000b320200051a21600028636000016a3600001683600000423200002853610003a8204000514226000146a500000a3332000434315000167a2400046aa500004d8b4000005131400005621200019734000047e33200009b20300015f313000266204000130b3000018c34000022bb43000365a6000004931300028eb030002d721600018f2050002fb3120000eda6200031534100058030400045ab1300014f3040000793130005092160000cb0000002a3b140001eab6100004231200027837000015ca640001c2b030002753500000f132500007a2020000723240001ee73000015332100006821300003b3240000583400005632200003a7b03000459a4000014f2210003ee2060003e431400011f2240004c4a1500012233000015134000018021200029b2070000a8330000027712000052b03000150a130003822030004542030002dcf0200001135000008b303000104221000150b400002a425000021022400014d3500000302130002e031300016d74000010db040004002060004793040003d83140003332120000b500000010cb400004fb2060000fb2120004d53040000052050000b000000020a215000264b310003d53240001cc3040001443300002d43530004da2260001423600000eda600002782260000ab0000002d13400001dca0400029532500001b3130004d120300026ab040000a83210000413400002c83400003413300002df2430002f3b0400013fa52000394204000514220000138a50000254b430003c631500016536000045e35000007010100011e204000174710000174a230001393520002bd35300013c2040003c13150002a3a53000241330000138a53000282b530003f03130004c1203000512f3000001c221000247a600002972270002dce4000025f3140000023120001e820400028ef0200025a3130004ad3040003b33400000b0a620003b33150000791010002dcb030000bb60500003432400012fa6400041e3500000907030004477030002632030002082030000aba6200012921200001422100009000000029622100012ca520004002070002a73430000fc20400043a31400004db120002333400000383400004fb205000503a0500007b3210002ab32100009a3040001447300005912200001253410001213400003af20400042a21200016120700040a20400011f3600000f92040000a130200039a31500011d340000322b30000264b230002953430001dcb65000229350000028320000544a0200044730300032934000005030400007900000015c740000157217000259b32000138a6000004d712000019314000165304000254b140001cc31300049a3300003ba20400007100000007000000022133000058430400027120400010b32100033c330000111a23000200313000252b430002f920500018722100010fa530002e420300011320500051a21700027822100000d3210004793210001db3140003e52200003223300002d7a12000503b5300010da15000146a63000406a5000025e31200018e31400010ca6400021536000014a21200013634000006b2210001353500003ee20500003b30100028432100037f3300002c1b1200004e2260001bd2210000ff22100037534500037434600036bb400003de7320004883130000013240000640000002893400001bcb430004296200001c2a1400002770200050921700000520100028631300028ee500000fda520001257410004edb4300019620300032b34000000820400020520500011d7400000763210000c974000024a321000503a030000f13300002dc1000004c4a1600015ea02000414a6000050921400002b320000264a510001afb41000369305000057232000052b5000012f73000012fa1200049520400004f00000011a3500000eea51000512e2000020035000010fb300000eda1300004d00000030220400007231400012ca630002a630500059420500059420600023b312000309b0200035c3340002f420300025d3500000647040002c3a6200035a315000174b030001afa0100034737000022bb410004c4a13000254a230001942050001143300002082040001452300002fe3420003533340003523350002c37310000933210000e622400010b3400004da2270001433400003daa6000051720400012a2030000e0a230000402210001d3a5200059420400010c3400000dda510000113400000da361000010204000247a5300015f2030001083300004c4a12000243a520002603400000d03500001e93610004c42160004fb2040003e33140000e07100000802060001bca020000270000000cba13000154b4000010da230000c43130000c53300000eeb610002dd221000070a60000071a6000012422100036b3500003253240003243260004d8a2300031f3160000be3500000cbb020001dcb430001a02300003c7207000478b030003c520400001020300009e203000567a600000bba640000130000000893040003be2310001887200000c833000045e3300004e234000000a3210004d2b030000093320001452240000663210004952120001292040004dc3020000ad321000027b420000b5a5300015b703000174b140000203040000b0a530000030000000e1360000516731
  | 7 => 0x11b71000006b2100000ea0100000010000000fa61000023f3000001e70300001460300000db42000007100000013400000030a06000039f40000038a0300002b703000036100000013503000009a73000008a7300000b60200000ba7000000cb15000026b70000007a73000005106000011b43000047b70000006a23000038a2300000bb54000010506000010505000012b5400000aa6000002173000002b100000037b23000004a3000000860400000ca71000030206000027f03000007604000019a20000011205000036b53000012303000003106000035b5300001560300003a740000015a60000032101000034b02000047b40000010f4200000ab54000023b20000011606000035703000005e12000027b03000010503000039e60000027f6000003ce6000000fb43000039730000020a0300003510000001e603000011b64000005a53000010b4200003bb30000010e5300002f102000015621000037a7100001db03000005e6000002c501000004a6300003170300000eb21000036a24000011a04000020a04000012321000035a7400003b330000023100000015221000005f41000009b21000034a73000002740000003a53000004a3100002c10100003660300000f70300000a32100001120700001c703000033221000011603000033a50000000a60000038604000022b5000003da0700000cb4300001e621000002b20000025b41000002a14000001a70000010f1500000fb1400002373000003ab03000001a6400000170200000bb32000030a0700003fb6000003bb50000006a70000032a50000010b20000004a50000001602000000a02000035706000005f50000013f40000024b5100002ce32000014a60000000a64000010e60000046a03000031b53000030a0400000eb32000005a6000001bf60000039b02000044602000030b53000010f50000010320000004b7000001a60300002fb31000028b30000025b7000000db43000004a71000030604000030a0300000bb7000001e604000027100000016a7000002eb32000030207000009a61000008a2100003d221000027404000009703000033a7300002db1300001170300003ab40000009b5400000cb14000008b54000002b50000005f13000003a61000006a6000000fa63000007b15000016b60000032a61000016b50000030204000006b51000015a7000000bb53000007a05000011100000022a6000002530100000da40000027f02000017b30000015604000015724000023e20000027e12000027e61000031a74000002a7200003fb50000030a2400000ea51000030203000038603000001a7200001be60000016a30000007a21000013a60000028100000005e32000017b4000002fa6200004773000002750000001d703000019a40000017330000024b7000002bb5000001371300000da61000030221000015a5000001c603000005f52000000a7200000ab5300001570400003c10000003820300002da74000027e3200001162100000ca73000011a03000005105000021b30000018e3000002910200002bb13000005f5300000ba0200001c20300000060400003660500000fb21000017a2000003ab5000002340400001be40000028b60000004b30000004b6200002260400001e22100003ce02000003105000006603000019b70000039b4000002750300003da0400002060300000aa71000006303000023e1600003eb3000003b10000000cb7000000fb0300002ab1300000ea50000009b13000023e5000000f72100002ba74000008b13000005e42000039e50000005f40000007b43000004a60000027103000014702000006b43000041705000013f60000027f63000005406000045b4000000aa31000028b70000009a70000004b60000027e65000027f52000005e5000003a340000027e60000005b13000029b31000027e5200003f72100000f715000000b10000004a5200002cf2100002ba5100001ba5000002aa24000004b43000015324000007b7000000fb6000001c705000029720000001a60000009b51000008b51000003b43000006b10000007b1400002350200003d10000002fa03000027f61000006b54000027b4000001331300001e60600004210000002660400001ab4100000f100000028b43000025a70000002b5400002a604000017213000023102000001b5400000c71500002b313000023f12000000204000046705000005a50000004b40000000b14000023e15000036606000044a5000000da5000002a20400003ce3000000ab6100000db7000003a30300000aa6100000ab50000009a23000008a6300002f101000027e42000007a23000027f40000026b53000030605000023e43000027e63000006a7300003eb50000000a03000028a7100001b40100003eb6000002a31300003ca50000019b4000003fb30000025b01000015b03000027a63000023f1600002c100000005506000005504000039e4000003bb60000004b0100003d20700001be5200001be65000047100000024b4100000b605000016b20000013b02000001b70000018f40000027f6200003360300003570400001a704000026a7400001f102000018500000005f60000003b2100002c10300004670400000f31500003c500000005f12000004602000017b60000017a6000002a70600004060500000170400001be32000005503000031705000018e60000000a10000025a7300000aa51000002b3200001ab7000003860700003a75000002aa04000022b13000023e12000001b32000007704000005b12000001200000005e43000026603000040603000024a73000006a6100001a604000000b32000004b4200001460400003cf40000009a60000006b60000039740000023a12000030a05000002b4000002b71400000c315000021b23000003b4200003570500001b503000013500000020b43000027f64000018403000023e30000035a7100000ab21000011607000027e1500003e10000001db60000022a7400002a70400000b604000046707000002b53000005f5400001da7000001fb3100001b103000001b53000045b50000021a4000001eb1300000771500003020500001bf6300000070400003270100001bf40000045100000004a61000018e65000002b30000002a50000000b1300002a714000012704000041b7000003da0300001be64000029101000009b40000025603000009b0300001bf42000011206000021a7100001be4200000cb60000003a5100001db50000031b0500004110000003d60400000c705000022a21000018e20000020a7100000860500001c704000012703000017320000004a21000005f0300000c10000001340100002910400003da21000016a60000002a1200001fa62000023f32000010f40000005e4100002060600001ea7400001db43000001a6200003d20400000ab3000004060400000da6000001bf65000040a60000023f14000017a30000046b07000004221000007621000042a0300001cb4200000f714000023e65000027f42000000a62000013e52000013e65000023403000010e2000000510300000d10000003130500002900000002710200000c303000010a60000002a2000001be5000002231300001850100000db4100000f314000024221000027e14000030a2100000a100000027f6500002fa01000010404000037a6000001561300003b740000005e6100000310300001da71000027104000012b0300001be1200000a721000013e02000013e5000001810100000570300003362100001be63000005405000014b5000000234000002740300001bf03000018f6100000fa6000001ca0300003ce5000000da3000002bb61000000b70000002a40000023f4000000a740000010400000010e61000017a7000002800000001d603000018e6400000020200001ab3100001aa60000010f60000047b30000004b51000021b21000039e3000001ba6300000b204000018e40000004a5100000c72100000c604000020b4100000aa5000000f705000018e3200000731500001510100000ca60000033a7000000720300000ab51000039f0200004670600001be03000025a40000047330000011a05000045a6100001db4000000862100001bf62000018f60000002720000001705000010f3000000ab70000018f65000023e6400002971000001e100000015b7100000c305000023f1500002b35000000822100001aa72000024605000023104000027400000013e64000019b30000013f42000023402000013e4200000cb04000017b42000016b42000023f5300001050200003060300000770300002a607000013e1300000b702000042606000002b7000003a35000001db4100000a210000002a30000044a70000004a41000022714000010102000025100000017730000018e61000002b60000031b04000045b30000011a07000013f6500002b75000002aa7100000f604000010f62000015b43000035a7200001bf6100003934000003bb40000014703000043a60000019a7200001122100001be54000014b12000010e6500001f101000022000000040a61000039500000031704000026100000027e02000018a6100003860600000ca61000013e6000003fa61000017a13000016a73000007605000016b40000013b3200002172100000f321000012b13000024604000013e03000010e43000018f20000023e63000025b5000002710600003130400001f104000004b71000021b40000005e52000006703000005f42000021321000021000000005f5100002ba50000013e12000028b50000013e40000005e6300002a203000015a71000010f6100002060500000b703000013f0300000f30500004010000001d10000002a10000000ca7000000db30000014a73000018e50000035b7000000e10200001f00000000b704000011b53000023f13000012a7400003d60600002d603000027e43000018f5000001bf12000023b30000027340000022100000023f2000001b102000013f6200003ba61000018f21000035603000010e62000039f5000001be51000044a0200003d20300001721200001bf64000018f63000018e5400003cf30000026a65000018402000000314000001603000011a7400002670300000db60000010a6200000fb53000020a70000041627000021b7000002350000001b403000008a70000043a01000031603000006b20000027740000022b5100003fb2100002aa03000007705000025a6200003b340000000b5000002fa02000014312000038a7100000f704000033a6000000660400001b000000035a70000000603000014202000015b41000044603000018f30000023e42000007205000024a2400001231300000db2100002420400003a70300004460400003060700002262100003d62100003ce40000023a63000013f6100000f304000022b0300003fb40000013e5400000020300003810000000fa7400000cb53000023e4000001340300000bb42000025b72000025a60000002a60000004b4100001f106000019100000023f54000022a61000023f6000000ea62000012100000032a60000030100000010f32000009721000003b41000005e0300004220300002260300000da73000013f02000018e5300004470200000ab41000018f64000010f6400002333000000ca24000010e1500001b100000021a62000002b52000018103000009321000010403000027e4000001f730000001b5200000ab7100000ba73000018401000020a24000022b71000018f42000000b12000013f12000037a4000000070200000460100000221400003da0600001ea2100003a10000004470400001310200001ab5000000430100002bb6000001700000000110000000aa23000005500000009b60000002a70000018100000022a73000026a60000013e51000013f6400000540100001b10600003910000004370300000031300001eb70000033b7000003e730000036a04000018a60000000703000015000000012714000010b40000039f60000020b7000000d321000013f43000033a61000005e6500000e500000022221000021a73000041703000018e5200001da6400001bb02000046307000013f50000020a7300001a702000013000000011604000001604000036a0300001ca74000005a4100003a72100000672100003bb7000001050000001be13000046703000010e1400001fa6100002a606000010f65000009a4000001ea73000033a3100000510000003270200003f100000007221000011204000006b70000010104000009b43000008b4300003a321000017b20000007b53000010402000018f6200003ab60000006b13000010f53000017720000028b40000012b60000013e5300001bf4100002b303000009b70000001b6000000462100000b202000005502000008a6000002460300001aa6300000860300001aa5000001da73000012b5000000c70300000aa7000002271300000e101000018106000009a71000024621000007a70000008a71000047b60000007a7400001ca02000016b70000024606000008b60000005102000006a2400001bf52000005f62000013f63000031b03000010b30000020100000005e4000002bb0300000c32100001ba6200002270300000e103000024a04000036604000010e13000005e64000001605000033b5100002d605000033a51000044b5000000310200000060200001e203000030606000005e13000008705000018e31000006b03000036204000019a6300001b400000011a06000012b2100000e000000013106000018a52000027f50000007603000017a74000012b70000016a64000031303000037b03000012a6000000760600003e74000000a101000005f6500000d000000010f63000006321000025a5000003620300000f30300002660500000c000000018f4300003da05000021b42000006b50000011203000010e30000024100000015a6400000232000001bf53000002100000014a61000015a21000037603000004b3100001b105000009a5000001010600002834000001eb51000013a53000016a50000012a61000033a21000006704000044202000005e62000003b31000004b6100000a000000020604000027e0300002833000001b500000017a12000016a72000014704000009100000013f41000002b42000009303000005a62000001b42000044b70000021340000024a70000044b6000003ab70000010e42000004a72000010f20000027b02000018f32000000b42000016a4000001be43000013f32000011a25000030703000010a13000033b7100000ab60000015a73000008704000003a6200003062100001b40600001ab60000014a72000013f5200001bf50000010720000000a5000001d30300000e10600003d206000013a62000039e0200003c40300002a603000012a73000014a50000018e21000002a73000010f54000000a70000004a40000001a7300003cf50000018f51000021b60000021330000015b70000031b60000031b70000042607000000a7300000cb0300001e704000025a6100003ce65000018105000013f1300000fa65000018f52000022b70000018b20000018b51000014a7000000ab40000005f32000045b7000000fb7000000db50000024a2100001ab4300003860500000db40000037a50000011a73000020203000039404000005f6100003e330000005e54000025a31000027e50000009000000001703000015a4100000540300001a60200000770600003d60300000700000001be0200000da62000006000000015b72000015b61000023e60000018a5000003d605000020204000039e62000039e1600003660700000ca75000010f43000018e41000013105000006a5000000e703000013f5300000ba04000022a70000021100000013b61000042605000014b60000018406000028740000005f0200003f32100003c502000045b60000026a70000019b43000018a4100000fa7300001460200003a613000028a30000018b32000016b30000006100000010e32000017b54000016b5400002873000001271300000cb05000010f1200000aa7400003c102000037a70000044a6000002da7000000ea6100003cf62000022a50000005400000021b5000004610000000221200003b730000015a5100003ce6400000aa41000010f1300003ca60000025b51000015b24000025a5100003a101000013406000017b7000001e605000004101000014b4100000ca2300003ce31000005e5100001aa70000014a02000040a70000005f64000000a0400000570200004260300000ba72000005e0200002b704000013b13000012b51000000312000010e50000003101000015a6200004170600000fb05000023b4000000a34000000540200003cf6000003ab2100001db7000003cf65000005f4300002b304000011a2100002bb70000039e15000010e52000013a51000039f5200003eb4000004260400000a610000003104000005000000039e5200001ea03000010e40000010406000039e43000017a5000003d60700003fb7000000e10500001350200000400000003d20500001160500002d60400003e340000011b65000010b43000000b60000004b50000010100000017a40000037100000017b32000016b3200002da60000004100000003000000033604000025a41000039f16000032703000017b5000003ab4300001510000002bb0400002d100000023f5000000f603000039f30000011705000004a70000009a2400000aa30000008a64000005e5300000cb21000007a2500001f710000002000000047b50000006a7100000d721000001000000015b13000039b32000013100000007a0300003110000001bf02000014b3200001aa6100002a605000009b5000000c70400000000000003cf0200001272100001340200000fb15000014b70000009603000041704000016a2000000f713000015313000012b4300000f605000025b71000044703000013506000039e4200001350400003eb70000012604000021740000008b7000003940000001ea70000005f6300003310000000c30400001a70300000fb04000008100
  | 8 => 0x403000000e50000000e65000000e10000000501000000101000000f61000000e64000000f40000000e40000000e32000000f65000000b20000000e30000000e61000000a61000000f60000000f21000000f63000000e54000000402000000f30000000100000000e53000000f64000000103000000401000000f42000000000000000e52000000f62000000106000000e31000000a52000000f43000000f20000000f50000000a60000000f32000000e21000000f51000000105000000f52000000e41000000406000000b32000000500000000400000000b10000000506000000504000000f31000000502000000b31000000e42000000f54000000a50000000e43000000102000000e20000000e63000000405000000e60000000e51000000f41000000f53000000e62000000b30000000f10000000104000000505000000404000000503
  | _ => 0
def Z_I (s : ℕ) := bar 108 (Sgen 108 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 2 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 2 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 22 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 22 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 21 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 171 0 = true := (@span_join (Z_I 4) 150 0 21 h_4_0 h_4_150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_300 : span (Z_I 5) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_450 : span (Z_I 5) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_600 : span (Z_I 5) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_750 : span (Z_I 5) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_900 : span (Z_I 5) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1050 : span (Z_I 5) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1200 : span (Z_I 5) 32 1200 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1232 0 = true := (@span_join (Z_I 5) 1200 0 32 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200)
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
theorem h_6_1050 : span (Z_I 6) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1200 : span (Z_I 6) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1350 : span (Z_I 6) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1500 : span (Z_I 6) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1650 : span (Z_I 6) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1800 : span (Z_I 6) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1950 : span (Z_I 6) 150 1950 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2100 : span (Z_I 6) 150 2100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2250 : span (Z_I 6) 150 2250 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2400 : span (Z_I 6) 150 2400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2550 : span (Z_I 6) 150 2550 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2700 : span (Z_I 6) 36 2700 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2736 0 = true := (@span_join (Z_I 6) 2700 0 36 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700)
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
theorem h_7_900 : span (Z_I 7) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1050 : span (Z_I 7) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1200 : span (Z_I 7) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1350 : span (Z_I 7) 101 1350 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1451 0 = true := (@span_join (Z_I 7) 1350 0 101 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 73 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 73 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544788901997304019098892500992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 108 9 (fun x : Fin 7 → Bool => (340277174544788901997304019098892500992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (52 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544788901997304019098892500992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 14], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [13, 15]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544788901997304019098892500992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107659__k10

theorem PEqualNP.Outside.V_meta_107659__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544788901997304019098892500992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544788901997304019098892500992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107659__k10.upper, PEqualNP.Outside.V_meta_107659__k10.lower⟩
