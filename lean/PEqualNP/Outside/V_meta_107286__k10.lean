import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107286__k10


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

def rows_I : List ℕ := [5, 6, 7, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 17, 17, 18, 18, 19, 19, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 33, 33, 34, 34, 35, 35, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 52, 52, 52, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 76, 80, 80, 80, 84, 84, 84, 96, 96, 96, 100, 100, 100, 112, 112, 112, 116, 116, 116, 69, 70, 71, 28, 44, 29, 45, 77, 30, 46, 78, 31, 47, 79, 49, 81, 50, 82, 51, 83, 28, 29, 53, 85, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 49, 97, 50, 98, 51, 99, 44, 45, 53, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 49, 50, 56, 53, 54, 60, 69, 81, 97, 70, 82, 98, 71, 83, 99, 69, 70, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 77, 78, 92, 108, 81, 82, 88, 85, 86, 92, 97, 98, 104, 101, 102, 108, 113, 114, 120, 117, 118, 124]
def xs_I : List ℕ := [0x2492478e3c7278e38ecf8e38ecf8e50000038e1c7038e38ecf8e38ecf8e5, 0x49248bf05f84bf03f0f3f03f0f3f06000003f01f803f03f0f3f03f0f3f06, 0xe38e3c92649e0927ff00927ff03fffe38e3c00600e0003ff00003ff03fff, 0x92493fff80093ffc9303ffc9303ff800003fff80003ffc0003ffc0003ff8, 0xfc0fd124892fd2492457ffffffc928fc0fc000000fc0000003ffffffc000, 0xfff02249124ffffffffd2492455250fff00000000ffffffffc0000000000, 0xfffffffffff0249248aa49248aa487fffffffffff0000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x10
  | 5 => 0x138
  | 6 => 0x4ad
  | 7 => 0x35d
  | 8 => 0x43
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xfbde324cf319677ae2ab2319bc107438a30a4e4d93e457b88e5cd4d478aef602696b763657cde5913613a6fd284b08eb141cb48a0f22362d0eb8a32d0d4e0131
  | 5 => 0xff13d675fe9650e7fe863527fe332a4dfcf5c4d9fcdce9ddfc76a36efbc01dc8fbbd87a4fad5faddfa8779c2fa531e66f936abe0f85a6f28f771083ef5587687f5311504f4000d66f3637587f3516a22f2ec0c60f2ae47c4f1f8f298f13dc369f137b261f0b66864ee603079eb6b876de759d799e72d630be61cd541e5361cd6e4c178efe4368fc3e424bf37e36db47ce2ab2319e2877625e113608be0c55823e026fa94e004b8a0df9a21bcde5ef98ddce86c33dcd97495dca78cd5dc8e5825dadcd7f3d9dac6d2d937d8a1d8c7c7e1d7e78ef0d73ade9fd66a4766d60d6b52d5fc9585d5ea0d2ed527f93cd50e1bf1d38c2aa1d27ce357d10eedd4d05558b9cfaf9de9ccbcee78cc2218e5caa31488c91ed435c88f0b39c86003c4c82831b9c77ec62dc6da229bc6cac157c63734b5c490be8dc35f0062c2eef352c2b46a10c1785fdac149caa3c0df52b2be4651c8be3174dcbd24288abd170384bc15d854bb8753b3bb563623bb42916dbb40491fbb069e1fba26c402b97828d3b93a17e8b79221a5b540c91fb4c3b65bb398d8e9b34f3bdcb3203ba0b1912afcb06755abb04f6632af2272d0aedbd624aea6515cae420d5bad78734aad0af88eac50b4d2aa23afbaa9f436f6a80d334ca79ab279a7202f52a5d938dca5cc9274a5a193eea45c149ba32df07ba22d6365a0592e699f7dbd369db857689cef75249ceb83519c7633669b6620649903a81798518f6a96ee725896bd463e94656c96945fe5b9943e16489367898793502a089277c0aa92287df1915253c88fdaddf88fa027588f574f848f0d17cb8e039bb58cd315018c5c529c8c2e34da8c1208bc8a9935d288ab471787b0cbdf87576a7586b42348865943048557cfdc85355fe484e0c74d83e7f05483aa6e7c835cba7b82cf988482033644806b03c77ff0921b7f5fc0397e52da4d7d7ada3e7ce93d417c90156c7b55860278aef60278a4a096788316d97833a34e773eb9437649140f75b6505675762105754dbc28750202d073a9f6ac7053c3776f14dad06edeb7b46b8b48cc69c683836714685e66d916f9659ccf5d64ef9f726305c75c61e38f65606ff42b5f49af6f5ec1cd955cd90d0a5c3b079e5aca80e65957f9c458e0bdf158827b635835941757ddb890577f86bf5729570c57102a0c5688e1685668591254d8d1565453235352cfc651524e65d3523b4b9651747ef150c4de425019025d4f85b40d4eb704c34c0a41dc4be18baa4bba43e14acd6a554a8b898047ff38c2461872c345763abc44c543b643d3101f42cbabca42a02413425487bb422bbfc04063fe59403250144028d25b3f7e5d263ec161833ea58e473ea2bbb43d8371ac3bdf70ac39ebde1538d395573849142336dda93b367bac27363d956a35a2062f3578b60c349082cb302186732f0d55422f0094c82ec4cf952e85da582cf81f832c6188872bde54862b8d7d872b0b0d922a4dd2fd2900d01428a177792655bf4725f15ef724ef72632470051322af54da211507451fa8ab511dbeeb981d4ec9ed1bd50f701bb093e81afb3e8719b6d565195f2c06188e978617e2c73317a2905f1714882c14537273136e19941158e3d50fb7c1f20fa17da80f58d2e30f44cfc80f22362d0db8c7230d697bae0bdd16c00bcf46120bba233f0afedd3f08f1521908ab1ba606019e7f05228d650496c7b403a7919d0369df7b032cd4730315878302b24530024dbc86022337930203be1000a94a01
  | 6 => 0xffe3271eff9b797eff80ec06ff54ecb2ff42e30bff2723c4ff1e47c0feccb4fefec03307fe967604fe943fc7fe56d7dafe332a4dfdd6a172fd8ae255fd168f2dfcede6fcfcd1b0bbfcce3efbfcb10ab4fc7a8806fc619729fc5bc19afbe7a339fbad3c53fb9071acfb14215cfa98b39dfa8ee60efa7707eafa4caa4cfa38a8f6f9d9be8af98536b7f94c475ff8da1e92f8d92d01f887fb40f86a9d33f868e203f7cd0fedf7669343f7643283f7352c6cf72e384cf68040b1f66f0efaf65b8084f641a42df610f494f5b344d2f58ca696f57f183af562ce06f519f4c1f482926ef481b752f46d1eeaf46136cff453fed6f4533aa8f41e6ea6f4000d66f378451ff35c0df5f3516a22f2d6f0b3f2c18f6cf2a33f23f24ea68cf1818372f1790953f13dc369f137b261f1184dbbf10a7df9f0406634f0122132eff58abbefe43a42efd85849efce5b09ef590959ef4634d6ef2951f4eeeda319eecb5231ee6f8b05ee6e7952ee14aafaee08a7ebedf4775eedf1059eedd5ae1eedcf5347ed5e715aed19b618ed0ca35aeccf17c4ec7c5aaeec6326fcebebeb29ebe05c01eba7dd08eb8da89beb62d866eb222b97eaf0409fea8ab3f7ea88a471ea683ab1ea348444e9db414fe9bbb557e9a1cf32e9940ea0e98f5f6ae973864ae971f4a7e96f7843e9685420e9302480e8ce8fe1e8cdbf99e863d163e809a7b5e7d12dcae7bf49f0e7b1765de791d59de7783eaae75fcbe3e75e508be6085eaee5f1e3e9e5f0f618e5c23d2be5a5e6dee5a1828de53a3f6fe5361cd6e5278161e5087195e4f6b970e4d34fe3e4ac97cee4852968e3d8de82e3c605c6e3b6f34ee38cd0a4e37e5e5be315b1c6e2f785a3e2ee922ee2446dd1e241a75ce1c231fbe1bf3be9e0dd0de3e0b3e461e0374c2fdfa5ef76dfa4d589df9a21bcdf94cf6ddf0424cddef65a5bdeecb8e2dec57119de81d1cfde5ef98dde136ff1ddc1a2b6ddb291b0dd9bcbb8dd4a4070dd3904fddcd97495dcb1987edcab0ffedca0449bdc9eac01dc8e5825dc1b7305dbf4f850db61d824db0a65fadafcc190dae5c145dae4b856da98db37da88fd3dda8134ebda72996cd9af7935d9411b66d9402885d937d8a1d908fb99d8ddbe69d881172ed7d070eed7917c2ed73462c2d6de3d57d6dd7bbed6c76017d67d2f53d605ca19d5ece9c6d5ea0d2ed58a1be1d581fdbdd55fb4f3d537268dd50c3d6dd4d0be2ad41d7c62d36f2b91d352658cd337719fd333ff93d2c2d508d2b19e1bd2310d5ed21cf840d2150de3d20591ead1e20026d1ade8ecd185f1ebd1271a5dd120a7fed102b32fd0a260cfd064bceacfa2d8d0cf55b475cf3d82fdceea9de4ce52e046ce2725a9cdde526acdd39758cd43b0f1cd34e069cd34bf99cd244173cd221307cd1b0cb2cd01c30accf70b4dccdc7503ccd26627cc02f804cbdec28fcbb37b9ccb7f0b38cb54415bcb4d9b3dcb24333acaff9622ca745a98ca583cc2ca0d3d97c9fe6952c9e8d673c9abb441c948c2a2c93e25bac8b48b1bc88f0b39c883e344c86003c4c8395decc7986c4ac770d31ec744b07fc72890bcc6da229bc6ce17eec69dab1ec66bd5efc627d113c5db2ba1c5678791c4cbd2d0c3afba15c2ad61c1c29a401ec28b366cc23afe36c1f0a5ffc1cffccdc1c10292c1910790c15f7328c10b624fc0f726bcc04fc7b4c0466211c026ac4abfdf0caebf7494e1bf135c41befef7f7bee9d2a3bede292abeb3e003beafd928be98aabfbe163acabe13fb59bddbbb06bdc5fdc7bdbfbd03bd9a9d6fbd664f64bd1b552dbcf65ec1bc83ed43bc1f1ee8bbc42c79bbbf5144bb7d7e8fbb3bd814baf5f5babae917f0bae7b93fbae35522ba6b8945ba543868b9cffa0ab9a6a9e7b99a2edab960ec7fb90e6be9b8fc8c2fb8e5859cb8bda709b89399c1b881de60b85bdcc0b84dce33b83651cdb7e64a8cb7b26f58b77fff02b77db1deb77b324bb776c756b742af30b70c591bb6e55ca4b6d8bd91b6910bc0b6687fb2b5f4e9b3b5da7a32b5c67300b5bf3302b540c91fb53cc397b5169854b49dde36b48975beb4634711b44b614ab420347db3fe585eb3ee7306b3ce5232b3bc3b9cb3b9cfcfb399dc25b3644623b3203ba0b2e28f5bb2b3d889b1a705ddb158f5bab14d0708b11995e0b117b2dbb0f4ed30b0e5e501b08fc8dab059f725b021be9ab00e0352afd5139fafbc611dafbb7162aefcd2b3ae7a39d7ae4f6899adf48f76ad78734aad714c31ad0af88ead0494e7ac64171eac4998f4ac2b5a36ac1aaba8ab872114ab6a2349aaede5f4aaadbd97aa85512caa22d32fa99dad60a95a4f73a9128643a909112fa8eb966da85f81e1a84b2207a78965e4a70ac5c5a6f26c18a6eb63aba64e9d4ea6213d06a5b4b346a55a9ab4a53a956ea50b7338a4f29d21a4dc9672a4d70c9fa4b118e3a47f602aa43ca269a43281dba3ab74a9a3a30ff5a3a1d63fa39ce032a30fe56ea2e6954ba2d730aca2c77ab2a2c2ef2aa2acaae0a24ffd00a23a797ea23147fda22d6365a208aba4a1f8c44aa186ab8ea1837c42a0fa4edda0ed9459a0e976aea074a8e6a02210359fde87c39f826dc89f7d94e69f6ff7889f5eb7319efd1a849ee9d9b89ee843f89eab65219e42e7ca9e0a0a779df793889df431be9d8ee1229d7d83319cbbef929bb648de9a9c51439a40677499f65b0b99a33ee1995bdc409903a81798fb5cc698d483fe98ccdabb98a74012989a13e3988606d49872100f9857dea198163c0c980acece980abf5997a1f4ec975910c896ee725896b2bed596872f7396750cb39654dc8e963801ab962027b195fc7b2995f8b28095bf702095bd72689579a3859558e9be952e64cb95104d7094e1a940946f00f99443789c9432ac1193f9f74f93de5b2d937948879343a10b930c7b14930aafc892eff05f92df855e9252febc922f890e921f03b29203dd4491f0315b91a6797a91a17e24915253c8913e578a909dfc0f905c7b0d8ff32ee48fef90868fd480a88f698ce58f5cb4f58f5aa4758f3424488f2027328f1d1ddc8eec27c58ec8b4e18e4eb1778e4c53e48e4b732c8db35ea98d8204bd8d5e4ba38cde0c598c5969198c2f82e08bd4379b8bb84a988b7d81998b66baff8ad556c28ab94b4c8ab1a0ae8a3dafdb8a25d52189c1bb748994d6b2891f7f95891e7327891e316088d8d54888637206883c4241882d072287a21048875ea37c875ac84e8740db50872de7db870b3aa386c6c92586bc6e9e867c9ae48673e42b865c975f86464988861b3cc785f7399d85dbcfd485bddef685b9750185989cec85355fe484ee223584e1954884e0c74d84a4f64484858536846c332f844bba758448f0a68442df9e840caba883f84d8783aa6e7c8326a3e782d9613d82611e2d818be9b48136f7b380e1e9c480d83e9880bae5c080a6e99780915605808e38f680400f3580277694802008ca801f74127ff0921b7f525a7b7f2686a57ed66be77e76b4aa7de424867dd1caef7dafd1c77d2a2cb97c6c1bae7c44e81d7c1a4ab67bfcf7c77bc4b2997b6e84a77b1d88317afa259d7a8069547a7a83f47a77ec757a5c7af07a4139ca7a3890487a1047ff79f9c34f79d24b6779c86b4779a5a246795f7d1c78ffb6fa78c4d6eb78b3439878a54dc3788316d97857d4b1784e47527833a34e782e0146781a1aee77d462d677c82d5477c1681e77b9398377a1cced777f5e027741bd00772f56b57720ed5876f6515776d6f0e5768b6fd0767ae8cf7678e1b9764a8dc37649140f762fbabf75ed7aef75b65056759c1a1d757e24ff756bb7497565a6417564dd8d753bb79e74de65647491c41074590d12741e8dc8740a829773d08560735c074b72afeefc7275f9b8725477ed721edcc571a42d40716a26ca713ffa307128a54d70d6d83e709ab3b27053c3776ff399706fa7594a6f9985626f7b115e6f5b22fc6f0bb6d86ec8514c6e59daad6df2b4436d7fd34b6d4ef9f76d4e3e686d367caa6cef8a4b6ce7d3ee6ce5f40f6cce6c366c4305de6bd2f51e6ba109916b00ae166ab5c2266a460bdc6a1c57d969effb9769e628dd69c692e769c683836982d939696410b66929d5106907c2c268f53a6b68e42ec1683326796819492e680c2e7667532047673795d366e7a4cd664ef0eb65f17d1d65c6523e658810946560af3d655ba0a064ae964563c8159c638c812b637ca3b76347636063283471630b0f8362c6240d62c21e5b62a939d0628ced6d623527cd620e4a0361f5e85761c6645b616f2152616decaa613f505c612012c26107687560bf496660bc4c0560940411608f634560870229605501bf603e57835fd632155f95f8f85f7995515f2d46225f2b242b5ef26c155eaba2ad5ea591a55e71cc6a5e16b8e55e09070f5d7167dd5d65cc815d261d6b5ca22a3a5c810db15c2483915c0f28755bbfb4ea5b95969c5b335ef65af0eafd5ad4d5445aa461405a2a56965a18010e5a095bd159e54fd8596fe6e9594261f2592ef51959285197590ce19558f0873458d328d3585a5c7658122a8157f17db656f66d2656f2152a56e9f65456cf4e055667e42d55fe836b55fa208f55f9347d55c707bd557eed1155449f9754c8ce3b54838d1754532353540b944353ca4b5a53a24fd153361c2652c6316a52a3fc1a5265b06f5263ebf951f38858519b9ae15183157f5173fbb9515d6e70513ca21950f3cc0650be601050aaebcb505bc0105049a69b4f798c0f4f5474374f3b81c74f2105914efa7e704edaf19d4e9280f04e8c61c54e4dbeaa4e4b765c4e11cb5c4dc45bf24da276064d5decde4d1a4c7c4d0ab6324d0801004cca4e2d4cbcff194c8df7a44c8356104c6e44764c1d79cf4befd5a94bccd8d14bbf4f2b4b08167b4a9d4ee24a6a518e4a60db914a4753d949ff758149ff1c9649fc37694980961b49751405495549424954b0ca492f786448fee396485cf5a348560509482a79d14826561847cee39847bb2a94479e3bb44793f24346f47c5d46bcf9b246a5b7e546a40626469122aa468adf0c467fc5cc466b9745464a4ee9462b68dd460fa462457cd6ef44699a324452ad9e44233485442310cd43d261bd43c6c2bd4357ec7243536f97430033a142cb55b442a0241342546703422da00d421f9b4541ee965441d9350741806b0f416c6d3e416876d3414d3a98413dc09c41393dbe412d1f3f4123765540fa9cb84083a087406d3243406c141a3fca0e793f95aeb93f75aa363f5be20f3f54f47a3ed5c2533ecdbe683ea0e9983e3ff6023e13e7643dfc6f9d3dad77aa3da448493d76b2193d2bb4fc3d2a3a1f3cff64333cf22d383c377d183bd512573ba789093b9e2f0b3b6a1a7c3aafca963a7f58da3a2b5c8f3a1501fc39d4a73b399763d1397e92ba396ebcff3918af06391488d438e4661938bfd08038acc12b38836710387ede303863720e3853a2593843dac037f9456037d603093788cf72374e2f80369cb507363d956a3630c7473627360536116ce035fcea7d35cde30835a2062f3578b60c344801df342ec80a342807b63392c8bd3288ea73327e984c31e8941131b1255031ae127131a6672a3171e26e314454783138ec6e30d41e5230c9b79730bceb4730097dd22fe0eb492faa7f452fa180d72f71348c2e2167f72cf320782c1313632c12bced2c0ed5542bc20b9c2b90b9262b8d7d872b5cbca72b0fd9cc2a0e21f829f99f9529e8c98e29c8737b29bb2d9527e5f5cc277099d3276b12f6274943852720dcb4271fb12026f0a9ab2672b6c42671a30f264370a2263eb751262107ad25dad6fd2582ede72560cb23250d08c324f6eb9424e431c524b2b15c249e6b7d245d810523ab9af4238402ca233b97c4233a7971232b21002321b7c62300cf972300644b22aea863222c856221c1871e21af0b96219eb14c217c724e215f93a721383081210abdcf208e1ae4205c26402059db98202096801ffe28581ffb38a61ff1e0671f74cf3a1f677fd91f442e9a1f3962171f1d35f91f02ca831eb5c85c1e6706b81e07eb311e043c251df1c9e11dc983d91da4630f1d7c43841d319bf71d20afae1d170f6e1ce83f3c1ca8943b1c91d25f1c6d500c1c6c8c161c331f7a1c31a8c61bec1f5a1bdbab911bb674541bb093e81b2aacf71b1c66381af990e21ae6528e1a78d7d21a6297b219bf5085197f7ce0196470411915773817ebf48a178e67031737c95b16f31d9116e420fd16a96eaf16a5859d1667e7b816542a1715dac5c115d730d615a8668a15963bca1593194d158047a815348af41458a6481437594213d16f0613c6932b13a2a6d3139563b313802a2f131041bb12fbbf5812a79e83124f669c11db1ad711b2db201146970c1102333510e05cd610b3bae010604800100b13d60ff46a7e0f9e0a6c0f7a2ef90ee664710ede29aa0ec5910e0e91a3e50e6776760e60b33f0e045d260d76341e0d6fe5530d5c97ee0cc5caa20bba233f0bafcdd30b9b9e750b8e44160b5fcf950b3ed08b0a1d302e09f71a9709f1e872096db90b096c1f70096353c40954414c0937eb75090ebb2d08814e42085e3edb07fe55ae07d8625c078a9549077a7e6707084f3e06e67bf8069cfe2d0671875b06075cfc0483912e04784aa7047672810470d3ff045c519c0421df60041e85fb04037e8703cd52c10376950b032cd47302e3ffd70220080d0203b49501be2a69019adb380116d15800eeb8fd
  | 7 => 0xfffab783fff30126ff5e109afea877cffdf65f22fdc0ef5efd278511fcd1c01ffcd1b0bbfcce3efbfc8e0671fc5bc19afc0256b1fbef5bf9fbba3323fbad3c53fb213de8f9f2d205f95a1e23f86bdc75f866cdd8f7b9c37df7352c6cf697ae63f687d0eff6826bc8f66f0efaf63361a9f5cd4b93f5b46708f59ae661f57f183af56dee0bf5405505f519773bf501158ff4d19193f49bc71af47a4e8af44a7d94f39f3149f39a907df3602ef7f34984bbf3067c2bf2d6f0b3f2c18f6cf2a12630f284c289f1fd994df121e61df1143447f07c9515f0165c38efad5772ef2fb0c9eecae222ee4fc903ee461dd7edfc1835edec9146ede0027ced3583ceec3a2251ec180ecdebfd5814eb1d57b9ea019a5ee9fd4262e9f5238ce9db414fe9d9faede9731165e8dc8a20e8d234f5e88a1a49e7e86333e7d3fb73e7b1765de75e508be7364a86e716c17be6d57892e6ad7d09e5d15ea2e5c23d2be570dda7e56d4437e5424215e4feb590e4c1f7ece4a9fd50e4a6c819e482f59ae47f28f1e3fef93ee25fa16fe236faeae1978efde0ada33ee0691a16e02579b4dfc2572cdfa5ef76df28a707deca7c63deadd96fdd757ec6dd6c08c9dc8bc353dc80413ddc60767adc5fde02dc401e5cdbf4f850db6822dbdb35a709db318350dafcc190dac8f294dac657ccdaa968ecda9f1f7bd9ffa995d9ace0ecd9960c44d98af304d976c47dd9557c21d75ddad6d6f42545d6dd8ef5d65e9ccfd60b60d9d5d682ecd52ac87dd4f9c38cd4e4623fd4d0be2ad48b9847d4779a76d473a40bd4446af6d42ea38dd3826812d3774152d2d53bb1d2a0dbf1d28a9079d26021b2d21c7584d20591ead1e0ef8bd1d069e1d1ac16d0d0b8a4e2d081df51d04b6daad0356757cee03f8fcead2f9bcea95c43ce01e350cdc2e0fecd43b0f1ccf134b6cca29109cc4fd3a2cc1fb60ccb8e9448cb8a0b68cb76e64ecb6e9f46cb5ecf91cae13041ca93fcaaca745a98c948c2a2c93bf47fc883e344c744b07fc73334eec69df5f5c61c8a2fc58009c0c4f3c149c4bc5288c4b93fa9c49a07f5c44f81b0c42f32e7c3c3a294c303b62ec2eccc50c2ec1881c2acae0fc1e4e766c1db6b85c03410a9bffe4db0bf7494e1bf1e409bbf1dea25befef7f7becd38d4be98aabfbcf3f6c6bcc25376bcacd20bbb7d7e8fbb105545baf5f5babaf12304ba2c09ecb99a2edab98b590eb97cd047b94e9ddab92c34e5b8e60435b80218ccb7e64a8cb7bdde94b77db1deb73719e2b6e55ca4b6b6c82cb6910bc0b68f3002b646c4fcb5bf3302b58a99acb5724853b537b29ab4ccb456b4a9de84b48975beb4879f86b3b9cfcfb36508d0b32bc3b8b328f078b3095590b2e28f5bb24f5bd2b20df7bbb1a705ddb17233f0b117b2dbb0fcf719b0e5e501b08770bcb0223ca6aff36c74afb3c173af9cff97af77b94eaf5c7593af3e4cb2af3cd5feaef74c92ae279370add9f359ad038df8ac8aaa18ac64171eac43a192abfb188fab1b56e9aa99943baa42f693aa22d32fa9ef4e35a95f574fa8b393c2a8a16902a89e4685a763d380a742867aa6add40ba6a090eba6758c91a5ecbd6fa5aa6629a55a93d4a4f29d21a4be0858a451c444a40d606da3eb8a0ea3a1d63fa316410ea2d730aca2c77ab2a2a937a4a2855c31a23147fda1f191a9a1e956e2a1d016cca1aa375fa172a3aea0fa4edda0816156a07b128ba05f9ca1a02210359fd0f7da9f4a5a139eb233b79e6afccd9df431be9dc1b3689dad70bb9d46b2e99cfd15aa9c78e6439c4318ad9b696c139b0982e69a95c2819a137c7699f65b0b99f1a93099a82b65978ebe6697819fb9977c013797677ed4972d0c9896ee7258967d5a7795ef2d0f94c957a194a6087093f9e63593de5b2d92ee545b92e28c1e92a6a6bb928c1943926019ef924e1048922974fd9203dd4491f0315b91d7e23b919f6d04913e578a90f3be7d90960f928ff914398f85b5438f66eed78f2027328eea518d8eb869908e9b9ee98e68220b8e4c53e48db35ea98daee4cb8da3e0da8d9a134b8d43d6338cf401918c9063f48c57749c8be45a3e8bd908d48bd10e9b8b93287d8aea22c38a71c0808a4059a98a396589899f8805898b6dee8897d3d3888a4577886dfb43882d072287a21048875f2c13875e67e5872de7db87299be3870b3aa386ed5c1f8683725c86673b32865c975f85e21df085c8cf1385989cec848cb0af8448f0a68442df9e8415ab36834b937182d988468264369682347f3181d67f6e817ab8428179a68f81220dd8811fd8378113d52880fc32db80e1e9c480d83e98808e38f68089b57a8024e3558017d0977fdb30337fbd45db7eeb893e7eb30a457e6e05a37d93d1ae7ce66e8c7cacfc6f7c9a8ca77c7d21e47c73815d7c6c1bae7c3b51bd7b6efea07b63204c7b14d4f27adc5b077aca772d7abca39a7a9d02da7a7a83f47a33a9e17a10492c79c86b4779ad0c1a78cd6a6878b1141b7832ae9e77d462d677c1681e77b7c50b7704e49376e40bbf76898b987602b2e0754f9b0e74ca69267342796c72b11cb3725477ed71ca30db718cff0c716a26ca713ffa3070c66a9570bdbeed70a6f8f570556dad6fab71d86fa9d93e6f9985626f08ba776f00258d6e09352f6e07eecd6da408746d942a7a6d7dc6a96c1428d66bdf6a3d69f0310b69effb9769e8a8fb69c9a0de691b1b9768f8170368f53a6b6895491e688d2afa687c99b9680c2e7667dbeb6767cbb68966429edc65ce02456528257d65203b206510bf2764ed2d6364ae964564a30bb06432479a63d3e35663ad8e0c639becc4636fea2762ecf77e62ae060d624d4ba3615e0d83613f505c613252e660e97fa760940411605501bf604ede2e6044cff7603fecd6602f6eb0602d40446022ec30600cf0475fe7a2405f2ab5705f0e25415ebea8d95e8a38755e2f60775e0ac35f5e09070f5d261d6b5d186ad45ce04b1f5cce4e645cb6e17e5bbfb8585b4d79ba5b448b295a4fddbc59e54fd858feb20a5872b4ce58122a815806382357d7000d5749209356bae752563385ca557eed11551f55a154fbd33c54e1187a546aa06554168f8c535af4f153301c6f52c6316a527fc21e51bf0d405171a4d1511f289650e6e84350d12b045049a69b5026826a4f8f1a804f5474374f2a4c254ecf59b64eca7e814e88abcc4e4705514e0122f74df4452d4df2e67c4dee825f4da276064d5f65a54d3491e34d13ceba4ca55c174c1d79cf4c1999264bf0b2d94bc8d4464b72a45f4b417f0a4abd9c954a88df1b4a17865849f089e1499c38fd4973acef4962d794490016f048e5a76f48dee2a248d1a03d48ca603f486aa0d44847f0d44829b13d476e744e46c768d9462b68dd45edbc9844b2331a446422f7445834454424c31d44001a6d43a288c1439af617432cebd7423e9d6e41ee965441856714415a95d640ffbcb3406c141a3fab726f3f95aeb93f73712e3f3687733f25d8e53f23e99a3ed5c2533e924e513e7550863dc822ba3db2d6153dad77aa3d907e693d2bb4fc3ca8da9d3c657cb03c1db3803c143e6c3baba5be3b6aaf1e3b564f443b1350843abeffa03ab190353a9493213a15f30239fd995539f690e839ed26e239d4a73b3959ca8b392c6a4338bfe083387ede303816a07537fdca5e37e7c3af37e239dc378a8d673773b62d3747cfa6373daf183710833b36ad037c35d4f9bd3545a6bb353c753a353b58653513d8e13503f18734b28fc33491d8cb348ea97f3462378d34057c1a33f4a3eb332d3d72328d9b053288c223327b24c5320847c131b6925e31b1c02f314e15073144547830ff5efb3088b06e2e2167f72da77e802ce274252c67097d2c0ed5542bdfb13b2ba541202b9134112b2169492b15ec962b133c052a20c9a72a0e21f829f99f9529209101290eb8d82907a8662903dfbd28eb5dd328ca9d5d2863d4fe281b7aad27ecd67d27cfca1f274ea5d927080e1e2705248c26e9886a265f3bdd2615dd0525fb1d9c255e2bf9252842bd24fb5e9824eb912224b1a6b7245d810524533be82450041523feeb042367a84a232d124622fe5c2122dfade52274ba222265d1b2223f518522284b192222259e21f7f26821f7550221d680d5217c724e215781212156a06920be8be6208d31fa20506e9f1f14e5211edf64d81ec377d51e88aed61e71e83c1e6f63f21de083ff1dc478891dbccdeb1d7c43841d2b787c1ccce8b11c31a8c61c295e9d1b38345f1b1c66381a69d0b91a39151819d1f66219c79bdb197f7ce0197f1168195176c51948257019266a0418e6fd1118a3ca29180c4f0d17f94f7217ecc28517ebf48a17b023811790b27317107ffe16822e081631d124161e253b14d02fd713ed170113e36bd513c612fd13b216d4139c8342134b3c721332a3d1132b3607132aa14f12fbbf58127a47c412607c65124f669c1231b3e211e15289110fb58310dcf82c10baff0410781495103559f60f9f27410f50155a0e79b1e40e682e210e28b56e0e0552da0d8fef790d85b1310d5c97ee0d1b753c0d04f08c0cdd78a40cd398840cc5caa20c5afb020c0ae4370bd004280bbe70d50b6301ee0b6211020b5bdbbb0b59748f0b3ed08b0adf90130ad35a910ac466c00aacfa2a0a017e9409e21e2209c690cc0986160c096c1f70093ae7fc08afa87a08700aca0846e4db07e992a107643a4f0715afd4066734880601dcdd055fa52a052a0a02050fdda405063278045c519c044b276d0445ddb702b2868702863e9b026650390216e41501d37e89019adb38016507ea014c3a7100fde180009a0f8e008b0088005a273400596ba50041a9e7
  | 8 => 0xf7b9c37df44a7d94f39f3149f3602ef7f1143447eb1d57b9e88a1a49e5d15ea2e25fa16fe0ada33edf28a707d4f9c38cd3774152d2a0dbf1d1e0ef8bd0b8a4e2cb8a0b68c44f81b0b08770bcaf3cd5feae279370a6758c91a55a93d49fd0f7da97677ed496ee725894a608708eb869908a4059a9888a45777ce66e8c7abca39a78cd6a6872b11cb36f00258d67dbeb67604ede2e5a4fddbc527fc21e4e88abcc4ca55c174a88df1b499c38fd48ca603f45edbc9844b2331a37fdca5e36ad037c353c753a34057c1a332d3d7230ff5efb29f99f952157812120be8be61b38345f1b1c66381a39151818a3ca2913ed170113e36bd5107814950d85b1310cd398840adf9013045c519c044b276d
  | 9 => 0x29f99f95
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x2233100001a33200000331200004d31300004b330000014a210000b930500000f33200001233200008130300005b35300004032500002930500000231300003933200002c350
  | 5 => 0x2a035400029c3430000d133000002c30600009e23200002bb320000ae3150000c323200028d35400002ba0300020e3030002873130000522050000a12050000a1206000222a5100027334100004821000031eb010001af3230002643540001963620000c135000002c32100005a31300048820400030230400023f34300012d20600009020400001332100005f22100026221500021634300002530400000335000020a33200026221400013f35000015331300006e3320000aa2310000dc30100000021300003e35000008b30200003333000002c30400020aa120001e23430000ec3010001163620001863500001742060000343300002a33400001d23540000c83210001cf3540001ce34300015d3400001c634300009c2300000413040004a130300016d3030001a53430001002320000a831500000e30300003b21000019434100025f7310000ab301000420a1300018b343000420a120001ab3400000cc2150003e6a030001763540001a034000040031300036f34000016735400013f3040002a333000015e34100015b3430003a131600015935400015835400015735400003332100014d3420001212040001463130000303020001212060000033400003e933000006b3600000453030000db6100001fb2030001193410003ef20300027b360000112354000033320000029301000106343000222b010000f93540001742040003903400000f03410000702040002402060000e635400003e30400004f20100002636000002ba150000cf31400003431200003b23200039e3030003ee33000049f2600000133340000b63430000002120000b13430000ae3430000ad3430000ac3540000a83430000dd3430000a23430003e133000004e30100003c33000012d2040004452100000c32150000c13600000c321400008131400000336000007e34100007634300003e3600000d934000006134300006034100001b31200015d36000002031200001d3010000593430000193010000553540000533430002c02100000ec20400000b3010000882210000bf33000024020500003934300008934300003135400002b33200002a3430000283210000263320000a120400001f32100005921200001c3340000c13400002eba130001a83300000d23200000053430003b231200006a34000001b30200042630300020733600048d20400025533000038334000018634000014230400025823100005220600038335000020336100013f3600003ab3400000b23050001ff34300015d3500004892140000992060002ac2610004413300000002320001ec36200016920300015330300034d30400010d3030000c43040002622320000992040001a231600010b3040001ec34300005630300027a36100038c3400001b12210002e821000019f240000410304000007b020003e232400016e3160001863600000232020001ba34300016532600012920300002ba020003ab36000008820300021d34000012d20500030633100047a2060002492410003b032400007b22300009920500016e33200036e3040000db0000000d50000000d40000001f43310000ec23100006630400047a20500021fb5100012120500005d3040001f43300003493400000322100003743430002b92260003a230400027e31000033d3510000322430000522040001c52030002b723200012a3400001493310002a33500001e32210002153320000343200002553620000c32160001a42310000162100000103400002ac24100003c3120002b23300002cba100001ba2020002f032400029d32300011a3600001b534000021f3510001413210000e33150002da3540000822400000053210002d73140002402040002d13540002a336000027b3500002a42150002bc31400021234100000700000027b34000027e35100003d3260002b034300047a2040001b1204
  | 6 => 0x20b34300020933200020832400002921200013c6210000533230000eea210002023540000773210002583500002013430000c120400003030600014fb200001dba610002667100001dfb3000004920200001521000022320500006b704000027b320000ca3210002af3400000532030001f7331000063a040001f232100011732100022320400002b3300000ee7050000703040000e9102000043221000063a030000ee7060001e932400009d323000289b5000004510100014fa500001083120000636020001e5354000008a500000222020000d93300000843120001383500001a57100000b4b21000010b010001e03540000003040002ef3040001a930400003c3400001533400000e22040000ee606000142b5000013c2210000b4a500001d63420001d53320000f37020000143020000f22210000597130000f5b3000001b31200003032100006b30400003e3400001ce3410000a3304000195b30000090312000138360000289b400000b4a5100013c1000000193700001ca33400022232300009f2040001c832400015eb500001c53130001c43130002cc35000008b2040002ef3700000a63420000462210001be3320000f9b3000001eb1200028910000015335000028e3060001ba3320001b935400001733200008120300027b6040000c12030002782070000fd304000286710000099270000068b5100027d7100000ee60400006f3210001b434300000a37100013c60500014c2320001b2324000120b400003383400000153040001af3540001a5715000030704000006303000068b410001a93140002e6b6000010c30400000a301000289b620002fe2040001d82050000603020001a23540000277320000523300000632210000f9b40000262b31000157330000195b5000019e35400020c10000019c3430001957210001d820400018b33000019b34200032f10000019a3540002a73300001312040002d920500000a332000030706000225a01000224351000197343000010b210001383400003533030002e6b50000195723000063a3100006c37000013e3500001933420000ee20400001523200034270300018f32400018e32400018d3240000b02030000b430300020733000020cb60000045105000158230000030304000035b2100004550000007da4000032a250000109312000063b510002e6a6000006eb400000f9a600000da33000013ca6000021b20300007d1000003363400001953400001823240002dc2030000c83050001843600002fe20300028d35000001731600017e343000289b3000026eb0300009631300017b3340000b432100016d60500011b10000008db6000007030500028fb040000fa3340000003120002dc2040002753040000f9b5000015337000006bb6000020cb500000e7720000142b2100014fa6000002032100016e3240000d934000012db2100016b3430001182030000f12040000fa3040001673130000dd2040000e833000016d70300004d23000016334300004510200011bb5000018e2120000dd33400020362400015b35400015a32100008b30400006360500002a2030001843500001563320000636060001543240001cc3120000772040001523120002782060001c2b0100015134300012ab6000006030100026961200012ab4000030b2050001d0b1400011bb3000015d2210001956240000d3b600000a530300009e30100016d2030000d3a4000000e31400026f31300005c20300005c3230001423210001fab300000803320001dd34000030b2040002e6a5000006b60400006b7050000f9a3000016720300023c30400027b10000020cb40000008a60000027b600000773050002d92060000f5a60000137324000342b0300013635400001c33200015e6030003511000000af33400007da6000004e3200000ba33000007db4000002a3030001deb0300003120600019e20300010930200012f32400006b10000013c7030001ec20400027820500010f23000001431200012b3310000ca2210000f51000000b4b5000009f3340000f3a6000009d313000008a20000122354000030b2100013122100011f34300005c3210000e232100009833400010636000004510300008da150001193540000f91000001f56120000c3203000058203000289b2100011634300005020200011535400014730400008f3340003492040001f02050001dbb010001133430000433210002d9204000030b100001103320000d3a3000010d34300010b3540000883340002033210001083240000073400001957400000522100001063430001c93400002dd3500002b87100002de34000010c31400010535400001b3020001a561000017b20300006b360000010b410000492050000773340000122120001003140000306040000c73010000fe3430000c43010000fc3430001b331200005c30300035234000004030400020310000028fb4300008920400008f30400006eb500000f63430000632050000733400002893210000d7b210000562100000307030000f13420000f034200006ea400000ec32400019fb020000992500000e83310000572100000c83040000e53140000e433100001122100000e3320000e13420000e03210000dc3430000db3120000da3130000d93310000d63420000d53540000d43540001ec2050000392030000d23240000463340000d031400009d3030002e6b400000ce3540000cc3540000cb3320000dd2210002866100000423120002a734000000632100008f32100009030300003e21000018437000008e3130003383500000c731200003d3230000273600000c43120000c33320000c13430000c034300003a3010000233400000bd31300001f37100003733400008b2030000bb3430000ba3430000b935400022c30400006ea600001c63040001ec2070000b73140000b534300013e36000003820300002a3230000a63300000b2324000048b030001ec206000008b500001843040000182100002c56030000ae3430000ad34300028f7430000ac321000203b2100007db50000008a400000aa341000014313000195b600000a93430000a63400000a83430000932060001d261200001030100013e370000022212000021350000063a6100025420700016da030000a13540000a032400009e3430000703600000a82030002007210000b921200009c35400009b34300029471000009934300020c7210000533030000063130002b861000006b70300032fa500000943240000933410000631000000923540000412120001b920700005430100005331300008e32400012e27000008d3320000173010000432300000373040000873140002c51000000863140000853540000b1a3100008434200008334200001320200008232400007f3310001f02070002ce20300004730100007b354000010b510000793430000da3400002513400000723400001ea33000007635400007533200007432400007334300007132400007035400006f35400017fb03000203a5000006c3140001a06200001b110300003720300006a34200031f30400026f31200015336000002f21000002d3010000673130002232070000ae2030000293010001d9000000008601000064343000013212000008b6000011c2210000613540000463040000ff37000005e331000063a06000104721000010b6100019532100005b34300005a343000059313000058313000057331000055340000203b4000012130100001f301000027a1200014ea6100023733000005431300023c3050001ff30700006360300027b60500001230100001010100004f31400004e32100004d35400019622100004c35400004620400004a35400004934300004833200032fa400000443420000637060000853310002eaa010000413420000403540000372040001b100000003c34100034920300006220300035160400003b342000008703000008b4000028b610000036343000072330000063a3200022a610000272205000034331000033313000032343000031343000203a30000289b6000002e32400002d31400002c3320002ef30500006320400002b3430000283240000273320001d9b320002782040000263130000253430001482100000243420000233410000eb22100012e25000000e3040001b234000002232400002133200007430400001f35400020f36000021b20400006320300001d3540001916100001d03160000152140000763040001d0b320001cfb4300001b32400001a34300001934300027b6030000183310002ef3600000173540002f73120000163540002c56040002e6b2000001433200001334200008730400006121000000f3430001d73040001426230001d820700034230300023c36000000d31300004d22000000c35400000b35400000a3540000093240000073410000053320000033140000023240000013540000003420000f3b5000013cb510000cc22100021a740000014350000104b210001a73070000063230002eab5100030b2070002a430400000e30100023773000027db6100012a3400002c62040002232210001be2030001b92060001262210001812210000403700000b920300002622100027ba6000012431300014fa40000142b4000010730400022120400001f3320001c1b200000f360300015f7060001c33040000f430400023fa32000173212000142b600001592040000d36120000f3703000266b61000192b4300015ea500002f5a600001d210000011ba600000882040001d9732000162000000063b6200002d30400009822100018ab43000030b200001c17030000ada0300015e0000001f470300007333000026671400013410300006f3300001427030000ee1000001a73210001cf74300033f204000030100000134500000276b410003433500000903020000202210002e6b300002e020400006360400006b72100014c21400013837000011d2210000eb20400032f6030000c22210000f42210002c560500000f2210002713040001983320002a532100015e703000225b410001782030000306030000ef3230001420000000492030001d2603000225b510002fb330000292203000294b510001767400002a2206000351a6000014fb6000013c00000020cb2100023f10100004036000026631400016d7060000d3b3000006eb60000351a500001340000001d8221000030b040000a82040003033240000af3040002c56060000b41000001f33300001f02060001e43040001d0a0300023f61000022a7100000143030000b6303000010a6100013e3040000b8370000195a30000195b2100001a25000023fa510001d736000007037000033b3700001b8303000010a3100028b615000286a5100032530400035370300020cb300000a57030003132030001492050001ce340000010a410000ed3400001927430002f3331000145b320001182050002947140000e91030001de7030001d73050000ee60300018a7430000306050000dd3040000ee704000120b600002e6a4000012820300022ea3100014b33000027d101000191a610002d92070000eb3040000f3b6000023f6140001a06130001621010002f635000020f3500000637050000f310000029b204000225a51000008b2000008532000001b304000063a210002393400002273040000d234000007db6000013c70500006362100009f2210001dbb510002941010001a06140001fa3300002e6a2000033836000022eb31000068a6100006bb210002b863200012db0100000870100030b20600007db300001c1b600000843040001c1a2000002b3400002542060000763050000062030002a8b30000068b210001f73300001213270000f5a400000ee00000020f3040002c234300032fa6000029e3040000a73320000e90000002acb310001c2b5100007a2210000f3a400000853060002e6a30000225b010001dbb3100017433200006e1000000b47030002773040001653400003383700002d2710000069330000269603000195b4000005332100006c3040001c2a4100025e20500026d3400000d53060001a0616000010b3100006b76000006ea5000013410100012c3300000f5b5000014eb01000104b43000353b030002ab3320000b47210001f02040000a5b030000883030002c620300020c3210000ee221000145732000035a6100014fa300002a632400006c3500000603320000086030002a23140000773040002232060000743120000b40000000ef321000176b020000713120001b9205000063a050000f974000006b60300008130300014fa20000069321000135221000293354000292313000085330000269a6000007da500001a52150000adb2100028020300000030200000031000003060600012721200014830300016d71600002776000032b35000014337000014272100027671000016d60300008d7600002843240000f5b400001473120002823140001dfa5000004d22100006370400010133000012010000022aa10000191a510002eab0100001921000013c60400013cb600000d3a50000203b600000e910100001c35100010830400014133200017d22100012a74000012a1000000023040000fd20400007d00000013c603000071304000351603000104743000063b4100006ea3000015e70400026a34200013923000028134000019510000006c36000002f32100020f3700000b835000004510400004f3040002653540001243120001dba0100013b221000203b300000d5313000010a210000adb43000333203000134104000120b300001a0714000225a6100007da300001c2b3100025a32400006b000000225a4100004b34000023c37000022a2100000ada040000041000000b83400001d820600009d32100032a2700000b836000006300000004921200033f20500005900000024f33100024e3540000b931300006eb300001c63120000ba3400001d737000010f33000005a25000006370300024a32100022eb2100022e10100008db320001fa7300002473140000d36020002037210001c2a0100013ca2100014fb50000272203000048b0200004800000010030400004500000004030500015eb6000023d3410000b4a40000030721000195a6100014c3400002393410000612320000113210000b4b40000120b500001d2604000195a510000b46230001a5a150001e03060000903130001df10000022c31400003500000003000000008d36000019e21200028972100025420500013c61400002700000028fb030000723420001a07160001f4a6000001e00000013d221000254204000030705000059b1300017b2050000d3a600000e9104000237b300001ff3040000cd33200021b34300002931200017c20300007737000019930400015e1000001b9204000216342000088304000006310000213331000048b320002c734000022d203000203b500000632060000d31000000853210002bb2030000f9a5000000800000024730400020d354
  | 7 => 0x2470400001ab61000001e40000004b32000003b43000020b6000003d703000019b7000003a350000010204000042603000029f30000002b1300002362100000d71300000aa41000001f5100003ea5000003db50000006b3000003560400000ef6500002633200000db60000014a2100000ae6000004220400003db70000000704000015b7000000b713000001b01000000b43000015605000021a7000000810000002f60300000150400001760300000e10500000260200000670400000ee5200000c704000001f61000029f1000003730300001570500001310300003410000002b10000000e502000017b5000000db6100000860300003c60400001062100000150500000150100002162100000db5100001a604000011a6000000262100000fb5000000da4100000ee2300000860400000fb6000003eb3000000ab5100000110000001cb6000000af6500003eb7000000ef5200000140400001410000000ab41000015305000001f54000003b70000000703000030b7000000e10200000aa2100002bb0500000a105000002713000027b6000000a406000030b4100001c70300000ae5200003110000002f70300000ee6000000a502000014a6000000ee3000001b60600001aa60000001e60000001b21000004602000009b2000000074300001c705000013104000019a70000008704000000b70000039b7000000ae2300002033200000ba30000019100000000a7000002950000000510500001a70400000270400001460500000260400000af5200003510000003c60300000fa60000028b3000003170300000a102000003705000009b6000001c100000002605000011b4000000ee61000010a2100001f34300001e62100003ab30000006701000006b70000006a30000025a7100000ee5000001db4000000ef21000017b04000031603000001f65000029f5000000ef63000025a41000020b4000000e103000007b60000025a51000035a50000009b40000001105000030100000001406000001e5200001e343000005701000016604000005102000007a5000000260700000ef3000000150200002f770000030a60000036b6000002770300002230300001e22100001b62100001932100000aa5100003ea4000001db5000000ae61000001e23000028604000003704000015703000025a6100000ee53000042a0400000af2100000af63000001f5200003775000000f703000027b0300000a103000001102000011a3000001c34300001fb7000001d100000036330000016a70000003206000015a70000001e61000025b4100001b343000001e31000029e10000003b7200000062100001a343000001e4100001db70000036b5000003f70400000ba60000039100000006202000000a60000019343000005103000029f4000003c60500001833200001e707000032a60000017343000027a7100000ae5300003a75000003a10000001c604000032221000025a40000017304000030a4000003f705000013101000021604000001b4100000b721000013106000015343000017b6000003933000002360300003033000000ee2000003b105000039b4000000270500000fa70000007b40000025a72000022b50000004a7000000fa50000002601000001e51000025b3200000d703000028202000001f63000010a0300000110300000c62100001aa70000016221000030b40000020b20000002603000011b3000001110000000360400000bb3000003ca2100003eb6000000e100000001f3100000ae3000000e10600001434300003fb7000003f703000031a5000002b721000013321000000603000038330000010203000006702000031b50000012332000039b60000008605000006a02000025a31000003a0600001132100000b10000003460400000ae6400001034300000ee6500000a401000001e5300003c61500000f332000037b0300000af30000022b2100000270700000ca7000002b706000032a7000003310500002b70400000fb70000008221000009b30000011a5000003f100000021a5000001770300000610000002110000000130100000a106000032100000027a7000000550000001f705000029e4000001ea21000005a01000011b50000022b60000009a3000003c621000019b21000022321000029e3000001e60700001a62100002b30700000ae65000009a7000000bb4000002f705000016703000042203000001e30000004603000007a2000000bb2100000ab31000001b51000016a2100003560300001d72100001070600000510100003310300000c60300001bb70000005106000021a2100000da40000001e2100003ea6000000060100001e606000001e64000028a6000001ba2100000ef1000001060700000aa3100003130400000ba7000003460700000933200003db6000003c221000001f3000001560600000c60600001a22100002170300000a501000001b61000036b4000002b32100002f30500003460300000db50000017a6100003c10000000da4200001b603000022b7000003fb6000001da7100002310000002410000001060400000733200000110100002122100000af40000006b50000037b4000000ae41000001106000006a6000001070500000f60300001c70400000ef51000034605000007b7000003c60600000ba40000029100000039b5000001060500000a40300000370600002b70500001d703000004703000042604000004332000001e65000016b5100000334300000a40000000ee2100001b605000037b5000000231300002322100001ab7100000af20000020a40000021a6000000360500001e60400002b70700001462100000ef20000029e5000000140100000860700003420500000034300002d105000023a70000027b7000000bb5000002c106000020a3000002b30500002510200000e50600000af51000025100000030b5000001da7000003ca7000002460600000af4100000ae2100003130300001aa21000001f40000025a5200000db7200001b22100004260600003810000003673000000222100000ee62000039730000037b6000002fb70000000a2100003ea70000002703000027b50000029f54000001403000009a60000021b3100001f703000008a2100002210000000140000001e60300002d102000007a7000002910400002c103000038b60000029405000029e4100000ef62000001f2000001e60500003770300000270600000a50600000f602000011b6000000a500000027b40000015603000032603000020b7000003ab7000002950100002730300003ab50000042a0300000ca21000038b40000008705000023a21000032a5000000ee5100000022100000ae6200001ca70000029e1200003873000002f70600002471300001f60400000af60000029f41000023713000028a7000000cb5100002b603000023a6000001060600002271300002910100000460400000f70200000af6200002870200002360400002f10000003a330000020a20000016100000001a61000016603000036100000031b6000000ef53000035a70000025a30000028a3000001cb7000002bb21000001a31000007a4000002d103000001f21000004704000001a4100002c104000019b6000003710000000ae51000009a50000000b5000000ee6300001f10000000c703000003602000006604000001506000032a40000000100000017b0300001fb6000000460500000150000000da6000000da7100000310000001577000002f370000004702000004a60000007a3000000060400001fa70000003a2100000ae42000020a70000036b30000001e6200000aa61000019703000030b60000009b70000001a5100000af5300000ab21000001f6000000870700003ab4000000ae20000029f5200001c60300000260600000af4200001db03000029102000009a2000000c22100001570400003d70400000c10000000660200000ae63000038b5000000d60300000af5000000a405000001f62000009a4000002160300003ea3000003ea2000000ae4300000b33000003ab60000003a70000000a50000001b3100000ba50000004705000017704000022703000017b70000030730000010727000011b70000016b3100000e10400000ae54000039b3000000060200002d701000030b30000006b6000001d71300000fb4000003eb5000002da0100000ee10000002100000004b7000000fa40000042100000003b7100001f603000019704000002a2100003d100000029e4200000e50300001db6000000b321000028b60000001e42000032a42000015370000006601000028a5000002b70300001a10000001710000000b730000038a7100001730300000020100000af4300001db2100001570600000bb70000001f53000019721000001e20000034606000020b5000000a104000015100000001f42000038b30000025a6000000a402000022b40000003703000042605000011b21000025a50000001e6300000da70000003221000001f5000000af64000001405000008706000001e4300001460400002f70400004260700000c605000016704000035a6000000a503000031b0400003262100002c101000029e2000000d000000019b5000000c00000001e100000001f41000001e54000003606000006a70000023605000020a50000036a71000024605000017a5000001f615000001a21000005104000015604000029e5300000c70500000b00000000a00000000d10000000410000002860200001b100000029f20000028b70000034a05000022b03000014703000007b2000000800000000ae5000003eb40000009b50000037350000027100000016621000028a02000032a7100002272100000ae40000032a2100000700000000600000001b60400002460300001eb71000000b60000014603000014a70000032b7200001422100000af31000001f43000029105000016a6000000cb31000001104000038b70000017a70000005000000010603000001402000003603000008606000011721000028704000028b50000001f6400000360100001d30300003eb20000020b30000007a60000003000000029e5400000ae31000024604000031704000006a50000010100000001503000009b3200000bb60000010221000002000000020a6000000c60400001a603000037b70000011a70000008b3100002fb0500001d321000031b7000003a73000000da50000007b5000000362100000862100002bb0700001a605000010a04000025a70000036b70000007b32000006b21000001000000000000000031b03000007b3000001a61500001ba70000015b05000024a7000000a101000019603000001e5000001310500000a10000001f70400001da40000019a50000016605
  | 8 => 0xf65000000105000000406000000e52000000502000000e23000000f52000000102000000e60000000e30000000e40000000e61000000e50000000f21000000f63000000103000000f30000000e53000000e20000000e64000000401000000100000000106000000e65000000400000000310000000501000000e41000000403000000f10000000f51000000f41000000e21000000f20000000506000000e62000000f62000000e51000000e42000000f53000000f42000000e63000000405000000e43000000f40000000e54000000f43000000104000000402000000e10000000f64000000503000000000000000f31000000f50000000e31000000b10000000504000000f60000000505000000500000000101000000404000000f54000000f61000000710000000f23
  | _ => 0
def Z_I (s : ℕ) := bar 120 (Sgen 120 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 16 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 16 0 = true := h_4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_300 : span (Z_I 5) 12 300 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 312 0 = true := (@span_join (Z_I 5) 300 0 12 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300)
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
theorem h_6_1050 : span (Z_I 6) 147 1050 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1197 0 = true := (@span_join (Z_I 6) 1050 0 147 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050)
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
theorem h_7_750 : span (Z_I 7) 111 750 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 861 0 = true := (@span_join (Z_I 7) 750 0 111 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 67 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 67 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096527443909947047563301192990720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 120 9 (fun x : Fin 7 → Bool => (340194096527443909947047563301192990720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (28 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096527443909947047563301192990720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [12, 14], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [15, 13]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096527443909947047563301192990720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107286__k10

theorem PEqualNP.Outside.V_meta_107286__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096527443909947047563301192990720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096527443909947047563301192990720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107286__k10.upper, PEqualNP.Outside.V_meta_107286__k10.lower⟩
