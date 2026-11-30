import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78005__k10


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

def rows_I : List ℕ := [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 24, 24, 24, 24, 24, 26, 26, 26, 26, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 32, 32, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 40, 40, 40, 40, 40, 42, 42, 42, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 19, 25, 41, 14, 19, 22, 38, 15, 19, 23, 27, 39, 43, 51, 14, 22, 38, 15, 23, 29, 39, 45, 53, 14, 15, 22, 23, 30, 38, 39, 46, 54, 14, 15, 19, 22, 23, 31, 38, 39, 47, 55, 14, 25, 41, 15, 25, 27, 29, 41, 43, 45, 57, 14, 15, 27, 30, 43, 46, 14, 15, 19, 25, 27, 31, 41, 43, 47, 59, 14, 15, 29, 30, 45, 46, 14, 15, 25, 29, 31, 41, 45, 47, 61, 19, 22, 25, 19, 23, 25, 27, 29, 51, 53, 57, 19, 22, 23, 27, 30, 51, 54, 22, 23, 29, 30, 53, 54, 19, 22, 23, 25, 29, 31, 53, 55, 61, 25, 27, 29, 30, 57, 14, 19, 22, 25, 27, 30, 31, 59, 62, 14, 22, 25, 29, 30, 31, 61, 62, 38, 41, 39, 41, 43, 45, 51, 53, 57, 38, 39, 43, 46, 51, 54, 19, 38, 39, 41, 43, 47, 51, 55, 59, 38, 39, 45, 46, 53, 54, 38, 39, 41, 45, 47, 53, 55, 61, 41, 43, 45, 46, 57, 14, 38, 41, 43, 46, 47, 59, 62, 14, 38, 41, 45, 46, 47, 61, 62, 51, 53, 54, 57, 19, 25, 41, 51, 53, 55, 57, 59, 61, 19, 22, 38, 51, 54, 55, 59, 62, 22, 38, 53, 54, 55, 61, 62, 25, 41, 57, 59, 61, 62, 27, 30, 43, 46, 51, 54, 57, 59, 62, 63, 29, 30, 45, 46, 53, 54, 57, 61, 62, 63]
def xs_I : List ℕ := [0xb56d57da34ffedb1b2ffcb7f56ff3636affd596ffdff2dff2dffbb6257e3f9700000000007fc000001fe07fc0fe000001ff0007f8ff81ff81fe3ff007e3f87, 0xcabbfa2dffaa56cfed4a75fdff2ad9fdd4a7aff95b49d7dbfe4a7ffff97fff9003ff0007f800003fc00007fff00007fc00003f8000001fffe003ffff803ff8, 0xeff2ac3fdb4c1beecd9f7fa9ab52fdd959f6feb292edfe91d6927fbffffcae8ffc0003f800003fc001fff8000007f8001fffc0000fffe0000003ffffffc000, 0xf3fcfff06071a3f7f7f3864e0c9d7efe7f3830c4e4fffffdffffd2349aa548effffffc0000003ffffe0000000007ffffe00000000ffffffffffc0000000000, 0xfcff3f7efdfeff03021c187070e07f7fbfffffffff8e191e191ca3c8e4ca733fffffffffffffc000000000000007fffffffffffff000000000000000000000, 0xff3fcfbf7e7f3ffbfbffffffbfffe06021c0c30700f061e061e13c0f0713844ffffffffffffffffffffffffffff80000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x1
  | 4 => 0x31
  | 5 => 0x630
  | 6 => 0x115f
  | 7 => 0x7b7
  | 8 => 0x31
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0x975b8c8f
  | 4 => 0xff388c6bf188d01aedb1bc27ed741e02eb0a64cde6e9731be2fe5210e01260dadd4438b0db000496d6aa9d81cd06ea7dc111512bc01bd2f4b61609c1b5f79e93b57608a6b089b71eaccf375c9c0975e39123def9911a56f38f8f2a968ec68ae08dcbc34a8bdf7ac089c5b64887558bd981b5028280e4335680c4d9a97c4075dc71aebdbc6fffefad4e676844350b13602dc08de629b46b6d297e64ea2635429122b61bde1fd845e91c921a811248d1a311f777871031db060b7028470b31066e06e4eec5
  | 5 => 0xfff64bb6ffd5ffd6ffcc1f5dffbf79a7ffbe0e3fff96b5b0ff89373bff51fbccfef1b3a3fecdd40ffecba483febef860fea3d866fe9e1344fdedf66ffde2d8bbfd4e09c7fd268edcfc3c33c5fc290bf9fc050381fbffe912fbbfcfa4fb86c253fb3c89d3fb115f45faf07e50fabf236efa8a3342fa83b897fa807ce2fa61926afa5b3897fa42d62bf9f75675f9d02f68f9ad47d4f97a4eecf93c34a4f93bb91df92a0c32f929d30cf893b213f88780f5f8856bcdf8499e6bf847079cf84532bcf8171de7f7f61438f7f5dbd8f7a061e5f7797a00f771b66af76a403df76030c6f7429dcff71fb65af6fa9527f6e518bef6c409fcf6a1d8bdf67e6c17f6410f1af61f773bf5d5d18df56deb32f52e6d3af521567ff5014352f4eb03aef4e2d6c3f4dbe77af4d4e089f450ae65f4491639f3d96db5f3adb08ef392fd09f3509412f315ed1af30ade49f26f28b6f2696ba5f22407f2f1c3c642f17e7f2af152541ff0d1b270f0a25ed1f0806c6bf041c776f0186241eff140a2efe549baefd98729efb361b0ef9a841cef7a9b76ef76a4c7ef659e55ef2e1a13ef1343d1eef76d80eec62dc5eeb311bdee7e1bd7ee66916aedadb261ed686d89ed5d2123ed47dab2ed0f0e50ecb324baec6ef8d3ec6882feec384753eb8fb78ceb6e1216eac8e516ea9db806ea7c1241ea63bcc1e9f24263e9eeb03fe9e0181ae9d73c3fe9b85515e8cf50afe8703c4de848fd3ee838511de8361ba5e815a7f4e7ffe982e79965cce78d6273e785b659e77fc0bfe76e243be7531611e73b9b8de71108b9e6bd5c2ae689b70de67bfedbe631f409e5810170e5650595e55c6d5fe51df035e509f38fe4e8c0a8e4e55d95e4cba6d9e4a1d5d7e48302dee4818bb1e434f538e3280393e321343ce307c658e30286b8e2f0343ae2ed0b53e2e2becbe26a43cde22ccfcce2219a5de1f4ed45e1f12c80e1d199b3e1ad430ce18cce87e17e1b93e169be95e13bf122e12ab65fe11cd102e1087f67e06c07fbe0637746e0468204e030728cdff51a09df8951dedf6faaa4def9646cdef5f913decf7c08dec4ef22de1cba97ddfd5c22ddda67b1dda4f7d7dd77691bdd29b11edd2345e1dcee6433dcebce94dccdf3acdccb9a96dca20b40dc8ce4dddc50679bdc405423dbc7ea10dbc6fab8db95c100db7d725adb135cd4daff8041daa64b8fda893096da69be2bda1391d0da11d57ad95c2469d935e2bdd92baa3ad91f3718d8f890f6d8ee2eb3d8ed1683d8db3547d8c2efecd8a555e0d847a4a6d828dc86d8028c1ad7dcef89d7a80f34d7a56b2dd7115da1d6d07513d6608d7ed6338769d5b51134d5b18dfad579c93cd574154dd4c00880d44e1b75d41544fad3fe1d02d3ce72b8d3ad8f23d3ab536ed3998a49d3840799d37cbd2ed37916e4d36549a9d3453285d32a8439d2e3d85bd29992f0d2577ba8d21827e8d1b972edd19c806ed190aa74d17f5b9ad14c3d93d13a9bdbd0ef7fb4d08fce91d06e2d0ad04b54fbd0106a78d00438d7d00430fecfdee079cf979a46cf93d33fcf89b4c3cf3bc019cf36f976cf25c922cf0507ceceeebb32cee35953cea1de74ce919cdece7693d1ce74a24dce247aeecda01ba2cd208b27ccb967edcca24bc4cc43d53ccbf20a45cbef8461cbecda52cbdc749dcbbb290bcb489c5acb47ebaacb460d76cb383fffcb34aa47cb32a780cb25a50ccb1b4547cabb98e7cab3d92dcaab0c73ca49e895c9f9c6ecc9d9796bc9be6467c99f78b4c98ea712c982f27fc9776ee8c9684e26c95b3a08c92547a0c91962edc9112747c90180cfc8d6bc19c88fb597c8524072c83fbee7c8085f0bc7f73c0dc7dfdf75c7c63f67c79833b4c7949419c78a08e9c74131c5c721c621c70a194dc6e73d0dc6ceca01c645ca18c64185ebc61f6a7cc5fdb178c53d4529c4e6f063c497e169c495a74bc41247d3c3a6970ac3a0ed94c37e10dbc3025d03c2fbc60bc2e62fa8c2d72fa8c283eb88c25bca7dc254f4c0c244f782c23ce1d6c236839cc23648aec22543bdc1ff4853c1dadb90c19311e1c16fd24bc11f9b02c111f833c0f0e4fcc0ccebfec0bfe1a1c06712c6c065c9eec04eadc5c03b35bdc0379eaec01ffdddbfec32fabfbeba01bfbd1fb2bfa8a9b4bf993c53bf8270abbf5bc966bf508fddbf034f1ebefd8694bee30197bede3201bea69e83be87ab15be490b2cbe47881cbe466aacbe063965bdefcffabd784b8dbd771b14bd2349efbd1d84b7bd1c7fc0bd079c09bd03c06ebcd997a6bcc4dab6bca47a05bc9acd2dbc8e5627bc73d116bc47946bbc08c6c5bbcb6600bbb7007fbb59b145bb3e3d35bb1a518dbadc7d2ebad4c29dbaa587e7baa39375ba67448bba2dcac2ba167193b9e30c9cb9d00d24b97e8a4fb9749345b973a254b92d9b2ab9190019b8da14b6b8b6c3f8b8a98481b8999e61b88a000bb86a93b4b8691aa4b865e2a7b860f00cb82718e6b7db215db77aaaeab74d75ffb7246a99b7095e91b6fa1726b6db248eb69f6ea7b6993114b68045a2b63c6b3eb61609c1b6042afcb5d87b32b52d2f19b4882e2fb45ca28db448a0a9b42215b0b4046ed4b3debca6b3da81f0b3c2ebd8b3b00768b3a5947ab3166088b2f21c50b2a46c3bb2a216b5b28e9279b277652cb2643385b25c1d05b1bebe70b1afc069b11d2f99b0d7c95eb0b216e7b0ab9587b067be27afc99c07af2d14a3af2babb4af113755af06f4d1af06d216aef6991daec232fdaea7760dae898e2cae7558c5ae6dc772ae5489ebae5063a9ae407fb0adf24068adcb5d9eadbb1122ada2c140ada0532dad80d4aead4be16aacc320faacad8ce6ac861e4bac51a4b3ac48e5a1ac2a59b3abbf6337abb87fa4abab7cd4ab92c8a9ab364a5dab0f6ea9aaffdd78aae01ceeaacbdffdaacb8032aacabea1aab6e5d3aab3394caaaf4499aa70f0e5aa0bc92ca9e3ffcca9a7b164a987f8c3a95839c9a9395b07a9330769a9069236a8d9c76aa8d12a3aa8c55bf6a8beacfba8b89196a8a4d854a8a07047a889db6ba842c9eba801c30da7fc851fa7b97820a7ad449da784ce41a78472e8a76e0a89a733d192a725011aa6e90766a6adc7a1a6a4d13ba5d46caca5b93616a5b04e1da59e0e2da4c3219ba4b8828ba4a5126ca45d4257a42dada6a3c377a9a3b7293da3a1d6b9a388f002a37d2c16a35dbf7fa3558362a34b84dca30fae3fa30ebfc1a2ed4bb7a2e88040a2e7050fa2b16861a2a168eda286f166a1ece1b1a1bc7ecea1b2f6ffa1b0fa08a1a5fcdda1895f00a17e1fb8a168f57ea12588f3a11826c5a0ed17a1a0b26c6aa0ac9626a03b02f39fec8c829f8f2bf39f69c6469f60ebad9f5e7dac9f5d48ea9f4e78669f4bbd549f29ca619f260aa89f1df6879ef7d29e9eac69fa9db55b109da312949d962b259d4e6efd9d49b7529d29c0229d013db59cede0579ccf2c389cc9477e9c97f0199c8da7019c86296b9c130f9b9bfbe8389bcb90529ba699189b987b319b8c73f59b8140889b5888019b306e609b268fdc9aea123a9ae4f3d59ab51e349aa721c89aa6a7ae9a96c2749a6398ae9a4133ed99ece4e0995dfb649933ecfc9932663c98e0012498d07efc98c7389e98c32b1a987915dd9876cb71986cb096986929bd985eb3c498513c37981d68c3981466d59803fff097a4b427971444bd96f1014696e8a28996710018966bcd329644b2d39636408c95e4dd1e95a2374595660d3495460b8c95328c4f952865c1951b8724948b50f9947fddc894087d029405221f93e73c8293cfaa6493bd0c05934c9c4992d23f6892bf0e1392bb63859258327e92532793924486709220874b91ffbac491cb21b6918410199162b6ab914c1e9c9138228e9126e22a90b6152490798290906747629066e2158fbcf1a38fab3efc8f9fe0018f8e1a078f444a008f2f132c8f1a6e4d8f0231488e9c01b18e5c8e078e2ed06b8e2df84c8e1a6bc48e0927488dfde00e8dd596f98dd537928dd022b88dcb44be8d7ed4b28d6db4088cad46ec8c7705b48c6727a98c6597c18c30c19a8c2ca9a38c003dfa8be251008be04d138bce48138b953db78b8f1c808b4fe14f8b29ba908abc12d08a78ee8e8a74650b8a7153988a1e407a89e9baa58984cc0a8972dec0890b862989011c8888ebf51888d462fa88c9c01887fcdde687b10d09878c748587794a59875d6923875d4bcb870212df86f4449786b9229d86aee6208670324e8649484485e7ca7085df233485d6539e85c4598585b726a185b6fa5b8593948e8560f21084fe32b484d0669f84c2927f84b7ed2984915994844b983c842df176842b689c84026bfc83d7915d83cf56e483c9fbad8369f669835622198353b0958353637b83335e97832d3f8583150f1e830ddfde83082eb482f66df782f0ac0182dc357782d8e0d182cffd5482a592fb823aef5382385d278217cf4281d4da5381b26f1781a2138081570fa88138787c812e82e181049a7280f1db9680e4335680be7e9b8082298e80236df080163b09800eec917fec4cdb7fe1b88a7fb967087f4dcc907f4053297f2a8f5d7f1ce27a7f1755d67ed1deb47e8984a07e3c35dc7e1af9167e0a723a7df9566f7dd1493a7d5a10857d21d0547cf8ef537cf571d07cbd8b807ca46c4b7c850ad87c0bb16d7bfd7ba67bd0441a7b9f932e7b8f4b267b5fa1887b3114767adca3cf7ac374707ab244b37aae74e07aa7cd657a957da77a2cf4797a176ffa79fb27b879c497f879aba97e790eb2f978e6660d78d5906378b0db8378b0a0a778a5cbc3788de785788b26ad78740a437851f698784f33567838172d78353a6d7774d934773d3d9b77173f4876bbcbeb76860b5176552ca475f02d3b75cdb3077598dd087591bbae75814a677525e4c67507bb1374f7e51474f1057174ea62067479a7ff7467593b73f5a4e273e6d42773d4bbcb73cf414d73bf2dd573ba272c739f9d197398b130739441a17384d243735150e9733712ac731fb1ac7304b5ba72e97305725fbf437200e1dd71e897dd71baf75371b73fe8719ea84c7197eeac718ba0f271623d747140d67f713497f37123680b70fcd21f70c85e3f70a33b3b70731570706bf03570109c84700f08bc6ffe70e66fec34fd6fd889f46fc751226f99c6536f7839bc6f11a8046f003b806efb47f76ee98ea46ee57a326ed7ceac6ed0e4b26e4193f06e3e7e806e34ab5c6e1b73406dad668e6daa62456d89ddb06d78c2d96d6dde396d4c562a6d037a486cfb14946cd068246caeaaa66c2d84e06bed9d076bb027546b98f2fa6b89d2f66b228fa76b20f4026b1fafea6af5e7bd6aadc2146a674f2069f1ee6f69beba1169b2b4e16909eba168b4ecee6858ff77685515f0682cec296821459867ff7b7c67c9e81467c3e81e67bbb95367a11a12673e0357670e98eb6703d9bb66e139306612476265dcca2765d2c5d265c76e4165b3a6fc65abbdbc6547c1a6653802f365272af064e44f9a64dcdb0164afc79664a9c2df646e743a645f23dc644454f1642a832c6411b5b263eb4dbf63b902c86384210e63739aa8635b132463257d96631991b062f913cc62be548d625f138861888078616e21f0616094e96127627e6088620d60645b2a6040f4fa5ffaa0535ff9eef75ff891a45fed8cf65fda92595fb084bf5faca96b5fa2f1e75f8103fc5f59dc5f5f591b2d5f4cdb7e5f2bd2fd5f276fcf5f25bbed5f1fd0125ed092b05ecffab65ecc61ca5e57cf855e174eda5e09fe135e010bec5dc8960e5d31a4bf5c929a675c5f58755c5e78655c346fee5ba8fc4b5b663a015b4308245b2f8dfe5ad866235acc97395ab642005a7281775a65dde959f2cfa659d64b1959bfba2e59a4fe6b59521baa5916524f5904a14658cae50458c5b9d758691733584f2fd4583516b858256c60581f28455818a1c957d1dc3857a7473d57a5d615574f1dcd5747bdfa57453c0c56dd1fbb56771a775664161b565d3f5c5658eb99564368c4560684c755fb4e9d55bd8f8a55a410d055585b1854ebefd0546f92d35427b4505401e3bd53ea4b2f53ea2a6b53692c3b535db2735353ec375345dd77532b143653070fd652ea6fab52d1366a52b1e39f52a13d12527e674e5246578b524475e151ea555851d0393451cda05551b05fd7516bc71950f6cd9c50a0ccfa508c116f506f189e50348e105016a0b7500d2e9a4fb30bad4f7d494d4f6422044f4d13dd4f216c974f045bc44ee6b6804ea61dd44e373bf34e2dd1664e079afe4dfebc404d8205684d11bb934cd8ce924c99f2a04c89d1794c8528904c1097a64b095aee4b07f0284acef9e84aa079fd4a6cd0f54a5c9d2d4a5320da49e040a449987b624976c20b49730d984967fbdd493e29ee48e0f74d48c1f0c948660a064830f09948263dfa47d2053647ce87fa47bfebdc47b24a2847b1e67647675035475d1a41473357d04729cea24701c8f6469b26e3468d852f4678d7da46707faf466ef9bd46195535461146e6460ca82645df8fed45d55cd345d02ddb45cf71a445c275904591990545882b8b455cab0345571d7044f1e60044c9558343fa2a8543df9c0843ceffea43b0aafe43799f5c43747ab34372353743558a20434a28b24316945942a854a342a6ae7742a638fc42987e31426973a2426122e7424a87494235614b422c8c7e422af0eb421bbac741d4db2c41ce5d6f41cc0e274189f5804177f40f4173439140f7231f40d92d6f40a0a0e14091d67f3fcb55183f3f0e303f39c17a3f24599e3f20ccb83ee1cd7e3eb4adbc3e7c942b3e50d5173e42e2843e3f5e453dc7f0313d9e6e303d3e22723ce6986a3c61d2d73befeaf53be00b973bbbbcad3ba6989f3ba0e4be3b0cc60d3af8c4b13af73c843adec6193add43d93ada15693ab443253aafbc683aa2d5323a6f67d33a683c5c3a35517b39f846dc39bcdd9c39a6a06139a05af839801ab3397859cf396a3eaf393b66da39246ea539037f713900706638dddb9938b61d9b3883df29386530e63829cc9337e7b44c37e63e4c379cd2983796b804376e2c3837683ed93742f732373f1726372c3efb37027869365c25683627ba29361ff94535d3f331355ee31034da0df434a76eae34a5e878348f40693459969033fbecb333f4036333b96652332ebe0432e968be32d007d532bdbe2c32a5d4303297de48328d1bdf32475069322c3efc320242c531d49a0b31c1ad15318d7a7d316314cb3116b97e30f8cee730f458c6307e92e53075b52b306105c8304fe33a302a2b7f2fee0e882fc15b152fb9ecda2f9c4cf62f8c1b552f76ac702f73dc232f38dcb12f2b3afd2efb4cb32ef986fe2ef275cb2e9ed8632e977a052e2d94852e26455d2e2392562e19ee472df0e53f2dea948d2d9fa9a22d99fea52d5f08962d4ee36b2cfcee1f2cbe3c342ca92c232c9c6cc62c8cb9e72c556f492bac95b32b613d652b56eb2a2aeca60b2a5ff0522a2cc27429d70b1a29d2014529b5068d29a7e0e629805532297109dc2930abcd2923c3e528de19a1288d10ae287cbde82868f34a2832b53c281d8a78281a2ba9280494fa27fb97f227fb63bf27d7d2cb27a8f06a279b4215277e34b4277dc3d92769a17f2758b42e2737c6e727277b3c271d656027183079270bcb6226eaca0426b76a0c269e9f2d262c81252623a78925a0ac73259c52c7255411442539dc7e24c4527624b4c84524a28b5224999d56245240b62427d21e23e42be423b2d955239f9a772380b1a92332b4d12318add623114add22a24aa42283980b2249d19d21cf269721c2247321acbcdd216e97d721528b9a2115ee24210f89bf206aceca206436c41fc67f801fc3a6aa1f8509de1f676c261f4f2e491f36c5931f0009ea1effb0b51ece3b551ec6d8bf1eb9bf231ea7d7f71e8e9a501e86f6071e6ae5021dc2684f1dbe21c51d770d811d4883581d3fcb0d1d341ddc1d216c5b1d14b13c1d09f72b1d04955b1ca339071c9ffaab1c8bea6b1c7f1b3b1c66b9471c31e5f51c081c8d1c0282421bfbbc661ba69f821b70ac751b137cfe1aea11471a6fd3f41a5459f01a3bcf221a14a70719c4253019b57215199e55ec19920e94192930c218e8e47a18cfaad218a37c5a18220aaa180cf4ff17fe8a4b17e7325f17b161e717941cd217512666173ee7bf16e7458a168fc4bc1657443016085e5215e7374515cd97fa15cadfd215c1ffe215b0e08b159083f015425341153afa8a150842b514d2104014c8631c14a2c52b144fb1c4141731c113fd876a13c0317613ba39e0136468611321361212fe963012e0686a1238b1fc12364f3911ff279211f7778711ecd39311d052c011b9497211aa61c111552ca610d118e510cc8beb107f18f01059cc081042852710359a9c102a86b9101ce505100be1cb100ad81b10077c030f93aed90f0c7dd20f066fae0ecb17070e7e326b0e76b55d0e33bcd00e2c05ef0dab9a320d9e421c0cf9e0710cbf6e460c72a2080c3b932a0c358d130b65add90b4f46e70accd53a0a9e8b5e0a66840f0a4de22d0a2dfef50a2b78290a0e97f109f5319f09f08e1409cf99bb09b8a321099eff280957c9680952a35b08b930b208abc7da089622d608818e2908339741082ec13708185c8f08089ed307df902d07ccc8af078639c00752e7a70747d8e4073a318d07377b340734b5a40706eb1c06c1a8f806aaf8310664f104066182280637d1420613085f060d09ad05b89295056c2177055cd9d90517a9bd0508488204c040e004afe3e40496037b047190c504489658042553a103e1fc9d03dcf7c103cdc8dc03bd073703ad6f6b033875660304292d0245eaab0231c64f021d945201d607af01b42f4a01a46302012f2647012de90300d68c1800b7f5c9009586e00071e028005f4dc40042d059003f5708
  | 6 => 0xfff900a0fff1e9b0ffed3872ffbe0e3fffbdfc4cffa1a587ff96b5b0ff7a84c2ff70d895ff6b6d5eff69f209ff605b28ff59a24eff2409f6ff206466ff1dd145ff1ac42dff088adaff07433efefd3b05fef8901bfef4aeb3fed5c6a1fed0a274fec94cdafeae9a70fe9e1344fe9afcbefe61ebc7fe53c0fffe4eca53fe498cdbfe396678fe2e1619fe0638c1fdfe6ea8fdf8d591fdf63535fdedc857fde2f7fbfdbe3611fdb806c3fdb58f67fdb54572fdb30f3afdb0dfbcfda143bdfd989923fd8d080ffd8b4c06fd68131bfd3babebfd2fed37fd182f48fd10031afd0a0c6bfd008c13fccf177bfcc31980fc9ac366fc8dffb9fc76ea90fc650d5efc5d1e16fc433f3bfc3c35edfc3c33c5fc18722ffbed5fdffbde080bfbcaadc5fbb4b38afba78022fb89242cfb76b4c5fb6730d6fb4f927dfb3c89d3fb32a01bfb2d7220fb1c9368faf5304afaec0208faebb618fadf503dface35a6fac948edfac40536fac05a4bfabf5494faba9b66fab75cecfa97be04fa8736d7fa84e695fa807ce2fa6db99afa61926afa541ce4fa5081c2fa4411d5fa3da221fa2d1babfa17f896fa058d81f9fd9d4cf9e87037f9dfd7d6f9bef680f9bed057f9b0f128f9a7dba2f99504ccf9753398f96dc1cbf952b3e5f92a0c32f9276a15f90cbb12f9008a0ef8e8f184f8e60d0ff8e22363f8cf4aaaf8b813b6f8b642abf8af407af891146df8856bcdf87dcb92f8720070f86c7f62f8526971f84c0793f8315b52f80e4583f80d359bf7db890df7d6c1adf7c61ccdf7c1dba9f7a292cdf78c2112f77e6c06f77e4f05f77c0d80f77a8db0f762766af74c1b57f7403e39f73caeeff72f2fb5f728dd6ff7274bdbf70dac4af6fb2ae1f6f7bd06f6dfacb3f6cadbc9f6c409fcf6bccd09f6a32842f6447119f6182ca4f60e6e15f60c9332f602bf8ef5e102baf5d5d18df5d4aae5f5cdb363f5ae5a44f5a2cb49f57934a4f56c8717f569a841f5654e69f564fb46f55f0c9cf55a4974f5593833f5339ab9f52e6d3af50e63d5f4f6a246f4ede051f4e7b5b8f4dc9a47f4d46c3af4c50fd9f4c2d7c9f4bbeb7bf4a64c09f4a5e5a9f4a00fd7f49dd8cbf497bc29f48e19c5f481597df4734916f47102c6f46844a7f4516782f450ae65f448c8abf42a7e46f427f1f4f4260c98f41ea145f41baa84f417edd6f4067a09f3f47f0cf3edb689f3ce8f31f3ba3702f3a9c702f3a36f47f3a10580f3998121f38ef3baf36a1dfef364054ff33d7efff305a2a3f2f232a5f2eefdc6f2ed0516f2e3c1cbf2e056f6f2dc10a5f2cf9384f2bad874f2a97e15f296ff7bf29211bbf27795cef2700bc9f26355b1f23671adf2237f89f1faa9f3f1e67f44f1e14489f1b31d67f1a6e287f19e2af6f1922670f18e2fe4f188f166f1886beef17057d8f1610ce5f15a7a58f139b418f13976d4f13252e2f124db48f11337f1f0f6fe6df0ed2205f0dcb4fef0da49c1f0d113c4f0b96c20f0b45c22f0a25ed1f0796e6ff0740b8af046fd2ff041bc7ef03ecc35eff80ecbeff45d4aefe6c7caefbafddcef99c1e0ef962904ef902845ef699357ef553a58ef40c361ef34c750ef2bdaf6ef247065ef23eb68eefe0718eeee8ce3eed30873eeb9da95eeb1d54beea25a87ee8b302aee706737ee4b14b4ee4996d5ee458d16ee3656adee29e5d4ee1ffd55edeff8f9edde66a6edd3ab53edc7fd69edbd24b0edb4534bedb3f910ed91f87fed7b2e6ded77afd0ed5a8c6ced5634f6ed4aa8b8ed46b62fed45861fed2bd690ed21ac33ed2012d8ed0ec0e5ece0c330ecd675dbecd373e5ecccbf3decc1810cecba5c48eca188d0ec9da475ec992f99ec833707ec7a275fec70b051ec6ef8d3ec5e4423ec3b98ceec35759fec2d9605ec2a8bdbec20992febddbd53ebca5d7debc76912ebb9126aeba04f16eb9f953eeb826378eb74fa2feb725255eb5b4e54eb4fac62eb27354eeb00e21deaeba356eadf69aeead93c79ead844b0eac8fcebeab74b1feab51c00eaa286e5ea90a6cbea7a6c15ea7a4467ea65593dea5aeb4eea50daadea503536ea4c2612ea2b903dea277c40ea1eb691ea17d122ea06ff39ea01b9aae9f2fe2ee9f0d31ae9e9bc51e9d79db6e9ba0d0ce99b693be977ead1e95ad6b1e95692b9e948e357e92e20b7e92caa8ae9200a5ae912f47ee8fb8748e8f8bcc4e8ef2cdfe8eba754e8e8f075e8e1be6ae8d78282e8b8f6b2e8b3a47ce8abdf1ce8a07efbe887ff34e87a9293e8752752e82497a0e807c5ade804c60ee7ffe982e7e20d6ae7ce1b7fe7cbf182e7ae2e87e7a9630fe79bcfafe7835679e782005ae76e243be74efbb4e740fec4e73b9b8de70c8132e709c8f1e6f2e73de6ce286fe6c35edee6bd5c2ae69e6c8ce69b38d1e682e9b0e67567f6e6741b44e66bcd87e664940ce6382a15e627e9fee61fa10ae60260dce5f3c50be5effb1ee5ddb4a4e5c4a696e5b65c15e5a0af17e59f860ee592aa59e58bcccae5834f11e5721c2ae56e9e1fe563d15fe55c6d5fe558ba39e557faabe54218c1e53a3267e5343c8ce5210c97e51df035e4fdc4c8e4e54446e4d9f552e4c3d6f4e4bb20e1e4b4b2fde4ac2057e4a1d5d7e4967878e492a1c4e4906861e4812a2ce469b9bfe465b173e4501d01e429eba9e4182bd0e41586b9e4021b12e3fbe008e3fa634ae3f45966e3ee8d1ee3e3dd0ce3e3381ce3c90274e3b79181e3b5e45ae3afe514e39dbdabe393e018e38531f1e37e4edae3778801e3713853e35f34aee3561e4de35153bee34d266ce34b4c89e34828cee327f674e324bbcbe31b0b76e3084438e30286b8e2e4c39ae2b420bce2b0b10ce298daf3e29814dde28fbea5e2862605e27410e9e26f454de260d576e25bda2ae24f1c61e23417e5e22ccfcce228df5ae22704e1e21b38e2e1fae67fe1edebb5e1e49039e1d92856e1d18f78e1a39128e17c099de178c772e170e008e16f3357e16d9e2be16bda28e1684e48e162ec49e161ca42e1616ca9e15c3038e15b9f98e1573df1e153f7fae139f224e11ffd8ce107d267e0c84706e0c722e4e0c36d30e0a57eece0a0da42e0a02347e0962145e09525a9e08d564ce08138cfe06843b4e06678e3e053c5f9e0472ec1e0367c22e028eb98e026a7b5e0242f12e01cf57de00c2d13e00c058ae008a123e0059ab3dfe89aafdfe66918dfccfb30df8ce540df6797bedf4783efdf3ee90bdf371db8df14c86edf04400bdeeefdf5deee74e7dee364fcdee015afded9bbfbdec8016adebf6f3ddeafcbdedea51232dea43c46dea41e44de8632e1de781c5dde61254fde4dff5dde33a733de293008de27020ade00d8c1ddd1cb83ddcd2c06ddcc2a15ddc20781dda457b9dd8a48b2dd8a24f3dd77691bdd54e2a1dd4b745ddd3e9109dd33b412dd093b44dcfc6de6dceded42dce52afcdce3b061dce18697dcdf1b67dcc0236cdcac3f27dcaa7202dc92b37edc8c2e55dc7e9a21dc5b95f6dc535f76dc405423dc3c3f37dc36a11ddc2ffc0cdc1d6a33dbf0571bdbeff187dbebca86dbe89e3edbd1b7eedbc6fab8dbc5d6dfdbb996bbdba9e93cdba0bc25db9ff064db9f0574db9872ffdb9525e6db72963ddb6e977bdb49f72edb46d642db2b7b2edb28e14ddafe68b8dafd999ddafae1aedaf7c85adadb91e0dabf54eedaa29b30da95461dda7356b5da6bf508da69be2bda66fae0da278583da26206eda0e760dda0d7bc7da02f032d9f361f1d9ecb3add9e2871dd9dae5f6d9d314fad9bfd977d9b8ad2bd9a784bfd987952bd964dc37d9615a07d948ad2fd93d05d6d938c3b1d905273bd8fc6a0fd8f5dc02d8ece125d8d0ee1dd8b451e1d8a71f07d8a555e0d89a3c36d882dd62d87e7de5d8631644d855afb6d84c0dcad83c6710d81cbe82d81bda5ed818d725d7fc7f02d7f1cf05d7efb10ed7e30f76d7e17995d7a9ad1bd7a76a6ed7948024d7909cd9d77c121fd77b88fcd76e8e40d75f78a0d759456cd7554772d7326bb9d72d0b14d727d6a2d6efe977d6c23ca9d6b4a639d6b42b9bd6b0af99d6a3b94ad6a0fbc8d69e5bbad680c233d6757a32d66f5562d65a1f67d650c2d2d64c3e86d63fc4a3d63816b7d634fe4cd603de33d5e8ea48d5e62683d5dee0fed5a592d8d5925b6cd58728fdd57b950cd577be5ad5738fdbd55fbca3d5546db5d53df31fd53a29f2d51f6f24d51a9632d5178f99d5099101d4f3c322d4e27fbad4d35299d4d305d2d4b517b4d48824d1d4874a21d484b880d476be56d45854d9d44c3c85d4256f05d404a601d3fe1d02d3faec2fd3f62e74d3f48aa4d3daf43ad3da7a1ed3d8e506d3cea526d3b7aecad3b004d3d398e8aad3953b6bd38577c0d368470ad35faf0fd35749fed3460140d3363d1ad3305a5cd326bd66d323925bd31a3e8dd30b74ebd2fdcb9ed2f9afd9d2f8116ed2edeb04d2ed0978d2e37738d2db5d2dd2c63158d2c345bdd2be8f76d2a6bd54d299a9b3d28e5421d2614730d25e3db8d25d0d48d249f250d237df7cd2257866d21b780fd1fb1a10d1f457b9d1f31836d1cb48a0d1c1a2a5d1b4321bd1adc2c2d193fd05d190ddd9d18dc24bd14fb792d1075bccd101884ed0e4a3b6d0db5dc4d0d96178d0d3c6f6d0b66ce5d0af86d5d09b7d04d08e95fed08c9b4ed08891f7d078b3b1d06e40ead051d6eed04d5654d0361d70d014d543d00ebbb9d00438d7cffbaa3dcff3278ccfdeb492cfcfb999cfce4c84cfbf3395cfa602d1cf954224cf93d33fcf7a388dcf63028acf6114accf474f4acf44e641cf408941cf27b078cf17b921cf14b26fcf132ea3ceffcb0acefc73bcceddac95cecd98a8cec8113fce9809c3ce93073cce8e121ece448987ce3ddaf0ce3c6912ce256b32ce22db88ce1f8fe7ce0ec004ce024f27cdfcffa3cdf50820cde322a4cdd6e1e2cdd59cc5cdcd9497cdb3c3a4cdaeef24cd8dcaa0cd85accecd7943a7cd6778d8cd29ce44cd223dc3cd116ac9cd0b229accff2b69ccdd028fccdb2514ccd0d0feccbde5f7cc981918cc8f3116cc6966b7cc60dfe2cc5352dccc4eeb5fcc4c05e8cc2b4561cc10a5fdcc0816fdcc05094bcbef0e99cbdac44ccb90cbb8cb8840a9cb74df5ccb697831cb3d969acb383fffcb34aa47cb1f688bcb1b6eafcb0f0a93cb0b5abccafb3e2acaf1b3a1caeff5e7cae50a0acab3534acaac3ab8ca9a64a6ca64a7b9ca486f35ca3672e9ca2a6f9eca26ed77ca239a3dc9ef500cc9ed68dbc9decec5c9db4cd2c9cecb40c9bef6bac9aac003c99ce2d0c998c67fc995499fc99435d1c97c4601c9768399c971132ec932caf3c92b4d16c9222d1dc900d676c8fd2f15c8dafa26c8dae90ac8d5982fc8cb00d6c8a5e3b6c8a17c1ec89bf7d1c893b959c892b428c88ada18c8774421c85ed5d6c84d4908c834408bc833f350c82603e0c81b6f66c818a672c8102d81c80a0173c804b6dac8025690c7fddf51c7f8e745c7f44bcdc7ef4af9c7e804fbc7d92c89c7a5eefcc74df482c73c5526c72fb7e7c72a2686c7276383c7168a09c6bbc6d1c6a7893ec6885653c68654f2c679403bc67899d1c6720a5fc6679bafc66258afc6501ee1c642bf6fc625fe19c616383dc5eeeebfc5ec13dbc5c176ffc5acf4a6c597b3e4c57d6c47c5682456c542b82dc53feff1c53d4529c52aab7ac52145aac50ce61cc4fe2982c4f86983c4f7aea2c4e6f063c4d9a662c4d806dfc4d36481c4c91246c4a77cd9c4a74744c49ea0a5c497aa68c495a74bc49105b7c4906b3bc4898071c47627cbc4733705c45b1b56c4448420c442d5dcc439c83fc4267bc2c422bce1c4218531c41ec660c412c7a2c3f60349c3eae81ac3c6fa4dc3c2d701c3be2998c3a6970ac397e645c37cb785c36bec44c35e376ec354af68c3525c26c34ce95dc34c05e4c34a4409c3451404c334f825c31fe578c306ca93c2ea1072c2c2d3d5c2c11470c2b40397c2ae6ac8c2aa33a6c27ed685c2698f26c25ffa88c254f4c0c245ac10c244bd34c22543bdc2250206c212ef4dc20864f1c207910ac20590f0c1fef04cc1f36ca8c1e4ffc4c1daf1bec1cfa1cbc19915b1c18c52c5c188a12ec176bc16c1707433c150be7ec150afa2c129d6bec1149f6bc10b6bbfc109fd00c0fa83cfc0e63fdbc0dcd677c0da7ec3c0bfe1a1c0bdde2fc0b57b40c0ae9962c0a06ce4c08b917ac0896490c0829992c0814875c06f8d2fc058464fc04fd28dc04cd339c032fd3ac032d4dbc02fc1fec02db244c01ffdddc01cdbfac00df169c004393fbffed7cdbfed3f2bbfb60dbebfa4c911bfa2d4ddbf927895bf925fa3bf7e72bebf7d1963bf7c5e4dbf5da429bf5bc966bf4f3312bf215a4ebf1ab602befd6eb9bef46bf8bede3201bed4496cbed41c09becd3d1fbec62abfbeb57af1beb12cb3beacb59cbeaa6f61be9ea9fabe87ab15be84a9c8be7cca42be75a3ffbe6fe55dbe6de0a2be6c5968be65e929be648f94be630b1ebe5852f3be51e97ebe31d2bbbe25648ebe255390be2093a9be1a8c7bbe063965bdfdc6bfbdcb41b3bdc8f7ffbdb93d3ebdac4ab2bd64971bbd5e32b6bd5a7caabd53f565bd336280bd2dbc4bbd26eca5bd1f2277bd140401bd113493bd111641bd110c17bd0ff2e0bd0ab12dbd03c06ebcfc582dbcc4f30bbcb2dfbbbca0ce10bc7bf2fabc79c5ccbc77bcb1bc65b1cdbc62a10cbc5db755bc5bdf18bc557347bc551527bc4518c6bc1a6becbc12836fbbee4db2bbe29a7cbbd4fbe3bbbcc137bbb9017ebbb41f12bbb25680bbb0405bbb943beebb8a8272bb59e24abb55cbb0bb3e3d35bb27f301bb225882bb1ec25fbb1ca4a7bb092048bafe41d2baf680eebad51100baccad47bac990f0babe9490bab1ad3cbaae6398baab928dbaa70691ba8b3112ba8224ddba7c1443ba65ad8fba5ac480ba4f3684ba49156dba481083ba2dcac2ba20a055ba1dc367ba18bc00ba1557c4ba0fa0c0b9ee9250b9eb18afb9e547abb9bfcdbbb9a3c875b99e3bb1b98963a5b97a2848b96e0403b95c7db9b9565ac4b9560ae4b9513038b94b78e8b92e05fcb91ea011b9178038b90f3d87b8f6d6d0b8e33bd0b8e2ec22b8d338aeb8b67b2bb860f00cb85ffe32b84370b6b83c8fa6b82af858b8216eb3b81492d6b812ee14b8063abbb7f6ae9fb7ddb900b7dbc574b7d27954b787ad6bb77cbf2eb7726c7cb76fe0f0b761983db75de9b7b74d75ffb748b01eb7459290b7239a2fb7234a43b71943bab71878a9b7032ab3b6fce030b6f3af04b6d85ddeb6ac7e80b6a793ebb69c5c1cb67ba30db66a3b36b61e5019b60ef225b5eeeaf1b5eb077db5e2701fb5d67229b5d3cf11b58753bfb57633e4b56b06a8b55f878bb5378d71b5371c96b518c69eb5188914b517057bb515594db4fa0a73b4f3a108b4e88627b4e036d6b4df6570b4c85a46b4bda190b4bafdf3b4a2bf19b4662143b4619dc3b453eba8b43a7e17b43424acb42871cdb41f6152b41c1ea1b413d64eb4128b59b40cae73b3f71d17b3e71706b3df950cb3b4172db3a5947ab38f9644b38ad3cab386927eb3738088b369482ab3677977b3520e48b33cde8db330cbbfb32d3d6bb3108652b3012417b2f6656db2f1790db2e5f042b2d59549b2d47a0ab2bcb1ffb2a3320fb29e7e86b291fe63b26d2e71b268e078b25d8eb4b228f1a5b21bc975b20724dab20576efb1f94b33b1dfce52b1df2ce7b1d0cd64b1cda9b9b1c928d6b1b7f1aeb1b10c81b1b00c9ab1ac4373b1a99c5fb1a1da17b1a0aca0b17a20a3b162e670b15b2017b158acb5b157e664b152a893b151fe5eb141105eb13da16db13bfa74b1184b21b10326adb101be7fb0f9efa7b0f6c1dab0e0ff03b0db45d2b0d05e9ab0b216e7b0b1443db0b1310eb09bc74db09b3574b09553eeb09197d8b0615f49b0519b31b04ef7fbb02af280b01d7b9ab00665f2afd4cc46afd06450af9cc5afaf931d01af905682af8f9761af83fb95af82c25baf785cbaaf71d7cbaf3fa2b1af36272caf330212af32ef12af2babb4af124198aefec879aef03229aeed6cfbaeccc9d7aec9161baec26e25aeab395faea0702cae91d10fae8b3a5dae678fc0ae65cfc3ae61df7fae61d866ae4de9a6ae4a0d61ae4975efae343e72ae26c987ae1b5858ae1b2215ae103412ae0ad6d0adf51d1badc07acfadbefe3badba5840ada55864ada2c140ad9517a8ad8a3070ad776d5dad555a79ad5311a9ad4d166fad46894dad43dd5ead3faba9ad38012fad13f73fad068926acf7e859acf2d8e9acedfac3acdd61dfaccfc44daccdc1e7acc70404ac92e6ddac8ad56cac8718caac651152ac3799d8ac32bf8eac258206ac23024eac22a3c4ac1dfbc9abf67f64abf1ed8babd9a0e4abcb7832abc95824abbdd1bbaba80693ab82871cab777150ab625be1ab5ceb8eab358ba8ab2e63c6ab21868cab21520cab1c42f1ab1867c8ab00f055aafa6cadaafa6b48aacbc1beaac4688baaae0b5faaa3e6a6aa9fc1feaa70f0e5aa58bbeaaa4ce4b2aa4b261aaa440656aa41dc2daa3c8323aa0bc92ca9eee6eda97f1840a97562baa9330769a90dcbc3a8d521a8a8c0a40ea8aef2a1a8ac35ada8a5d1dca891fa05a87c9ffea8777a5aa8749b25a85f281ba84b8312a8417d41a8358455a81b4a25a8173710a80c3d4aa801c30da7fd7f01a7fa9823a7daeb12a7d87cf8a7c35550a7be44ffa7bb946ca79e8a03a7920fa2a7832b48a766b685a752df0ba741f8d2a73af586a73735cba72bdb63a71639eca7118807a70c7e08a6f99c59a6df015aa6db66e5a6d21a0ca6ceb332a6803ca6a67b5e55a6618a7fa659d09fa6492d6ea64425ffa63c0e49a61d03b7a5f9b77aa5c870eea5b04e1da59483e4a58f375ca57f1688a57ee85ca57076c9a5694f48a561e3a0a5473f8ba53c8e1da533780ea52e55f5a508dbd0a4fdd866a4de7384a4d0d29aa4d01e2ba4b0a1c8a4a7517aa47cecc2a44c7313a430eceea42bfb00a4272fa6a4223beaa4158ea3a405a754a402ca64a400e64fa40041b3a3fc4991a3ee9c5ca3ebdf2ea3e3d918a3d5996ea3c726bba3bd61fda3ab920aa39c3583a374c040a361e283a34ca0faa3430ef4a33b7521a32c1088a31fdaaba30c7803a307e0a8a3053b47a3016bcea2ffc515a2e7c3d6a2e5314aa2bffc6fa2a86430a299ac18a280dbc9a27ebd77a2699bf5a25cac4ba2593035a2552b47a2271973a2246cefa21d4fd4a2045172a1fca0efa1f82e19a1f67a3ba1f3b545a1e4e733a1e25de3a1dbe09ea1da3c82a1d91749a1a73ad9a1a6facea1a5be5da1a50f6ca19102a8a17e8d84a16491efa13e8dbaa1362e50a11e221fa11caf23a11bb591a111d70ba10d577ea1081d3da102d06ea0fed1baa0f22004a0ed7a00a0e93ee8a0db9d34a0d030c8a0cbf346a0cb94a2a0be9242a0b7eeeda0b26c6aa0acf1cda09c7102a097fad0a0969cd6a095cb94a08d9600a0741383a0680594a0671477a05b3129a05aed72a050a42ca046a5dea03b02f3a01206969ffc38849ff7b6a79fea743a9fe12b649fd8ddf49fb93a829fb1a3059f5e7dac9f5700229f4ccf439f4936ba9f45ebdc9f44149e9f3a6abb9f2faf4d9f2ef6149f2ab9b19f159a8f9efc6fd29ee7fde19ed5b7ae9eac69fa9ea440659ea11a7b9e5da52c9e4d0f969e46fe609e3bd0df9e360ebe9e251bce9e247e6c9e1bf8cd9e0ef57f9e03e5b99e02d8419dfcb0519dcfe76a9dcf3ebc9db81c8b9db634799d8f7c5a9d7d901c9d6f34649d6d1c649d5c4c819d5650289d4f8b1a9d4e6efd9d29c0229d28b65e9d2002bb9cff831f9cfbd2b19cf641b19cf29e249cf13e839cede0579cdfedd59cd2cea59ccfd3999cccb9299cc9477e9cc7fd859cc6be289cc6279b9cb523959c98fe079c74125b9c6e54129c5b6f099c50d5059c4483a09c2cbc8f9c26146d9c1625a49c11d40f9c0e73779bfef1569bfc03a79beac4c59be55eac9be29a659bdd32e49bcd56aa9bcb19809bc543589bb55e169bb295e09ba6fa249b9e84fe9b9a1b949b9335ef9b8c73f59b8140889b702d389b6d132a9b594e489b1c7d0b9b17ce259b1762fd9b0657539b04effc9aff73289afa95489aed38e59ae36e819ad03fed9acc6efd9ab7a4789a670b999a5ff4409a5c08559a5b88e99a4f30439a48c5499a4862229a38db429a0f54bb9a010e3b99ecfbfb99e388a499dcfcaa99d6a8d299a540a99995481a99896eb6998369d0996a6bb1994e37c49941a412994059f6993517289932663c992be58599249ad39917080f9906bbec98df205798d3ae2698cb766898cb6ac698c2878b98823e57987b2e3b9878b2c49876cb7198730a07986929bd9866653e9864dc93983e4661983a4f46982c753e981916a1981466d598119c44980be9949805b79f9800010997dc282e97d56b4f97c5ce9997b6649897ae63cc97a5eb6e979552459794742a978c8e8b977f45f49770e86d9769c3fe9762cec39748ef2d97458d81971dbbed97090a0896f1d60296f1c98696ea956596d6a66096c4725e96c3f44d96c210d7967b7b9e967af50c963ae6e69636bf8c96262df5961ef213960d4b10960726089605923695cf42d095c7ad0d95ae528b959469219587cccd9558ccb9954b5219953b58fb952cc4f4951f258594f790f794f1b52d94e5c12294e3936c94c0ace694c06f6894a099c2949c968b948b50f99482a0089481df069480a146946450ee9459621f944ff1c99443fc7c942dcdb29427b631941ac53e93ed7ce493ebf06f93e2c15993de37d693dba1f993d7478793d2b45b93c267a593bf302f93b9885593aed9c2934c9c49933fe56493387497931ec1be92f8ea0192ef6ab292e4bacb92e05525929fe8a39292a25492902dac928aef2092701d1a926f29d1926855f49257124392532793923659e39234394b922e997992275e4e9221ace092063c5e9202eb63918a5dae917d0dad91744fad9164d21e90fe22d590fb44dd90df5d2090cfd21690cf7b6390c88ced90c2a3fc90c1c8569079829090674762905cc2af904135b2903639df900b068f900552bd8ffd83c88fecca788fe5e86a8fe591138fd795a98fd0d6b48fc9f4248f99f10d8f95a0348f9351078f7929138f69271a8f677e9a8f5e4e038f448d328f40312a8f3a2fdb8f3019ee8f1a6e4d8f06f1f38f026e348efc82338ecc529a8ebbd9a78e86ddbe8e4f321d8e42428a8e2df84c8e29f6258e2169728e1f9bc28e1a73ef8e15c5ac8e10998f8df8afc58dea9b328dd537928dc88a5c8dc586da8dc39dfc8db193158da2b2f08d7f622a8d774c928d66e97a8d65027d8d5f770c8d58eac28d39f8ce8d1823968d06a1138d04daf38cda90848cd9c0198cc4672d8cb974848caef7b18ca4dce98c8c40cb8c77d49e8c757bf88c6727a98c671e5a8c64dc898c5a598d8c01f3518be251008bd7e09d8bcff4828bbc83698baf1d148bac3b0d8b9c317d8b88311e8b67f8698b5522b58b4c81df8b454ab58b4270cb8b32f5978b2fa74a8b2d96b68b2cf5428b1eb6898b194c0b8b0973808afeecbb8afcc8328af65cd28ad362338aada0be8a20d0228a1066de89ffad4989a169f0899b7b988985f56f8984b810897e9ee7896a4fa3896a105c895df40f8916d7dc8909c2af8904ca4588ee9a4088ebf51888d462fa88c6693988bae19588a988b5888e0073886994a18853740d884fb561884f58d3884925a288438c04883845d288333a59883268ce882ac77988191da287feea3787e190898797cb46878bf0188788da3a8786483387852307877e0203877562bd872c1f17872b41d187265ab88709793686f477c186d5888186d482f086d4140a86b52062868ca58a867eb5ef865859488637d8f4861a1e3b8616f74f8616c11485ffaef085ee5af185e7ca7085e03cf285d6539e85bdb88985a36e3185a207f5859c7a6e8582716985800b74857f93898566d1d485657ff8854a7faa8543b0088532d2c285316457852f3d0a852138a784edae4984d4492f84cc105f84babc7e84b6da3484ac6988849a7ecd8497f5a5849450088493b0d4846e60b5846e1f2083fae03783ee640e83ecc1a583df029e83b6261d839b47f5837f487e836e0ea68357e2dd835435b18353637b8330425f832d546b831f437d830ddfde8301b66282fa448b82de6e5382cffd5482a6c69b82a480be829e12fd8290714982755fe4825a75438246c74d82399e388234d0c282099389820916838205486381e6f63681e4e9bd81d28c7881a0e6ed81928a4e817b9d2f815b8fed81487f648140986d813c02ea8137093d8123ae93811cb94e8114dcd48114b6de8100479380f3e4bf80e3c30e80d9a89980c5c00780b9157d80b855ef80adc2ae809b738a809aa3be808c2538807e4846807b36248062be2b803a9c15802c7299801df6fe8016700a800b64598000d9827fee20427fc8f2eb7fc4e70e7fa787697fa6b9fe7f789edb7f76ac8f7f6c63fb7f59dcd37f426b157f4053297f401aef7f1828be7f07b0097edd06fe7eae80cf7ea21f217e9294597e8984a07e7f01d97e67086b7e62aca57e5ae7c97e5400867e52f4847e4a38c27e47d4be7e2d38bf7e2c80ae7e04fa777dec92837db7fb4b7d3b3a537d311a117cf3ebd37cf01c277cedf9a27cd9c7857cd314007cbab0f77cae965a7c85f7167c7a6f1f7c708edb7c7041e27c68e4f97c63a6987c5cfc6c7c55eab67c3d67a67c3888307c36a7897c35ae517c1fd6807c1c45777c0097aa7bf320107bdd5acd7bda26c67bd70f2e7bc4eb6f7b9f1c3a7b87b0e87b7af4fa7b7030417b6353a17b4bb2df7b4842d07b3598be7b2ee5fd7b14235e7afa8a697aec6bb07ade25677ad85faa7abbc0147aba74647ab80d6a7aaa7dd87aa7cd657a97a5347a8beabe7a83dc607a7a3a417a761f4d7a5fec977a5651117a4ac2fe7a47f63a7a2e8e147a25c5a37a237f207a1b7a027a1a90a07a0b7ec87a007af579e9139c79dd5ef379c4b6b279b1807479acf22179a7934779a6e7e679a40684798786a8797885b8796f781f79361a24790eb2f979018fd678f04cc278edbb3f78db430478d8c4c478b0d51578a1baee7897c3937887bcf87882eeb178823dd878757a1a7872cdf8785ef05f78566cb9783a993578318ed5782376f677fc7f1e77f4aa4277f35e5977d7c47877d2fdf577ca467c77bba2b3779f557a779aa5c07774d934777092857764581477407a2e773a74697712a91e76f4e16e76f488f376f38d7e76f3070d76c578e876be293f76b95c0076b4c1b076a2792076a173d0769b48087690f53b7686edc77673ebd9766601cf7659017c763563c8762c8dd776007f0975ff503e75f59f5b75ea498d75b27b4475a929a5759c12cb759a1119759221d17591a45e7590ddce758944b775814a677577f041756c7f567564ee257564bbc07558a9e2752f2705752b4e83752aa408751bea6275079a0b74c6fd9974bfb9e574ac3fff7496a73f7484d126747e9daf7464e1797454b45b744cc4777401495f73f4ddf773f2132f73e6d427736daff4733cc823732f0030731fb1ac73133ca472e89b0272e7db1b72a76925729e844e7298bfcd728bc1277286ce0e7264c282726393657261a87472355053721cd8a47213dbb772070a3072027b737201f76571f4d4bd71f2306771e70a5771df8a9171cdd62171bb3805718a34437182dc907174fa78716e9f7b716c134271645c8f7160a70b71434b5d71384dcb7135c898712653bd7123680b7122b453711113b470edead070b2728370a112e970971b57708730947071adb3706af603705451ff7051e832704c6595704069866ff8f4706ff7de356fc5b65e6fbf446d6fb8a7db6facfca06faac8926f99c6536f8780ae6f8634116f861b086f81b5426f72edca6f5775736f56a9826f4168856f32dbab6f2ab7d06f1a3ebe6f11a8046f0f2db46f0b9b7d6ef4095f6eeeb5f46ee879916ee6cf226ee4d3c36eddb0726ed8d1e86ec0855f6eb482776ea5a3e76e89403c6e83e3b86e70ff546e5c40586e58accf6e56a3b26e4c78166e3f6d8e6e217fd26e20ff976e14fecc6e0d9e736e045a1d6e01b57c6dff9be56dfc062d6dfae8b96decad046dea27576dcfedea6dcb27556dc8c6a46db6bb156db5a3196db348126dab872e6da098186da0273d6d948cdb6d861aba6d78c2d96d70bd276d6224196d472f956d3164ed6d24920a6d246c8a6d07676f6cf744e06cef5e766cd307386cd2b3f06cc989916cbea9206cbdfd156cb8b9ae6ca758c06c7c49976c4f1ec16c4305cb6c2ce61e6c247d4f6c1d8b126c1b76156bf598ab6beb9f056be9630e6be59e506bd0510e6bb027546baac4076b8d9c8e6b6a94676b6536236b2753996b0f4fe66b0b83b06aed638d6aaca9aa6aa335be6aa2fe316aa28b5d6a8a1d386a84595a6a7fd0a56a577b9d6a46f81c6a3803e16a3041ec6a137dce6a02369069f1ee6f69d7ac5469ceedd969c4c71969bcb9af69a96365699b1a4d698f64ae697fc475697c86f5695999bc6950a97c6942e82b693e954b691ad211690b2eee68f58e5c68f2cd2668efa3b968e42d8d68e2f00268d7542568cf90cd68ca215368b5639168b0cc2c68ab8b216895ab1268904c496864c2416860e2536854e4366853544e683b834e6833b62a6829bb70680d032d6801165c67ee832367ec93b167c3e81e67b65da067b29ff567b0eda767a7ae8367a52c3a67949f6e67920aa4677bc3e467757bb56757e185674f71ab6746fd85672f643e66f41dfa66e0dae566dee66f66dc252566db396f66d0cb3f66c8aad066c1109566bb9b6c66b44bcf6692c8226692b2486688191c666d3e07665403c5664b1eed66470e436638ee486634014d6627708366247fdf661b0a11661961d766123d3f65f30f8b65d807b165d4261965d2c5d265c9081b65b9a31f65912332658ad83965869958657e79d0655ddd58654d413d65419b7d651c6a0b64feaa8764f6b2d964e44f9a64d10cc164bf183964a9c2df64a92b0564a771676497cc2d64943327647ec9fd64479c3f64098aac63dfce6b63df036a63de16d763b93b0d63ade84563922acd638b8a656374bcbd634ba08c6328148f63219831630f168b630912b36305ac596301856562fda26562eedfed62e99d6162dfbd4862d811f362c2195662ac0e2c62a1ded56294e1c4628046566263ebff622ede626225b521620ebc9e620bcf4161fc55d061e65fab61c6171361bfb73061b924a261ab8bb1619e6e0e619575336188807861818d74617ccf126167d4886162051a615c7e9c61509917614f06fb6136003961327cbb613126aa6129b2e9611f4e3561142ca961008a8360f9db9260ed518c60e005c160dfc5a160c323ec60baaa5b6073d7a06040f4fa6024d5cb602346da60159d5660009b235ffaa0535ff44a3d5fe666565fd41f615fcdf7d15fc7d8165fbcbed95faca96b5fa2f1e75f9ede8e5f98a7b55f94883b5f8f07335f8ca0e25f76dac35f6682665f358e335f209f335ef4f3e95eeeaac85edd85a85ed4795b5ea8562a5e9dbca75e8c2d8e5e87bc585e85f3925e8399565e7804a45e5de8685e5702c35e45345d5e3614be5e2ae5a75e170b7c5e010bec5dfdb5805de8e26b5dc582f85dc2a30a5dbe7b475d8d612a5d7f71b05d475f965d46f9385d31a4bf5cdad97e5cd109515ccfcbba5cc4cb9e5cbc73665cb095345ca30c775c94d5c65c7005495c5fd9d95c4e40755c49d3395c4756205c2c5b735c1c7af75c085a235bf036005bee57375be7e54f5bc821ac5bb587b85bb4ff1d5bad56e05ba47fc85b999f9b5b976ade5b93ccc35b7707f15b75cd685b71a8845b4c3ede5b397a325b2a9c445b0443865af663f15ae1f96c5ad569185ac6db925ac465965ac3cddd5ab955e15aa3b2ca5aa2af325a912f995a7f71d55a6f09da5a627a1c5a5980915a4045485a3888c55a26ce185a1c7f905a19a00859f2cfa659eec05559e2b4b259dbbe2759da836c59d15f5559d037b759b497d259afe1b359ac1ae059aa81d459a71a34599e79de597564c1595c36ed5959106f593f581159220c1d5920f99458fe440d58f58b8658ec6e7f58cf983058cc027858cae50458b77cb858b5e39558b54edb58b02f0458a8c7ff5898de40587e10f5587906e95865f6945852f59c58505922584801515839bc99582b9e875822cbb358114e9857fd5e3e57d9c45757a0522057a00a65579aef31577ea4c0576c6992576b627557613bd05759ea1257544a3e5750f3e0574fb760574a1ddd5747603657430e70572452e5571d1493571139555703fc0056fce26956f6657456d90cd956d685fe56b77d0056a478a0569f196556825050567d55295659dfc7564d132256326c0f5623d0885606d81255eced1c55e02d3755c7dc8255c2414955bb577355b96cb855b25e8f55ababa85599d4ee558f1dbb558db22c558d80a3558706b855847975557c4426556b5eaa551a55ec551946b8550096cc54f9cdcd54ea06eb54d8a90754c47d3354b48ba354a5d88f5499a5ad5498a25d5492b29b54906d36544e6953544d6ea7544c37265425650c541775a4541451eb5412d85653fd971453faf51453f6966353ee91a153e4b17153d7c72153d426a553b2909a53adfedf53939eea5390638c5388286c5382821a5373139553612ad753361ab5532cf8ff531f5503530d441353070fd652fb926852ec3d5652e1534852de724952d0164052ce5b1852bb56c852b8678652b17fcb52aefd46529d5e3752842b5b5280956052715e345268fb16524e7ca75244bb8e524475e1523ed243523086ee520ef998520afdbd520a7ded520684d3520606165200fe8f51eaed8551ddda5651d8db9a51d430d651b5bf5a51b0555e5191d68c516957bb513d5812513808af5124b64d5102186b50f8873250db18cb50d9187a50cac17c50bc722b50b7de81509659ea509183d0508ffbc650776a2f507198b850685029505dbf195057aa465051198f504c87c250495b99502f54da502e8a035028ace4502343e0501194d44fdb577e4fcab8aa4fc96ade4fc6a8c74fc2f7c64fc1acd04fbe9c8e4fb6e1ac4fa96a1f4f9d74f44f81fe2e4f791bac4f6422044f5f64e64f532d664f3d4ae64f3c09664f13c0944f132fb54f12738b4efdbd4c4ee5dc334edc230e4edb88994ed406d24ec6b43f4eb950684ea3f18d4e9738334e8fce3f4e85e3bc4e7495eb4e7462574e4f46394e3d47404e3d40264e3bc2ab4e31aba04e206b884e0647634df95ca64df444824deefb9e4dece3784de1bbb94dd1834b4d9599024d8384be4d751af04d740f814d5f700e4d5272f64d1c11d94d181f3a4d11bb934d00cf6f4cf765ee4cee40804ce6fad24cdddd794ccd5b954cc640b84cb667234cb219894cac4d034c9bfede4c9598c54c932cec4c8528904c55ac764c4dba564c00d2444bf26c374bd2c55a4bc56a984bc48da84bbaa3bd4bafaef34ba6c8814b92b18f4b8510e04b56fc404b40ac8d4b3febd24b272e224b24c5c94b1382354b0d8a1c4af31db64ae821dc4adfc8614ad6dd794ad53d654acc9d6e4acc29444ac47f4a4abd0c324ab1cd0c4aa06e334a9f2a6f4a8a718f4a86cd574a8446f74a838ec54a7a94c04a61da254a5c9d2d4a2931114a21e7df4a12ceeb4a0f14e24a0d3ae04a0cffe54a09ba1e4a04044949d0328949c2e07049bcbee749a05e4349923751498eca7749710b9d4960dc0b495f548549571e9e495632434941b32c492645e1491ef0ba491501104900597148e96a0748e27ace48d6c01648d3cf8748b227c548acf8cd48a1cce148a04daf48855c52487a3b0a4865d4c94851f698484f80344849056d4846cfa84843cbd1483c696e483429c948306d1748246504481e5e15481c65844811576d4802fbb447ee0caa47dec05a47cfca5547c3b2eb47c00f5e47b1146547aac8f7479dd0a5479a454d4786af8747850dcb478088a6477e0a2a4758ec4b4746017947386aa546fda91a46f0184546aba3bf46aa81bd4681f09c46707faf4661ba6c46609b5f4647184a462dccdb461a46b8461a29fd4613ce6f45f8bd3745ebfaeb45e650da45e5d02b45e0aa3545dac00a45d3f0b545c2984c45b1735845af195445a9eeba45a7dd66459e53f9459bcfd0459855bf4591097d458cbdcb4588fb04457ff20445665a6245508eda455069a5453f96e4453c4cde45392cb8452d657a4519239244f8e6e244f1e60044eee13644d99cbd44a2b736449ff4bd4487c9234460ce26444e5ad44431a68244246a33441e90c14417eac14413a7e3440d394d440a8faa44082d8944053c2443f1cbc043e5c50043e3f87743d3c7f343d2367243cc7efe43bf931143850cbf438337e6437003a0436495f943649160435e6cd84351bf8843514b2443407b414329108e431265ef430bc6e7430779b642e687db42e3765842e16d8b42dda32242bc1cd142b501a142b15fca42a854a3427bd506424157a4423dcab4422ba26e422a0322421fe70341f40fd74191bd8041839e7b415a66fc4154d0cd4144d2d34123c05b411f4670411ab688411667144114e77d4100a05b40f70b1a40f6895240f3bb6840e9aebc40d9f08a40c70cd640b1429940ac96ab409805284097283b407ef89340714c5e404d2efa404c91cd4021529a401c8c4b40188e874005d2393ffe49eb3ffa15bd3ff64ec13ff166953fed294c3fe4d95c3fd003273fcde8003fc82ee93fc6c0993fb45e073f8ff7de3f8d31633f83b6903f7272cb3f38d9663f25d2d23f2230703f1d6af23f0bb6ec3ef795953ef505113ef47bdd3ed4cd173ec7b8193ec1d4bc3ebf1fd33ebb03ad3eb72a7f3eb4adbc3eb1dfc73e6bd15f3e5d18513e54d4ce3e42e2843e40745f3e378cf23e3548bc3e002db43dfca4673dd42e543db961e63d9bdd693d869a503d81a9f13d40ccc03d359eca3cefa2dc3cca90173cc7e1913cbda2ee3cb4d5ba3c7123733c687c9e3c65d3e93c61d2d73c5aa7613c476e933c2f63853c2eb1873c2bd9c93c279e8e3c24b3ed3c2129223c1e30f03c0d6e9f3c0320d33bf4f99b3be00b973bd062e83bc82bce3bbbbcad3bb419963baccc1c3babf1e63ba56c2f3b9fa5c53b898a733b8615063b7259c13b5522c43b4f76523b2321293b1835e73b0254523aff45863afda8a33af7c11c3af75aaa3af606973aeef3653aee1f123ae95a9c3ac8501d3ab923d23a9eb45d3a93bd7f3a84c0823a618f193a5300e73a4b998d3a49d4143a2f3c323a2558ab3a2095973a206c1b39f48eb839ec5e2c39c9a10b39c8de96399eef7439801ab3397b7aa1397a17883978691e397859cf3977f843396a3eaf39630e6b3956bfec39560a29394f27bf394aff02393b2de3393ae5ec392ad17039246ea5391d51bf391ca3573912e900390d17fb390a462c38f81dfe38dd22fb38cd11e138c82f1538c667a538a8a61c3895fb963886b7c4388417633865ba6038641c463857ffe4384f0a7a383f173c383c868537f5421437f40fe837ee70dc37e69afd37ddd8c637b833ca37aa50e1378417553781ab2c378029f4377fb0e537683ed9374dc0bd372075f63716a96f36ff593636d0855d36cdb54836a6918536a34e3036979a63368316973680db1b3674811e366db17d3667dc543667a4c23665cc1a36406a1b363e5489363b01c0362e5e8d3629a9223617f44c361444743610dd2f360eb8cc35dbd67c35d6fe9335a65b5a35a25d75359f77f83584095c3583c869357c4ac6357955c135766c5b35706a7e355ed302355a91c4354d2e6c354b7cba35450d06352d3e813525754835212110351a837935039b0734faffb034f8d55e34ed2a5434e5b87a34e4fa2034e3c28534b8a19134b8922a34a5e87834a3b987349e4002348f27fa347b7b493466ff71345ceda5344a1f91343f541e3412b663340fceea33fb7f7f33eba7b033e8ce9033d5e68d33b9665233b5b44a33b1d9ab33afd24533a106d23397a466338da4e233807fcb33701d03334c305c3339be6f33357a87332b951e330945bc3303c91d32e6abc232db937632cd32b832cb963932c4f6ad32abf7f9327618ca326c15033269859c32535075324b45ac3245e7be323a9c103223e8e9322078a93219ecd23215d38e320ee12e3204c39932024c4831fe113531fe0f3c31cffe6031ae6b6b31a5363131a075203195388331808756316ece023166a28231572e46315349b5314c27293144a78b311488cb31099dd930f458c630eb487f30e5721630c61b9830b456a230b3700430ad2519309c9378309693813086ed8430855dcd307c43923075b52b306c64c4306105c83056bc16305699cf3054af5930434d52302defcd302dbe4b301fb77f30044e602fed749c2fd9a0452fc1641d2fae70dc2fa5e5802f84c2062f81252a2f6fb7372f6b65ff2f6128872f6029d82f3382712f32ddf72f17d1d42f14077e2f072fe52efbbcf72ef38a542ef387df2ef209d82ece59a12eca63152ebb85b72eb84ff62e87e3ba2e75265f2e367a9e2e1f2d0f2e1ee5432e1d83e72e18e82f2e13f9d32dee1f732de429852dd3800f2dcdf8cc2dcb1b482dc68e202db9235b2da4fef82d7f34e72d6ef1242d6702922d592d322d22c2282d1a446f2d19da7c2d0df17b2d055f3b2cf651f12cef8d862cd4ef3b2ccae5b72cc94b9f2cc817f32cbff0f12ca68e722ca5e3572c9026142c70eab02c7055662c6c53e22c680e272c4fa66b2c1f966d2bd2b1b22bb350fe2bab2ba72b9e75902b8747e52b5ecda22b4df8552b4d75b52b4017272b29713d2b2679d92b12f7652b1255142b0e7d5f2ad927eb2ad821a32ad0de8c2ab55cbc2aa9d6be2a9eca912a90815f2a7203732a62789e2a5ded3c2a5ddf642a5ce3a22a1cd2a12a1a8ae92a1a40ef2a15ef6429ff1c5f29be933a299459162989edbc297b0446297ae62729705506294735762934b0842929af652929205d29286f1c29256adb290c4dfd28dbf54828db478528dab85a28d6707e28d2b72828b6712128b5826f28a7f0ee289225d4287eb69e286ff96928680b53286348a1286208a5285489a3284f5136284eabc82834436927cb435827bd9fe027b035dc27a86a2c279f13c52793d29c27851fea277e34b42773559c2729d46b2714915b270c0401270abbcc26ef44a726e99a7b26c7c67c26c5a4a526a9eec7268d2117264f30fd2649d380263417192633f59426271a03261c4af7261abf612616505625fa9eca25de591f25b61eb1259c52c72597593a257d4ac6257b808a255dc9bf254a73c3254a3c1225492a3725437508252caa762528d6222513a8602513048325046f962501d54a24fd850624fc577e24fa90a024f8ca9a24ed3e6524d4542124bc29df24b660db24a2eec5249d259624999d562478f05524607c90245b9f8b2456489924500c4324467418243001342427fe2324172d8d2409370323ec813223cbd0c323afd74923940652236ebc65236885e123669b01235fbc29234973032338deb1232c9269232796eb2318018a2317542d2314c67d22d3252a229eddfd2294e0cf228a5a05228a10e522889a612284bf802282ace7224f7418224c11052249d19d222bfec6222a9131222363c7221bc36c22057f4a21fd296721e8c9a021dbd83221db631221d74ed021bec57d2198462f215e2faf21545f0121528b9a2150e086214d3834214cdbb02137dc4c2136767b212c7fb421278cef2126772b2125e3ca2103550b20e9313520de75dd20ca222220b21347209ec058209c4ab62092a188208e268d208a10972082e1c5207f4a9c2075b12b206e8a92206436c420401280203fcd0320263a592024ffb7201e75b020188b4520065eaa1ff891791fea7fc41fe93f9d1fd50e241fd487761fd005f61fbc937d1f986ee51f69e7cc1f2c50831f0bd3f31f0192f11efcc9601ef2aa2a1ee700881ed7de9f1ec0497e1eb9bf231ead95ad1ea7e7461ea7635a1e8d99341e87cd1d1e6ee0b81e68ab741e5b4bef1e4c217f1e39691a1e23e9cf1e0b72011e0423511de0adde1dd78d191dce33b91dcc39c21dcc00df1d9856161d87e53e1d4b00081d494e7c1d4883581d42bc4c1d332dd51d081c0b1cfaa6261cdaad351c9ffaab1c9d79721c62d3221c60b9171c5a897b1c4f3c5e1c468f9a1c4158ba1c3a2c4e1c2f105d1c2ed75e1c1e35ef1c1414441c10bc971bde2de71bdbb8941bcfbc8e1bba81351bb2d78b1bb1401f1bb093c71b9e16de1b9afb8f1b97bdd81b96745e1b83133b1b70ac751b6fda641b6c8fc31b5c97dd1b581f6e1b57ea941b3c55d21b117df71b04a0851af269141af0898e1aea809d1ae88aa11ac58edd1a9d19ba1a95364b1a7bc2931a4531aa1a3b87bd1a3a678f1a31aa921a1ca87c19fbe84e19f5331619df333319d9a21419d90cb719d7654319d2435019b5721519afd99c19a8b98119a4010e199e55ec1998182719708a4b19621683196105bf1950f973194b6e82193c02fa191be6231913386518e8e47a18cd78ca18c31fca18bc7b2c18b419cc18a52c9b18a37c5a18a2e8ed18322327182a8a61182552561823935418197f1317ef7bc717b2786017b1417e177fb33417786ccb1764a712175ec84817453422174241201740aa20173f9c11173d564e17399823173116c3172c37821729feee1726c48817267b971713ff2b1702ddc916fd611d16eadc3d16c10deb16b13c7716a87e4516a6549516955b9016938df6168f5cd9168af5fc16834d49167ba55116787ac816574430164de1e1164a20aa1647721a163c73ee16363d3115f731f915f2d5ca15e70d9215e1865715d5a0c115b68e0415b1360b15932777157f24ad1571bdf8156c3e4e15697dcc1538533f15322d13150bde3714f4de8214f0f6b414d0e5f214cd7e8114b8455014b3493b14a273e214a05abc149df6221483f2f5144fb1c41445b575143b32d6142260d8141731c1140293c013f9346313ed626913ea050713e8832113d6844613d46e5813d3fad913d3e41413d14eb713c0317613ae1f98139672b31393cfa9138bdb6d136864271354609a134a297e133e26e3133b37031333517d132b86de1327c62513267eb01321e841131e26a112fee4da12fcec2a12edacee12ecd35612e04bd412d8ee5b12c8f28512c577c712c3132e12bac62012bac0d812a84a1a12a35f231274a053126a17bc124b037f12398b721237a82f121d5a5211fd4dce11f99f1b11e2729b11b9b12d11b3fc4a11aa4b7c11a2d90f119fd38e119322f6117a7973116f412d116c377f1147c8131137ec8f11320d6c1116160e11133b5f1112ddc210f1f8aa10f129e610eabbac10a2ac47107d582610738187106d5d85106c8d8d106755851047a5e5103c82c31029b5571026899a1004a27d0ffc2b2f0ff812930fdef7b10fdd0d2a0fcfe30c0fbd108d0fb4b3a80fb0809c0f9ff9e50f99f5a20f8918c00f84cf510f6732820f6121650f535eb60f4332e40f3f9b7b0f3cd3ab0f17d0e80ef5674a0ed6fbe60eca5f940ebcc5500e9ceb8f0e923f540e7e326b0e6fbced0e5a0fec0e4a0f030e4033a20e1ef5930e13048e0dd70a470dae84440da218260da1963b0d9770130d85196f0d81b08d0d6a21750d5b6ce70d44faa50d3154f60d2ff2e60d220e630d01a2990cff91090cf2e9790ceb59080ce57f070ce547c50cdc68a20ccb2bd00cb089000c8bd7e00c86d8980c8467b10c4453520c42177d0c4028e30c3b66ee0c2b19b10c28982f0c20dcd10c0c72330c0426430bf9001a0bc74fb90bad36db0b8e53b80b82255c0b75cdc30b5f028a0b4f46e70b3520680b0c82200afff60f0ae032580ad050960acab30d0ac39ec70abcc3940ab9e6620aac1a1f0aa6e04b0aa1e7030a8c3fcf0a83794b0a6a1c3c0a548e460a48cd580a3153720a266ac10a1c220b0a0b190409feef1409edba4309d52b9709c84443099f37cb099decf0099982870998bbe409867a730973ae6f095eab340957c96809576f190930f16d0924472509142ee2090ded4208fac21008f3d42a08f2818a08d89caa08cbd25f08cb108d089bd6f5089a21b808845efe0883cd97086978020866b359086313c9084527c3083d852f08314a66082e173f082592a1081e4bc908185c8f0808e590080363b807f1b70d07e8b55107dd3fcf07d4417007cfd30c07cf9e1b07c8a57907c4a138079fafd1078b328207894728077678e0077231ff075830e50752e7a70749d0ba0747db04073a45f307394e9b0734b5a4072b29dd070b940d070b3a6b0703e61f06ea8a3f06e5479706e0055a06cf459b06c1d28106b8b4e006b490bb06a1537f0689762f0684479a0683dd29065d45a406472725063f34830601b67d05eb38ed05dee53005daea9505d2628b05b5d25c05ac2e380586357b05809f7f05623711055d4f1d05586d3e05524330054bbbf105415cd8052a866305060c930505098504c040e004b6c4fd04aaeb8504a02b940475090a046beb18044e2478044bed010446925804462751043cd6c7041e58b404051d2803f76e0803f23cdf03eb952703e79e8b03de8f4d03d4864e03c59d7803bc000703b7178d03986644038dbf6b0382a37d037eb3730378b399036a82af03699b2a03686f38036829bd036676ab034b14700342791603387566033396a203334ab7031de2ab03102c0602ec014c02dd1ffa02c1fc3902b8f69802b6098f02a457870287442e0280fea9027fdf31025f115a0251559a0210a66b02107f05020cc85a020c0d9e01f6226a01f5ac3101e6ccde01d31d5001cedc1501cc48da01c914a001c3ecb901bf7ab101bd464501b99bf10198d5f6019052da017105b501708bf5015d299f0154d47901403abf012f26470117c46400f1053900e602e600d81ecb00d746f800d7185a00bdac6600bc2b4700b709dd009fc6dd009f577400966235008a709a0086ddf20085702b0080c00c007e8bbc0053b45e0046f4ec0038d4fc0007abc4
  | 7 => 0xfff8b317ffe0d3c4ff8c2ce9ff27f838ff130cb3ff0c52a4fefd3b05fefd31fbfee58eeafedc4f47fe70d1a3fe199ec4fe128e7dfde69c8cfde5d6defdb54572fd6a965efd3b0dfffcaac22efc81cce5fc7b39cffc76ea90fc71f490fc435ae0fbe992d4fbd4464ffba486e9fba2b1a9fb74fe8afb3c89d3fb2d7220fb1c9368fb10952afb02a5d6face35a6fab32b1cfa59df4bfa58adbefa3350d7fa0a59e5f9482f85f8fe436df8ed1ba7f8e3c26ef8bd9348f88f3863f86d4162f860f67df846fed0f83db903f80e4583f7e1b1cdf7b40908f752eea3f74c1b57f745a71cf730a263f72e5226f7274bdbf7068272f6e9453df6dcb3ecf6d3145ef64d009af62a671ef61ca925f612eecef5e102baf5d47e62f583ebddf57340cbf5625d1cf546c555f52caeecf4f6a246f4f415b6f4b8775df45c21d7f4516782f41f75ccf414c351f4048d1bf3ce8f31f372fbdcf3173615f30f9cd9f2f6b0bbf2f32197f2e3c1cbf2decaa8f28f5a13f289631df283964cf21b8160f20f7fcef206e3c2f1ccdd3bf1a4b695f180ac49f1591ad2f124dc50f124db48f0f93f9ff0c64a0af0b96c20f0aaea10f0a57ceef0863819f0796e6ff062fae2f01bec64efa35a6aef7f5919ef553a58ef247065eee4da9beee2bd83eedc0a9aeeb79c1feeb5523cee93329fee80fb90ee79ffc1ee4c2cf7ee21d69cede63ddaedc920feedb3f910edb3cb25ed4aad97ed09a0e1ece7fb2fecc34158ecb2ad9aeca5e742ec992f99ec8d7e24ec8d735fec286555ebe755ddebb0c5e8ebad364ceb79771beb46b9e7ead5968deaae2579eaad90faea8b9178ea876b3fea2e9947ea2b903dea1ea3b1ea1e865cea17d122ea06ff39e9fa6ba4e9e726d7e9ba0d0ce9b79e78e9ac3be4e9711d1be96abad0e9285e02e8ff16f7e8f0f13ce8de3432e8be962ee8b3a47ce8871907e88596e4e84cf9d3e81618a9e80cc896e7f4c15be79ea648e79c7589e740fec4e7199200e716190de70fdd64e6cacc6ae6bef115e6bd5c2ae6a68452e670f2c0e607d722e5f1187be5ea700be5db4d53e5c3ac47e5a0af17e52ca7c7e518ef9de50f5266e4f87696e4967878e4861c09e46d070ce4587222e4329341e4182bd0e412b458e3f5b5e1e3d897dde3a1075fe39dbdabe3896543e35f34aee35973e6e3101797e2ef7a9ce2c945bae2b1ae18e29ec1c5e2919af5e2358d0fe1cb36dbe1c30a75e1b2505be16d9e2be15b4916e0f34f3de0db6ed1e0380f5ae0059ab3dfd693badfb83515df8980a7df1de9d2df0b9f33df04400bdeee74e7dea8f612de8bc4eede8632e1de5464cfde035ad9ddd8ac4bddc6ad06ddc20781dd6bc1bcdd4df88bdd403136dd093b44dcf03307dcc0236cdc909b0ddc68b1b4dc5fbb9cdc50a894dc405423dc3c3f37dc2579aedc1d6a33dc16d68ddc129cd6dbe3ff38dbe31477dba47381db791869db54c858db4ef1bfdb49f72edb25f668db1648abdb08cfdddafae1aedae0b3acdacc06addaa7c143da786fd2da7356b5da69be2bda503116da214464d9e2871dd9e03c6ed9bfd977d98f75b7d9842ca9d97c81e4d95b3194d95a1924d910c265d904d28ed9021efad8edab39d8d0c4b4d87aae76d866d3d9d833fbd8d818d725d806178cd7fbe3b5d7db409cd7ac909dd7974270d777a6c7d76afdf0d753080ad74603a1d7279bc4d7042c16d6f81365d6d91285d6cfb66ad6c23ca9d6a12c38d6987d0bd680c233d66f5562d66261d8d64e9d2bd63fc4a3d62fce4ed60b4f55d5b4db42d5b19752d5a592d8d58d6ec0d5820ef3d577be5ad574e0bdd557678ad5527d52d5447873d51e6fd9d5035e27d4ca37c4d4c49e2ed4176a4ed413830ad3fe1d02d3d39f75d3b7aecad33853afd2c8e708d2c4bda6d2b8d5fed27c038ed25d0d48d2555446d23832bcd1c2abc3d1ad7bf9d1a7c066d14a6fa1d143b2b1d13962b3d1321a8ad112000ad101884ed0d7d36dd0c9da30d07e65bdd0377787d01437dad005aa63cfe1b0f1cfdf36b2cfb22892cf53d5becf0b4081ceb85648ce8b663cce88cde9ce693240ce4783edce448987cdebbbd9cd85accecd736a86cd54558dcd1e2944ccea72cfccae5b9acc5352dccc2b4561cc25ac64cc086193cc05094bcbfed1a0cbf62405cbd701b4cbbbc5adcb822b68cb3c3767cb383fffcb02d045ca8b7f60ca72cfecca70e442ca679126ca43fa85ca38c22bca0939ccc996b5afc99673efc983ef5dc97b2b66c968a990c966476fc93e367dc9227596c90bf2f8c8d18ea4c8cf0352c8b1f0f8c8ad3ca9c89e9527c8994bdfc88ada18c85ed5d6c85a94b4c82b79e7c8102d81c80e4f64c77df351c76ff136c7490ae1c73c5526c72fb7e7c6ee01d0c6b3fb83c6ab8c99c6a7893ec63e83a3c5eb1430c5c7ead0c5a9270cc5a7c999c5a2ee58c57d6c47c56a3bb2c542c4abc52e50dbc502ff75c4fe2982c4dd4752c4bea260c4ab72ddc49a9e41c4898071c485f142c480ca45c41bbae2c40b171fc402a87bc3db0097c35d9089c3408b87c336d024c3356e6bc2f05d19c2dea6f8c2caacfac292f23fc2312062c207910ac1db47a9c1daf9b6c1cfa1cbc1c419e6c16bf0e6c150be7ec11cedcdc1181ce1c0a809bfc092fd1ac05bc197c014ea41c007bf1ec0054bb1bffed7cdbfe561e2bfccda64bfb86648bfb1396bbf95c933bf925fa3bf558652bf215a4ebee37f55bed81878be87ab15be7abd3dbe728f77be667dd6be5dce57be31d2bbbe1fc4c1bdfce91dbdf11095bdc6f87fbd9aa06bbd970176bd947fa0bd86e3c0bd65880abd46e60fbd461f50bd2e4644bd2dbc4bbcfc8b05bcdeb61dbcc12dd2bcb2dfbbbca06898bc9e1b10bc97bee2bc77bcb1bc3c2d61bc22b1f8bc1e40cbbc1a6becbbd01adebbc5393dbbbcc137bb4d076cbb39af2ebafd91debac0a2a7babe9490bab1ad3cba9aca76ba8224ddba8170b0ba23acc3ba1dc367ba0fa0c0ba0a7d88b9b728adb9a9837db98963a5b97a2848b9560ae4b9178038b8cc852fb8bb6f0ab8802cebb869f9a2b84fde60b8473ee6b8446e13b826d0d8b814e5b4b81492d6b7f6ae9fb7bcc8bbb7bc9944b7ab9036b79102dfb72ca4a4b72683b7b70cd964b6daef71b6d85ddeb6aa410fb6a554f1b66a3b36b65333ddb633de3fb60349fbb600347db5d67229b5ab2630b5a418a6b59f19acb590ec49b54f59d0b5378d71b4ece611b4d6d9d4b4c85a46b493d9d3b453eba8b4300fc0b42871cdb3ede9afb37ef890b37d38f4b370a017b36e0f6ab369482ab2e7ae6ab2de4846b2ca4e48b2a6ef9ab29e7e86b295da04b267d425b267273eb2442ff0b237750db230c1b0b208f41eb1f6a819b1e6ac7fb1a99c5fb19e57c7b183b5deb163f018b157e664b0fc0901b0c3286cb0a7f7ccb0927651b06783c6b05745b7b0304328b00665f2afb068e3af83fb95af785cbaaf308e9eaf013e54aef13509aeebb72daeab395faea0702cae7492bcae65961fae4975efae2fd3e6adcf6e31adbab13dadb971f3ad996361ad98c15aad982640ad45c09ead3faba9ad38012fad274864aca8a779ac55402bac390dbdac23024eac17efffabfc9c83abcfbc2cabc32f6bab924e22ab8040bcab78060aab358ba8ab25db7bab0fb314aaf10e63aac04470aab3fee3aa62897caa3dce8eaa12b560a9e5a8a3a9b4fb97a9a814c3a97f1840a94fcd1ba8df6d5ea8a4e166a8936483a88bee76a88317b0a87d0930a84ca5eba84b8312a8358455a81d1d8ca80c3d4aa7be44ffa7ae8bd3a7866d77a77064e3a75fddf4a752df0ba740ce55a73346f9a71639eca6bec9e9a6b278e7a69f043da6901ef7a67ffc69a658179ea6336dcda628021ca61d03b7a5ffd5cba5c8452ca5a827d7a535677aa532d148a4e7f4dfa4d8f4c8a4d67b22a4d0d29aa4cf12f6a4a96c69a47d8a37a427aeb1a4272fa6a3e1b99aa3c726bba3afc48ea3a1da2da39de237a34e39d3a33ec7c4a33b7521a32dc315a31fdaaba3090381a307e0a8a2d97b22a2d28620a2a98709a2976316a2730a78a243d13ea203f4caa1fca0efa1fc4c63a1eee457a1c496eba1a50f6ca188260ea16ed67da161c91ca12a4e58a10440d9a0d153a1a0d030c8a0b29b82a0aa7413a0a1cb42a07122d5a056e705a003fe0a9fc39c3f9fb26d489f8f61c69f6dc3869f5ed4fd9f37269d9f2a84e89f09e5299eeb4e6c9ed3f2cb9e7b33349e62f19f9e4788fd9e46773d9e360ebe9d908fb69d8ee3b69d4837ee9ced375f9cab41ed9c6e54129c6c470d9c5b6f099c1fc1109bfef1569be55eac9be29a659bcd56aa9bc09e6f9bb092ae9b9e84fe9b9335ef9b5733d69b01bce39afa95489ad89b2d9ad03fed9ac20d549ab7f57a9a9633289a73920d9a670b999a4f30439a213d4599ecfbfb9988ee8f996296bb99448f0798cb766898c2b24798a85ea0987b2e3b98119c4497c0f17497bdfe2c9795524597735c8897220d4c97136ade97090a0896e2ced196da56cb96cd6ef096bfdf4a96bab62f963ae6e696330f1b960f2ac0960def12960d4b10960d2f9995deb91095d07d0495cf42d095ae528b959fba719552caa694dda52194c06f6894a099c2949bcadf946de978946b8d3a943515cc941ac53e94034aed93d2b45b93b7fc669392b05a938370a89380c8069355c45792dc615c92d5ea1292ba15d092a598ab92a57dc59275f566926955b1925ccbe192532793922869cc92275e4e92245988921c963e92034344918ec634916df8d1914166e391222e87910b50c190cfd21690bad35a90b2655a908cda9a908586db907b54f69055230590444b4390024b138fd6abcd8fac2a158fa0259b8f99f10d8f97999e8f8028e08f71813c8f62ea4e8f04a6f58eef7d538ee932748e86ddbe8e7459fc8e6b29778e6ac3458e6292ed8e552aba8e4ec1688e1e361e8e081be88deae9008de9c1948dd537928d5f770c8d4722378d2b5dfa8d2a41778cf4bed38c9493368c74e48e8c47bc318c3caa1c8c32c57f8c23e87b8bfc09908bcc56f88bac3b0d8b9c317d8b7730f08b67f8698b6432028b5d18b38b5ac24b8b34a9a38af778548af65cd28ae27ef98a53f73489ffad4989fc094289fb09e189e05d9289dc43b489ca04fe89b9245089a169f08985f56f894d834b894d697a89453451893f8110893dda6e8927870d88ebf51888b2e90b88a93365888e0073886b8a8588438c04881c475487989780877f24dc877e020387533a36874f9c7d87267a6c8724d87286efd72d86a4fe2d86666f1786203f2785fb7dc985ee5af185ea123785e4f7d885a31fd485a207f5857fbabb857ba38485399033851033548506706e84fd561d84e20a7684a402b784628239844fcf87843354ee841bccf083ea8c3483c5e9aa83ac018c83785aeb8368d3e58357e2dd835319e9833984b7830cddc482ec7dc782e8f9a082cffd54828dfa7782755fe48214da57820ac044820993898205051181928a4e817be9ac813a994b81305194812d471d8121634880fc0f6780e2ef8b80adc2ae80a21c01807b36248036bfca802954de800b64598000d9827f64ce757f60604d7f336c967ef243f67edd06fe7e8984a07e6acac57e62aca57e50c4517e4a38c27e3d703f7e3731a87e25c0a27e2339a97e1153147e10d4407deeca037db4f8aa7d3ab29b7d28b06d7d1c97667d1a36837cf9fd307cec92897cd587147c8ce5957c5f83407c1c45777bf56d7c7bf33cbd7beee9357bedc65c7bda26c67bbf60d67b4b51417b15b8497b13ab347af719a27a7eb4937a5fec977a54bc317a0f7d047a007af579f07178798786a87983bc397977c284796092d979481e19792a5cc87927285b78f04cc278e8091b78c401517887bcf878757a1a786ceebe781ee3a278148447781390bc77b1b30f7791bf6377822ab07773a8a0775811c27728cc1c76f588f976ef787b76d8377d76cf887d769251a5767b45867674c96a76724f7476518fbc764d8147761df8e87617860b75b9977275b27b44759127a1756c7f567502fbf574b3544374ac3fff74a68423747cb7a07464e1797462df1573d25f71738953a073453c1b731fb1ac731212fb72ea7b5772af25b57275f4dc7266e6337264c282723f00d6723dcb0a7237934472269f9c71f4d4bd719044747182b58e7174fa787153f17b71481e8970d3617c70cbe81f70c7c69870c76e937071adb370694dfd701a40026fefbfb36fed524b6fc94f816f8795946f861b086f32dbab6f3220346f1aaec26f07bb4f6f051c356efcda916ee4d3c36eca1de96eca188f6e4e7e6b6da098186d9da8686d861aba6d63daed6d6224196d4fd0b66cc509bf6ca543626c7c49976bfda5546bed67aa6b5af34a6b2f3ef06af7e0376ad789676aa335be6a7fd0a56a4a59a16a31cba06a24439169fc5a0c69ce858e69b93a7e6972c04e6920fef86911704868efa3b968e14f5f68cb9afe68c3a29f6889f4316862ba9e68521cf2680aaee667ec93b167bb8ece67b65da0675a3fb0673bdbaa672f643e66ba739b66ba02ea6692c822668e551466571648661905da6616a3b9657f5488655f588f654ef17165358a2864a16adb6482530a645d16a46435fde6642588f964181a6463e9541d63d681a863d158606374bcbd63612198634d73f3633ceb096339dce86331ad19631d098a6315b12262eedfed62bff974624738ae62301718620d6cc161f37dd261dedced61b924a261b8d7c261ab8bb161a35402618256dc6181003a616b9da4613c1545612735796081a0c4602d4f906024d5cb601fe07e6017967a5ffaa0535ffa8c465fd9c2d05fd41f615fd170a05fbac34b5fb669c95f9ec5665f94883b5f8fcd6c5f3f18975f0ff3275efca6c25ed4795b5ed3878b5ebbaeb65ea25bbc5e63e93c5e4065575e196dbc5e170b7c5e09d1895dd0369b5d9d49b65d9874fa5d7909225d4980c35d31a4bf5d1a6d6e5d0396445cf013135ca419cc5c9dd9c75c9cb6ee5c6e51685c6c04d35c66f4b55c583bc35c50bf8b5c1d66ca5c1c1c495c076f4a5bf733b25bf17dd95bdedc1e5bd221a95bc6b86a5b9c42045b9a70395b976ade5b2b19875b0ddc105b03acc35acbe6645acac38b5ac465965a7d92f15a79295f5a5d692f5a4c2b025a4afcb55a2338925a12940559f6eb3059eaab0d59d4b72d59cc50bd59ab48cf5992049b5980423959340e8658707ef65850592258464601582b9e875822cbb358147b2258114e98580c714157fee95757c3d47257adee285794a0dd57544a3e5747244d5723b9fc571b478e56eb8e8456a164a25659dfc756567d2e564018335630a41056015b1555c7dc8255a785b2559291df558db22c55878c60555574b5551a55ec54d26c0054c47d3354b47a69548aab11541c8d6d54090fdb5395e5ac53939eea537adc6c535a9d5952c7903052ad16c352a4de13524b577b5213db3d520d0e0f51b0555e5124b64d51039ccb50d010d850ce83e550bde91f508c9cb75089d89c50776a2f50685029504c87c25043e9f6502f54da4fc9d5934f4684604f242dba4f15316b4f0874704eef74bd4ed8ec114eb950684e4ca70c4e3bf77f4e206b884e0c3a164dcfd7e94dc332594dc215b14da64bcd4d6e476c4d287bdf4d234c634d1627794d126a514d00cf6f4cd6f41f4ca010884c9bfede4c92900c4c7a3ce84c6ba6214c55ac764c4c113f4b4636324b3febd24b3024454afce03b4acc29444aca64d94a9f2a6f4a90a27f4a21b0e04a107ae74a0f14e24a09013c4a04044949e8a54649dfef7249d9cb1349a62104498e54a54980c7fd4968cb0149563243495309b2490e865248e96a0748e45f9d48b6915748b1c9d248acf8cd48aab2dc48a3b84648855c52487fb9ad4849056d481c658448197d0e4811ac294809304247c00f5e4799df2b478a21304720bbd64712e5c646ed631546aed869467c2ade4665000a461f041c45f8bd3745e7369145b17358455ec4c54552d03545508eda453f96e4452d657a45268ce745192392450c073644f8e6e244c3fcd544ae0b5f440a8faa44082d8943e8cd7a43978cae437003a0436495f94362d531435e6cd843514b2443407b41430a294542e687db42cee5a242cdf72442c0265142bc5d5342b54e9b42a75983427ff2e442277f3e41eb43d941d5d69c41d3d4af41896137417cfef1417a6bcc4179b79f41665dd8414ae36d412432794100a05b40e40bfb40d33c18406eb733400fc7273fef240e3fe94a383fe0643a3fe03ec83f9fe89e3f419d783ed4cd173ec64d3c3ec24c5d3eb4adbc3e96c1503e7fe05c3e759a233e6fff873e4272183e1f32c73e1262de3e0c75813df5e3d53dca4d893dc2fa703db961e63d71ac313d1bd3783d1b53c63d12420c3c8c4b893c5449173c2fd4603c2eb1873c2bd9c93c279e8e3c0f6d1a3c0320d33c004c013be782e73b62b2783b4c32973b39fc513b1caa383ae2b0763a9c77493a95a75c3a73caeb3a675ac63a618f193a569c663a3206ba39fe80b039ec5e2c39d065ee39b205933978691e391ca3573912e90038f5369338e097f438c76215389f18773895fb963886ab1f388417633875ae71386721f3385d3f68383c8685381dedef38008a2837f40fe837c54a343789c27e3776a1df3710a6ad36feace136efb73d36b5b49536af642e36a21078369a1041368462b63677c1cd36536823364efb3f36406a1b361a1d133616d83a35e97bf835d212cc35ccdc86359f77f8357f8fc83562ba4b355b080d352f42ee3526f7fc35039b0734ee710334ed2a5434e76f4e34d8f6cd34ba0b5134b8a1913497b0ac34783c233456757a3403cd8533b9665233b45be833a164b33397a46633972dfc337d79cf333210b63310b19332c85e2932bbfea132b2811732b23671328cd5f2322dd2973223e8e93219ecd232024c4831e756ea31ac45d231a9da53319eff22314e4f4f314c27293140c04c3108536130f3dab930e5721630db73f030b732dc3049f56f3048140a3037eb80301765a330044e602fbc578d2fad0e072f93f9202f77d6662f609f842f5c23132f54ad062f3ab2982f2dcb442f09106c2f0484392efe42e52ef4da902edee8002edb5a1b2ece59a12ebdd2cd2ea6d2c22e9f60122e75004b2e6788f92de52fb52ddfb5c32dcb1b482dbbad0b2db985902d939e402d90a8c82d84bbbf2d7079d72d67c2cd2d22c2282d154aa62d10ce832d0e26752ce5c2472c70eab02c7055662c680e272bef67802bde310f2bc919892b97d1862b85e5bd2b7b1da22b6f8d3b2b5fd13c2b4d0bdf2b4cea6e2b0e7d5f2abaf7532aaee10b2a5ddf642a18219a29e8993b29d6e5fc29b3ab7929a425e729964987298e872c29705506296021a62929cfaa28f4e7de28db478528d009b028c55f7f287df4962823256327e5663227c877b727bd9fe0279b2adb2798ef58275abada26ef12ec26b79c0626b7891226ad20f126a9eec7268c0f37267a614826532155262e4ab325cce59425ccdab225b61eb1258f08972526994a251c9d0d25046f962501d54a24ec998424a06239249e01cf242c1be62406ff9b23d5fa7c23ba6006238867bc237ac813236ebc65234644872345aabc2343eae322dda4f222cfbc8822b5c4132297264a22955422224e57ec221bc36c21e7cd8c21e7267421dbd83221d73b1321ac82cc2180b40a2173f99c216ab623216a0c8c21545f012140b450212a088b2103550b20e1d9a020dd3a90208e268d208012a5205d2c78204ed930204afb0e202e59d820167c76200e54cc1feee5c01fd50e241fc7606c1fb3dfe71f6bd52e1f3c49bc1ee71fd81e8ab3f81e6ca8ef1e672a471e5e10d51e39691a1e0150f71de0adde1dd1c8981dd1bf921dcc39c21dcc00df1d9856161d5ef0261d2136031d1043e51cfccc7a1ce972b01cd91ba21cb1a25d1ca6997a1c8cb0911c6c6bac1c6723f31c152abf1c10bc971be2b5aa1bb8ee6e1bb1401f1b86c8081b736eb51b6fda641b6630671b57ea941b344bca1b0c6c761aaa77251a9921bf1a2b95ec19f7d36219d90cb719a37d6e199e55ec199beecd198e287a1979d7561965fbc318e8e47a18aec5251887312c1880a1211879d72a1872942418322327182eeae018197f1317c8190517c6149317a38f63179ea7cf179bf8b3179890a617739be5176bcd8e1705187b16b8ebe516986c8a1698323c1678bef7165791e5165744301648e770163ce4c9162dec0115dfea4015b6e1a715ac3fea15837815155e3468154c4ed014bc30a314b84550148d86fe147b331314603e59143c565e143a38eb13f3000713e1014813d46e58136127031333ce3212c7e25512b973d9128db7ff12864f09127eeaf8124df93a121a5bbf11fadd1a11f99f1b11e02eb511a58c22116f412d116c90d3116a57711163b08d1163154d11133b5f111073e0110a54f810f129e610bd0d8c10b629f710a317cb107fb3f3106c8d8d103fdb911036a526100df2e10ff68c610fcfe30c0fc26f450f3f9b7b0f14e8af0f136b6a0eef57b00ed6fbe60ebd1c790ebcc5500ea684190de6fb430d4794700d2f5aad0cf76b900c69bcbd0bfa04d60bcb28e50bb9563b0bad36db0b8528100b7ba68d0ab3ef970aa282c60a5524730a2ead250a29e79d0a26a6000a0dbd5b0a09427809d8c03c09cf281d09abb54609a8d055096ca772093ff7b209398c8809396e17091800bd090ded420903073308fd4b5708cb108d08b3e32b089ca37a0807f56a0776813e077405660721030906c1d28106b8b4e0069a4446067cd2dd066f7e66066aa173064b9bf106380423063622db05ea1af705e96fda05cbc1ac05b63bd305623711055af394054c44aa054bf01e052b6b35052866bf0506e95404db0c7804c01531048dea9a04853e12047db73a046beb18046812dc044a292c041fd4830400544303f76e0803f2683803c0c69003986644035be3690355a425034b14700349d37503336f8003334ab703024de802e3fcca02a45787024398300240c69f023062fc022d6b4d0211025601feabef01ed6d9c01baa221016f67070154d47900e602e600c939850086ddf20040811400364674
  | 8 => 0xf4f6a246f0b96c20ef553a58edb3f910da7356b5d680c233d5a592d8c8102d81c150be7ebc77bcb1bab1ad3cba8224ddb9178038b5378d71b453eba8b369482aa8358455a61d03b7a31fdaaba1fca0efa0d030c897090a0890cfd2167e62aca575b27b4474ac3fff71f4d4bd7174fa7867ec93b162eedfed55c7dc82551a55ec502f54da4eb9506848e96a0747c00f5e452d657a43407b41391ca35733b96652314c272921545f011de0adde1c10bc9719d90cb70ed6fbe60bad36db046beb180086ddf2
  | 9 => 0x33b96652
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0xe342
  | 4 => 0x11921500047b32000038e20400043a21400002434000038e205000068a130002663200005a62010001872150002153130001783310000ea2140000686240000a421400028a3510000f23310000503410000f924200006621400026335000027a2320003e92140000ea21300050b2240000fc2150000ea21500011921300013d3240000b42150002cc2050003982150001c82420000e13510000e12320000f73410000252130003be34100001f23100032d34100051c2050001542040002002140000243300000680000002d22140005052040002b1215000576232
  | 5 => 0xe19260000d712060007eb216000eb936000012d33100014f223000bd0215000018360000d7e35100065a20600020f3510009ef34000042062400046d2120007d02350001182040002ef261000add2150001302100004353610001e23300005dc20500075736000065a20400000b3430004896140005622050000ff3400000e322400022b206000081221000111320000bd021600004434000014d205001023206000b15205000a90214000c0d206000a8b3400000c52020000752410006f820500045d3510002f0301000c5e3400007642250006d42050005f831300008f2050006c32250001883420000b321400073b261000a98a02000941342000daa2310003192030010963600005e920500082310100090b206000749225000008206000a64260000086331000b412050001913320010832060009ba625000c5e36000078b313000b572150001d22060003cb330000420614000388206000102a140007d53600007562060009e7205000b0e25000072da43000a98a05000169a510001572040000432250011422060010a035000006b2100006db21600029e221000ae5216000bf73400002d82060009fc2060009ba715000c28a0300013234000021535000091ea530003ba3510009bbb020002e1360000098615000a303050003de205000753205000f8c3600009c1214000e833400002f63300002f636000036c2160003e12210007f03020006993130009be20500005d6350000492030009ba7140000ca360000f8e205000d6d2060011422040000df262000ae52150003de20600026d2150005183410000fa2260002d8205000553b41000ab82050006572150004c52050000ec226000a593360000e92260008823120003c934000021221400073e260000014210000ad93600007f23040004662060000113610001602040002693320000613030011493500008a82260008633300005c836100001421200046d21400091eb240005002050008b821400001e3420009262360000ef2020008822140009e720300064c360000aca20600002730400000e3410010ce34000087d22100088a26000066a3610007162420003c120500007a20600046d21600047634000044a330000d72205000897235000d5835000042c221000b5a2150000e0350000d1c2060005a921600018623100097e3600006192600007bf7120009c1215000630623000436236000f0e2600001ed2230008b23030002d6203000a8720500002c21600074f240000b29205000b412060010dc2500003bf20600003322000041222600016e2010007d83130005b3206000a5130400013b22500103c2050006773600000a8204000d5f360000a2322100089822500096e3600001f820500005d7100009ef3500007ba3400003bf20500026436000078a2050004212100008a62150008f2a03000baf31300008d20600015320600035c205000ab12160002b06200009be2060000f12160005ae2150002056140007663400004dd35000036d21500096b350000d6e20400003a3230003cc330000bc42060007a13500000742050009b6340000fc33400004a42060006803610008092040003cd205000403321000bb1205000b453610002602600000f2303001023205000808225000862221000a3e213000c3a305000ea0340000cf720500025c61400052a260000f0d250000080204000977a53000804206000e6336000030a350000630725001026206001099360000300313000caa36000059b2040006272060007a8303000b9e3600001682040003ce226000acc3400008c52060000522150006ba3400002c421500005db310002d534000074f2500003a12050006cd3500000332250003683400004a533100021c6140000123300002ef2100005f93500006f1216000359215000cf43520003553610005fd36000098c2040009222600000102150005bc21600048963400055f34100000521400081320500010e2160002c421600045c340001114203000b6b3030003592140009b6360000442a03000bee360000112305000532360000b66206000dfe203000b64350000097206000764221000317215000cab361000458206000dac3500001026240009093400003e121400027a206000eb13500007c925000004322300007b223000c1b33000014410000088323100030a3040006f82060006f7b0200025a360000ef02160000132600004206340002323400000183400000023200008082260000e520500039722100006d204000052210000a39205000f86205000ebc20500065a203000369330000dc036000019b30400095d3600000332230004fb323000ef63400001fd20500074021400063c3230002a6205000fc736000069425000058d205000fbd25000066b21500059532400021332000091620500088120600014e351000ce0205000010210000c24225000005212000d912500003a93020000ed2030000052100007d02360004542060000e5206000480341000702213000f0e2500001fd2060000db2010009d82600009b6350000ca52060000ed204000ff836000092b340000c99205000ffd2060000a020300048636000071b36000005a3020007c22030007903350005bd3510003402050002f63500006de20500017c2020006822350001862360007322060004133600003443400000d26250005ef214000e37360000e2a350000445301000c0d2050007ad3500005e82130006cd3400007f62230005e6224000062302000fa4360000513360000fc73500001d72100005cc22500032a2050000b1b42000b8f2250003d93600002102060004c5204000fd03300001ff214000dcf205000b2c26000070222100106a3500002643400003be3600010a4330001012205000f84205000adb20600055520400015f2300004a53040005313610009f93510004fb31300013b2260004f0304000b992050009262320006de206000718205000b3d3400000f121400027e2050000303200002672060003ff340000fb33600007843600000e1331000d21205000da0206000b1735000024a2040006ae36000029f205000ea0360000cb3231000af62060002df3600009ef3600001ac2310008282060001a22040002dc25200000e34000063326000086b206000aeb3500009f0360000c5d20500056a30300021a21400102f205000f0e2400000e0340000cdb3400000f2304000cdb360000981340000d3620400049d360000d5834000007b2210009f93610003de204000f103600010dc260000a9a3210001ca2130000f33010000e6323000614206000d4021600048a213000cce26000013f2010001ffa14000b56340000663226000e462600006b0614000898221000071334000329205000c0a2060001862300006572160007a8360000885360000d9325000007b2260002f634000049d350000c7d2030002e13400003352150000d2731000033226000731360000f593400001ae2060002112050000102160001e12040002357310005ae216000edb22500043623200018e206000f39351000809214000cf43620000332210007322050009d4206000981350000e4f204000dc820500042c226000c8b34000008773500005a36000008420600074d235000d4021500103e2050004122250009bbb41000118362000344350000569305000005216000f8c3500008082210002273300001c863400002b10000062f20600051f72100092a3600009ed20600060110000041a225000c9920600014e361000dcf2060005fd35000013922100054c36000001f202000677304000b0e260000df93600002772100001132140000383020006e93600003502100005813210000d02230007d0232000015732000dab34000005c225000d912600002b32050003d1205000dad36100010b36000060e301000dcf2040002f63320008042050000fb260000e27201000b89221000da83500002812600001b933000090f260000205a010000282060008d8206000e3220500005e303000d0aa510003592130006cd360000eb1340000f8426000000f3200001d220300009022300083d30300041e223000e6e2050002e131000098c2030009d63600007c22130004812160005153350010042050000563150005093210003ac3600001d43410000a02350009e7206000c9b216000be224000027a2050004db34000016b10100011e2040005bc215000d093300008923600003592160000383310006cd3100001f53400001027250001fe360000339216000009201000caa350000f5e3400008d8204000a642500003972250006ff3610008ec350000926230000f6a6320005de360000035331000474223000dc92030003ea206000cc836100070032300034db240002c42140007073610002b12300007ba3600004c636000054f214000f8620600002f30100000f340000ecb303000e39330000b8c323000001310000e37340000c1f20600032a2060004922130001913620007382420004763420007352240002643500006f623100002a3600000563010001752150005cb225000fc52250007632160010a03600008b53510002ab2240002f7204000a8b3600009c32510004582050004db36000042b23500068223600100420600005d71200005b310000165203000d58360000e146140001333600004942050006632210006272050010f83600001d43310006a12310010012060005b3205000acc3500010b12050000e6213000f7f2060000681010005f636000114936000086c2050010b1203000e042060002356050008ad30100084e350000cef31300036520600039d21600077525000055361300096b36000023222500064c350000d19361000ad62600005002060010623610000be210000280b0200014b3600004f73600000553030010152250000352210001fd204000b222050006f235000002e101000aa4361000b563600002c12060009fe350000db63600000ed2050002bd206000bcf30500038631500069734000022f221000a1e20500021c2150010262050007463400010f52400006da34000038322100024db020009d0330000a8b35000086b2040000e4202000f10350000532350000d032150007012050000002010000993610007f423200039d21500072f3500000d32600001c6214000af035100042f2210005f52310002682160002b8350000186232000a1c361001134250000cbc2160003c12060008fa20600054e221000db6305000bcf3600001ca2210006f2360000487235000019210000da620500015b340000ffd20500005d6150005b721300004636200007420200078e22500021ca130002512050008ab3500001123600005bd36100013b22100026720500045f2350002ec3150002e9304000ca52040001c02230001b4b120008ec3400001ffa130005693600008cd360000ba42310002c23140005662310002b072400003c3200007483620004012060007522050002b7304000466205000bf736000098c20600021020500024232000021ca15000dfe2060000f12150001a0204000e922400001c521500057f22400090f25000011321500013f24100000c10000010d204000da6204000255205000f5b3600003f42160001ffa1500064d360000f4d2060003e7205000ed8215000edc360000b6620500016c2050000e23010008fa205000d19351001114204000165204000dfe2050001ff6140006d42060001b13400009182060009643610006f022600023222300034a261000040210000f8d26000064621600017721500104e2050002f03410006163600007f23600002ab2030005fd3400000c32140006cc360000b1e2400003683600001ae20500007b22500101f2060004c623200097e3040001c52160006192500000e03030003792260001402230004e52410005da363000fe636000095821500055034100089b204000458204000cf720600003d221000d1c205000dab36000045d3610009952060007a136000010e21500042b2360001772160000572150004db350000051320000d442060009822140006ad30500000521500021c61500005c22600104d3400009173600000d323000034da5300025e206000c0430300045121200030221500047822400027120400010c323000e462500000bf2020001a02050002063400011133600002f036100025cb010008b53610000002030009e021300007d215000e3735000038e221000aa7360000550351000f1c3500005242160001e62100006487320000742060001652060005323400000cc3210001d331200002020300008d20400003ba030003562410004552160002ec3210000082020004ca210000cc835100062f2050010f5250000adb205000cdb35000057a36000002436000013922500102920500064861400086336000012d315000b213600001c736000007e204000bbc36000000820400034436000080f2240007a22140000ae2040005843600009c8304000e9226000074a3600009fb2050008ec3600005b7221000143203000eed3040001663120000e6335000b4d360000268215000eb72040005db20600055c20500014721000103f205000d5f350000555205000eed32100063536000099d3040002f03510000c83350004fd2300000372400009f56120002c7241000ea035000030032300016c2060010ed2050001ad250000da0205001059313000da92310001a92040005252320000a0236000510350000e3224200008631500002736000103f2060004ef3630003882050008cd350000bd6225000bd43150007eb21400041c361000022302001093b0200108320500100e206000d18361000d442050000f121000028e202000da6206000d592210002e0241000ca72250009442140009e72040008f13600011422050003e0340000fe4350000bd6226000d0ab01000baf323000bf1360000013230000d93260000755a13000694260000eb13600007ad360000d172060006ea21600003f2050000563610000db2050001cd301000b96360000d3c360000c9420500016730100076234100044a320000cd3221001058216001114205000bf021500034230100044535100020f3610005f93600007dc303000c942060010122060008c830300007c3610002e1350000037250000dfe204000c3a360000e6330400098a204000ade216000add216000335216000f1a260000137215000f3e221000be92130009d4205000a36632000a34632000b292060002fc3010006cc3400009592600011252050003fd35000030e203000f252250010aa215000b7c73500101f205000aef2250000e0360000c5d206000bcb21400002330300050a3600006db215000704a5100051335000095d3500000d02250011393500003d3235000bfd3610008662050001a020600014130300085d3400005bf3300005e22040007a835000018e204000aef221000a0d35200000820500008d2030001872160007ba350000d473400000f2313000fc1a13000b21350000b0e24000036a3610008c1204000648635000ea32040007a03600005852150005e920600002a34000080621400046720500007b220000d63650000369352000108331000784350000084205000634361001104350000ef636000007820500027f3510002d322300002d3020010ed2060000bb3400010b43600001ad260000c60216000eb522600048426000079a31300033021300068a2060003203610000603600008ae3600003052040008d8205000f1c36000013f2320010f526000016c2020001fa2020000452020004dd3420003e6000000009204000070214000a3b3130010b5205000a0c313001091340000ee4204000eb93500001612310010b1206000205a040006e935000020821000066a351000eb3b020010362050010b5204000e182150004dc2150004dc21600065e2160005d8342000b57214000d5b2060000643310002c23520010b03400004a4205000eb9340000002310000fbd2600005a921500007d2160009c8360000f0d26000055f36100053a2240000ed206000d1d206000c30360001114206000593341000256204000737204000aca20500058d260000071324000b0921600019330100015b3200002d23600008353500004c52060007532060003543300001b035000043734100099d36000090b20500009321300009021300008d2130002b0723000006242000b22206000e3220600096f351000bc624000107b360000510360000da8360000e7e3600001bd3500002f7205000dac3600000cd34000054c304001149340000175216000d1d20500099965000072f360000aa520400093123500059b206000211206000455215000a90215000018350000c2936100021ca12000d722060005742160002dc303000138323000fdb204000ee420500012c3610010ab35000012936100000f213000e1e314000931236000d272060002d235000000b251000d592250000972050001ffa120002b00000001e7341000eaf21600009e206001091350000114362000acc3600011483400004c634100025520600072b204000afd2050001d43610001db2030002b93410000c4320000bd4361000ea82320007933500001b93600001da360000280000000e2d36000066130300065a2050001f1206000d8a205000da6203000e72260000bc4205000831361000481215000a0d3620000a121000103e2060003e6b2100086b2050007ca205000089221000cae230000cd32250000aa331000073302000e9225000008f2060007f920400103c206000365205000c372600009fe3600008a82210003fd36000109136000021c00000032b2050009fb206000484250000235612000f61303000071362000ab026000003f301000a5e205000bf735000075120300036d216000386302000f4d2050007c92600001ff00000077f2610000dd2050002df350000f7f205000325205000c0331300075620500012423200001b210000dcd2040008282050010b1204000ca52050008ce215000aa332100066026000002933100002631000034db130009212050000163100000482150001872100008ce214000e19250000ce1216000a5136000104e206000a462060001a532100052a2500000cf361000436230000004201000ac5360000c61b02000329206000e6e2060007b2215000e3e34100032b206000a303600008822160005b4612000bb12060000352420000863210001392230000963020002c621500001726000092623100009c215000882215000287215000ce8206000bc126000035535100099f3600007bf3120010ab3400003403420010b520600092120600055036100092b3500006ba3600003a12040004672060005133400008592150000932210000902210001f1205000c0a20500034db03000098713000e7833000019036000002820500003d225000e523030007a834000023223500072835000037221600070f21400001135100017934000005d7320001cf3030010352030000d2000000e1a2210009f235000056220600053331300027e206000ca520300026d2160009e53600003d93500001542210001ed225000d7e34100007d210000f8e20600092b36000104e2040002512060001d5203000aef2260001d920600009800000026e3620004dd360000577351000de4204000087000000fbd24000098c20500043f215000082000000e2a360000b222040001b520500008d20500005d6140004362310008a4350000fc0260000ab720600048962400042c225000e8a204000da923000005d0000009a6204000fb135100075e360001113350000267204000dd520500073920500048222500075a20500029f20600003b00000064a2060006306240009bf361000b3b215000cfc26000081d32300033c360000015000000cb830100102f2060010ab36000004821600074f26000079f3150006f773500013e235
  | 6 => 0x2e05040001b12250001cf2050001503600000b84050000e82030000b36240003742260006acb30000422323000120a610005d56040000127140003d2f5300046d7600002167120001f93130000b34020004fe71400018d3200003d2f0200046f50000040b2200006576600002d63600002e62050003e83300000b52200000af3200004f910000049e2150003843030003d21010000c03200001f5b400002bd22500076a3030001a8a400003e6b600004f7a0300001ba2100044550000059fb400000b120300023db60000309a4000049261500006b33000075e1000004d530300041cf15000445f320002c4615000612b6000015860400001572600019c60400022c704000360231000531b50000606b400001ee22000023a7150006f360600035b231000196b610002b3215000445f4200032420600037b1010005f52060001872350005c0a600007a110000041cf05000295a5000021361400006e3010002f87160000212200001db3010004f7b51000445e51000318b6000046132300017b7050004e110000031e2050002616250000bb350000798a500002b37140005c0760000358a040001882050002b03120003fb3730006a120600038733000017c23100048460300005c207000061a6000037b105000133a3000012810000037b401000005a600006bce5000048ea60000076b530005d560500056ab600000b3f300004752200005d76040000ab20400015076000005d23000070f6040001b92210001191000004f7a060007333600005d823000046e20400016e22500033c30300032a3600006801010005e9b300004c572400041cf140003763700003062040000db1000006c3a600003422210003ce70600022710000014b60400070fa0500001bb500004b4604000612a300000812040002476320006bcf030000cf2070004622040001287400002137150001f2f5000006e60200030e2200005d2500000684b400001e6b3100028b3050005793600000962050004f17060002f520400031d3700006a3a4000007836000041ce23000005a2000053935000007eb3000021da5000040970500046f40200041cf040002fbe500005bf20600023db400007492070000713700004a0100000358a050000bd20700018235000026465000003120100027820600018361400044a22100007c22100029ab40000039a500000b810500036b22400058aa5100003722500037bf250000873420000f22030007462070001112030000fda500004ae20700003322000057520400070050000032aa400001f25000000d43030003a1b30000380b600000c1a610000b310200014bb6100023a604000016301000680b3100054bb600002623300002e930300006eb600001827500000f7260000575a600001533230003d2f4300052560500049f605000183605000002603000612b500002d630500037b10300032523600001333000043471600013eb610001e53030001146040001313300000a62070006b0b500000b3e400003ac204000089a610001a8a500004632400005e9b5000005c20400005c2420002196140002c461200042d20600031d21500006a3130006f8b40000133a50000668b6000012060300009e207000264a5000011f20400044220400070fa0600060d71600000b343000240b610005542500000026040000593700004252060001793700000f9330000115b300004196160000932050002e0e0500058e20600023db300002ae73000046fe3200000331300058a61400014425000007d2300001be70200039d2060000523400003b07040001197040006b9a4000026f706000160b600003e874000058420500009ce4100041ce030003edf05000633f0500012b313000318a410003d2f420004247060001a8b30000352704000300236000410206000004b100002fb10100029230300005432000033a70400008732300000f70600039636100003e37100028570600013b63100035fb300004f17040003457050002e0500000295b400001be713000213606000221a60000436a6100024122600029776000028571600033820600042bb60000445b0100053fb5000041c405000582a60000606b6000077cb6000029b205000076702000700f500004022060000523420003d2e510002857150000c6a500001dda0600018e704000518a53000018a060002b17050001f2f2000044c2310000f0a400005acb400003a0b600002e01040000611000003edf01000286a50000067b40000633e050007093200000c6a300000742210001606140001dd63200006b32000027ca300001da63100006ea6000003f330000026302000434b0200060d71400055e20500003c31300029aa50000057a510000b3e530002d830300012c3200001ee32100006a230000022370000606100000684a400005ecb500003083130000453700005a5b6000055110000027f3500000f0b3000006eb610002fb1030000f67060003edf0400025da05000700e03000015a040002682060006441000003d97040000173700002c421500005e2210006d2220000128a5000036f3700002bd207000680b5100021ea4000032d60500046fa050000f0b400001c66230000dd21400015010000009ce430002fb1020006d6a500002fb4030000122100002063300001b22600005c33700000386040002f86050000b8e520003e875000036434000034220500005620700041ce1500019a6040002e0102000150b6000042bb500000b3e2400002060300017e3700002c4a150000c162400037be530000033700000cc23500069e3600003d93600002fb5040003533400004e1a4100009160400025d6050005882030007942060006a3a5000048c20700014b614000150b500000c7225000247716000286a6000035f340000002b6000049930300042e1000000f92300001e661000008a20500026b2050002e010500000623000019a7050004a0a06000005b500002c461300042e704000226a3000023d71600037bf030000992300003a460300028e37000014bb6000016323000068f37000066a5010003ada6300013e612000375a4100029d10300021eb4000000d2050004e1b500003bc7160004376150000d43230000822040003e521300025f2210001dd2060003d522500016b3300007872070000c03400002463600002e050300037bf4100038a203000445e400000c6a600001ee2260002131000005f735000018234000019c10000032930300067da400004feb400005cdb50000644b600003d24030006ed2030003b42060000af2250002fbf520006c7a0600027c7050000703010000387040000e430300037bf5100007eb6000064032000067437000000566000022c71300023da3000018eb410001f33130001f13600000a9203000662a4000011410000044a2070000a72350001ed31300028d2140002fbf540001827400006a160600034337000002c60500022360400041220500037be2300060d6160001816120007612050001fa32100057637000046532000003e22000013c30100028b2310000292070001e661400045d330000005a500003deb0200033c37000021eb3000009c40000023f220000593a6000017bb310000ada600006f3604000380a500002e7603000257b3000021671600032ab60000307a0600048c20500029d1020001b62050006323700005222060000c362400001720300009c50000053910000001bb3000002cb6100021671400017b70400019a1000003a46250000aba0400061a2050001ae205000217b300002e01000001a8a600001a8b10000120a210006bcf0400032a730000579b600002e01010003e6b5000029d10400032937000028d2100001daa500006a6e50000286a030000d43130002ae70500004020300002e2200004a0a050004afb300000391000003ede050005546600002d5250000781220000431205000264250000119a500004c561600008a204000375b210003d2e43000309b400006d0b500002a87150001c5b4000012b2030001caa10000330a600000c72060000e220300042410000026b23600004132000027ca510000b8505000321370000061a5100014b632000040703000405b500000763020001b76060004a83600000b35020001f2e500005f73600007a170600033b205000149b300000443210000d710000037c2060000c73020000e7a600001d122000025c2370000d671200066ae430000186040002203200000fd6040003e03030003e8a40000797a60000217b500006bbb5000046fe0400010a7040003bc2140003adb2400025d1000003bb234000307a040006d6a4000013e1000003a471500032c3700002856140000f37020004d1205000485a6000006eb010000d8a50000513714000799f0300031e2030001b122100079410000009161400017f20300027e634000519b4000067da300000dd6150006db6050001be7040006936040004246060001c61000004c72210000173030006bb10000043120600005422000016071200002d33200074a7600000532200006303600002a87030005a660500008f2120003bca14000115a40000744a600003722310003ce61600034460500000a3100003e6b40000170604000784a6000029d1010002e760400002520500007c2600005c93720000b8e430005912030001f130500026f6340007a7705000043a530003c53030001b76040005ddb600003c520300012b3030000b8f500000b3e130002fbf140001e820700003c303000510a400002f72030000152020000d760400066b2200005d2e500006982100001196210000c36340001bc33000017b60400074ab600000b840400041ce430005e322000061bb6000059fa6000009cf4100040b32500012060400006e6140003a47140003d2e030004b622000004d224000217b60000257b50000467330000158b030000f23230000b34010000d66060002f3a5000005b203000531b30000115b2100053970400022822500026f71600029e20300000210000032da6000032a7500005eca500004a9b4000046020500053836000009ce530001caa300000381000000fdb500002e0f430001b920600066af130000b3f400004ae20500021a1040000623210001cd204000067a600003622500003666050001baa50000133b400002c33700003f43360005c137000023db5000003c221000067b5000009c4050002476140006022310002bc3210003ee33600025d20500021023500066a500000158634000264b3000037c232000646a500004d33300002e0e510001503500001b920500042b1000002fbf130004aa63200010936000034560600000b2050001c7a210001bf2040002e62030007946040000d81000000697060006f31000003742250000a03030001f5b6000012c22000014bb300002fbf230000a0203000633f040003a47600001ff2260001fe2250006e9a6000046b2030000ac30300034222500024f6040004f332000022932000033537000002c10000046fe050000872300003ede43000458a5100011d20700004e3600006d1231000579b30000115b500001a92060004bb6040000d32210001433200002e0f420002a861400008f34000042460500008d32000012f1000000142140002df304000360236000560a500000db62100006e6120005bca0300035b236000799e030002e0f5200010d20300079460600000433000047d25000024322000022170300053eb300002a870400014e3300003ab6050003a622100041cf53000221b600002a52200004f22130000fa2210002166120003ab60400048e100000089a4100029aa600003457160006b33030002131010003162070005826040001dc10300032d712000039b4000028e3720003a52030000c361500007661400074122700070f6050003bb2360005516040001dd6060005b1a60000150750000067a400006a6e4000006e63400028b3700001baa4000007ea6000046ff0300007ea50000510a300001d92200000f3b6000003730200028b3300001bab5000010a60400002c61400016f34000000460400002e3320005b63700004572070004586140002611000001ce104000513616000309b3000062a3500005ecb300004fea500002b07120001a12120000206230003dcb500001c760200027c71400023324000036d7600003bf3600003a83350005b5330000680b500003dcb300002f9206000510a600003a63150001bea6000032a7400003d37120002f3b4000047d6600000d76060001f21040000ff30300003c22000000f6340003b7605000548b6000061a2060000187040005d2f0300025933000021f10100018b32000027db600006a1204000345715000633f030002cab420003edf130007552100004a9b600002c03130002e62070005dd3300001e6712000784b40000297703000067a300000126160002617040006acb50000264b6000012f71600034220600032aa600005ecb400002b93130001f25020001c33030001af2350006d0b600003ed50500000b2040001503040001a132000053fb600002f810000021610000037b5000001a62260002ad321000257a500002fb40400061bb500000653030001ce1020006133030002b06040004a0a0400042c2060006f52600003f3100000419605000149b400000c23130002ce2070001823600005b72030000d67030000dd21500047c2410006bbb600003252350000201000005a1b4000021d6030001ff32100058210000013f2050002b22200005a67160002b3b4200037f335000089b510000ada500000142120004a06040006bc5000001197360003edf520001caa5000000460600062f321000061704000119b500000382060003eb70500018276000031d2140000dd7140002b0b0200041620600037c2360002e04030001c76140000b8f41000445f50000417b3000025d6040001f2f540002851000002f3a400001202050002fbe30000657a300006e96040001a52200001bab4000009d2200000c72210002d02310000c3b6000026170200059fb600003722300001be1010004b81000003582040001f2f5200007b70200014a6050000fd7040005a16400000dd2160006e635000012fb6000010a7360005d4210000226b6000012b2060003d9b5000077c7200003d860400017b204000067b300001771040002e7b5000011c32000036b31500035fb6000018ea030001f210100074ab500006c7a040000d670500027a60300066af410006aca500001553300003e8a600001202040000b8f0100002c63400037be130007976050000583300002ac230000342207000257b600002ae7040000f310000017e2120001f5b3000041cf2400059460400009cf510001222040002fbe14000150b040003002310006bb3400004122060001be7150000f672600009cf0500008432000055837200003a3100000af221000700f400000c722700006e1000005a661200007360500035b2370001622050001f92040000f37040000f42200001c762400004f3200004b870400001561400053d3700000b350500026f7040000a7236000710370000292203000067350000693a60000338207000646100000799f500004b16030006352050006352060002a623100011460600007b70500007533000002b3210000696040000bd3130000083600000ab704000020b1000070010000044f3300004b560500017c3300003d3a620002e0e4300035820500004e3500003893010006a6e03000612b3000021110100067da5000019660400000f1000007b0a600001771030005fc6050000adb10000057b6000039d2050000252030006c3a500002311010000696060003a1b5000019a71600009c5040000193320002a86030000d671600020820600075b22000020e34000059fb300005a534000053f1000000a723200006e714000363231000213616000002b5000003632100033a610000020b40000177105000513614000662b4000040970400071ca050002b52200000f22040004942070002832060002c421400025da060004292030003ede0400003870600035e6140004df32000033a715000181b300002f220400052e360000539b0400052d36200001271500063350000007e100000354605000281370000227606000444a6100046db600001c6b500005c83700003c22050005946060003e8b400001f6370000081343000524360000528232000552b5000021ea210007b060300002d3200002a2b240001c5b600002c4a14000375b600000072020000c360500053f7360004432410002e770400032e31300000f70200018b22000026a20600011f301000657b60000160a5000058260500037b50500017060600067db600000312210003ca3210003293360005183500001e53500000d220600002c62500063f20700006f321000087340000366a600000bb3600001f2f32000119b60000120a050004f33400003ede0300041910000000f604000089b50000579b400003252370000ca2240002483030005ff203000376360000043a500003ac2060000e420300001b6140001e67040003ede5100079460500022370400063520700006c2030000f53210003933030005c832100009ce030002c02050003d2f040000f3b30000799e50000798b6000022022000031d21600037bf54000257a60000004b3000061b704000040a030006a1100000354a630003ad7300001f2e41000100100000104220000684a50000120a040006e910000037be24000061614000307206000458b6100013bb600001bf3230006bb760000177102000423b5000007f3310001baa60000587b500001cab3000070a370000042302000798b40000539b5000033061300010937000013b6240004246040000e710000023a6130002136030002bd2060000dd71600028b2360003192310000897360004b8360000358a0600060e2030003fc23000022ab4100061b1000003063350004f7a020000026140000303300005a06050002893210000d76050001207060002962400006bcf5000027db50000243240000073602000089a40000405b6000007b605000606b410002e0f0500042e70500004d2250004b4a600001be6140002502250006ab203000128360000560a60000089b400000442300002b07600002ff33600003720500021eb310002ae72000008733000004122000039f220000073100000606b5100022e20600017c35000021da600003f220300007b713000043b400002176300000d66050000fda210004b9b40000580323000794a06000183b60000020a400000e2204000160a60000089b6000061337000060e2050001f2e5100027d6600001dab5000063f2060007ac21000019670600003c22500061a606000184101000069716000043631000354b620003782060000e7b600003eba610000f535000041c1050002b16040003d250000004d2270005ba231000217a4000030720400020432000021361200026b23100042e760000548b4000025e33000032a3300006f72030000483300005f620300074a35000020c20700025c23600020b3230000c42050000b3f500005d2e030001fd36000032ab400000d8a41000182b6000002c705000006240000798a6000001bb2000003c2270001a13300001651010002c421600034510000007a2260002e0e2100071b20300059820500014c24000059820600031d340000700e400002c132500021db210000532100005a66040004bda600001e6a610007991000000b53210006242030001ad22100046d7040000b92060005b160500022a7050002682070000b31050005763240003c83400001201010006dd30300021370600026f1000000133430003d21000004f96140000ab2060002c4a160001f5a500004483720002b11000002a2a0600034460400021371600047fb410003922510002a8a600002062140002f86040000dd6160003ed101000005a100004a71000005df3700000a3206000680704000423b400003ede520001f422100030121000058d2030000933030001b1320000601a500001252200007653030006b0b30000014216000213a310000f0b600005ecb600001b930100005d236000257a300007511000002fe705000219b500004f9b6000009620700010e22000014d3700000003030001821000000c962300022f225000684b600002e0f010000962250001242050001701000000c661300012f6040001272210002856060002f53030000b810300005923100049a20400022b330000773b5000013ea600001f240200002a233000296314000490360000574231000409b600004aa73600022822400029430400025a6060000b31030001287600002412050000db60300000f70400024071400011f2420004846060003de61500022922000013b7260003e6a5000048c226000662a6000054c6240005c0b5000052b2210002476150002fb5020001dda050001dda0400001d233000700f030005a6615000061a5000001261300046d360000005b3000059360400028d2150000b81040007502700006c3604000223a600006a1a060000b84030004a9b500001201000004f17050002137050003e83400001b5205000039a300000812050001be6150000b310100063e6040001f5a300000b340300032a3500003d9b600007142030001b92040003edf510000622700002f8a0300070f60600033a7060002e0f3100009c1030000b85020001e6b600005ac10000025d206000598207000510b4000009e2030002782070000b3504000499332000185210000015a210002e050500040d3700002a860500006e10100000f71600000332300033a61600034cb300006bf2030002fbe510000b35000001b12270001c01000001ff2250001fe2240005c737000009c1050001f2b010000b371500046737000009c40300037932300078831000041ce0400040337000031d36000021723000027da400005fc1000002532300003e8a5000079420500024f60500017c304000095340000226b4000013e6040005a1a400000631040001e6b3000023a10000000473100018310000053eb400000adb6000024710000035e6040001351010000c822100011a3700000027260000f52100000c31000002562020001f2e3200028320300009c5020005e4227000314226000091702000286a310000c9b50000067360000458361000375b530002e0f540000453050000b8f5400006ea52000552b30000579b500003ce6060001be7140000be101000216615000091b600000eb2100006eb3300006127400000b3f210003ee3700007872060003b01000001c6a3000004e3700001b92070000b8f5200021c2030000b8e40000002a600004cf2030006203600000c1b6200005b20500033a7050001bea610000b3f2400027c1000000b8101000445f300001872360007a77040006a12050004b034000018eb600002136040000e7a5000035632300010437100005e3020000bd2040005a060600012f70400004c3300007441000001dd2050003e03700001dd20400007b61400000473000035eb510001892300003ab606000213b010003e83500000273010002782050000ff3500003ed40200017c23200077e232000633e03000120a3100060da04000247b50000063102000344100000039a400005a1a600004bb7050002ef23600003e260000158a630005ed3300000e9206000002b100005c22310007772320003b06040003ed5030000677500003e520300006e6050000472040002ee6040000406030000676120001f32050001daa0300014b70200009c1010002e3235000063105000428361000005b10000061712000039a6000001bb400004b8b60000558312000744604000149a4000057635000039f3200000d7704000784a300003e876000002e3200000d51010007a170500014935000002c60600000830500037be540002406130002eea5000032aa500003ede140002fbf530001bc3200000d01010004ba60400007b706000552b6000066af050005ba23000014b6150000f7101000128b60000038a0600022f22600011131500032a3400000652030001af2320002433200001c070400033d22000026f606000264b500001a62250004bd6050002282260002f87060002873200000b340000027eb500003ed5040001203010002fb10000063f2050000d8b6000005223000001bb600006513300000b8e500006973600001caa600003d373000021671300053b37300016a22100031d35000000020100032c3210001f930300061f370000330b510005252040003a4360000431207000039b600004f11000002c41010005a5b3000021023600039d207000120b2100033624200000d20700025a7060003e6a300003893020003fc2040003f63600000adb500004587140004afb500001032030004847060005d76050000092040002fbe2400027d26000056a7050005b160400014ba600002ff30300009ce040000631010003933700001dea5200067d33000045b3400001ff22700037be250001607130000812030001fe226000458b310006b9a6000012020300038d3210004b974000014a60600046ff0400027e7040001d1320000700f2300019a6050000b3f5400011a3030003a0b500001497500002623200000933130003de101000437606000261a600005d2e4000022a6060007953700004a06050000d6704000436a6000009d3120005183600002e0e53000158b240001837120000b8e410005393600004e02070000ab6060001f131500053ea5000007430100006ea300000952300001622040005d2e530000b3e10000226a500005592270004a77050007103600000343400002a2a5300018eb500001cab5000056ab31000133a210000ae220000002a5000009cf4200019a6060003d91000000aba06000057a400000e333000000f6140000482300007005040002d32030003cc22600029ab600000437200003586060003b137000016071400031f2200001c7202000120206000554a6100009ce51000700f530000523300005f73700001be60400037b4040000b3f530004b9b600001f5a100000803730003ede13000764604000684a3000018f30300049f6040000b8f430006a3a3000001571600007ea300002f8606000040a600000026230000ddb420000b3f13000005a4000037b5030000652040005fc6040000ab10000053ea600000713730000b8e510006b9a5000035b3700003d3736000089a5000022a1000003ae3200000603300000b3e2000000f6020003ad35000002c70600057935000009cf430004a36050000dba400005b4715000067a500002fe7040005756050003e8b3000071c73200027ea61000120b01000066371000519b3000047da5000020e2410000c3a6100027c70400025d6060005dda400000533210001de60500009cf5300021670600009532500036b20400029e2230001c5b5000039c3500006801000001af23600079950000026820500057420300005530300009ce0100001a2200001a62210007b02040002f3a600002082050000ada4000074a3040005c0a400000cc2320002c33030002b030200037b50100035810000011d20600011d20500023a6030006003100000c722600022a60400038c3500003881000002fb10400038b3600004942050001b12200003f42040003893710002cf3200003ce1000002fbe21000646a020000406040002e77030000b22040002422350002aeb210004aa6350003d363400006970400035460400012420600029ab50000120a0300039320300016b35000003c21000032d6030003843600001f2e300002d82240000461010003edf4300025a6040004bd1000004b9b30000445f40000020a60000077230000189306000646a600005d25050001f25040005803030000ada3000044232500025a7050006aca300007103050004a020600028d216000445e500000af226000087210000784b6000023a60500028b23700017b20500032f22000046db500000282000002412060006f8b500001242210001b330300035fa600000903200000a7237000255b4000018370400066c32000018e604000220226000128b500001f2f430000b840200018370500048f20700036a3700004cc2700002f3b600001693040002fbf240001f2e5300000334000077c7040007a710000021c23600067db400000b1205000657a400003861000002ca6150001622060005d2f500005b461400046822100001d330000363370000120a060001e6b500006687120005946050000e220600044a2050002c720300039730300007eb210003506060006f22250002fbe5200035a3500007a7b60000594614000196b420000386060004903700001533050000182050001f5a6000012f70500014a71400047db300001e610000009830300035e7030004712230004b57140000f4320000510a500005d2e420001242070001206050000e77120000032100000d660300057510000021db6000077e23000004b33000026b23700009c4020004253230000c97030002231000002882410005256060006c7205000798b300000f6621000668b5000021da510002b36160004bb60300027ca600004ff3030001c822000034f2050005d2404000069602000140305000646604000418321000061a61000216616000309b500000c4204000444b60000445e3000000f606000579760000181b600007a17040006c76040001b22500004a02050004136240003661000003d860500009cf040000677600005a66060006c36030002f3b300002fbe4000046b3700007612060006582060000b8e02000330b500006b22060006acb6000066ae040002f037000019436000048eb600003867600005cd1000000b92050005c33600000812060002276050004673500000141000005601000004a835000028560400008b2300000c37040001606040004f97040006bb3500001a1350000020a50000525a310003a0b4000048ea500002463700004367600002fb40100035471600048f2060004a3604000575a0400000e100000264b4000021b3200000616040001151000006c8215000295b6000040a2040000a320500004422000035820600009ce4200066af030002856050001192200002cc370000221a40000528204000554a400002e0e0400000f705000043a63000518b6000010060200036333000022f22700009622100061aa0500048e604000040b41000684a60000539b60000010302000633f230006a3a600002433300000156250005363300003282260004a776000002e2000002fbe4300022a70600037be030001caa400002b9370000228227000012614000255a600005c036000006c2500005aca4100021b2200003252050000c6b3000004d226000091100000020b5000033a713000644b40000133b30000217a600000d8b500003d2f500003a1a40000601a4000010060400006e715000076b240001de7060002b03600003953030002ee60300027a1000002fb5030001dd1000001c51000003ed5000005187500000e5320000257b400004cc22100061a2040001ae2260002a93700001206060000917150005acb500000d42500000b1303000270207000219a600001aa2250001f2e4000021023700042837100075eb60000345706000255b3000044034200012120300019f2200005397500000fda6000050a20500018820300018022000003c226000798b500006335010001ad26000013ba310001a12150001f2e4200071c1000000622200001b71000003293050006892140003cc2050003cc2060001273010003083600004f97050000033300000ab2050000ec30400006a3200005c0b300000b523000071c60600055c7140001daa400003edf14000554650000309a500002e7a500001ff2210003b710000055c6050001fe2270003a1b400000d6100000413730000773b400006681000000e220700025110300067722500010d2040004e2221000115a5000032d6040002d4321000794204000372240000413b6200035fb4000069730500033a6150003a23240000962060006a1a0400030760600000470200006e712000307605000363230000612b4000022c70200023b1040000d430400014426000022c60400063d63000000b3030000152210000142150001223030000c67140005b4b4200034560500074a1000007783200002e33600000adb300005d33200005c0a500007872050006e63700004a533000007b616000182b4000005b2040001ed3030001272230002a26040001f332300061b730000436100000226b300000c4206000264660000764a6000065c3210006513230005acb210003f63700002d837000065e236000519b5000001870500033a60500016d2150002ca10100004c201000128350000061b300006b0b400005e9b60000043b2100035fa500002622400004fb36000024c2030001222030006552360001893500000c6a4000032d0000005a5b500000b92070000ac2030001be7050001c5a500002ac22000040b3300002a532000031422000011f20500017b1000002caa14000128b4000064f21400075c2300001fd3700001b622100054cb52000751b6000021960400010a6050000983230002e766000014a60400074a7500005ddb5000000410000047d2600000472050001c7a2400014bb500003792510006bb74000021a103000397204000684b300005d2f410001196200006bc10300003870500010a2040005b63300000e760300070f2040000a32070002b31010003162320003cc20700071c6050000b8e310002603610000932030004bdb61000794a0500017c2300000ff20300053fa4100027c6040000512200002b3a1400013d2040006162300002001030006bc4030000983050003447050000a620400002520100009622600010a10000025a6050000f3b500005222070000602300001af2370001033030001f2100000584203000264a30000073a600001533400001a62270006c71000002fe61400063e6030000213200000f67040006bc5020003c0360000657260000070221000181b400000e920500013020400027c60500014a613000668101000181a4000012d22500027da3000077cb50000700e500000bd20300009ce310001852310001a8b600003ee3030002483700001f21020002992060005d2f510001de21300000a220000149a500001f2e4300037731300013e2020001be100000773b300001403300005606340001252210005dda3000003820400055426000022a60500002c7150002a73020006334030002ae73100034cb400002477040003a161200007f3050000c1a510002e0f040005dda6000001b1000006bc1000003e6b3000028a3600000092050005b461000007b60400009cf020001362420004b4614000799e040001dc1020005052300001ba1000004a0204000277320000295b5000056222000014b100000492b61000360204000255b5000010423000028820400010a2030006bcf5200002c70400011960400054b61400039c3600003773030006bce040003bf3700001ce1030004b870500026c37000036e3300002f3b500003ab1000006b9b500006fb3720006bc1010002e0f0300010b23600012875000037bf500006f81000003d8a600001222050003213030000b8f2100048f20500027b2050000b8e0300017f303000587b400005fe2360001f2f4200010323100038c36000053fb510003a234000038b3700001622070003da2070002ae1000002f5203000751a610000b8504000261b60000531b4000038932100009cf0300000f613000128a40000255b6000027eb600000fb21400041ca0300001ba3000061aa060000b350100000b20300016f3230004b46050001f2e5400002c60400020820700026c37100005b20600020b370000223a5000038437000032ab5000026e20500001ba500005ee23500040a2030000173230005ddb300006331010000f725000013b2310006a6f030002c0204000255a3000026f6040000192200004bba60000182b50000423b6000014a70400006e61500009cf2100074460500022c70500013e603000002625000213602000150704000160b5100057560400000d206000798a40000559207000662b3000076460500007ea40000160a610000073020003de71500013ea0200009c50500013eb600005c0b600000b3f150004587610006d93720001db2210005d2100000568320000720704000158b5100055c7060000b3e2500013ba210003a0a61000047206000164230000597210000494206000352b5100049537000024f10000033820500006820000034ca400003a1a500001ed3700005ddb40000255a5000075eb400005a1a50000084212000754320000067b6000029aa30000015a020002951000000046020002ae605000352b310000cd2250004347150004423230000c96030002ac2400001bf30300010aa0400036335000009cf540004fb35000035461500046b3030000d8a6000007370500047f7060004aa7150005702050001132300005082030006331040001253200001f24030004afb600005c223600035860400035a3600000576240000343250007602200003a32070004bab6200033b20700060e2040006a1605000436b030000f3a6000042e36000055c60600004536000071c6040005b461200015f2310002fb5000001f25010004a91000001fd32100039d2270003301000002bf360000309a300001dd60500053420700019cb6100067e2050001493600000ab7050006331020003e8b500002b1b6000004373000025da04000525a030006334040002742300003666040000aba0500027f231000445621000057b300000386050002de320000541330000462203000020b600002c020300050e2200005dd73000014b70400029aa400006bcf4200000f7150006335050000c66120005cdb600000f660400009523100006710000010a60600007c270000073704000183702000437604000050200000657b50000043b200003ac205000419b310005c330500024fa040004e163200053eb6000024fa0500026f61200046fe020005c73050002b53300002b07020001de6040006337210002642600004bda0200000b3310001432200000092060001a8b4000000831500044550500024760400009e23100019c60500049270400042632000035fb50000004a300000c17200007b0a040003ab705000149b500002e0e03000150a600005fd20300021421400026161500040220400049fa600000c9b600000bd3030001f5b500000013030000033350002b17040003763500000b8f530002f22050000c6b6000057636000022c716000318b5000047f6060000b3f230002dc32100011922100003e3210003ac2030003e873000010aa030001b620600008e2350003d2e0400055c71300048510000034460600002c6030005563030003483420007983400000cc33000046f40400017230300047da6000055c71600026b2300001836040001ae2060006a16040006bcf430005256120005d51000003d2e5300043461000025a000000100b5100006c2040001f920600001810000014976000063310300007a220000551713000445f310000e22050000f6100000657b400001452300000c3604000160100000255000000528205000018a050001762200004927140003456040002137320002ae3310001863720002d320600030f3030002510000001853210000126120004ba6350000fe3200000772360003ee3050001b760500061a10000039233000066a100000445e42000183a600000917040006bce5100001c2300005c0b400002166050002b534000027da6000022c1000000102000004b510000055cb010000b8e4200040962400006d2050001dab400001c7a030001322200003193700004056140002c020600006970500023b00000007eb50000784a5000018933000025a60300022c614000386b500000b3e140000c3b30000076a600004586340004846040002fe1000004454040002136050000072000002b82250005ca34000019f330000160b5000066ae03000181b50000065206000039b300000c42070005a42140003f3614000601a300002ae60400024fa0600030710000007f3400003e836000030837000010121400058f3300004afb400002af205000552b4000020634000019aa3000015c373000076a130001cb3600004376050001b92410000bb370000554a60000002703000554a300004bb605000119a600001a63210000c53130006a6f5000024f60600009ce520000b920400059721500076120700001c33000059522500003621000023822000012b2050000033100000c9b400000313010000182040004a77040001d33030006d010000035060400014e3230004b56060006ec230000076703000552a600001e82300001f2e210002a871200033a10100021e00000018110000009522300006c3030005892250004856050005402360001c12060006bbb400004b1a6000023da500004e020600021a0000000406020002ec3700002170000005eca600000a320300000120100007a3200005eca400004bda030000adb400001423020000401000005606040001c070600018e1000002f3a30000015a2500070f2050003dd2050002e33700002616050001a8a30000005b40000380b3000041ce050000962270003ad75000041220700044c30400035210000011460500021134000053ea30000380b500002d83500002000000004196140003586050001c7713000219b6000074920500061a6050005f820300032f24000000f6050005f734000035fa400003a232300021b24000044510000018934000006e70500013e70400056c2370000012030005892200007462050002c823000019720400007724000032223700074ab0400001ba400003d25050006293730000dd61300037432000028570500021eb600006a1a05000751b400005612360003c0303000413b520000a62140003a530300054bb500001a53200003076040000dd6100002ae6360006db6060005a57400000433200003ba203000319237000181a30000183a610005393040003b061400055b2140002b3a150001a8b500004d830300009535000002a20300061537300059fb500000c6b500004aa61600017c36000017932100030d227000257a4000048e62000065a3300003edf0300019a7360000c37050000382050000c720700037c2040001733600001013020000353030001dc0000001f5a40000005a3000014a70600036c2300000c42030003bc61400070f206000510b500002283300002e72600002483210000b810200074920600014a1000002ed2200003d2f4100048c206000100a600005d6303000247a500002bd205000265204000662a30000160a510006f62300003ebb600000b3104000133b500006931000004523500005663300007462060000343200005fa37300016b2150006233700001ce0000006687040005acb600000b3e15000552a410001be6130004e1b400003ed1000003d2f010000571000003672250007976040005cdb4000024f2040005f537300034cb600001c700000024f20500006eb3100025d20400027020500066623600047da400004feb600005517050002197040004a0606000286b510005a12400004feb30000030323000100603000120b510006cfa2100006ea610006331000002fbf30000055203000352b6000076e20300014220200001323000017b60500009c102000149b600006d0b4000055c61400068b2400001ba000000366b610000f67030000112030000e920700043471400009ce5400007660400018ea6000041c5000001e6a510007b0a500006c720600028a370000587b300000c6b4000053fa400001f33030003dca210003d8b60000330a50000380b400005941000001bab30000008321000115b600004b41000002fbf500005d76060001a80000000f0a50000264a4000023e3400005517040006a3b500000b8f420004572300004ae2060001e6a6000006b2200003b760400041363400001ba20000352604000264a600003b0b600000126150002167050000b81000000b3f14000784b300001713200004a7731000307a050000e760400004720700010427000046f503000057b400006b22070001ba76000019a0000002063200006303030000c3a600000113040004fb3700003863600001b62070000b8e54000445f41000784b500004927050001312250002fbf40000120b6100018923200024061500063e60500014a7160000b3e2100009ce0500000231000004060500007360400047da3000059310000001e302000221a500001ae2070001deb620005c137200022220300036663400019c7060006c760500050523200056a704000115a6000009cf52000123330000794a04000038a0400021670400026c3210003ad61400037be400004022030003dcb600002ca71500018300000009d32000004e21000011032000025b3030001b520300015122000034f2030002b732100046fe030003d9760000120a020000132510007502600001c76040000bb37200035261400046220500065f303000009303000217a3000025e3700000253030002a22060004f623600006310300027d65000067d73000044470400020d2050004455030002b1b6100070f1000000b85000002aeb310001ba36000041970600024f20600045d35000012f71300035ea5000067e2060004441000004f7a0500011323600002a303000221b50000208225000445f510005a61000000ac323000519b6000049a32300010c37000063e60600021da400006db6040004aa71400019c704000120705000207321000005b600007592300002b37160002d63700003e6a4000016000000019ca3100010c23600072010000059a37200027da6100056c2300006e96050002866040003dcb310000b34050004f7a040004d92320000092070004346140000c173000003523100069633000042bb400000b85010000b8f4000007b10000012130500055c7040000032300000fe2260005fca6000021eb500000582300001cab4000053f1010006d6a600004d12360003ce7050001f32060001dd60400022c61500012c3300003e8b6000009f21000014a0000002617050000242030001f2f530000b3e5000035060500008d372000587b600004c823600009c40400032a76000047d6500004cd2200005517060000083700007a421000012f6140000b8e230000113010001706050000883730006a3b600000ae3400002ae7060004f77320000dd1010000e136000004b23000009c5010000332400000b3e4300001ba600002463500000d6604000375b400002166140003bcb4200021363600027423700067e207000128a6000002310100027da500000dda1400053ea400006aca600004b1a500000b8503000217a500002f920400012f00000036661400027022700041973000046e2350003b76060003ad7120003bc7150000ae3200000b35030001632400000047050001f732000041c10000009cf01000564373000612a5000009ce230001280000004662250002a6204000510b600003b0b5000032f3200001c72240000ab6050002e63310000112230002e62040001d13400004856040005e12360004367050001cab6000012000000076810000057b3700000f0a300000623710003506030001c833000025c3300004e2205000662a50000751b5000009c5030000027040004b9340000258227000657a5000029622000034cb500003f3b50000644b500003306040001be7120002511050001beb600000d67150006a6e13000115000000114000000186313000216604000240a6100044d2360002eea600001f24050002532320003ce704000309b60000221b400002ca21400044723700008a3300005b16030000eb3210000891000002c4716000773b6000008f32000046fe010000b3100000015621000593a500004a360600019ca0600010a0000001a022500023b1050006e636000048f2260000983400000c671600041cf030005c93700006c7a0500003c3210003f360400016070400032aa300004b46340000121010003a1b6000067db3000018ea500006a6f4000000470400019c2060004346120001e6a5000009170500010000000011c2200003d2f030000127160000617020002e7a600004832250001007040002ee61300015f2410000063100002b32140003d25040001fa32400040973600018b2250004376030001cf2070000047060006a6500000226b500000f3000000091a6100007b6060005d71000004bd60400037b1000003f43230001852210000422020000126100004056040004a7b600003d2f5100035f7400000b372500033a10000008f3300001c76160003eb7040002276040006582070004a83700005d560600046f103000061b3100008b3200002ab3700000d66130000046050001433400000f0b500004367040005cc2500000b8e2100055c1000006aca4000007d2200002a8b610003a010000046fa0400047f6030001c7a040001cb37000021a1050003bc61500021610100034922100077c10000053fa510000dd0000001113030000407040006bb75000000d20100044c2300006f8b600000696030000333200000d60000006c760600007835000052510000043636000002e3720004921010001f6303000163231000684b5000046fa0300006ea310001e67140003d81000006db100000680b60000061b5000025a7040004051000000262060000b3e300002001050003ad63400000c220000485705000375b500003eb10000009ce210000372060000c60000005a5b4000044c23200019a635000484613000154235000657a6000001820600002c6020004451030006a65020002eeb5000004822300045236000046f101000558320000151330000352b61000133a600000b8f02000386b600002c46140007352200004927150003ad760000127224000043b430002e0f410000b3f1000057020700014822400054cb21000060236000002b200006582050001f210500074a360000100a5000010b22300070fa040000b8000000662b600002ef2300000e82500001cf206000223b5000046f104000612a6000046f4010006b96030000b30000002e0e520006a3b40000417b600002fe7060006a6f240004342140004921000000ad0000005dda500006a6e5400033d32000000d3020006a3b3000005936000046f5020004de3720000e7b5000074a704000417b400001dc1050005256040000af2200004b87600002e7b2100066ae050000b8f310002e04050005612300001e12270006a61000002a26060000243230006a832000031810000023e3200002b53200001f2e31000693a500001bab6000044510200028e36000014ba5000041c10100053fb4100026723000009c0000003c734000054b704000158a50000052370000434a1400017c3700003d72350000542260004d33730000532210004a3100000179371000061b600001ce1050006b63200003f3b6000009c10000042310000067da6000004c235000124225000173370000018a0400044510400000f6030000b84000006192030007a933000043461300003e3610006c720400053fb4000053835000067db5000027d2500002eeb60000798740000213a0400009cf3100028563400019a7060000062200000156240001f2f4000046ff540000052600002b16140005e9b400002ae6150002a87050001e66040002216030002ac32000060932000027e62400058922100035e70400049f1000000d8b4000013720300014a61500010932100037934000046ff520000916050003bc612000286100000110220000196a130005a010000075eb5000019920300066af0400011c3400004082040004e020500036232300015437000053eb5000079760300044a20600007e0000006b220500014e35000024122500041c1040005282030000b3f2000002ca3100003422000007b0000002b36150001213030007923200001f13700002483230000760000003d2e5000006223000007300000043f20400021910000008a230000528207000133b600000223300001a3216000374220000091a6000017e32000006e70400018032000029ab300004262200002fbf1000043671300004c23000013e60500041c4040002b0b12000081313000150a5000012f61500040910000022e204000038a05000445f5400001736000006700000068522400040b3200003bf305000023310000309a6000003520300067c20600026f6050000152250005612310000ab60400041c5050000691000004197050005481000004feb5000027020600056a100000069605000255a400004451010006b0b600001daa6000032ab300004f7a6300049937300001932000072070500042eb6000046ff0500055920600049537200040963400055920500001622100053fa50000003360000768b4000041970400018b24000017e21700078b3700006bce030002e761400048d372000720b600003d210400006c31300046f1000003867040003751000000112010001782160001f2e520000c1b20000657b300004a736000022c70600033b20600003e27000023a63400035fa300006203700007995010004f7a410000d67060003293040004846050005a0604000405704000784a400001c7a02000247b60000417b5000015f321000768b600007b06040005232200004b9b500000c0220000168227000167216000076b020004b1a400005eca3000016422700041cf25000478373000352b500003bc2150002a86040003bb235000217b400001da100000043000000601a60000476323000403303000606b5000037321400004000000041c1030001ad2700003043210000b8f0300019c6060002c4b420000396120000e77040005db2030000156020001552270001c070500036f2360006bb360000768b5000022661300015d221000019340000534206000510b300003f03210005342050000187060003e6a60000799f040005a16030001f2f3000037b4030001ee2250006d61000003072050005c73600003d21020002c4715000160b610006123400003edf020001b5303000662b500001dab600003bca150005797500000c720500046ff320000390000000380000000b22310006acb4000026f6140000953300000b3f250000f23030002b0635000525a04000345732000548b5000037bf40000492b60000554a50000115b400000fd1000001943500002fe60600002c00000031620300022d3700003bc61300047f6040000652500006f360500035e6030000bd205000213204000120a5100041ce0200035ea600003dcb400000092010001372320005397600000d8a40000090340000633e040000dda1500006e60400001b0000003162050002e0f510003d2503000115a30000612a400000b8f230005d2f4000061aa0400001800000028e350000318b40000798a3000003720700012e232000531b6000061a604000436b6000054b1000000150000004b56040001283400000e137000001200000013ba610000b3f4300027e1000000c820500009222400024120700076460300000f00000000461500008f21400012a2160000c661500050523100001421000037be500006973700000e23030001be6050000b8e5300008a2310005c0a3000012b20400023a60600044470500036023000007b70400034820600046ff31000522205000018606000039b500000186050003e8a300000050000000b3e2300071c20500043935000046d1000000040000000033410000dda160004366150003a0a600004e1b6000037b10400076a36000037933000046ff410003f370400000200000001332300037c23500009cf2300047f60500055c604000445e410001beb61
  | 7 => 0x4400000019f6500001610100000c40500001af5400001510100002bb40000019f6300002ce0500000be51000018103000000f4300000da2100001ae63000024e6000002360500001710300000b405000018105000012f4100001840300001860600000710200001440300001fe40000011f2300001710100001de0500001740300002e350000014100000017b5000001850200001ee5000000870500001610400000a50600001b400000015104000017504000002f62000003f3200001610200001ae50000016404000012503000015106000008f0500000ae60000015404000006100000011501000012f51000016505000020a06000013403000018f65000005102000016604000011f63000010f23000030e10000015505000018f62000017f6100000af4100002fe0300002ba50000002f4300001410500000ff1300000db31000017f6400000862100000350000002ff6000000ae5300001710200001660300001af10000021e20000002e6300000bb50000016f6200000a40500002cf04000010505000015f26000000603000019f43000016f65000008506000000f04000010f63000015f25000001f6200000240600001610300000f50600002c500000015103000008603000017f20000019e51000009f3000000bb6100000ff23000013105000000604000023f0500001a72100000ef52000022f06000009e4100002e703000014106000021f30000020e04000008e03000014401000001f41000007e0600000df51000008f41000000f2500001a400000019f42000009404000016e06000014504000001b21000008e52000001e6100002ce60000019f52000011760000024f5000001de60000017e3000000cf5300000e500000013104000019e6100000840500000ef62000000f14000030e3000000140600000d504000018f4200001ea6000001240100002ce0400000f72100000f70400000bf52000013102000002a5100001340400000df61000011403000014f26000017f54000017e4000001cf40000000e2400002ee40000007706000014f2400000fe03000013501000018e5100001ae6000000c504000008a2100001410300000a62300000cf6300001ae03000017e1200000210600000ab21000010204000000f20000016f1500000b504000015f15000011f0300002fe60000017e5000000160300000bf62000018f43000026f30000019e30000000b60000010403000013f62000016e23000024f40000002b62000017f53000018f53000015e6300000240000001fb50000013f6100001210300002ee0300000f403000017f13000018e6100001110100001310300000750200000650000001ee03000017e62000019403000013b60000016f14000011f05000015f14000016f24000019b3000000af51000015f64000001106000006506000016e63000022603000008b3100001a500000015e23000012102000007f1300002fe04000011104000010105000008704000020e0600000550200000e402000030b40000007e64000012104000012402000014f54000001e2300000f106000018205000002a6000000a500000017b3000000d50000001110200000a504000011404000000102000019e43000008f0400000740600002ba2000001240000000450000000af6100001c100000006f4300002ff50000010e03000011505000009f4000001d204000014e6300000ff0500001310000002af05000018704000023e0600000c403000006e51000011721000015f05000005f5300000df20000018402000010104000005e40000000e5300002be10000018e0500001a703000008f51000017404000006405000005e6100000b40200000f104000013f51000014f51000012f54000010102000021f40000010404000004f5200001da2100000a100000017f10000011f62000009503000014604000022101000007f06000016100000014f61000005406000011f6500000f10100000470200001050100000f404000012101000004e6300000d104000013e23000016405000001400000014e2300001110300001540500000f50500000850400002e360000004406000008604000008f61000018e4200000c104000011f60000015f03000000100000013f54000026f50000017e54000010f6200000e103000008e04000027e50000000e54000013f2400001ef6000001510000000b104000010f6100000d10200000ff21000003400000013e6300000e10500001010300000e40300000ff25000016e1500000d105000015e1500000d40200000f10300000e50400002eb4000000ba3100000f60300000af1000000040000000d503000002506000014f0300002bb6000001671400000c10500002ef5000000662100000b10100000cf10000003f4100002cf60000023f04000014404000011360000013e5000000c502000003e5200000de2000000ef6500002010100000b10500000b50000000be40000011f1500000ef64000005b21000024e20000024f3000000df65000013e6000001940000000340500000de50000015e05000002f2100000b50300000e10200002360400001670400000df63000012e41000002b10000007f63000011e2300000d101000002e5300001d10000000162300002af0600000a10400000cf65000015760000013f10000022f0400000cf62000001506000002405000008401000018603000010621000013f04000012f32000014e5400000db2000000c10300000bf65000010f51000006f5300001170300002cf05000011f14000007501000012f4200001850000000bf63000011f24000007f2300002b61000000ff6500000b102000012e51000005f63000010e23000011e6300000110000001ce3000000a103000030a40000000502000001f2300000910300000fe13000020e05000006504000004f62000018e3100000a105000001e51000013e5100002310000000a403000006f6300002ae03000000e03000010f54000011705000017e3200000f70500000810400000550500000820400000a502000010f2400000140500000b61000001060300000ff64000005f23000012e30000015e04000024e5000000ce40000002e30000000f5300000ef04000000e04000010e63000011e0500002010000000ff14000012e20000014e06000007726000004505000016e4300001761000000910100000df43000000e64000015e43000008a0400000fe23000004f02000030b5000000ee5200000af50000024e10000027e2000002060300000910400000af65000001b1000000040600000de5100002eb6000000ba4000000810200000af6200000cf4200002bb30000002b6000002ba6000000950200000a101000013e0300001fb2100001140500000ef0300001df60000008105000003f30000008402000000b50000001b4000002471000000bf4300001840000000ce5300000ef5300000df4200000af4000002250000002e750000008503000017f4200000da20000001e0300003040000000df5200000ee6200000ab5000000740300000be52000017400000003f5100000d61000000470600000fe0500000de6100000da5000000cf41000004704000002e6000001fb30000016f5300001040100000272100000cf51000015f5300000910000001650200001a101000008f6500000bf4100002a605000014e13000015506000002f5100000ce63000006403000011e1500000f40500002f506000008f6300000ab4000000350400000bf51000000f60000011b6000000810100002a102000020f0400002e50600000540300000be62000016400000017b20000015f6100002ba3000001660600001540000000df3000002d50600000710100000061400002a60400000250200001cb2100001d60300000440200000cf50000012f5000002f400000002f6100000af42000013e43000010e5100002360300002a10000000fe04000014e0300002ef5300000e404000001a40000021e3000001de0400000fe6500000ce0300001ef0400000ae51000006104000017a30000001f5300000d40300002e40000002ef0300002df52000024f20000019500000007104000014f4300000df1000000510500001fb4000002de0300001450600002af04000027f30000006a2100000af4300000cf20000007106000007623000009f32000007404000017a4000001f62300002d400000026e1000000410500000af53000014a04000000f6300000150200001f10000002be4000000750500000610100000b403000023f03000001f6300000ae61000014f65000009e4000000ee04000008f43000014e2500000bf1000001af50000013f1300000610500000de43000017a5000000510100000640100001fe5000000bf6000002fa5000001350200000cb03000008e5100000bf3000001d621000000505000006502000022606000003401000009f31000005106000005623000005f10000007f26000026e50000004103000000f2300000ce4200001cf60000009f4100001ab21000007f2500002bf4000000660300002cf03000005504000011f04000013f25000007103000004106000004602000008f42000013e65000004403000012e2100000be43000002f10000011e4300000ae30000008f52000019e60000006f65000004504000000500000017f40000010e0500001ff60000006f62000008e6100001df04000030f40000016a03000006103000005f26000021f50000003e30000005f2400000310400000af2000000cb5000001440000002bb50000000726000024a4000001160500000510300002c506000015705000005b50000004f0600000072100000db30000010e43000024a3000002ff03000027f10000012e50000004f04000023a0300000aa3000001fe30000000a6000000410200000fe4300000210200000770500000140300002be5000000870600001cb5000001810200002b50600000310200002cf51000013f64000011f53000000b1000002a502000003f40000011e0400002ff0400001250400001860500000ae4200002ce23000008f06000013704000011502000014f05000007f1500000310500000bb10000003402000022e0500000040300001570300000bb6000000840300002c40200000210300000350300000bb30000012f4300002bb20000007e6300000ee32000012e5300002bf12000011f2100001f721000011e6100000150000002af5100000210500000240300000de21000006f4200000c303000010f13000005a6000001340000002be53000001102000028e30000002f6000002ae63000010502000002504000009e32000007f1400000ff53000005f5400001cf3000002b405000023102000006e5300000be2000000ce1300000f50100002a40600002e760000007f64000027e4000002210200000ae4000000af60000021e5000000ae50000003101000005e63000007e23000010f25000008e43000004f54000018f05000000105000015f04000010e6500000be1200000820300001d605000006f41000002f6500000110100000ff16000028f3000000fe26000002f64000004e62000017f60000006f51000010500000006e03000024b6000001ea50000005f51000008a03000001105000002101000010f06000001f10000006e63000000a5000000ef42000005f61000002a40000010e04000012f5200002ef4000000e50500000150400000df3100000ab6000000aa50000011f64000029506000000104000004f53000012f40000005e2300001536000000d505000001f4000001460600000de30000030a60000004f6300001e500000000106000000623000022f0300000040400000cf2300000ef50000004e0200000ee60000007f0500000c50500000df54000007605000001f6500000050100000ff06000006a4000000ff0300000de6400000bf32000029f40000001f64000013101000000f50000007405000010f64000011e2500000b505000001103000005f5000000ae31000029e52000028e4000000cf54000022604000003f4300000df40000030e4000000ff2400000ce64000020206000028505000010605000026f40000029405000018100000000f2600001a10000000bf54000003e5100000640200002c400000000f2100000be64000012f30000018a03000015f6000000ba20000000103000002f24000001a60000011704000010e21000005404000023e0500001af0400001ca61000008205000007e15000009e1000002b71200001da60000003f42000014f06000011b2100001ee0400002be20000002e5100000fe1500002750500002bf5200000440400000ef63000003f52000030f50000028e42000001e40000027f4000002af61000008a05000008e2100000df6200002650500001c10200001cb4000002550600002840400000af21000002f23000006e42000005e6000002060400002450600000a50500000ca51000002f53000005703000014f04000027f3100000cf6100002b40000000cf40000005e54000007621000001f24000002e61000024a6000001460300002a50500000ee54000020f0500000ba51000026f4100002a400000025f4200000bf6100000af5400001110500000de53000004e5400000ae64000001e53000017e10000011400000023502000027404000015e60000017613000025e50000024f4200002ef60000009f20000022502000001a50000000f51000024e5300000950400002150500002540500000da3000000ce52000001f21000007e05000008f31000014204000024405000000e63000001f5100000be53000019e5000001e603000008505000010101000023f63000003403000009f43000010e25000001e63000004605000022f5300000cf60000023e1400003071000000f105000018e04000001b5000000db4100000fe16000022e64000000f54000006e40000008f5400001010000000db4000002340100002bf60000008e64000021e41000002404000010706000029f50000000f6400002240600001fb62000000e23000010604000021404000030b6000000af63000019f40000010400000030a20000007e43000003e4300000df5000000ff1500000e10400002950400000f70600000f70300000ee50000023f06000005721000029f6000000d10300000f40000002050600000de5400001df03000020606000028e10000010f03000002e24000006e13000005e5000000ae52000028f4100000470300000140400000cb4000001f50600000c102000024b50000000e60000005e1300000810000000ce54000014e05000012e10000012f20000008f6200000ef5400000b103000020f2300000be54000004e3200001e50600000df5300000850000002840000000ee65000000f10000020e5400002c603000003e50000007f53000028f5100001d506000027f4100001ff51000026f20000009e4200000de6500000750600002040500001c502000002e40000005f0300000510000001fe2300000770400000cf52000001e24000017e20000017712000025f5200002fe50000008e5300000ce6500002a60600001ef2300001ff2000001620300001ce40000006f2300000cb60000024f5200001af6000000bf53000022e03000019100000007f61000027503000007e2100001df53000024b4000000650500001ee51000001721000027f5100000be6500000e400000017b40000005f4300001cf51000000e5100001de2100002650400002550400000820600001e40500000550600000d404000017e60000026f5100001c721000025f6200001ce63000029400000013e0400002bf3000002be60000006f54000016f0300001d402000023f13000024504000004f4200000d400000006e64000019f50000018a0400000a102000022f63000024f6200000450600001c406000008a0600000ae54000019f6000000c404000005f65000012e4000000db51000018f03000011e60000028f5000000f500000005e25000016e0500001ee60000003e2100000c50300000b404000018a0600001b50600002c605000000625000004f6500002360600000be60000023506000000e50000024610000004e0500000db5000000b502000023f23000022505000030f1000000c40000000cb42000002e31000022f2300002150300001ff5000000910200002840100000af5200002f100000007f2400000db61000009e4300000c50000000560300000be3100002ae0500000ae6500001bf4200000fe06000002624000011e0300000810300000b400000008e5400001be5300002be30000006f6100001a506000002b30000001b6000001b405000003f31000027401000001e6000002ae04000007e65000007604000030b20000015704000005f21000009f42000003505000007f0400002a500000001e13000026401000020f5300002540200000460600000a404000020f03000005b60000004f0300001af2300002ee60000008f53000002f4100002440200001ef0300000a501000006e52000003f5400002e10000001ff21000002505000020605000015102000010f0400001ae54000010703000008e65000005e64000017b60000000e4300002050200000710000001a40500002c10000000ae23000020f63000005500000027103000023e04000014706000002f52000007a2100001ef5300000de10000023403000030e60000002e62000006a6000001ce50000004e64000001b2000001f50500001df23000018f0600001da0400002240300000a50300000ba60000003f5000002610400001ab5000002510400001c50000001ff61000009500000003e1000001cf61000028f20000012f10000028e50000024104000008404000001f43000001e5000002ca6000001e502000000703000001505000008501000006b60000030a50000009e2100000be10000005b4000001ef63000030b3000001d505000021f10000024a20000024b3000001df6300001c50500002610200002c60400000710500000c100000008606000009501000014102000015b60000023106000027e30000008e3200001cf21000007e61000001f52000000f13000001e62000022105000024103000016f0500000be3000002350000002510500000050600000af30000025400000001f50000021103000008e0600000850200000de4000002410500000610200001fe60000002f63000024403000019506000006e5400000f10000002bf50000000f6500001820300000ce5000000a400000024400000018e06000000e25000005104000007e04000003e53000023104000007f6500001bf5200001d604000005e65000005e03000028e20000022104000020403000007e26000017b6100001c726000006b40000021101000017f5000000ab30000023404000004104000019f41000022106000004e65000022404000002e5400001ce6000002350500001ff1000002af03000021104000006f52000021401000019e5200000210000001b504000022501000016b62000009e2000002f60300001bf62000006e65000021502000001f6100000f606000005f6400000860500002bf10000007500000019405000024a5000000cf03000013f0300000770300001ef5000001af5300001e403000005e26000026f10000018506000023400000008e3100001df0500002bf20000007401000005f6000001d403000004f64000022100000021e10000008e05000017506000022f2600002010200000ba1000001d500000016e0400000750300001af0300001cf10000002b4000002240000001cb60000021f54000004e06000000f24000002b52000013f50000021e40000002b21000021f5200000031000001f105000001e5400000170300001a502000006e60000016506000006404000007e5400001af63000018f41000015502000016e03000026e20000014605000002a5000000ba30000006503000017f5200002050000000df60000018e5300000800000000540500002ee5000002010400000310300000750400001e102000019e40000017e13000003e54000005503000006b50000000e6100001840500001d105000006f6000001450000000bf40000006e21000020e03000020105000004405000026e30000020404000016f1300000840000001f103000018604000023e03000017500000030f60000015f1300001c105000010e0600000450200000cb41000002104000030e20000020501000016e24000005e41000005f4000000650100000ca50000017612000015e64000002e5200001f403000006a5000001fb6000000da4000001640200000bb41000026e40000005501000003f1000001f50400001540600001b402000004e43000003f53000002b5000000bb51000019f3000001662300001e10500001e40100000f102000020f65000002f30000028f4000001c103000030a3000000450300001450200001771300002fa60000020f6100001d40100001e504000002f5400002010300001c106000019a5000001ff6200001c40300001d504000016f06000007e5300001ff64000002e6500000c70300001ff30000001104000006f4000001c50400000da51000001e52000000704000007f0300001a403000019f51000024b20000023703000014f5300001b10400001ef65000013506000003404000022e0600001ef64000014e6100001df6200001cb3000000de6000002b710000006e2300000350100001e10300001150000001df6400000010100001cf26000019b40000000e6500001440600001a704000001f6000001d10300000bf20000005e4300001cf24000028f10000004705000024e4000001950400002f604000001f54000002f20000017a2000000da61000003e40000019f61000003e32000024e30000003f20000010f05000013f5300000bb4000001b103000002501000001e65000004e42000007f43000013e2400000b71000001a102000003502000018a0500001b10500000600000001b403000000b2100002a60300001670300000db60000027f50000002e43000017f30000000f61000013f20000027f2000002040000001771000001de03000018f5100001b500000010a2100000460300001ff40000018f04000017a60000000e26000006f13000016605000017f12000013623000002503000024f10000021f2000001ff54000006f50000015e03000000b20000005f13000018204000001f2000001a10400001f500000022f05000023203000016f2300001bf6500001f40000001850400000150300001e100000015f6300000670300001a10500000a72100001bf60000018f6100001ef2400001a404000017505000004f3200001250500001b102000017f62000006e5000001df5400001150600001820600000be5000000fb2100001a501000001e41000000405000008f0300001ee5300000d71000001cf5400001650100002260500000050300001650000001de23000015501000003e31000001501000016f63000007603000015f2300001ce61000012f31000019f1000002f50000001e400000000f0300001af65000011f13000000e1400000bb20000002500000030f2000001060600001050600001af61000012e4200001df5100000ca52000002e41000024f60000019b50000030610000011e24000013f6000001a10300002eb5000001d40000001cf5300000050400000f502000019b6000001240400000da60000011f2000001cf6300000740000000300000001550000001e604000014f6300001c400000020f06000010f53000002f40000003f21000019104000010e2400000ff6300000200000001bf40000006f64000014505000014e0400000fe1400002ce0300001040200000e506000002e50000018401000014f23000001e43000005f25000013f2300001be52000002f31000027e1000001ae0400001350000000c61300001740200000d50600001370300000ff1000002e500000006400000018e03000004f0500000b61200000ba50000018706000016f04000030e5000001bf4300000c506000016403000005f41000030f30000000e1300000ef02000015403000013505000013b5000001910500001bf5300001af21000019f2000001cf5000000ff04000013f6300000df41000003e2000000ee5300000b506000001000000005400000001f0300001be62000004f4300002ba40000022e0400001950300001070500000de5200000bf5000001472600001810400001ae53000010a04000002f5000000e40500001ab60000017105000006f03000004e0300000cf4300002ae06000001f1300000ce6000000d405000007e0300001110000000760600000ce5100000000000000bf4200001af24
  | 8 => 0x505000000f30000000e41000000404000000f40000000503000000f50000000400000000103000000101000000104000000401000000502000000f54000000f52000000100000000f32000000e40000000f31000000f41000000e50000000402000000e32000000e10000000f20000000504000000f43000000e53000000f51000000e42000000102000000e43000000f42000000e54000000403000000500000000e21000000501000000e20000000000000000f10000000f53000000f21000000e51000000405000000105000000e30000000e31000000e52
  | _ => 0
def Z_I (s : ℕ) := bar 252 (Sgen 252 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 1 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 1 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 49 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 49 0 = true := h_4_0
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
theorem h_5_1200 : span (Z_I 5) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1350 : span (Z_I 5) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1500 : span (Z_I 5) 84 1500 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1584 0 = true := (@span_join (Z_I 5) 1500 0 84 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500)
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
theorem h_6_2700 : span (Z_I 6) 150 2700 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2850 : span (Z_I 6) 150 2850 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3000 : span (Z_I 6) 150 3000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3150 : span (Z_I 6) 150 3150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3300 : span (Z_I 6) 150 3300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3450 : span (Z_I 6) 150 3450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3600 : span (Z_I 6) 150 3600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3750 : span (Z_I 6) 150 3750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3900 : span (Z_I 6) 150 3900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4050 : span (Z_I 6) 150 4050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4200 : span (Z_I 6) 150 4200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4350 : span (Z_I 6) 97 4350 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 4447 0 = true := (@span_join (Z_I 6) 4350 0 97 (@span_join (Z_I 6) 4200 0 150 (@span_join (Z_I 6) 4050 0 150 (@span_join (Z_I 6) 3900 0 150 (@span_join (Z_I 6) 3750 0 150 (@span_join (Z_I 6) 3600 0 150 (@span_join (Z_I 6) 3450 0 150 (@span_join (Z_I 6) 3300 0 150 (@span_join (Z_I 6) 3150 0 150 (@span_join (Z_I 6) 3000 0 150 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000) h_6_3150) h_6_3300) h_6_3450) h_6_3600) h_6_3750) h_6_3900) h_6_4050) h_6_4200) h_6_4350)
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
theorem h_7_1350 : span (Z_I 7) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1500 : span (Z_I 7) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1650 : span (Z_I 7) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1800 : span (Z_I 7) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1950 : span (Z_I 7) 25 1950 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1975 0 = true := (@span_join (Z_I 7) 1950 0 25 (@span_join (Z_I 7) 1800 0 150 (@span_join (Z_I 7) 1650 0 150 (@span_join (Z_I 7) 1500 0 150 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500) h_7_1650) h_7_1800) h_7_1950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 49 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 49 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037313765654528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 252 9 (fun x : Fin 6 → Bool => (16927037313765654528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (14 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037313765654528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 10]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037313765654528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_78005__k10

theorem PEqualNP.Outside.V_meta_78005__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037313765654528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037313765654528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78005__k10.upper, PEqualNP.Outside.V_meta_78005__k10.lower⟩
