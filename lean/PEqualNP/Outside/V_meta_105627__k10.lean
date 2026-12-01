import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_105627__k10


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

def rows_I : List ℕ := [4, 5, 6, 7, 9, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 40, 44, 44, 44, 44, 64, 64, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 72, 72, 72, 72, 80, 80, 80, 81, 81, 81, 81, 88, 88, 88, 88, 68, 69, 70, 71, 41, 73, 42, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 48, 49, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 96, 41, 49, 97, 42, 50, 98, 43, 51, 99, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 41, 42, 56, 104, 45, 46, 60, 108, 68, 96, 69, 73, 97, 70, 74, 82, 98, 71, 75, 83, 99, 73, 74, 76, 104, 82, 84, 112, 83, 85, 89, 113, 89, 90, 92, 120]
def xs_I : List ℕ := [0x1f03e1c11e39c7333366659b3a0f01e1c00e39c7333366659b3a, 0x2125fe022fc1f83c3c7879e3cc0001fe000fc1f83c3c7879e3cc, 0x4248225f0ffe003fc07f81fc0f0000000f0ffe003fc07f81fc0f, 0xf41e448ff248493fff8001fff0f01e000ff000003fff8001fff0, 0xffe088044492927ffffffe0000ffe000000000003ffffffe0000, 0x8891112fffffffd555aaaea9500000000fffffffc00000000000, 0xfffffff8892524aaaa555156affffffff0000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x3
  | 3 => 0x20
  | 4 => 0xc4
  | 5 => 0x2d7
  | 6 => 0x654
  | 7 => 0x416
  | 8 => 0x44
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xcc9e03939c788dc607182330
  | 3 => 0xef1a4589e4d39909e3b3def3dd6ae69edabe4ffcd87303e5cdfefc29b9e4eb82b721d58ea6cf5a9393b1879f88b1555081fb11d679d0e5b378a674df75fa560672662e4f64cabeaa633a29565ab328d3507f92874dbe07673bf3e0b92a7145512901f7a928b144e8278c3c4723efa79719d0c05912b6d0a80ab86b50000f02b7
  | 4 => 0xff59531efb1fb508faa11c17f8f5e559f6219188f5704f13f47a23cef3184a9ff289c954f0fb61cff00df101e88a0f4ee6849709e4c496a0e3a47414e1508970df6d6c09dddbf25cdd2ee32ed8eaf93dd79540cbd5e41211d476208dd38c1268d2a1cd6ed275ed49d123124ed0397008cf12a5edce796f9fcd1e4b71cb4549a2ca1f1e3dc78781d9c6c4c3bdc5fea283c5bad7f7c4bd70fec4b9a9dfc3b7e749c35147bdc3444e9cc2c151f1c10419aec101b54bc009dc5fbf98eb10bebd9d74be2247e7bd45dfe2bd38691abd0a962cba4f516dba3953e1b9e159c1b61a65e4b4f04242b31b9dbab0923ffdafc7b466aec9cfa4abfb8e42abe1bf44abda360baa62db19a7a0b0eea75cbdbfa749187da375d3e8a30afdeba2bdad25a25f3feaa213d311a1998c67a1177c3da092f89d9e29093d9c170e729b36cc2d9a4718fc9a16c37a990304ca98a0bf559682e03b95c88bb99573ab589512803594ae581792b77f509265face917a6eea8fc7f8dd8f70f8698cd46d658c0de35e8a0d6deb8701363984abc7158193203b816a4fa58142e000811b58987fdf4bf97e35599a7aaaf36879e0dd3f7966a0a8760226e57593aeb5757c96f9736ac58473409bc57268c11272662e4f7198650e712741c06dfd31116b6be6b4691fd0de6879dd20670bf7ee659599f2651a29a0651833df615ae91d610a7c045f7a2e275eaf30395e8b8ea65e6011345cdc303f594e335459129cc656a88ba450f258bb501e6c984fc4d95c4efd61de4e33d9464d79b0d04bf97f244b97bb704a3086d446449f3d456c5469420203a841f8ab773d05b9d43cc1bba83979b25b38bbdd40383b0a80363926b33483ca02345e65192cf661942bd23de72a12e6b12a123d7e29aebcd9297132292953871e26219f8024b4619022fdb0d3229d90b4215a24102132ffaa2101f4562033ea411d2cef781d02eca01c3ede681b31b8ef1b2da5b61b1800c5190e2bf818cbf2d515f82cd714f5174c134484b7133516e312f3a61f124c09aa115574520f230d470d8420e50d22cfcc0cb969f50b5e3d440b5b642a0b584e1909367356066a4aa600c76a6a0040e45f
  | 5 => 0xffe945d7ff2e5e83fe961b2efe59b856fe1cfb05fe0bfd2ffd7a7307fd245fd7fc80ad9efc70b65bfc457136fc2f2db7fc0214adfba2d38df9ea502bf990d231f953bdcff90ea6c6f8e6084ff8c3fca7f89f2d64f8941bc5f88537fff852c9daf82a4fc2f82269a0f807f2dbf7fa22d0f7828a1ef62a04caf60681aef5b59ec4f598fb53f51cc404f44f6749f44e6aa4f447a75df432d920f4206b05f3fc03fdf3b9d571f30b05a3f2dd89b6f2bf8b78f2a0dfcff1dbb930f1cfb453f1c1a9dbf1671ca6f0f6a4e1f050be84f02b983fefdec8ffefaf82a6ef332bd6eecb056eedfb4277ecf52ebfec47581bec0ab6deebf889c1ebeaaa19ebe03929ebc88184ebadf32ceb7dd488eb4b3c60eb3e3208eac8aff8ea9a157ee9eb07e4e949cb33e8c9cf80e8c6e2fae8b824b0e7c0d62ee6f6c005e577b948e524ee12e50e2703e4fc306de4a86155e4a8335be44634fae43a697de384cdbee30ae1e6e304b75ae2cfe663e2b18206e28b81c5e245fd48e2036f7ae1acf514e1a29cc5e0ea3129e0c7b348e0bbd606e091195fe04a6373e007c20cdfe09658df5394d1deb40e8ede718029de4cb43edd98f4c1dd183b99dcc3e088dc227835dbfb6e35dad684d3da4bf4b9da0160ccd9844ec4d957bb64d93cd327d8c11f3ad8c08ffdd829f1f0d7e33abcd7bf4600d6456d76d614d45bd54a48c4d546b8ffd45a1bafd44eee7dd44c6402d402c604d3ff1f8bd3fb8d22d3d6e5dfd320cc95d2840ae4d20aee6cd1250406d0e8a719d09d1a4fd093591bd0397008cfcd415dcf9ac11fcf8525b3cf837b17cf395ce0ce796f9fce013aa1cddb8f2fccdf521dcccbacdbccad0150cc25d603cc03d982cb8016d3cb4b11dacaaa0fadca7c8c47c9a8070bc997729dc985054cc91f738dc8ad843bc7ebe3bac7d76187c7ca66f5c71bd08dc664161ac5fea283c54e8bcbc53a6e15c527527dc50467e1c4dae082c42bf09ec3ab320fc3444e9cc11b9db9c0f08522c0cd9a86c0019718bfc9ad5abf98eb10bf5a3da6beddbdbdbe398f7bbdceb077bd859cb8bd45dfe2bd38eb05bcdabc22bcb484f5bcaaf2f5bc071a84bc057499bbbe3d3dbbb7ff2abb4b2017baf63fb6bac601d6baaf71f8baa918b1b987d0d8b950a9b0b90bb3b8b8ef718fb8c06f59b86e1092b847b166b8143461b7f61522b73df0cbb71d9f09b6fd0348b6b5176db6b46dd4b66a49edb643ece7b628d7a3b4cc9a29b4a2f038b34c4b9cb319fcefb24d1455b234e345b19077bcb105e7d7b0ee6efcb0ba26c2b074a473b03ea9f2b02ac83ab0128afcaf4a6409af28ed46af157e41aef29ea2aec59a74ae42f2d4ae26bb03ae1646faadba508cad24a8a5ad0ce8c4ad059a0bacb443c0ac95fb74abea2d97abd2451cabb053f0ab6ff100aaae260ea9d930b3a93bc874a8ceccb0a808d5b7a7c8c1fca7bbe1d2a79cff0da78fe20fa69decf6a68f9521a5905ddaa523701ba504fb19a4ef7668a4cacb44a49d610ba3b1242ba2d23d7ea2a53caca297eb84a2628285a1d07908a0e7dfc4a0e219dea06946d3a0503249a048e390a0132ccf9ffe7d499fd944f99fbc86ca9f4183c69f3ece989f068be29e966db79e62ca449e25157c9d93f7989d42da1d9d304a919d19d0d09cf394299ca040f59c7f11f99c0a2b789be9bc449ba085009aa8819799893a4e9918e65b98bcc6ce983e792397e3d8d19762ca81972379f8971af96c9691fe2a968f745d964b82c095b1d03795909626954ef2b09513c28d94d309aa93ce267893ac8f5293a839a59372f8d9930a908b923c53a592333a6a9206d88b9128f17390ee7b1290d8400c90be3d32908623a2905e3dcb9036ddae8fe4b4338face9038eb51f2b8e9340a88e523a0a8e0f84608dfc6d0f8d964ead8d373d6a8b9d6a518b78530c8b761ba88b6e66818b5783ac8b2637db8ad80f8d8a2215d38a0d783989c983bc894f18608906b77b88f584c587a104058772bc6a873c256d87231b4b8718b42c871789a487116ffd8702364c86dd7d7b86cae8d2868e6c6b866b651a864e449886326ffa8623039685bdc81a85b841a6854e756c8526aea5851a710f84fcc285841b8991838999c58309fd5481e480bd81d9805981d68a2d81d3aa8c81ce29b48106b23680f7a21480efe14a80e3a3b4806164ab802ac6287fb6daab7f5bcf1f7ed1184e7e8e663b7e5dea5d7e5493fe7dd9ef667dd5d0817d8ab6f97d1872707ca031227c88455f7c39d72c7c2b20027b321c817a9a9eef7a9a4af379fb74ed7972178e79664d1b7904f4c478e62f597894e56c7893ff037878c0e07869f82a784a59ab783e180578273f3f7778bca776eb3d0a7651b9a475a100f6756baa4774596e077408ebd373c9b9a872f95da472883a5671a6db6e702343286fe748f96ea617746ceac4cd6cccdf4a6c80effc6c471d906b8302b36ae70bce6ad7f1086abfcc306a682bb16a55b0ad69a4caae68f1d2c76871a5ab6842770b681318e0677e019b67620f21674c355866fd67ff66fc518b66ae339f669c44156507c61164c0f85364afb4d463e70b0763d166c0632a927e614426a760d67727602c9d13601028cf5faed0785f9f87b45f0fd21f5f08603f5e3789fb5e0feef45e0ad4125de3f16f5d3e22c05d0444305c62fdda5c5cdd645c2372d35c1d35475c1c37095bf6cbf65bc969615bb07d025b5d51fd5adbd7c959a9a28e59945112588a3c085809843a571bcecc56facaee561557ee55ec7a1755b11c54558350b55564a49254b9a58a54a066885491fa605420735b53a3db9e539653a85354c320529631f85214804851dcd78451895764515911c7512727a750a6cd35509cf07950679967505b2d054fbb96b84f9522034f94d1dc4f391f6c4f363fd04eb5b7544e648dd34d7812f44d5a77ba4d18438f4cf602b44cf0d04d4ce7ae954cc6d07f4c47e6604c37f3784bdb4a9a4a36f5ee48b0e13a4820251247d4512b470dba864620bfa845bc8e2144c1ec4844adf88d446183824449c12543a831494359a40d42792b5841c172c64193a963415821fb412c5d9f408430b53fcca5023e90c0563e4998f23d5d65bc3d2d01623c4b0af73b7ac1353b3bb7da3b00016d39ef33b13979b25b393e1b8438c7191538a3616b37cb7cd137c459cf37350108370508b93704ea7f36c3ed7536be3afb3667aa213614907435e4c29835a70bd4359023993570b99234fe3a92346a000b3403e46c33827dc33306b54332f7896432a6380c324f289c317466953162a37b30fed02830e0d1a230ddf88830b832642fe134172fd598a72fca87ce2fc9c8012f7d33442f6544a52e2be39c2dabb6cb2d95f1582d3a937d2c836d762bf60aa62b6752912b3e198b2b0eaf222ade5a612ad22abf2acf38632a8a35bc2a48799629c9198f29bfeaae2957d9f928d1ab862879f445284a0c29281e0010270196e326f73c8c261db60326155a2624e87b9f2497a8d023f77c3b23efb44b23caaad52327373a22ee3e10221b2121209827842023b07a1ff40b251f9d84d81f7cd3c91f3ee58c1f39542b1e59c6131e06e6a21dcd7f411d68dbff1c102b4b1b4a5dc11b4123b11b1c6c6f1ae158e11a1b236119cf639919c61b87198cf1ce18a5f9ca18a30f68189adf02188cfc461830ebce1805dcc71773276017608fca16ef6c7c16e59f1416e08d0716c623901646987715ca838f15adc47114ea44dc14e2f2df14be073f13ea6ef413ad024012bbdd6112b66ce81225796d1204e3e211962ad91134117010b64d2c10a09c4b106cd54a0fc5df7d0f38338b0ee5197b0ecf48140e94510e0e8da7460e8198d60e6d61b30e63e0f60daf7d070d8420e50d70e7500cfd44150ce6abb60c69cef00b4b1a7b0a8c52650a472b030a23d68c0a0afc92099819c408a0182e081460b6080cd0e1076a86a20618a93405dec3c305c2035d05149fb9050f805a0488619e04775af5041a546e03f996b1033840b0032864fe02e9e9230259d5c4022863000208b464020007e101eaff6501c70aa901b6776c016321e1010c1dc901045ddd00f2c68c00d2393a00c76a6a007c3e96
  | 6 => 0xff753b7eff3c0491ff2c437efeef3bfcfee66376fee53ba5fedb6b9dfeb54e04fe43245bfdf0411ffdee3ac0fdc79480fdbd1283fdac864efda669ccfda5cf29fd431888fd3031b2fd0dd6e3fcc2f5a5fcb6ab5dfc70b65bfc44dc54fc2fc641fbc45025fb9f3136fb9e95b3fb8a255afa72958efa4b3950fa24e22dfa1e5070fa1d2b32fa07db21f9d182dbf96c0655f95b1b66f8ea81ecf8e8d5a9f8a360f3f8932d59f8832b73f87f73b3f807f2dbf7a5023bf7424de6f71186a9f705c9def6f9f3e9f66ef7ecf66b3b77f66952dcf62357bcf6226502f609572ff5f5adbff5ecba31f5af633af57b96e3f5516d3cf5489104f51b5f07f501e09af5014a23f4ddcd75f4d704f8f4d4c929f4c55ad7f4b3b491f448a658f43e824cf42d6c6af3fc03fdf34852c0f3403dabf330ace9f3183c37f2f98928f2e06e46f29a579ef28d026bf2579d77f2416fa4f1f979f4f1e82a94f1cb20a8f1c1a9dbf1c150aef1bece01f1b5ecd6f199887ff154634cf1464cc6f133c40ef11be92df0cae6cff0c79d2cf02b8990f029361eefff20a5efef227cef6d0794ef6623e7ef23b965ef1a06fbef110e00eef3cfceeeeb0a99ee790bf1ee694247ed6baf74ed0f7f6bed0eebc2ece6d356eca1cbf5ec9b48b6ec484131ec2dcb71ebe019eeebd9ca19ebcaa2b7ebc2bd38eb944601eb921d00eb84b8d8eb7f0baaeb7b1539eb4754f2eade7875eac6a5d5eac11ebbeab4b225eab08723eaa9e6dbea86fc3fea61b602ea201ad7ea11ebdce994cf93e93003b6e8eb4ad4e8e74f57e8c6e2fae8aa8210e841560fe7c0d62ee7b7ccd1e7b51352e78ba46be7516b43e6e6b84be69e3217e69d8774e674a7bbe644272ee60959ebe605a961e5a3ffbbe58582dce5765852e54d9470e4d4c90ce4be8da3e4a3b8a4e4a0bd5de48d45fde489964be44c74b5e3e65a41e3dfbc37e3961653e36a2af1e354d710e31e62cae3083116e303955be2bb7f63e27df4cbe26b1f38e266ba19e22f94f2e22d8753e1f211f5e1d936b2e189aee2e17870e5e16db277e16d3260e1683e52e165e231e1236076e1049529e0e91d85e0d33d1ce0c82c24e0bc49cee0b48d67e0adf45de087c048e0803fdbe05d38e2e058bb84e0533510e04a67e0e034b6ffe02a1cdbe0150724e007c20cdfffd3fadfa339f6df97b5efdf8ce1b6df2e4830df06463bdeeec318ded33e0ede89a228de79342fde2e72d9dd8100e4dd73a129dd44d081dd4397bbdd183b99dcfd2bbfdccd1536dcc3ef0cdcb56ddfdc9d72ebdc7e68cfdc3a170bdc377d69dc370232dbecde4bdbe2810bdbcdddefdb902581db6f368bdb5d0d06db0099dcdafce0c7daceedf0dab8b3fadab4a7b4da9dcbbdda8820c8da4e504ad9ebbc32d9e0d0f9d97c2db7d9443352d9203e96d903bb87d8e74940d8cedffad8c65e64d899f8d0d86e62c3d801d728d7f35d85d7ddc2dfd7cfa8b3d7bf4600d7b9ff24d7a5edd0d7688baed7470803d7200561d6c6136cd66c13e7d651536dd63f6e03d5ad5c98d5951f5ad592b285d4e4ecf9d4ab81a4d4a39b0ed455705ed3f6b289d3d57998d36be702d31787ddd2fd1bced2f8f0ccd2f400d7d28f7d22d2882e69d2797d2dd2646796d24dab12d2459012d2364a8ed2188fd2d207cda1d14a506ed1064442d0ffecbbd0a0387dd0987891d08f3240d0526073d04dd447d0407544d03bf460d010594acfd5a5decfa7f60fcf94204ecf881565cf2410cecec91741cebe5cd2ce6a3608ce421efcce402a4cce13adcece0938dacdfc9ec5cdcb6a4dcdbf4325cd876802cd86ce99cd4de94acd1f7b37cd071d67cc530195cc1b9318cc152217cb4c17a9cb3b045fcb210c64cb000cb2ca7c8c47ca6c2cb7ca24fd93ca1a26f6c9c1da90c9b525adc997729dc91095cdc8fa0fb6c8e322adc8cbf8aec8bc2686c8b668c7c87d20a8c8495af5c847c257c81952b8c7f69776c7e34bd8c7a55059c7530d66c7252474c70c755fc6e486ddc6db101dc6d0ba8bc6af8461c69b66abc664161ac64d009ac63bd918c6380deec610486ec5ebdb31c5af6720c59a9c67c58c0164c56542f0c544fe80c5323e77c51aa0b4c4c1b16bc4bfd0a8c4892040c395a9f8c3577726c341278fc33106b6c2d998a6c2c56e7bc2b8094ac2762887c2536883c2517db8c23f281ec22e931cc1a1152ec1280803c11e56e4c1128878c1094e68c08b3ab1c089034dc07470d9c0523fd7c049f988c002b2b0bfe34e18bfd59ef2bf978e50bf8e463ebf315312bf2fa90dbf0c2307bedc52f9becad047be96ce7cbe5b25f0bd666d2fbd4d5861bcf13aa8bcec04b7bcea5d32bce12ff1bcdbbb1dbcdabc22bcc5cd8abcb1f4cdbcadc9cbbc22f218bc050940bbee404abb66e3a2bb346495baf32390ba9402ecb9d51e30b9cdbbd0b9a353a9b98dc4c4b950bad6b91e5767b8c2ef80b88fa682b8734969b871ea63b858c2f3b8535867b84c3f69b828e41bb8138361b8031a2db7e63a9fb7d1c0d7b7b5cec8b7b069b3b74725fbb6d07f73b6b907abb6ac317ab6a84f6db6a59d03b677d325b667183ab65ad46ab5e0d229b594cf92b58afb72b5409cadb52f7d61b511a809b5002932b4f28e37b4ee7129b4788206b46e95a0b46b5188b455d1fdb43b655ab415d506b40d748db3f37fbfb3f216c0b34c4b9cb34a802bb31987dfb2c56eccb2c519f3b29d46a3b2963eaab247aa88b231f9a7b20e19ccb19a6d25b1978a33b1254940b0ad0078b0876d81b07676d7b061bc61b0539738b04ff0bfb03b8534b02b3badafeb3ed8afa5f0c1afa4aa31afa3eb6aaf9b3016af903dcaaf773f90af40da63af28f027af19ba77af157e41aec81fbaaec3f9d8aea5af03ae781923ae5f9cadae3759b3adeace1bade30610addb68c6ad8f87e6ad75d53aad42fb7ead333db2acf550c8acd84f43ac9c91c7ac8c7c53ac88ccb2ac860bf4ac84caaaac3e949aac306fd2ac1100c9ac0f1ea4abfa7594abedf978abd5f6e7abc62957abb053f0aba597f4ab8a2e14ab76f4c2ab2ef1f8aaee0b9aaabadfabaab3a90caaa94303aa9d056daa9c2c77aa662cd8aa560606aa3531b0aa308f97aa2fc546aa13142ea9fb3fc6a9f63ddaa9a78788a98b6c0aa92603bea908b6b3a8ecb8f3a854aab6a81e089ba7aa0690a7a304eea79f8203a78f6286a76bca82a738480aa6c157e3a6a0ddb6a68f9521a68468b1a665f3afa5d5d680a5b066dea5a1a66fa58c0346a530573ba4f04086a4d1e958a4c46ad7a453acaca419efe6a410fa99a4063542a35864dfa3429dc3a325d82ea2cfd5e5a2bb187ca2b4e74ea29d7b25a295bb39a27accc6a24af250a225ad1ca20d9bf2a1f09951a199b793a132cf82a11d7f60a115776ea0d6eb55a0d150f8a0bbb312a09fc72ea07cc1d2a06946d3a01d334da017d5af9f8e5fe59f5d8b299f1e33a39edf33e09e9b082c9e19d8289dc24d8c9db5ee829d813fb29cc67dbf9cbccc789ca46b1c9ca01dfa9c8d8dcb9c79839e9c5c66309c4c00389c3f0e479c3133299c2156ec9c14ee879be9bc449be108549bab0eda9baac90e9b66e68e9b61260f9b3bbfca9b2843c89b2646849ac7604b9aa866859aa1291e9a353cdd9a1dbf649a16956099e9f30499c6ebae9999503c9998291c999118fe998b80319957f6c199321a9b992bb3c0992b8d569905562998dcba1e98a5b472987bf202980840ec97f4bed797be4cb0979c70699797df0f9781af1d97772f79976082699732fa6f970189c496f1766d96e7cc2196becf9d96b50e8796afeb469694931d966c8bd6965a63959656b976963411f79615b49f95f9b1d495bd3aaf95a5d786957952f99569dd5795375d199533e2d69509323b94d78d1f94bee1c694bdeff894bb6d369498829a9446e656941a34da94181de593d297bd93cff9ac93beab6a939d4c3b939450e89378402693620c7f935b1f34935797f692fc2d1492cf3b1f92ae85ca928082ca927e412c926d592b924f73a892227d65921f35c891fd449c91f6a9c991ec1d7f91d953ed91d8760891d2e19a919c989d917eee3491761de89116b29f9105971190d995a190d3aa5390c15ef390af73579087229d905ef0b09040da539018c52f900612388f8257cc8f8139e38f5d65a58f4c76fe8f2b653a8ef747438e6b8d4d8e523a0a8e1e40298df43a098dd2ee258dc255e88da1a8ad8d72c5c68d4890968cd7143e8cd023cc8cc781d18c3f0dae8c3908238c20a6c68b9b353d8b99f1158b7bc50c8b78ebf28ae20f408adf48c38aae630d8aae3f538a87cf6f8a778c378a7643f48a708c118a4982118a29c7058a0fda5089f8580c89ae68b789775b7c8911c33b88d30ca2889cc60a8875e4c4883927c08836d8cf8801397d87c5de8187c1b1c987a421c8876ac78187690438872675d786c02bf586bbc60c867795b28659441b865446cc85d90cf5859c26c685794dcb851bbf8d84fbeffb84ea925b84b4da4684aa4d9f847c394a84643a678442ef9a842cd226840d23e183efffed8394ccdb838d6870836c9ef083667280830f4d9482f094c282e0665582a76d4b827b8e8a82636f028250d9e0824d336782449c4a81e5923881e12f0e815cbf49814dbfd2814cc512813dd69580ee323f809eaf8f808bda1b802d6d0c7fbee2f37f7317e27f329c3a7f2c21dc7f1fe6207f04fde37ef5713f7eb73b487e944e6c7e8992cf7e860f5a7df1ac927de55ab87dd3398f7dcf1b677dab65787d96a2027d8c18987d8770bc7d74376a7d70189a7d5323d57d3f64f17d15f7b77d07093a7d03d6df7ce0ec437ca1037d7c99b4c47c3efd067c2a162d7bfb43897b9d3a617b7a7b367b5c6d837abea3e47a7580d67a65ed5a7a51ed5e7a36073f7a148ebe7a139c0479fb74ed79f4f79979e20234799abbef796c72fe7952b61779529a8e793adc3079014ffd78f4b97d78f1122978cfe32d78cf213e78730822786f03297869f82a7818c65677d3192877a783ec77a289d0779cf07076d120947684fccb7661f40776276ba97569e469754cec69753b44a6751d21f574b229f674aa3f2174900e97748f4a577487c2b8748777577481201a7457830d73f87c7673872947733926927335d26c733252fa727a047a727364ab726a42f37265bc767238bac47214ec6f71ee00bf716493c170e703ae707371c6705593a3704ec1457029626b70183a5470091fcb6fe748f96f80b2b76efb859f6e72c7cb6e64feab6e5f269e6dc296006da851826da816266d9572e66d6141dc6d4eb79c6cde64766cd6f4d66c904ee46c8e6cb36c87aee26c0bfa936be4bad36bdaefd66b8302b36b64b6726b384a006b28cffe6b16b6876b0901426b05f05f6b05c3446b0298d16aff46046aa30b3e6a308ceb6a2998b769880e9e6974117669577adf692d27ed69137f0368e87d4568dbfb3368ad2dee686ea7c36841e10d6825126467fd3cab67ed88a667d643f4676a091566d1297866b8afde6695c5426683058c6682c56266759c7f665e496d664428fe65fbeb1a64e21e6d63a749c36396db336362413162f77d3d62f5814e62edc4b962b9e18262acfb1a62ab8aca621a945f62082dba61ffd36761cd9f5561c7552361383c7d6136c1d861184cd661159b59610125a760fc20f860be4c3860b85de660783f63606c5ac56056626a603c9a425f71c80f5f70e78a5f5ee6c75f54f43d5f4103bc5f1f4ea35e8cbdce5e7c4f3d5e3c50565e2a518d5e275b615e2169e15e0c5c0c5d9877e55d66e1a85d1175985cf4c92e5cd595f85cb235df5c74cedf5c4bf54e5c3739ff5be0f49c5bdee3055bcfd8875b9724d25b77efc95b5220555b4c2e6f5b33b30b5af409955aeb9e655a80cef05a5d4ae95a52be525a2acc525a2ac09a5a1a36705a034b4c59d8169659cf251d598678ca595ca0ea58a28aa2588cf699585bc384584674ce5833a7245832413e57f59ec557f49c695782edb5575481d95706d72356f62296568dc1c9564a5ebd5645ae96563dc6fc5636c71456147eaa55f904a355b71e4f5599fcfb558c10e8558435f75573cf35551832b45515456c5504d43454f9275254e7533b54dda8fd54d0188b54bac95e54ae8bc85481928d54599257543bf316540b1d9053ef0cd353de71b653a99a35533a20d3532e4b29531a0e3452e127fb52ac2521523355fe520d4d5c5207c5cb51f6ba0c51bc259b519a6fd851789f045162446d515911c75155438d511d214050aa3f3b509d2f49509a1802508bbd5b5079f4c1505e28b6505b2d055051ccc1501a1094500cca1a4ffac0444fde97f84f4baded4f3b00d54ed90b8a4ed8ffd14e9e46254e96f76c4e793c254e7557c64e6533074e45a1214e2758d54e094b1d4dfd54de4dcca0874dc4aec44d5d031a4d3bd33e4d332a134ce4dd214cd9fa574c5e35134c54f0004bc37f094bb221164b9a08464b97ee844b95bef04b7d861e4b69b9834b62b93d4b59801c4aee54d14aeb9ad74ace49fc4acd25d54aca74584ab7735b4a71bf154a2dd4d64a11d9d04a0fbecc4a0f2d1f49f1734149ec29d449a9a06a499a331849741e904952b02649405ec2492635bf48dcb5f148d9098748cf5a6d488e8d41486d676848496004482beed447dbe3ca47d3d3e747896d6547223db8471d86b747109d644703a8a546eb614a46e24b8a468c8cff465a04e14618c7f745f5192345f28c6145ef6ea645aab9bb45862ca44584b186454aa57c4506f954450363cb44e2054144c55222446a5d21443acb354405b7c743e329e943da23ee43cf06e0439d068c4384541a4361d66943100dc542ff04d34259e8844252a0e7420247b741fe10cf41c68f7841b5fa5541b0224841614d3c41501fc241116fed40f1c95540ea07fa40ccf21f40c9b5a740af126040a32bcf40a04c9f409f00cd4097e9434092a25040429ac84040c3a94037dc3b3fa32b503f9ceb823ed4377e3e86136e3e84f18a3e231b293d85bebe3d7f2cfa3d5276a43d27485b3d1952673d0333073cf6f5713ce324283cd0be443cc4bc5c3c92e84c3c7d6e473c64a86f3c6321653c60fa033c4b0af73c18869a3be45a8b3b8551463b6848a93b171d6c3a9f141a3a67e5bb3a3a799b3970646139623906393d7c0938f553603895f99e3865e3153862d39e385b8c15383e71bf382c9c5c381a3a95380af6b738047e61379768193708046a370508b936b6a5ce36ad9cb0368667ee3638e18a362ce003362330a9360ec6aa35fa73c235c0ae61359d320935902399355f83d9355c3d66352b6bab3517923c34f943da34a750c0349369473467add93451dc7234390e3c3419a53d340cff2c340c428d340730a233c497cb33b22a32336ca000335e7969333211653306b54332699d6d3189aa7b3168c085313e466431362008312b80643101573a30afc7ca30a03a493083123730249e09301c3d902fd598a72fc5aa8b2fa103022f8d90f02ee757712eaf78872ea5ac2f2e9049f42e80f0f22e610e6f2dba2d2b2d41231e2d1936132cffef552cf47aed2ce8e10d2cc33b9c2ca5828b2c9f12212c2803422bf0f81d2beb2e522bc6219c2b9b3d922b9a8a0d2b8cc0422b77eacc2b6752912b5478cc2b20e3442afbdb832a9734172a9214b82a4094592a0358ec29df101929daecdb2951c48129441423293f88f7290419cb28e42a8028aaf95c2898914f287dc8a028797d6b2868bcdd2866b37a285a6f4d28227ea628080a7827e4150627b460f727af48ca277a458c2766a04a275f0f7e275e8f9e272dabe6271eba8726c10ce726b80c0626abce70268eb2272686f23b26339f822621968326141ae12612ec312609c6fe25ff14c725fed2f42553e22124bec02124a5c911247b93af247a588b244f36a624261519241cbeba23b2191e23ad47ab23ab990a2386af14237c19b7235f87152355257a22da36f622d9c2552248c537220c6ea921f34abe21d6dbe521b8d30321b59e742184a910217276b42125726920ddcc5f20a3ef2120969e6a20963f1320855765207443f8206275af1fc39fa91f2e77d71ecd1f801eca5a891ec9d4951ec20fae1e9879df1e90d9f31e5c29bf1e5ba0c01e4143cd1e34087b1e07cc621da4fe031d96d11f1d8a873e1d83ddde1ceea50e1cd21ef61cb724c31cadbb251ca21c471c7bc94e1c52d5c91bd5475f1bcd924a1bac992d1b8916111b7c1bf71b6defa51b305c2f1b2aed5a1b275e8b1b27141d1ad735631ac380f11a8b42531a64a0c91a3bdcbb19d1168f19c24dd8197dd2961962ca16194e3cd41944afd7193c69d4192d6a22190de00c190d4f8118c52d711858f9fb184ac2ac184697aa1838f90d182f432a176f062a17608fca175e4d931710fb3616ef6c7c16cfeea116cd2b3716a06808164378ea161c68c31618bdb815e6138615c4189c159a4934159133251567d410150e07b714fc477b14cce1371468bbee141c4e0513cff7a41360b07c1314bea9130e1cab12e7bda2127308821264c16112351ee3121b8c79120f484c1205593311be09991197f6b71190df0e1178a65a10c6ae3010a25cf11081e15e106986dc101ca9e10f6daccf0f6cf56a0f678d980f144c450ee5197b0ee2125c0e61c3130e5e3cab0e3ab9130e1a7ee80df029410ddb439c0dcac7860d4fb81b0d1460140d0903980cfd44150cf180750ce0572b0cccc7110cba1ef20ca5c41e0c6e7ec20c646ed10c2b6b2b0bf1a8bc0bee7d600bd5ff870ba1f2250b7204840b4c71290b12be960ad9a8420acfd2930ac94dcb0a707e5b0a1b847e0a177d3d0a03030c09ece83209bed51c098b64b107e7eb2507ddfb6c07b1b537078603dd076b24ca075f8056073b3729072e8131072a9d460722fbf306ee11c606c69be406994aca0681c685066cc58c064a47ab063e6a6905f0721d05cdd4e505ccf7d605b61ad705a8ab2d05550e9204c432f704bb2b240437c2e003c283810391d7230363ce31035268170326095c02e3816302c8edb5029a0080026e87370241599c0239ab950228630001d691ba01cfdfde01c70aa901c1c3cd017ccbac0178a7be017026280138e0650113ec7400f6be3400e4508b00b1f86b000a8afe
  | 7 => 0xffb5df60ffb05844ff1e0b19ff008addfeeea016feabee03fe91c53dfe864fe5fdf35849fdd46cd0fd6af02cfd60573dfcc2f5a5fc71dbdafc34aafdfc28c48afc0367a9fb7f4906fb369f02fac7809dfab826b7fa366ce1fa3092dcf9d4af0df9927eb2f92ca41ff8a63a04f7f2ff1ff7782fbaf71d6e44f6ea2f3bf69154def67a9b71f676a360f66ef7ecf626536df62357bcf614ad27f5d4f4d1f5a99eeef5014a23f4ac02a7f43d827df4027925f38bcd38f34f06e1f3403dabf316e56cf285e218f21d1ab7f1fb75d3f1e24597f16f8f1ef13ebd63f0ed229af0b98d1df040caf0f020c8d3efff20a5efef68b2ef310a46ef1a06fbeefd2637eeee6076ee790bf1ee707801ee562a62ee524f79edef926fede04ce4ed084c95ed00e3c4ece1e6d9ecde0f09ec61e6d3ebd83188eba08a7beb84b8d8eb74d217eb4a1a30eb12d033eb010438eafb16a4ea8d7cd9ea6b5017ea426506e99f2e84e9653143e78b8fe0e6aa9c61e6a2ecc8e6951cd6e662d4f0e626b4d9e602408fe4b5cfa6e45e7834e44d64a5e3eb45e0e3c7b2afe34757b1e2e17d1ee2ce2af6e25b1303e21d18b6e1e8b8dee1e13871e1ad1f4ae1662d52e120c20de0a5b30de070b5bce0626532e04ab3a1e00fc1bde001009cdfc09963df2304badf06463bde79342fde60902cde285bdaddddb7bdddab7879dd5f92d0dd50481bdcfd2bbfdcf68a88dccd1536dc8085a2dc0b5baddbb18c93db9c9260db360cd9db24681ddb061f38daf39662da2756fad9e1cff4d9c6521ad98102e6d9203e96d91af7bad901f6c6d8d9de32d8cedffad8af7a08d8adabf2d872cbadd8657259d8270c02d7d1373dd7b24c03d7a5edd0d781f692d69e940bd577ff3ad507ee1ad4af8228d41888c6d3fe3820d2ba2410d2b3b9c0d289b9f7d20b894fd1ed846cd1ad9aecd18c9e66d127d62cd1064442d0930fc4cfb13690cf7dd424cf4dbf5fceddd39fced60bd8ce90f766ce8b4b11ce421efcce24de39cd876802cd7c8baecd1e9d63cd0e5815cd05365dccf463daccbadc68cc1b9318cbd1f1b5cb8056e7cb0e97a4ca7831a9ca1ba621ca07ce8dc9757262c87e9ca5c8526a43c8138e6cc7e34bd8c7732dafc72b424ec6c1bf9ac660a15fc6597fb3c5ebdb31c59a6a0dc580d4eac562e8ffc544fe80c4cb8055c4ba608ec461c83ec451c214c41d1462c3d6e078c3bc9626c37e7682c34e88e1c344e1eac33106b6c2b6cfc5c2a391c7c274e7a4c21e0b7bc1e9fbe3c1c96c8fc1c7be7ac1c1a2a5c146be7cc0da677fc0aad826c0536d0ac0308d6bbfbafc25bfa38ffcbf9bd010bf5435c3bf2798e1be52333ebe3cb3b3be018b4ebd863ddfbd24128ebd07173fbcdbbb1dbcb58ecdbcb1f4cdbcadc9cbbc7aee0fbc6892bfbc395d7cbc37a2e5bc21fec2bbf4fb82bbb6a655bb83c1bdbb6273ebbb593fa2bb3f944cbb028db9ba44f147ba408456ba2503bcba1b8509ba0cbb79b8c4fb44b87b84fab871ea63b75b0a66b74aac91b71fbf24b6926d99b66f82fdb631a22db5530f56b5381a74b4d7b9c4b4671a92b452a85cb4216c34b34c4b9cb309a7fab2e3a17bb2cc3cc0b2cb24f4b2c56eccb2867f8eb27ea23eb247aa88b231f9a7b2022aafb185573db17065c5b1508382b0c7064eb07676d7b05bf815b030f76baf926eaeaf86ffd3af6b003caf4b2a5baf40da63af157e41aece2af2ae446175ade51ec4adc93e93ad87237dad7fdabcad334f81ad0d1057ad0361e0acb4daa2ac914678ac6fa8dfac267712ac1271f7ac097c74ab8bc442ab7e458eab680a8aaaecc02baabea02faa90fb80aa7974aeaa1c3b81a9fab597a9e6cec5a922d128a86793f1a827f77ba7e929d6a771dd98a75f3241a750dde6a74f96e8a73850dfa6cf5970a6c06af3a6bf51c4a6a0ddb6a68f9521a6786314a6725567a66ecc69a66ad337a63749c8a632e1eea5c53293a5a66746a4b766b8a478059da4708711a45a4b11a3ec4681a3a90795a3853d3fa367ef16a3429dc3a2b4e74ea29d7b25a295bb39a23d4131a2174252a20d9bf2a19be85aa183f94ba10681e5a0db1647a0d547e6a09ae1b2a04b137ca01dfdb79feb6d449fe67b2c9fcfdced9f9231099f6828cd9f53483e9f41be6f9f3a5bd89f0bd6ba9efee5d29ed43d769e847cec9e7a0bd69e0116909dc24d8c9d80841d9d7376779d4200ea9c9b12059c095f1b9c08b3669b9e1af69b39f4379aec78c79aac514f9aa6e3909a9fb6539a7bdf4d9a2cd37f9a1695609a10d11499f6b56299e3445799b79d2f99693982995c9235992b8d5698fb3aa398b4e75898923214988ff14e9880005b9862825a98526f0398158b8b97cd846c97ccc927979d802f9797df0f977e1792975931a5975802359725053794d9b02194b378f4945d25aa9453eb6193df39c2935e3d329354c93692d9652992d7aa279264a52a922dd01391e81b3391d2e19a91b83ecd90ee242390be241390bc22bc90a6a331906d04918ff02c048fba47418f8019518f02a1438eeccfdc8e8ecd1e8e7830b78e5eeb008e2b838f8dc47e248c98474f8c8e51748c30da928c10c4b18b63c0738b0f66c38aae66598a72bbd18a708c118a4982118a28845a8a2247af891d01cc887815ac882ee4d587d88e4887bcfed487761444876ac781873a058b8737effc87355d1c8717fadd867eb5568668cb218659441b864feb0486486a9785e7138185c31994853d6bc385322781851bbf8d85112d7b84eda4eb84e0f4ad847c394a842327da839bbca18394ccdb836c762e8345ecc68303b04782e0665582d8e30f82b566d18253814f824d33678244ca4d823e84368229ef28820e4490818e65a280d2bdad8099c65e80158d5f7f40bc7b7f154bf57f0c7ea47f0779c07eaf498a7e8e89207e76f04d7e6801d07e4bb8bf7e23b9ba7d8770bc7d8229e07c9c550a7c8e3e287c1f9c7a7c197e297bf675fc7b8839bc7b5c6d837b0ea5467a9e8cbc7a9518e87a51ed5e79d400b879b37a26797881c2796f2040794e208e79048c6578ef0cda78cea1d0789cd16c7894133a783ff16d782eb97f77ed1fd177d31928779d149f777ac70c776d1260774d565f770209ac76a754a976478c97760e51b97536b4f074b229f6744ab33d73d75d3e72df9778727a047a71f940fd71ee00bf71e3bdd471d46a5c71ad7eb1717932ea71598f587143048570fc7f9870d0600c706b060e705c7e357005687d6feacb2f6fabf0686f9a963b6f4efa976f0407356ec23a726eb462526e734e996e210e196e13df416da851826d5668456d5432ac6d10111f6c58998e6c028d326bd329006ba45afc6b2d6dac6b28cffe6b0298d16abc5e816ab79d4b6aa30b3e6a8796ac6a292b9367dc7ce26769305967388eb366d2b42066c7152866b8afde6695c54266512e09664c4a056649294065eddda665da482865c82cb0656507ee654f74db6538c62764c90ac0647496bb6463f6d864520ab1640fa1d06396db336347c0986339b80f62fd744662da70f062b9656462a3e5d96297ad2561de182561cd9f5561ab9982616c90c160e53b15608b65876067eb40605c2da85fc46c935fbcf6e85f6007415ee4cd645e9b177e5e3c50565e33f7035de6a8085dc47eb05d9877e55d6133f85d4b47f55cf3c2df5cdcab4f5bda4c555b8615165b0841df5afa272c5a427dc659d8745859cda78159c5089e59ba417c59a3f50958b36fb758b35258584779bd58261cd957f45a1157d5e71857783ce65768dc7456e3f4ac56c3baa356bbb842568b1a505683eb9855f0e88f55d09470559ed1ee557409be5508802654dda8fd54bac95e5471bef3546c764a54580c66541b92a953f8552053de71b653b1d76b535c0a77533110805304c82a5302a4a452b63c23527c091c526598b0520983cb51f6ba0c51ce50b251bc259b516dc2b050e0dfcb50d1f14e50d137b14fd6505c4fc328b74f6fb2444f2933254f0f7ed14ef4041a4e9e46254e96f76c4e9192e94e898bf84e5b26514e2758d54e19bd804e1096594db5e8964d66a9644d2ab2e04cc4034b4ca664d74c9a745a4c84371b4c743d2d4c5862064ba80d5d4b8c9d274b3751044aeb9ad74acd25d54a9a14144a872e554a7c0a4d4a73c5d24a614a0549e6cb9249beacd449b4fa6a48c9a56b4849600448437857472526c7471d60a746f3819846ab9e1246a806c746a44c1746659626461a373e460a2ea245ef546e45e248614584b1864544da4a452514f84506f95444fdff2244ba75ce4444a40c443e59da4381f6b24361d6694354aa03431de60c42c66db342b1cb70428ae76f426848b641ec5eb241a93310412eb695407091414059c9c13f8413bf3f53aaed3f3276e53f28e2bd3ee025903ed4377e3eb632453e84f18a3e7a4afd3e48e8503df3e0e23ddfc8c63dd06ba83da324853d5672d23ce324283cc87ac23cb9a1293c7be8e73c40bec93c34b6923c08a5e63b871d2a3b45b4ee3b171d6c3ae5b1303a0e631e396e317d39294974391a5af738f860af38d56b2638c457d0388119cc38466be83812cb3a37c56f5837be451937a1c47a379f4ba6378b0f3536d1f5a136bd35fc368c64413687d1ba36541c80364f4d5935d3dce9357a9dd3355f83d9355c71d734cd774c34a6d1843467add9341f5b9833c497cb3369d369335e796932699d6d32416cd731b1c59331a8968d319c8ada3179d06a317111be313e466431248683311c58ed30f498e230de538530bbb90830a03a4930485007303012c930249e093021d5ff301170182fdcf4b82fa1473e2f9971f52f6f7c902f4675132f1ac2cb2ee226692ed9edf72eacd0912e6816cb2dcd2cdf2db6f9ac2d6bdd2d2c86c3832c70a6242c3fc06e2c3e3a6a2bc9c9732ba137b12b6451822b5069432b0ed75c2b0374b02a9533662a3b6b182a2f13bd2951c4812915598d290419cb28ffa95a28ed747128bea2f328b135e328a89dba286b0b44284b8213280d3c4327b460f7276abf9426c2e4f226b80c0626abce7026a151d72643217a25f597c825d4922725766620255cdd6325202ba1250e404124ad57f2246f90c8235592f322de227322cf33f622aa0b5322403fda21f34abe21cffcaf217b7eff215a25f4208ef5c42086cea0206275af2061ac06201fd8141ffff6601fc39fa91fa71fbb1f7b2dbf1f603be91f2ea1bb1f033e4e1ea3a77f1e6d164f1e612f661e5c29bf1e4f9da41e3b32de1e13b21b1e0208161cffe3941cf11dd31c7ee5591bec3ae91b6f4e941ac517901ab69e7519d1168f19a347d8199b63ec19624bd819158d901801609e179eeecc1767eea01735448f16fb41ca16c8e12916ae7f56163b9c8215e0651015cf5804158e4d3d151874821511e6fa14c3b05b14beefdc13f0441713db41c9130ac4761299dd26126967b91250c237120f484c11ee033d1155dc89114a150e10e43a7b107bc598105dd060102ee3570ffb1daa0ff7fa790fca70d00fa4477b0e82496c0e5e3cab0dff97240db83cb10db311170da3a63e0d68954a0d20f1e30d1460140d0e38ce0c201bd70c0120fe0b77a0260b6bd2320b26941e0b1fcdb20ad1a2350a9f13940a88a9830a49ac750a41385e0a4122060a3f9da009c768b6097762530939b24109130c9208f653bf08cc1d6008b72663089c2fbf086841bd08515f28081d72cc07ddeeed079044370743762b0740fc71071fbe190717136d06b2c98d06abf438069f63a60688ece7061ea126058c59720588ff090539877c0537f8dc0447187f03c4f5df035897b9030da32102d11ebe02cf4faa028d7e59027fc02202476d9502114447015df73900d8a3df00993c14008f041a007f752a00503497004e55fd000ab52b
  | 8 => 0xf71d6e44f43d827df21d1ab7eeee6076eb12d033e9653143e3eb45e0e34757b1e2e17d1ee25b1303db24681ddaf39662d8cedffacd7c8baecbd1f1b5c9757262c2b6cfc5c0536d0abc6892bfbb6273ebb07676d7ad334f81ad0361e0ab7e458ea4b766b89a7bdf4d9a10d114977e179292d7aa278e7830b7891d01cc882ee4d587355d1c864feb0482e066557e8e89207c8e3e287c197e29796f204071e3bdd46b28cffe66512e0962b9656462a3e5d9605c2da859ba417c54dda8fd4a9a1414426848b641a93310407091413f53aaed3dd06ba83cb9a12938c457d038466be837c56f58364f4d593369d3692ed9edf72c3fc06e2ba137b125f597c822de227322cf33f62086cea0163b9c8214c3b05b
  | 9 => 0x54dda8fd
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x632100001d310000011301
  | 3 => 0x6c31200004531000000324000002231200000024200000224100002531000001132000000e30300001f32300006d340000052b12000052b0200002b34100002531200000f31000000830200001c34000000833200001223100004534100005424100004f320000027341000089310000025342000065321000080310000016341000074310000007302000027310
  | 4 => 0x8f3210000b9341000028a3200001e3140000d035200006b30100017533000004d22000008231000019a3210000e9321000001b430000c12230000212430000413410000f62120000a03310000aa310000031332000098320000244b1000008134100006c32100020b34000019d35300005234000025035200000b220000146241000016321000028b0200011821500002874100010333100001635200009031200000163200012834100005834100003c33100007b20200000f32100003a3120001e33100001da35000021223400004733000005c20200022eb0200000221000012c30200006a2100000403140000153300000fe3300000273400000493030000fe34300025b24100007f33400016731300019b35000001033000011a35000021aa210000de3410000cc32300007124100021531000005d31400000d2230000c933200001a32100002b3100000423300000163200000d53010002be3010001003520002212400002b93100000163010001cd212000028a4200002f3410001263130000a9a420000cc31000001a33100002e3230001763140001802350001313410000a9a0100001634100017f35000021ab010002003300001003420001492240001713210001a63300002267210000703310001e13400001df3410000a9b210001613510000a9a410001df31200006f3410001f535100012e3520002443100000a33130000d03300000b32310001263510000843510001513200000dc3400001ab2030001363040000bf3400000c23400002447100001612400000ab35000009c31200019230200020930100017e33100012e3420000573130001e23100000bd2210000a9b320000902230000d534100003d35100006434100017d3310000a9b310001a63320000ef3100002883120000ba31300019320100015830200004232000009722300024a72000011a34200009c35100006a32000009935100017f2230000f93310000d525300011c24100001734000021a73000016621200006c35200007f3200000c424200012d30200000222000003d3410001143210000d33410000f33310000aa31400012c34200009c34100002b3120000163310000ef3510000ad2400001583120000a72500000b524000013831200003c35100003a3520000b534300002800000020a2200000c933000003633200008c25200016521200010d3140000f03320000010000000b2352
  | 5 => 0x18734100043034000028331300013523400041f32100003e3400005a73040002e733200019c3400000ca240000174341000209351000058a3100000733200023620200037734000014934200020d31400016972000042c3200001063500003e12120000b02600002c93430000e32520000af2410000753020001326410001ee3510000a22520000a12230001a832100015336000013536100009c2040002d93210005283400000023410001ff7400000a221000008f2400005693600002b5360000114310000132b020000352210001bf36100013f3200002aa3320001213040000cc341000628b020000613600000c834100030023000007922000029333200027b3420001063620002fe3520004553420003f4b2000045e3400003472260005e33610000d93300000c831300031e34000020936100005d24000000db4300018534100022923200001f3120000542410000a630100015c33000023b3510003f473200016c3510001e022100007e3610006383020000043040002863310002c931200000831300007534100022c34000025020200015e3410004ba33000002f2130001b13100001bf3150000242410000232410000222400004c820500001f2400001d530100042f304000574b4000026f32100005e31200026e32300063b20100019a2210001fa33000001132000049a3400003af25000011032000006130500046134000015330500054c34000008236100031b32500019031300033a31400000631200035031200005d2510001ffb320001bc214000029320000506b400001213140002dda5300036e20400008473000009e34000006e30300060224000053a33000015e3610005b13240005813600002d433200012520100000c3400003363020000703300005713400000bb34000060b2410000003400000443600000ef3130000ee3130000a73410003b52130002c932500005874000020f33200029fa310000393100003763610000333100004163400000b330400015a2500004ed24000019e33200016d34200000d6320001643300002b33310001533040001bb3210000f22310001953320004c82150003f534000037831400016933100041c2040000d42320001793320000b2314000097324000081330000141332000169b010001623230004be3600003f4b300000583200004cd30300020032300034722100031c33100059b24100007e32500006e3400005f422500007a3340000773140000093400000e93020000f92040001c53210002082140002b3b420005bd2520002192160000ac2300001473320000bb30300039d3310001113210002023040000643240005fd6200003f4b5300056a25100029930300013634000005a3320002b373100001221000003934100031b36200003335100004433400003c30200014673100031431400023e34100029f720000058b21000506a5000035f340000084a5100000621200046636000005620100033a3150000cd3430002fe3620000e93420002072030005352510005342510005c26200001103430000587200002eca4000009e3100000753030001033320002b3a5100051b26100042c3400001363300000a634100062f33000029fa510000c13400000053140000033010002c93620002b134200006133000029fb3000009335100031a35200027d35200003b3010001f731400003831400010a71300009a3420005c33400001e52500000142210002fb3500002fa33000043b74000052d3400000bb32100038d22400053134000034d3420004133400005133300001303400003dcb200000943320003a03150002b731500045a3030004d32310002003030002e13500003472200000102320000933210000b33230001ee3310005cb2500003cf36000004b341000058a4100005e34200042d304000132b420001ffa1500015f31000022a3030004a92200002a53500003b136000005334000043522100015f3320000093500003a336100043bb420006173400001f6b0300009a3310002c1341000146a5300004cb430003a02050003893620002a63500003ac3140002a33400000d131000032e22000020035300047b2510000663030001b724000007e33200002c3430002923310000b6250000071332000365360000125a53000000332000146b100002fe32300008471400027d3420001363410001523140003352340003f4b500000752210003663310002693310000093600000072010002b3b32000114332000084a310002a534000020c3210002c32120000402030001383210002b3b430000587520000563320002503130000083230001b63410003a02040005813240002623500001bf3320005bf32000047f33000014731400025535000031431200029fb420001697300001ffa1200019a36100001932000015e35100023c3400000112120001ffa4200015f3140003323310001f6a430001a136000023b34100008471200017f35100036530200046922300044d3210001e523100018931300022c3300003f32520001433150000f131300008930200000d7500001f7315000151b0300000532100007e31500017e34000004b3010001467210004c13400002b3b410005a13150003b324000048825000048534100043bb030000817200002d3360000397240000084a52000081a520001a13040003a822100023e22100013636000038c24100005874200000aa030002ab3400000003020004ab2500002143200000703400005693500002e6340000298362000488231000020251000628a500002913610001ffa1400052932000019a35100013531400036d610000196341000034341000151a430000cd20200022834000017f3410001e02600003a43400000a43040001753400000cd31300000d74000015231500011e36100041f340000276331000377321000143331000169b4100027d36000021c2200002b3a520003202310001303300003c72400000b93510000847200000593400001563410002503610003df3320001af33000008173000006f240000435204000058b5100013534000014331400049b3400000a132100026e2210000a83400001467300003c72030002fb3200001103210003dc72000021a32100007d342000277312000169b4300025c3410001a135000013635000000e3210000f920300019a3320004c625000006e3430000f13140000153500002202320003052630000ab21400056930300018f3410001813400001bf2350000d13400001ea3610000d83140002c12400001883300002f93200002b3a020000e2332000146b430001d736200016e3410002dc30300026e203000169a51000125b430001b33630004c420400029424100032e3410001a836100000ab130001fa35000019c36200025f304000445314000251361000628b420001ad3210003e33400001063300000033210000003420000933410000532320003ab32400026525100004ca5300025f25200029f3300001633610003943240003d4304000071320000169701000132a4100005531400015b33100006e3130003ae22000031b320000246241000058b2000015236100002d21300027d31200023f2500002c73410002362120004c422100013200000011f22100003435100026c3200005653410003773030001282500001503320002a536000004d330000159360000056312000034361000029324000125a010002a2341000136321000084b420000ff21400003332000025934100020125000010a00000011336100002d33000025f35000000d7300001697310001103620000263200001f024000010832100001d3310000db2130001013620001e324100029f7300000153130001bc21000001031200011033100002d2230003143240001e52300002223410002d33020000602300000d83610000d13610001ff7500000c63630001143410003002210000c33610000693210004b1a520001f53410001172100000bb3600000b83600001ee330000058b520000a73610001842510000613040000a032100000621400009b36100023d3410001d93400000613210002c43240006033400001542400001c73400001c023000000c21000008100000008833000016b2420000383010001ca2030000622120005693400001af3600001bc2320000f92210001ffb0300000db0200015824200044b30400027032100005932100050a32100011035200014d2230000762200000323150002fa32000007532300001422400013d25100000835100000db500001e22500000382240000722210001332510000583520002f621200004c00000035f3200000503630002633600004d623200015825300013a3400001222400000d835100035e3510000182340005793400001467200000423230005182300000062240001062510001052500002483420000bb3500004a63030001853310002bb2130000fb2400002d8341000125b5200000d0000000db2020000a93210000a735100000a00000048d3510003ba3400000e62410000e52410001a923200043534100000d350000042331
  | 6 => 0x1302050000fb204000046340000002370000119a4100003ab410002aea6400003aa410001ffb430001aa2040002a434000011035000009ba5100017c3140001053400002e7b120000d6b020002bf50200016bb410000bf2020002bfe200000872400000273400002bd3400000393620000fb20500004720300027ba6200014eb040000c23700000ba20300035aa530002a13050000bb22500003832100005b3500000d86400000762300000273030001ca3400002fb20500003c2030000702500002fd7200003c23600003bf20400011820300024c3500000ef36000007f30100002d3250002bf4050000c43020002002050001c03500000cb21200006b23000025f22700022d6210001f934300025ea0300040d2040000d035100004830200036735000003ab4200021820500011d3610002e6e1400038b2120001dd370000397b32000087251000397b5300006e2200001373600000f03250001432070002b036000009bb130000f5a310000c53040001813030000ee2120000932320001f025000034f33000010933000029d2040002e6f430001b932100003535000005e2600000902210002e6f020000bb3700003bd34000034d3600000a3206000138323000092340000149b03000345a400001323320000383230000333700001c1b4300010931200012c3300003ed73000020e3620002e6f1500041330400005023000035e3500001e83040002722070002bfe5100003b3400002042320001273320002bfe4200030d30400015b720000022202000160303000077370000123321000321a530000133300000282120002ff32100030730500012131300005e24300002a2030000123040002b03050000bf2120000fea1000013d21200019a2120001193130001c436000020ba030003ed3300001e7a0100033e35000003926000011234300008764000035b204000038250000048352000081b210000633600002fb2060000342500000dd36100016572100014db0300008534100002d24000016bb51000059321000363b510002bff530001e63050001e63120000f5b410001963320000f5b31000321a6100018da600001003240001373050000ff31400029173000014e7500000063030002d1212000003231000234a6400017831300003422400034d3500000f83320003211010001103600001ae33000019422100019173100009321500029c2040002f8a530000ea36000022da630001cba12000321a5100009b71300014b21300004f3500000c535200006e3400000902040002bf102000229a2400016b3410002942120002d8315000119a600003a12030001573020000253010002a73510000f23140001bd20500011e2100000fa22400008037000029d2060000dcb020000882210002e6a4200000a2200000512020002d02040002bf5000002ef3040000c020500006f3500002722500000e433500005e2210002fde500000863150000e43250000ad3610002fdf300000013040000032500002bfe340000ef3050002c92700003873400000002500002b23320000c83040002bff4200003c221000041b1300000d302000291b410002bf5040000032210002e64040003083600002ea3500002bfe140001423510002fd104000165b4300009b35100009b61400008b3400002a53210000ee2030001b6b120003217140000687400002e65010001b12320000c53140000c43240002ea3600001f62120000bc32400015634300014030500002022300007db410001f1a6500018c35000028d32100029b3050003d734000005e22500000326200024f2030001832040003fa2040002c72500002d8332000149b3200003a6200002e6e400000ae3210002782040002aca430002aba420000ea3040002fd40200034fb300000f5b2100004435000004a3420000f51010002fa3600000a731200005b36000004720400014232100003937200018d75000003f20200022db510002aa303000291a4100000c3500002bf5050001ef2030000062100002742130002703050002da2050002fe2040002e120500011d30100012e33200034f7300002fb2070002bf1040000f5b510002fdb210002c9205000085351000349a400001432060001b12170002fdb420002f8b6100009bb1400001b21200029d20700020f30200040430300003c2060003133320002213140001a82270002fa37000004a3020003c022000010e34200034d30400034b2040001823400002a43500003013300000ef3040001c1a250000f53310003edb300001bea640002d831400002f20300008231300020136000006e35000003022100011d33200005d30200039b30500016b623000324304000397b4100035734000029e3400003e93210000db37000005230100027a340000108b430001aa20300007636200004831200008f22100000437000010d3210000e0351000397a410003993700002fd4040001d031400011b3410002e6f54000296270000395b030000db3600002e6f4000005b3400001563120002c42040000f92030001873500001a6a6300021eb030000593500002fd1030003112120001772050000633150001513400002e6e540000f03310000463300002493120000d3b1000027b34000013f2320002333210001942200000f2304000265305000097b0300011523200005a3240003c13030002e6105000191a6300032b3120000ff33200029b3040000dcb320002f320300022e3210002d23140002fe21400009e3200002a8b52000316204000244a420002fd10100025b30400026734000023531200008030400004f31300032432100012e36100004a31200012c31200007e2040002acb0300018db0300027030400014db010000d3b4300004931400031eb030001243320003c8b300000443140000512030001d9204000291b3200015135000006023200021120300025a34000025934000000b340000039325000291b5300008d2030002e610300022d22000029620300024630300002f20200002c2040002133150001b231200013e30100005a20200025033000029c20500009020500016122000008320400002035000000221000014122700016ba640001c022500013f2170000f621200017030400003f22400002c324000041b140003762040000b8304000165a2500006930100000d2210000a131200009b3010000163500000dc7400002a73320000283240002243040003d7350000201304000013360000135204000103321000059370000020313000203a4000001f3130002283320000cc74000024a3600002d920300014e71000001c32400020ba010000712500000193130000ad3320003bf2030000173120003dc340000098a6100039e30200009bb430002c42140000672320001903600000143210002fdf500002fd100000098b310000123140000a83200002e6e03000409a400002193050002fdf4000014da64000099205000291b310002a92030000d3710000209221000098b410002fdf2100027c2050001563260000f036200017221200005a2120002e6e020000443040002e6f50000291b6100029734000008a3210000f530100013aa630002862160002a6214000370350000086332000291a510002133320000673410002b937000017b330000193304000098b510002cd3310002037410000fe71300002b30100005a204000068a42000119b5000002922100006021000023f221000159b5100003d35000002f2120000c1301000291610000320221000108a20000122a620000a92030002fdf52000230204000245b5400011fa620001e3a230002fda51000087a610000681010000c83060001bc232000006304000068a610000163040000c830500001131200001330500013c24000036176000006634000020922500029237000001d2050002bfe3000030d3050001f6330000068b3100004a3300001893020000cc61300026f22300028e37000004b32100004835000022db530003993600000bf203000068b610002aea5000014122400028c37000013f2140002cc203000106a250000152100000ce30500016831500011a3400003977400001823600002883700002fd50000021331400022e3300001c2a420001a82210001db34000005b3700000d8b4100027d3700001a93150001292200002fb2040000093300001c1a030002e650000019d741000068b5100011d31400027437000018233000007d7030002fd5010000f5a6300020220300009b1010002457130001352050002fdf3200014db040000112320002fa3400000763210000c133200034e3500001373300002bfe100002722600002b73410002582130002fdf5400014b34300004d3210002d92040001d83500003a634000020bb610000b73210001d9203000159b030000fa2210002ea37000002827000003a1010000063210002683400002a92500001e3a60000048330000266370000034221000041b4300003aa610003873500002653700003923500003887130001c430400029161200008a36000029a3040003913300002b03040003a036000003ab010003bd3500000863710001053210000f920700005332000018d7400002fde30000361b04000139a0200003ab3100003630400006332100040830500010732100002434300003ab610001be3300001f1b150000ac26000009e32100022f3160002543700003cb2030002f92400000cca640002182070001fd3050001573430000c6a2400016721200018da4200014eb030002b936000034d3700003b6320000291a620002ec24000024f2040001a93320001be74000003ab5100001c30300019c101000278206000068a210001b23300001823500001af3500002463700003c23040003b53400002a53060001612430000153310001a83500002ca2600000dd3140002013500000853010001bf22100004433100007c2050000a673000023e3600001b420300027e34000023a37000004176100030d36000006730100039d3500000a6a6300026fa610000063230000df2030002cd24000039d360000053232000108a160000ccb0300009321000019db5100001c31300035b2050001e83050000c23060000273100000fb20600012c3130002c0b12000098a640000fc204000097a2400002d3210001563720001a82200001412260002c32500002c22600001beb540000f9250000189330000219370000159a430003bd37000014d7500000c837000039930500020a3400002b52500001397210000093310001a931400020c20300018433000011a3130003363400000db3400000ad31400019a203000087a6300020b00000018131200004922100017f3300002bff2000020f34000020e3300000e43430001b5b6400014ea5300014da530001f2214000149a42000081a6100014b32000004ea4000007da2100020737000011037000015974100008a3050000b835000015832100040e20500009b3130000633050001a6b530002aa3120002bfe5000008631600019e2040001e83700003b83050002d335100027b720000139a630001c821300009bb610000212320000f534100019db530001f10000001663400000532170001423400001497400001bd2070000c4312000168314000068a630002e420300007525000028525100002930100028325000015733000016b74100023ba610000f13130001563500001073400000cc7200001ba34000016222100002c2600002792300000fa22000035e3240000876100001cc22100014b3300002782050000fc221000119a430001ab3400001df3700000f5a510003617500002962600000dd2210002253400002fd7300002af2030001d7370000108a1300028621300018823000021337100009422100004ea6300019631400011d3150001432050001beb30000108a5300019da61000163212000106a130000a67400000212170001953300002bf61000027c20600017e2300000063100003993040002a926000016bb540003873600000df20600037ca600001b42130000703120000f03720002d92500002722040000d674000023020500036e33000032b30400014320400003aa6300027334000015021300003f21200003334000011b33000028f34000001e2040000cc7100000823210001b50000001e7b410000a4b410001163300002ada6000020c20400019da4000014db2400035e30400012720200002732100039fb32000068b520001de2040001152140001302040000bb3050004133700000532140002bff3000010e3010000d6a4200017d3120000ab342000139b150004083600000803600002362410002c232100027c2040002f5a600000d3a530001b5a14000408304000087a510000e23300003cf3030003ed7400000cca1300014123000006873000038737000008b32100004d3040000c3a530000dd31500009e3400000e62010000333210000d8742000245b620001a22320000593600001e7b420002acb6000011fb21000163315000085332000122b520002c33420003b533000011fb5200039d37000004eb2100036b3130000f573100014d71300029174000006f32100032c2210001423600001053300000e034100024e23200003630500019db410001e830600007e2050000752030000e23040000b7340000098a010001e630400019165000015232100016223100006e3210000a4a320000673510001cd2040000212140000c232100020b7140000ac25000012e314000291b0200009ba530001a234000020221300017120300003d34000000d3140000c23040001dd350000108a150003d9340000001310000106b65000061350000097a530002b830400002e3400002853210000ad3150002313510000863010000f235000022e3600000feb530001a93610000593610001f326300019335000012434100011e3210000ed2210000a530400007da40000361b430000f5b5300010822000015f37300018237000013e2340002bc20500007320500011a31200014eb6000009b75100009b31400019d7310001282040001583720000b4221000226b6000011971300030aa6000013722500012d20300007220200014d0000004133600001543130000273050001873400001132210002bff400001ffb210000003120000393200000852300002e6f0300007da01000383304000173360000068b010001463730001ec203000363a030002e12040001583310001c93500002adb410004123600002182040001a6b420001e7b500000323010000923300000153300003b83600001272120002d02300000443210001033500000b324300022d6200003b83040001033300000d4b5300007734000020b7130001c93400000bb30400013737300039d34000016a21400009034300005321600027535100010122100005d3120001933030000672300000ccb5400007634300015f2040003dc3500001152240000c6b140001396240000293510002cd2200002143400001f23120002bf1000000883530004133050002a920400006d10000012a3610000783010002c92030003d22050002e6e100000b42300000ce3040001563200002acb01000388a0300003ab2100011e37300010b2120000492200003ac3200001423500001bb26300018e33000023c37000000820500016d3300001b922300018db020002b8305000068a310000fea2000002e3300000512120000d8b62000068a5100006f34100002d34300006e31300003932100012c34000014723000017920400022f22100039e7020001f1a030000133210000df3150001cd2210000ee20200010d3730000222120001093720000673210000ee234000105372000098b54000097b1400000a32100002121600006432000010332300016bb020000ea2140001b3340000041a5300019d24000007e20300021eb6000020c2500000ba25000003aa210003273430000063700000363700000f92600001932530000593410002013030000d8a4000020e3250000c67030001e7a60000087b230002363400000e02050000a6a120003f1b0300009ba61000041751000041314000158362000081b5100020a3500001e43400001f020300020220400007db610000d02340001de20500004d3530000cc2130000dc0000000e33610000e23720001bd20400004b343000074b5300003aa3100009f22400005e23100006636000009bb0100003aa5100024c34000003335000004f2100002fde400000bb2340000d40000000393430000d83620000532100002fde2000019423000000e2020000a0312000033360000068b320001bf26000008a3030003102200000a0302000068b5300019d34100039820300008631400024331400009b7140003bd3600001cc2040002c0b130000a72320003923400000063050002c92600000842120002c120400008d3360000293410001db37000002735300023a3430000773600003673400001582500002862060000cd3230001e23030003c730600000d31500020334100011fa300001dd3600002942030000392410002c0b320001532500000ad3710000843320000e236000002021000018320500004eb3100001f3010001f02040002243140002993050002bff500001fd30400022331200021820600004eb2300007520400001933000014525000009b000000234b300000492300002cb2600001fc20400029d2050000db35000013d20500019d640000098000000012210000145224000038243000119b21000087a400001a93710003d020400009a37200003f2030000cd3300000ac2210002bd3500000feb420001ad3300000c923000039eb020003f1a430003c237000007a21200008f3730000de3040001ba33000021922400003ab530001103400002c92040000f5b420000d67300000be3050000033010000f6203000397730000139a050000d8a310003692400001292400002073240000cd32100000e21200003d33000016a2320001fc20500008100000007d0000002bfe520001d035100005934000005221500011c250000229b3000008c2050000173020003073030000ef3210000c4304000282b4300015331200005731500034e3400002bf5030000733130001ee3210000ef3700002a6204000159b1300004834200039236000007221200003aa010000876510001e43500001dd34000019172100000d2040000c230500022db6100027220300010e250000041b6100006c3720001692600000932140000112100001963150001423700002e12060000573500000fb2030001e5312000078332000336350000149b0200009522100026021200007322100031ea640000803500002bd3300003c23050000fe2200000bd2210002e7b1300022d221000089260000370304000063373000029332000401304000066350000119b6200025eb4300005f3720000417140002f4b030002fdf200000773500001622030002bff14000044224000067221000081b030002ad6230003e03040002e03120002e61000001db36000011e3300001bd20600004e0000002bf40300006637000002831500029620500011a3500002e6e500000213250002712320001f23040001bf31400029733000020a3600002143500002bfe400000d824000029620400010e35200004100000000034200022da410000063600000f920400015f20500003630600003a0000000252130000413610000f57410002313410002423130000232210000fa2300003b23050002ea3400001196250000ba2040000cd2410002fa350000068b41000068a4100038620400037b3140001542210001563250001db3500000162140000ea2620000222050002c72600000bd2400000333720000132250001b570600027c20700027820700020220500002637000000e234000024370000074a400000e130400000d224000068a620000c3a600000092140002b037000008762000003833100021eb310001993120000ac25100019832400001b3700001573520002433040003d5b2300029a3120000212150000ccb620003923300001023030003f920400009f25000020a37000009d221000245a0300018135000012e31500020e3130002bfa520000fe62000003c2050001593410000c5221000361b0300015835200000d3710000633300000c6a5000006f3400000dcb030001c43050000f5620
  | 7 => 0x1d10100001be4200002fe40000034605000038704000005714000003b03000037f4000000570400002270300002c60600001db2100003830300001be5000000d60300003ab60000011a60000021e6300002c70300001260300001fa7000001be65000000a20000021504000024a5100002461300001be12000038b50000021f62000015f6300001b100000017104000003b2100000b70300003e32100003675000003630400002aa2500001cb32000029a71000033203000004b40000015f45000012703000037e40000035a40000021612000028a7400001eb20000015f3000003175000000571300001b102000024a61000025b04000021f1500002a704000021e20000014313000016103000029a3000001bb32000019603000009a4000003a330000027a2500002140400003ab70000040703000006b7000002360300002db3000002a72100001a60300003b100000005a5000003eb3000004320300004360700003cb6000001510300000a603000029b30000024a70000021e4200001ab43000012b70000015e30000011a50000019b43000017101000018b32000022b21000024a6000003cb70000025a75000000a40000017b21000015e64000024a71000015e32000015e20000023a74000015e5000001b505000022a7500002ff0200000bb7000000160300003f710000014b71000004a30000014a6000004160400000473000001610100001bf6300000e605000019321000021a63000004a50000031b6000001fa5000000c312000036a60000002100000037a3000001ea40000003304000022704000002a5100001ea60000000a7000002ea5100001510000002da51000015e42000020a74000036b70000011b3000002150300002f74000002fe0300001bf41000013100000009302000012606000039a3000000e621000011b4000001fa7400003360500001ea14000004340000025b0300001b40500003ab4000001da6300003670400002a70700002260500002140600001be5300001970500002762100003360400001b402000035a2000001a613000006321000014a40000002b60000037f20000040b40000021e30000038b6000002ca40000014b13000038350000033a6000001ba60000015e62000000b50000014a5000003ab30000027603000037f60000036370000015504000005703000037e5000002272100002860300000b603000009b70000021e61000010a52000021e53000005203000037e30000002a60000027717000023702000013b43000002313000010101000021f12000023a70000002303000029b4000003d703000010a7100001270600000c60300001410000002710000001bf5200001be52000010b0100002a321000015f35000001704000007104000006a4000001aa7500002410100000ea2100000fb3100000d604000021f6400000eb31000001602000021f40000021f30000034604000024621000003b7000000eb41000019a75000018a7400003ab5000000560400002ca7000002572100002fb6000000db31000022321000025304000021103000009a5000000172500000cb1200003c703000017a6300000bb43000003b60000006b1000000370400003e75000001b40600002db5000000ab4300001360600000db7100001fa6000003bb6000000d62100003a340000009b02000005a70000021e45000002b21000027a21000021f53000016a62000021505000035a30000003721000021e15000031b5000003723000001d10300001ab70000002a70000008b1300003636000000710100003bb4000004034000004320400000c70600001e740000000b20000023a6000001be64000015a62000024a21000007b21000006b21000011a4000002cb5000001eb6000002532100002f36000000f62100000cb4000001370400001bf43000022b70000010a30000015f40000035b40000015e40000025a72000020a02000023b7000002150000002576000000c602000008b30000015502000034603000031740000003b0400001fa5300001a71600001ea5200002ab60000005b4300001bf6500001eb3000002a10000000310000001da4100000d703000021f5000001eb40000036b50000004b13000003b43000008b40000003321000021320000038b04000000a60000023b6000000e606000028a03000014a72000001606000004740000002b20000002b13000012a70000010b40000022b05000011b6000002a605000010b42000025303000021730000034204000024221000022a7200002c70600003b33000003e730000025b6000001a60600003ba4000000ba2100004360500000da50000026a6000004260500001ca4200000a70700001a70600001be5100000e604000028606000001a2100001a10000002510000002db21000005b7200001b400000013a2100003763000001b501000034100000012a7300001be41000011a2400003710000001a605000025704000010a7300002c702000025b70000037e60000015e63000001b1300000a207000015e5200001710300002d72100001be0300000fa7200000a70400001ba42000005a03000000b3200000a70300001be4000002e605000036b0300000ea24000004a4000002f50000001aa03000019605000040350000009b40000005a2100000370500000370300001b40400000a60600000da7400001aa1300000ca7300000ba7100001610200001bf13000015f6400001b50600003eb5000000aa2500000336000003eb40000002b03000043604000019a13000018a52000035a50000023a0400001b101000022705000009a7300002761400002c602000015102000017a4100000cb70000043a03000027a05000008a50000001a70000023a5000000da70000005606000005621000008a7200003135000001e340000013604000042a70000015e45000010b62000015f5200001e214000016a31000033a70000040303000006a73000041a5000001550500002ea7000003750000000fa7000001a203000015e35000036703000031b0300000e70500003d707000025624000021b2000002670500001710500003170300000a20300002a76000000fa6000004320500002460400000b604000012702000015a30000038b0300001f60400003d70500000e204000024a5000001aa7100001da03000041a70000005a7100001bf6000003bb3000000db6000001a714000006a50000025770000022b60000035b50000000100000004a74000003a2500001610500003e100000036350000002a4000001ab65000009b60000002a2400000750000003a73000000aa0700002fb02000037f6300002360400000170300000330500002ff50000034607000028b7000001510500003eb60000019b65000018b04000035b60000014a43000004b30000035b30000037f45000031a5100002536000004010000001eb5000001f603000042606000012b50000017b5300001f660000010b4100001960600003e34000000e60700000e603000037e3100002230500002c60300000e221000005601000001a74000005b7000002fe60000039103000003603000001100000004100000013a53000000a74000016b52000040b60000012a41000010a5000001aa70000037103000036b0400002d100000011a5100001bf4000001a703000005221000010a41000008a40000008b70000008b50000004b2100000fa41000027605000013621000015b5200000a20600000ea5100001bf0300001a21300000a70500000ea04000037e64000011a71000037e32000010a3100000da51000002321000027221000015f43000010a6100000ca4200000aa0300000710300000ba5300003310000000fa2100001610400000fa6100002cb40000025b0500000aa63000006b5000002820300003870300000fa50000023704000033a03000015e43000003b10000019703000029b50000031313000007730000009a42000014b6200000f603000031b4000001510400000376000000da21000001b61000037e4200004110000000432100001f10000000db50000000a50000023204000012a5000000b10000003e721000008a4300000a715000033603000012b40000027606000007a4100003d70600000a10000003e623000015101000006a41000013b7100001360700003c704000005100000012b6300000570600000fa40000031b70000001706000000a10000011b7400000ca70000010b3200000c703000001604000010b6300001bf02000028100000001201000021740000043a04000014b6000003875000000fb62000005a23000003370000038b70000011b7000001a72300000eb74000028a2100002ff1400001910000000b62100004360300000d22100002db4000002fb03000036b43000004a53000003a6300000710600002ff56000035b3200000a60500002da4000000db24000035a7000002720500001f26000000cb63000002a5300003bb7000001322100000ca5000000bb6100002ff42000034b1300002570500000a706000021e5000000ab1500001eb7000000aa06000040740000040b7000000f70300003d100000000320000025370000009b3000002fe43000019b21000005b50000016a0100000c702000006b30000009b6300000e70300000f221000003b0500000cb50000010a6000000b60500002f104000033b43000004b50000006b4000003c100000008b2100003a74000001460300000c202000002721000008b6200000833000002fe42000036770000032b32000001a53000010a4000003134000000ca40000028604000000a1200001aa04000007b63000013000000006b63000012000000004a60000011000000031b1300002fe15000009702000012a4000000d704000036a5100000a31500001be0200002a36000003661300002a70300002fe62000000b3000000f000000002b4000001970400002831300000472100000e000000035b70000005b61000036100000006b6000002ca50000033b72000021720000019a70000004b41000042604000004b24000003b1500002fe5000001ab7200000d00000002a70500000910000001fa5100000b000000007105000023602000029100000006721000002b7400002f102000036a61000027604000021f6000000a00000002e60400002ff6000000b22100002560500004210000004260300002fb3200002db6000000122100000160100002d32100000a205000011b61000004b6000004075000003cb5000002e606000037e2000001a204000010b51000007102000010a51000003a7000000d10000000330300002ff03000014a7000002530500002760700003b73000000e70600000fb5100004160600002cb32000028a7000001a626000031100000008000000019604000005603000008b60000005626000001b41000001b64000002713000007000000006100000002703000006000000036760000037f50000000b6400001260200000db6100001b50000004160300002822100002f400000008321000019b7000000ca0200000da6000000b60600002bb32000024603000037f3000003d70400002f76000002f50500002210000003e35000000a20400000e70400001bf50000005000000043a0500001ea3000002e100000021f6100002ff1300002610300000a727000001b70000004000000003000000000b60000021f4500001f313000003770000040b03000029b70000001705000002000000038304000002a5000003eb21000023b50000036303000004b7000000ba70000011b5000002f10000000873000002260300002ab4300003810000003130300002ff46000036b60000035b20000029b43000021e40000021e1200003970100002f405000028b13000013605000025b21000010240000021f2000002560300001360300000021200002fe53000021100000021400000034a0400002f402000027b43000010a70000001000000003605000002b50000021e60000000b4000001ea7000000000000002610100002410000000aa0500002ab2100001fb71000026b21000001621000004330000021e6400003bb50000021e1300003ba4100000b71400003aa5100003a100000002a7100000b70600001a60400001d104000029b6000002f750000019706000005b5200000f10000004310000001bf6400000e10000003e330000025b43000024b43000043606000003a60000035a60000023b3200002fe0200000072000001110000001bf5100000bb7200001ea20000022b4300001fb5000002570300000810000003e740000002b70000021e4300002ea7400001972100002da7400001bf4200003eb7000000aa04000028621000008721000023703000000b70000028a5000002ca7100002cb70000000a30000006a3000002e603000014a4100000a60700000260300001be4300000a604000010640000000b10000001a71000040b5000002ff4000001ea50000010100000020b3200000160500002db7000001b10400001be6000003460600000b62600001fb1300002ba0400000c60600001eb32
  | 8 => 0xf63000000f45000000f30000000e31000000103000000e30000000e64000000e32000000e20000000e50000000100000000e42000000b10000000e62000000504000000f61000000f35000000404000000e41000000400000000a62000000f40000000e40000000502000000406000000e63000000e52000000f31000000f64000000102000000e45000000f52000000505000000e35000000a30000000403000000f51000000506000000105000000402000000b52000000f43000000e43000000405000000104000000101000000000000000f21000000f62000000500000000e60000000f10000000f20000000f60000000f50000000501000000f42000000f65000000401000000e21000000106000000e10000000f32000000e51000000e65000000e61000000f41000000503
  | _ => 0
def Z_I (s : ℕ) := bar 104 (Sgen 104 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 3 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 3 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 32 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 32 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 46 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 196 0 = true := (@span_join (Z_I 4) 150 0 46 h_4_0 h_4_150)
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
theorem h_5_600 : span (Z_I 5) 127 600 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 727 0 = true := (@span_join (Z_I 5) 600 0 127 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600)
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
theorem h_6_1500 : span (Z_I 6) 120 1500 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1620 0 = true := (@span_join (Z_I 6) 1500 0 120 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500)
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
theorem h_7_900 : span (Z_I 7) 146 900 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1046 0 = true := (@span_join (Z_I 7) 900 0 146 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920625346677026754709021523968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 104 9 (fun x : Fin 7 → Bool => (340282366920625346677026754709021523968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (41 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920625346677026754709021523968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [15, 10]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920625346677026754709021523968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_105627__k10

theorem PEqualNP.Outside.V_meta_105627__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920625346677026754709021523968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920625346677026754709021523968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_105627__k10.upper, PEqualNP.Outside.V_meta_105627__k10.lower⟩
