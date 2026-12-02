import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_129177__k10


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

def rows_I : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 0, 2, 3, 6, 8, 9, 12, 34, 40, 43, 58, 1, 2, 3, 7, 8, 9, 13, 35, 41, 43, 47, 59, 2, 4, 6, 7, 8, 12, 13, 22, 28, 38, 44, 47, 62, 3, 5, 6, 7, 9, 12, 13, 39, 43, 45, 47, 63, 0, 1, 2, 4, 8, 20, 22, 28, 32, 49, 52, 0, 1, 3, 5, 9, 20, 33, 49, 51, 53, 57, 0, 2, 3, 6, 20, 22, 34, 51, 54, 58, 1, 2, 3, 7, 22, 35, 49, 51, 55, 59, 1, 4, 5, 7, 13, 20, 22, 28, 37, 49, 52, 53, 55, 61, 3, 5, 6, 7, 20, 22, 39, 51, 53, 54, 55, 63, 0, 8, 9, 12, 20, 28, 40, 57, 58, 60, 1, 8, 9, 13, 28, 41, 49, 57, 59, 61, 2, 8, 22, 28, 58, 59, 62, 3, 9, 43, 51, 57, 58, 59, 63, 5, 9, 12, 13, 20, 28, 45, 53, 57, 60, 61, 63, 6, 12, 20, 22, 28, 54, 58, 60, 62, 63, 7, 13, 22, 28, 47, 55, 59, 61, 62, 63, 2, 8, 32, 34, 35, 38, 40, 41, 43, 44, 47, 58, 59, 62, 6, 12, 34, 36, 38, 39, 40, 43, 44, 45, 47, 54, 58, 60, 62, 63, 0, 20, 32, 33, 34, 36, 40, 49, 51, 52, 53, 54, 57, 58, 60, 2, 22, 32, 34, 35, 38, 49, 51, 52, 54, 55, 58, 59, 62, 8, 28, 32, 40, 41, 44, 49, 52, 57, 58, 59, 60, 61, 62]
def xs_I : List ℕ := [0x55414d02b110d40ac85e7006e5efa0fb484dcbec77ed213ef202fdb4247f6a240000000000000000007fe007ffff80ffc00fffffffff003ff800fff0007ff800, 0x9803ebb5221b96be9ceebb4c0076f540100eed4123befb882044d8dd46f4768e0003fff0001ffffffffffff8007fff00000fff0003ffffc00000ffffffffffff, 0xe28a7229c45de7731077fdff7ec04c86238f7ef7f9184e1144e8eeeff722404800000000001fffe0007fffffff800000000ffffffc0000000000ffffff800000, 0xfcef800e081ef85fe17b5e97b77b7aefbee80082420080208090f70eb87b8770fffc0000001ffffffffffffffffffffffff00000000000000000ffffffffffff, 0xff0bfc2ff05f001c007d9fe7d87c7cf43b0fb0fb83d0ec3d06e08008c0400400ffffffffffe00000007fffffffffffffffffffffffffffffffff000000000000, 0xfff3ffcfff9fff9ffe7e1f07e07e70f83c0fc0fc03e0f03e0700f80f007c0780ffffffffffffffffff8000000000000000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x9
  | 5 => 0x30a
  | 6 => 0x78f
  | 7 => 0x410
  | 8 => 0x36
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xfc55f033f5c3602dd24cf684986197bb4b6043f145747494203979961413ab74068fbae7
  | 5 => 0xff95d54eff7830e8ff4a3dd0ff3a8917fe8fe0cffe41d920fdbfe4a2fc8fa0d2fbb3f95efb89845efb020240f9fb0315f9aaa061f8d43f87f8c689bef8c5450df8b9dd73f8800714f8333746f830ac9af7a111ebf771d55ff76eac84f6ce385ff6a99d8ef6188be8f602a411f5f2669ff5cd0e0af5af093bf5a51f48f56ef2d4f56d5290f55301c7f54c34e6f5347403f4bef9c4f4b78c34f498a7f1f438f328f35f8d74f330787bf32f8bf8f2ed5136f2d2625df18b51e3f119c8f0f10de2eaf0dbdeb0f0bcc368f0a64112efecf2a7efd8de6defcbd47eefbf0d1deed5992ceec5a7eaeeb95f9aeeb3618bee78857dee1bf8dbed7dfab6ed39bed4ed0bcd42ecbdbb52eca46d53ec9c7145ec6884a4ea8b9032ea73cf4fe905e8ace8b4432ae8698ed3e7e37672e7ba0127e7b3a918e6f7b5b0e65465bde63a7de4e600596de5f77a2ae5ed3be3e5ddf599e5d281c4e526f8e9e51cdcdce4e1a908e4cf0ea0e492a0bae3f8bae6e3822e3ae3636965e2818952e1088935e0e3b371e0b7e356df917457ded64865de85cce6de838b87ddffea22ddac4e35dd43cd08dd3f3cb7dca68fa6dc68dd2cdc59301fdc51b04ddbfa93bcdbfa5d53dbd9a3efdbd498f9db451196db1d50e5da87ff64da0fa088da0d5f29d950a649d8abaa05d7c0e49ed7b6ab92d78b5d22d703acd2d6782782d65bdbc5d62e26e7d560da91d5086bd6d4e2bb13d47fe908d473083dd388cb10d33f456ed33d0899d2eba981d2be84e2d201fb24d1bff306d18fd40dd187e7fed184b3fdd178043dd118ff3bd0508fefd00a00c8cfe25993cf79aa4bcf691b02cf4efbd4cf4cba75cf2fee07ce9f7924ce7b2e50ce6965b3ce1468f2ce036acdcd310ec1cd25e419ccc38c41cca1be26cc7679e0cbfc512bcb6f6fe1cb1af676caaee8e2ca786771ca47c722ca219874c9bf4454c9aa7829c922825ec917f460c8b50520c87c63e5c836bfefc7e394f8c7d14db4c75eca86c7415670c70f5f39c6a9336dc5fc7a85c5a5f1bac52739bcc48b50cec40a9bb0c37d3c88c353c43ec2b94640c233db16c1dc374bc1c9ebbdc1b241a8bfee442ebfb7c2bdbf7b062cbe7e249abe1799c1bdf472febd93dbf0bd56d068bcd3093ebba940b1baa1d287ba669508ba4c41c7b9b6e9d5b8ec6ff7b8d813bfb84afdbbb7f8a18cb7a39a68b7579acfb7208c47b70e0b35b5f1409fb5f13a83b5cffbd3b576dcbeb4f6c4aeb43fc1e6b3ebb826b36ab257b29ccb64b24b5d67b23c59edb0ac054db050ebc0afeb5ebeaf8613cbaf76261aaf24f46aaed1ff14ae3345abae32a134ada2b894acdc182bac73a4e2ac358aadabfd7f7babe52e51abac6293ab733288ab6c628bab64bc16ab55d5cbaaad4389aa4b0a68aa391458a9b564fba971b500a92b1372a88470b0a865ebcda848d1a7a8390306a79c9229a77e9c71a7397b0fa70d1838a6ad3b20a682d753a682adc7a66818d2a6166b89a590470ca52aba0aa4c56f17a4bb0643a4b4e714a45aac9da44c6822a3a98f9ba33e4fd2a32665cba2de5caea1f1ec74a1c4d219a134024ea0e7c259a002b9119fec9ed59eb1104c9da547199d5a86969d1f7a189c966a6f9c6736fe9b93def79b6000ea9b2ec0f79acc67089aca25a999fa618f99f44260999a07e999879fec9965100e9924383c9901be0698dfdb38989be9be98895a12988258ae9865c11798420a1297f10aa0977347e4973605e8973147c0964a973396217bf69611cb9695a5131e958411bb9563c85a95559aeb94d7a5b694c7a20394babd49940fdd4a93e57c8093d38e6d937f84ad92f982e492bec1a492a9f579926e09fe9265dbba925c06ce91e0e94491d0267491ca093991580f3890bfce089069f5749038b5ca8ff0dd5e8fa368558eeb070f8edb742b8ed687b68e9f12f88e97dde38e6393888e4270678e09c1778d3065ec8c07fcde8bc35e4f8ac36d078a1701028924d7cc88e2181f88bedff988b4e51e88a623e78861b65e88298e7887cd534987744fad87307ddf8711c99e86563838863df9728626388f86105b1f85d22c998597c67d857d130385749551856cd59185405c2c848e3e978448b39b842ed87a83ec86358395dfb2830d987382fe04aa82a9faea827c8d6281589ea08136c73f812a5a2480fa9cb18058d45f7fab24267f756a337f6be10a7df5ca097dc989357d3dbabc7d38235f7d2a2ec37d17ab067cf9d9547cb42dc67c880f267bfbe6047bd999ab7aedd48c7abc6e4f7aac30dd7a70fd097a53a77a7a08f4fe7989074679880ee7797ee331797a1cfe78f2bd667899fdef781957b277e9563677d5d69977388cf676cfba2574ee1f34749f2ecd73734dde737329d8733234e272d32109726eda2572126a8b71f3891271afd7e471286e11707c6d34703252486ffdc1fb6f46b25e6ef1aeae6edffa4a6ecfea196e9e12c16dd9593b6d865f576d473aa66d0fb1de6ccb687b6c7eec036c5418b16c244f916c122b9e6bfc05036bee07ce6b963f926b66194b6b56d9556b0165146aff23b56ae137e26aa706216a97bfd76922b24d69008cd368bb940968b3f28368b285246843619b67d9bb8767bf862767a7aadc674ee7ea6732f97967004cd666af716a6694f5026661522265fa306265dd606c65d1c5f965c4b16f65ba05166571ad9464e8745e64db4983642ecd256423ad7b63e32c4b63cd353d6385a4ef635d7f8b6348e59063441f4762f3bfb062aeb2f462a4d9006219dd046122a76a5fd71b235fcafee15f2838385f062d7e5de3d4a55daffb7d5d737fe25cdae9e65ca127e45c27756f5be8aad25bd430485ba0ad6e5b76c01d5b6a2bfd5af31cbf5a1aa4cf5984c2f75930a75f590c908958add120585715a3583a084457e4344c575e03ea56cee67056a3d78d568a8983559448ef550a5a2d54fc3c365459a59a542cdc255422e5405395d7ad535767a653232ff15272863951f6a79e512eca5950df68a550b61b6950167a114fc61ecf4fb9da9d4f82439d4e857b354e5c6c4e4e31df484df029b44de29b964d74ee8d4cbe20c44c9d5f364c5f35024c4d78304c0911524bc9e3814b1e11f74a9940c54a7bf4ba4a2b4b54498fc543488f960047820bdb47173baa46f0f5604639d98345f51ea9458dfce9453e86b84517f92245057a1b4470289a4467fd8e43c299ac42e652d3423190a241f23ab641d58b23418cd37c417f18134142b04c413c505c40dd234a4077d8573fdacb6e3ef0950c3e99fa053db4ddb73daff1723dadb49d3d70f4463d5c55853cd31b023c396cf73bd2eb8b3bc5fea13bb03d9f3baff99f3b9f08153b3479f53afe2b0b3afdf8843afb2fee3a80ca173a63798c39bfa7d839bd66793993ba9a3985ee22395626a1395485dc392fd3ed38d57c8e38b790e036ad938b360e4cc035f516a435e1478335accacf35a25328354c712935364627351f94e6350ab5fe3473217f34611f58342ff05833d1fb8133cb2fde3355350932ed0fe932e3b10032ae413e329dd09631b2027430ef7b3530ef54eb30e43dd730e1fc78309790ec3096bdae2fe380072fba60282ed10add2eb6c5fa2e6f2f392e44755e2e18ae132dc470422d029be52c4ce34f2bc6e2762b32d3c82a5ef0322a4a114a2a286ec12a1d95562a15fcc829f3449f297945842974d08128d6987328be144b28bb7c47287dbfd5285af36927767e99269612972684bb862643e3c92642559824de374c24d7410c2494815f2489fbbd2471493924674e5e243cea9b242795d923db23a0234dfd5f228fae48222f35cd2225f63a221450d421c0fcbe214a9566211d4f8321064da920add8a02070efd12054794c200ba4de1ffb1cdb1fb3f99f1f5c0f561eb42bcd1e7eee231e2b690d1e1981ea1dbb88441d5150641d3577261cc00c301c46348e1c33869d1bec3d151b4d7e721b3dcd411b32d49c1b0d8dd01adfd8ff1aa5d23e1a9442db1a1d929819f7461319c6cc3b18eb7ce018e673f3188d58ab18394eeb181aca6a17c9de42176a9270170c1ec11689f0b2166ed78f165e9a1d16065505153a782714e03db014c019cd14a526a613abf6de13a89134139bbf761358dd36134d98c3127cd12211231e3a10ea74a410d30d92107d288d10253e44101112de1000f3100fb252db0f9b660e0f361b1b0f2593180dfbbdad0da5f2520d78aa370c7448460af05a180ae621fc0a8818190a5d4ad90a567a0709a9c94f099543de094bbfb80921bc5009027dd908769bb3081819560815f31d0750458b064a2917061268de06058c86059db77b04b2f0d5046b0d930464ee64040ab3ed036d1948033b18f902d66d1b01fcc90001fa364001b3a39201a1f3c4013ba6db
  | 6 => 0xffaac667ff5edd6bff483f23ff10b3c9ff0f3b90fec56382fec1c594fe41d920fe38d713fe01cca2fdee64e8fdecf91cfdcccaacfdc17ea6fdbf5ac9fdbc2351fdb72137fd90edd2fd6825affd581549fd361fbdfd2394fbfd1bd53bfd0e57f2fd0dd101fd0904b9fcef5bd6fcad8731fca313b2fc8fa0d2fc7942e2fc561648fc3d86b0fc1f52b5fbf7b345fbc7b3bafb9b85dffb89845efb7260edfae8b10dfa7b87e4fa1d31f9f9e87713f9d26e0ff9abf375f9a32448f9943292f957b19df8e5c6e9f8bb0f8df81510a1f807d409f803ad42f7fb6232f7a0d6d6f7772fd8f73cf19ef71ae0b4f7148843f6ff6b7bf6cf5c66f6b056c6f5c3dcf2f55e9cb0f539ac4ef521c018f501b53cf4ecba66f4e0b950f4c6aab0f4b813bff4b78c34f4a8d8fef4370ed0f3d64443f3cfa936f3aae5aef372f01ff36e199af3191e29f301037af29824e9f25b3087f23bac19f233a791f20b50cdf202a724f1f63583f16fb66bf1610d40f1370e91f1291ca8f128db7bf10f137ff10d2e35f10b218af1070f06f102378df0ebcbeef0ebb1f0f0a1bd10f0660339f054df14f050bf27f048fd99f031f489f0280c59efd229e1ef2442fcef10c346eef150efeee78ca0eee754efeee72030eee27f94ee9db502ee7eb9cfee39b1cdee0f7663edf00572edc95d27ed3edc23ed18db25ed082c2aece03222eccb0abcec9d1edeec7dff22ec759f90ec4e2e77ec2ca49eebe111e7ebdca04eebd7fd6eebaef9e3eb9cc6cdeb848576eb224d88eb1510fbeb129290eb010755eafec5f6ea9fb6b0ea9a96e8ea8b9032ea73cf4fea3db428e9eda1a7e9a3c5dce95ed78ee934aedee90e0871e8fce44ce8f75f93e8ec40b9e84bcf6ce8405ec6e8125523e7e151f2e7d1c05ce786d7c3e77fc84ce77d03a2e7797513e76a8630e7535f6de71a3b4ae6f5b208e6e147e1e6d98f0be6a46854e6a0ae58e67ee9c3e66836c7e660f463e6408c2fe63bae42e6107efee5f9d2a3e5f1a323e5e96a57e5974b5fe58858e5e57ef370e576602ee5714fd5e55e47cce4f63a50e4f3a937e4beb188e4433292e43d7124e42e6f66e42debade403185be3f8bae6e3c8dc27e3c12b48e3bb78b4e3ab04ade3a9c591e3a04c4be3453f3ce31518f5e305d8ffe2fc936de2f919cce2f361f1e2b064bee2ae235fe29427a0e290378ce26362ade25fa8b1e25605cbe246bf81e244a118e2198ba4e20c0cc4e202942ae1dc2015e1c581e4e1b4fadce108dad1e1002a83e0d9cbc6e0d1b1f7e0bb6ec9e0a0918ce062f22de047af38e039627ee0217a4be01623abdfd9f234df94c859df05cfbfdefe2710de9cdc75de6f5f17de6d1db8de5e7114de24ca7dde1dfb42de1051ccdd8c6683dd8c6016dd80c5a3dd6d4f6cdd20ad3edcf3d364dcd3f4cddcb99a5fdcb1208adc9cd140dc977408dc8a492ddc89fe25dbe9e2cfdbe3c3a0dbd2756fdbbe0877dba04fafdb7fe77bdb69ce3edb5b8041db34a499db1d50e5daf7e53adaf31ef1daa2bf5ada935512da54e7f4da53d8aad9cf4c25d9b734b2d97c439ad9682a65d9619dafd936f0cfd925014bd8dfa797d8d1a714d85dc86fd7d5f7d8d7c0e49ed7ba540dd7a2bdf9d79cc728d78bf774d7861acdd779fe8bd7174038d714a910d704dd30d6e9e7d3d6c3633ad6bad211d6ad13f4d6a33ffdd6629eafd661b9b3d65b3800d64fa548d618a089d5d3258ad55efb27d547b8fdd5227f8cd505def1d4f04c71d4efde66d4cd78d5d4c3a7a8d4b6ca9fd4b3a5d8d4b0fae4d4ade8c1d47fe908d44ce9c6d4209c08d4186963d3f1fb67d3aae157d3991203d35d568ed34fad18d33f456ed2fbf007d2eba981d2d373e8d2bdd045d2a59592d2a21c69d28eb0d2d2742781d26284dad25d8f72d25b6290d228de9fd2248bdfd2201268d1d79ae2d1c9a479d1c95971d1befd83d19f1d54d16543dbd14e2874d148363dd118ff3bd10bd290d0fd63c3d0dfa709d0bbfd1cd0bb9033d09eee11d09adb8dd05cd0cad05314c8d04c2f06d037bc63d0081256d006154dd0058a0ccf9e4a30cf9333f6cf863843cf6c087ccf4efbd4cf4cba75cf1fe72ccf0ea771cf0d0394ced82600ce7aecb7ce764c1bce61615fce52d737ce4b21ebcde0fa9acdc5b34fcdb9926ccd9d23bbcd987a32cd4355feccb959d7cc8a34dccc2319aecc0ea272cbdbdbcfcbd1e4eacbd15a40cbb5319bcba555facba1f9fbcb44d757cb344c0acb281dd2cb1851fdcb066750cad22f9bcac9d4a8caaee8e2ca47c722ca40ede2ca2185e3c9d54c98c9bf4454c9b64247c994b422c986f84bc95f47c8c8eb2e81c8ddca03c8dc9d29c8c87b65c8a6b9d7c88e684fc87c63e5c861670cc84a1452c848197dc847d2f3c7ce0c1ec7751e79c75f6db4c74dde0dc749864fc7415670c70450f9c67ceea8c65af3efc6537432c647930fc63834dbc6347adfc61bd3d0c59f295ec57717afc5468128c51fb66ac515b75cc512bff7c4f2488cc4dd1ef3c4d51cd1c46240f1c461c239c44c5ee0c3fc77dac3f7ef12c3afefbbc39567cec377a67bc353c43ec300b655c2ebdd7cc2cd11a1c2ba5cd2c22449e4c21e5ab0c1dd9e70c1da4afec1b12e78c1aa8c7dc16274fac144118bc142528dc110b58cc0dcc58bc0d94747c0c99391c0c731afc0a98a0cc09c194cc0777a98c067791ec066f295c03c6eeec016e43cc00cb4a7bfee442ebfcb4fd6bfc9644ebfb7c2bdbf85fd0bbf310b85bf1c52fbbec0aeedbe4aed68be43bf32be2a89cdbda562f4bda41e53bda0c258bd542694bd471ad5bcf3e79ebcea2f27bcdedd4cbcb479c5bca9db56bc9bb21dbc8d3959bc847a3abc611574bc3ab4adbc25eceebc1f2844bc119e5abbd13f46bba5778dbb9eaa56bb968849bb779027bb47909cbb36426bbb1c8511bae23ea6badb4d54ba79b005ba75b4d8ba669508ba631bcdba5b1bc8ba42c83ab9a13a60b99d91b9b99454b1b9850884b9848acdb957529ab93bd326b92e17bdb929433eb9280e36b9254b13b8f1aff6b8ef4b07b8d7d8d2b88c22f4b85d9d56b84b76b5b7ee2990b789cb18b7885d79b763a530b75766cbb720b3b8b6edfa4db6e9e7c9b66d2634b64b6bc9b6124ddfb60383a7b5e8e558b5ac6d10b5a64de1b54c136ab4c9f8f3b4c55857b4b0aa4fb4821aacb44b1d4db44a9726b43d3634b417cc98b417c330b4155282b3e5d25ab3d9e440b3d54a57b3bdc9fab3b8781bb3b849e9b381eb35b35ef949b34e07bfb32640a3b3136eacb2f0406db2e3799fb2e35341b2ad2ab5b2ac9755b2aa2f98b23342eab22fc9c1b21c6dabb2127936b1ead7e8b190609db1675e39b165483ab142ba44b134edccb12d7175b105264bb0ded397b0d5e395b07cad44b075ace2b066908ab06130bfb04a18d3af6b6f40af1787a1af0d0218aeee122aaeb5e0d7aeb01445ae53e3fcae05a451adede2e7add556bfadd1738fadbd4c6aada4191cad90472dad6b80e9ad5bca79ad5152d2ad326610ad30f042ad1b7f8face61e96ace545d1acd72285acc85977acc5aa5cacb9b5a8acb13030ac874117ac222129ac1d26d3ac17e234ac101f02abff8084abaead91aba35bb6ab80fb2bab7a2f88ab77b7abab6e59c0ab61cc33ab575d68ab42def3ab0434b3aa89e600aa7c6f41aa159f09a9edd028a92b1372a91ac4d2a914a5a3a8e2716da8ba6b2ca89e5495a8933d81a890fc22a7add102a786245aa774659fa7612ed4a72d2f58a6f82d62a6dd52d6a6800a87a665c5a4a65685bda651ab03a61e2ee3a608e1e1a5b7412ea590470ca53adcfda52aba0aa4d6e34da4c56f17a4bc6d0aa4b4e714a4b19b8fa4a983e3a4745c09a470eb7aa44a7c8ea43b5876a3fb3b5da3ef6f91a3c47a93a3b02bdca3a1a89aa3933f48a3829104a379e147a3750d63a341c0a8a320292da31a81cea2e1d372a2824864a2021777a1f910f4a1d9a417a1c69c63a1c4fc72a140d09ca13edbd0a123d02ba0f9d756a0f159f6a0f059c3a0d7de12a0b676cfa0990211a096e497a085981da072d581a06d13f5a06a7bf1a02cbf7fa0122b08a009f3139ffabf1c9ff38c819fec9ed59f73c9399efe8af59edac1c29eb1104c9eb01f829e8b5f8a9e801ff79e4512419e2cb4ae9e0c1c069dfab15b9dedf7999da547199d973e699d83f6cb9d46c4a59d290e3f9ccb786c9ca23eef9c8f1de49c8d36f69c7acef79c77dc7f9c6c8aa49c5b667f9c50c92f9c4381099c3788ae9c207f919c1846c19c0a260f9c0198c29bda54069bc2d34b9baa4f779ba56ae19b9065089afcfd099adb5d239ac8d6c19aa21cb39a99a3629a99627b99fa618f99f4426099eb405399e6849c99d4f5e499c3507e999c9044999a07e9991a8eef98c6c89398c1ec5098b54d5398a3b2a6989fa0229865c117985cd84a98453b0f981fef7b97f5bcbd97df433c97d983f897aa1c859774d522973147c0972845b3971c2a0096f9db6d966e79d096632b77965e3c5e965b46dc962dedcd95da68b795c88194956560a895461d95953a1a68951b0427950a1add9500500e94c96ba694a4c8e7946f0bda94644a269454b783943b1be093f5343893d3fa2093a57bc1939b61b7939b3cbf937ffc7e936916de934b7752933816a393262ec193225bad92ffd6e092fc7e1c92f57a0d92ef5ade92ee339c92e1d44692dcd8e892d5a79d92c335b79254d1e8924248f8920896e391df003891cc924291a645bd919fef4a91993f0491970fe6918c62b19175cbe59137099590f482e390e3899e90e33df990a4d7c9909e2281909a7c8a9095739d903c5855902c603e901079cb8fe84e958fc9ca148f8da5d08f2535598ef223fb8ec2ae158e8ce0768e89aa828e6393888e38f05c8e0d99c78dda6ea18dc3095f8da594938d68d3da8d3e72098d3065ec8d2c5f128cf414298ce977d18cdff73c8cc969ac8c96a3168c79eb1d8c6f19778c5426508c27f6238be4e4528bda75998b5790de8b07dce08af8901f8ae2b2f38ab0ab548a2bd0cc8a1db28789ff14e089fa2c5c89dcd19289d1301d89cc942089a7f50189a26eb2897a772c894cdd018943f5bb8924d7cc88bedff988b132c488af95f288a8722a88929b62886b0b6388585fa9882c2837881320a9880aa48d8802219187cec95e87cdd3bf87b2f1fa87290b318726ea4e87178b4a8709b97986f4fb5b86cbbdfd86925394868106998649cb588646a03d86043f8185e4331585aabd578582787f8581fbdf8527a9e184ff2bbe84cea984846cb63b846490a58448b39b842347f084047fb38402096183fc764183f2c80683c905ce837c54bc832fcc9d830fd56b82e1106482a82f2682938d1b823717c3821766ac820579b181fe69dc81f8f5bf81f4771d81f0d91981c8ee2681b9f87781a426c68167516f8166508c815cddf08158c8f981444388812a695f8123b915811d92678113ec5580fc359980d49d2380b17d8380879d27805d4d8c8046409180259b5d7f7398d37f7398647f3af0087f35b51d7ed868c47ea860807e8c384d7e630db57e46c6357e13ec7e7df928c17de48bbb7db0ae1e7d8e7de27d6b363c7d67641c7d43cc197d09d51d7ce2b36e7c5a29587c534ec97ba4615a7b8c5b747b8926a47b6e208d7b5b21807aea18a37ad152ea7ac1d3cb7abc6e4f7aac30dd7a78543f7a753d4c79fdda2b79fd2f7779f995bb79b8231a79abc8aa79a935ea79880ee7797f0cda7966ac5e7962a33c79594ce9794828c478f2bd6678d7239977e9563677d2e867778cc4157744d4fd76f93d7f76e988c676e4f52276cb3a3a76c04a277668a512765f8607762a074d75fd125075f0d8cf75ccb05075cb0af775c6f873756b3b5c755fbd8a74d1387074be9c0a74a68685749de764749210d7745f63c7743ea08173f9055a73d950eb73d2c29973a7099d73a2690173886ed2737329d87362f90d73552739733bf5847338840d72ded62b72c8f75972b74670728327657275cc7a725d0bf971f3891271d233e971c642b271c1f6687169f6f271305f3e70d998e170bc65ae706cbec3705eb07970446ee36fff13606fe236f56fbf1e006fa025516f956dc86f6cdac56f43b0bf6f3431756f22d2d86f1dac336f1c7a0a6f0fbfce6ef77e666ef07aaa6ed53b726eb6ed086e9f4d4a6e589d3d6e51a2156e344e216df4984b6df0f6456dd6c67e6dc78b976da1664e6d7c0db96d7bc2b16d6cdeea6d5e08ea6d3414616d278c1f6cfb34956ccc1f616cbc47046cb8f41f6cafcd036c7c23f56c6834a76c6826ea6c668be36c4d44cd6c47a7a06c39928a6c24506e6c1740326be7f2d76bb4c8136bad6db56b6e42206b6451c16b62798b6b1db5c06aae47486a9896ca6a97bfd76a6fbc606a6ba9dc6a3edcdd69d297da69a80c5c6978d1d3694f8cfb693b08126935745a6918ac3768f6b28c68c8c89f68be142568bce29968b2852468b15fc168a98317686ec75c686bc317684f6ab7684d2446683d434a682cf3cc682667e967e9f5d867b4f3e2679bf256679116686787de1c676e0ccc6723a95f670dd03c66f52faa6674a7996662613a665b46c265d73a25658fb8a46586b2b4657539076571ad94650304ab64bdfb2164baccf1648f8961648b76dd6470fa90646cbb016462f8ba6447e7c7642abd7063dd8a1e63c85da1639240486386948d6380755e6365d65d6364212363263ae76311d6f4630d018d626b88076266e76b62439334623a8fe1622d95a4620d6ba361ad9da261a7d845618994c2615cc2bb61569b7e612980ef61198c4660b7859c60a4b1cc60a3ad0d6050f4ca60195d0360188e8260154a7f6007326e5ffd60635febf08f5fe4dde95fd71b235fd67eac5fce19165f73f3835f6900d65f62a8c75f08ed4d5ee7851c5ec8e2865ea3f65a5e47aaae5e360dd85e2391f95df55ba95df0bb0d5de59d8f5ddd5dc05da679d95d9c3b925d8df7c65d8cf5485d534a8c5d3edefd5cfb30a35cf256de5c9782755c41a0695c19e25e5c0d13d85bed60ae5bbdc2795b66b1075b312de95b2d10c85b2027fb5b1695715aecf3a05ad96a265ad74c625aaefc665aa572af5a98b85d5a92c0ef5a8ba0f75a7cd9eb5a3089015a1aa4cf59dcf30d59c4d59959a9a8a4598743135976b40c590c908959035b4758d233a158c670385892b3205866e3055842ea57583fa29957efc6865729f9675715ee46568548145658e792562bc83155f6526a55aee9d155a3050d5558b84f5554a5cb55485e76552ac0c0550a5a2d54f12cea54ee3c6654a1b447548d2ee95455b9595425dd5e5417dcdb54082fce53c4bc09538398a8534107d05334b6f55330165953232ff153160e7052f4114552e8f3c052cc509452b6532052b10aca529c5109525d0d28524b12f752487fa85236ff135207a90752033f6b51fe71cd51f699ab51bea03751bd4e5c51bc5ed8519b4e98517e0c7d51619e495145d6ef51361caa50e5e60d50b61b6950ad36bf507277f95039f2f74fe1fbd94fd21c3b4f7f74954f6fe44d4f682b774f5605ea4f4671024f3a5cd14f1c4a824ef1171e4ee005344ea38c554e9f1b6a4e7574254e4225ce4e259a5a4e201a504e0adb744de5ac2a4d8245a34d17b17a4d0fda404d0f8f384ce4bca34ca1606c4c9d5f364c91bac24c884cd54c43998a4c2fec5d4c2ee8b74c25a6e04c2207ec4c096fbc4b881d6a4af1ff194aee451d4a9aa9304a6d84914a4a9e384a213aba4a1602944a09a38149e275ad49d5a0c949cc8a3549b0fad349a4a683496ef2b54933b3ac492703ec48e3598248b4a766483b327647ff8f9e47f40b5747b900774728a9fa47181ab14701be9146fdfb8346fbba2446f54833466e74d64603faf845fc1ccb45b26a7c4526dc0245057a1b44e00e7044da553744d4e3c84450bdd5443863db442609e84425798f43dc3c6843c5671f43c5061843a324d2439e236b436a6a874350539b434a3cdf4326cedf431441e54304b7a642df4f3542c9f62542a5a37b4265ddc2425de891421369fd420d732c4209d30e41d0982341c98baf41ab65ae41a77281419e5cdd418cd37c41806f0f4175893441714937416f3437416e4403415a93d741218b9240d187c740d031e640c7bdd540bd4d7640315a65402b6394400fb82e40077a093fa1d8d13f9294a73f81f4f53f0dca353ef0561f3e58331c3e209e9d3e126ac13e0092993ddf26b73dd7dbd03dce02923dab7a343d8f927c3d7905a33cf145103cd6396b3cab5f343c5191773c4846e63c3a05753c22ff283c1586d43bb99b5f3badaee53b3bb8383b3690073b02c3ed3ad284f03aba434e3ab64a663aa4a99d3a66374e3a2b54ff39e2dac539954fc2397ddafe3970bf94396a748d3962cf923937fffc3904616438c1d7ea38a0f99e389a1f33389533c43893ae7e38498a95384255f7381ef3e4381eaa81380dcfbf37f6c76f37e9f1ee37d36f2037aa0aab37a1bba2379d43dd3766c26c372ad8e936b0a48336abdce336a39b9e3657c1c83645cad0362f910a35cf9e1935c69970355c84ed353c96b1351104ee3505d01734f2989134d40e7234ac22e6348208ed344f2a21343f642c343580ce342ff0583423f2d5341e0e9933eb5a6c335e9b74335840603345e28e32ed0fe932a9daf73292a5c6325bc5ca323eb822323bfc3332301d90321594b731fb417631eaba8031a60803319d54593190ecc3315155bd312f1b1f312eacd131140e5830ef54eb30ec83a830def6ac30cdee99309b6fa6307f603330524d04303fa1162ff9fd6a2fe7c3b32f9606312f49cf6d2f40ef2d2f3265be2f0ae8b72efde0922ed3b1492e6f2f392e31c1982e2a8e742dd48f102dd0bd7b2d7efb822d7978b12d06fff62d029be52ce6129f2cd406b22cad81122cab7e012c86400f2c7b11772c2f340e2c1c195c2c1b3ba12beec1952be634012bbf37f02bb2e2772b971d142b92b5b32b3427ae2b1fd9d32b19b2062b13cc1b2b0cc5502ad825222a759dde2a55cc152a5212192a4a114a29fac66a29b3790c2974d081296e264129634e21296308c3293df5db292ab5b828f4afb728e1648e28b1f964287d08ce285b04fc27ffeb6f27adbbee279a5e6d2759b22e270c59b226fde55d26d3f419269698f2268914ba2661c87f265f8720260550b72601133d2600ba0925ededa825e1a0e325aa53f52591a8502551b8432516f82c2504ae4724b4895a247bec9c245adb6a2422a4912401151b23e48a5c23a6d7cd23942e0023803cff2369e9c02369c2a223616659235b624223531477234009642324a0b62304d57a22ba9ac82293724e22794079225c433821fcbb2121fa0a1721e8140721d652c621c4745f21c1b58d21969c55216464aa2120b4af210e1c6720da132120d6238320d210ff206a866d205f351f2059915c2033705f201768fd2016f9e52014eb7c1ffed4601fe802b51fbfcbd01fb472a11f9d8bd01f9d261b1f9527611f8ae8bd1f7b6f0e1f35a5581f116beb1ee87abe1ed238cd1eb42bcd1eb222291ead818d1eab29c01e968d2b1e6eb2441e5a98661e54231b1e31ad761e21478d1e0e4dd71dc41a3e1d75a54e1d65af131d6589281d3f46bb1d19baaf1d0cd22a1cd9b9b91caf62ef1c990d7a1c8511971c746ec61c6a05f21c63e6c31bfb67d11bf45a0f1bd5f43e1bb75e2b1b736cfa1b588f4a1b57b3be1b559f141b4f876f1b468f991b24f19b1aed4f811ad9ace91a8d5c5d1a848d0a1a58bc5e1a3ea18d1a1d929819f3e4a619ca044a19b065e3199a433c19982179198323ad18ffb0d718f8e73318e71fd318dffb4e1896c208188d58ab184f85421841ac5818394eeb1822e11c17b2c06b17af444b17af269a179b9e84177e275b177dbe75173b8fe4171d6eea170110d916c735e91689f0b2166f6a4d16600ffb15b38af715669052155446c81549f569153a78271532cc21152ec6b31509864514ca440914c53873148bde71145474831449187613c884ed138551a71358dd36131fdfe91303779c12fa8a3d12cc8519127b66b712792558126b259811f1afe111a9613e11a3420f117f1932117961b31169165411490798113e7d19113c3bba11369f9b1133b55b11140fbd10f535fd10d406d510d337eb10a40996109a5f06107d288d106997ba1060a6eb104f0c15104ae96d1031585d101e3a961014c0c61011cd070fb5cf0f0fa00a4f0efe5b420ee505970ee0476f0ed77cc50ebdd13b0e91ad190e601b950e47221c0e3590a50dd07ba50dbf6ef00d8e5b700d8d30680d78aa370d6fa82a0d6241060d623c680d5dd3280d5284cf0d33116a0d165c5b0d12c8090d08ecd40cd820f60cc2996d0c9e6a270c2f8d5a0c0e8c450bb4288d0bb0041a0baf87d40baec5990b828e1c0b4ce5480b21eb4c0b19067a0ae88f7f0adb5dd30aa9e7a60aa247d20a82d70c0a6dc1530a5ed4e70a51b68a0a1f86150a0c00f40a0b067d09e01a77098fe8f3098873c2097908e8095ea5a40930d7b509027dd908f97bcc08b2b173088e82b4087e88a1084d9dfa083382a10812115807d6b9ae079fdd0d0730cc4e072134fc06e668f306dd36a806a834b2068bd7a3068587650673c2b5064e12a7064712da063d9bb80625dad506129337061268de05f8830605b8c1260595763c058e67610584b1940559a75504e47b5c04df659b0481cc980464ee64043d82fa041c183e0418565603d7ef7c0395b40702d4256402d41dd302cdb6bc028a632a02726cb60262eeec0248482002274d89020b600001fd965701f6af8a01ddc57301b3a3920188ce84015aa141015a8411014a7548012a68dc0115580000efd5b4009117ce0084f39a006ddfa800552396004c44e100432f990027eacb
  | 7 => 0xffb9a437ff7cd369ff61f1a4ff486f9cfed80adbfe7cba99fe7abda7fe41d920fe38d713fdb33f2bfd9332bffd67065dfd317829fbf7b345fbab75ebfba1c7b0fb8bfdb5fb780578fb023c37fa572ed0f9ad6986f957b19df9165119f8cc9211f8ab3543f851a876f80c4d36f7f5403bf760c209f73cf19ef6e4b4c7f657602af64e64dbf63b37f7f6120d5ff53d7d8cf51663c6f4f2cbc3f4b8d4c7f491b318f4024e73f37f574af354c97af34a5554f338264ef31d2037f2c564d5f2b6e8b1f270d375f25b3087f2243cf6f1a89565f1370e91f115ac08f1084c93f1070f06f0d55e1ff0a1bd10f0862343f0280c59ef0f620feefa5577ee7a39e4ee6f49d1ee17a4bcee0e85b1edd906f7edac11faed7b64f2ed7a0aa1ed326033ed1a3b06ed0ebd34ece03222ec80381aec55862fec4ce70eec0e6371eba80504eb885095eb81c243eb560947eb5168abeb376e7ceb0426e3eaeaf52eea77f703ea5e43f8ea4ae349ea32270fe975425ce970f612e94f2f3ce918f69ce8405ec6e81bbe6de7446d72e71bda6fe6d1d282e6cb79b4e6c3213ce6c2351de6bebf78e6a67e10e69f7a54e665ecb2e64e4cf4e6254073e5e34dcbe5def0d1e585c628e5714fd5e5696287e52ac25be4e3140be46b46aee42b239fe4173451e380179fe363c7bde35c6d5fe32e5d10e31d41cae3117935e27db9d1e246bf81e21ebc0ae1eddc87e1b4fadce1819784e1570c06e1292330e127d17de0fe8ca5e0e9bcb4e0c7abe1e0a5b236e0605f6be01dc706dfec42f4dfd9f234df98f582df63f38cdebccfe6dea42f54de5c0be4de2709eedd35b25edd2438b1dd20ad3edcf6ffbbdcbd86fedc6cfacbdc19849fdbf6e771dbe3c3a0db8c89c8db359437db2f7508dadbd274d9dc954ed9bafbccd956d7efd8dfa797d8d88099d8c88bf0d87a1e15d853b176d7c85cadd7a2bdf9d793dd93d7861acdd722f32dd704dd30d6ee6f61d69684c6d677e230d5f6aa58d5e50d82d5a45b53d59fbab7d5949d39d53af892d5024a36d4aa304dd4a15688d4977af2d446821fd3c8e208d39c6058d35d568ed315b0b1d2dc1072d29bf34ad292ae1ed25dfc10d2547259d1c9a479d1c95971d19af0d9d173d543d158a84ed13642bdd0fd63c3d09adb8dd081334bcfeea243cf9ec630cf87dc61cec4edf0ce07e73ccddac7dbcda55214cd9d23bbcd1753bbcd07b7f9ccd9c06accb959d7cc87ef16cc3c2e93cbb9532bcb73bbb3cae3b69fcadf1603cacb193aca97f36aca6552caca0c0cd2c9f77f52c9bf4454c9b23f15c9a59955c995f40bc96c4e06c92d0c27c9109df3c8f4d699c8e51c54c894e5b7c82177a3c7e8f2a1c7d3b455c7ce0c1ec7811be5c75f6db4c7050594c6f570acc6f4ea74c6cb4a2cc68f04dec6528bffc5f12578c5d49a04c5b8870ec57717afc509489bc4c6b124c4be8ee2c497b066c493bc4dc44c5ee0c4374c7fc356d2afc2754631c184a073c17b89dfc153a62dc092592cc085ab7dc067791ebff646d8bfa17b12beb0be3bbea447ddbe2a89cdbe1d7480bcf0e751bcb479c5bbe76385bb779027baf93c89bad5ce89bac3418fba634236ba5a1cd5b9b8d2b8b956722bb93bd326b92f6eb9b92048e1b8ef4b07b87f3190b86c4d20b81e9625b7e9942fb763a530b750d87bb730f49fb6e9e7c9b6897990b5e8e558b5cf9e47b5c16a6bb5af9243b5a64de1b58e2661b548da7eb50387b3b4a044bab472a8a5b45a5edeb4009121b3f07421b35cae8fb30fd2d4b2e58fb1b23342eab21536f8b1da54a9b165483ab1444f6cb12cdaa8b0e6ffa6b0d7a23fb0d5e395b0b3610eb09a0fb9b070d794b05f3f13b04ff948b042ae28aff155a1afcdf38eafa5c719af98f198af826ecaaf590a55aefd82d3aed9d893ae5fa42dae5adc8dae529b48ada98695ad6bb438ad0b8497aceb965baca1983bac6b84f5ac5b2290abd2f27fab978d9cab8cede7ab57ebf1ab42def3ab0d9b1eaaf4e238aa47839baa42e2ffaa0ac574a999ba2aa95507ada94c5403a949d869a93fec6da914a5a3a9005567a8c30e02a89e5495a88df656a82e5fdda7f8b2b3a6f8cf17a6efeed7a6e16568a6ace03ca61e2ee3a5838ebaa4c58b20a45a7daba4353fb9a3ef6f91a3cb1906a3ca3b4ba36e379aa361e221a2c9a3c3a2c2cbc5a26bda95a1f910f4a1eb99f5a1c69c63a1963e96a16278b6a13edbd0a123d02ba11d25eba1124dcba112086da0df56dba02c0878a0258f189fe03c4d9f7b114f9ebb595c9e5a3aa79e3814649db450619db012e79d9ced529d195cf09cb3adf19c6c8aa49c6389049c3788ae9b76c4539b55d7779b2f3ca99ad3a0609a699a729a3e43ce99f4426099abbacb9985527099459bff98bd1c119885232d984868d2974c25c59748398f9739e867972a6eb896e4a50296c06b9596632b77966121d3965c813796458cd59609981095d04737953a1a6895243835951f97999504965894c8ba599434114193a359b99384f3e893665dd5934b77529335582f932303c193226ca49306b36893049ebe92e9691192d3f1459288ac9391cc924291c8926991a2e450917903f4914942e691472123908efaf89087b4b2903c58558ffe84ec8fd1e0c68f61c0158f5e43f58f5e26448f2cbe1f8ecc6e948e3532e68dbea9898dac9b908d158ffc8cf8f5138ce977d18c7943b38c3ade1b8bbc0b758b9427c38b0ae3a68b07dce08acedf938aa989e78a1a254289a0af8b891815fe88fd872688e2b50588a8722a88a435a788a3b96988495eb087c0ccb187922cd98764ceb986867c6f8640acc385e4904f85e43315853c30128527a9e1851140b085113c1284fd3f4984c55c0584b7ec7e848720a084719917846490a58402096183c905ce83bd8bef82fbe4f282c8062482a82f2682978f298251477c820dd4918200b63481ce85bf81a38aa88167516f815cdbd2811deb22810da54e80b17d8380761ac78061b11d7ffc9da47edfcbf87e95689d7e8c384d7e3ad74d7df612847da782b07d4475e67d3d670b7d33b13e7d08a6ff7c937b067bec82a47bcb17e87bc756007b8926a47b44b3b17a831d7d79f747ca79e8195979d64d3379ba5faa79ac960179a5af3479a2c68e79880ee77962a33c7909a0eb790983bb78f974f278d968867833f34477d6ea7577d2e86776be3b3f75f0d8cf75e7d6c275c6f87375b0cc51759d6497757bca5b75707e55753fed8175394e947517255e750714f874bd57a1745c86e073da3bc073806e037338840d7321609c7297b0bc72832765722a8793720af313719776c2715223f7710ac3d07106b14c6fc410506fb2acf16faa61e16ef77e666eebf14d6ee6c2766ee221da6e5c43dc6e0abce16d56711b6d111e506ce8abfd6cd0bfc76ccc1f616c8fb8ff6c24506e6bdd10af6b8543f26b8427bc6b7ea8e56b52cf616ab003296a4724986a32ac8f69eaabc869ba507c696605f868d7db2a68ba213968b2852468a7a656689ab19f68468201681502e867ffbed667d70c0866d342ab66961fdf66917f4365ea496b65be7612659f0521657e95b665794ad565785cd664eddbd264b72bd964791b926475090e642cfed164249f3f640ab087635df99262551a386250799c623a8fe161569b7e60a65f4260a3ad0d60154a7f5fef5e755fd71b235f35d7725f2874c25ef27f7e5e360dd85e1736765df0bb0d5def8bde5dc256ed5d986a065d2df31f5d204f845d0d477b5ca2a8e65bec70d35be365e65b58c5405aab931c5aa8197b5a12625c59c88b53598743135963fa8b595b14c658eced785888cb75586a6e7857f6aee75788f1e3573ab77156b9c54956ad26bf5658e79255d3ca2c55ccfaf15558b84f5554a5cb54b66ce5546020395438fdd45334b6f553301659532ee72a5323369b52cc50945203e7a351663461512b434950e5f07e50c6fe0550a3cb40508ea746506a7e48500cc81e4fd21c3b4f97722a4f6fe44d4f51bda84f3af7234ec63fe74eb3dcdf4e5c13a34e523fac4e4fbe494d9cc6014d8245a34d42f8444cf6b8ac4c9f4c204c9ede154c7c78844c72a7574c5ffa934c2ee8b74bfbe9754bc769124ba0fb164b0c563d4af1ff194aee451d4aaaefb64a3db0814a0a623f49d38b8e49cc8a3549869a9149785920494e1d0348fd282348f735ec48d5ea33486afccb484dedc04824c4a747fb2eb547e6bc1247b7120547492895473ad904471b082b46fdfb8346fbba244629ec6646254bca458ffa494574b2fe454c236a454779e1451559a244f255ad4439348b4437c96043d2195d4364314a435455a942e34bb942d71d814278d457425de89142176c0b41844c47416e44034143b3d1410e4777410b1dc340b15006408b9cd840315a653ff914013ff7192c3ff6d2a23f7d0bcd3f532b713efcddbc3ef0561f3e2bee573df692be3d26175e3cf580d73cc4b70b3cc1bfa63ca1483b3c841c803c1140a03c10c1e83b4732e23b0b63ea3ab780573a695c813a66374e39cd5a5f39602e27392c72e3391174a93904616438c7c787388846f63883b164384b18fb381678cd37eb6e9d379d43dd3787ffbf377a4f853734fcba366fae9c35a5f02735032643348ddcfb3458db05343c390833e9b45c33d4ec9d33803ef53354773c334587f832cb84c0328a4d033224b48732178d9e321594b731eaba803190ecc33134083330d44ac2307c4f8a2f9d293f2eb58aa42e9cf9fc2e2a0ce32dd48f102db283562d97e5072d554d902ce5c0dc2c78f8a22c7458062bc6c2df2b971d142b88e3ef2b6cc9a92b6749982af657812a9f401c2a8988462a7023392a5b97042a2fe00b29ffac932999d79729634e21292ab5b8291447e928dc261c2884e344282bacf327f91882271a6eef265f13f42602e3ab25b4a4002591a850255318cb251a809824e165bf24dfeff124ca7f3e24b4895a24aff06624951e452486223424602fdf23eaa74c23c6e1e323ae803323a47c212369e9c02310cbe222f1dea22238e5af219ccfd7214072e220d210ff20c3a552205f351f2054189e1f9527611f23654e1ee0d8c91edc2f071eb42bcd1ea72d111e7fc23d1e05856c1dfa53a11df7e0081d3f46bb1cd9b9b91c990d7a1c89e45a1c829fab1c63e6c31c5883921bea58251bd5f43e1bb788141b9e6f401b423ef71b3190b31b28e0f61af0c0571acf28dc1ac9817d19f3e4a619eae29919923f3e1988a3c618eddb7f18e37fbf18a8d705184801c01845e4461822e11c179b9e84177a45c91722c8e81689c17116600ffb163a5f3915bb1bb515a9b10a155446c8154cd7d31509bd2314f5c45414ca440914aecaa4147a781b143e1d93141b8a5313e6885d13da61ce13cf7f4013b8dab613a00604138953b51371d2fa13594f26133f64b7131d67a212eefd241277d67012511c6211ee19ff11a9613e11a3420f1195844b1168ab631133b55b10c98e9e1070ebff1052b2550fa4bc6c0f8ca5000f8883a70ed77cc50d78aa370d623c680d593a5b0d1460570ce91a170cb955ed0cb91a8c0bea1b8f0bda17df0baec5990b4ec90d0b4ab33a0b2efc2d0afa77010af6d0e50ae716520ad52e700ad15b5c0aa479bc0a9e5a8d0a379ac209f148a709bd8d630989360f098873c2093b626009027dd908e6094408a382920892894d08923da8087814e50853d77807e8b04007bf797a076698f4073ca57f065d54e60638aa3106129337058e67610517d38904df659b0428eacc03f26a4c03d6f5d20393e4010389754802cdb6bc02a78fce0256fa630255ab9e0248482001ccb23601ae148f01802fcc01516e61012976db00603273005e95a1005771d9
  | 8 => 0xfe41d920fd9332bffb780578fa572ed0f9165119f1370e91ea32270fd7861acdd5e50d82d59fbab7d13642bdce07e73ccd07b7f9cae3b69fcadf1603c17b89dfa999ba2aa93fec6da1124dcb96632b7791a2e4508c7943b388e2b50586867c6f85113c1280b17d8379f747ca75f0d8cf7106b14c6eebf14d67d70c085fef5e755963fa8b5554a5cb4f51bda84b0c563d49785920454c236a416e440340315a653f7d0bcd3d26175e381678cd291447e92884e34422f1dea21b9e6f4019f3e4a618eddb7f141b8a5313e6885d11a3420f0d623c680afa7701
  | 9 => 0x75f0d8cf
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x1253030000462300000ad3130000e53310000cf32000014a3310000d732100001c3210000de242
  | 5 => 0x38a2430006ff20400029da410003882450006672300000003100004e9b0200002131000036c2340000502430000ac1000001ef2500004aa34100042c1000002c93040004aa21200065320400016310300035624200028730400014e2500004857030000102250004e02040003462540000bb100000309240000213a3000029d1040001cb20200000d2500005a9a300000be35100043625000033824200056330200029710400001c23100016b1010000b63500004eb7100001c425100038d10200050b30400018d70200042520400017a20400014aa3000036273000021935000002a73000030625400011825100030230200030322400027410400011225000036d1020002fe2120001973410001f12120005502040000b63200001f93500002f125400007b35100052230300025b10400002d21000026832000047573000003b25100029da300000073300002c72540002c62540006212040003613400003502040006456030001bf2040002b92430002b72430006ca250000126251000194a300007893300006456400002b12140003121010002a434000003435000029e2420003d02120002932510000a510300063321200009a10400029622400033c2040002882540000b87030006432040001f31040001d020200027b24300027a24300024a25000008110300035025000038b20400027822300023e100000270243000269254000264254000262223000643205000274a3000006a3020004b4b010002502430002ce2040005e17400002462410004751000001db33000032110100023d243000041103000237253000362a430000ba31400013524000003032000017025100022925300022725400002a10300038fb1200018e24000022522300033720300013434000021f2430000201030000b624300000a2310000cc21000004c3020005653500000206310000c770200027410200040835000010722000000e1040002102230002ce25000017c10400020c25400025b1010001637210001ff23200004173100007e3410002cb10100016b1030000213210005af3010002a02400000652310001631040000d62300007062100001e22410004da3500000432530000862130006a63300001dc35100006e242000160303000147104000194b200001cc2420002302030000543030006063400000d43300003ae20200017c7020000343300000f93010000263300000a93400002bb3400001a0234000670340000194a1000000e10000019824300018f2150001ef2040000f11040001852240001a32040001782540000022500001742420005b93400000ee3040003ce22000002a10000023e1020001636400003853120000c71040000bd3200000ac7130000bb1040000b81040000f62100001f932000025ba230000ac10400013d24300013c24300013a24300004034000019410200013624200051925000018d10200012d25200012a2530002e32500001242340001222240001f310100012025400011b2340005c7a400006ae2030004a534000011725100011323400011125300011021400010b25400010a2430000691040001022410000ff2340001631010000fd21200047e7410002d32040000f32140001923300001c62400003ff2050000e92540000683040001f72140000e22320000c77030000db2120000da2430000411040003392120000d82430000bb7020000cd24200047e1020000cb22300004030300002a104000771a300000bc22300009a7310000b32230000aa23200001f2310000a22230005653400001b4214000424740000274b2000017c102000064240000095243000094224000091232000020101000069a300000892530000872540000842430005a423000016b10000007d25200064320300007c24300007a2320002f8b1000007725200016310200007525300007421200028270100006d2430003621000005c71000000632540000612430000083400000b870200075d20300014a1010004b92500001471020000562320000b810300048624000004d2540005e17010000811000003627310000482540000462540000ac10300004424200022c3040002977300003a620500039f73000003825400025932000069934000039b21500003121300002f25300030231200002b2430004756400000282530000222510002112140000811010000162540002a83400000f11000000062430000042320000073500000032230005eb70200038f741000163a010003b43130003d02500005c83500001f37010002b02050002193300005122510006af204000163b2100039f1040002821000001462300006ad2020000c7102000041102000081b020003bf3500004a53300005082030000bb1020000b81010006fd73000002a1010006fe1010001293410000ac10100027920400002010200001a20400042c62100036135000009a1010003933500003a620300012934000066321400000e10300036210400064710100000c34100047e1000000811020000652100000782210004603300002c82030006212020000e53510000092010000022040002522150000af31200014770300014a701000069101000213b1000025e2140000a5a4300009aa340001f22500002b020400004110000025b73000030c20400018e201000081a4300007b30100060121400014922400005c2030002f81040002a92040006e72520001b234200030c2050005e73410005017130003b53300002a92030000bba3000023e73100003d21300018e2500004eba3100000e10200000c33100033a20500009ab120001dc34100028a3400003bf34000061d10300061c1040002a33050006b82430000f92300000f02510001ed2300006db20400036a2340000201000002977310002747100003f832000002aa2300016310000059331000018d1000002522140000817300004e5742000020a4300024f2050001cb2040004aa2500001343200002f800000026f25000029d10300056c2410000ac70300047e10400029710200009a1000000aca2100000ea1400067a22100033d2040004751030004d834100025b1000006742430000193100002821030002302040000c83410000b81000005d322100065a2420003a924000016b71000022d31000063073000023e7320005ac10400009d2130004cb34100015725000014a10000066520400005f3410001c42100004192520004e9101000163a0300048234100023e1040004e02050003202150007372500005c834000001231200014e20400020d3400001092500003ed2300000c710000049b34100006910000010f3100006fd6400005df35100020e21300002c2030000ee3300002131030000be3410001c42140000b63400003fa2040003ce3210000af35200074710000012f34200002c23100023e0000006301010001f310300005f33000035135100012133100070b3400001bc2400001b835000004c3300000433200001f310000040661000007b34100039f1030003e37320005fa10300029771000067624000021300000030835200062f30100047323100075d24000014e20300038fa020003f83500000193300005782410000a56320000123020004e910400048a35000056d2240001941030005c710300047434100003434000018d1030003083120001d030300047a2150000a034200000c3510002971000001bc20300017c1010004b810400054824300017c1000003c23310001283010000552500004b41040005582140005ed2130004c825100053a23200011220400016021400016b10200007e31000053321300039d35000042cb3100026834000029b33100006e34300028a35000048510400051b23200036d73100014a1030004241010002dc2150001940000004e9b4200009a74200050625400018d0000004751040006152250004056100001cf20400008173100017c0000004fb2540004fa23400059b2500005f530300048510000005a2040004f22430000f420400001022100028735000030c2030005c710100002634000004e2400005723300001b83400005ac10000014a00000035733100064510000042c1040000022030003d02040000113400001902050004bf2140004be2240004bd21200017a20500001a25000038fa0400002a7310004857120003943300000c71010000207320002d53400002971030000a57310004a53500003bc2040004c42040004143030000bb10300009a74100015832000000e74300048721300067f2130000ac1020002a634000048125400047d23400047b2430005a91000003943400000a510400008173200050f2500000022010001bf25000046c25400009a10300020123000024f2040000a93300004622340000c771300025b10300045a24200014ab0200008110400044e2230000acb4100039f10000039eb300000d031000001e210000213a2000017721400043922300017c70300001320100004173000023e10300042cb0100056533000039c33000009732000039f1020002f8a400005812050000a5000000405a3100041c2430001b23520002a925000038f10000038d10400009a0000004e710000041224200063010000000e74200002a1020000082300004a125000039d2300004eb1000000073400004e91000003103400000201040001f03400001b231200001b31200000e1010006fd1000006053300003d62430004b81000003d42430003c92430003c82530007477030004061010000112000001cb2500006fb2050004ab100000650b1000032110400002a00000039eb200002a330200063e24000040610200002000000038da310005812040001a734000023025000016b71400017021400000e0000003103030002f4203
  | 6 => 0x20f102000080b520001d92400000a5a010001d92410001a2e01000079204000008310000008602000182e430001d42240001881050001d325300005b6030000992600001a25020002e42040001c6b410000cd1040001bc6300002b922400033610000010c1000000cc1030000543500001871050001692200001cc22400008210200032ab010001a2e200000ce104000081103000407b500001fe10100007d1030003f536000018210400016a304000068b5200017e6040000e8b4000017e1050001e2e40000188a4100017c1050002f433000001d2210001881000000141000000c41030003322040001627300001bd265000089341000362723000014b1000001561000003373100006710300015664300013020600006310200036525000016d10500008430300014ca510003da3600000b010200014420500005f1030003832040001532610001331000001ae243000088e430001e034000014a641000024a030001da102000022f3200015a650000015a10000088f430002ec2050001621050003632030002f234000016922500033c34000000021100009b2610000687200000a510300004810200015f1050000471020002e31000000afb020001a025200005736000019e2530001a2f4100003d7030000a734000009f1040000342320000a510400019b24300003cf3100013364300032320500009610300015a1050001591050000af70300015610500020d1020000885040001962540001932420000cc1000001da71300019124100001e3010001b26030000c626200012e61500009fb420002ef26000038d34000014ca4000008e1010001da61300018b25300001f21500014c10500014a10500013220300003310300011e64300011d61300008e10200017c7200001882410002ae301000156a430000d73600001c820500010f2040000ab2050001f862300007aa510001862350000093510000e8b500000102430001b210100007d1040001d6a3200018125400008210300002e3610001802650001b010300007a1030000811040001a026000014aa4100008010200007d10500013310200010035000017d21400009f74000009f72000003c40000007a6300001ec10200003cf4000017925400017625000007734000012e10300001510300007110300017625200023ea4000009a20300007b2600000121010000e53410000e02400002ac260000082a400001a21010000e23400001e033000002e34100039d2060001722540000681040002e133000033c3500003f53400000e52410000cc6020000fc65300011e10200011d10500003ce4300034b304000068102000133a430001d12040000de2100002f124000016db3000008070300015f730000067102000022f30000071b310003dd35000003cf430000edb4300005f1040001682530000631030000fc62100005b1040001ef204000182e400000b071000015971000005f10200026c3500001632140002fd73100011ea4300011da1300004626100016125100016026400007d740000014a300003172060001881030002913400000471030001a250100003c5040003c724000004410100018710200032d260000139b2100015b2640000481030000471040003c435000010e2150000e164300015825100009134000018410200022b1000001562430000df2620001532100000fc102000024a0100003d1040000763400000687400001542520001532240001bc1020002ed74300015225300024034000003b10300018b20400002250400022022500014a24100015f61000003b1010000b824000014822400000b2000000c33410001472420001b2a0300014623200007a7020003a520400012e7100000e534000014423400017b2500000fca53000088f40000383a040000ce6430001da6100000f621000013f2520001d234000002410400013e21200013d22300013c24200013b2420000e81050000fc75000005b6040003117200000221030001382520000323300001372540001362640004062400000afa020000cd6150000e110500013324300013221300003c7020000392050001a2f40000185a320002902600000224030002343500001f81000000252610001302610000b420500012f253000184a41000088400000063b100000cd715000090a4100012b2230000a564000012a2340000c4a530001b2203000014103000084302000081a2100012725200016620400012625300015e10100000e2610000151040001242540001232540001163040000811000003d61030000afb420000423400002a625000011f26500011e24300011d21300000a2610000e1a4300001626000005a34000011c22300011b2530001b2a5400004126100000c10300011a2640000081040001b0a420000cd1010001172340000cc105000094340000088f31000022e21000383a50000267260000406230000022e01000088e3200011024300015825000024610000010f25300010e25200014c10100005434000021710000010d2230000227310001821000000e870300026930300010a22300010923200032ae300001082510000c41050001072230002fd1040000fb3600000cca4000001a21500017e1020000cb22000007a23000017c100000102254000101224000100224000044b1000013910200015ea300000fd2530000bc1050000fc2530000147300000fb2420003441000003213400000fa25100013410200013310100024fb010002373510000f92540000f826400003cf410000b01050000f62540000f52530000af1050000f4241000044b200000f225400001e2300002f010200016d1020002ed1020000f0240000014a500001f8340000014b50000187a430000013200000ee2430001c72150000ec25300022c3410002c63600000eb2430002dc2140000e92530000a510500008263200017ca010000816430000e626200016210200003ce02000022f4000003c401000070350000071b4100007d6530000e2264000293710000080a520000e12430000df23500015f1000000143300000de2540002f01000000363500000cc7020001e2f1000038360400004d21000015a10200010c1020001591000000db25400009b215000134a31000088f10000088e420001091010000d9253000033a4000005d31000009010500006c2610000d726500002240000038236100008e1050000d52540000d4215000067623000068a5200010310100008c1050003333500000d225400037e36100001d32000003ce320000d02250000881040000636320001f8b5000007a7120000fc71000020e100000014a410000cb25400040d36000005f62300004121000014a1000002e434100024e2050000ca25400008210500006c2100001c66100000811050003823410000801050000c824500011d74000007a10500008330200014171300037e3410000c625400015ea420002b13400003831000000ec2500000c32530000c22320000486320000476420000afa400000bf2450000be254000082a32000040204000081a430000e810300012e1000003ff2600000bd25200020f61000003a3500000bb2530000681050000ba2430002f23600000b92540001e03600002a010200006710500029372000034d2500000b72430000e11020000703040002a010000005b70300027533000009610000020b26000016db2100006310500004460300036260300014ca43000014b2000006b2600000dd260000090b2100014aa2300015b21500003ba5100005b10100028673000011d10000006621500003d6150000a9212000141a54000067a23000162b2100026bf01000022e43000022f210000a621500014cb410002eda21000063a32000015b200000a42520003473300000a325300004810500033c3600000a22410000a12530000a026400004410500017034000009c2320000fc73000005fa2300028b10400009b25200027e21500001210000000934100009925400001f261000022e3200003cf0200003ce42000081b5100022b741000182e100000afa4200009526500032af3000009425300011f20400003d10100004621500001564300009225400003c104000048a3200003b105000012651000080a4000001f2100000952040000df2240001b73400003d226000008b264000033105000022e420000872520000bc1020000ec24000025f20400008525400003a30400012c2050001b010000029d3400000822320000241050000812430000ed1020004073400004077400000221040001f335000007c25400007b2400000af1030002e370500007b2420000147210000782540000a425000030b10200034961000007725300007625200007522400007aa310000081000000732140000722140002c635000024f72000014110000002a22000006e214000103a4300001510500001410500006d2430001aa31300006b21400034c3400002b92040000a51010001a2f3000006a2540000692240000fca140003322050001c32030001c82040000a926000007aa4000029f20500009f10300034b305000067223000044b50000088e4000006426500006323200009610200006224300000c1050003d6a040003116100000225030000081050002ed10000005f2230002aeb01000015a4300005c26500012e61000005925400026be0100005821300024610100000e21500014cb300000572530000cd100000012a51000368340000056251000054252000090102000033b200000cc10100005125300000860400004f25400008e10300004e24100023e10400008c10200004b26400004a2640000b062000022a35000004823200004724200026be400000462520001e175300013220400040d34000003ca300000432540000e8a500000422510001d53020000412540002b42040003832500000c83020000c410200008110100004026500008010300003e25400007d1020002ae701000407303000407b0300007a10200033610400001e2500000481000003a0a400000093010002ce26000005c20300022b10200003925200016320400003824100003cf420000362510003172040002ce2050002ea362000067a4000008e62100007a602000022f310002467120000b01000002ac2030000af10100018870300003026500006810300002f24300002d24200002c24300002b2150000af723000048a1000002a243000029253000164203000067101000090a3000003d7120000a62050003deb2000002724300007aa30000080720000081a200000481010000bc10000032af0100000c100000022e3100029e20400002121400002025400001f22500001e25100001c26400020271200005f1010002a070300013b33000040770300001a2520000d635100030b10300001821200009f10100000871200001625000030b10400001625200001524300022930200037aa500001a2f2000003ce410002ea3020000132250000da3520000122510000bca430002cc3300000471010001f8b400002c42050001b07230000112420000db3300002c336100000f22500000e25200000d2140003d61000000f823000000b2540003836210000753400001a020400000725200000625100006c2140003c6a4000000522300036ca4000025d204000004254000003254000022e40000014b3000008810000003c1020000022140000012430000002130002c333100025720300034b36000031c2600002b036000024f7210002a010400040d35000033ab31000274a41000162b500000a5a2300039b20400008010100003310200017ca4100000a21000035a2040001e321500007a1010002363030000cd7130002ee350000022f410000ad215000058202000096a430000241010002872050000711000000221020001e11020002ac25000002521000015aa4000026bf3200002520300026320500027f2040001f8b210000d420500003b713000068101000063a400003da35000011234000020960300034734000008ea41000014b4000018773200003c5020000cf20400003b6130002e310400028b10200001510200010f26000008ca430002df1040001c43300002b033000015fb5100001410100000f31000018473200015f10100020da5000001210300024035000008e10000005b10200032ae4100020eb520000c4b4300003d60200008850300014cb4200000c1020001c221500037e310000033a3100000810300007aa430002dfb41000022502000088f410002d01030001e63410002cb10400004410200026bf40000071a430001c6a120001b0b020002bc3500001a2e4000017cb510003c624000032aa3100014c100000182e130003836500001a83500000ed6310001b521500029870300001f2140001e20000001e2e3000003d6030001e100000003d61300003d1020002743510001e2f3100003c10100003b1000000893610000e934000034aa5100005fa5400018d2510000c46310002ae1040000eda0300005ba540002be31200021961400000231000034a632000088f320000fe30200032af410002fb3120002861010003ff2040003c42520002581020002a310400033ab410003e831000038c204000022e4100016d7300000c47310000884030000447030000221000001172050002a3102000349632000047a5300027f205000044a4100026bf300001c600000020520400003ce300002743010002e36030002091000002362030002747410001d6a4000021e20400031835000003da54000053206000088f020000141020001273410002ab20300023e1020003af26100024fa5200002e20400003cf300001a133000004b2150001e2e2100033a62500003ba430000833300000af1000000b071400037833000008b205000407b400002552040001417430001222500000b0b5100023e1000002faa4100034a10500033a725000080b420002d621000017eb5000003c50300010e21400002e30100024f62300000810200034410500015ab5000027630300002460300016620500023110200029810000028b10300014623000016f34100023b3610001eca0300024fb41000223b5200013474200001d220000024a240002e360400007a61000017c22400015f65100022b10300012e72400008d330000366a40000162b3000026b40100034aa3200039d20500017ca5100017e10100029f2040000af62300013722000008c30100002240100007aa410000087020002fe35000027d26000007ab500003842430003d220400023b3310002741040002721040000e235000022c36100026e260000100351000014a430003802420001e2f41000012a240000a9204000314203000022f01000080623000008b500001c6a5100026b10300036e2030002cb7030002f235000003cf3200001d3410003c93100000f835100000ca4300009f6230002f4350000008a1400008cb010002fd7300001c6b3200026b40300020e102000150242000362a4000031b1050000e810000008072300003c40300008010000009b21000016db2000014c6500001a240100017e65000024fa010002cc3400000bc10100026bf4300006862300025810300026be210000b33020001e635100015f10300034aa4000015e10400035172000031171000024d2610003003040000b022100006b204000182e2000016d100000133a500000e235100003cf1200021910100024f1020000e8b2100003da4000003bb41000014b2100006872300002250100028c312000014a400002ce2040003d520400004d261000152224000008a500001c1205000258b320001e820300012e7140003f02030002dfb51000185a4000035225200024926000003420300034c350000202b400001e2f3000017cb010001ec1030002196100000312040000086030000b0a510001dab51000022f020000ec20300023e10300010e21300032ab2100019a20400034724200020323000004c2300000e872300038320300012e7200001824030001e110400010826000023110300014110500033a7210000b01010002311040000c463000022b10400001723000017e1000000102040000893510001f8a5000015971300000932100022b1050002721010002ae34100039f3400001a32050001c3205000022f4300014cb5200022310300037f2040003d031000017e7040001073400002f3205000017330000008b1000003c10000000d20400030b10000022310200007c2210000087030001a2f210001c91040000884040001e2f200002cb61500011a2150003836030000cc73200028220400032826400011e1050001bcb5300011d1020002e3102000162a30000219104000323224000322265000321242000024203000190205000274a5200024fa3100020f10300014c00000020e10300004621000021710200030265000020d1030000d23020002cbb500001de24000020da400001e2e4300020f6300001d53520002237200002091010001b210000000e2100002d31050000c220300026b4000000821000001e2f430002021010001e820500020d2500000a33410002cb1010002d62150001b210300010910400020fb310000893100000bc7320000e724100010310400005734000012d30200029b26100007ab410002986540002c23500001f81040000b06100000b07240000cd7140000fc1010000e02200003a12040002ac24000005f1000001e25040000913500000e872100027a34100020e73000038231000023b2400001de23000015fa5100003e20200006b20200026be42000274a420000a573100023624000026620300009f7430001e21020001e11050000246500000671000001c320600024fa4100014ca500000d73040000967320002ef204000022e300001e11010001f87400002e63400001da10300011631400026bf410001e24020001c67100001a420400006371000031b102000141a2100003530200008c7010001da630000274a5100029810200002e351000182f100002f124200006621400015f2140000edb0300007ab31000068620000182f2000000e2120001a2f0100003c4040000722040002ec2150000cc7310001e2f3200000a2120002512400001b620500008c7320002931030001d92600002e62410001ff26000004b2100002e135000015a6030002e12640001c61030002746350002902040001a2e4300021a240000298a540001c910500026be3200007d7420000224040000cc10400007a7320001a2f4300005a3500002fd100000046214000258b4200030bb020002d42240003ee35000028a2250003dd340000021340000383a030000103020002cb70400024c3400002cf2510001c130400011c2130002032400004071000001bc103000044a20000088e41000162a500000b07200000687430001c6a410001b21040001bc73000027410300017d2040001a250400005b1000002721050001c6b120001c6b310000a22400000033010001f33400002bd2540001b52300002bb2520002ba2140000bc10400007ab400002e36050000eda4000005f74100017ea5000005b7430002c63400001e1100000182e420002cb7120002b32540001262140000147400001d03400001532140001a21020000b01030001e2e1000009f741000182f420003322600002741010001a26200002e810300026a22500020da300001a24020001ec7020001561030000293400002d435000003db100000102240001ecb030000ae321000286b410001e2f40000024100000202b5000017e20400023164200003db500003e63010000fc74000029e2520000a51020000972030001273400001a2f3200008e71000003d74300017ea030001825040001c126000024f105000066213000298254000088e1000009610400001734000014ca300000cea500002d310200032ae01000014340000141101000073340000383a210001e2400000209a4000000a2150001ad260000223a520002912240001b434000003c5000000c473000003430300006f330000090104000145205000013205000261203000219a3200003c50100020fb4100020eb4200008c1040001331030001c623100002474100017e10400002273200017c1040000b00000002822240000c4a400000717300002e5a420002727200001e035000003db4000011e1000000821040001a13400000811020000687410000b0b3200007a7100000392040000225000001c6a4200011e10300011d1030000cca5000027821400001473100012ea320001762600001bc702000094330000012743000274b0100016d10300007110400014c73000022310500014426000005b74200015321500024fb3100011a20500026bf2100000c10100007ab300001a020500011726000026720400000c73200026e25200035320300000874300025f2060001902600000671040001ecb130000fc10000028720300016210300010825000010c10300021910300029810300006310400001030400021710500015f10400009000000004471200008d32000007ab510003da3400003c610000020f10500005f1050001f86250000a92050000bf22500020e10500017f26000017c74100008c00000005b10500020d1050001e2e4200005b70500039d20400011720400008800000015a103000159104000088e3000025b2540001202030002091050000ad21400011426000025922100003d7420000323400003517100001e161400020b20400004861000020210500015610400008100000036210000003b7300001c6a320001d735000004810400004710500011e71000004410400007a000000250243000162b2000036f34000024b21400024a26200014c1030001daa5100005b60500000e21400012ea140000053600000df22500003ce400001f8102000088a310000102010000ed10300000a21400024221500003d1050003122030001411040002e8a5400022c2500000b061400019a20300016d33000023d2540003a0b1000002273000003b1040001c6a52000088402000044100000067000000182f400002382520001c96540002372640000e11030003cd2400001827100000331040000012120001a2e3100023326500005f00000012e1020001e21040000a5a4000013310400031420400005b00000001473200003d1000002dd203000024102000289a420001da10500015f25100022a25200033ab0100018240000008062000011e10100011d1040001bca5300022725100002a3210000043100000087420000ce103000226264000217a4000011e10400011d10100030e2100000440000000da3620002222640001b62600000151010000fb3400000c4b5300014c2500003ff20500007aa5000001410400025f205000082a5100027470100016626000021f25400021d2540000121020000792240001a32030001d730400003d0000002e81000001e25020001a2e42000286b010001c61050000032210003b161000000c10400016da4100003c00000003ce310002162250000172000003c66400000da3420003c035000003da50000048a41000008101000182e2300021026500010c10400005fb0200020c2140000e236000036cb100001a2e2100003300000013c33100015a703000362a5000015f61400017c6210000a51000001bc10500016a2040001a2e3000005c204000162a41000205224000044a4000014cb500002f62050001073300001a722000002400000014a73000015fa3200005320400002200000017c6200000884010000af1020001b2102000044b400000a56500002272500001b01050003f72050001fa2340000552230001f92240001a2e4100020fa4100016db5000033c33000003c4020001262610001f62150001886410003183300000150000000a52400001f522400022bb020000087040000140000000b0a520001876100001f02140000120000000e81020001a21040001ef214000088e3100009f1020003d22050001b0a0100014cb400000b062400000c0000001f87210003883500003b53400000080000000103240001e62540000224020001e42650000e110400017e2500000d73050001e02510001df2640001de2410001c6b520001f870300033aa010000f53400000cc60300021710300010a240000088f3000000533000005d210
  | 7 => 0x710000010b20000004a40000001f5100002ab6000001371000002ca40000001210000035e3000002f702000018b60000006f3100001cf5000001c101000028a50000002f31000006f40000018b2000000710400000db4000003260300000610100000da4000002ab30000011703000005103000029100000033a60000001f3200001824200000fe50000022f4300002071300000960400002250400001b103000002f3200001c501000022f5000000a10400000910500000410300000a102000003101000021a5300002fa01000009101000006f3000002cb6000000fa4000002ee02000022e2100001a100000004a3000000462300000210200000ab41000004360000030f40000001b51000006e54000001f40000022e31000008104000022e02000020a64000000b30000034604000006f54000022f4100000810500000ff50000005b30000004330000005100000019a50000019102000010b4000000c60400001ce5000002b730000022f3100002240400001f70300000250400001162100001fa52000000103000014f2000001810000003210000002f60200000650500000474000001624300001ea64000011604000000a6100002bb40000030e2000000150100000972100001061600001da5400001eb50000023703000010b50000001f30000034605000007105000023b6000000610300000ee3000001071600001170600000061200001770300003170400000640300002ee03000000b50000005104000017103000019a40000001e5400002c214000029660000016b62000006b3100001fb40000013a50000006f4300002ab40000002400000001f5400002ca6000002c71500001c40000000b605000016100000035f3000000410400000310400000fe20000030f5000000410500000310500001bb6000002fa60000002103000014f51000001505000009703000006f4100001ce2100000210400001ba25000016101000002403000019712000028603000014f3200002d660000001103000002f5300001ce41000014e32000002e1000002910200000110100000770400001aa4200002b100000035f2000000140300003410000000010100000760400001af4300001cf4100001a504000000b40000000104000009a6000001510300002d604000001f43000016b60000002f52000015a60000012264000017604000031b50000019a53000008730000008a50000007a6000000fb10000011264000006f5000001960200002fa40000018a2000000b205000014101000018a5300001071000002310000000ab51000022e30000018a4000002d100000016603000010253000006400000018b5000000310000000834000000961400001cf53000014e4000000c705000018b40000003b2000001bb2100001310200001b70300002240500000962600000f232000022f32000011a21000014501000017a65000005a4000000ff51000013b50000012705000019a30000004a61000000a2000000ef5100000d24300000a703000014a3000000b66000000ff21000006e42000009b60000033a50000012103000030f30000000b4100000ef2100000c254000001f50000002e42000011103000013714000000a41000033260000009102000013614000014e30000016a5200000db60000013a30000010102000001400000006b41000001e51000006e53000029a60000002e51000028203000004a4100000564300000f101000000a5000000e101000015a52000002f5000000d102000001e42000003b21000004a6000000ff20000029204000022f0200001ce4000002d20400001270600000c103000004653000003651000017204000007102000015100000014a42000008750000035f4000002860400001110000000f501000002642000004626000014f43000014504000002e3100000e50100001c40500001cf42000031b2100000b103000001e5300001760300000ea20000021732000009705000001610000010a3000000b703000013a54000014e01000001a5100000aa40000019612000022e50000001e32000004a5000002fa5000002ef40000004102000020100000002e5200002fb0100002fb3000000064300000ff4000002ca50000019b60000016a40000017713000014e3100002da60000020743000012a15000014f4100000c60300002310200000ee40000001e52000003a51000008253000011a15000004100000014f31000014404000033a30000004b2000001662300002ef03000017a0400001af31000001105000005b50000031b6000002d20500001eb60000019b50000014e2000001e74300002da03000010a6400000010600001120500001d742000032a0400000a103000032a50000007254000009103000013a60000022f30000017704000015621000004b21000000a4300002f23000000b71300000ea43000006f5200000ff4300000524300001c73100000f50400000da5000000ff30000014f5200001eb40000013b5100000e504000006f1200000ca2100000a724000008101000024a60000009100000007b2100000a62400000fe2100000425300001c40200000325100000ee21000000b20000002f1000000370300001b753000006e5000000224200000ba2400000fe3100001071200001570300000ff4100001361200002c74000000ef4100001cf52000002f2100000710300000bb6000001630200000ff3100000f404000008b40000002f4300000970400000610200001371200000e404000001f52000002e4300000510100001ce3200000a10000000fe1000000024300000ef4000000ba05000033a40000004625000003b6000000a713000020606000026a03000022a40000001f13000003b1000001973200001160600001ce52000005a50000001e1300002b330000016a6000001c40400000410100001873000001f100000003103000004760000006502000014f50000001e50000007b60000000b6100000210100001af5100001e10000000ef5300000ee20000004730000029260000019a6000000aa54000009a65000010b30000010a6000001440500000d603000001102000008b60000019b41000017753000002f30000014f4000000fe4000001ae51000000102000002501000034253000008a3100000a340000017605000009b1000001b721000003a6000001b102000008a2400000ca60000006100000033240000006712000000a40000016b4000002960400000171300002c610000026605000008a51000002f40000003a4000000150200000161300001eb21000003721000008b2100001a104000014e4200001672100001fb50000031703000013b60000035e4000002bb6000000c60500003110000001b70500000a603000007a61000013b30000010a50000004b50000022e40000019105000006a43000015a40000005a5200001ae4300000ab52000015723000008740000018105000011a0500000650400003023100002d26000000b100000012100000030f0100002fb61000024604000000a1000000110000002fb21000002100000003a50000014721000004a64000030f32000003a2400002060300002fb50000006e1200000f40500002ee4000000ff32000030e3200000e405000013713000002a5300001770500001710600002f24200002d60500000a623000002f54000002505000006f4200001450000001374200002a740000011605000001a43000004b1000000a72300000640400003172100000ee50000001f41000001504000002e2100001b704000004350000000a51000015240000019b6100002fa30000006f0200001275300000ee43000016105000028660000014e50000011753000002e4100001e72100001cf40000002f5100003510000000a61300000b704000019a3100000472100001e70300001700000000ff10000002f41000002405000019a61000010742000010a40000006f53000001e1200002f101000024100000030e01000001f42000014403000026606000015105000020a0500002fb60000001f1200000140400000b204000013330000032a6000000e73100001410400000d70200002e24300000c10000002ef52000001f02000001b4100002cb5000002c25300001cf2000002bb2100000c71300001071400000f40200002ef32000020605000023b5100000e402000016a50000023a5100002460300001310500002bb3000000661200000d703000014e43000001f5300000b743000030e5000000ff5200000ab5000001961000000ef52000005b40000001612000029603000012101000029253000014000000006e3000000061300001110100000171200002725300002cb3000000ee3200002e10200000fe52000003b4000002d10300002c10200000ee52000015a2100000f403000014400000010106000035f0100001564000000b20300000e50000000fe3000001970200000ab40000023b5000002ab5000001440100000640500002020500000a721000002e20000003b50000030e3000002b10100001560300002060400000f104000015a5000002e50200001171300001200000000e10400000434000002fb4000000d10500001270400003366000002625400000a74300001100000002a101000028a6000000975300000ef5000000b603000029101000001e3000002ef0200000c10200002370400000ef20000014f5300002ef5000002620300002d203000028101000027102000004b6000000fe43000002500000028b50000006e43000002f42000022f40000013a5100001ce1000000874100000061000002bb5000000b102000013b2000001c73000001361000002a10000000f000000008b30000013a2000000140500000ab21000024a5000000e000000026603000013b4000002d603000000100000014f2100002c71000001120300003310000003460300000c000000012703000002e53000026103000010a2000000f50200003260400000771300000e50200002b72100001373000000f40100000673200000810000000572100000e40100002ca20000035e2000001510100000ba60000001e4300000a74000000b00000001160300002c34000000650000002da2500002ca14000024703000006f10000026100000004741000003743000000b1000002ee5000000a10500000772100000ff5300000910600002ba53000019b40000017606000013b6100000273100002525300000a32100002e500000007703000006f5100002aa54000013103000029a24000014f0100000173200000810200000ab60000002402000006e31000028a54000027a0400000b60400000e720000030e40000000712000000a60000001500000030f20000006e5100001210400002070300000ef31000028a21000005a3000002325400000673000000a00000001110400000900000001071300001262400000b70500000710600001cf10000007b50000008330000002f20000008721000000713000025102000002e50000006104000010103000002e3200002410300000ba0400000ab6100000c70300000510500000ef32000019340000023b61000008000000010613000000b60000006e0200000f10200000240400003220400000aa4100000e102000010b6000000d103000004106000022232000003102000019740000022f5100000aa5200000aa6100003062000002e70200000173000000c104000001f10000002105000023103000022f21000035500000028b5200000700000002cb2000001ce20000013a4000001b10000000f503000016b42000006000000006e4000000e400000016a4200000500000002da04000008b50000007100000002e4000000110400002a34000000b10100001fb6000000fe5400002210000002f630000000105000002e5400002826000000ee5400000650100000ff54000006b51000001e02000004b40000015b4200000400000000300000002862100000360300000ef5400001971000001061000001b60500000c621000000a30000028a03000006402000011a03000034606000014f3000002210100000200000000ba03000001e41000006a3100000f50500002ca30000029a0400000cb6000000e505000005b60000006a51000035720000001000000001e40000015b6000002110200000ef1000000250200001cf3000000ab6200000e10300000ee10000009b21000025a64000000000000004750000019b30000024a54000007a5000002250100000240100000ef30000005b2100000d10400003364000000835000001ce3000001c242000017100000000b5100002da05000004b3000000a10100001cf5100000910400002010300000c105000015b4000000140200001cf2100002e100000035e0100001cf4300000b26000001f103000006f3200001ce4300000b10400001071500001473000002361000000b105000008103000001a4100001e103000026604000028100000002e3000002cb4000002960500002250000001d102
  | 8 => 0x231000000f50000000f10000000f32000000e32000000100000000500000000a42000000f43000000504000000e10000000e30000000f40000000f30000000404000000f52000000405000000f31000000e42000000720000000401000000f51000000e21000000e51000000403000000104000000e43000000000000000501000000400000000f53000000f20000000f21000000101000000503000000e54000000f54000000505000000102000000103000000402000000f42000000f41000000e31000000e53000000e40000000e52000000631000000e20000000e50000000e41000000105000000a31000000502
  | _ => 0
def Z_I (s : ℕ) := bar 256 (Sgen 256 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 9 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 9 0 = true := h_4_0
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
theorem h_5_750 : span (Z_I 5) 28 750 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 778 0 = true := (@span_join (Z_I 5) 750 0 28 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750)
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
theorem h_6_1800 : span (Z_I 6) 135 1800 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1935 0 = true := (@span_join (Z_I 6) 1800 0 135 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800)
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
theorem h_7_900 : span (Z_I 7) 140 900 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1040 0 = true := (@span_join (Z_I 7) 900 0 140 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 54 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 54 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373204333976105983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 256 9 (fun x : Fin 6 → Bool => (18373204333976105983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (10 : ℕ).testBit i.val), (fun i : Fin 6 => (0 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373204333976105983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 14]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373204333976105983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_129177__k10

theorem PEqualNP.Outside.V_meta_129177__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373204333976105983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373204333976105983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_129177__k10.upper, PEqualNP.Outside.V_meta_129177__k10.lower⟩
