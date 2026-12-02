import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_128545__k10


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

def rows_I : List ℕ := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 26, 26, 26, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 39, 39, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 4, 5, 12, 36, 4, 5, 11, 13, 25, 37, 4, 11, 38, 42, 5, 11, 27, 43, 4, 5, 12, 36, 38, 46, 54, 4, 5, 11, 13, 37, 38, 4, 11, 12, 13, 25, 42, 44, 56, 5, 11, 12, 13, 25, 27, 43, 45, 57, 11, 12, 27, 42, 43, 46, 58, 4, 11, 12, 13, 38, 42, 44, 46, 62, 5, 11, 12, 13, 27, 43, 45, 46, 4, 25, 52, 56, 5, 25, 27, 57, 27, 54, 58, 11, 25, 27, 59, 4, 5, 12, 36, 52, 54, 60, 4, 5, 13, 25, 37, 52, 4, 38, 52, 54, 62, 5, 27, 54, 12, 25, 27, 56, 57, 58, 60, 11, 25, 27, 42, 56, 58, 59, 62, 4, 12, 13, 25, 44, 52, 56, 60, 62, 5, 12, 13, 25, 27, 45, 57, 60, 12, 27, 46, 54, 58, 60, 62, 11, 13, 25, 27, 59, 62, 4, 36, 37, 38, 42, 44, 52, 56, 5, 36, 37, 43, 45, 57, 36, 38, 42, 43, 46, 54, 58, 11, 37, 38, 42, 43, 59, 5, 36, 37, 38, 43, 45, 46, 54, 12, 36, 42, 43, 44, 45, 46, 56, 57, 58, 60, 11, 13, 25, 37, 42, 43, 44, 45, 56, 57, 59, 11, 13, 37, 38, 42, 43, 44, 45, 46, 59, 62, 36, 52, 54, 56, 57, 58, 60, 25, 37, 52, 56, 57, 59, 38, 42, 52, 54, 56, 58, 59, 62, 27, 43, 54, 57, 58, 59, 5, 36, 37, 45, 52, 54, 57, 60, 37, 38, 52, 54, 59, 62, 13, 25, 37, 44, 45, 52, 56, 57, 59, 60, 62, 27, 43, 45, 46, 54, 57, 58, 59, 60, 62]
def xs_I : List ℕ := [0xa732e8a6d68199054fabc941ae623d047c13e8311cb303c0bcf93d828afec69e05e5f17fffffffffc03f01fffff800fffc07e01f80ff000000e0fc078f0ff0000ff807e03c3f0, 0x2dba01d106fd7024e730c5266c7bf8818e6f08403b526d00837a0596cbe9888a4e1dc207fe003f00fffc001ffc00000fffff8001fff00007f80ff0007f00ffffff00007ffffc00, 0x31cc7b7df891a347b9c32a39f78ccd76f8b6d3ede020dfeffc10ae6f75123537bfe2b5ffffffffff0000001ffc00000ff0000001fffffff8000fffff8000ffff8000007ffc0000, 0x3effb786477e5cf8fe7fdffeb873738b0ffbff77bfffa81913ef57f7bbfffbf8c49d4e27ffffc0000000001ffffffff000000001fffffffffff000000000ffffffffff80000000, 0x3f1fc5e787bf9efec01c13c04041820c0f3d6c7a3dbf6e51c3bf70840224c24008080807ffffffffffffffe00000000000000001ffffffffffffffffffff000000000000000000, 0x3feff9fff7dfff7fff9fe3ff7f7dffefec3e707c3e3c4f61e2346707c3c703830f119047fffffffffffffffffffffffffffffffe00000000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x9f
  | 5 => 0x498
  | 6 => 0x837
  | 7 => 0x40c
  | 8 => 0x36
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xffd5f079fd7420baf95f4a36f95e7d81f8efcf02f8994043f847a1d0f56e221ef3aeb35ef389f5ccf2a4ed74ee4edf56ee0b09deede3191cedd701fbed2d5fd4ed1e669fec6c8ca8eb44ebfaea0e816ce93302f5e83e6f79e5c08f1de4259886e15182c4df520d59dc4e05acdc375d7adc1272fadb03521dd9cb28b3d8b48667d8869003d6c87b09d623ae5bd5335f1ad4e0750cd2a8b0dfd17dda02cf92ef74cf5ccdcccd3b0537cc0c9d96cb132254cb0a8d99cb09fc7fc98f9ef6c88b5381c5b8ecbec58b1091bef22dbbbc6eea46b9be6f41b927824bb8e87975b6ef3f45b63fddfdb4287adbb1d03435af876ea6ad5a0c89a7fd05d9a6fcec0aa5d425a9a5c26f64a5b5f7bda4858a26a44780c1a421b380a382ce44a24a79209921a623990bd72798fd9417957b731a9276da9f90551c868f36147b8e6f45f88d2ce2ae8c8816008ad2b6c3891653898884ede387dfe05d868dc5c7857508b08559c7ce8491627c81b4cdd5817789f981617f9e81522f358096b2d77fdadbe07e5d993b7d86cda47bc787747b02d4f76f03dc386e8a75616b641ddf6b3b7d096984f04a66698cc364ace96164081cb3612c9fce6107cfe05fc60bb25b4e94a25943f11a583eaf6f552e754750d7f57450198ffa4efae5494d46d48c4d2df71b4c4e8b774a29862348bf114747a77880463268263ee955883db3a1c23d258e2c3ad35a8437a6a23e36fb1a7c36f0e8f6361752c3340d715e32ce9b55326925b12fbeb6222613e24e2120803a20c04f121fc1672d1e57e8021b41632418d21406169e2dbf16695c3b14435c9d1353281811b2fc4710f559860e7b212f0b6707b60b4f9a8108e3dee00801fc6c0784236704c9f201042230ab03834b6f008ad7a5
  | 5 => 0xff7b800cff263c42fec372e4feb72b5ffe973ad6fe91b36dfe45128efdb8f38efda6b102fd750e87fd740feafd1dd648fcbd5794fcaf5d6dfc9cea9bfba94b37fb9e4f89faef7facfad78106fa4ad704f9d8416cf9c51bfef9951dbcf97564f0f940936cf8f0510ef8eb4cb4f8e80bdef8b3edbcf816da03f774b7e5f73af1d1f6d57e56f6c8f053f6bf2baef6ad7569f6a0fdc2f6960251f62f4c39f5e64d50f5b875f6f57e8e97f53cea49f53286c6f50cb985f4fbe23df4bf692cf48a3378f4819f1ef46dd449f4665551f4481b6bf420fa99f41aabe9f40782c8f3bebd44f389f5ccf3814dbef34d3daaf342c5e0f3357f25f2baae96f2919f7ff247ece9f216d009f1c202dcf1a1ea04f158d72ef1525860f1424e4af0ed510df0b9deb1f07bd29fefef8f1eefecd43cef4a5066ef45b50cef29b6e3ef2821bfef1c5a60ef08acfceed219bfeeadce09eea82e48ee9c0dc8ee96ddb6ee8731d6ee6bc3f3ee18d2f4ee0b09deedc48e86edba6a43ed6479d8ed0da731ecc257baecab60d0ec8e63bbec7e7dbeec1947bcebe5479aebb9cb41eb7d49e0eb5f029eeadb27c2eac5d449eac3386bea590478ea0cac28e9f6dd2ce9ba2c61e9b82449e9b52cb9e9aab125e99e397ee9994e76e986c0c0e93e5fb5e93302f5e8e16dc5e88bd476e82fc282e8111b12e7cc9810e76b1005e76b0597e71d5d7ae6d5143de6cc8b6ae684f31de6750a2ce65971d7e658aafde632f21fe5b4a529e556d0f9e53798d9e44d2ef0e445a937e3c2d779e3a90739e3911012e343ade2e3272ad8e3263563e300f185e2ad27afe26827cae1fc2403e1c9e93de1aea7abe15024a9e1460ccfe140228be1148d97e0f89fcee081b46ae0211a80e003c82adf5a4bfddef4cfd2dede505edecda1fbde963784de94511ede5aa73bde2a64aade17e8b3dde597eadd731c05dd6ca4addd682094dd1afc3edd09e7e4dce10f04dca59a2fdc59d480dbd49c6ddbbdbcc8dba2d506db891032daeeedf9da9d80a2da945235da01598ed9ef933fd957d1c3d92c3497d8cae662d86fc9d1d82d697bd7d7e206d7cc58edd780442cd6e44b31d66c0396d6612d02d644cdd3d5f75cded5adae2dd57c24aad54bab95d53d0352d51456c7d4bf12fdd49ddcfbd48d553dd43d5e47d3fca9c4d3f533fcd3a52274d3997e5fd37e361bd348cacbd32fd0b8d3205f0fd29754c3d243200dd23d353ad21044fcd1f150b7d180d21ed1782296d165542ad127f125d126168cd10148b5d100b06dd0ae3931d07057c1d06dd740d058f567d03eb546d03c9638cf5df2b9cf5dbddacf489f40cefbb6c9ce825a5ace78ee4dce711089cdc9d679cdbf7321cd94dadccd89d5e8cd7143d3ccc85f79ccb33487ccb28d79cc2e46c0cc0a3a2bcbeddafccbc8221ecb7af948cb15a6afcae59709ca5951bfca093e42c9b72fa1c94e8a37c9036e6cc8d8dde1c87a22bfc86d8a63c84c03b6c8128776c7c9b765c7c588fcc73bca60c7368249c71e84d3c70f506bc6fccfbcc6d12987c6a9bd96c648ecf2c616e469c6073889c5ec7fd2c59bdbe3c575719cc4861cfac43ea28bc42b6783c408e651c3cc98fdc36ba8d2c2fd5093c2c199a5c26862e1c25b2e75c154eb40c0ca36c9c09038c3bff1db33bfd3b3c9bf922e62bf6d189fbf0e94b0befcca9dbe7a4480be052eb5bdf510dfbdf249cfbd8ea745bd245f78bca25fe9bc81cb08bc4f23e4bc1dc9d8bc080674bbc68cc9bb9d09a5bb8bbd9dbb5dc739bb166c83bae0cf67bac4fa00baa63c16ba989bc2ba7a27d5ba75b485ba74ff43b9eb8c52b9e605abb9c71a89b9c4c04db9b05fb0b9a35277b9963229b941ddf4b930a237b8c76090b8a178afb87f74bbb818738db8119aecb80a9650b801bb1db800fe85b7b7ac42b7a75b9db78e9130b6ef3f45b6ae9d21b6ad4e1cb68c7e38b65ab6d1b57fe815b57c1bfeb5514933b5274c55b4f322b8b4b3d77eb48be138b47b23cbb40fb38eb357cba8b28520cab24e8bcbb24ca170b217a5d3b1fd5146b16b3e98b14b2a70b0b111b7b0af3ea9b03cc20eb01a3316b0123c6daffd3010afd4f811af4c5fa0af0ec3daae6ca1bcae2d346aae08a08cadf2dd28ade1c4cfade133b5ad96ebf1ad0df6b2ad058c18accba61bac9b33d3ac86ebbfac837276ac232afbab8108ddab5442e8ab519096ab416f58ab403b59aaf5e8ecaa4f3b76aa4b8fb2aa262bf8a9e91834a9cd3089a9a282f6a99f3e98a99c8286a995807fa9904bafa966f7bca9398feba900d8d1a8a82311a87754eca84e8702a8458d85a82bf80aa80c4555a7edddf3a76b1652a710f951a69cac60a635098fa5fa8a42a5e28d46a5d7b637a5a9881fa54404f1a52f62e9a51303baa4ed2b9ea458b105a44780c1a41fc8efa3f36e62a3f197e4a3ea634ba382ce44a363558aa33c377ba3293723a29f3b1ba28b5007a27f8dd1a25a194ba238c480a1dccd41a1cadd3fa18201c9a10f0d91a10495ffa0a6e98f9f8ee6999f458faf9f14846f9e51303a9e18fd209df4523a9ddefffe9dde89689d759ef99d5b6c099d5090419d3c674a9c95a6779c62579f9c0533569b8a154c99c6767b99aa174c997484cd99522ebf9920d28598927e85986377c29831b05b9815e4b196951a319684559c95f04e5c9599971d958b406495782934954e2c3e953209a0952a4e0594a76b6b94a5da85949448e19481f80f9465f9e69401d1bb9400607693d320b993880d279373b2db930757d19300d18992a91b3992863833927c1d5c925f3d689219b6e891fc42bc91e7a3d391a4c605918bf4dc918649c1916ad143911638dc90ca06199084af79907c34d9903143bf9027a9a58fd45b8d8fc9601c8eb7f61d8e6965238e184b768e0c84eb8ddabd848d88bb488d7aac4a8d2ce2ae8d288a208d08db138d074c458cbeb3828cb533118c8816008c4381c88bb14d2f8b91074f8b8fba418ad43d0f8ac023108a994a7c8a92896a8a8ea9038a68e29c8a4e4e768899a69a888d2ef3882f455c87ed73aa87e6208187db251087cad91087205285871eb7f7870258c8867f1f95865a057a863b28cc8604ccc085528636853a4f148509162e8503717d84ec363a848dfd658466f410845546bc842a4d54838435c8830668cd82e3d9d582d1974982c4e02c8289f17e81dd03cd81c2adf581bf324181533af981341c6e80d0b7447fff389e7ff75b9f7fbc47cb7fb582f27f3fe54f7f1360d47ea009c57e7b32d27e565fa77e1b37557d9633e27d089bf07cd178b47bf8dd597be9bea37b7662287ae35c3d7ab0e88c7a7805a77a46c86479fd967b79eec8c179e7f9a679d0f73579b9f702793176ff78e1657778ac340577f2f00677c747e677927152775cb4e3772525c87709032a76fee85376bd1521763a9d747632e4cf760ebfd375ed9c3a7593619f755e901b750398e974f13f8174ceb08974bc6dfd748a111c745316e673d8b4507369bd07732c53bc72ec301a7285b4167225245771ab5517718a173c71467d2e70f8f3d470f3fb3870db840870a830277024662f70060e096fc9515b6f774dc36f5f4d366f42ee076e8c2c9b6e2ef45f6e0824516dd96a7b6dd495576d70550f6d1d54e36d01cbff6cecf6036cce32f16cccb7626cb210536c9920066c5ac7d66c3e2b8c6c2df0ec6c0d6c8a6ba4cdb66ba31d7c6b7b81fb6b69916d6b53276c6af2707e6adf8b706ab717936a970ab96a623e0d6a36e94b6a0d434269fed0a169fc240f69bd1a0b69829432697c496f696bf77468ed48fc68db008468d17eb668a7ebd56883f5006825473c678933c467807a8e67546240673b4d3a66b054c66639a6f36637fcd065ff4f1365c38b04652d4a9065017b5664bad35f64a890d364a0c3db649b15d7643539c463d893c663c8640d63110e02629e024c629306db627b3b116274030161e6047f619f330a614a23ea614449775ff230df5fb142465f6627345f0d28875ecd82975ecb245e5eb78e165e4832535e2902405e1e4bec5df506225d8f419a5d584fc25cbbabd55cba55c75cafda985c876b805bf6c0075bc8c13b5bb49de25b96f9d45b4e94a25b1aa9f15ae766775ab71a695a866f805a832d8f5a7344f15a63e0885a3f3d0e59e9f94459dc78d8597238d95965ae06595caf9e58ef7bff58d4c7bb58b848c858b4232158a0fb89584e15ad583eaf6f57ad270d577d8f4c575f7723572d86f056ce340355eb81ac55dc3bc955afadda559b3e08555b5fb45514b11654a6aa8c54993074548c54b45488d900547af5f45327e39652faab9e52a172ab5289c67c527f29b15228ca30520e8bfc51dd079351d776d6519a21595183fdcd51356ee751034e5d50f7ff3b50c0f68350913c05508dd399502c3ab85029a7e34fb2e52d4f4382ab4f111e914e7a3c324e3d1bd44e3b55154dee00bd4db397ef4d44133b4d08ade04cdfdefa4ccc35e04cb684fa4ca1f11d4c76f2164c55ebdc4c2a13c24b58bb034b3f8fa14a8f79b34a32d7984984464d48dc8ff648b640bf489f988d482836da47e70c0447a86386478614bc4753b7db4737990c4733a35e4724cac646ff87ca46f93ee646f8a0dd46df53e946d46722469d0c5646918140463363c6451cc17a44eecb1644de58004474fbd6446a0065445d0b7843e3312c43c29a9343be323f43ba969243a52ac7438ff37e4343c328431acc6b429aa2ba427f10ab4278aa4d425f9223424b0ff34244acdd41e3a92441af4ae541a64345419b9a2d415493314148b01f411c273440ebfe2740d1cb1040798afe3f78b33c3f6103b83f548c113f39e5603f10ebf23f0a65d13ef60fe83ef1a87a3ee955883ec208053ea1f2613e6cc43b3e305b793de615153da157233d5792b23d2be4cc3cfa2bc93cf480393ca12c043c7a50673c2ff2043c1636983c005a433bfb2a873bc508df3b2c915f3ad5da203a8a6f413a757c803a6e4ca33a451a7d3a1e08ff3a130d8e39ad5f2139a3404a39938b48392975833921dd713900141e38c05c983874d8a9381e3a7a381c49e1380ab8fd37b8605f37a9ba4c377bc3e83774888b3772c8ac37723792376651053707982e36fb1a7c36dd203236d9a1ca36d5a34f36ab9527368d2f3a365fd28a3646f930361a46af35f7da0935ca79983590017b35109e9034ffde5834d85675349f41b034551142342892ff3414916933d5a8f1338670e13354f8e7333386d332f0c73032ed8d4b32c03a7732b6ef4d329ab0a432819668327b94f13237211c3236eb0e31f1761431bf43c131bc89ad319de4c43169fff7316197f63150c71c313f62c5312fd08f30fbc2a630ddd20d30c6789f302481ca30052e512fdfc4262fcbcdfc2f51123f2f36992e2f16bb802f09d6782ec066c62ead8da32e8823592e6704d12e289b542d707db22d2263842d15e3012c3bdf982c30391c2c2925152c26b13f2c08dfb32ba795bd2b99f9b52b9506492b8e16fe2b8458672b7d78cf2ad1ff6b2ab62ebd2a7eafb62a67c9282a542f8e29ffc17e29ff3064299f8c712971960d295d9f60295d0e4629516376295127b92936d75c28c626f328a5e28828767069282a35c028201cd82816ee0a281614b4280dda4c27c68e1f271e3ad12701dba227010b4326f3bb0426e20a142626aa54261e652425cb7b1625c07fa525b8887a257c24512550b48824971bf9245d0f6c23b8e48e2393b6e9238058ef23577a58234c6eaa231fa9a92268e00c2265f482225dd6a7225ac42721c08cbe21bdbe3c21b7f86421b6a4b0217e74b1214d5f9820e7e57c20c5966d2047d3d6201f9f401f3f68291f02de561e8f30741e386f481e26b64c1e260b411e1d13091de877081db36a791d60d9511cf7a3a01c9cc82d1c7ffae91c6ed1c91c6010291bf593a31bf502891befa9b91bd5a7281bcd36fc1b25317a1a7aa5001a7631b01a30d5a119e1ba1619d251b219c7c7e019c2479c19a870c7199039a5191ba0e01914f75318c8b6d218b3a3261811810817b7586917b651ca1784d35516b9b60516a0f568169dc0281690f2a5166cb4ba15eccaee15e4732a15d3921315a3bb4215785e541542510c150a805d14abeb7f147486ec1471d51d146540ec1453a6d514459adb13defbf013ab6372134331bd12d153c712c06669125c0f0a123c60bc122aaa77121e32d011f37f0a11b2fc4711596f5a11280bc9112346fd10e0d00210d328b410c5681a10afbbd410abf00c1089ee93107c4f2d106cc1e7102345fc101bce731017d1401007235e0feb09570fe27e470ef302e70ef2cf5f0ec50a670eb2b4330e7ca28b0e55aa020e12d9220e0ed48d0dc0d52b0d5cdcb40d51371a0c4f406e0bcc19320bbd28660bad1e500b5592af0b40b8840ab38d860aa9754b0a7c060709d37f7f093039ac0914d6c908eb198407da454f07cf49de078a4ccf06f239be06d118f2065017a00649cec806406d79062459580589e1360574123a04eaa7a704b7a34904ab2ba20494f324048e251f0415812b0409098403bbe64b0397864803834b6f033cb4a6031d79f40312bcc502fd7f8202bb3a3f029a9288029492c50278022901d5e00b0150315300140f4f00019e43
  | 6 => 0xfffc47bbffdf4da2ffa9b67aff9c1d6fff809ea0ff5c920bff4032dcff17afcafefddc88fef9fb51feee7341fed60414fecbdedffe67fe8ffe4fdee1fe4f4561fe3ec4c2fdf82f68fddbfcb5fdbdc5cdfd94c4f8fd5ccc12fd58ece3fd46641afd1dd648fd1d1387fcbd5794fca441fcfc8fe4b3fc7622e6fc75aebafc56caa1fc549224fc492ca8fc3f48edfc2b415efc178c03fbe919f7fbb1dbb3fb956677fb519106fb3dc759fb17e0dcfad78106fad662b4fab19234fa8e2240fa8285dafa81a815fa70dcb3fa4f279cfa3aeebafa2e8db4fa0cf856f9fdbb30f9ca5179f9937780f9932916f977260ff970f045f9693c49f964eed9f9645dbff9490af3f8f0510ef8ee33c3f8eba67df8c7c97cf8c35807f86c16e6f84de9fef84c0bacf7edc8c2f74bbe1df71ef0ddf70b1891f6dda3d3f6d11daaf6b9c76df670451ef668f673f666dd5ff65a4024f62f0af6f613f185f5fea9def5d8f4f9f5d68a43f5c641eff5a07d70f5979d9af53286c6f4d56950f4d5663af497806af48f3b03f48a3378f46dd449f45fa75df4481b6bf42f1932f4273d80f414eb4df39abeedf38af17bf3851b62f34f8c4df2f98377f2f305a4f2bf707ff2be90b6f24f227df24a120cf244482cf233ac06f22997e3f21b4c1df1efc9dcf19c920ef191ef94f17b6c13f158d72ef158685bf1572e57f09eb7cbf07ddbdaf06d8e73f03ab595f010963ceff4b7c9efe9c4e4efdc7622efd422e8efaecdb7ef96ebb6ef7ad018ef735ea2ef5a5e54ef54065def3c84a9ef3c363fef29b6e3ef1cdd85eeea2ab7eee61e27eec16d8aeebf3f2eeeb01f19eea0e1f3ee96ddb6ee7ecb26ee7abb67ee6c0518ee5e98c9edf893f6edc75723edb6944bedaaa071ed5130abed3de432ed3d1d3eed197269ecf110c1ece88a09ecc677e5ecab60d0ec90f5ecec9064d2ec82fa17ec80c68cec78cd92ec0770ddeba8ac85eb7d49e0eb6acb6deb5cee30eb535665eb4a4488eafd03daeadb27c2ead69d53ead40336eaa5d667ea96e5f7ea86b3a6ea65f433ea34d1fde9ef4e3ae9ded618e9ad0eb1e95e167ce909bb12e900eab6e8fd371be8c126c7e8bbf45ee879a435e851b413e8457a98e818d081e7d2a50ce78c950ce7625f0ce7620b6ee724793ce6e1b0fae6aaba91e6a7422fe692801de6750a2ce6551949e63fb8d1e61d0fa5e5e1c23ae569fdb3e54feb29e549a085e4fc667de4d83cd9e4cb62e0e4a9676ae48f2b50e46f3f7fe43bd2d4e4036997e3fee924e3de9406e3da3f67e3a0948ee391a935e3713e38e36c8af6e364944de3274ff1e309d23be2e5c82ae2a16d29e2942772e2485cc6e1df9709e1938779e15a0cd8e146f7d5e12df101e112afaae0d75d1be097d335e0604e92e02a9575e00b8460dfed8bb3dfd9439fdf9e5a00df8d1249df7421d1df38e4ecdf33c59cdf15c1e4df016e0ddec6ebb0deb90723deb7ae8adea9dc4cdea3e876de9f60e4de9bc8bfde955502de93c738de66de3ddde54c20ddce72bedda04485dd7b153add731c05dd69069ddd5c3646dd557466dd3b7014dd30c786dd07dd58dcdcdbdedccd23eedcb94f9cdc8be7cbdc57db7adc5330b1dc32f7f6dc318c69dc28272edc1068fedc0bdefcdbfe2672dbf2e822dbd749b1dbb46dc9db73bac7db5e9d35db53e8a1db44d794daf30848dad42356da972f6dda635131da5190f4da41a589da0d55c0da047cc4d9f8af26d9a7f64dd987616fd96e3576d958bcc9d934e526d91a4b61d8cc87aed8a99829d8a81734d8903cc9d875a798d866e2dcd80f1f96d7d69957d7cc58edd7a50d18d788df93d747c67ed745c642d743efc4d7347739d7040566d6deb9fed6b5ad6ad6a55cded698c018d6931488d6757e50d67294d3d6612d02d6576719d6568568d5f192fbd5d1e5b1d5c82a4ad5ac712bd51d351fd505910dd4dcd2c5d45644ced41cd0a4d41058fdd40feb66d4022fd9d3f62999d3e8b59cd3e83f49d3c32a5ad3afdbeed3a38848d37b60e4d3569c88d33eef82d2f52363d2a1e201d24d5486d1d8c32ed195859ed180d21ed16b5500d136ac73d130e148d11b065dd0eacc99d0a201bdd07057c1d031d2eed01ebf02cfe9a44acfe92f18cfe7fe57cfe459dbcfcf6856cfb4af7fcf96c7e0cf8b1b39cf829806cf470cfacf3b05bccf332556cef07ef2cee074dccec8dd89cebe853bceaa850ccea68b32cea4d97cce57fbd6ce51245dce4d54a1ce3bbae7ce1c631dce076e18cd71c472cd4319e4cd24283fcd18ce5bcd054379ccfc6f2ccc917596cc820621cc6c2ac7cc0a3a2bcbf433adcbdf9c89cb5b1dfccb49ae6dcb448e95cb3821facb35bda5cb34b790cb02a06aca607e4cca3e9769c9f77ca8c9d6ad7cc9d4bf50c9cc6b7cc9836e2cc97e5875c942a63cc9329d32c923e6e3c9161a61c8ebeefdc8dd9844c88fe8aec88bdc5fc87ca5e5c8615efdc7f83265c7d44fefc7c588fcc79a2c31c77c0763c772f5fec75c7cd5c748d7b7c73c6010c738f716c7257899c7209a0fc716f269c6e3e48cc6d12987c659afb1c6532969c630811ac616e469c6165270c6140032c60543b4c5fb2fb1c5d38c50c5ce753cc5cde914c5ae010ec58e5efcc574f883c56abab5c54e9a9cc54688ecc52f0e71c5093697c487bcb2c46890bcc4305fd3c4227e70c41c5df9c3d70759c3b255f1c39b332ec3805c52c36ce2f0c355bc19c3366f11c326b36dc2d7479cc27b126fc2664c75c253bcbac24476d7c202565ac1df013dc1b58259c1901d69c16d6ebac0dd2eeac0d512d8c0cd042ac0bccf20c0b5bfc7c0b45760c09466eac07ae200c05b32f3c0342642c02180ccc01f829cc0110b62c0078af1bffecaeebff244ccbfdcd8f5bfb7a875bf901ea4bf493fefbf332fd0bf19fa64becc87e2bec47080bec03e3dbea41d78be8a5d12be2694efbe127af0be0885f3bde4e14abde32864bdc2b677bd9da9f5bd892809bd2f9af2bd237d9bbd209459bd1042adbcf8c0f9bcf8728fbccff1dcbcc9a738bc8e7dc2bc81cb08bc6e28f7bc6d7989bc080674bbca9175bbbf9604bbb0dfb5bb98ad58bb3fcb8abb387861bb0ebd97baf84947bae27740bad9505fbaa80e76ba9753cbba710fd7ba563bcbba54b0a8ba3968b1ba2c3947b9d4a98fb9c7474db9ba73feb9ac5d5ab99bf613b9963229b970e8eeb95f9dbcb94a4d2db934c902b92736c4b91ec008b8ecd640b8e4d507b8d90fc5b8ce9414b8a2a8f6b88ca6f4b839b7b0b833db7eb826533fb7e3d180b7e05545b7c60d3cb724acf8b6dced23b6d68da8b68c7e38b684deebb67c59aab65ab6d1b658c0adb63a419db63631b5b623ef29b6185095b59d6132b58ee15cb57a81d2b56e8bf9b52f5badb4e0b58cb4dc3cf9b4d1bba7b4d16fa9b4ae989fb46f6a2db46724d2b43c8b60b42f4d8bb4230f24b4109e94b40fb38eb4010be0b3e66504b3e3a992b3ceecdcb3b1931cb37dd2f0b36c7f28b36bcc37b36179f4b316886db30e9fabb28a390fb24b67a0b23f741fb23c038db21d1776b2173620b1db84d9b1b58167b17af558b178ef52b16ee995b16d8f35b147fc56b0f0ae1bb0e98359b0e67196b0af3ea9b0aef2dfb097605fb08bdf03b06c7587b06b9e11b064443bb05063c2b0487b09b02aa2c7aff5ae4bafde67a2afb8889caf8880a9af4b3539af070c31aec7cd31ae7a479fae66e58bae413f3aae3f50d7ae3d6186ae35b41dae131b3bae0e7e53add68c1badd339b5adcfe04cadb56829ada6b1daad6f7012ad61f455ad4fee5bad37a23cad0cb72face3349daccd4df4ac83cedfac5efab8ac41127fac25c16dac243f65ac213326abfe8be5abfde1c0abd64b81ababb8daab7d7455ab5bbfa2ab59e388ab519096ab4a0407ab4547e6ab37073dab238efbab0996bcaafae06daae4c932aaaf0cc3aaa0ee9baa87dc6eaa50b40baa2efb7faa1ccd5aaa0f6d01a9e4ba9da9c329f1a9ba62c2a9a860bda98cf554a98c018ea9853cafa96f039da96648b0a96266d7a95cbb47a91b0e1aa9158c51a90bbdeda87754eca8767d33a7b93a08a7a8b48ea764329da72ef9a8a72b0c30a6d687b1a6cf832ea6c741cea6bc14e7a69d9766a67eab9ca6770473a6762ad5a624e02fa616524fa5fb7548a5ee72c6a58774cba5777c37a5683f11a54c50a8a52f9e9ba4f315e5a4cbfc11a498d50ea470bfaca461b444a4480b27a447e428a41b7061a41687f9a412e99ba3fa8807a3ec317aa3b86ddfa3b50afba363558aa33d0848a2cecdfba2c9a5a3a2b5c458a2b1a516a2ae009aa2990f15a29545e7a2696598a22074eca1cc27b6a1c98e15a1bb7fdba1b265e9a167182ea15a7c31a154c603a102217ba0c98105a0b2a3e5a0a3ed96a09b7725a065de7ba03f4de39ffb96ae9ff955079feb77e69fad1fb69f90836c9f74a37f9f6542379f6201d09f5ff2ef9f1a08dd9ed906c29ebbe94d9ea57f4c9e4cc3959e4950a39e44c85e9e24c4bb9e1b5a3f9df3b3e59de6dc5a9dde89689db495ed9da8a53e9da18aff9d6fa1379d44ba3c9d3efd4a9d3c674a9d341c0d9d0715ef9ce3f2c19cd4ec129cd1b9f09ccea14f9cbe4f549cb970ca9ca9c62c9c9d8b799c48d8339c47ff349c2d35559c23adb89c1a18af9c0d60ad9bef5fa99be9b4199bab160a9b9337719b633c819b4d3d8b9b47e2789b4791fb9ae092ef9ac829569aa6ba209a753f489a5a2c249a02aca699c6767b99c47d8a999fd50f9995ff679966e4bf9951a6f3994a17199914219398ebf02c9893698b98909c20987ca2689856a5079853d33698535334984aee33983d7b1b98113b2797f31bbb97ec937597e444eb97995364978791a49760732b9710255796f5f6e796c6681296957833965ebd17965873f5964e9682963b7eef9602a75695f05a2c95f04e5c95e7981e954e2c3e953d5afc9538737e953209a0951db0a8950e1d9694dd6fb894d32eb994afa1a5947f291894376a83942ec92d93b23ec093a6d5a9938675df936a16b0934a9828934488bf93039a2692eb278b92cfcf7392c871ad92b0240792a91968929197b49291494a927c1d5c92782df192627df3925f80679252ab4391e878ec91d6427e91475e029118ee1290f0efa190ca53e090b1bd8d909f57d5909ec6bb90551995900f9b6f8ff150918fdcae7f8fd45b8d8f67e6e28f4613ef8f2c9e148f0aa7658f05e8db8ed4f8068e6254178e4d43e38e45f4e88e42fbd28e32d5e88e2b7a1e8e25f94a8e0972498dfdd8618de531ce8ddf863e8db638688da807f08da6eae38d93201d8d9194ee8d30dd128d288a208cea86328cc490b98cb533118c6015fc8c41d3df8c271f9b8c0aa0a88be48efe8ba7a3378b91074f8b90a5478b8aabc38b7f5a478b3960618b33b4d18b2cedbf8b27b8178b20edbd8aff7eed8ae180a78ab761ca8ab1cf038a85e3888a7fded08a798c478a31d55e8a064ca089b6cc71898055b4897fae18896e09038961173c88ed95e888cafd8988adb794887da168886efe55886707f187f9026c87f5c69c87ecf5ef87ec7c3a87e6208187e43e5b87d9cd50879b16688783077b875e55df8730cb91871bda0c870c21ea86f8f44a86c19a81869eff63869ce7868669ffcc864d037e864a94208649f524864491c086187f3386136eb185ebdecb85e93a7d85dc1e5c85d1819185b316a7859a2731858e8506857b22108578205d85714c9385686ec18566b796853b23ef853a4f148529ceb684fcd78e84cb75f384b0511f8497b8ec844296118400794483f3c4ff83e393e583e02b79837e9298837e20c5837bffc3836fb97a830ab5c1830668cd82e3d9d582d9ea3b82d1974982a78fb28298794982637671822b70358218119481b60b01818f73b481831ce78173c8d7816dcf6c8166bdb88157c5f08128677080e26d8a80dcc1fa80caca2b80a8822e80446bef803febdb800148fb7ffbbe457fd372707fa93bf77fa843bc7f53397d7f28a1777f0fdc8a7e73f13a7e5bba187e59c8697e1ef8be7e1b37557daf14327d4b62997cfd09587ce3b6417ce159c27cd69e2d7c8409817c6f5e6c7c5f6b0a7bfeec567bf1f06d7bd7e55a7b92c86b7b88585b7b7a8eba7b58dfb77b3963e47b3511ae7b337fb17aed1be77ae35c3d7ab7ddb67a7ed0387a31abc97a2e074d7a26bf027a1915c879ef643679c81d7a79a42d4e799287d17990e88d7985bba6793fd194793a12e07909c8a17901f40f78dfcb4b78ac34057896ebc2786f195a784122f67834cbd87831e5d0780940d677c753b6776df2827764fe71774b3ca4770cee7276f782a776e5172076d1c8a176cf8ee376bd15217699609f7682149e765622a276296f4d7601d9c075aae0f475a4cb6e759874ba759704bd755d6f69753601047506533174edf20d74b422c0749b07ff74741b88743e5607742422f073d8b45073cbc83a73c805e773af690b7369bacc7343b11b7311400e72fee0db72eed6c572c798ae72bc2ae9728c3d40726343d27241f48f71ec1faf71b59a4971a6376871a3b3d9719ff84d7182b35971386cf57132234f712633b97113782b70f3af0370a9ea9270a83027707e3cac707d14857075972e707200a8704690cc702a6e2e70060e096ffd4f526ff383e46fd0bcae6fafb8b66f8249e46f5f4d366f2f30746f1760bf6f12b71b6f121fb56f1102536eb45f6e6e6ee0356e6029e66e2832006dd872786d9497246d93aa746d91d0156d8ed9596d792e176d7060df6d43b6c86d4019d26d3ed7896cf5982a6ce9d2e86cb84a666c8e24496c7bcd636c74ca306c6fc0e66c4f35416c3e2b8c6c35e9176bff2fcb6bab41836baaab7d6b78e4166b5d10dd6b58f2bd6b5739a06b4ac1f96b2b39cb6b2674796b1e3acb6b067c926b03e87e6adf8b706ac5208c6ac48f726a6c05746a6b2e3e6a6a90ff6a48786069fded0769ed888569dc4afd69bf4475699f882a696c9e8f692de0d3692d8cde691f4f9769179880690525ae68c5610868adb8596862f67068531d7c6852363868256d8c682522616822053d67e7dffa67aefb1e67834b6e6780b9da6768b9a66732fb2f670fd82766c1cb63669bd247667f9264663fe52b661292576609472d65e25aca65d6481365d57fb665cd6bee65cabe89658978fc655f8cf165557bbc6543cdf4651326d065105ec364cc61a76487a5fc6447ae0b643029ed6401cb2c63e294d163c6a01563ab6c6e63578631631f6b676315ad7262ed1e8b62d9ecf862b3bb84629e024c629306db6271f537623264a861ffe58361d6f6cb61b30dac61684bb96106d47860ff9b0160fc738b60e11def60c2d592606fbddb601eba436019cf645ff230df5fef05085fe70ea45fd6d9375f927ece5f8e37785f79091f5f6de7205f219d1b5f0d28875eeddb2d5ecfd0af5ec0c0325eb71f4d5eb6705f5eb0d2445ead2bf15e08869d5de9c7215dc29c8b5da6876e5d9582315d673a2f5d584fc25d3598ad5d02503f5cf466975ccff35f5cc3eded5cb4b0c75c9755895c892f3c5c24ad925c0fa7bb5bc29cc45bb89cad5bb824fe5b921e805b7c8da05b7274b85b60322c5b5198395b04df955b0448db5afee37f5aeffc625ab71a695ab21b335a3f3d0e5a1b3fb15a02d35659e9f94459c7be5559afc2df597a10ad597902345970bd04594ce1975930c2b6592d162059139be3590b2fdf58a30c68589dbcf7588e806e588182cf585cc8ad583b9660583150045790de2357814fae576f6e44572d3b99572942aa5706a62757035da156c2f3cc56a9d23856a8a82a5684773756590b58564a65765628d98c5603d23355e9e6c255bb37ec559b3e085588c09f556c492b5556f9385512e49e550a504454f1585f54a6aa8c5488d900547c4461545387a55404103453cb326e53c4708e539a2bb6538db1a1537228ed536fb95c536e52c852fcb6ad52a08891527f29b1526e002b525a948f52598e0252221613521ce03c51dd079351bf7256518ac72851786321516f6ae95145ab075144af62514287aa513acee8512b9f2651062b955105c25950f8025050c266e050bfd8475096268b508dd3995069c91050503e0f502544d84fd252c94fc129a94fb1ec834fa2a3174f3f008d4f2b5e8c4f27ff084f1f8edc4f1ab0524ee4a3c04ed4b8c04ea18c194e9ea9da4e98fe4a4e78a2064e65aeed4e5f15f44e021b514df18de54dc889904db6c2a64db2c0364d9a63774d9141ad4d87f0a54d832d814d7aea2d4d74aa994d24a9924d1a1fc04d187b6d4d149f7c4cf769084cc581904c6df8c04c6a9f5c4c03b99f4ba513934ba48f544ba094b54b97ba8b4b4bceed4b0e7ba14b09b0494afe72974adc1f384ad72b354ac540f64a85665c4a6c59834a51703b4a5036e54a4dd2fd4a266d144a13f78d4a12847049f018084936cb0a48dc87d648cab63448afd60a489f988d489cb4f748655fc84856461148310fe2482836da480481c647fe435f47ea439d47e3f20a47c6072747c36ce447b798cc47a5feb5479a4aa1478614bc477397534750c361472c754646fa0d8846f4c02e46d91be0463363c64626f7374623aba74619a853460ad76345d7effe458eb89c457d025745708ab04558792b4529b135451cc17a450a58f044f88eff44f2d73c44f288d244eecb1644abc73a44a9d90e44766a4044759edd4474fbd64407b6f04403c342440213b443f900a143eb248443dc467343a52ac7436107be433d6137433961bf42d36d1542cbee3442be8224426f45ef425f97f14246b76541d3605641b8fe4a41add2c141a4b9cd419b9a2d418442374153b4124152be564148b01f411f8edd411a6a1e40c19afe40852c61400d5d873fa1995a3f92e30b3f1e71123f10ebf23eff8fd63eb247fe3ea93c093ea032c83e9310643e6cc43b3e59cf323dfbcd2b3df4e08a3dce5de73dcd8f3d3d9666da3d8b6b693d88f79f3d742c563d70b9073d3b76293d2be4cc3d25d75f3d1990953d049c303d044dc63ce9494b3cdacbcf3c7803553c17b06a3bd6a7273b8628983b629b843b4fd92e3b4685443b3bd4d03b2c9d2f3aea956d3adca4af3aaba4833a6538623a587c593a4a60993a457de33a1e08ff39fca1ee39d97ee639bb6c1b39a5bcf839a3404a399c26a83933145f38f539bc38dc391638d7c6eb38c66a1a38c2b8e238b372ff38af3b533872c3b3384a7a0538276a8e382496123802071a37efc48e37e07cff3772c8ac37723792370e3e2b36d5a34f369fab33366fd1d4366514a5364fd76235ff1acc35c875fe35b7e73735b790fe35b6c54a359abc933599bfb235428519352b5589351d4a7834ec90c334c80b1a347dd29c346603af3451ff7e344ffa12344602ac3431f278342e4c07340ca61d339e971a3339649a333386d332cd2815329b26fa329a5659325742d7321aca473209834431f8343b31e40b52318c88a831517368310b4b7330f908e730f8e81b30f1c66730ee580d30ea668a30c7666c30c537f330b36de03093a29630702e2d305a880f300faf79300189822fdfe5162fb865f12f8dbc302f813d8e2f5e48e02f51123f2ef8edba2ef0a76e2ef030512ee5b8522edaf6f62ed09df42ec066c62e81cbbd2e3693b22e3509642e3051be2e29d8eb2e0e2ac82dd90f042dca614a2da34af42d0ee5382cd56c212cbf4a7e2c93ef902c92eb512c6d0e942c6677b82c42a8f32c3bdf982c3a63c32c32b5ca2c0645a12c03175d2bfc4b142bfa9ff32bfa69752bdb42662bc4559a2bb175782b8ff8f22b7442452b287a672aefc00f2aef59aa2aad614c2a9325582a8d49b62a7f9abc2a5a84e22a11839329fec2be29fbf64729f6e25829d0761c29cb906429ac7c2c299ce6ef298c9a8b2981a41e297ed91428f6e19528d0e67c2884deab285f116a2843be1c27dfccaa27dc8b5d27d3f70327c02c2e27b8ad3627a19bfe279a735027780fa7276d03ce275faa43274e3e7226f64ce426e262e826ddef9826d3a5a326beeb4a26bbb698269f958f26951dc5268d53b0262efd462626aa54261cc92c261904fd25c65d6c259a44ce2536c959252ea02825243b4e24ab2f1324a886bb24a2bce12490287e247d7a7b2479d5ff2464e47a243f03e3243780952431d505240776f023825acd2357f5b323577a58230f4e3f230e0e7922ef232622a4ea4c22980cf1227e794a227c0ec822505a3421f887d621e9359b21e4571121e01c3c21c8dfb021c08cbe215c58d12116e66b210cc22820ff4eb920f2182a20d689601ffdb8b51ff4e9fc1fd162ff1fd02ccd1fcbb76f1fb5295d1fa488c71f7aba151f4373971f379f7f1f0c499a1ee0eedc1ecfa1c51e8762471e7f6ce51e7c14971e5c49dd1e386f481e182c2e1de540291d831a581d62b5e21d5f040d1d4935111d1779bc1d0c84461d07849e1ce77db41cda097b1ccd44fc1cbbfa741cb16d941ca9b7e81ca9409b1c8b51d01c83db2a1c455b961c19935d1c193be41be1b90c1bd39b781bbe57a11bb078701b9fbb771b821a671b7fd3dd1b797cc91b77713f1b2d8d9d1b1eeff51ae700ad1ad4b7bd1abd67ea1a95c8141a3990411a1ee34f19d251b219c5501019c2479c191cfcc21911fa0619080b3d19009d9318f9de7918b4bd6f18a928de184d831117f357f417d3ffaf17bc7dfb17bc2f9117b1342017a8766c178dbed4178d643a17636a571725cdf1171d18f2170158101698d0be167f968916788d48163390611608ec0215e4732a15ba7faf15b9578815ae5a3615712304154d95f01542510c153495a215105e24150cffb114da52f214b6fcf01493c0e314927a7014714fe3146540ec144865a7142b55cc13e5e43413cf2dc513b03dda137372651356200f134331bd130339ef12d4f6b712c2c15712b6fb5c12af6b2512aca3e2128914d7128454a4127ff9cb12767d07122aaa77121e32d011b2fc4711ac400411ab3606117cbc8f117ca8a11172e2c8115985991153bf511146cda211404d9910ef59bc10c573ea10befc9210afbbd4109535c0107d346c106d5423105c3fc910529e5e100b056e10074b480feb09570fe337540fd5e0e70fd547ae0fb90d660fac2c650fa4728e0f8745ff0f5d6a530f5442d60f17f3fb0f15f04f0f1014ad0f0826890f0250700edd4fd90ea53a1a0e79ad4f0e5b8f9d0e4168b10e2beb610e0f65820defd8870dd162ff0dc041490d53b1730d4a75980d3c42bc0d36cbfd0d0f24a20cd1d7610cc36b8f0c83fc430c317e6c0bf6c7d30bcddbe20bb1f92b0b7d19be0b6394150b60ba8f0b1eb0d20b1420c40aee25400ab96b4d0a928f8c0a91bebf0a8050c60a69e5610a4976cd09f5720709dbcdd709c4d7d109b384e709a754af09a7064509841bfa0967e5af095a23b3093c1dd809376dd50933c959091ed7d408fca0f608271152082589f807f034e007da454f07cd88b307c37c73079d56f6078fb62c07478be10743f5c206fb34d806ea2d4206e0f14806c77996069b22b00667220805ac00de05a51d74058f8d1f0589e13604d32a0304ca7a7b04c61cb004c02246047e1fc4047a490a04786e71047851560476a5c90413f6430409098403e3e6f903c2afa603bb509b03b54a1e03910d2b038dc05f038cdeae037a7028033c21af02df973002a4548002a37d3202a045f5029af725029acc7e024e0eae023d751202316b60022981c70227ef9f02256e9702132c0b020c36620205e54f01e7c38201da8b9501c3686e01a3e41a019a44b3018f4942018c9e140179aaa30176e90b0134388b010ca13e00e732c100d9e18e0094593c0090c8f30061e1cb004897ee0004e55e
  | 7 => 0xffbe82a7ff5c920bff468b8dff42ddb8fead75dcfe9c064dfe96e675fe8a79dafe881585fe6a3634fd90ef49fd5ccc12fd1ec35cfcd0b055fc8fe4b3fc763ec3fc7622e6fc687241fbe2408efaec8411face5f43fac54ddefaaed4b5fa8b4ef6f9a52cfff9693c49f9579b94f8f0510ef75153e4f6ed8b0ef6d11daaf688c6f1f5cd6a4ff5b8a455f5a6149af596ceb7f5748e5df531591df52b8ac7f507da39f4da0977f48a3378f4276ab8f41dbd16f40f2700f2ebbc7df2e27684f29b97cff26c5244f21edfc2f216c860f212961df1358044f10a2080f0f001d5f0db7fe9f02249bcf01bff18efe0d5a2ef96ebb6ef735ea2ef1ce955eef7ac26ee4aa127ee3aacbfee34cf20ede9ababedabb841eda893abed27016fed0ccbdeece88a09ecc340ceecb30508ec9ca50debf500d6eb90c9feeb86335eeb78ab1feb362960ead4f28aea7704d8ea285ea9e9ceb18ae96aa875e9501fb8e8e1393ce8c0e3d9e85791dae846ba6be82e94d9e81e7164e800f07fe7c1c20de78ee340e762f674e75363c0e72144bce6b3d1d4e5dc90efe59dbf80e5698e00e549a085e507d947e44305fbe43bdb39e438c976e3e9b83fe3becd67e3b69c1be39ad2e9e30ae07ce2596411e21a2511e1df9709e1b93d6be193971ae165731be160d633e11896b5e0f909bae089fa1cdfb15298df78b222df738b06df150f98deac3b68deaac7cbdea3e876de9c5be7de75e6dbddf3467bdd81535fdd6f253add5c3646dcfab89ddcb4beb7dcaf1327dc6d65fadc67e431dc5e15cddc318c69dbc8d513db0b91e8da972f6dda815188da28df91da21db0eda1999aeda095123d9e57e21d968aa2fd8d9ccabd8d7b070d881f67bd875a798d85530a0d81e53f1d7b40c24d7a5afd7d79a6307d765417bd748d9a1d747c67ed73e895ad7028451d6b5ad6ad6568568d62125dbd6081c38d5bbbd78d572ccccd4dcd2c5d45644ced41bd8e5d3f64576d3b8365bd3b19f80d3a38848d34dee8ed2cd5a56d2b79a17d26c60bdd235a6fcd195859ed1771c9bd1460bc5d1010713d08673edcfefe359cf9a5714cf760598cf6c708fcec503e3ce0a1312ce076e18cd18ce5bcd16d56acd118534ccf22cefcce85747ccdaab3bcc9c6ef9cc667973cc3e480ccbcefa48cb3eeb55cb369ccbcb35bda5cab2cb0bca627d37c9d4bf50c9b114f7c98dd6cfc954ff36c9329d32c923e6e3c8700888c8607576c7d180f8c789c263c781210dc6d8cdbfc6bc6e90c5d28a0fc5b4d5d3c570cb9ec564a615c4fd16ddc4c29fcec4434781c432a57cc41cabc0c3cf02f2c364bb25c32f065fc326b36dc2d57bb6c25840bbc24476d7c231b4d7c22d51e2c13789aec131de1ec0e577fdc0078af1bf901ea4bf4ef244bf36e6debe7a0ff7be73459dbe412493be33d887be32570dbe09b9aabdd83b68bd9da9f5bd9b63efbd842d3ebd2f9af2bd0f23fabd092451bcd2ad94bcb36f1cbbca9175bb481e7cbb3ed41abb36963bbae27740bad55f5bba563bcbba13f261b9ef3f66b99cec00b99c4d04b970e8eeb96ad713b91ec008b91b13a3b9056e87b8ec7f11b7ea10ccb7c60d3cb7461cdfb6ef9a56b6d078a5b6b871f3b63631b5b62c421bb623ef29b5f9e792b5ead129b50862e1b434c56ab42f19dab41d220bb4109e94b3fada0eb396c3cfb39243bbb3738735b36179f4b353a0dbb325ca50b2fb93d7b27af957b2402b0cb1ae11f8b16d8f35b1016c12b09dba79afd66161afc1b64caf2a3d3aaedab03baec7cd31ae0e7e53add12818ad4fbf85ad1a755aacf6852eace3406dacb390d8ac8c6ac0ac5c2081ac544befac32232babfe8be5abef4aefab5b98b6ab59e388ab519096ab3bfe32aa2abef8aa242081aa0f6d01a9ebb87fa9a860bda99c199fa97bc72da96266d7a95cbb47a9387715a8fd38d4a8f7234ea8eacc9aa8ce2f48a8067aa0a71a5dc7a6e7453ca69608fba66397eea60e82c9a5944c6fa4f60bb9a42b01c0a3fa8807a3cf6c65a3c45888a363558aa3388bbaa2b1a516a2ae009aa2990f15a2818854a1b281c6a0e60254a0e13139a0960ea8a00aa2469fe07c299fc722109fa18d219f8840f79f5187ab9e7d91ab9e78cc599e7092ab9e58d4729e56405e9e24c4bb9dbce8df9d3fe0659c7fe4be9c590e799c577d8e9c47ff349bbfe41c9ba5755c9b745d1d9b72654d9b3a37da9ad311ba9a67cdca9a62300799d1ea449939ecb09927d79698b1e4d198657eb09862b6a3982c1eff981eb98797d9fddc97d050079754230c96fdc44e96fa1e669671c347962c44d895f05a2c95294eab950e1d9694baa399947f2918943375cf941be7af93c215bb938675df93711223936c2744934488bf9329311793060e0f92eb278b92c871ad92c03f00927a638b9209772d91ff83d1914fb9ae913c1f018fe9ad698fb55cb28f94331b8f7705728f0af48d8f0a7cde8ee354738e932e1d8e6254178e0972498d6d97918d5e81a18d552b368d021abf8c96b1558c831a968c7f6e008c65f3c38c5d87bf8c50b95f8bf014d78be0d84e8baf208d8b83a7e48b74b2ad8ae336038ad3a78e8a7f93798a7b9a8a8a154bac89fb000a89d6cf178974721388ed95e888c1b58d88bea10b886707f18843b03f87f9026c8730cb91871d8a4e8716c86e86e0098186c480cd86c2113c86b3b2e385c0580b85abe5e285746df3856f381c8526f89e8511ca368497074284588375844a5a308442961183e87e6b83e02b7983bc20f083a295ef8387140b83779cb883259b5d8323718182b929b481f3e3f981f101ba81eb562a81caf9e681091a868105181680dcc1fa80dbd97080da488580cd420d806ad34d8053eaea7fbcf73c7f56117f7f2d63a47f28a1777f21c1247ef76b737ef6e7347ef2ec957eea126b7e50ca777e4214287e1b37557da02add7d664f6d7d64dc507c8409817c2edfb67b56d9a67b185f077b10e63a7a4c65687985bba679794f17796c0033795d2f43793fd194784122f67831e5d077c8c220777865247762a41c774b5881773d7c64773456e576b35f9e7682149e764408e5761e46147610da0475c19dcf759874ba74f711ad74edf20d74d69a1774ae4be974a60bf2746f500c746cc1fe73d7844173cbc83a735fb56772e53aeb72bbd73a7251e7b67200257871fb93e971ac27127147386a711fe71d70e90d2470e8beba70db4f7f70c310e770a83027707e3cac706be87570060e097000a4856fd0bcae6fca5b356f7469106f6a084a6f2f4bd06f28ff076ea2310e6e98dd246e8f16336e8e2cb06e721de76e3ced4d6db790426d9cb8796d97d5c36d7ba8e76d7060df6d2bd6c66d0dc3fb6cf5982a6c47919c6c1510c26c05cadf6c0193336bc51b936b6da63d697f2d87695172ac692ecbd96909e8de69091d2a690525ae68ec179268d101b7687fa73967df8eb767b85b8f67a4575e67985a8c67844a58675efdfd668bbc7a663bb3cb661f7ff5656d2227650dde4464a3cb48648b354764441e476440afed6405c5c063e5fa7663e294d163323cf662fc0782629e024c622d4ed66222f5d461d4239d6188eb92616c02f7616082a8612b66e4607810cd606fbddb6011a25e5ff230df5f8e37785f556f3d5f4cf7d35f4cc1555f03cd585ee250d25e80941c5e7ae88c5e4217ef5e41c8165e41b18a5dacdcc25d4e4e275d493a385d22cdfc5d1de8445cdef26b5ccff35f5c9dcb085c53330e5c1c97765b32248a5ac6d3dc5ab202235a48a4c45a3047785a0e0e785a062f5459d8c42f5981552659790234596b5cdd59683f4359139be3588182cf5880f80857e2805e57cc2ddf57b73c5a57aea0f45789d87557842ce55775ca9456d4b2ad56aa4d9356a9d23856895b405661a61f5660665955a2b214559b3e08554adfb65536aef15532741c551b37905512e49e54ba97df5349098d534741dc5342f2005323badf532284ad531e0f4f5307813d52e51d0a52cd11f5525ea17a521ce03c51aea1bd51662c7950d71a605069d19c4ffdacd84ffb987b4fdda9b04ef213574e7fe57d4e270f9d4db6c2a64d4902da4d399a934c4c36594c07154f4b9fdaf14b0ed5db4b0e87714afe72974aface4c4adfbc1a4adaa8074a7825d14a7752674a6f80fe4a6f70d24a53aff04a2c4adb49eb289e49d1ee69499d565d490baf6848c37ae448a4a324489fedd048657ba5482caad2480954d047e618c347b798cc479abd8747383c14470295ba465591cf4609533c4601c30545db6cb745d251ab453204274529b13544fe97e444fd8de644c53aa844abdd79449d841c449925824492a579440213b443cf8c4c43a4f63e433d6137433a877643358f344334dbe642f6ca6e42a69ab6422fa7b941cc052f41ade77d4193c09141860b994161bd62409ccd7840617c82400d5d873fd654233f04510b3eff8fd63ed1b3663ecf719e3eb3126f3e762fb33e407d203e0bc32d3de4e76c3dcd8f3d3d47c9e73cdf3eb73cd673da3c8e75b83c4ef8d63b7969323b77e1d83b2c9d2f3b1fe0933b15d4533a72f4b63a3349283a240c0239fca1ee39d97ee638dc391638b27db038127a2637fce55a37d077a437c8fda936e0183f36ccc8083688c57436201fd335faef3f35f29dd535ed245e35b6c54a357bd9a7355e1b97353a1b62352ce37534ec9c9334c940eb345ef91e3446cebc3431f278342c396e33e320d333c3be9b3339649a32fc0e5f32a30eb6321e36c431dd6e8c31a236c631911ca7314a874d30ab44c8307455ac30702e2d306f6b6c300faf792f9b848d2f8314962f7d99432f568cb72f3b71dc2f0433982ee7be5c2ee63e352e901f3e2e5749b72e29d8eb2e28ba992dd4ddbf2dd3fffa2d82d3fc2d5e967e2d5013152cd017762c42a8f32bfa69752bbe6ecb2ba041e32b9e63912ac214cc2ab6a1ff2a9e16022a9b784a2a9325582a5a84e22a23758f29f6e25829c29d0329ac9809298c9a8b298162db292b4cde291899d428e9f57f28a3fb99289e50092884deab2827c13527e9d84f27dc8b5d27c02c2e2733fd46262d0df82610e89b25c65d6c2557e71125243b4e24eee9f324e4477924aac04024624cd323f10fb023bfe6582362ee2123577a58232ece0722cd27fd2250761121e9359b21e4571120fcf856208f75232018cfca1fcb25771f59c8c21ef52bbc1e4f5bbf1e28f5381e265b1b1e2352f31de93ddc1d66597d1d41a61f1d1779bc1c5c12f71b8993f61b797cc91b7106051b6b28661b24fcf11ab4e29919f99a1419e4d80219d9699a196f678a1900c21618e169d118bcadd218a2430e189bf86a17f357f417e1833517d3ffaf17bc7dfb17bc2f91178e2ab9172c974c16ca392316a207ed1679fd1a165c2a2015a051d9159ab4ab15105e24148048e6144fb258140f066e13ea2b1a13c0bdda1382caf912c80aa112c679b6129d781c126819c911ee20a410f29c6a10c573ea10ae8e2b10a7cc4b10529e5e102f33c30fa4728e0f83e44e0f7a7f130f7095590f5e36e10f4540070f29a1960e31c9280de987520d93fd6e0d5a92d40d3d2dc20d0f24a20cc08d5b0c8e09220c6ca3460c1a152e0be294ae0bc7ff7d0bb93ac10b61777b0b1420c40ab96b4d0a9a1e6309eb17fd09e56c6d09c7d63509a9befe090f40ec0857e8f2079e4f02075487be073b0d81070233d306f5e02d05f439e604e7dd8304d32a0304890458048672b6047e1fc4046d5e4203c2afa6037116e702e91fc502dd464d02d4efeb028ef60502894a7502857d3b0227ef9f021b356e01aa53bb019a44b3018e12cc0159c5fd009571c9001e56bc001c9fdc
  | 8 => 0xfe881585fd5ccc12fc763ec3f596ceb7f2e27684f0f001d5ee34cf20ecc340cee6b3d1d4deac3b68dea3e876dcb4beb7dcaf1327d747c67ed1771c9bcf9a5714c8607576c7d180f8c6d8cdbfb42f19dab27af957b16d8f35a8eacc9a9c577d8e95f05a2c8c65f3c388ed95e87e1b3755735fb5677251e7b6711fe71d6d2bd6c667844a58668bbc7a5f4cc1555dacdcc25d493a385cdef26b56a9d2385069d19c43a4f63e40617c8234ec9c933339649a2c42a8f327dc8b5d189bf86a17f357f410ae8e2b0de987520a9a1e6306f5e02d04e7dd830159c5fd
  | 9 => 0xb16d8f35
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x18d22400007a3020002cf2130000442120002b321000017322000000c10100000c1000000ac34300004831200015420400013a34000004a6300002ed10100013820300000ca020002e810100013223000003b22000000c71200001c31200011c2020001082300001002130003182020000b13140000952030000d22210001c073000000c1030000b23410000be2030000bd2020001f52130001c01030000a82020000a721300009f20300009a23000024621300008e2310000872230000822210001c072000007d20400007c2310000772130001d62030003c420400042263100043e1000001142210000262020003522140000242200000053100003e920400029d3410000072040001b62130002812040001a524000007d2020002f22040001823410003f534200021c2300000af2100002e81000000ad2100001ca2030003411020002ed1000003416200002ec3400001f53400001c821400031033000034110100004222000003b2210001232130003772120001391010003dc21300019320300010021400023b21400032c2210004742020001f53300001793320001fd2040001052130002252240003103400000d222400020e21400020e2130001f124200008722400036421300020f2020002916310001ac60200029110200028b1020002e873000018d2200002f220300004a100000139a1000002020300028ba100001e32240001ef21300001321300000c6100002d52130000cf3210001ac1020001232140002c421300022922100004a1020002911000001052410001b62140001f524100004b2100001f12410000ad2140002503040001c01010002ec3410001ac10100007421200009520400007424100004222400003b22400013963100004b2410001f022100013910200005f22100010c63000002333200029173000010c10200043e70300005d20400034a23000028ba1300011221200011634300000c10200000c0000001c0732
  | 5 => 0x3a835100025132500042aa040000a02250007a9a040001a73340000da7140001a435400013e10300019e3430002862300000a23120000ac22100028023000027e2020000dc6420000cc3400000a9a030001291030005b6100000236205000045102000087a1000042a10400011b1030000213100000663020000b1743000175354000035a140000351010001663540003f733000005a20500016331500009e74300009d74300032a74100015a3430004af21400010310300015734300049231000008f73200015534300011ba0200022710000004e30100015135300006022100014f34300014d321000035a1000014b32400023421300041b22000022e2030001453540001423430001413520005a52040005d270300039830500013a35200047c1030000876410006412040001363120000dc1030000da1040004ccb41000190320000169203000233a010000db2150006152040001243520000cf3400000d62140004fa330000765b300002ed6100003bd10400061120400009cf0100011f34300036020400082420500042b20500009c6300001193340001183540000c01040000dca200000ba1030000573020004e43500001be3150001f62210000b11030001b93140001083210003f263200039c1040000cc3500000a91020002591000000357430000fd3540000fb35300013ea020000fa31300009e10300009d1030003333040007f920500051471300009c10100022774100002a74300008f1020001dea200000e33540000871020007a43500002bda140002b01020000dd3520002d835100039c10300036ba030002bda130002aa1000001c92200000d335400007b2140002c833100058e2100003dc34100017b3050005141010005562050004683500000c334300073034000037a1040000bf354000824204000103a200007693300004cc72300032e2150000b3354000052341000191b020003b42400000ab3430000aa3530000451010006e5b400002933500004c710000019320300057e20400067eb3000009934100039d20400018b22100009135400009033400032a10400008c3530000351030005fd34100009cf0200008235100039e342000045a030004cc10200002a10300009da0100007135300009220300006e3430001862050002ef2250001cd10100022e1020000ba72000001221500053e20100005f3310004542130001cda310003d061200005332100022ea0400014722100050d7310002b121500007335100018e2040002eb1040001003150000463430000c061400004135400018a74300004035300009c4030006fc33000009cf3000003a3530004cb20500009ea0100012b20200063c2040000363540003602030005b321000003435300003335100012120200002f35300002e3540000db3050007a96420002eb10100002835300032c2500000d93140000253430000d63040002bd1040007a720500001c35400001a34300022e60300038320400000f3520006e720200042c22300000635400016c21400009cf120002e8640000103b1000000035400009b2040001393120001e3a130001cc10000017a21200025f3520000922500001542240007a720300014e2130000de20300079164000047b20500020661000035c3500002aa10400037aa040000d422300011631200008f63400002a7210004432050002be6100001d635200009f3100007a91010007d3b2000010c3230002142040004fd2300001b23140005ee2250000bc2200006da2050001e36120005e861000006d3500006c81000002541040003e425000049ea1300024a10400051235100024361000050a34100010310100042a10000008d20200004560300019d35200019c35300022710400051533200024a10300007820200007622300007220200005d35100009d1000000de2240002151040000b93230000882050005e8b300000dc10100023310400037a1000006d33400000ea2120003c22400000e235000039d21400006023000067c35000032434100018d2130006011000007a9a030005671000000cb2240000a63120000123050000b1b320003572130001cab430000a97430002af21400004921300011b64100024a63100013f3510002151030003113500003832140000452020001072120000da7030000833120000803120001652140000392030007303500001463510001e310400040f32000075220500036b10000006c3230006752050004362040001492140006102040007603540002e534200032322400020664000075631400000d21000029a62100042910400011c35200009ce3000022035100006b21300061ba1400002a1000004362050001af10400032a7030000dc7410001cc1040000d835000073f3530001faa010006663400006c87140002ed1010000693500000f93520000f035100009ce0100000533200072b3430004c71010007bd10000074420300040c3500001911040000e935100016c2150001af10300009d70200067e64100018a10400021420300001d35000071b35200061d2050005352510001f53400001cd60200032a100000429a040002bea130001cc6420001bd310000178104000154225000087a4300014e2150003e01030000a9a140005d210000026331300018a1020000a9a130004873300007c52050004c721400009ce0200029aa240001892150003412320004c721300000a201000191b0100067264000060c2500002156100004bb2150004eeb400005153300002a72230004291010002e810000032e21400061b7430005b67230001cd10000067e1030000c0a200006721010000783530003e0a230002b07040001f422100020c1000001ca1030000a961000039c10100011b1040000b0351000259a2400002a702000062351000045a0400037a1010001de6320002ef2240000de22500017f3520002b010000036b1030002e222500067d3400001bb2320006863540002722500002386100000732200000a9a1000003c3320000dc1040006803530000e234000028120500062035200061b1030003a835000013c2500003b932100032e2100003142140000d221500061810000047d25100004f2020001df3500008223500006623530000456020002642400002a530400037aa210007cd21000001035200020925200018c35000041c2150000da10100023e21400018b32400032a10200017d2400002e8a030000a910400012334100025410000049120500064535300009ca0200021e3230001dea340005b66400000e93500000c633100009c10300004f2050000ba10400007b21000006b2150000b110400008710400070b2030006293510000f721400047d3130002aa74100009e10400009d1040005b61010002ed1020001473240001ff2130002b12100002e810300008f1030006093540000693400000871030005e033000020610000040b2210001e63130004b0a130002e73500001763500005f03530001af10000000a2050001a9220000233a4200009e60200011d3120001cf3230001ca10400037aa310000053520000c22040002bd1030003121000003602140001743500002eda0200024a7300004d23500002b010300039d2250002aa10200013d34000039d2240002502200000023200001cda0400070b20400007b21500003510400076935000048a20500019731300019170200002a10400009e1000005963540002bea02000618a040001932340000733410004eea2000009cf32000182323000396b420002b0a1300022a21400003572000017f21300022ea0300049ea300000be21000048310000056f3520001c43040002bda100000c062100025410300019110000042a10100042910000024a102000219a01000486a200000a721000024310200020e214000206a030001443200001f832300022e1040004c76400004ee1040000c22500005b662100004f2040000182000002eb74000000c3210006422320001de1000001323010005393540000c13500006322240001282510004c77140006fc350000254a1300000c3200004eea1000011c3410001232230002157400001e3a1200015335100016920500008830200018d21500061f2240001af731000206103000243a020003e071000051c3540002bea420000b92020006e51010002bd1010001fa1020001bd3200004c77130004b2351000427a2000022ea340003d061400050735300050635400000a20400009c5000003283500000baa14000001313000791a030000456320007256100001e31030005b66230004102410004c761400002b2400003ea20500014e21400036bb410004e13410004296300001cc1030000a02310004e434000006334100030535000081ea010000a321200000d31300000c22100061bb200001faa0200019110100009cf310003961000000c07040000272000003803500001e3a230000613200001142320002b07230001af74000041b2500002aa7020003832050004a935300039d32100009f2210005992320001cca130001ca74300019110300018a1030005eb7420004b06400000c010000009c10000036025000041e20500008433400042a10300022e10000008f60100042910200007f323000001301000618a0300017810300026321500040c34000038021500008f70400047f34100021422400026321400009ea040000452030003ff2200000cc3100003b823200046e35400056521200056023200009c5020000cb2250000073320003da3300000e23300000543010000572140007752040002572320002061010000553310000052510005b32140000032410000423130004403540003e07200000ad2210003d0704000312a24000178a0300009ce3100045620300031210200022e7240002be1010000383230001e310100042d3540006f410000064223000032d23500009c5030003d010400058e21400051e2320000ba7400002eda040005162240005402040002eba2100023e2510002ed1000002e8a0200031d2250002eb10200006b21400044320200042c35100036120500040134100072820500049120400005a30100019b2040002197230004e52310001ef2210000b1a0100036b6400002bea030000953400000693300004da2320000da1030003961040001e3a100003eb3140002be100000047312000238000000035b2000036120300003924200017f21500062d3040001f72510007752500001cc70300018c3400002270000003127430001b32150000c0103000396a020001b32140000ba10200036b102000672a0300036f35100003574000042a6130004b12200000242310004562500000733010006f47400003bf3540003be3130000a910300073033000009e10100009d1020002ed74300020c0000000daa2300022ea0200009ce1200009c1020002eb71300025b2030002060000002d224100008f1040003a53520003a435400014634000005523100009c40100028832100002a7410003973540002eb6420005103400002f02050001463500000c0a1300038d3540002591010000e7205000045a020001652100001e30000001232240000b1a02000129a320002277030002be7340000773400002fa250000243a0400069020500024310000047c10000004835100029aa10000238a13000233a0400015521500009ea2100019b25000009da1200023810100045b22100061810400023310000015022500036435400031210300019325300079110000026035000008fa140002eb100000227102000045104000355354000304102000178610000704204000219a040002e73400001ff3320002191000005ad3300001af000000396a010003473530000351020003453530002142500003bd6210000e22240002ed10300070620200033c3250002eb10300042622400020ca140002e81010005eb10400018a64000002a1020005e810400020c10100030e3400002903020007bd7040003313520003413320004673500000572100004fa3500001fa10000012620400005e34000032735400027f20500075220400035c33000031f343000045a240007a91000000c83020000c0a430005b6a030002be1040001e31020007df3400000fd21300018a1000000baa320003ff22100013c304000035a1200024374300058e21500005730300011bb320001cda240001cca140002387320002337430001cd1020001232520000373400004ca741000243101000219a0200009c40200009ea310002f53420002f43540003e22240000d621500029a1030004c7a140003da2210004c7a130002f422000023864100069f20400013e0000002197430001933420000732240000da1000002276420002dd3510005342150007052140006d335000020c74300042961000001330200056710400017f3320002c63540000dcb300004e523000019330200011b0000005b6b020002c03530003f735000048610100018aa0200020c6210003ad21000006035100025910300009c4000001fa640000744205000103000000178100000045a140002a632400004510000024310300007b2130005a52050002381020002963540002331030002353410001cd7430001e36420002f0204000035a3200028f34300022710300045ba2400006023500027d35400049e6130000dc0000002793540000da0000007d361000043a1020002191030003bd74300012333100013ea0400013e10000011d2150001af7320002683240006302040006ff20500012724100020c10300018aa030002061020000c00000000a964000066635000008fb0300004a2320000732520001fa10300009c5010001f73420000b100000007e3130002bd71000055824200011b1000000a90000002413530003322130003e0a2000009b20500009e00000002a10100045b62100009c00000022034100005725100013c2140000322040001e8214000103a2400000d2150004c7a0300008710000012c2030006721000001031020003232200000a91000004c710400000d2140000f12030000e72040001cd1030001c330100069020400027f20400000022300017864000047630500037721400047cb4300013ea010000daa2100020d3250000dc1020000da1020002d12100002073540001af10200013e7430002023430001f93510002ea20200001e35000011ba010000450000000c01010001e93350000b1a040001911020000b11000001dd35300018a10100041d23200003500000008f10000046733000009ea2400009da140003bd10000001d34000009e10200002a00000017810200011b6400001ca34300008fa130001c835300013f3140001c635300010374300008f10100017b215000087a13000087101000564350000304100000238640
  | 6 => 0x677430001c83310000c336300002ea0300011120400008c10300008b10200022410500004e36000002e10000006a650000092240000012b5200020036100007d400000025a42000099b500000bd352000385b010001c83610003d92050000473100000bc354000024a140000ba3430000b93520000b8353000024101000046210000059732000008b210000577430000892150000a46130000567410000b535400007136000009b1010000b23640000b13640001253600000af36400000c20300007d1030000ac36300022410100010a6230000ab3630000aa3340002f42050001b43610001651000002cd2300001f4b520000a731400026610100005665200004c7540001cfe400001063500000791010002a4f400000781040003f0e010000a53520001a23030002fda4100008b61500025d2050000a332100006e3300000a13340002c410400009e3540000fb360000012a14000353a0300006ab0100018a650000098353000012101000000330000097364000055b030002c82600002a0a150000943130003cc20400009335300040536000009231400008f35400003c71400003a60400006a10400011336000008c34200008b3430000567210001881000001ae204000005a030001f51050000952050000e93050000051000002a4f420000671030001397530000e660200008835100019836200018b35000002eb0100024936000003c6520002fdb3000013035000008431200000573400003a6520002e32050000823540000533600000803340002d823200004921300007d50000007e3530000f13600002a710200007c35300001a2030001f510400002572100007b3520000591020002a7704000057103000056101000055101000056340000338a130002ffb2000002e65000018b3610000d16030001f41040001dd1050000793430001bb3610002a82130002a4f43000303a200002b02400003f735000023410400007733500022472100026e3510000763530003c410000004435000015b330000012b4200019360200016575000002465100011cb310002c4740000074362000073361000012a100001cf10400022d20300015065000016a350000399a100000713610001cc10400003c60400006f3640001ca10500006d32400034930300017336100007de1000006b3540002053500002a710000003ab2100006936400001274300031cb20000188e0400013171400016e36100008572000003f1010000653630000246240002fd1010001cfe030001ac20600003a104000131a400000087540000623140000613640001cc1030000126510001ca10400000573200025035200008b75000005b35400005a363000112b41000315a23000234b0400013171000002e104000087614000054362000095204000008620000025b400000533610002c1b300000c036100000565000006f3500001513610001e735000004f3610002a4e4200037e60400002510100004d36400009035100002574000006e3500002c0f4100004b353000303a04000234a1400004836400007c3600002a45040000ae3600000157040002521000002a44000001d53500000443510000e07230002661020000423640001317500001f4102000165b520001961050000d11000000212110000862040000413130002fa35000004b2040002f6a130002d23030002e370300000032000022b24000003f35400008930500003e35400003d3540000092040003e2e0100000d3500000133400000787040000d33600000b73600003b23100000151040001ff6200000393310000383540000523600000363340000121030000353640000343250003ed605000112650000015720000005b03000169b5200007df030002f236000003232300005335000019610400000571500034861000003ab5000009d361000008104000107a5200002d3250002a4f410002c41020000051020001cce300002a4e43000188f140000293530000283040000273150000263640001cff420000d120300017610500002ea01000008701000222a140001902060001ccf41000113340000150b420000412020002c0e10000012a420000213530000057140000b535000018810400001f3630000596400003c926000032c2160001863600000ba7520002ec10000001d36400023a1040000a92200002fdb50000131b500002d0a0300001b36400006334100001a321000147361000131a200000193130000183530001133610001651050001761040003eda030000056150003bc3500002c47430000163610000153530001013620000143610002a71030000113140002972040002c1a3100001035300022410200000f3520001ffa2500003a6140001501050001912150000fd36200011b36000000e36200008571000000c3210001cce320002733040000093250001651040002c32060000073630001cff120002b7a2300011f2040002a4402000006364000155f1300003a62400000431400013171200000336400014530500000236400008772300008c7510002552050000e6a030001cff40000085712000214b5000015510300009910000019f30500018aa52000099a500000492300001abb410000812100001ebb210000877530000857520002147100000057100003f83300001a9210000193f4300011cb5200018a7240002072140002a821200006ab5100034861400002635000020d26000031c7030001391050000e23210003d0b400000972030002152050003e2a010002ffa400003a510100037b614000155e020001c836000000036000033bb400000797520000787230001baa1300038f3400000552020000b8a2100013420600003a6130001556300003d074000000d3400000f6a410001ccf400001311050002f921000010ab540001cce100001cce310000473600002f670300040b20300012b2500001f5102000107b430001767210000cd3610001f3b21000338b520001d72610001923600000d334000002e632000334b51000165a520001761020000a4b410000213410000677210000eea3100030b75000006a7530000663230001743400000056320001f023100016572400013110400009c6510001e6101000015100000269103000067751000193f230001cff430002661030001b7a240000e0b210000223510002e370500013c3600001293200001121050001ccf420002b931000028424000005c3010001e6713000188e4300005573400033b602000193f040003d8364000188f030002f420600011c104000107105000188f1200001420400028222100020723200005233400035910100005975100037ea05000205221000057752000056753000055754000155f30000155f420000a47130003f0a0100004c72300009d3510001cf70300000a3500002a821500003ab510001121030000293610001d22250001ccf43000193f030000493230003647430000deb5200026d10000010a10200004632300008ba15000131b300000e01000000f61050001656200000c8b500001071020000db30300009b3510000433230000013520003762120000257200000857500001bf31300013034000009d36200035e743000269a230000ee1050001bf2140000cf20600018123000000563400009ba410003f5360000059b40000193e040000ce2500001f4a410001313400001232250000f91050001cf1000000bf23000007810000001730300023a101000303b5100023710200003c753000188e420000f61040000c736100003a753000214a410000e01020001cf5020000df10500021b3120002341030000ee1040001cc50100018635000002f3030000d120500002c2040000dfa010000133600000f2221000155f120002c47300001fb32300013f20400002c3340002a1704000337360000193f4100002e7520002543500000bab430001a93130000247230000b8b530001396120003151020001d131400038a3600000032010002a1b02000269b500000dfa5100030b70400000521000021a3030000eeb410000d11050000d42300000e010500003cb500000257530000df1040001cfe430000247530000787240001d22430001cce420000de1040000c8105000197302000193f0200028f70300020ba1000018d23000011c10200019720400021410300001a3010003641030000a6362000025100000303100000005b530001cf50400003a72100006125000031ca010001bf2320001cfe120001cc504000347a0200018a1020001316120000d11040001ccf200001cb23000009e202000087b5200035e1030002f6a15000187104000085b5100001333400001231200008a2210000ba1050003a4350000155e320002a82610000787250000b81020000de7100000c810400010a104000055a050003597510001a93030000157210003ab36000010710300006636100000c301000316100000055a040000bd36000031ca2000004c10000000b21000000561200007a3040002d0b510001222300001cc7300000f2321000303b21000056a5000000872300021c2210001ac2050000057540000a41050001935030001f91010001cff410000b81010001ae2060001f5103000214a2300020bb40000131b5100003aa51000214b510001cd31200009c1050001cce4300009b1050002502050000991050000ad10400016510200009610300036b364000342350000188502000056b21000171341000103210000155f400001eb103000079b43000165312000333603000012a5200004b36100019722100008c10500008921000004a36100003fa030000a4104000193e4100004636100005560200037ea040000e61040002f6b520001582600002d0a0400009c10400009b1040002d0100000155f4300008710500009910400015133000009610500008510500017236000017d2050002667030000786240001935040000de1020001f97230000a4a01000193e230002c47100000ad6400000fb3400003fd10000006b3620000c4a51000144b32000055b530001cfe320001cf1020000293410002542160002f67540000b53400001cce210000b52150001cc1010002147030001ca1020002542140002bc6140000cf205000367203000079105000078102000338b020001812310002f17430000c4714000188e1200033bb30000269b4000007df040001a92130001cf4030003ed1000000851040000ae3300002b71020002f86120001cc4020001e6a030000126500001ba1020002a83300000a4a020002db24000007d1040001555020002a8320000096b4100037f340000015a210002393120000c522100009bb41000193f4200037e10000033e312000099a210003ec20400007810500001e36100002f20400018850000001f31200006a105000005a530002347040000f735100020ba300002d0b410000ba1030000513500000b810300020ba20000013350000067105000012a320002cf71200003d3200001cfa120000787210001312120003e3310000078625000193a02000214a5100002e6120000043040000e6a040000ad1030000c033000032f361000005a15000056b500000fd26100006a101000005a140001ba74300001930200029a3500000dc33000001336100005910500037420400005710500005610500003fb540002c0a100003eda050001555040000392060003d0100000067104000155e1200004b26000009c102000024b520002d0612000087a520003fd7500002d06500002e3605000085a5100010a105000193e130001931030000d1a030002f110300010710400008f1040000d6221000289a210000591030001aba0300008b103000057104000085714000056104000056b400000263300003b92060001712410001934010002ec1010003e1260000096b01000214a4000009a204000188e320001881020003bb2040001871030000c834000033472000029a21500010a7030000443030003133540000056100000e6202000155f4100033471000004c1050002b765200018840300003120600003c1050003113620002d3203000155e4300030d3530002ad22100007d40100040b20500003a10500026da500001761010003063650002de705000188e03000131a500000d43300000101010000567400000b53200001d32250000632400000c92200000183600002c1750000199350000024620000193a2300002e1050000b43510001cf40200002eb510003e2f0100005f2050000e61050000876230001cc40100003c101000015b530002fb3340000856120000c72600001a0221000012b120002a4e400002f736500003a10100006c3040000251050000c62500001bf2160000dfb5100028f704000010b53000031204000263a020001cc50300018774100002a25000010d325000188a120002bc7040002013050000de1050000d170300007a2040000503010001f5100000008b010002351000001143120001ba10100002e10300001d35000013174000007df1000007d6100002ec354000214613000155102000055a5300007de4300001562400008fa14000176a010002e73630000ada14000025102000359b0100007df0200008ba130002a45000000241040002b71040000d43230002897140002c0f400000432030002e032100000022000004ca020002dc3340002db3510000151020000121050000c41010002a4e200002ffa20000165b1200005710100004c72500000521200002e61400007de130000081020002baa02000078b2100037c2040000bf3020000051050000ba1040000b81050000bf20400018a62000030865200009bb510001972050001cce40000093262000024640000263b21000012104000155a120000081000002ce36300001010400002b21500002b2200000ad105000304205000096b320002cb3640002a063000019340300006d3300000b4301000012b020002ba71200005563400007de420001931000000081050003651000000a5b100001311020000a51050000051030001d2262000263724000144a0300003f1040001923400000392050001884020000f2341000224a0100007da1400003ca500000a230100004c62300018b3400000d16050002b4332000024a5200009f3230002933600001885040000de7400002e3a0300007b260000155f0200020533000008f1050000106400000942600000d120400008c10400002472400008b1040001cf5030002ad364000282321000139a0300013f2060001cc5020001e6b510002527420003ac2040000ee7120000856100000871020003ed1050000493300002cfa0200023f24000010a1030003ed60300008770400008510100037130300008f70300003a2100000383010002a63640001f73600000bf221000131a12000193e0200019621000017e3040002173100000571000003d920600003fa020002a235300029f36500016e3600002bb3050003c92030001ffa050003903620001ff10000029e3640002d535000000125100031d35000029d3630000662600002603120002a4f3000002b3120000f9103000269b2100030bb300000b132300023774300007d5010001554020002357240000a4a4100012335000020bb500001887020000663310000246230000d1a050000003500000871000000e83600000151030000463600002a8360000012a020002933540000f6b4100015550300001210200030322000036575000019726000003fa0400026310400028e3540000101030003d920400028d36400010a7540003f0f01000214b200002013600003bb2060002697100002e310000010774300000a20300008e3050000081010000e61030002873230003f83500001e6a0500003a703000096a5200003c1000001c42500001e610000007d5020000473300000e01030000df102000269a200003fd7200002803530000022030000de1010002bc10000025310300030934000009b7510002ed20300004cb020002521020001935010000f9a0300002d360000155e3000003c7030001ffb5100027832500004633100025f3500001da34000005910400017d20600005510300035d3600002733140000eea020000d11030002723640001885030000053130001312140003ec2050002e36040003672050000a631200039f3400000c81030000e675400004c1020000786030000247200000763400000c41020002683630000df10100004c3120003cf6300002371030000e0b0100007de0200012d3010002351040002613640000dfa0200037e2050002a4e300001683030003a025000006e2300000de7520001baa1400025e3140001f975400025c3530001353250000ba1020000857400002f42040002342140003347500002f175200019235000001e30100003fb3200003f10500025b3340001f91000002583650002fd1000000643150002573640002563530001aba040003eb3400002723500000ad1020002631000001eb74200003a7040000d1a230001ab1000002523530001cff020003ed2030001e67540001e22030002a130400005660300024e3510000c8a230000a51010001e47430002e3723000012b3200024b3640000333020001ffa210003ec206000247364000246363000033203000155400000131b200002443650000662310002146100001e662000009910300023f35200037e10500002510400009610200000731000002410200009610100010d3050000ba7430002a11000002e360300007a20500008f103000024312000131b4000023833400003a10000008c1010000932600000dfa410002353530001931020003c13500001562520000ad7530002333540002323540000f33600001ab713000230363000214a5000032436100008710300037e104000188a1400022d36400008510200022c31200022b31400001a30200013125100020ba4000001a2040000e6a1300026c20500002020500002ea510000a4a030000e61000002626510002263340001f91040002253540000151050000f731400007de3200007d1020000523040000eeb510000dfa320002eca03000010b21000010105000046231000099a230001f36300000dea310000791020000781030002ba753000096a020001f02300001ffa5100007d4030002173640002fd75000008f7540001de35100017610000008f61300000c3020001ffb2100008b7430001cff030001ab7420003ff2020002113620002f610000000c20400028e3610001e610400009a2060003aa3600002536410001e410300004931300006630300020935100002ea32000087b120002063640001dd104000087a130001522040000003120001ab65000033a3500001dd63000002f206000000213000056100000055a0200006a1030001ccf100000c8a500002003530001572400000bf2060001fe36400010ab0200006710100007da020001c03520001967430001d33500002fdb40000155a13000139b510001ce1020002a17530001cf5000001fc36400007974300001f21000010230300018aa100001551010001ccf30000121251000078a1300003c70400037c2050001572500001f93230001f836400030d36000014461200001a2210003036200001112060003c736000020536000035f6410000591010002a41000000571020003a56100000561030000551040001f43520001e7330000144a050001f23650001682130001887430001441000001eb1000000172100001ef3640001ee36400010710000037e2040001ec314000038202000116304000188e020000c87400000996040001e736400006aa0300004c103000316b2400016f3400002f6b0200000c2210001e43520001e3325000046330000101352000131320000155f100001df364000067a010001ab102000078b200001391000001db3640002783600002e32030000f600000014a3500001d735300005670300008f1010002343040001d632400003f10300006620300008b1010000b6320000055b23000131a1400003c1030002fd7210000eea510003651010001ce34300037c2060001cd363000056a23000055a2400013110100003a1030001c93640000a41010000df632000399a140001961030001c43510001c33510001c13350000e600000004cb12000316105000234100000144b5100004ca1300007d40200002e1020001931010000e00000000df0000001b832400003a60300007da320000b81000003013400000eea410000de0000002b936100010a10000007d5040001b43530001b33640001b23640000251030002193600003706020001da3600000241030000d33500002a474000015564100018710200008b21500003f75400022f30300016a3030000adb020001af3510003cc20500006e2250001ad36300009970200003ca23000005a320000892160002fd1050003ed60400003aa230001c33500000892140000f61010000a4a510000cd3510001a43240000b4330000005a100001a23650002537520000241000001cc71000019f315000262b510000f9a0500002ea0200019e3340000151010000f91000001c12040000f6a0400019c3640001b235000001010200025520400019a3650001712210000f610000025c3400002fd104000198353000024b120000791000000eea04000035202000024a130001953150000ee1000001396500001317430000081030000562240002a16240001303300002deb300002e310200001324000000510400002534000019035300018f364000253b410000787030000ad00000018d32300018c36400005510000016124000007030500013165100007df14000214a200001501030000e6a050000dfa0400000220100018734100011c7430001cfe020001b774000005220400032335000009bb3100000a3030002bcb530000df1000000c8b400001823520000d1a04000224100000155e4000007df1300001575300009c0000003792200002e310500001e3030000952060003d730400017b3640000990000001793640001783130001127320000107530000960000002c47200002247530003bb20500019121000005f20600008b1000000d1a2400017233400000c2010003f926000005f2030001ce1000000d11020002661000002202060003883030001703640002e3a0500016f324000005a0400000561400003f10000008762400016d3520002ea63100038120400031610400016a36400016935200008561300007d5030000332050003113500001391040001643620000002120003ac2060001c035000012d3510000f97540002a2b530001623150001613140002be303000144a5100015e3640002c0f130000f674300015b36200007d00000015832300015735100007870500036510200037d2050001311030001333500000ee74300015432400007900000007800000015236500015135400015034200004c7030002ac20600002020600037e605000139a020000f66500001d220200014d35200014b35100014a35100014935400008a3210000ee6500001463240002d064200011c1030001453150002aa25000001a2060000a4a040000e075400002d3050000df7430002a41040001303600000a41000002a11050002882500000de74300008f1000000056130001f4b310003da36000009ba040003bf20400031fa1300015d35000028520300011210200013e3640000d632100008772400009b100000096a050002a4f130000857130000e06200000fe3600000df65000009960300002b2160000d170500006700000009610000013b314000015a41000131a300000f224100002b21300026b2040000d17410002423610002a410300008fa150003ed2050002a11020000312050001dd75200008ba140001363240000556310002c475000013431400000d3100000570000000560000000550000000002150000051010000d16520000f91040002a4f2000012d35200012a3250001293350001273640000f610300034f2400002c0f1000004c62400007da040001ce75100007de14000144a020001233510000ee10300007d10000033870400003326000004f26000011f32400011e31200011d3150000b8714000078a1500011c35200011b35300025d20600011a3340000781010001193640000b53300003d42600003d03400001183620000d160400021f3620001173140001163140000e61010001153540002c41030001143630000e92250002fd3500001313500001932020000997040001103320001871000000e010400010f3530000df10300002020400002c30400010b314000269b2000003f00000011a3500000052150002bc1030000a47420001df3300000ad10100003c000000277360000188f0200000521400010536300014634000018b3600002a83500003bc36000003a0000003381000002c320400010232400011120500009c7430000e6a0200016230500006a10000009b74300037e6030000557310000ff3640000fe36100013172000009675400017f3030000a465000015f36000031fa1000003c6030002552060000d110100002e0000001cce2000029435000009f23000009b6500002df35100004c7240000c81010000f43530000786230000f33540001ac2040000250000000f13240000240000000ef3540002fdb510002a71010000b3250000056a240000ed353000171220000235b5300000c26000005610200005510200002e10100031cb2100014b3500000ea313000253105000285205000196752000055a030000e83520000e733400009e31200007d7430000e53230000e436200004ca150000b810400025721000008772000000026100003aa500000e23630002132100000b87200000787540001f03610000b52140003cc20600007d1010000150000000fe350000188f040000dc3310000120000002562060001513600000913100000d9325000155e100001cc74000016572000001000000007862000005e3120001983400000d83630001126410000a41020000a724000003ca210002a4e3200017d2040000c86030000b53600000d231400010772000003c10200003a6100000d03620000080000000ec36100009c10300000e36000003fa050000ce35200009b1030000b326000033474000000500000003a10200009c6200002fdb210000991010003fba020000961040001077500000c73530000671000000c63240000c62400002a1b0400008f102
  | 7 => 0x22b60000008103000011100000021610000027103000011a6000002fa3000001eb40000003a50000021101000022710000020104000007754000026103000028a0200000eb6000000673200000060300003270300002fa4000000710000000460500001be01000035b5000001f76000001b630000018a4000000935200001ca6200000272100001af0300000b704000017a3000003075000000e76200002050000001c72500000572100000a40500002410100001f10600000834200001f100000018b52000023102000017b51000003b4000001f703000004754000012a5000001df05000009e40000007606000013a2100001960400000210000001bf3000000710400001370300001da0300000610200000374300000af3200001df0200002575200000950000002410000001c62300001c603000009f21000015b60000012360000014b60000023753000022a30000009502000034f5000000d604000002724000002a3000000af0300001de05000006f5000000840500000175400000ae1300000d763000008f2100000a40100001e105000005101000011a21000009f31000010b3000000850200000170600001fa5000000760300000ea6000000075100000c761000004104000007363000008e20000023b60000016a60000030703000017b40000022a5000000db60000008f3100001de43000009e5300000310300001d104000027703000021a30000022102000009405000013b5100000bb62000032a01000021102000012b5200002fa6000000af13000020e2000000ae52000020100000000604000002104000008e4300000276000000d704000005354000008404000003a40000000601000001705000001104000023a5000001af0100000170300001df0300000432300001160400000b763000009f3200001d502000022753000006405000021b50000000101000017712000009e2100000a75200001c102000009f53000010102000006400000008e5000000b724000006e5000000335000001bf5000000ae5000001c20300000664000001f10300001be42000008f3200001de5100001b104000034620000008e2100001bf53000008f43000006f21000002353000008e51000006e3000001d50500001570400000a404000001361000014a6000001df54000034e4000002270200000d61400000eb50000035b40000023b4000001f761000006e4200000036400000875100001b501000006404000021b30000010b4000000ae03000002b50000004603000012b40000013a5000000940400000ba6200001c221000021a4000001bf32000028a04000021a2000001e103000009f5000002810000001af43000022a61000002b1000001460200000110000000ba0600000850000000ba0300001310100001b50500000ae1400001272100002ab2100000ae0400001bf5400001210200001be20000006f42000006e5100001de1200001d10200000db2100000560400001a50100001e75100000af4200000b62400001d401000022a40000015350000028b41000019106000005100000009e5400000160400001810500001be5300002a750000008e1000000772100001ae42000034e50000010a60000006751000017105000005b6000002d705000022b5000001d74300002c76000001be40000009f4100001a50400000770500001ae0100000d101000004a6000000c60300001c10300000ab51000000605000028650000016105000000703000027705000033604000006b4000001fb6000000640300000c10200000af4300003035000002261200001b10100001de54000005763000009f1000001be3200001b50000000bb5200001af4000002bf5000002e60400003510000001510200001ae43000017a10000004761000022b3000001410000001c72100001ca0300000020100000c60400000fe03000003762000009f4300002be40000012b6000001b742000009b52000009e10000034f10000007a2100002d10000001d40200000d72100002bf01000008f4000001de4200000276100001d10000000af0400000b10200001ae2100001a101000013105000006e4300000172300000fa0400000da60000008b4200001210500002cb50000028a4100001a40200001110200003570300001be54000003a6000001010600001bf0100001bf43000006f31000000723000004b6000001fb5000001770200002fb3000002850000001c20500000760500000fe5200001aa01000001a2100000810500000b20500000f105000005a6000000772500002f710000005b5000001910200000f50000001b401000013a40000021b6000001810100001be4100002be01000002a4000000c70300001b50300001710200000aa5100002c740000002a6200002371000000e105000003a3000000a714000006f20000004100000002a61000006f3200000d10000000f501000007b63000016101000008f1000001976300001276000001d50100001be3000000d70300001875200000ff4200002e605000006e01000030b6000001d50400001775100000fe0500000762400000b302000002b3000001a40100001510300000a61200001bf40000034f3000001410200001a50300000710200001610000001c26000002770400001675300002a35000000610500002db21000005b5400001560400000772600000af0200002be02000024760000004b2300000d10200003360500000710500002bf30000028f0300000ba0400000610300002c36000001de53000015724000031605000023b3000001771000001310300002fb50000003b5000000fe0200000c10500000762500003266000001b400000005106000006e4000001210100002261000001110300001bf2000001010100001b50400001010000002163000001b000000002b53000004106000021230000016a4000000236000001da04000005102000008e3000001e703000032b60000022a60000001b6100002fb40000001606000027100000003106000013751000021a5000000ca60000004105000002b4000000d30400000fe3100000f101000030704000017b60000012752000016a21000000b64000011724000010763000032a5000000fe4200000f40300000210600000310400000ff0200001a50200000b10500001de1300000160500001be5200001ca2100000110200003270200002a72100000a101000006f51000031100000002b2100001ca0500000062100001c10000000af5400000a30100000e102000015a6000000210200000f752000000102000001105000033a03000028e5000000d705000024360000000100000009e20000009e52000015304000009b10000009105000000105000006f4000000a50200002f71500002fa5000000510400000762600001e35000000e753000015750000011605000009e3000001f361000008e4200002b65000000ff5400001cb51000024b3000000410300003310000001e102000008104000000602000023b6100000ae5300000370200002171000002be30000021a60000032602000003100000028e0300001c75400000d103000017a6000001aa0300002c34000000950100001a10000000a50500001725000002d72100000ae0200001310000000462100001662100002a100000023a3000000af5100002670600001ea4100001c660000009f4200000f40100000c10100000210300001d10100001600000000fe5100000fa31000017a4000000f504000008501000007a0500002f61400000110100000d72400002371300000af5000000940000001170400001e351000005b21000028e0400000ae54000000104000018100000013a6000002e102000014604000008e5300000460200000c753000000606000024b50000017a5100000850500000710600002d62500000b60400003260300001bf42000006104000008f54000006f5300001a732000012a3000000b103000032b4000002d10200001e750000021b20000023a6000000ae3200000a10200000ff0400001a64000001e34000001ea60000012b30000003b30000015b5000002ab4000001ca5100000a40300001be5000001162100000ff0300000360200002d703000011000000023a61000012a51000010000000012350000005105000006e2000000650100002660300000b754000008f50000009e5000000b603000031604000027b04000004102000009e3100000910100000f503000017b4100000ab0100000aa0200003160600001975400000b60500000f505000027b21000009e42000009403000006e5200001874300000160300000730200000310500002bf4000001e10000001774300001a10200002610000001ca60000030b50000008e31000008101000006505000006f54000032b0100000ae51000023613000016603000008403000000704000002105000008e4000003360600000975200001674200000af14000001106000002b20000028f0400002cb6000000570400001160300002fb60000007623000008742000000106000006e5300002710200001575100000ff0500001c60400001475400001a50000000b10000001910400002772100001e740000021613000006f30000009f5400002660500000a402000002b6000001810300000ae1200000fe0400001de0300000a504000017103000033106000021b4000002ab50000008e54000032260000023a2000000460400003360300002ab60000023b51000016a50000008f30000007101000006e2100000610100000b705000035b60000032a4000001610200000d62500002d70400002e10000000b20600001374200000d00000000b203000017a4100000940100000640200001c605000009e5100001274300001175100000950400000fe32000032105000010754000002a5000000c00000001936300001fa6000001510100001835200003110500000840100001de02000007763000008e4100001410400000510300001735100000840000003010600000c100000018a5000001de04000031603000024b6000000f74300000410100001fb4000000162100002fb2000002f10600002730400001635300000f100000021b61000026604000006e5400000310200002770600002be50000013102000005754000006f4300000a503000015603000023b5000001af0200001eb60000028f02000017b3000001210300000b00000001110100001010400000a50100000a61300000210100001510000000472300000a00000002fa2000002d10600000110300002473000000ff52000000706000017602000005703000003750000008b3000002a70300003320300001360300001765000001d500000015b04000012100000009503000007a41000006401000000103000006e4100000f10300002f610000018a60000024b40000034e2000000650300000950500000275300000900000001335100002be4100001eb5000000470500000176100001ca6100000850300002c10500002b10400001235200001c70500000a71300002361000002bf5300001036300001df04000032b5000002bf0200000850400002a10500002910500001da0500000ba5200000e10400000800000001da0200000076400000ba05000017b1000000aa04000034f4000000a100000017a5000000b72300002264000001c62100000470400001f102000023b2000000f35200002260200002b400000028f5400002224000001ae40000026606000018a3000002bf31000009f20000008e52000013621000010a30000005a5000002be5200001ca4100002e603000021a61000002a4100000e353000002a6000002171500002433000002850200002b50500000d10500000650200002bf5400003010000001761000000b721000006504000034f20000028f41000022b4000000700000000600000000c104000034b2000001ae0200000a74300000ff21000009e32000028e53000034e3000000db0400000f502000034e10000000a2100000a65000002c10000002510500002850500002be53000021612000028e02000023105000008e3200001cb6200000ff31000012b50000017b50000009743000005000000023a4000000a61400002cb3000001ae0300000470300002cb40000017a61000015703000010b5000002e60600000a400000004000000000705000004a21000028f5000000c35300000fe53000028e5400000b101000006f0100002c10100000f40500002db6000000760400000b20400000a10300000160100002a10300002910200000b703000032a60000012750000010a40000012b21000009f40000009f5200001f62600000200000000b60600000100000000720500000ff32000028e32000028102000010b60000009103000008f2000000fe21000017a31000008f42000028e4100002840300000ff5300001f360000007621000010b4100000b35400000ca50000000000000009f3000002210500000a500
  | 8 => 0xe41000000104000000f53000000500000000f31000000e52000000505000000f54000000e53000000e20000000100000000e31000000402000000741000000e54000000f43000000400000000e40000000503000000502000000504000000000000000e51000000e21000000732000000f41000000102000000341000000405000000f10000000501000000f20000000e42000000404000000f21000000e10000000f42000000e50000000750000000403000000e43000000f30000000f32000000b41000000105000000103000000f50000000101000000e32000000f40000000401000000e30000000f51000000f52
  | _ => 0
def Z_I (s : ℕ) := bar 283 (Sgen 283 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 9 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 159 0 = true := (@span_join (Z_I 4) 150 0 9 h_4_0 h_4_150)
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
theorem h_5_1050 : span (Z_I 5) 126 1050 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1176 0 = true := (@span_join (Z_I 5) 1050 0 126 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050)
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
theorem h_6_2100 : span (Z_I 6) 3 2100 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2103 0 = true := (@span_join (Z_I 6) 2100 0 3 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100)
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
theorem h_7_900 : span (Z_I 7) 136 900 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1036 0 = true := (@span_join (Z_I 7) 900 0 136 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (6868126252385974320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 283 9 (fun x : Fin 6 → Bool => (6868126252385974320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (4 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6868126252385974320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [13, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 10]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6868126252385974320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_128545__k10

theorem PEqualNP.Outside.V_meta_128545__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6868126252385974320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6868126252385974320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_128545__k10.upper, PEqualNP.Outside.V_meta_128545__k10.lower⟩
