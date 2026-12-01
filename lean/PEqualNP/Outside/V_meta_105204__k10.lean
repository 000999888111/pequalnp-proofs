import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_105204__k10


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

def rows_I : List ℕ := [4, 5, 6, 7, 9, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 72, 74, 74, 74, 74, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 68, 69, 70, 71, 73, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 84, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 51, 44, 100, 45, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 68, 80, 69, 73, 81, 70, 82, 71, 75, 83, 73, 76, 88, 104, 75, 78, 90, 106, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def xs_I : List ℕ := [0xe3811e738e38e38cb33332cb33ae3800e738e38e38cb33332cb33a, 0xfc0f0f80927f03f0fc3c3cf3c2cfc0f0f80003f03f0fc3c3cf3c2c, 0x24922297f00927ff3fc03f03fcf00000003f00003ff3fc03f03fcf, 0x492ff42124bffc953fffc003ff0000ff000003ffc003fffc003ff0, 0x9244494bffd24920fffffffc00000000003ffc000003ffffffc000, 0xfff88003ffffffffd5555451540fff00003ffffffffc0000000000, 0xfffffffe4924924a2aaaabaeabffffffffc0000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x11
  | 3 => 0x73
  | 4 => 0x22b
  | 5 => 0x6b6
  | 6 => 0xc06
  | 7 => 0x602
  | 8 => 0x4a
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xe0298485d87ee63fc22786f9c1e3ff89bef7511eb09150ffa3eac0d090e4e581732f928c6b0aa42e66f94e445cbcd9135945e8a0477184e542d073ee24aa2803025ff317
  | 3 => 0xfaf78af7f8045609f5a4095df53216f5f4af32a7f482f807f2811075f1e63371f06e4306edf63d88ecff7f8aec72dbcee55e5138e4e718f5e4497cc1e3b0ee55e0b80da4df213eafddfd57cddb55c478db542658d8e9e9b0d6b4b381d5eb39acd523fb7ed3227e83d054cb37cd741291cca959d9c9026f38c6844e10c1a39ce2bef7511ebe652f6fbaa7000cb9d17894b8abfa7ab3128394b0b6df0bafef0561afab6a24a656993ba604582ba10be5419de6ae969b469000975ee45496cf70109633ca279316bc65914f72018914f27088005867875d805586c77b9185c9cce384f7901f832c61de819789bc81841be280f75a47808c36c87ef71b277df81fee7d6fe09f7ce30aeb7b5c98b07af2a27c76bb87b9736caf9d728627537251e67071d7d5817176c3b87169741d6d94dd816a32857e693f4cb563c329ff6386d4e460a6f7305ebcbf005d452a9959cf111157b34f46557e39fd4b5acc064a4f1b394a098bc44796a3ad4700b90d463dde0d3ea6d2093af8a50f38382cb5373aa568304f7c7c26c3039a260b680521740c191f5e457d1d1fac3a1d1ea30a15488a531310572610e397b20f85fc2f0f4b34e00c4286bb0c15eee407ef3ec406c84cf40684c58405f163d403981719
  | 4 => 0xffeae932ff47c602febfe4d7fea69c0dfe723e8afe66a2ecfdb0813cfda769d2fd4cc070fcc72807fc3e4616fb3d654ffb0c1996faa22362fa5f3ae5f974b9c5f7b3498af7abf632f720d214f66c4302f66b089ff65ccb45f628d96af611753ef5ff5aa9f5974fa2f5790a39f557a501f48fcb57f3a19335f374a530f285c687f23cf5cff233e28df1a25dfcf136ec9ff1200b8bf09f71b3f06ab927f04f4680ef62ba68ee36cefeed1d4e67ecb4c409ec4acdd5ec17e40cebe17bb9eaf75f31eaa51e21e9d227fce94f33b5e8d0c948e83e8d31e813b312e77371e7e748b3c5e608ce95e5d069d0e5c321fae5acab37e58a9b7de4fce692e49ae387e446e3dce41c47a5e3ed0ccae3e92017e3ba7138e3a4e7a8e36a7078e2d04e1fe173d61de0447281dffa879cdf09f42adeff77fbde543f9cddef743dddd953a6dd6f5d72dd5c1c6edc9cd595db703606db4d5ebddadada82daa89b41d9df0e1bd93842afd8978570d827d6c6d7dc11c2d7b7825bd794898ad76e9c90d724907dd7102f7ad710250cd67d5bfbd6282cb2d61c3210d5f037f7d5ee5437d5eb39acd5dc452ed5b559f0d3d06131d3c56f9cd35854f3d3572ecbd0f3cbb6d0a49cbad0466124cf9a0258cee2b8c3cea9bfdece620ce6cdb5b866cd7cd4dacc1d487ecbfe464bcbd13beccb684187cb3179d6ca769118ca6a92d9ca5bade0c9985615c92c5efcc915f059c8eaec65c7fe060cc7cd27d4c752f363c70835dac6384fb2c624e1d8c598203dc53bdd83c4da14aac43c296fc397e11dc36d1ec4c30ece01c3099930c2bde355c298e5e4c210a695c183d0e1c13e2fd0c1399b48c12b1ad9bffd5ea6bfbd1be8bf9ef3bebf936872bf74a358bf2a1656bdbf189dbb5c4dafbb3bb7f2babf6632b9f86b73b9e065e1b8172d75b815ff6ab80d7593b726ed49b6c0c2b0b6789b77b60a3a13b5ab5ddfb4413d59b3ce89f4b369c9e6b235a377b1aadbb5b192c395b0cf474aaff4332caf590423aef84873ae37cdbcade012abadadbf8fac9a0c8fab980301ab70fb5cab6c42ccab458f10ab2e10c8aaabf8acaa6a2bd5aa50fa05a996bcc5a92b0ecfa8b6bd4da8b1b04ba863eff5a8279adaa82640c4a73da70ca716e94aa6f29ef5a6a0ef90a547bd26a4f2c3aca44946caa35d84f6a2ac0f45a1f03e6ba1e5f08fa0aec453a044ce1fa0260dca9fb4f3249f4a14aa9eb9e87a9e6fd7079e1bf4ef9db0e5719d1d55369cb35f029c73e53b9c54153c9c0db35c9bbfb9b39b84f2649aa483979a91f5da9a1efff39a028e6597ff29ce97ebba9396f0a14e96e6255e966afa5895a4e6f59523c58794a76bb39428fc4893f71cb393a77e4793a2c78392187c9091ab28dc91955ac2918943109172b01e911f4cdc90f06de490549540904627369013fa808f8302898f8044cc8eefe12f8eaa51ba8dde92b38d9c52438d8f99578ce832198cba12c98c501c958c3769a38b70d01b8b21aff78adea4038a57b9068a56cfa6881901d2878359518731488086a0e62e868d5ee18682e2f18620280f85ca730985982722857f69e78523a7ac84db5e3284d3e45c84c7fc1e843e139284392587840d3850834797ff833ccdc9832c02b682aa070c81cfde5281c7154481a366eb810d2e8b80e8f03080087da77f996b057ef71b277eaf6fd67e35083d7e08e4747d9eee407d31c1f47cd8f2ab7cd039597c2e08147c2d21b47bfb85ae7bdb6b5e7b5dfbc77b5c98b07b5768d27af2a27c7a2ffb11797b01467967d37d7929e4ec78ac9957787a3f1e780bded777dd131677694fab775c553876bb87b976262bb375d755fb75a69b8d7541626c73c968647340639e72d5401f7242798b71980ec17192618b7140247e6edad9586e765b8a6e520c636e3c9e3c6deb25e86d6b4b786d63881c6c72228b6c3493246b63c9906b5afc386b490efa6af426656af321476aac2dfb69d07c8867a89c6a6769d058675c64b7673463336614d20f64fdc2c9649aefc76400290b63dd0cb36297c4b9624220996241d2366224f73561585229611f2e8e60beafcd60556ba45f2306c05ccbac695bb7cff05b51f4ea5b3b67955a2a937059e2a0f059dbbb6b5867596257b11d1c5699d76955ec07c7559aba9755845da85426c225542641b354004d0953f18b5b53dfe01e53d9deba530715be51790dcc5114f8a350e34cb150b6b4da5059f4fe5018d3f64f74d01d4ebe87684e33723b4d258ec14cd65a914c9004ba4c4e14614bfe9b6f4b22280b4a9229ca49b360f647670c484743650a46e0bd9545ce182745b426bf4512645e44e5b80344e39707442ffa1d44022be942c7b7334208849941dab06540a5cb313fc3385e3f4c411d3ebe3ff53dc442f93dad3fc63d97b6363d7b2e463d249b793ce0560d3c799df73c28c2ea3ad90ab63a44cf583965071f394ff8a23867f4a738470e2a37a85da03760e36736edd2bd351d958c350f090133b2d0e23378d2f43297038331db23fc2ff34f4f2fd76dd22f565b982de6cd922d298fe02c93a7772c165b8a2bf8ca732bed77fb2bc5807d2bbd731e2a81360c2a75ef7f29ff173329974040298a16ee2987def0297a6c5a28bf55572851b45027dd304c2704a83b2658733d262826892600f0b025d147412558d39f24fdaa67249fc7e8248542cb23c204aa238f48d6229e1dc821a53840219709f42194ed3120b8d5601ff4ec531fa4c1b61f5079ee1e5f83cf1e034b1e1d9f15831d8aafab1d892f8a1d777ba21d6c955b1d5f9ea71c2b7a9c1c08e73c1be3d0181b3658c51a8bffa719be635818b745151881a3191854715c17c3447e1773272716fdd5da16f0c76216a05718164c67701626083a15f7074b158b91f1157e040614f59132148965de13bc073f12b8c0f611798b5b114a1fd410d52fc8107c90400f92c5330f67ac610e73c3b30dd147450da335330c9dcfd70b9d38750b2df13d0b25140b0b21ea040afdf6e00a4ee54209c58b8f0786a993076000a9072c60050722405806d1c87d06629d1b064462dd0551706a039817190358c4d20305f56a02eb816202d8bebe02bb84d6028fd8e702557e8901ff89d801a7a3de0169a251015f266100e56d83
  | 5 => 0xffe542e5ffb919efff919a11ff726096feda09aefe26663dfe184462fe034492fdebea2cfde48923fddf8a5dfddee880fdc4cfb8fdad418afd789abffd77c156fd2164fefd134df0fcf11da0fce142dafcdffcdcfcb7f36bfcb6c560fc97ee94fc8343d6fc813110fc7baa33fc625b1dfc158d74fbfd1430fb6ebf7ffb6188a6fb4bce84fb3c479ffb38c144faf9aeb4fa126911fa11870df9e71b98f9d544f0f9cfb2e5f9cf926ef9c4606df98e9363f9756957f96e805ff9433d9af91ad1cff90ff489f90d7b0ef8aba66df8a95a6ef86f4feaf85559ccf845bf3df816c242f80a8fdcf80801ecf7f3bee9f7d28506f79fd0eff76c2015f72de3e9f6f9e1ccf6f952d0f6ed877bf662bf53f661f6d3f65abbf3f645e3f4f61e00d2f5ff5aa9f5271a3af517eb51f5048e28f4f46eecf4d8e239f4d70d9ef3f9ca19f3adc1bef3a82fb3f3990e69f369da1df356ead0f301ebeff2d893b2f2770ea8f276b05af24f3ab0f2389862f2178061f215edbef1f36cb2f184f757f181ded5f1433799f108ee2ef0efa564f0d36103f0c06d54f0afac43f09f8c7ef0914c4df07041f4f0658c63f00d4bf8f0079b2feff98a93eff07329efd76ed5efced6beefc51dcaef8d3396ef8a310eef4cbea2ef3b5462ef312365eed6ec10ee89ed4dee874f6dee602273ee3782bbedcbd4c5edc70583edbea671ed9b414aed9b0241ed578343ed527641ed4cd5a7ed4740a5ed3cd9daed12d9fbed020ac3ecf84548ecd25c6aecc706baecbeff7aecbbe095ec6d0ba3ec37ad3dec366697ebf18879ebde6d02ebb7af40ebad3305eb9364ebeb75fdf5eb754ba4eb453e4beae91715eae4c68ceae1de47ea8b2c07ea0fb52be99389a2e983d92be97d0be7e9655f90e92b101fe92aceaae90c3400e8f1f8fce8cb02c9e8bf4a67e8b54c59e87cb594e8173ddde80676cee7c21390e7a1b237e7581928e7257b40e7138b3ce6fe5cf9e6f3da5fe69fbcd0e679b9c1e666bcfce6493809e6458871e624539ce5f17302e5dcae27e5d069d0e5bdae87e5b988bfe5823b8be55395ece5134c1ce50d21f9e4c6d3c0e4ba5b15e47cebe4e3f1b882e3eb6753e3eadaa0e3ba7138e37ff5f6e36914e2e366c39ce345eff1e2984fd7e2661e4ee251ab67e24350eee237ec68e217e5c9e1f99bc1e1d4781be1be1b2ce199477ee15424f8e14e22dfe14c7b6ae13e180ae12c2acce114ab31e0eaa288e0b1c333e09046ece0607fa9e05ef63de0022f1edfaf3043dfae7ceadf7b2bd6df45498ddf31b2fbdf0207a3deba2ff2deac183adea3545bde933f3bde41f5adde3d8783de35a3e1ddd7ce5cddab0491dd22b999dd1f8bd5dd1463dfdcb9de2bdc9fefc4dc8c8089dc78d06bdc6db10edc4aac25dbd5ae03dbd2188fdbc64651db916744db86eb54db709e0cdb5953eedacd1c48daba406fdab7888edab70885daa89b41da45acebda212bead9bd4767d9bc7b3ed9bbe2e6d9bb4f60d9abaa6fd999c924d98b3c51d96bd8b5d9289cfed9277e08d90c0187d8c9c23ed8c0763bd897e2a9d87f9cfcd851d7ecd848443dd8197327d7e64116d7d3a4d4d7af9c2dd7af7925d76686e8d72fe672d71abd62d7102f7ad6f06263d6b94286d6a998cad69ac4e3d66550fcd6578c1bd64beed2d641c2b2d63620b8d6361621d6037a8fd5fa557ed5edf0ffd57ebfa6d5603e99d51a4553d5195776d501f3acd4ff806ed4f55b36d4e6ed2cd4a2f96cd49087bcd451b259d423c87fd4210ac2d3fd2754d3f584efd3f3b6c9d3bcdf74d3b9d570d37d228ed3572ecbd33b3bd8d301b48cd2bf87e5d28d7bd8d27f58a9d27075c3d23d1839d2256008d1cea4c7d16f00dad15ec405d15ad8bfd159fe2ed1422ed9d124269cd0f0e28bd09d48f3d087906fd069ff9bd0387d94d0119611cfe74169cfc854dccf882885cef87efccef7959ccef26b34ceda02e2ce84e23cce7136e0ce565f9dce14fe37ce0468bbce035d00cde2f321cd786c67cd6a66cbcd324787cd2c2da1cd18dbe0cd182d0bccbc99beccb9c7c8cc4687a4cc44ca98cc3df7e6cc241f47cc171cdacbda1f29cb8e5029cb831b59cb41ac24cb33e6c4cb2e24d7cb23a8e7cac0ee05caa6a7f5ca57f449ca526569ca427c69ca36e07aca202fddca1ead34ca0a9b1dc9dd92e1c98da450c95796d6c930335ec9234f22c8f677f3c8f1d7d8c8e1ee2bc8d9eb7dc8a800b1c89c6dd1c867eb01c865e47dc836235cc7f202c2c7c587c8c785a84bc779615bc76d767bc761f7c9c74ba23cc74acd02c71ed2bac6958b41c6825d3fc670a448c65bd442c64a868cc6442ce1c6361cbfc6196a88c60e78f3c5b4580ec5adf481c589b626c51c88acc5159ae6c5114454c505b0d3c4f5daf8c4cf21c3c4a1b22bc46f500ec455a49ac40596adc397e11dc36d1ec4c35035ccc326be3dc2f92f16c2d5ce33c2a9aa6ac2807716c276d03cc26d70a7c269bc4fc23fb436c22bfd94c1d287eac1c21d9bc19e5f42c19353b7c19293abc17d857ec14093f6c12d9e31c1260e76c0da5838c0cde7aac0bbef99c09c4ba4c092c855c0355379c030b84bc02df9a0c00034febffec1bdbffd5ea6bff82ec8bf9f29e0bf936872bf8f3f48bf8b9d94bf750959bf486142bf3e4630bf2a1656bf2845f2bed0c107bea82407be906d71be86b769be52eb24be1bc73cbe089973bd9066bebd6a66bcbd624f18bd4a8ce8bd1f4955bcc5a684bcbf9a6fbcae1c80bcaca4cdbc7dd90cbc587661bc3f7d86bc358577bbfd1b2ebbd1a91cbb899e8bbb5c4dafbb39e98dbac8d3d5bac6f1a9ba962aaeba847648ba61d132ba476183ba470f63ba14b2d4b9fb20a3b99bfcbab983baddb954c093b93fc565b916925fb901fdbcb8f99721b886f12fb86a2e5ab850190eb7f89d71b7e12994b7b6933eb7231e01b717dc32b6ba0b9eb638d4b7b6332781b5e0ea74b5dbac37b595e7ceb55e3500b552a287b544c969b509e683b5066c37b4f85868b4f5744eb44a3cb2b4272654b37b9f4eb313254bb2dd6432b2dc9f7eb2958eecb28bebdeb24f98fab2127e2eb208e419b1d224f0b1ccaf15b1c8bb27b189a0abb15c52d3b112e881b0b80c6ab0b02d31b0af5751b0983296b08e1d42b030f936affbc22eafe9d4f0afe58a6daf94ec5baf93e73daf8ad177af658630af20ef9daf18db0daf13d4ffaed74439aeb226beae797091ae71427eae6b9422ae23bbe9adffa322accf682aaca825b4aca766d0ac995368ac496260ac294191ac0a964eac037512abfd42d8abdcf5bdabbce5b0ab7bd7b6ab340b05ab2edbb3aaf3e216aadd7a5caad28c88aab2c23caa80411caa62d063aa198935aa131c82aa0935fba9e343cfa9d4ec60a9cc4ecda99eeab9a8f878fca8a0ef01a86d6a68a82640c4a80a6216a7f8a404a7f46736a7e4bfefa774868aa7388aafa6f29ef5a6e2e68fa6e2982ca6c5bd2ba6c1ed44a6a0ef90a5f7383ca5bff484a5b97e91a5b91060a5b7ed44a580c827a567ac95a5536d51a5226f10a4f6319aa3ff1529a3ca14a7a3c3ccb6a3b9a4b6a38733e0a384f560a31850a1a2cc2e14a22c640da1b939d0a1ae7ef6a1ad1546a16efbb4a16e682ea14d0358a0e191c4a09a52eda082cd3da012227b9ff2bae09fcbf2119fa20e3a9f949dbf9f9431ae9f8692839f57d9069f2330799f22b9c69f20c9b39ef77edd9ee54b8e9ed59bf19ecb59669ecab42d9e8366e69e7c81619e53e5e69e22dba69e0827c59e00f0609d8438d99d771a1f9d76f0ad9d512b859cfa95b69c6659829bf1fbab9bac42c19b6538759b3a9d5f9b1ba2539b0371869ac75e5f9aa117b19a4e46af9a3b808d99a46edf995b0296993ba84c992273759908624d98ff21b398d2569e98a112ff9880a614987aa4b09833dddd9830d06a97f7e65f977f2f49976c03cc97576a79973bcd039729729a9725f1189712e6a7970bbf8f96925021967c8a539679a71f9638d84b9634329e9619d3c295ebccbe95616f8c955c64e79553e3ed954f041694fabaf494f5189c94f0190094dc1a3694dbee5494c64f43949a47e2949351e1946d53ea9461b29d940b170194007ee593a7e70193932a6693788083937508fa9367bf0e935f4d5e935e6c549327492892d4383192c544d7927f82769222450c91cc9f8a91ad102491a908589165b9a6911781fe9109768e9102f1d190eeda5790eb3b0f90e5b67890baa259909f6165907ff5829064fe469064990290454cea900ce9ef8ff9eec88fc2ee018fab8d748f9282568f30768b8f25a5528f253ee68f08c1f98ee324dd8ebcee928e8f3c0d8e8209218e77bbc18e5426ec8e4520df8e3dae688e39475c8e2ab36c8e08c30a8ddd217a8dba5a818d8e069f8d8ba6ce8d15d2258d010bd68cde7ad38cdaff318cc449c08c9482fb8c4b97bc8c28b9e18c2798fa8b8185268b81838b8b65591d8b5163fa8b09b6568adc19ce8a6ede1d8a54ecb589b32a5489867df989845cfd89471e2188d4f01988a2f1df8871bb338870589d884e02378840f30587cc5e9b8792d74f877722d8876ccede870dec0186dbe0eb86cab5f286a94a8f867b765b8679b22b8670b5d4864cd123864b70678645b93f86111ad585c54f03854691278536e5b084db5e3284bb2cc284a3c6938499b698848e335b8463fe54846185e7845a724c83ed071383c0c550835f05eb835a8f9d833ccdc9832948ab82ee42e8829c6792828f308d826508ef824e05bc824d32fa82387c2c822c98c981de24be81c5616f81bd506481668c99814158f28140b25d813578c8811a63ed810ea74780e1540180c988e080c7a0d3808924e98055bc398043e1318037f83080279c0a8026802f8012587580121fa780009f8d7fde0db87fdc234f7fc78c9d7f69ac0c7f4c0faf7f3fc6677f2de70e7ebfb1fa7eaf6fd67e575c047e484c0c7e35083d7de48ed17dde6baf7dda970e7db9dc4b7d9917417d79a5c17d61d1b97d53f2ee7d419cba7d31c1f47d08ba9d7ce7d4207c4923967c32e1057c01a95d7b9242a87b8e98b37ade85fd7ad554ce7abb0b657ab5a6407a8703c57a415a177a16016a7a1301a779be5b8279a26717797a51d7793050947928efda78b3775e7899150d78848b5e788167097872f4b97851a195781998ea7813a91177d9deb977b526d677189efe76e1578e769a424e76871ce9767be9f27666ed4575fff50675b6f61a7596fc057573b1497522e05f74f3106374edd1c174b7965174b702cb74941545748efea0748da193747c2a60745eefe57457894c7418e7a974101e9b73939d13739355e2738dc6fa73859dde7382714e737f07bb737223e772b751ba7287938872574a2c724d61c571e03b5771ca55d6715852da715585297140247e71346d6d7133bdb3712f84207125d82f70b7218070999069708e3df1707e119470664673702e4491700fde16700865cb6ff42ec16fdc9ee36fcb0c506f7acb4b6f21fc026f16b5756f15990b6f0b47026eec17e06ebfb5a36e81c3596e448f056e3806366e2adce46e1b32506e0088176df6f4826de74c346dc99bf56d1b28ce6cdf1ad56cd9e30b6cc681c96cc5d5f86cbb28b06c9c5b706c8e7de06c7df6426c7904686c5a8c056c4d196c6c30d3216bee0bdf6be675436bc40a9d6ba7f4616ba56e316b796b076b579b1e6b3935846af939336af5a2ae6ac8ec7f6aa1b6a66a720d376a261c6d69e94e8069de17aa69d767fb69a91afb698b9cf269725828696197c46930b084692c2e40692608c16850f6226823874167f7518267578607674de2db66d5b50166d1eef866d1244e66d0102166baee7b666f12b06645fe3666446616664208ef6635b327661271bb6600655c65fb99e265dc862665d8ef3e65b1f5d165abf6f5659f752d65895aa5657feabb6569998e654164c0651648746501af3764eeec8f64dbd9db64d142f964cc062b64ca1a8964b524a564737ddd64601c9b644587ac643de0ca6415cf4b640b65f963f13fe463ef182563dbe15763daef8063cc157262bdf55262a4097a6267f995622afa8e6229f5806224f735620d5b5161f3eaaf61bfa56f61764e0f60d8374260d766ec60cde62f60c7ac1c60c6d1dd60a9ad32609b15ba6084960e60342f3f5fd71ebb5fc0cbd45fb884a05f90ec545f4cea345eb833e75e5f294e5da4058f5d958cd55d9218515d8258cf5d580b0b5d3c2a9e5d33edfb5d250da95d22690f5d1074b55cf537525cc10b105c88072f5c83509b5c19f4525c13ed1d5b9e9bd05b411d0e5b345fd25aed2d665aebbfdd5a581c2c5a2c57e75a1ec9fc5a12bff159dbbb6b59d08f84597d6c8a595f1535592e3b3e592a2bd459208e06591523c958ac7c4d58aaada5587f804d587c15a45874bd0a585ccd35582561be5824e8c5581d47bd57a30ce95773879b572ee8535728952e5701667e56fbeeb956f30d9956bfb0655699d769562c3a375626160a561a5151560c40d255b0ff355575f5be55560588551d563655129c9654ff46b254bb6e9b546e008c5457ac1454338b295425547154103b70540ea51e53d8682d53a15b80536b774c53648889533fd2b7531c5339531489a952b246a952aac24e52720d3b5271f20852443ef35240f57c522c493a51fc600d51b9eda551a9a3385142af58514215f15141d41e50fcd2a250dfbdff505e1a635018d3f65017033850130524500519b54fc2affa4fb9c3394f9ebcd64f7219134f3691c04f00974d4eefab384ee67d314eb6148c4e6651854e33723b4d9166634d77ed594d6b3dd44ce9cf4b4c8696574c716e4d4c276f894c24c4c24c10520c4bdb54c24bcd25fb4bc21d404bae60e14b728e734b2372e44b0363114ab979864ab062b94a86ebfc4a6651454a623e774a61399b4a4f0c2c49a3c8cb499f375d49928dc24966771548dc0b9d487be18f48685ad8484d24cb47f98ac847b86beb478c4758477984b4475c4acc47595939474ed3b44700cd6346de5f4e46cc2a8646a434a946a04fce4698ac4c46691ab246495660464869d446372c33460a684745ffec5745efb72245ccd8d345a5b0ad458633794511824845111845450f226a44b386e244af5a29448baf2d447c58504468fe2e4459af25441988c74408bef443fddaaf43f2930443cf7b2043c21723439647744376df2e4361fd964360aad2434d39c94347620843451593434100e2431e3dd4431c9faf430768e742f3a40e42ddbca642d1b59342a2fe554296fdcb42732bd84268bf0e4266ca6742482fcd423422df41f2a08d414dbeaa411cde2040df0c11407c7b92405115ff40160d953facdf913f71d08c3f6532e83f42e95d3f36a67c3f1c9f003f168e853f0000e03ed997413eb8f9563e9bdae63e97cc8c3e937c273e85b40c3e4c47a53e43ac583e36bba83e157fc03d9ddd583d970b963d27d86f3d25563c3d09cad93cca9bf23cbaf2c53cb6403e3caa32613c67a0ba3c4cbc2d3c393c5d3c2e13213c1bff7a3c0e69c03bfdf1a13bdf1f363bd23cfc3bc1980f3bba87183bb5281c3b89543b3b2183ea3b0bce9a3afd91403adb5d7d3ab23b393aa020a43a8ea4d63a38159d3a19d0343a07a70439fdf2eb39e4c09439d991b539b0159f398cea7539823a71397e20e3392ad95b3929c6ec3910087d38d41284385cc818384a49d438425930381935f738156b2b37ba6b6e37a754d337a4140b3760b9f0375beee2372ec15a37268c8237238a1d36ddbbca367f7b7e3660ebe0364323f73618185d36068fef35f69f0e35d3e9c635c38a5735c0d18635b1d658359846e4356f67f235402d173524eeed350b7f22350a937334f807f534e6defc34ccf44934c7413434c54a223463b9b33444bbe33443ff0e34236e6c3403806333776495337554103369d2ac32d794f9322229ad32200bfa3207f1373206598c3200ce8431f8b9ab31c1526531be146231b465b331a6261131954a743164cc11311a2e0830f118cd30c9ed0430c29c44304274dc2fc87db42f6da4d02f28ed3d2f1ce2cf2f01d07c2ed30a892e72edf72e5f5dd42ddf02d02d6fcfef2d5a2e3d2d2236132ce995b62cc4143e2c8a96e42c7e8ba82c4cfc8d2c1437e22bfd86582be979c02b8064192b15781d2aa994902aa2de432a712fcb2a63e7f52a3d95892a3ba8362a2b61782a22d4a02a0dbcda2a0be4b329cb6f2d29ae021829959605298812a62984c41a294bd70f293ba9822936dc14293249e0291ef80428c9c5ed28bd0da028b0a90d28a594bf28a11821288e5353288dd2c5285b37332845ada327dc8e502771141a27669ee3274a2cc626e86cef26dbdd1826d42af626b1520426a21fe02673b3262650707b2625e5c726149c1825e9d9bf25d759ca25d1474125c4e07625b8d495256db1a8251a566125188fe924fd24a524965b4a24128fad2400f0d123aaba2523a03df622f5059722e6182a227a19a1223d93332210236d21fce26921dea47e21c9f31e21a6d151218bae68213d9b902120d3a02104aa5620b2b86b1fee24b81fcf30f41fc8374b1f758bfa1e7fd4161e622bc61e1d3db41e0821f21e067c751dd908aa1dcf86991d7ed7db1d590a651d48e6651d384b6b1d1f88841d0e38ea1cfc7d3d1ccda1471cc89cc11c9a7db41c7cd7bd1c3e9bad1c0f628b1bb0f5751b6247111b613ac41b5186511b4c113e1b085eae1afc77381a8f1a321a8bffa71a814a5a1a7d01e31a552e5f1a2639a319e4ca7719d2878319d1b04719c3b6a8197e6c22191d522e1913e8f11913c69f18f6526818cb95891889da1e18712fe01871272c18663597184aca5318351a8d183466ed17f7f4c617c4f65117c4ef1b17b198cb178bd0c11746754c172f1f24171256ad1660fe80165c4bd7162d34f71621669b15e2341215d8522d15b159ab154562b5153658b5150a6f3b14e7271f14dafde51456ad2b143f3f49143ac853141fee1b13f6b1e413837ebe135f7b28134d845913338f4913311f291302d2e112f4cc4a12bca07a121d9ad51204688311cab18411998345119038b9113df07511365b32110867f6107bb9c9107201e71020ce89100a982c0feedc300fee75700fd23fd10fb59eb20fa8a7fe0f0d82950e9497e40e6eef750df3aa820de6a51f0da2d40d0d964e430d7faaa50d6b28d10d5d8a890d09293a0cd337d10cc34d880cc23b590cbd16b10ca3f5490c8748b20c2c050e0c291e1e0c1cad210c01a5460bf3b95e0ba8fbd50b8b0f6b0b4aa4a30b2295780b004e6c0ad4452e0aa2fbbf0a32ba130a2af51609e98f8009e7915209dca37e09d8abc9097adaa5096f59f00946df31091daa8b091a05bd090c9ce0090c24f408e8ced708e0e18108dcef6a08ca400708984e0b088ae86808897df7080de4bf07c70d5d07aa5f2b07a462b9076eedf6075ea950075b280b073bef96072c60050706068106d26f350637b1170617043d05cbe0d4057058ff056882650563f80a055d00bf054495d0051e2fa804f0f61c04e2d0da048ff536048adf1d0421af9a041d11a304156953040b7225040b36e10407e8a203d110e3038c57ad037c881803677ab3030ef18302ec4eb40269a953025fde98022f28a901bc9523018ec1e1017af20e015f2661013dee7b0121b26a00e81d5800b3a6ab007ef62800590e19
  | 6 => 0xfffba514ffebdd5fffeb5c4cffdd41feffdaaf83ff7afb89ff6999cbff5b3725ff41699cff38aa2dff253c3eff0b44abfef1fdf6feebe631fec1402efeb30a01feae9a32feac9a99fea3b1c0fe9be699fe90e2b7fe605517fe587df2fe57abecfe3e8a43fe3cc2b0fe2480d3fe1ca552fdf756e6fdf58689fdf3c0bcfdeea1b2fdeb868cfde08b5bfdbef667fdbb09a9fdb7732ffdb75855fda82dfcfd8cdcc8fd6b9ecafd3dc134fd2f5727fd216c44fd1db175fcf0df04fcac516dfca7631dfc8c4b92fc7ed1b7fc7520ecfc6fdbaafc47438afc2d7733fc2129d5fc095887fc05e284fbd36164fbc3e3f7fbb8a228fbb86342fb8f9657fb3e0524fb36bfa6fb1a8a41fafd385afa8c8f05fa7e6ff0fa792009fa5f769ffa36adc4fa0097d1f9f3687df9ea6fd5f9a8216ff9a4315df99e9380f9999e95f97936c0f9756957f96e805ff96b7dcdf969028cf9268b34f8fd5d11f8df35b4f8dabb36f8b97943f8ac6d75f8aa32aaf8a46e8ff88f396ef8871efaf87d2ccbf84c75a6f845bf3df83dde94f834ad85f8130784f81290a8f8095b73f7df1b6ff7d733daf7bb367af7b24186f7aaeeadf7a9272cf7a716ccf7914dc6f759442bf73e75d0f71a574ef718e55ff6f9e1ccf6ed6b2bf6e93afdf6acf786f672eae6f66d750bf662582bf65a2421f63a0d0ef62a66a1f6220bd5f61ab732f5f53b79f5dfb7bbf5b5b7d4f5aa297cf5a0ac69f56e1534f5623cd6f560bfecf55e84a3f550f327f5397e0df52ee338f527b16ff4edb75af4d1bf2cf4bf5561f4a76049f4a304bbf46a150cf4671737f46683b1f4087e4ff407245af4059e75f3fac3a8f3f866def3f3157af3d2b259f3b9a103f3b07bcef3a82fb3f39bc8e8f393ab2df3620324f35f26faf33126aaf2deb546f29c1f80f29822a6f2854d85f25b791ef254784ef23336baf2161cc8f1b1007ef190f8d6f186609ff182bb77f1482cc6f1231305f1137d70f1083a16f102ab85f0f6d309f0d36103f0c04260f0b735fff095f9eaf07e7ea0f07dbbb3f06ecc7af05daba6f02d927af01a68e9efca5318efc1a416efb2b9b0ef9feefeef851caaef7e4052ef73527eef68fa49ef6661b0ef565634ef538832ef3c0a97ef3a26f7ef2f1700ef2a4c31ef23184aef210712ef066927eef89d39eef03354eee57948eed89cfeee8fd1f4ee461d87ee44927bee40cd9cee3fb0afee322498ee30bfb8ee29f5c3ee20074bee17d5fdedc3e42bed76a999ed4f290bed4bde26ed48fb40ed3c05eced2f92a8ed13b43fed0cc822ed059a79ecff6309ece908c2ecc706baecaf51c3ec98e5e5ec8508c4ec68a1dfec5b7268ec30f939ec1d7406ec0cf40cec09f856ebf42626ebf2f20febe82c17ebc0a795ebc008dcebb1b6d9eba4426ceb9364ebeb907718eb730541eb5e5673eb4ed42eeb28ebedeb1a5130eb15edbbeafb220eead315afeac2cd8feabdadfbeaba8b88eaa86bd9ea9adf70ea88b6b1ea58b33aea4ed8d7ea2c89dcea218e1dea0f9245ea029754e9e35600e9d85f51e9c9b529e999e310e98efdc1e9493d9fe9392f83e92aceaae922f9b0e90995d3e8c63801e8c60c89e8af9d0ce8628b20e8501daee8334c4be81f3a4ee807564fe7ec0f47e7e8fefbe7ca96cde7a96ff5e78a31a1e766a54ce72f0ae2e72d7bd4e714337de700ecb8e6f37365e6eba71ee6eb8cbae6c35abee68eabace679b9c1e66ed1d8e66ec5b0e6684190e65ce5c6e63f86c7e62315f5e608513be6028402e5dea735e5dcae27e5d26170e5c07432e58e9848e5573038e53b18e3e529539de51f4c6fe5134c1ce4ee62d4e4edb0bae4b2e871e4ade37be47e2e09e4513932e450c09be442d430e441a897e3f89efce3f66918e3c3f66fe3c18fa9e3861184e37661e7e375ead1e34df2e9e34548d3e3356d5be316dd5fe2e00c37e2d477bce2a8edbbe29b856be289db68e28902f8e27ffa16e26aa246e25ec573e2537044e217e015e217b6a3e2014f11e1f2af5ee1e92c18e1d63cede1d3ac91e1c779b4e18ef4e9e1749eeee1548070e140bf92e11de555e11c5156e1071f78e1070893e0fa3451e0ec1a6ce0e82275e0de393de0dad82ee0d2f6a4e0d14289e0cff309e0cad2a6e092c1a1e07c85dde0785f2ee06f26c9e04d08b7e04c2c06e04af806e03efbf5e024d979dfd32d46df9bebcadf5a8013df35bd89df2acc7fdf1a845fdeef0ca5deec88e1deceafa3de933f3bde75a724de4c1af2de3cd5ebde214ac7de0984d7ddf9440bddf7b6fbdddc6e42ddbae885dda92843dd9f4e06dd9afc14dd2ae79edd18a4f8dd0d891fdd083cfadcbefe9bdcb8d0d3dc8cf0eddc68872bdc5b6930dc556c2ddc28e8f7dc1e5b70dc0bf931dbdc92f9dbd2188fdb9ff682db9846eadb6dbdd7db3b0d4edb0d0742da9dba33da894d85da7d68bbda6f79bcda57c355da365e05da023582da000690d9fdc808d9ea90f2d9e59959d9cec180d9c9258ed9a75744d99162fdd970fac8d9696636d95b2a31d93417d7d93098d5d910a7f2d90e19e0d8efa7e8d8dcc8e9d8abdcf7d898a01ad86d57d8d85c619ad82f0133d8270cdbd8197327d8194679d815cef0d80d0c5cd7fb09c0d7eec7fbd7d1be70d7c23fc3d7ad6fc6d7a335fbd78fd912d7887f97d7528dcfd748c1bed733bdc1d71c4db3d703646cd6e0b9c8d6c10806d6bfb749d6b4a071d68d8a87d6578c1bd62a9394d6067f9cd6035b61d60258d4d5de4ef8d5da77b7d5d1e513d5b847f4d5938a01d5740826d5690b71d55bd902d54a4a25d51f1424d512ea09d5055ef8d4f70a4dd4f29003d4adafe5d49ab4bed45320a3d44a4314d44022c4d433484cd4283864d40756ddd3ded9f8d3d78fa2d3d13c81d3c604dcd3c5e82dd3a7a62ed3a7045ed3a3f885d377202bd35db488d35d44e8d3443fb1d322cf17d301b48cd2facc8ad2f93150d2e41edad2da0d52d2cb7962d2a98900d2a966b5d2a3d1c2d261c78fd250c059d23fa1a2d2337769d22ec1fed22c6cc4d21b42bdd2139d95d1fba49ed1f78641d1e21f53d1c4352dd1a0b472d191de90d1830a9bd17f40c9d1772d2dd1653fefd1475f97d13c5b59d12fed2ad1287313d0ec5db2d0e917add0c6c905d070d48dd069ff9bd052af38d0061f13d0060404cff229f0cfeffdbacfdd5211cfccb668cf97fecccf83fab5cf798aebcf6aabffcf51f9b6cf51da80cf2ef84fcef57103ceec3789ced132aececea944ce94bd02ce77b241ce4c611fce3a9476ce21410bce14fe37ce088066cdf4b626cdcc8e26cdc08924cdaa72f7cda819f6cda8113ccda25d45cd943d24cd85cb80cd357df9cd224e4ccd182d0bcd16259fcd08e08dcceec82dccce4e77ccb4186accb1fbaeccb19d29ccae4f2fcc7fa3ebcc3df7e6cc1ab369cbf07304cbe7ac7bcbd7d40bcbd445a8cbb5d0f7cbaeb1f7cbac2407cba950f5cb80792ecb7ca6e1cb75ec91cb6621efcb31a88dcb0fa17bcaf84d75cae67f35cae5b550cadce200cad15a36cabed37cca9e03e7ca6906eaca4639a6ca436c5fca427c69ca3605c8ca10ba81ca0e2856c9c16915c9bf2525c97a4802c922b6fbc9024bddc8ff6059c8d6a972c8d5a3a8c8b19475c8aad773c8a3a49ec87fe18ec86e30b1c86bd12bc86604c3c7fb5593c7d401c9c7c87f66c7bd6b0fc7bd29f0c7b72360c7b5a941c7b4fbb8c7b38fd1c7ac2d67c7aaa647c7a080d9c79c2dd6c78fb57cc751e3d9c73d2d88c73b48d8c72ff683c72731bec7259ea1c70df2b9c6f74c51c6edf8f0c6e46385c6dcd791c6c6d191c6a87729c67eeab4c657f11ec64a868cc634a615c62d28b8c6256380c624217bc6122590c6017cc9c5e17853c5deea63c5d671e1c5bc9631c5b0a833c5af6d3dc59f1667c59a7e2fc59232e4c58219f7c56866c9c551ff90c51fe26cc4eb15cbc4d0ca43c4c86200c4b8d059c4b2e59dc46f0510c4685293c45cbc30c443ae99c438df4ac430ec82c428206cc41619c1c414640fc410303cc3b72979c3926511c38ab28dc3778cf0c36132f2c35035ccc34589e6c33d0aaac334a4cfc32763a6c3266014c32560b1c31f1dbbc2fbde21c2d7ab18c2d5ce33c2caac7dc2bba19ec27b5d04c277b19dc268fa6fc239dd37c237e958c23188bec22fc57fc223e944c21a6bb7c2183ff4c20da74ac1f5bf4dc1e262b0c1d846d3c1c3e333c1c21d9bc184aa35c1790401c15e5a05c15af066c15822cdc14c973ec1222523c10500cbc0fa839fc0eba46ec0d3a6fbc0c6b520c0b06684c09f68f4c098cda9c05e674ac03f3828c03b8d51c033089ec02bfc78c021dfd9c01512e4c0020605bff7ec60bfcda361bfafe9fdbf8b9d94bf7ab317bf7993d6bf65959dbf632af0bf5d1d3bbf5bd15bbf53a85fbf2c522abf27c9bbbef2d456beee52f5bee2200dbeb3c79dbe976ecbbe8dd3efbe7adf5ebe7674f5be602631be4b63e0be472a6bbe4117a8be3d7b8dbe2a9035bdbe4013bd9c6f02bd921bb9bd90c752bd7cf01bbd5cc8d8bd543d54bd254645bcec6608bce26508bcd7985ebcc5a684bcc0b311bcadd09cbcaabb66bc6a73abbc59b347bc53a474bbf837a9bbafe268bbaa98e9bb7b79a6bb3b0844bb30fabdbb22ccf6bb1dd07ebb19ccc4bb07b33bbafc3b43bae6cf62badc2dccbac0c8a5bac048e9babb5de1bab0f458ba9a4580ba939ac2ba6e0c5bba498755ba48c059ba443f1bba43f41aba3fd210ba32c3beba2137c1ba1fc7dfba1fa071ba1c7dfeba14773fba137073ba0e9903b9f31217b9e9aa8cb9e6a7e7b9de4d19b9dde6e9b9c3a655b9ab0120b9a2b32eb99ed036b993d659b98f1304b98e97b7b974905ab9561ff7b951aba1b9413f46b9312edfb9265da6b908c50ab8eaae20b8bf1d15b8b9ad9fb8aa5e3cb89aa782b88bcc01b887c777b87b7950b867e70cb84f21d3b83f9494b82f6d2ab82b09a8b8233744b7fcfaf8b7f0d7a5b7dde180b7ce887eb7ce79c4b7bcc9f0b79c00b1b797865eb7953ec1b77c2e72b75394f1b7538db4b7537a54b73446e4b70c4ea6b7088aaab7046c03b701666ab6f45487b6e31c77b6d30b03b6cc5ea1b6a2e356b68cf666b681014db6777503b67625f3b65619ceb64ea004b63c4d7bb61eff33b60ab86db5f918d0b5f64b1fb5e0ea74b5dd5f45b5b610d5b5b33ce3b5a58674b568ef93b55768d3b52f019fb51ed78ab505cc2eb4d4016fb4a89086b494f4b7b491af72b48c7c2fb477c505b471532ab46bd246b4613df2b45e9831b44fa330b440c634b426d3dab41c70e8b41b9141b4188da6b3df978bb3c31df4b3b65f01b3ac0cf8b38cddd6b36a2589b35c78f5b3592402b323618fb317c741b2e554fbb2acd997b2aa7d71b2a31ab0b2a14e0db2824705b26a61ebb25fc5b7b25969fdb24d4b0fb242dea0b2174a40b1e83337b1d502a7b1d4a6ebb192c78db17fe0cbb16b278fb16537f5b13e581db12f43d6b1230d3fb119ca5eb1153266b0e40c9cb0b02d31b064d093b05e003bb05dc694b027146bb012d414b011d329b0079938b0016b70aff86114afd9fb7aafbd9b8aaf9b4d51af94fac4af718394af6852acaf3e8632af16c6b7aefb8a5baed57917aec6e263aeb64b52aea17fb8ae8a1476ae8886ddae7edda0ae7c76d5ae782df1ae5b2aa0ae49e0f1ae3e5eb7ae3881a5ae284763ae1fdc1cadffa322adf68706adf05315adefe131ade654d0adcd861badb81459ad57f3caacfcee8aaceee0e1acedfdc2ace2d219acddf491accba023acb99565ac981778ac953a66ac7286b9ac6a0f22ac620d54ac384285ac2866d4ababc85eab966f60ab55a6f9ab4b0713ab43a45dab3083e5ab2edbb3ab24cc79ab239135ab01e8f8aaff1612aaebd098aae52c0caae2cee5aab337b1aa9c5fd8aa89dd3daa659de2aa5cb262aa52bbc7aa502dd7aa449985aa20b0b1aa0a5f84a9e940cba9d62524a9a52ae3a97eda1da97a727ca97208efa95d82fea95c3d20a9420db7a92b4724a91d9116a9156742a90fc405a900e291a8fc3f64a8b69541a899a112a88fde1ba88df0fca87ca74da86cd0d1a8514007a810cde5a80ddc43a80ae66ea7e54725a7ca15a6a7b6cc58a7b1ee4fa7a560bba792cb5da7926406a79237d7a78deb8ca76f7e11a76107b2a75eb0b1a7501226a744cf70a72ecacba71960e1a7168b8fa708bf8ba6fe667fa6fa4461a6f432d1a6ec9be1a6e2eb28a6cbc084a6c5bd2ba695b037a669e882a6606b65a649efbba641f206a639686da62cb977a60fa334a60ca209a5f5eda9a5f39a24a5e5b77fa5ca30fba5b91060a5a4a033a593ce48a585861da583a731a578fd38a56d04f6a5687212a563dd5aa502e620a4d5fa9ca4d4f535a4cdb00ea4648e63a431b24aa421d9b7a3c68e6fa3b61668a3ac358aa385788da34a84c1a340cc6ea30115c1a2f9517fa2f93688a2e7b869a2e13beda2b86ddfa2b12a0ea2a63227a27a028da27792eca2549584a25216bfa244cb85a23e0ba0a23652cba232de47a2231ec5a1dcf094a1c5d39fa1c3d722a1a5349da193e2cca18f4366a1611824a14d0358a12f26d0a12a98f5a128cd25a1241691a1204d90a10923c1a0f26117a0ed67aca0cf2400a09ba81da0920af1a08cebb7a0895fe7a07aa426a0584459a053b795a04b1b34a02e4ebca02199db9ff5e4989fd2c7039fd031d09fc09c2b9f8692839f7eb1da9f78b1d79f4dbb0e9f3b85a59f37adbb9f35ac7c9f32b6139f26ed579f01c7af9f0028bd9ebe5e1c9ebdd54a9eaf49fa9ea1883d9e7c81619e40e8129dffdb2b9de69e849dc8128b9dc153fc9db5e9bf9db246df9d9ab8969d8c06fc9d531c4a9d4d42439d4ac2cc9d1cdb9a9d0c06049d0a03b29d0181299cfbcb939cc94a739c9c27f09c9728c59c871d689c82ff869c6adf459c6884b59c64041b9c250dc59bdb51329bd1dfff9bc97bb99ba1a68d9b9cb4af9b87ee259b8496289b82c9329b60765b9b5539c79b3a9d5f9b39c6819b30857d9afb8a1a9aeb56fa9ac704ca9ac4d8fa9ab673bf9a93198d9a77235d9a6534359a6299969a60e1ad9a52cdfa9a4ea2b99a39ad5c9a2f2be59a1d6ca09a1136e199fff65d99a46edf99a045139975c35599679aaf9952bcff993ba84c992f418199292894990ec68298f0516898ca8f1e98c806c498a6762298a0a87898992f20988db45c985aee8b981e453f981dfd1c981964e098137229980c86b997e3fa9397ca677697bd192f97a23b91976119b19737138397288e4696e1bb7296a9cd8f96a03f20969ef9e3969b47f7965ab39b963f6dbe961e89d1960a699f9600287095d4470d95d03d37959d98989586dda09580891f958083f5957cc93e957a235b9579904e9569168c9560da91952dd2e79520e170950d1c97950108dd94dbee5494b7c92e94a5dfab946c73b8946abfc09461a856944d9b68944b3c8194367f4b9432bcb99402432793f6cd7a93ed838593a15d439395044a93788083937858609372ebc09369e7469356da82932eaa4d92fbaceb92f8849a92d4383192d42c1d92c4630c92a77c5c92a0def292463885923070c9920c03ca9188828d91753b1291687b8f9165b9a691543513912f34de9112344390f59de390dab65690ce21e390c58ab890b82bb490949a97904f26d79049f9b79044591e8ff5693e8fd9a7928fc857d28f386aa48f1b059f8f07173b8f00cb168ecf32098ecca81c8ecad2dd8eb9014e8eb672498eb5dcf98e7315b58e6cf5f08e448ec18e438d9f8e40f9028e0b46388e0afef48e073d0b8df961418df54c188de834ff8dd707a98d897b3c8d7cd1938d6f1fc28d6239ac8d3ce88e8d2681868d1101228d08bb188cff34708cedeac18cec1ea98cc440328ca8fbbb8c9039168c8c35b88c3d2d7b8c3aa4ad8c382ced8c3348bd8c19a25a8bef99aa8bab3cc68ba40bed8b9cbf8c8b9bb2fa8b837e1d8b79e4ea8b6fa9f38b68cc638b44fa9f8b3972428b2ca4ca8b0709918af86c228aea1c568ad7f2298ac4974a8ac018748a8da27a8a8634298a7769328a7640a18a5e2db98a2ee3b48a2e22f08a19e75b8a0d038a8a0c6dee89eff51589d7b43b89c0cd5c89b2483e89afe860899d1dcc899c07a3898e1bc7897562e989453b0d8938363c89282ef1891b41a5891a7ec688fa751b88ee211188e8eb8488d1458788b4580088a00b1a889fbc4c8862edaf8862dd1988629735885c9c80884bb8918840f30587f63ac387f12b2387ee5ecd87da4a0f87c9d98287bd65a58792d74f878d798c876ad1b58764554a8763de028743c44b872214448709850486b65d4186b5729286aabbf486a8f30086936683866ff3d786629a948634b9a585eee8dc85ee84a085cf85e885c951ca85ad063485a775ab85781974855880178557ebc8851d418884f0355e84ec783184e317f784c64a7a8490f41584781055842d58e7840873f183f8d20f83ee283083bab7c783a6eff083949998839021748388c650838500fb837d839e836b803e836aeca383608b55833ec4a6833ca0dc832ef3928326cef4831bb1e0830cf11782fc01d882ef714d82d7819e82af242882952c44828e56418266da95824e2b4c824cb46f823ea34e8237d18c8225e8e68221252982158d0981fe0ecb81e4397b81a3c53d818cbde5816e483d81492db580f0727280efca0980e0a34780da025380bcc57080bb969080914148808d730f807df7548055ee12804f3d3f80377b7e802d1d478025ab6e7fe966a57fdfcc907fd4b0257fc249e07fbcf7437fa164f37f8274a67f4a152d7f2bf90b7f1d05227ed3760a7ec2f0377ea86cfa7ea078a87e9eb8e17e9804317e8560cd7e7672257e6995a47e4b3d027e2db06b7e24d7f27e2300677e1ee6d97e19fd197e0a57847dddb72c7dd71d3e7dca8ce27da55dac7d74d87a7d706a1b7d61b9ee7d3e43dd7d32ea0e7d1d0b8d7d1a06cf7d05be227d00a2a07cfd8e0e7cf727867cee15ee7cd6e5207cd643727cc30d197c9c17417c98ed7c7c97497a7c8aa8547c6760eb7c67113f7c532fe27c49ea367c481ac97c44da017c3fe7077c2150fd7c0614ec7c03ab397be7c9b17bd68b997bcf87507bc632087b9a34fb7b82d5a37b6d7e4f7b2293107b0bde5f7ae913e17ae8b64d7ad7e4627ad686297aa74b4e7aa596d37a78d1f27a74afbc7a66f4487a5f262c7a529c4e7a41ad607a103def79d42b4f79bc107779974ebd799516d8798a8ca37982c7067968072a79374a147924ea42791e014a791d01c6790027d378ec762978ea343578e581d978de082978ddb72c78caca8d78c76b3978c6912b78a4002d788e9886786348f2784375fc782e14a178182a8b780ac22177f540287787de0077872a31776b6bcb773b83697727541076feb10576d1708776c0d1f076b77bf976b5ab5376a962b7769ca9117636106a7631e9a276310b3b75d0862875bd96b475b841f275a398f47565aff5754b6f01753d03ee75280976750e7e2074f1257374e8103774e5531974b7965174b702cb748bf9d1746943aa74674e087463db237440eb31740e6ac673fd3ad773f09e9d73dd514c73c39dbe739fefb173859dde7373d07f73635ced7357b09e730023ca72f9578772e577d072deceb072c14c747263cf8d725b28fe7230a9ac722547d6721095e57204adae7200977271fe288c71d9856271d183dc71953742718a5bac71772ec07176f0657160d4d67150798f71494990713c7600712b5cda710f3a2c70ca7ad670c8ac4270a731527091f0f9707e11947073b3257073a093706b1637704d609c70212a0f701de8d87008c63670034c846ff06f766fe220986fd2a1eb6fbf75f46fb63e136fae68566f8aa6116f85676d6f7acb4b6f6e64806f58d9b36f43a4396f23ebcf6ed088c26ec9c52e6ec39a966e9fb4af6e9b6b426e99a0316e9968176e7db1626e4b06a36e365bfb6e33675a6e258a106e0be96c6e087e396dd7a20a6dc571b46dbfbdfa6db0cb156da9e51b6da2da886d96ffc86d7df4156d6b86366d6a68796d59d17e6d4890fa6d465ab56d31dccf6d10ffc06cfb65c66cedf9726cdde37b6cce67546cc1de7a6cb0354c6c8ee9856c8ee1186c878de96c77dc1e6c5c0afe6c0764d96c05f8d26bead7ef6be33b316bca772b6b9c087a6b9770c86b939b326b7b34cf6b796b076b74f0ec6b7262fc6b6495c66b5b21506b57e21f6b42e5d66b393e616b0fcaf16b086f3f6af3f1126aec59a46ae1374b6acd94b56ac184ab6ab768f26a9fcec36a9277f36a8d4b866a8a9fb56a7fae206a720d376a6442dc6a4b889d6a40c95c6a28f7406a0e779e6a0ad7d569b57b1769889d6b69365eac690237896900870268da4f9568d7b5cb68cfc3b568b355a36893ff43688b1b0a686a715e68668e0168646793683773fc67ec919f67d1d0ac67bcbaa0678cf554677b5756677486e36771ddc96739609067374c81671822ce670d5a25670c685f66f0e87a66d807f766bb865d6692689d6687f1d7667f6a74665a1d99662c745e66293aac661db32c660bc00565ceced665cea73565adfb2b659c5d43655635cd65537e6165005b1164fdce2a64dc15d164c2cd0764bfd8f764ac81c564a533bf649be716648f5d2a6482d3e6647f51d66468fd4164601c9b64511004641651f06410fd256409ed8e63daa30463af8dde639f15ea637a1dfc63565b7763334d5e632acc64632a2a316329055262c7017762c4e0c562aeaaf2629d37ba626a3a586263a03c625a7710625670c862516f22623d3818622b8c616225a83a621f9dd1621d751262019beb61e9ac5b61e1ff7861d2fd6261af5636619d4333619929d4618d98d66189939f616a12dd615db87461545059613521376133583b6107e27760c96548608a9800608033d260776d7c60686bdb6049916e6047cf0d600200ba6001fb065fe589225fde53515fc7edd25fbc4c965f90ec545f7ff0cf5f7e56dc5f6b3bb35f315d9a5f2a4a485f25a7415f2210505f16445c5f0042e15ef876105ecb0fb95ec6ff995ebb2b3d5ea565945e9622c35e93ace25e6472075e597ea75e456ec35e42c0265e1c4ce55e155ba15e0de8ef5e0d31e75e0399c15dc18d0e5da0a4755d7a071c5d5d4ebc5d47b35c5d3c0e015d2aa0145d11f5d65cf918f45cf628f15cd52ce35cd16f6b5cd155c75cc556ac5cab6c5c5c77483d5c44aa8f5c22e2015c2269e65c0f5b6e5bf224525beb3b5a5bcfe51a5bb31ca35b953b335b94532e5b9142f85b81997a5b79b9db5b70d7de5b7080b65b6510f55b3a5c7d5b36f96a5b2e658a5b1814c55b14a0f75afd11cd5af6f8b95adc61e25ad4b12f5ac27a385ac22c915a9c01e25a9b32375a93e5cb5a7ddcbf5a2fee905a2e796459d8331759d71eab59c3d7b459b8df9b59afe98159ab353159a2e87a59586d9d595228415922bfd259221e9b591ebe5858f77bf658ec9c9b58cba4d958c0b41158af137c589777da5895696e5890e26c588d6f6d587f804d5871d870586cee9958175fb058164a765812e77a5800411e57e8d64c57d4553f57d263fc57c8f41257ae124757a30ce9579a7607576a9afb575d66705748ec80573c3c855734d9855732a5f156fc06f956f6e96756c61e3b56a925f256a32656567e732d566f6991565ed8a2563a493b5624eaae56070d0655deb66b55bdbe2b55a34712559a4684559515ba558a2077558734785569bfc65561727f552a0a5b551c7fbf5516dcb154cc66c454ab5e22548fa226548d3f04547c12e354748ff8545664a8544578e65436bd8354103b7054076b4553fa287553e98dff53d60dac53b7cb1d53952f435392ea72538bc05c5373ac8c534c8f635323182152fd1c6452ca7e4152b246a952b1d7d352b135775294707852713c5652659fbf525c5860523b3da0522b959c520b138051dcd12f51d9f5ab51d0536e51be2f5b51a250a7519df64e5195f38b5188ef805163014f515e3069515ddca75150369a5100b4c450dfbdff50b7498950a1a4ce5093af9a505264e8504b688b5048df80502d29fb50248703501980865004dea64ffd04e74fe089334fd8121e4fcb62264faffb884fa2bb594fa114624f9438db4f92134d4f75e6df4f6e17004f4eaf894f4823d14f43c1b54f0a62a14ed7aa204ea97de54e7971bf4e7123a74e59c85b4e4c86994e443ded4e3cd4d94e33723b4e247cc64e2169954e101fe64dff30d34de9a7904de7a5274dd0be6b4d9db1c64d8c6ad54d8c18fc4d5336f14d4bcc954d4689324d3bea704d0af3a94d03e8eb4cfe5b254cc94e714c91df184c72315a4c6bd98a4c67d3534c659c634c24ff8f4c24c4c24c185df74bec9aca4be3c5ce4bd6e8234bcd25fb4bb585404ba789a54ba6cc774ba1d6f84b73352b4b5e2d204b41c69a4b12e4d54ad8770d4aa2ec674a912e804a875b984a6569d04a61399b4a5a88204a40124a4a38789f4a212c9f4a1f3e9f4a12c3884a093dc449f1fd5449d581b549d3a42049c118a24991bc124983a3a3498396d049719e854944f81049348dc948ec7f1948dd8bc248c7495948b5411848ac3d4548ac381b488c8eb74884aafc48656666485969224841db434826270d481d709f480fd27e47ce23de47c69b8747afb77947a490d2479f0edf4790071747794f8e47640a084738c8f247112842470e7b2e46ee1c5846e91ca746e6cd9546db7dcc46d0cad44698ac4c461baaf34619a55045ffec5745fa077745db565145d4429645d2c06d45bec2a445bb76964599da4a4592fdb14588e34e45513955454182394538b92b452e5904452aa4f54516feb1450a5cb844e0fe4144c9251544affba44484b6534462301144477575443535a24432600c442098d044066a7c43d563ae43cae12943bd9d99437acfa94379734f4376df2e436f2e6b436919ce434edc844345dbf94328c75643282938430a4eff4306825942d547be42b9bb2642b6ff1d42a723ba428cb02742854f1e426995c44268bf0e426595b3424e078542233eea41fa38b141f5622b41e84f4c41e7b49841ca58a041b5c49241a6ac2441a652b6419f8ebf4193a1404191e39b4190e9174190ae5b418a350f417c96b34177509a4157fd8d4149a0a44138b48f410ffa3640f55fcc40ddc38740b6536f40a4431c40a365db407c7b92407014c740598cc7402605044014a0e04013cc0a4010780d3fdaac783fc0f6b03fb4472b3f6d29953f6a9ba53f5179e73f4ba2643f39d2b53f171d923f132c0d3f0c75ab3eb24d083e833c8b3e7078e03e6526683e4024ef3e3fd8c73e3b03783e30e3a63e162f523e059ff03dfb5a8d3df76a383dce523a3dc9b1113dbb97ca3dacdd793da1f4c73da19ef83d8b81de3d4c6c683d334bde3d252c893d0d60803cf61fc73cf198b93cec81823ce861853cbf5a663cbaf2c53caa32613c9815833c75276f3c54609a3c3db2cf3c34fe943c1e3d3e3c030b303bcea9e43bc1da2f3bad02303ba45bf13b9aa7c73b8e4d763b4eb6fd3b2514f43b14da753b105b773aa9923b3aa020a43a962e223a1dcc7f3a148a863a1367ff3a0674fe39ffec5139f3fe1239e1a09639e0532e39db033a39c6355239b8b14c39a55423399534e739930865397e68e93943e30a38c872053869527f384a49d43848f5ae3826e10f38109372380aa0183802263737f7a63437d9b11e37af811237a5ab5437a4140b37933465375a8b9f375a8aee373b0c4b3724347237238a1d371cf7073717d4a336fc903936f2b86536e66bed36dae78936d95e5d36a2995936892e723669ff50363c1007362c1c4b3625bd52360d7b6236068fef35f7458f35d66a8635a9b42935906b5f3589f9bd357e6f87356e42d73550723e353cad653517b2b534ed4f0034913924348d28de3484d5fd347dbbd4347d2c363470b9c1346b23f5342af70934057c4f33ed03f733bb7b7233baa0d13396c80133816621334fc472334f3a06332e23bf33281568331a48f9330bd6423300e86e32d5828e3279f837325f6c6c31c3b04a31adb17d31a1c58931638e61315fc575315cc9cf3158a6b5314c345e3146f0a33140f98331360baa3125e8d23110da7b30d8733830d8134f30bccce9308cb5af307b973f305dee543046f9ed3011a75a2fe604462fe014ed2fbae3862fb3b5d32f9fe6872f94e8062f922ccd2f82a4422f64b05e2f3c4c582f1e3f0c2efe114b2efb32622ecca01f2ec788802ebab2e12eb600532eb32b832eb07b262eadd6992ea0d4752e9c81242e6508d12e5917382e46c5292e33d56f2e3334e52e06258b2df634ad2dc24d862daf240d2d9659e92d801c8a2d76eaf32d72cc7c2d6f245d2d1d7b8f2cfdd22b2ce4d5442cbf37642cbd9fd52cb803d82cb6e3102c99fdef2c86eaad2c62d98b2c55b6752c036c702bfd62242bea93022bde040b2bcb43c82bc6413b2bba3a3e2b93b6bb2b8f7a352b62fe812b37199b2b1a75252b0782f72af645a42ade5c9e2add6b372acc02da2aca8b792ac519972ac054692aa6071a2aa5d16f2aa2ebf42a7d74222a712fcb2a5e74822a5c021c2a4c987b2a246cae29fdb67a29f05e2a29d8d1ac29d516dd29ae02182974f0252966652e295b211029381d6a291ef80428f89d0628f7fe7b28d7008c28d2bb1428c7418728af2a7928927e7d288c2d4e287dc4912877adf02863c647285b37332809dadd27d0090627ce6f8f27c9768c27b518f827b49dc2274eb09a27361cac2735b379270ed3c4270065ba26ec754326e416e926d9992426d8b26326d1dfa826c1cc6f26b8abc4268f4b4f26753e162633798f262ed8bd25eee8da25ed009a25dede0525dcc5d025ccf0c725a57605257345292568914b2552892e2500403f24e86ecd24c9f61024a2f5192498d1372461a67324608c94243ed8962432660623f8909823d04ac723940328234cde352341f15e233f5e8c2338002222fda28322fa9d2522f5328722ef669c22d669dc22b02f5f22a5999422a4012b22789457224bca8c22165f652213383b2208588f21fc3ce821d78d1d21d33d5f21995b9021952136216d05f6216aa3f7216a0432215dc4f62159ae4f20fc844320eb722020c0bc712071dda02003e8b71fcf30f41fb8d9461fb474271fa97fea1f6a28e91f67a3e81f6215861f60f8941f51f6d11f36136e1f3531ac1ef405c31ed3a03b1ec7dbe41ec794ff1eb66b321eb0a1ff1ea8af501e954b0d1e7656051e63705b1e5e43261e5e0d621e5d41391e5b7f721e526a2c1e4c64b61e2c024c1deb87041d9fa78d1d7a273a1d6a3d271d61529d1d4d5f521d0ca77c1cf29de71cdb5ca21cba39221cabc3ff1c746acf1c48d0f61c32b6b21c26265f1c24a63a1c0fe3f61c0087f51bde9f5c1bd8fd491bcdcd711bbf9f141bbb835d1bb0f5751b818b3e1b5dbb6a1b5d8ccd1b5c8e061b2cf4351b0616f71b006a2e1afbf7e31afa89b51aeb01341ae288ad1ad6dc1c1aa5e70b1aa4408a1a9b1b791a8eb6fa1a8281691a81638f1a6bfacd1a3fae901a3b953c1a013f441a0104941a00d04119e73a8319ca56fa19ba1d71199bdd891980e168197c6fe6197b7057196445901953efca191e356018fa5b5b18f2d63b18eb293718e4ae1418c15dbe18b53a60188cd020188a1cd6188153c8185e62dd185da56f181249a017f7f4c617ec34d917c8827e17bb4cf417b198cb1794a0e7178a1a771771f0f017604de0174958cb1747f8fe173cfa3117061fb116f30a0416eb4a7816c6260316c3bf7a167e7ebd167b8282165b990416371ef015ff6e6215f8d1d315f702da15d6b44215b159ab15ae6ba21596c51d158f5462157567401568b0fa1558b6fa1551d5e9154c4586153e0eee15384c97152f2181152e6152152d5011150a6f3b14ef46c114eab1b314e9254414bfdfdb14b7646814b686c214b547c5148b6f3f142e8223141fee1b1401f28313ec007813d4b7bf13cb98e513b8af6413904acf13520ebf133f45c0132f6f33132c485113116d16130f230112f7259812f0dd4212e800bc12b98de612b5c43212b3364212b0cefa12a422fb1283b91c127ce65a124800d4121ee488120b2cc611f2ddf911ea921f11be955111b9a1db11ab35cf11a5162211a26a9011988cae118e4f8f114a41c21138e60d112713cb1126689211153a9110ee99e910ea399510debde110b7e2d510945241107c5e1d107731f21059f30d1047f0f71035709f10353fca102f1624100558510fdcb5e30fce42c70fb03d460faee8160fa213bc0f8282280f66d7db0f61a0cd0f603a970f5b6e660f4586940f2420cb0f0bfba40efffad00ef32b640eb07e4a0ead4da00eab61180e97519a0e8022420e59f4540e58f6140e2547280e24be360e07a46f0df85cd10df824fa0dab96ae0d82fcec0d6d1c950d48c6ac0d3d33cc0d268c310d0ecfef0ce26e330cd7ba650cd6e9570ccefb760cadd0d00ca79d7e0c9f0a6f0c993ad00c9905f70c95ebe30c8fe1cd0c5f38e70c23301c0c1cad210bec68370bd5b9110bd1e9c70bc9c49d0b92b94e0b62476f0b5e8d890b4ac0d40b4173c40b3f5bbf0b3e7f300b3449190b23cca50b1b764a0b0ef4a60ad8b02f0ad6e2ba0ac6931b0ac02cc40abd8c730aba30830aaf3eee0a93d3aa0a9179280a83a6e80a77f13e0a6ebd2e0a6ccf0f0a5e440e0a579e280a52617c09fe06fb09d4da1809bfd5e8099ab101098da1600988695d097b6e040942782609287b21090baf7d08d9233808cba61a08c6c5f708bb2c2908a65ca8088b011708861700086a6ff208604d5208575bea0855f7f008479d530835cb5b0830b05308212e5d080de4bf07fdb2f107f073f00790e355074e11910742583a0740b2ed070a824a0701c1d207000b6806fd8b7606d183a106c9838406bc7d64069c2fbb06769b58066d805c0662e39605e7fe3d05e159f105e098b105a5aad4059517dc059153e5056b46bd055cb594054949ef054849ef050c4ae704d0abe104a5646c04a0faf9047257e404605b20043fefdb043f06d0042c638f0415cf54040b36e103c9be5303b768560399e6ea03981f3003975703034534ac033c1b9e0335fcb60331336c02eaeb1e02d184f802c60dac02c12e9402bde50402bdc77302b9639e02b1ab2402a8e5eb029fe9ea02901635027a63af0253a18302507b54024a71c402312cb9022b53c802153abc02034d7e020053e601dbeaad01ad5fcb0170910101673f410146d27c0140bb2301377bfb011ce315011227e3010a860b00f93c5c00f0bcc700ba992b009c46bb00963f60007dd5ae00715cdb0063fdb3002eaad0002d6fe1000e8e82
  | 7 => 0xffeaef03ffe4e07effdf8ffeff8da35cff879558ff86bea8ff840365febd5ba1fe8ada81fe742f83fe3cbf8dfe0da9adfdd1f4d5fda85e82fd8ff380fd8a9e45fd2829affd26ce85fd216c44fd1db175fd080083fcfea495fcad95b6fc8c60b3fc804ffdfc728dfffc3ba692fc3a293afc373655fc042bf0fbf45ae7fbce6bfafb860c7ffb1a5b1afb18f8b5fafd385afaef65fafad00dcafabfc529fa961fd6fa8984dffa86070ffa6e52f3fa65ee85fa56cc34fa45ba52fa336d65fa0ea712f93a0d89f9377948f90203e8f8c24cd3f861d136f8107c79f7fd3eebf7b901f2f733b2f3f718e55ff6adcfa4f688f92df6756ce1f66ca1caf668446ff659b8cbf64b2ad3f5623cd6f550f327f5416fdbf498b4e1f4941ac1f48a66dff46633c1f43c974ef3df4c28f3d2b259f3a98da8f3a7d7c3f357714cf3571148f34245aef32a2186f2d913dcf25cccc6f1631efcf10ad518f0e173d1f0c7d281f0c64f0ef095f9eaf0618891f032488cf0130191effc3ac6efeb1681efd149dbefcf6248efcdc583efbd1396efb6dc26eed36cb5eeca1486ee898c1cee5374ecee3276e3ee10e890ede2d3adedb62d38ed967347ed0739e7ecf811e0ecf667fcecad0e5aec6a88deec5aae18ec09f856ec0454c6ebe258feebb61b23eba0b286eb5f6f0aeb55338ceb3e934ceaba8b88ea2f2f06ea13c3c2e9f4684ee9a4a570e982ac3ae976c092e9637d18e90cba9ae877ed4fe8334c4be7b71121e79be4b4e79a1775e799fc7ee784338fe72ad83ce71ac883e714337de6d3c260e62e509ce5cf0056e5bad5cce5923566e5221b63e511c316e4fd524ae4edb0bae4c41cdee4a1b9cae49befd7e46ab861e4322bd8e4257c53e4208033e41977cde3cc4fc2e3b54836e3b04659e35dcdafe32fd84be3244c8be2e72fdce2689f60e24821d7e1fbe1b9e1c3407fe1c0fe11e1bb37ece19c9189e1964033e180ebc4e16a1069e1673341e140bf92e1070893e0caae47e0bbcb4ee06a41afe02f329cdff74ff3df964a1cdf5b54acdf1a845fdf07634adf040e78ded86b2fded781d3de8d3483de7e8729de53468fde2f805bde1ed969ddf382f5dddc6e42dd9afc14dd5e084ddd54c1addd50a696dd3ed317dcd52189dcbcb036dc6ae7c6dbe958f4dbe13740dbde7c1ddbcbc0c7dbb36a69db9ff682db8fe23edb8ad349db6dc561db43d414db3c0deddb15eabadafd74a3dae67a50dabf4fc7da87c705da5b4985da09dc82da08518cd9f167d5d9930a7dd93098d5d90b318bd909f855d8d77735d8194679d807fd29d7f9be07d79c72e1d7719973d7652902d6e0b9c8d6a862a6d68f0d34d67cb543d6759f21d634e6f9d6067f9cd5740826d52777f7d51940acd50848d5d45320a3d4514a15d44fa5b7d433c653d41cb90cd3ded9f8d3af5828d38ed2eed38a7e92d37c3c0ed36106d8d3443fb1d30dbbe6d2d63df9d2a3d1c2d296120ed26efbcbd2533ce0d1fbdb0cd1a3b0a6d1a0a6c5d173cc13d16d6d15d1653fefd14d43b8d14c361fd10a8e75d0c1d390d03c78f0d033df3bcfeffdbacfd2579ecfc54bf0cf170697cf114a98cef57103ceed1e93ce98ee5dce619352ce22920bce200f37ce1d9b0ccda8113ccd4c438acd41c45ccd408242ccb4186accaf2356cc60970bcc26959acbf81db4cbe74bc9cbe2af85cbd7d40bcb9c1bb0cb7f1673cb572337cb40c2b0caf499eccacccbedca9e03e7ca7c4d90ca427c69ca3605c8ca320040ca0378dac9f8124cc9f6e93cc9d989edc9c62df0c9c56125c9a858d8c99932e3c97e4aaec977fc85c9384153c904a78fc8aef165c8aad773c88eee26c84b622bc8483360c82ea9afc80c4634c801514bc7e689bec7e2a30cc782776fc77f09e6c6fd4b7dc6a87729c675175cc63f2cdec625c619c60f0e33c5c57cd1c5ad1d49c59f1667c59d1651c57dff43c56b3092c52e3905c526dd92c4e05b32c4d0ca43c475761bc46b0917c459c13ac42a0e6ec4064e95c3f8f44cc3ee3617c3dfc11ec3d09827c39e89c4c35370d5c34f259ac344d563c3413e9ec32a60c1c315e067c2f6b145c2c48a03c26f6424c24bad95c2338759c20b217cc1d813a9c1bdd183c197d032c17c7e7bc12b727cc122a298c0eab02cc0c1c650c062c187c052e6c1c04fd484c03f0299c01584bcbff7ec60bfcda361bfc384ffbf82e122bf6eb817bf623483bf59a3eebebe734bbe9f4429be976ecbbe44edbebdcfcadbbdc5b038bdb3b460bd9c2871bd840cf8bd7c74ffbd68e8f9bd5c5e5fbd5b3b49bd40597cbcd7985ebcaeed3dbc53c977bc27f027bbf837a9bbe2dce7bbc523e2bb9917f9bb908818bb8d6764bb5c8316bb3d6f07bb0ac767bae5bbd8baccce2cba4eff7bba445eeaba2ebabcb98a8420b984065bb942d931b925e0e8b8f139a7b8d20a85b883ee4ab86ab600b867e70cb845ece7b82068b0b7f87694b7e67abcb7528589b6fbeef4b6e1499eb69364b2b62fca79b6207e74b5f7925fb56b7bc9b568cc4db5530c3db54bfbdfb53d8dc3b5331704b51ed78ab51cc842b4e25ab5b4d246e4b482e68eb44fa330b42b6c07b426d3dab41348e4b3f99fa9b3c8fb94b3c7ebceb3b6bbbcb39b85b9b3876ec9b37f01ebb3703fc2b3511121b34fb9feb3410de4b33437b3b2fc4721b2dda4a5b2d42d50b2c5e0b8b2a31ab0b2952f15b2824705b26d1fdbb235fea1b229791db224712ab21eba0bb1d4a6ebb1ca91d6b1c90f62b1b1c5b6b18cf234b17112c8b14feadfb13d7899b12fa70eb12776ebb0fcd0f4b02a58bbb0079938aff1e4cdaf718394af65dd60af44189daf3e8632af24c308af1105b0af0508d2aef83c92ae85396bae6955c0ae53822eae460f40ae3e5eb7ae05f58cadfbc1f0ade654d0adb81459ad965356ad358518ad27e1b2acdba51aacd839f2acb99565ac5d8096ac4880d2ac384285abf04d5aabab6949ab71d94bab43a45dab2658d4ab25ddceab076220aa6cab55aa6c0086a9a3fd0aa976def9a9420db7a93cad0ca88e1edca8823bfaa86a37c0a82bfefca8076a19a80747a8a7e73527a7941403a76f7e11a769ef9fa7684b74a70b004ea701fc1ca6ddfe0ea6c4d6aba6afe6a0a682c56ea62cb977a6287e38a5f5164fa5d5e72da4ea5764a4834993a448521da431b24aa4105c36a40cfb3da3fc2952a3de7fc2a3cae762a37c79d8a34aa507a31e16dea30b30b2a2f93688a2eccfbda2c73dcca27c7bd6a27792eca2416a6ba23e0ba0a238306fa20a9af3a1bbd4cfa1b52f56a1a99bf3a175d739a13c9162a1198518a10923c1a0aa9ebba0a2eb01a09583c1a092ea48a029986fa00320199fed77bc9fb8fa469f8692839f63f50d9f53a5549f0a01159ed0b4869eb3c3969e89f4e59e78f90d9e40e8129e3ec02f9e1df1899e0b00589de69e849dc385c89d9f28d39d8c06fc9d627d1b9d5b0a109d5ae32c9d5278d79d4c49429d434df99d2e35639d1e6a1d9d0a03b29cfce0389ce6a5029c69ba089c6884b59c57be309c0313a09b7d6ded9b618d2a9b49ebe89aff9e989af584269ac5b0a49a9814aa9a30e4759a2c2d7a9a1dae2f99f9ac5a99ecf13299aed1379975c355991ad6099913c67698e689f298c056b1988f37e6988a365898740085981964e09814728297a25bd79751307996fa76ca96a9cd8f967abba1967119649594538695944832958083f5957a235b9560da919558580f952e39819520e1709505761f949ec7a7949b9c2f946c281c944d9b68940edcf693d720d493ab5c24939b815e938c00e4937e26ea93576c6a92f8849a92d4383192c1fe4292b752b492a6c7d992a2ca37926d05649265adf0922d30cb91ed2aee91c80384915497089100eaf390dab65690c58ab89099ba7b9098cbd390603aae90429cee902698df8ffef3168fd524bd8fb1c6fa8fa0f50f8f88c0c18e46d2808de8226d8de5be068ddd98e28d7c3f048d4465fb8cfa2f188cbe50d58c8405b28c67617d8c5488b78c3348bd8be7aa518bd98ee88bcf2bc38bc22dfe8bb1ee388b8ebeb18b89e29d8b7c43c28b3972428b33b14f8b25adff8b0d23088aa47f318a81fd648a7640a18a3327ce8a2ec0a28a1c4ff589c0cd5c89b71eb7899c33498950c19a880ff461880fce3887e6a1ef87da4a0f87c98d4c87ab14f587a7df5d87773a94875a811c8739a091871ce2c986ee0a5286cf27b7869afea7867b81da8644e1be8610be1e8601f21f85ea669a85c668cc8591bcef8568ed99851d418884a36f1684550d218454e552844bfc1f841ec68d83e9036d83e6bf2883c046d283b2520283422bf982fd417b82c6e5db8298302e8282e371828105de8242babd82312f1d822b137681cc26a081c4bba281a3c53d819c1ccb81915fe8818d4778817a695480d83a6880c85296809530498090ed3c8055cb5a8029f8d37ff75d3b7fc5daea7fb1216d7f9a3fc87f83e23f7f36f4187ec4ae9d7ea2e1557e9eaa247e94c4087dec40787dc0a9007da02f6a7d8f5d7f7d57cd667d22fc387d05120c7cd0ed2f7ccd32607cc30d197cb159687c8aa8547c44da017c3dc32d7c3d97907c38e7717c1ff5677bfb51957bedc4057bdf9c1d7bd68b997bc273ed7b7499997b5f82907ad686297aacb9457aa74b4e7a5f262c7a0596fa79e667f3798a8ca3796d14a379516eeb7948c24e7937f06378ee4008788dc9ed7848bbc2784372c678378df7781d291277f08a68776882dd77574a687755c294773341b677164f8776bd20e476959f867670898976554c29763e799076356a5a7626c92175e8f6f675e2df5975cfcf1975a16d3e759647cd752ff13874c38458749020807480dae3744b7cb17432f2c37421d11873fa0cc273c5bbf6738b16667380255f737b88aa737b73b7736ab6bf735f16047305cec772f5f54372de6c4e72d3fadb72c14c7472a4c0117295a2617216224f7174ef5c713edab170b8e75170881285706c09be70457ad57002b2746ff776376fd2f5a36fa4f4c36f8b8ae56f7f54b76f65128f6f4697656f3c43396f28b8436f23ebcf6f2213526ed088c26e9124206e79a48e6e3e1ec36e2466236df882526df1e5036dc77bca6dc4a1af6dbfbdfa6d8e91436d55ed036d4890fa6d12827f6cb238c76c6d22d16bdf0e4f6b71a10d6b6a1d336a912d9b6a7fae206a7335936a6be6586a6a0c736a6442dc6a2c00006a02087769d26d7b698c6ce5695b7e9f6959595f68f8de9068df9e8c67ec28ce67e2cd3667e2b75467e0a11367bc56f7678c919c677b575667563e5567044e4d66e9742d66c3b46866bb865d66b3fe3166681e616625bdf365fe8aec65d492e465cea73565bebdad655943846549c47965109e2164f63aa864ed1c8764a1f662649d31a5649a3ec0646612e164599f3c6415319163fd4df7637466316353352563449b5e630d4e9a62d15b5e62aa2ad76263a03c62019beb61ee25486189939f6126bd4b60ccd4be60c4d9a160ac29a2607f6552606e93676047cf0d600759405ffcb2d75fbdc4755fbc4c965f9e273f5f31c0525f1de6a85ed8da675e84b2405e65831e5e0d31e75dfaf9a15dbec27b5d99fa8f5d8bef2d5d79f3555d537aff5d4a7cff5ccca67d5c9604ac5c7567a25c4630475c2efb375c1f2d6d5bc706085b980c245b94532e5b4f776d5b36f96a5afc5efa5aec2e035ae1ccfd5ad1065c5abfd5315aab64f65a64e5f85a10994f59f49b0e59f08ad159d5255c59ab35315995a05a58fc0de358e019c058c0b41158b16c6a589ebcbd588c789258757db557eccc1e57e00bb657def7d157dbfa3357d03529579496bc56d0103b56c61e3b56a925f256a82dfe569cbf27565f5b47565968645652c91a564f3ab35645dc185607335455bdd15455b6008755a6d4345569bfc654f955f954f2b6bd54d894af548925e55402a18e53e64c8a53d987d953d60dac538f3a89538e5ae353540fd1532ed43f5312b4e552e4a3185296e2cd528047b45269c5c652659fbf521e7cb651fb457c515e3c90513a00c6511313bc50fe0f4150fd4ab550fbb70a50b5a39b509b49a15072afbd502574be4fe2e4814f92134d4f4eaf894f0a57924eeecfeb4e8d35fc4e86b3514e68501f4decadf74dccc2134dc54c404d5792274d1549f04d0b35e84cfbc40d4ce2c8d04ca449ee4c9e78e74bec9aca4b91f23d4b8754f64b342e7b4ad68c0f4ace0ffd4a97c30e4a7d78604a5eea244a4d84d24a3010c249f1fd5448cdc4da48bffc584898b27a485c5547485a585e48435274483708d84805b5cb47dce194476a6bb5472df77846f4677946eb37ba46d7104a46cc3384468e82174686011d461156f74609d30345f86c7345bda90b45ad2fb74575ee94456c3b19449d05724482005a44804b2e44789cb443bd7a8d43ac0aa643953ca44383c38e435e75224316c3b242db25884286ff8441efaf0c41e84f4c4193a140416d00c0415a511d413a7fa0412d118d41130304410abb2840b340a140a365db407c7b92407014c74059293d403e8b834032b0e73febd0b63fdb6aaa3fdac3483fa76d4b3f518e113f3dcf883f27a8ec3f135e773eec77b13e7cfbea3e7a028b3e61ce453e46efb63e162f523e0eca753df666f03de782f43db028793dacdd793da011393d9a9aed3d84a58e3d52c7133ce4a9123c6456903c12adbd3bad53d03bad02303ba4f7033b8a00f83b27cc1f3b1971723ae4cdc93a9601743a950a953a573bb23a3a730d3a3133c13a03a3973a0302d139db033a397095e4395d74c338e5553038c4f47f385576db3848f5ae3842bdae3812a42d37d1eca537a017b337900ca036ece8ff36cfdb9e361b9edb3612dccf360d7b6235f7458f35c3d90035b951733559d81835208cbd34ce587534c7d0f1347dbbd434729097346d8763344fb59e33ff241b33e1faea33daecf233d654c5337a09b2335839a0334e42ca332e23bf33126b60327ceae93279f837326cb8b532668145325dbbc732334dd43187c69a31722bfe310b60a830c729e83088afc13036e4693026cc173015411a2fee2e822fbebd532f92b6ba2f6f26612f3f53712f3dce852f30d3652ec93f052ebc3c082ea04dbf2e3b7f202e2eefa32da5d4322d95d5bb2d86c96d2d6795442d5406542d313fcc2cb2c0c32ca2546b2c6916502c2033972be7c3702b956ab82b8e79a92b4853be2b3878f82b27926e2af325482a7d74222a5459e52a4758e82a21c7a72a11084329b609fd298f28cf2982192d29538e22293e689f28fafe8c28f18ea228d2bb14288f6d4727d6335627d1c08227a26816278773322781cb0f27370c8d2720c011270065ba2674728c25df7d6a25bd175125a7ce8e252a277924f7a6592498d137244d35e12445e55223f79f732394032823712efb2364d42223235fd02302903b22ea4f7a22cb673b22be8e1b2274a75b2260f907224a5e5c21ed8c8b21cbad99218533df216d4f32216a04322169d2e9214820aa2107601f20f3fcb620b8a4ac2096b1902037d6ee2021b6441ffb9ef51fb474271f8a5a101f5453591ed084721e74f2a41e5b7f721e1534871e098beb1df068fd1deb229d1de1d9581dc0ca501d961f6f1d4d5f521d3b87e71d154ac31ce93b2d1cba39221cb9849d1c75895b1c26265f1c0402221bca49281ba42a671b5df1f81acd15001ac29eff1ac22b171a81638f1a14ce211a0d11b819bdc76b1980f30f196f8853196445901961b33c1939146519254440190f014318fe2f5818de5584188a1cd618536252183c52471810301717d638fd17c8e5cb179b9285175760aa171d672716cc5e2b167185121623a7fe161b8b1e15fd0f8415b159ab1529a44615229157151fd5ab14ef46c114d0625b14a6c9ff145355c5145161e6144e6a381418e49013fbdb3e13f08dc713ec007813cfbe4a13ba339413b8c2fb13b8af64139636fe138bfaeb132da7d51311913312c0679812b5c43212b3364212a805851284543312723b3412524b221242d96d1213991111d0748311a51622116dceb6114e9f94112ab818110519a610ea399510e9914010dce1bb10cef33610cd402b10bb19b2109c721610750ba3106fe77c10630fcb1027b9c60f954fc70f3ec9e20f3650600f2004c80eeef7380ee4b9270eb380870eaeee510e97519a0e7b2b930e6daf910e58f6140e0db0890deb89570dde631d0dd182790dba22d20da67bc90d22935e0d0ecfef0cba701a0c4daf840c3cf3d10c2defcd0be2c9a80b8ee73b0b4ac0d40b1b764a0ad9320d0ac4e7760a83a6e80a6e129c0a6ccf0f0a4a687d0a0ca45e09ff5cbe099ca4230971903e08a9747208a6edca08604d5208252ac90820eb2808097fc408030c0b07e2726f07c626ac079faa0e079ca41c0789cafa06c2a44f06ae6d450696dd67067856ff0662e39605ff156905db165d05c5858605a6566405a5c6c6059b499a059ad1d90574598305402eef04ccc27304bf629104bac69b04a5646c038f18f0035a2de90357d7ee032198f2030757f00300ec2c02d184f802b1ab24026289840251b46b02153abc0211d9a202034d7e01f3740801e89cc501dd690201ceab2b01c873bb01b5503f0153462800f46a6f00f0bcc700d2471f0095a6de006d531e0063597f002d6fe10026e542
  | 8 => 0xfcfea495fc3a293afb1a5b1afad00dcaf64b2ad3f43c974ef3df4c28f095f9eae799fc7ee5bad5cce4edb0bae4257c53e2689f60df964a1cd807fd29d2d63df9cf170697ce619352c8aad773c42a0e6ec344d563c04fd484c03f0299bd5c5e5fbaccce2cb845ece7b62fca79b44fa330acdba51aa6c4d6aba37c79d8a23e0ba0a00320199de69e84981964e097a25bd79594483293ab5c248644e1be851d4188819c1ccb7c8aa8547b74999970457ad56e3e1ec365109e21649d31a562d15b5e60c4d9a15abfd5315645dc184a5eea24476a6bb5416d00c0413a7fa03dacdd79326681452b27926e27d1c08225df7d6a2445e5521d961f6f1a14ce2117c8e5cb16cc5e2b145355c513fbdb3e11a5162210cd402b0c2defcd05c5858605a6566404bac69b0211d9a2
  | 9 => 0xe4edb0ba
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x2b21000000d32300000331300000232300000032300001120300004230300000a30100003520100003f201000047212000042310000014220000037213000031213000021202000018313
  | 3 => 0x11b2310000b13030000462230000593300000783320000c820200006721300006520200007133400006e32300007b3020000ed24100005f32300005c32400000e31400005931400005233400004e3130000142140000be23200001f3400000413140000e762100003832300000c72300003333100002933400001420200002431400001734100001932300000e33400000c32300000a33100009222000001332400008e23200008523000001f30300007c2320001b62010001c02210000b53420000672200000fb2010000c82040000c53200000c43230000c923200000b2130000402320000a134100006a30100008d33400013532000019f23000017622400001523100001e22300001424300007234200004d33100001033100019933400008922000006534300000122100001223100004f3100000212410000253130000c530400006d20200000521300009934100017c3340000f2b120000662130000dd23200008223100001420300006431400003534200013233200000924100002a21000014b30400001622100012a3140000272130001812010000f2b0200010c31400005d22100006133400008930100000cb230000033120000343430000c73240000b13040001a220200001a3020001ad2210000042410000ad3230000ac3310000262210000a33230000a232300009a3310000412200001b321000009633400000c000
  | 4 => 0x1c5315000016213000028b320001b632500055c34200015c3320003b62030001a832300012f22000005f31300000333200003924200019f33400019c33400019833400018e3250000a970200018333400017b324000028b0200017631400007621300021c21300017331500001c31200017031400016f3130001b821000035c24100016031400015e3340000252500000272500002ad3310001523340002b534000014c323000021220000146334000507b3400013b3450001373140000e37310002ff2320001c62430000a972300008723400009721000042135000011f3240001553310000442020001513010003f83400001143340001123340000bd33200004830200008d3500002f62120001093140004fb3300000ff3250001483140000db241000028a420003992210000393030000f33140000592130000f13240000e63350002b53500000603120000ca3030000d83450000d73340001c73320000d53140000d332400006a3520000cd3240000813010000bc34100024f2140000512130000c53140000c03140000bb3340000b63340000b43310001e12020000f53140000b23240002413040000b132300000531200039521400036435200009230300028024100001b3130000a93230000662030005c424100003f32300009733400007024000006a32000037cb4000008432400008132400007d33400007a31400028f3040000753340003e93510000723120001ce32000039632500006932500058d3020000643250004ca3050000352300004232030000d224100022e22100031522000018120500043833200020223000004c34200004b33400021d2120001fa20100032c35000004031400003e3240000253510000352010000303230003c820500002e33100002b32400013b3020001602250002f13100001ff24000034a3040000233240000752100003c824300031523000009323100001632400000820200000b32300012f30100003431200012920300004a31000002c33100006a2410004e12430000692410001b82200006803410003192200003ca3520001c734100029020200014130500034f2130000d83020000f220200012724200043b3050000e72050002d43420005e6351000006a2100016f24000034973200013f3200005f13040005b2a0200023c3520003ca321000006a420003496310000112140000fb2210002493010005be35100036924100059132000000b24100036a23000007431200013a2210003112210000963310000512010001fa2310001fe34100034b3510002f032300002a3040004363010002623510000eb2200001162400002bd3200006412200002516100001ea31200010f2400002b532100018c3510000066210000286310003b73030000d82030001f232000028b23100033c60200054d33100033ca400002532100000b82310005c23130003303040005ba3340000066310002a02030000d12410002eb3510004c73200003223030005a232500027a3210003de2050003143210002a130300002f20500008f23000002d2240000bd2400001483510002c335200010333200013f35000006a3210002813210002052100001603050003563030002af34100024f21500017e34000007323100009a24100009824000001c3420003b62020004e4b10000349a430001272210001583010002823510001ff2130001d722100053f3340000732410004b73510000e36200001b33240001ad3100000f220100001422000000220500020fb210000f53310000c730300054b2140001b620100006033200003b22100031230400020633200025171300025e3520002386300000d12030000612210002dd22000025134100008323200021133000001523100003f24100009632100015e3510000762150000953150000d12400002df3030003873200001ad35100000622100022f3410000282310002ce30300023b2140000e3b310001da2050001ff2150000863200004232050002bd30300020f71000021a3500000e33310004232040000f72120002032200004202120002a33040000f035100008634000009533100013a2040004a933400002f3010000e033100017a21400027430400049a33400027230400029f31300034532000027fa3100030624100016033000026a3030001353230001c63410001ca3310000f53510002842310003b52050003382410003c82200000067200000e620100001f24100014d2430004183200002363050000662210000c73340003ed35100020162000000663000044a3340001812030003da35100016e35100001831000060822000042e3340003242120000f032300002f2120000ca3340001ef3030000a9a4000007c31400037070100040a3340000a9b100000b424000044022100011c3310000c92020001d722000018f3020000912140001bc3040000d42420004c561000019f2210001ad30400020f0000000de2120000503410000093120000ab2120003843200000a970300016e304000277240000313213000507a010003b333400016a3020000a9b230001653020000702030001273130001fb2410000732320000c73500005bd20500039331500000c20400007625300038125100011e3040000a034100012c3020002f931500004732300036a3240003683240000fd32400011734100003520200035f34100035c32300004d24200028d2120000292030005122420001d124200033a3340001fb2400000262040000fe3230000f03340005f135000011b3410001ed33000017b2310000833340002a13020000022010000012420001b23210001a62410000663140002f23410000e3b420000e3b4300026a3020000c13350002e63340001823240004aa2210002de3340002dd3140000ff2410002dc3310000ac3030003706040000a53140002c631200017722000001533200024b3510000e22240005076010002413500001f822000009920400048420300008632300008131500011730100054e3500002a43340003f221200022035100028d33400006f3320002ca33100023430200029720200041f3050002803320001da23000006332300006231300017a2130002753240001102100001113140000a900000026b33500004733500026232300026034500033733000025b31500003c31500023e3040002593340001102410000b335000028522000002720200002f32500058220100002633400024433400033c632000028a3100018e31000023233400023031500022a32400031a3040000e3a2300021d33400003523100025432100001e3400002162410000c923000020b314000025230000205345000202315000006b4300059d34200002800000027b3210001f33250001683510005182010003b13500005072010001e133400024c2020001df33500013e3510001dd3140002e32030003b62420001d63350001413300001d03340000060000001cb314
  | 5 => 0xad4730000300b340003183450003832060003123420003753200002de3430007fe22100027e31200030233400027b3120004bf2310002ff3240002fe3160000632210006d43420009992260000382500002f233400038ff210000352500001c22130000332520002ea3450003c02600000d22400007cf3500001713140002e63340001ee7130008162140002ba3500009882140000c125000034f3310003fa3300004a02130000122520001d47240009732260002cf3250001aa2210002ce3450009953200000bc3010001b83210001a43150002c33250001e57310000a025000020236000014732500059c3260002ba31400006532000034e2040009452020003e8341000596315000195223000091b130009f13600002ac32400005e2100009b42050002a73140001283050009422250000842520000822600005343200001e0350000845360000295335000294314000283b1300047b2210002c722300072c7340004bf2260000703010001c236000028822100026eb23000300a24000330a1000027b31400013c2120004823210002763260005d93010003d421300004b2520002703340007fe24100028d63100026b34500026a3250000d72120000382400001e833100065921400099d3600008ec20500083a3050007f023100003b25000052c60300026233400011c212000330a5100041521500092634300002b25200003325000077134000018873400021420400090073000025133400024e31500074633000018c36000001e250000012242000066204000ac2a2000096624000014f3200005aa20200011c21300015572300001425000083d2300000b23210004072240000393010000ce2400001313030008bf20500021b3410001122140000082510005892210008aa2030004c820400023d22000061720400060a2060002353140006e27300002b330200022e3160003453420002233150006c43410001267240007c136000021a32500044830500011c20200084c302000b0c21400079626000007c3140008b124300021132400020c3250008712060002083140000d52120004bb23000002e2040001227350001e5b230004cb31500044521500010da040001fa3350009bf2300004bf2250001873200002212050001ef3140001ee3130001ed33400026e6130008512030004792150000d232400013c2020008213200001e23150004143410000b62040001d83340007516100001d43240004343410001d33130001153030001ff2320003006410005c530500060b3610001ad3230001c53120001c234500083d2050001c03340003306100005ae3410002952420001bd3350003dd2210001bb3140001b93150000e834200083a3210001b53240001e5b400007d62410000953130001b131500077c3410008357320008356120000d83200000932310006f13210005eb3160001a83340004812310000a23200006a72030007432500001a032400019c32400019b315000707260000188b130000353210003a62260002083020008f73050008082060007e823100018c3340000d731500001b2020004343150001d47300003306200003ba21500003634000051c34100071b214000ab12200007d32450007f73200001d47140001fb31500017234600017133400002c2310002782200005c534000005872300016d3150000e133000070e2050007ba2250003d67300007b4703000025241000201306000ac26200000bc3210007a13210000462020007f7b540001613140002ff3020002073050000112320000ad32100015633500015532300045f3210008b83210000033030004593100001132400000b333100022324200014a31500026e63500014934500014733500014631500014531400009b30300013e31500082232100013a324000122b130000d432100082b36200051e3310005233120005f43620003c92200003e13030007b53210001fe23100056730500058b3510001283150006a03600007b4b2300012632400021833200010db1200011e3350004343610000ca34200000b30200003f36000011732400020731200018130200075a2150003fb22000094136000002d36000037f2050001266310001043340004d630100002c21000027a33200002936100028d73500032f2150007813400007f7b5300003260400066f36000083721300027d7240009803200000e831300002b2210001e62150000e13340000e03140003943050000dc3450005903510002742250000d83350000ee3120002212210005b63300009d13600006673420000cb3250002ea3130000ca315000be72020000c2334000a102400000a1342000751b340001267300003fb2300001bd3410005d42140009fb6020000b23310000283010005cd2240006443020004d12200000af3140001493050004792160000a733500090b2040006272320008df2050002af2060003083410001a02030000a23140000a133500078032100079236200009c3350006333250004072210005752100000e922100039a3200004812140000903150008ac30500040ab020006df22500054a31500022e24300005e35100010da0200077536200008031400007c33400007b33400081a30500072c6300004ba2040001072250000e13310007643600001692310001fe20200010a20200006a3240006c62050005833400000633410007513510000583230000cb321000ba136000015323100030231200034c2200007253200000383410000ef21600005132400014724100038fe010001ee72300004732400002f3210006e2b2400066a2210004b030500002b3530002bb21500011932000038ff310004ba25000003f3240000452020008223040004fb3520006c063200057f3410000393250001886350003302100001d47320000363240001262310006ad204000034304000012343000091b420003aa3400003fe3010001c8360000033202000ac93020000293240005462120002d63050007322140004e1b2000001931500058723200045025000088d3060004a273200007331000069c25100027d621000ab420600082130300000a33500022e2210006496130006fb3600003402310002af2050004e1320000300b3100005e341000ab420400048521200040d22100058b3610006cf22000067f232000459360000aaf21300017c3600001e07040000352020001e073000057b30500077e3050004f93020008283200000632050005763430006372310001226320002782300001f121400028a3150005bc2030005892040000c225000010d625000ac2a210001aa20400037f2060007883300006172310007d5301000976330000650b430004763510006092460004bf2140004dc3310004c43610002ce2020000b02240001db2250003123510000033120000853120000932020004a722500075e3400004143010006033300001072210007b4a410004f02320001983310003a132100078c3050006d36400004c02130002ac23100057f313000be32060001267320006673410005d3235000363a02000a5d7300006c932100019621400022e2260000a620200029f2060001b122600082230500041c35200005d2230001da20500014a22100058e221000a272050009fc206000188a03000650b420001f22050005a22310002fc3510004bc22100048d3410005aa20300002524000059123500017c35000020230500074030400038ff420004c82030007352050004052600004ac2020005b02210000112310003e33520004c03430000ee213000aa330300038f5010001e0304000129350000363a5000027a34100017b32000002c2140003dd2030004a23320004a33250002be3210001c02200004e6332000ac22200006507130001c230300035c35000023e30100098c24100055b2050002bb2160005e83410005592320001bd31600039f3620009fba240003106150005302210005793410003682210005652530007f77040005352350006d833400052d21500087a26200052433400056ab4300003122100010133000017c3200003cc21400091bb5100018c3050005142020004a2a020000ef2140005a93600000302300004433430006e83100009df2020006d3a5300050722500038ff4000030f2150001a02130003c8b510001b12400000dc32300051821400056ba050001992230005dd3150000c521400052425100079c2520000c92060000eb22100051d3300002a325100069d3040005c536000011e3020001af20600053f2060002d43510004ca3120000ffb510001c025100010830200038ff4100007a2100004d12050002c12150005e732100052f21400055134100056ab4100061330200074120300027e3420004b42350003933420006b230300035f2130002da3410004ae2250004e634100095fa1400035a224000548360000976350000363b510001082300001e5a5100065433500075c2050002023210003462230001c32300000a23210006443250004b62510004942150007e325200003e20100049120600033c2240004902350006413050004c03410001e6214000032b5000028735000036434300003b3120001e0b04000122a030002a17340004a273100051b33000003420000027421300010e250000ae126000056a62000049a31200046920500002430100038f4010001da2060002b33120005e730500043f21300056531400056ba0300040ab420000c620500043433200044f33000055e73100079c2500002343600003032340003ab21000048b3420002fc22500054720300046aa510004a921500065071400046e23100046a7320003337040005d9351000b1c6300007f7b2000033361200038fe400000f57310003ef24100078926300043620500026e71000038f1030007a66240005ec3050000f13030004512430004242040004e72040000b62300004c131200035c3600004182150005d73310006c926000040b32000057f31500055f3150004af360000032b410006bd2500003fb2210004a33600008162060004e722100022e22000049936200025a3120003ed2350000562210003e92260003c920400055e63000040d2520006a525000046aa310001fb361000872a2500099826000058335000027da520002423500006932060009983250004d6302000bc530500055a30500040ab430000322200005ca350000ab42050004683600005a930200003f3050003e624100027e24500019c30300045c36200087430600057430200026e2130003f2340000af622000028363000015a3410003a0323000126b0100096632500002931500094032100005724100054335100039f2030007643030005ae3510004a73240002d43610001d473400038ff320003b17310001ee62000094e3150007ed2210004303600004983030006e32520003b3251000b5f30200042a3600003373130004ba2210003b17320006172030009453350003c8b43000be62050002de2030005483350002932030006d32400003233130002122200003b13310007cc2310006c82510004cc31300056d21400053330500019921400012130500095f70400038f10200038f72100006a251000a3734100040ab410006d3a0300036c2050009083150002ff3130005142010000ef2150006a524000002c22100049222100038fe3000028736000038f1040001eea5200033d2360002db21400069e260000b7223000036b321000390205000371b230008dda030009593120004a26300006ae3300001f723400094e312000a93350000363b43000a153020003533410001493400003c8b420002593150003637030001c830500033373200038fe320006c0a4300033223100065625000008632100017b310000058a410004be3310003a62240006612520003582020001d73600002eb3320003242430000382210005633040008c02050004b331400046a6300000e9304000317350000330b3400064a332000210241000a23630000333a0300063d2530008743150004b03120003002410002ce3130003006400002f73200006392610001267340002cf2060002ce2260002e37200000e1320000310b5300065836000048c30500038f4000004893040002c123600007a3210001ed3600005fe3240000a022100046ab510001983210005402410000433200002d9251000149330000363b42000aba3400004723050000713060000d72320001fc3410005e83320001ce2040003d6b010001eb325000301215000317360000207360000300a2100045e3350002c024100098120400038fe210005773030001f02500002ef2050003532040003c235000028930500001530100044f3050003767040005f02300002ae25300034c3210002be34100026b2020002a625100081e31200046aa4000049323100043c31400045d3020002b5b230002b4b5300038fe410001d22200004492050005cf230000b323600000f57140002a1b240003c23210004143020009433200002f73300003db3410002f436000028363200054330100040b3050005033120002a1a0300027f2410007f772000027e2510003c87030006b22140002d9341000908321000b3420600038f10100040030400036931400012832100028db0300028db540005163210000917230003b163000059f25100068a230000340321000ab42030001fc3230001c23020002992030003ef3020000713300003ee3210002642410003ed31500027db3400091834100026eb54000234321000376b1000036b304000b0b60200038f6200003d93240004152140006af22100095f6140002eb31000016b2150003573150006c073100059434000020c24100024a2430002b5b210002452410005383050005e92200003d6a230000ff7120000e83120001f22060001723020002282410001e72140002262410003a33040003a033600028133000087920500039c3050001ed31200054d262000149360000284362000376b0400000d2240009d131200028db5100038933600027036000004c35000027db310003a72120001f830200036e2020003793360002852020003763040004d72130001f22430002503410003feb5000033071400020234100036b3140001e625400023c36000040a0000006823600000862130001fa3420000b33410002af2040001ae2040000752230007d13140003336020001eeb130004fb2600003533150001b220500072e3140000f531400023e3310001cd251000371a40000b52640000aeea120001a82150003123320009083060001d4b24000b802500008b536200048b2400002183410000d83210001972130000033020004d42600001b83300001b224300011d33200075c2040004f67210005d022100018c22500026f31300075c2210007b4b400009812210002c7314000333a130001d220600028432100021b220000a23b040002af20300031622000065d20500030c31500019822100030430500095f2140003063210004ac2120002c12130000a23050004a525000036823000026e7300000152130002eb3060002ea33600049c26300064d3140000903060000ff3120003c13320002db3020002da3050000fc2300000f13600006a534100022e3350000f22040000283310009d13500000e13210001313130002c630200022e2250001322250002be31600018e260000159232000bb332000038f5000000b62200003630000002b33030006a431500030323100004f34100041f2200002a53040002fd341000155b2300019834100014734200010a204000126a5100059436000029430500043e2520002343050001ec3240000c83210004382520006563510001d4a510000f23020002dd34100011f2410000a72140006773250008f434000009c3240000652310001bd3150006f83140009613050002813140000e620500041f26000027a305000126b24000a8a306000181360000122b240004162500000d23340000c1204000ada35000028da2300011d3410000fd2430005132120001703600000d123500026b33200040626100016d36200013131200050a3160000f573000059a330000266334000265315000a23a510002b4b120000f12430001442310003f925000010db530000be20200003633000025e305000416312000256305000122a0200025132100001c22100040c25000045c321000953203000406360000095323000126a31000be525000013f33000064622100009c2040004d521200009421400061a31400005b332000b8334100048320300009222500023a30500027e24100009023600060c3120002343150005b42200000a532000001d2020006392140002b500000030e35000013130200042a3030001d463100052a36100026eb2100021f313000119340000070225000116340000188a02000045201000122a0500020f2210003ad2210005d0351000af830200083a2260004ac2130002763100000a73010004a62230007b13050002083030003692040005e5314000045203000b9e3600000812530005df3240002023150005dc3140000502040000722540000be26000003b2020001f133500023920200083a2400000332030001ed3250000412030001e832400016730300004120200037725200005e2540000dc3600000cb34200036e2600003fe7130001213600001d83150000522530001f72020004692300005a83250004513600001d33240000ff73100061833200036023000035c2620000c920400007b20500035925000035824000002321500035733200000b205000058b230003fea510005943150008453050001f83430001d4a5300038ff300000ac36000000f22500072c73100043f22300033725200034431300018d232000be620600053a22000030e3120004e17200000963300006b032100002424100077b36000063c23000008f340000328261000032b43000be3204000333605000006241000648232000b9f34000031426000040b3150009f73210002d82210009ee3610001873210002fd250000b527300000f5b1400009172100017c32500017a3130005d130200017131500008220200029524100053831400003b34200016533200052931400003433000043a360000ae53600000a024000016130500001a34100073323000002d35000029432000002d30100015a3320005c53210001583240003cc21200072c6500005193240002c72520001e00000003c921400014f3250000ac30300038f10000054620500029920200014933200014732100014530500002534200013a3150004ff3340002d4341000a9b240000bbe20200021b2500001323150001303240003a62300004ab20100000b31200000a36100043c3130000653210004e1334000b692050003a52050000ffb120002483600002992120002962520001b43050001133250004e72050004af302000126a530001043150001023140007d22300006a92310005a82410002a16150004a2b020005c533000036f2310000f232500024e3240000326200004dd2140000ffa530004853420000673100000f5a230000d93240001bb2500003fd3210005442030001d33200006842060009b03100009ac32000036d2050000bc34300005e3400001fa2410001d73120001913420000b631400024d31300074c31500024726000012671400091120500023d252000155000000032a2000000b3250002be3150007d535100014d2130005142310003553020001d423100021b2400000d721400022b25000040b3410001b83200009b033200014030400026ea130007233050001f432100060a212000b6f3610000873140004b933200044a33400030c304000058b0100007b32500007a304000071315000421332000126000000091a52000188a040001220000000703450008c23500000ffa4100043931500051930100042b3150001f926000006031400081932400072523000002f31000054a34100041e3150000ff0000002cf2400008a9204000242340000310a0400059c3020000f50000002c623200014a2300004043150001fb34100037a313000300a250001a83050006d63050003fb3450008733050000c63400003007450003ee3340001a53130000ed25000059430500019f3320001e06140008042600009cf21400001c3140003337150005eb3410008612150000d923100079031200081371000062c2150001a525000003822000072d20500069921400097e203000aa43100001e5a5300088d3300003d66310005833210009b37210003b63420002a6321000192261000a693020002a1724000a5021500009100000005222100054336100026b21200056d2150004bc2240002113140003a03150001d1302000399315000032b520001072430006362160001782600005943030003953340005cc21400038c3140002eb31500033e2300002243600001fa325000243360000a262060003f0331000368351000bd620100056122400075c206000a35205000058000000376b51000b7a3400004d92030000c12020007bf3610008552030003d6b530003713230002837340000703210003007150000033050006ae350000b7423200033c34100022d2230004502310008042210003c234000028a3610003553350009af3050001342300002db2320004823420006b622000034c3450000320000002183160006df220000879214000451313000a763610003413150005992150001db3210000c22210007202140005083030000ee3230009892410003303340003d6b040001d03010003273240002743240002ae221000a4e304
  | 6 => 0xfa30600022a6310003682310000f3a0200008ff150005b7a620004dd2030004fcb240001c1204000186b1300008fe5300018e3410001c87500003d67340000457040004e7602000110361000062314000011b500000f12030000c671300014fa020002527240001d02200000aaa520002236460002757050004f3b540000792620004a525000017db63000082b5000007e70400027573000008ff0500000320400046237000045e3060004d322500047b3400000b5b0300015b34100014133000005a3030000562100003cf73400026c34000012a3260001813140004027210000c6a610003d670500024a2310002ab3600004c82030000ff71400000f7230000642700002136310002d830600017a314000057b600002002040000f122100021360500006b30400018562400036ea02000515b0300018c2050005c86050001d73400005763400000592210004b22050003d422100023772500011931400027420300016a3340003f521300034536000017b63400023572500015cb1200002c240000529214000339a5100008ba520003b610100004e2400003e9a60000221330000045b6000014823100004c25000047b3700000f37240003c23320005282120003162300005a735000008fe0400023762000004f3130004c03230000463520004a72150005e420400022a72100036ea600002f33300000017010004a22050004cbb6400015a3350000473310003e82150004fcb210000ea731000201a610000d13040004ac30200049c20500001b30600015631500014f60200005461600020e37000009731400042b3700000463230001bf24100051f70400002c3010000703040004f3b5200022522100008fe4300036f614000185b5200006aa530004d320500007eb010000be21200057722000008fe130004cc5000002413400000e37310005032300000da3600000173020000f932500000673000014933400017bb5300005130400044a2400002923400001463350002ec37000012c6030005ea2040001f823000008fe10000057a6300003f731000054a140005ed2300004932400003ae2300001aca210001b760300013d34100008fe540000ac31600036d6140000e370400039135000030220500055220600000e2000000d63400003153500000a4a0100014f6030001393340004ee305000129b630001c86350003c22340004f2330000185a500001c764500028c30600037473500020b22100003e23000055630500020420400013133400021b20700017cf2100029020400035cf5200013f6320003c830200013e63400040eb03000044a2400012ca600000b571300007e730000041a6300036f7340000283400005e420700003fa2300036d71400015b37100053f2210001376240001813040004e0b500004ed2120000577300003f160400007b2300000b136000000b27100000a262000551a620002753050000b974500048d20500047db410004ccf030001f12030003c434000000834300015e33000001032100017020400050ab200000ee2210002c875000050930600049936000000326200035c7230003f51010002153400004e07030000fa34000008e212000453203000099312000452206000209340000548a620001322140000473300005d83300005e420600039a2150000582400002a33300000582210001ac63500044b2060001d67350000aa72400024022100000fb0200010532100001e20500003f70400013fb130002f730200013eb6300008f4010000a471400059633000019120500001ca230004b523000002d32000035e24100008923200009d73500002a33100013e704000137b5200000162100043f2060001c872500003fa6000006b20200026e23000008f5030001c77350005f0204000014730000015a5200008fa04000014a640001a62040002bd20500049934000009db030000f3b6200047c33100036573000038e3700000ff314000011a5300000fa0200026024000008636100023e33000015c60400005c22100008f7240000f9316000004310000029b60000006a14000410b0300008b7240000eab6300035ce030000787250003307340003353040005233020000e735300035cf500000ff63500016931200004c7240000203030000f13140000826300001113300004933300002512230003e13020005d53400003ff6260000eb3210003adf430004a9730000411237000149a600000787410001ab321000037a500000c835200041c7300000e93240003a56050001ac71500035130300009db0200008510000015b3320000b973500042632300006f7340000352400005f833000013fb03000436b410002cea2400017d632000015b400004822400002ec3600000d32200001693300003ade510004032250004fb30500006a7310000a52040005593300004002320002d220400003b2130000743060001e07300001c23400001cb210000205b6000003830600026e34000014f2020004107020004d835200017da5200056720600017ba5200005773100039b2040001656240000547460000ffb6300008f50200008e2030000d331600011220700047e66200016f2030003452260000fd3310000df63500007f3030000ac3410005083700000fa3700000ef2300004ae35000015c6250003f120400005622000006e3240005bc205000129b400003692040000b9b1400011d20600004474500007430500007623000034837000028c32100043f3120000c1b610003ade500000417340000b034100009da130002ab3500001ac6150002273210004f31010001d6a030003dc23600015d2200000157140004d23060000b9b600000547100003d72260003ec2040003e327000027c3520003ade2100013c3210000b53130000a9341000275b0500017b732000266b500000297240000aab620000a733100009534000021b20500051930500008ff230000082130000117300004c82020001ef3400000af31500014b2020002b13300000dfb630000a4b6100017bb600002c8350000200205000011b200005a73400004ba3150004cba1300016f213000252a5000035cf130002bc24000006f71400031f7030000963410000692210000b26240005362040003c033000033234000040ea040003adf410002a43700001422320004e07040003f57140003da342000280a1400001c7340001de3010004343050003152150003cfa6100055935000044fa030002d33210002042210000a47030000203420005032700000f922000033070500008fb120000973240001612040003d6b6400035ce5000020173000012963400006ab5000013a30100013f7130004b0a6300008bb620000157230002c876000035c10400010932300001474500056f20200017da3200005634000017ba02000263214000201b2100009d62500057570500001173100000f7210004a9a63000082b6300059634000009da120001e22300003cfb2400008f1030004663050003a5205000006745000078b6400008932500033061200000b30100010c2040002d9a6000018921700039b2260002377300000f3b610003803600000b2b6200008131500006fb6300037b3130004ec6060000c17610003ad1020003e13520000c534000006ab630003333310000783250003ad5000004163120003dfa030000b976000013f7350002983120000942030005c635000013e7350002be3050000ac371000041b6000041030200022f3400000a63210003892360002d66050001163010005dea0200007e6340004ae3600000563410003adb430002e732100050a704000057b23000038330000063315000138231000078631000077614000054b240000a03210003cfa3100047da630003ad1050003e324000037e2360003a5b640000ff7050002182050004893120000d0a620000dc23100005e32500037d37000009da1500039eb6400003f3100000623010003adf02000058325000395b430002b72300003762260004a73300000f362500009e34000000032100000034000015f332000001a2000008ff04000469a63000110371000044b6400008f50400015a302000041b2300021370400037123100003fb6300039b20600008f5000004b52700002853040003a5a160000672210000de22400004931200027e7230000546360002d6630000077a010000ea6320003df7210002f92410003747400001532170004ccf4000007eb5300045430500013f6130000493200000d06050003b834000008fa0200008033000012322500003535100004231500011921500012a2200003e8314000077b610005c730400030f240000037b6200035cf420002ae3020003aa34100031f72000036f7310004ec60500033c3600002d122100035b22600003a32500001635200042f22000002c33100036d10100007873000030b2030000456340003762300002422300000a460400034120300004463500027c34300039e7060003443400003f220300048a240000374b650003adb410000c333000031f6040004983050000dc2300000cb34100003131500023124000002f3150002a921400036f3310002016150002e82060003f930300011d2070002f920400043930600036fb2400036eb540001892150004d57040000ff73100036db6400002c32500001cb6300035c10200036ab210004a3203000029324000054b130000353500001442060004756050004ad20400042335000017d6040000243120000233160004ccf50000395b420002a220400044534000002031300038e3720003adf5100000f7250000ac3320004cb60600001f314000015b6200012e217000014b2400000e3400000d530100035db4300035cb130002527230002ae340000011b630002ae3120002ce62400002963100000fb620005b035000013e60500009623100001b31600035ce4000035c10500016b3010002d1341000391750000045b23000016316000424a23000044b23000006b240000c820400002a22100036c2300004cf34000018c22100000d3400000b964300032f2360001392210001c120300011f34000008bb500000c42100002c8360000001b60000395b5000000fa620004d423000050c20200000731500009232000027c24500001463500018f2030003423410000df73100007c3400004993700000383700002be30600000f6310000b9a630003032210002252430003957030002ac3300003372310002cab3000053c7040001e8a250001712300002357230003f570400039f3240001122040003f1a600002f834000003f62300039565100036034000035ce420004f926000044820400011033200000663500028e3430000722210004ceb200002f7b520001e2204000465b600002093060000a4615000153215000029b5300017db6200044535000055736000017bb6200050ea540000016310001802040002666040001f623200009d63600000b2140000522200001f223200030034000014a2030001c530100042272100000b2210001002040003112310003cf630000219303000330b240002a6321000551a0200010e2030003397300003db3520003ade5400047e70400024f2400003943040005f1204000054b050000d0b0200022a73000008f10400040f2320004ffa640000bb3210002807040003adf240000b13700004fca50000128206000330a0300039632000004ca62000575b600001f4b620002e221200006823000008b60400042460600002425000008f625000014b630001062060003ad4030000fd3400003adf130005c420300037b31400008b62100002830500001333200010934000035c40000004a23000025623500015e2400000447300002fc2370000743040003bd35100000320100030320500005b220000006b130000826320003612400003feb210000b27250002f42360003cfb610003d33050002973400003c5b04000001b2300017cf410003b834300007864200012e21600005622400008c3010003d230600042200000004c60400008ff100003fe605000011a6000029b33000017134000017ce0300033f22400006f631000410b600002017340003a57040004e0a520003f634000008fe0500041830500006a63200044fa020003ad4010003c530400034220400026aa030004e630300009d7260002e93400002f770300007523200058b2030003c030600034f7250004ab31200048930400022ea620001983010001f47320000362030000863710003b83020003ade240000576350001912040000b9a4300047d6040000d32210003cfa500003de22100013f6150002f7b5400002c2410000653010004d5b600005542040000383210002ce2240001c23060001322320001e722100006132300021820600010d30100025c22100041b2040001093060005143160004cb70500000fb030003fc30500005d3010002017050000b635000025b3400003b42030005542050001382200002f92060002b233000008e20400007e7320000446410001003020001153210003ada520001d67340004873130002576210000bf30200011d20500035ce510004143400000416350000162530005157050003cd3620005ed2050000787320000323420002ce70400035cf2100002f3420002e820500007eb6000051b7240002b62320002d9b4100036f6300005d53050004a9a5200006f7210000302040002ab3400003c5b6000042334000035c4030000b970300038b3320002b12360000072430002ceb530003893060000283420000b132100006e2250000b13500002f33500005ef60400014024000028e30200028d2300002e93500002a632300050f714000257a200002cab530001683010002653200000b96050002c47200002a43210001d72200002423400000ca34000034fb020003dd3050003e73400005757300002a62160005d224000034930500035c6200002576200003cd3020002386050004de20500027822100026a6050000392100001b92200004d92300000a22040002f237100023d32100004234000050a32000029c2310001ac6140004603130003ff7030003103030001bc212000272b420003b421200045d34300050e74100001c635000253340000575b1300002970100003f7200000bd3400001093700003957040001ab33000038e36000035935000001562400026e32000006fa310000457350000146410000447310001ac7140004da3040001f4a02000081210000475a6300033f22600001163200001230300043432400000f62500035ce210002d134000035ce4100016d303000575760000587a600004eca0500003632100028021400014420400051fb6000034fb250000892140000066460000cb2210003ade0300003e2210002ec3400000863320004552320000a83410001a323200005130500008635100013fa61000014a610001b1332000279225000365a230003323050002fa23000007c22000013f21000025337000019d2210000eab500003adf5000040522000043f3430000a522100044b22000008f105000129a520003ad50500019a23200014a22000026835000034f3250000be3230000297320000003100004b331700028c34100034931500006222100026d2260000993020000c4304000149a050002182300004ee3700004073200000b421000013f71200027a22400017cf520001793040005542060002083410000d724300036c2210000262050000f234000019c313000280b5300031fb50000266a0200015533000034231600027eb4300026122500042b34000006332000015cb600002013050001b7a620002342600001bf2320003ae20500012820700050560400017c5010002913050000ca2500002063300002fa24000026320500018572300001473100037c3400003ad50400026aa05000069205000272b4300025722100000f73500001d2030000362500005012030001f43320001f23420000c33600003da2400001e862500008ff020000c231200029e3720005a73070000dc34000000673600029132100007234000048520400001cb200003512210003e723000038324200000173500048a2310003483600001b537000001e30400037d340000330a130001172020003e83400000283210003452240002952020003e13430000b9b1300034735000022933200008fe2300024c73100032031600010620400011220500030cb040002082400001353200001a621400012f2430000b83200000d834000008a30100050930500044930500026a20500031a3300002fc20300035b3400000826040001f034000002430100038831200015a232000257b540003663040000493400000a825100031033700027c34000050e3410000a13210001ae350000288204000211b5200019821500040ba140000763010000293010003817050004e773500059a33000013f7150002a931300022d22500030a32600026f3700003fea1300059d3040004ce3300001113400002f0340000272b4100008fe030000942210003c1b050000632320001df23200045a3060002ff33100028c3050005522070003f5a1300021160600037b30400013c370000238b5300035c5000000d0b120001d6a6000004ca500000c6a5000012a2430000b134000022e7050005af2200004ce7310000232500000ce34000017f2210001432040000eaa600003a62030004757350002272240002ea3060000f3a0400025f2050002eb32500000f6210003aa3320001377230002d9b400001752120000c830200022eb340002e73050003bb2620002e13400003e323000053020400018b33100044430400003f73000031b2120001656030002072350002a430600011923200017cf510002c13400001fa20400008ff130001172120003373240001f5616000257b510000ffb2000016821400003d2400004e0b620002413500005bf650000223b610002d53300003b33130002c7a6000030735000006fb6100027265000008ba6000003772100035d7030002602700001e86030003adf0300033a3300000f02210002d13250003a62730000e3a01000551a5000042e2230003bb2600004072030002ab37000014fa120004b33410002bd3040003a02630005f33400002117030001f32350000d72200004453700004a273500043120500034f70400035d620000509340000213b14000395251000220206000601340000211b5400002e2100001253310004723020001e822500015421400046a31500052f7040001fe23100053da6200022e60200008f4050001fa21400003d2600001f473000018f2040003a0340000411307000205b140003c1a6300000b2060002bb33600029c3500004eca060000b03420001f4731000201b140004973200001dc21400000722300053a2210002c620300024c7140001442240002576300001f57140002fe331000201b040002e0360000326b400001ac7300003823430000302210000fb37000030e2400004f03300001f5b5300012a3210002db22100017cf100002933410000f12050002f7b600005506020001e870500018a240000551a030003d230500003f62500055420300019422100024c73000023c205000280713000469b600004367040002a431600013fb600001e8b6400021824000013821400036032100000824200050836000017ce5300024a22400017320400048d20700017533000043437000002c23100008f1000002ca7200000fd3300003817030000016050001b5340000601306000163321000391a6400023c31400009034200017c10400048a3510000a4a600002c13500004482050001cb2410002093720001d6b5400040e7460003602630000c160500040b7450000312400003b23050003f1a030000b2a600000e72430004d57600005b23020001fb34100028c31600025260400047f3310000733500003592730003d53400002ff2050004cc100000205b1200006aa510002ceb600000f9221000381a6100040b7050003fe7350003163400003f5a050002833360001b220300029e2210000b03300001b434000012970100015c6200004cce5000003130500000d3200001093500000753300000df73400040bb6000027d33500002f3020004f3b030003c17200001c7b510003e033000045a3400001132130001496050005a63400003f5735000014b2100040631400008f1020002b23400001aa2050003472630003462630001cd21000000e22000004cb5200027ea6200002c26000024a2260002c70000002057300000a220300000671000029c36000006a704000351204000350a1200018222100027e720000275a630002f7b1200017ce2300010621400003634000019e215000275b040002ad2030003ade0400036aa530002b53300003893050003917400002dd3400001b7b340000f63120001033120002c873000008f40200035cf40000365a6400033d26300039d22000018c2040004482030004cce030000aa6200006013700002473430003322620001cb3310002cb34200019120600012322100016ab3000024cb140001282040003512050001f47040000c834300019d25200013f101000280b62000469b030001c8a120004ee3400004656140005ab2060000b272300018631200025722000032333200033060600002f22100027636000040420300023e3500001ea2310001992040005a020600058e2300003f931300024c31400039730600016122100017cf420000776050002b63500000ae33100031c2720000a92210000f634200018c2240001bd37000026020500024133200004464000010a2040001ba3700003a62210003b6a0500008b620000201b0500029d24000024ca630000b0331000381b6000009d72400005632100023e3360003803400005ad34000030e2620000a231300010224200017c7200002763700002402300003b673500021533000044c22000056834000025331300032f2040000d062400017f2140002f332100014d3120001b7b310004d322100017c1020001e860200017c72100017b7310004343150002cab500002800000000601010004ae37000019f350000186b64000011a510001b7a0200015622100014f6060000f424000023033100032aa6400022f335000238a620005083500004492240002632320000af2200003ade0200006e2130001d0335000339b5000004624300055220400034c3400005672050000c670200035c1000000c724300019d3420003c17600001d02250001e0640000280b6000040eb240000462020002f833100040bb6400016622100007e7310001622410000b5a6200045322000024cb6100043b2040003917410003a830500031fa520000903130002dd32100003f32000007873500007771300022aa6200053f2040001c022000021f3350003803500005a23040003c63040000b27200002ea32100036730600016ab3400036a60400008ff030004623050001202600002763400003b230300003a3020001492050000f03310000b72130001fc34000000b207000205b0200048f221000223a230003f5b230002453400001b76500000b02340000083020003817140001ad3300002103260001e872400059a36000040e63600059d3050000683400003f93160002d833200026aa6000014c25100014f7050001b332400000f1020001813210004d57300000bf3430000547350000c1a600001f4b0400013820600023035000006720200014fb340004ccf2000035cf030004d83020001fd32600036da050004cf3060001d022100037e30400024c0000002b6321000268340000365640000205a63000149b340002de303000272b520001743720001da3430002202320002213120003e83360004e320400036a734000097332000201a230001f43040004dc7350001f13250002732300000457310000ce34100035936000019c3030005efa6000038e34000009021400019b31200016937000010e2040002a630400013fb5400013eb510001983140003dc31500014830100025533200042b30500012f25400017cf03000391b5000012d2230000ffa600001ad34000002622100052fb500003d731500022eb600000283600001e231500001ca6000010932100008822100009b34300000f72400012a2610000873210004eca030001523400001132050003917300002d9a530002947300001c434300012323100007a2240002d6a6300047c30500012cb4100039e7040002aa31400004a22000017c7030001893240001e0a6300018a3210000ee24000025d3040001552250000297340005ea2050004db23000045e3400001532140003973400000a324200038e35000011b2430002caa1200003b2520003b6b230001fc3500004572300002c7a2300013f71400012434200009532000017da60000185704000115231000045b0300033a3620000e42430002e730400016a7210001497020001fb240000167340000350b400003f5a030000417050001f4b6000008f4000001e8a0200026023000036ea0300006720300020a3410003b231500014234000013f6050005cf20500004c62100019721000016f33400010020500010925300009e341000322221000077a600000da2130002110000002892710002002060000512150004b72050001c7a2300016f22400013c37100000f7340001bc3050002842500001683130002b93400001513400003a931500053c70500032a74500013fb5200019f340000391b240000953410000e620200012b3410001382240002c76050003267340005ab2070000fd2530005b330500000173400043434000007d20200048d20400001634300008ff530000b43210000fa2510002722500000dfa600004883600005a02070002892040000b2b400004dc60500012e2150000583410000f52310000f424100034834000003f2230000dd3500002153500001497250004cba0300031f7240000ffb1400010e2050000832300000503210001f50000000f024200008fe14000294a530005c92020000ee25300043d6040003893150005d53600001fb2500000622040002fc2210000de2260000c6b600000f3b530001a135000014b3240003916310000d12210000162400003cb2040001b53130001a03050000d3340000223a040002947400002872040001f12400001d32040004e32210004ec2050001b760200016f22600015522000012b3010000eab2400040d2240000cf2050001e0b210003783140002c8b6000013f610000348350000211b6200013f31300024132100010f372000339b400003343500000e83400004cce400002552600001c774000012820500053e3400000db253000326a500000a33400003b6a030002f036000002031200018670400018e3360002812020000577050000e3b5400033c33000017cb030003b53400004f83500002702300000592040000dfb140001e634200013f6140001f57050000be2260002c622100012e324000223b030000d07040000cc241000601350000155221000397370000391b630000da210000252a020000ca25100003e22000012e2140004ee3060005a730600032231300035b22000016ab2100024ca510000f637000030820500023b26000022eb1200017c3030000ad30400004635300017a30500036da0100017831400031030500012f30400033c35000035531200041a2400000fe2050002d6b600002d5360000032240000198212000237b1300015f3410005db33000003c3310000233400000c6b4300034fb6000052c3400002727230000b92430000b96420000e63420003273300000ce25000016a3210001022400005653200002d673500032a60600014970400017ce200002ed3040000b974000008ff54000069204000129b500000f223000009b2050003adb0200034b3040002de3050002ca7240001c520300021532100056a240000272a6200008e2020001382260003363210002c77350002d8370000339b630000786400000b5b1300017cf500004002300000642430000682500000fd350000436b50000552205000149b250000de33000001a22100048834000032a60400018020300003fb10000028370000186b120001d123000032ab140002c8b5000022e61500013d32100008ff240002b13700003f56050000cc321000326b630003673700000793210003323150002002070000ca34100046f33000017cb500000a4b5300008322100014932500036da0300016c2210003db3020002d9a2100003b34300046970500001731200000b20400014632100054d3210000743210000b9702000205b0400031fb620000c73400000f8230000137b0400020d3430003233250004d134000027420500039a34000027034000016ab620002e42020003113210002ec35000030f3210004b720400013d33600022aa530000c136100032231600057d60400012226000017cf4000008722100000432100031d3120000bd37200034120500031a3210001f234100008124100003fb5000013931500022021400008fb530003322240004b720700030734100031533600009da160001860000002c03210003db31200013fa6300008734000056e23000013ea2300018500000013132500008f10100015d32100028071500042935000009c2050000ac35100007426400034f7600003902200000547300001e925000016a72000005622100006f72000006f23100006f63000003421300006d2430000522060000e73040002c13230002c8704000069253000068253000078b25000077b53000213a63000046204000238a020002c8b0400026122000010b32100019a2610001c87200000d3335000149b620002e82070001103410000bb34000037234000005e24200014023000033231300005c2640001f57030000a22050000d322500001c7010002fc31600006ab2400011220600028c3700005573700001e62020004eca040000b2a500000993300002f43210001a63030005083400001b72020001e82020003916450005d53700002c76300002ac34000013fb610000692070001113700000b57040002342040000403100005c235000003a20600002f240000057b5400004a2410003862300002ea31600054e330000275360000087341000213b600000813310002117240000e3a6000014a3400002e33320001b7b520000b832100007d34200004cb430003cf6500003816150002d6b230002332300001c120500023c2120003382040004ff6300004ec20600003a2420002ba2400002d8325000045605000045b51000211a120001212210002c7b630002093050000b93030001e0a540001f4b0200018b340000041b5100003fb540001b72500002773040000c66040000362530002bf3210005ee73000010f3130000d322700002434000006e37000006d3700000cd3200002252200000ffa2300013f0000003f52050000863010003de20300016ab5000006337200022a72000006137000002b23200027d3400002a4305000037b430004d23300005c634000009da140004bf21300002522100002425100000322100050937000015a2610003917350002be3150002e53300000a033000001e2510005a02040002b931200016e243000004320000146340000029b240001c7a6400043430600004f37000012900000015a24100021b2040002492040001172060002993410001ea24000001cb51000286220000082a6000029723000001a2040004a735000055924000050a72000004cb4100036aa600004312300000092510003ec30500044820600033c340000294b630005e324000017ce500003003500004cc1020005157340000753210002a23320000d33070002f7b0200003834000022a73400055e3700000f9230000011b2400022137000000fb5400012b35100035da600000163020001ff2210001f5b600004bb2400002983150001222040000a22070002592030002667240004852050005db3500000383730001aca230002e13500001c763000009b3020001f03500002237450000b5b04000032372000001b540004cc40200011720400002f3720001953050004883300001e720300033963400050fa600001eb3060001c230500002434100002d37200017ce40000201a600002c132100002a3730001613240000a035000020571400002837200036f65000021373500017427000027c3020005862040002602060002413300000e3b6200017db5000028331500017b7040000892100000b530400043da6000039f21700020171400004c6500000cb33200027d3210005c0b040004a2a050002c83040004993500000183320000af3060004ae34000017ca4000009532100053330400016425000004832100008fe0200004cb600001e22050002a434000051fa610002693210002c033000035c6400002eb23000014fb620000b2a120001cc232000557340000266b63000006b600000f220500021920400000e37200001330100006aa6000015623000059c21300057a24000015c7050001acb3100016aa520001acb6100035ce2000008e213000444303000275760000294b52000011b2100045f23000000fb51000186a230004613500001e330200009731500036d6160000863410000363240003f561600008322000019830400017da5300025e33500033f2130001592030005c07050000df000000149a0200025b3310005f12050001e07420000383310002162040000d0b600005aa2250000b5b600004eb30200002e3300003ba24000050f63000018670600046d2030002513150000873050001b22420003f1a040002f77020003eb2300001f720500000b20500012b3320000d000000024e3210000df7050002da214000149a120000923300001d32050005e42050005753600001f4a420000c600000000f62400015ca620000a03400002e033000007ea6300013b31400013326000012d2210000fc2430001f4a6200025d21400016ab240002123400002313510003c03210000dd3400003063300003ce31300017a304000078a6300034f702000077a210003ba2600001673300000633060005672040002e822100020571200012523000000925000006fa6200022ab6300016a7040000d23310000b50000002763500002d66310002be3400003803300000ae2100000553140005f33500001e0a6100023032500011b3210001f4a32000120262000029a5000034f3020005ea20700011e260000223b2400023862400057b24000021024000057a23000017b7300002992310005ea2060005c8b5100016aa600005323300003da2600001d66050002c76310002356240000aa0000003ad1000003a42400005e3221000054a230005fd3300005b1340000252b5200034130400006334300040d221000290305000237a140004312040000a4000000212341000197232000149b24000280a610001f4b32000213b2300011534300022a6240000b634000009d00000012f30200023121200008fe250002182700003cf25000055e3400004423300001aca310004d53600001866050002ea340000587b410005162020004623600000c6b510001c4303000223635000045a6300012ca52000029b01000044a630003f5a2100004e33000017c504000129a530002e82040000c17130000733300000a332100008f000000557330000121205000238b120004b073000052f7300000fc2700003e23500004b720600028c340000306350000137b03000144221000237b6200020531400008b00000012f30300008f50100013ea6000028d2240000133410004b22130005862060003adf0100020131400010a21200008200000017c405000266a600000203020005522160001612310001d93400001f83150003f571500019e3200003adf0400002030500023032100022ab520002bf23000002323000007700000000326000020563200001f3050000a4705000011704000209370000029a630001d523000015b3160001f133100020163500046a36000000930200003b3020004cce2000028a2040001867350002b13400001592210001e0b640001ae34000030320400006a0000000e626000001630300003fb620004cce1200004734000008f50500053f22500045e30500059720400035cf2000017d7340001a134000017d6300004ff74000001b34000016a7340000c533000056720700021e2200000577040005a020500017c50000055735000051224000042b36000057635000053331300053f205000007303000026203000000350000014a2300005400000003133000047da50000222340000275b6000004a34000000fa6300037d30600015f3710001f56150004dd2020004ccf4300004c00000009a213000590240000205b530001e06320000232310002962200001c7b2400017c100000006a23000186b030004782130001b13410003d73050002053120001e8606000001a6300001e2210001bf32100037d35000016d3050001d66310000450000000b632100034930400013823000051e20300012020400004400000015c7240000692060001f82400004cf3500000ab2040000eaa5300016ab200000b5b5200026663200046b2120000342030003a830300019820500003f0000001fc32100023c20400005c205000054640000149734000238b600004cc101000185b600001c43020004453600005bf63000001c6040004663310005242030003f57160000d061400001335100035cf5300007f24300014d3040001bc3140000370000004a26050000e3a230002312410001423200001eb37000045e32100016a3200001b83140000b426200039b2210005333050001acb6300021b2060002103200001e0b530004233600004733210003553400001c7a010000793400005a23050001c23700001182400000290000003e96300001a33520002e23300003746300004663400001d6b6300048d2060000b5a500004f83400000a833200011d20400019d35100001c00000048a25000017d7240000923210003da22100017b72400035c40100019a3420004cc7200004f622500046570400008fe240004e760600002a2300003a5a050001a33360000423050002d834100003f71000001500000010222100050a7250004ceb3000005224300056e34000001400000020a23100042b32100012c7230001c7b630001a03130002b633000019f31200023763500027eb6000001100000000f00000003fb2000012973200008b70300019a3350005c8a0300001220400040d2300003572300001973250001473300000b9a640005b232600000600000004ca02000005340000505b5100015c703000009340000205a610004703310000010000001a8232
  | 7 => 0xfa7000001e616000013704000006e34000042e65000009a03000012f21000001713000013b23000024a40000007a60000024b1000000ba6400003da0400000f605000016b5100000bb60000000705000037b02000027a0400003c705000017a7000001c735000018707000026a2000000c704000012f51000017b20000020f2000002170700001e706000006f6100000aa2300000f60100000fa21000012b6200001864600003ff3200003ea60000015b62000009a62000031a2000001a73600000cb3200000ca70000025b4000000cb72000043b30000013621000028f60000040707000012101000019725000008a21000041b05000007a5100000f74500003770400002ae06000022e04000017630000024b6000002db20000039606000003601000006a5300004130500000e74100000ab31000035b70000005a6200000ab71000017a20000017a60000044304000024b3000000d724000009a2100000a606000041a73000028e5000000ba70000018736000040a2300003960500000fa51000003b04000027e0300001e210000012503000040607000042e6000000fa71000004a2300000070600001160500003ea1200002af0400000161300000aa0300002ba70000044b70000012e5100002e50000003da73000017720000041b7000003ea50000006e1400000c73100000fa31000019704000024713000012f0400000032100002f704000021a2100001610300000b72500000ca32000049b0600003ca7200003633000000a70600000fb31000048604000008100000003a7400000b741000002a6200001da03000001a71000042703000041b60000025b5000002f70500001560500000650500000a735000022e03000012a60000024a10000009721000000a7100001fa7000000aa3100000fb7400003b10000000640600000031000000eb30000049706000048a60000004a7000000b70500000550000001063500000ba21000012e5000000871500003ba7300000771300000eb24000020e6000000f10100001f70500002c603000016714000003100000031a3000002110000001462500000db6200002fb60000013636000027f6000003c33000000673400000f635000037e65000012e04000005724000037f2500001710000000d10300003b22100001572500001210300000e631000037403000037f4300003aa73000010b23000021717000027f0300002c60500001262400003d203000016a50000011704000033a5000000d614000034b50000034b7000002db6000003c73000003ba70000048100000041704000033b60000027604000004735000038b4000000fa6000003960300001a62600003da0300000fb6300000cb73000039a23000010704000012f65000038a7300003740400000460400000650300002062000000eb7300001471500001371600000b341000017b60000037e25000037e1500002710100000bb7400002a60600004973000000c62000003eb6000002ae0200002b603000028b4000000671400000374100000ab73000002725000037a62000000606000025a70000012405000001715000035330000016104000042500000011b6000000fb4100001470300004930600000b631000015604000034340000011625000007b4000000970300003b606000001b71000027e0200000071500002970400002e650000026a30000007b6100002a50000000a61500001060600000fb61000003304000036a73000009631000017b70000007102000006b63000035a23000040705000017604000028f5000000260300002a10100000920300000863500000370300000bb6300001a34000003c70400002ee64000028500000034a7300001e614000005103000020a6000002ef24000027f0200001061600003c60500000ab0100000360600000662400002e403000027204000037b6000002ef13000011715000009b6300003673000002ba0400000561400001a721000024b20000033b30000004b73000037e6100000cb3000001e714000036721000010210000038b50000041b0400003210000003a70400000370600000f64200001e100000037506000049770000008b23000012104000034350000031a7200001a605000037f1400000e646000008a7000002e40100004130400000d10400002750000000fa62000036b50000004615000031b30000006b5200000d62500001c721000006504000036000000008621000005b61000030a02000036b2100000ea6000002ee2400003750500002da7000003060400002ee5400000e100000003b2400000171600001073600000470500000fa61000001707000001b0100002fa7200004370600000aa7000000b100000002a7000001a705000043b70000032a30000006502000006f2000001760500001b60300000260500002ea62000036340000019605000012e6000000f732000000b21000004b21000003631000002635000049330000037f03000012e2100000c63500000163500002572100002f60500000e73600002db7000001b703000000b70000003a0500003b20400002fb2000002e10000000960500000a20300000d715000037f1500000e630000012e53000014a7000003eb2000000160600000063500002c60400000d50000002ae1500000b64200000d61000002af25000019724000001a0300000fa42000003b73000002b6300002da7200002a40300001a321000000b2000002af4300000a636000001b7300000470600000962500003cb6000001061500002950000000e605000028e64000028f03000026604000007103000025730000000b7300000c72500002272000002ee6500000eb4000000060500000861600000930200000761400002f220000028403000037e05000028f1300003a10000004110000002a40400002e506000012f61000040b0400001c730000028e60000002100000046a7000000610400001cb30000037f65000004b7000004030400000360500003632100002ca73000035730000046a30000005104000037e5300000663100002ef5100002670400000b73200002ae25000004a3000001360700002a10000002ae65000033100000005625000027e6500001a22400003ba0400004937000000a716000028f10000006a5100002ba7300002162100001240400002e504000040b03000009735000006f6500002740300001c321000034740000027f4300002aa1200004030300000d10500000c62500003b603000015100000028e5400001132100000463600002f604000042b60000008736000029a6100002fb70000012b5000002c100000011b70000021a07000044b3000004070600002171500002740400000672100000ba6000002b10000000472100000571500000640500003eb50000021606000036a6400003ea7000002532100002ef5400000a616000027e15000035a74000022f04000015703000034b30000027e0500002120400003b605000003646000002621000001616000024a2000001ab30000022704000048a30000034a64000033a6300004410000000471600001f704000026a7200001210200002ae16000006a31000006e3000002fa3000001a73000003922100000061600000130100000962100003475000000d72000002ef02000020f0400002a501000025a73000032a6300004276000000160400000fb72000009a70000028e2400001240200002900000000f62100002af6400002e25000000c73000001e10100003674000003ab50000028e65000031a1300002ef64000021313000033b5000001460400001e73000000c22000002ee43000021a05000021203000003736000001703000027f05000046a60000007104000002731000022e6100002850600002ea02000006e6200002a505000022f21000003205000001736000030a73000042e03000028f51000022403000022f43000006101000027e25000043a71000044b2100001471300000510500001371400002fa63000000736000001203000031a60000010703000027e6100000ea70000028504000009a60000035b4000000a30100002db50000023500000027506000002a21000021206000022404000025a60000027f1400001f604000022b04000028b5000001e37000002af65000037e02000038330000036b70000041b30000020e61000022e21000035360000022e5100002040000000750000000fb3000002ee1300002810000000e74000002632000002230400002750500002040300002ee63000027100000020f4300000ea7100002b606000023a6100000fa41000006402000028f54000009221000022a6200000ba30000010101000019a70000039607000001615000022e2000001e60400002ee4100002ee23000006e54000003603000020404000022f6000003cb70000006f24000021a2300003960400002ef23000031a4000002af15000035a5100001260300000a705000044721000028e21000000a7000002ae5300001960400002ee04000020e51000022b60000027f15000011713000032a60000024a60000010714000006b6100001860300002e50500000ca6100000f22100000d102000019100000043730000028f6400000cb21000022f5000003c22000002240000003260500002e40600000fb71000028e4300002ba2400001fa7200000470400002fa7000000ba6100002ca70000023000000049b40000027e24000022e6500000160500002e50300002f620000017230000038100000022506000025b30000006f5000000b62100002da30000010734000029a52000012f50000036b6000000640100001ca40000022f5400003c620000032a21000027f65000028f20000040100000020f50000048605000028a5200001fb70000020e03000027e5300002ae43000042f20000033b4000002ae1300000f731000018a0300002ca6000000060400002250100002160700002b60500002af06000020e21000007a3000003ea3000000e735000038730000024a70000034a5000002ae5400002ae23000020e65000028e1300000d713000037f0200000aa05000028703000043640000017320000042705000028e63000009102000020e5000003eb70000022f0300001e610000011603000027a12000020506000004b20000026a6300003122000002af2300000e230000043330000020f5400001da61000013221000007101000025a24000028e4100000c62400002db4000002ae05000038b6000003eb40000022f5100002a506000018606000024a62000031b40000027e43000020501000006103000007b5000002da50000027e6300000c72400000510200000fa4000000972400003c604000035a60000039a2100003ba2100002a40100001eb30000027e60000024a30000022e6000003ea40000038b70000006403000007b20000028505000042f0300002a503000027e5400002050000000a61400000362100003a625000031a5000002b74500000b73500000b22100003576000001060500001360600003da7000002840600001ca7300000a714000022e5000001ba7000001370600002ee60000025b70000020f51000009734000037e60000029723000022f61000029610000028503000027a02000031b20000026230000022e1300001aa7300001d000000006f32000027501000006f6200002b60400001aa60000022a5000002fb30000010100000028721000008734000031a70000019a7200000650000002740600003d60500001d720000020b50000020e2400000ca50000036b3000000f331000001101000023a5200002bb0300000571300002750300004910000001ab7200000ba4000002ee5000001e70400000b605000024b70000031b7000000571000002772400001a715000026731000004100000032a7000000c330000020f61000018a2300001cb40000020e13000028502000022b03000018621000021a14000003705000015603000025745000004714000012e03000004b1000000270300003ca70000022e43000001714000004b30000022e6300001360400000eb7000002472400001a00000003d604000031330000003221000017a7200000822100000970400002af63000019000000035b50000022e14000022e23000020a52000027502000046a40000028f2300003c204000010b0300001fa03000006e32000024b4000000373500000273400003537000002ae03000025a7100003bb03000022f23000001734000029b6200003d603000006f60000000704000028f53000035100000020100000001704000020e4300003ea2000003920300000a605000028b62000022505000016b60000020e6300000073400001800000002af0200003ca04000042e0500000e705000027f2300004610000002e60400001070500002810300004863000002a605000003707000012f60000011705000022406000020e1400000eb60000006e53000033725000031b6000000fb6000000f73000002aa0200000f242000027f1300000f640000022503000034a40000037e0400001cb60000002601000016a61000012e6400000cb50000026331000027b62000032725000026b7300000ca3000000640000001ea73000022500000012401000036350000012f31000035b30000007105000027103000015a72000025b74000006e6400001170300002050500000e340000024b5000001da5200002b705000022100000037500000021746000006105000024b7200003162000002662100003b62100000510600002040600001822100003535000001240300001ab2100002563500000072100001e606000036100000020503000008605000009603000014a7100002d615000032625000013a2100000c102000012e54000020724000043b40000048a7000000260400001f735000026b6200001a740000000703000016000000006e2400003d10000000a205000010614000025b2300001210000004663000001ba62000026b6000004210000000562000000b660000000b1000000c60400002c62500001ca5000000a101000006f1400001aa24000014a6000000b630000001706000049b70000039a03000026720000004606000012f03000014100000019a63000006f5200002050200003cb30000022f53000023b62000006f3400000960400002ae04000021a0400003ca30000000100000027a60000048230000014000000023103000013000000014605000026b70000006f53000006102000006720000006231000006630000012e2400000cb7000002210300001360300000510100002da6000001e73500000870500002622100000f100000027f04000021b24000018a74000012e65000020f23000049b30000022624000011a71000025b2100003910000001070600001200000001d72400000a604000005b53000037f04000012506000035770000026a60000020e2000003e32000004974000000b640000012f53000020f5300003e720000009b51000021636000019a60000021a03000004605000010604000017a63000020b62000023b51000001607000004b6400001fb73000012504000022b5200003173000002fa60000022504000020103000042f6000003cb20000010a7300001810000001a10000002ea50000035340000022e53000042e20000003a21000034b40000022f20000021b1300000222100000962400001f62500002371000001b72400000966000002250200002fa2000000fa73000021a06000006f3000001c330000036750000003b65000046230000001705000011000000002b1400001a74100000ea23000001b64000002705000012f5400002ef0300001360500001973100000fb7000000da61000006e2000003ab30000003a0300002050400001ab7000001ab40000000b6400001110000001fb0200000ab70000026a7000003575000001eb2300003410000004070300001cb70000020e53000010b70000006e60000011721000012f2000001eb70000012e2300001db62000024715000020f0300001000000000a704000039204000034b60000006e04000018745000000603000006e61000003b6100001c10000001d10300000ca72000006100000006f21000004321000043100000012f6400000f00000002510000000fb5100000360400001d614000012e4100003433000002210400000e00000000ba73000017735000010713000013a7300001a330000026b3000000d00000002da2000004934000000aa71000028e40000031b50000006404000018a21000019a3000001cb50000009a73000001614000036b4000001bb72000021647000026630000037f05000012a5200001db51000043705000012500000006e2100001e770000006e5100002db3000001ab74000008a7300002872000003ca6000003b60400000910000000a603000042720000019b7300001c63400000ab72000042f04000020104000037e0300000c000000006a6200002160300003ab60000012e3100002062100002ee0200003e21200003e230000012e6100001a63100001f63600003e630000018607000049b05000044b6000004432100000b000000043b0500000c721000012e2000002af03000010303000020e04000020f65000001603000012e4300003262100004970500002122100000870300001cb63000018b24000004a7100000a000000041730000044705000021605000009000000016b3000001061300001240000001ab2300004236000000cb60000008603000040704000041330000038b30000039a04000008000000006e31000035740000016a4000000700000000a71500000f33000003962100000110000001863500000f240000017b7300001250500000c10000001f72600002ee0300000b26000001e330000026b20000010625000006e6500000a10000001e70500002da40000002a60000006000000003a23000002a7300001d61000001240600000b230000006f0400000650600000972300000500000001cb2100001373500001e636000037f60000001a2300002362000001d104000017625000011b21000006f5400001250100001061000002ef50000028f40000003203000027e04000022101000021207000018604000018b73000003607000028e20000000a2300002670500003eb30000012723000008704000006501000046a5000000400000003260400000fa6400002b20400004330500003710000000860600001820300001310000001a23100000371500000bb3000004470400000ea74000017b62000021604000042e1500000c321000006e50000018605000033b7000003121300001e716000026605000020f60000042f0500003ca20000042403000041705000002704000042f4300000b240000042e04000020101000003000000002000000035b6000001ab6000001250200001610200001c62500001b625000006f5100000100000002533000003d60600002af05000016613000044b0400000fa3000001a64600003222100004930500003473000003ab70000020604000000000000009260000042404000024a50000002b6000002ef60000009623000025b6000000ca6300001963500002120500000860400001460300002ef0400001562400003d204000028e03
  | 8 => 0xe64000000f04000000402000000f32000000403000000e04000000e54000000a60000000e14000000e65000000000000000506000000f53000000504000000f54000000e13000000f64000000e42000000a51000000e32000000e62000000e43000000e02000000f02000000505000000406000000502000000713000000501000000f12000000f52000000b61000000102000000603000000b50000000503000000e52000000500000000103000000614000000f65000000704000000405000000e60000000104000000e12000000400000000e53000000f03000000f62000000404000000101000000401000000f10000000f60000000702000000e10000000e51000000f42000000e63000000105000000e03000000f43000000f50000000f13000000f51000000100000000b42000000106000000e50000000f63000000f14000000f61000000e61
  | _ => 0
def Z_I (s : ℕ) := bar 108 (Sgen 108 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 17 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 17 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 115 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 115 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_300 : span (Z_I 4) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_450 : span (Z_I 4) 105 450 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 555 0 = true := (@span_join (Z_I 4) 450 0 105 (@span_join (Z_I 4) 300 0 150 (@span_join (Z_I 4) 150 0 150 h_4_0 h_4_150) h_4_300) h_4_450)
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
theorem h_5_1500 : span (Z_I 5) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1650 : span (Z_I 5) 68 1650 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1718 0 = true := (@span_join (Z_I 5) 1650 0 68 (@span_join (Z_I 5) 1500 0 150 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500) h_5_1650)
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
theorem h_6_3000 : span (Z_I 6) 78 3000 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 3078 0 = true := (@span_join (Z_I 6) 3000 0 78 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000)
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
theorem h_7_1500 : span (Z_I 7) 38 1500 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1538 0 = true := (@span_join (Z_I 7) 1500 0 38 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 74 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 74 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516001860861595258741325824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 108 9 (fun x : Fin 7 → Bool => (340282365732516001860861595258741325824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (44 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516001860861595258741325824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [13, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 14], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 15]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516001860861595258741325824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_105204__k10

theorem PEqualNP.Outside.V_meta_105204__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516001860861595258741325824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516001860861595258741325824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_105204__k10.upper, PEqualNP.Outside.V_meta_105204__k10.lower⟩
