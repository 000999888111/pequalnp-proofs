import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_128371__k10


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

def rows_I : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 52, 52, 52, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 53, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 2, 3, 5, 6, 8, 9, 10, 12, 18, 24, 40, 2, 3, 5, 7, 8, 9, 11, 13, 19, 25, 2, 5, 6, 7, 8, 12, 13, 14, 22, 28, 44, 2, 8, 18, 19, 22, 24, 25, 26, 28, 50, 56, 3, 5, 9, 18, 19, 23, 24, 25, 27, 51, 5, 6, 12, 18, 22, 23, 24, 28, 30, 54, 60, 5, 7, 13, 19, 22, 23, 25, 28, 31, 55, 5, 9, 12, 13, 15, 23, 24, 25, 27, 28, 30, 31, 60, 63, 2, 8, 40, 44, 50, 56, 3, 5, 9, 40, 51, 2, 3, 6, 10, 18, 40, 50, 51, 54, 58, 2, 3, 7, 11, 19, 50, 51, 55, 59, 5, 6, 12, 40, 44, 54, 60, 5, 7, 13, 44, 55, 2, 6, 7, 14, 22, 44, 50, 54, 55, 62, 3, 5, 6, 7, 15, 23, 51, 54, 55, 63, 8, 9, 11, 13, 25, 40, 44, 56, 59, 2, 8, 10, 11, 14, 26, 40, 44, 50, 56, 58, 59, 62, 3, 9, 10, 11, 15, 27, 40, 51, 58, 59, 63, 5, 9, 12, 13, 15, 40, 44, 60, 63, 6, 10, 12, 14, 15, 30, 40, 44, 54, 58, 60, 62, 63, 7, 11, 13, 14, 15, 31, 44, 55, 59, 62, 63, 18, 24, 40, 50, 51, 54, 56, 58, 60, 19, 25, 50, 51, 55, 56, 59, 22, 28, 44, 50, 54, 55, 56, 60, 62, 5, 23, 51, 54, 55, 60, 63, 9, 24, 25, 27, 40, 51, 56, 58, 59, 60, 63, 13, 25, 28, 31, 44, 55, 56, 59, 60, 62, 63]
def xs_I : List ℕ := [0x9574b6b882d842dbc04237aed0111eded04b81ef1057029bbdbc10f6e120257dc09bffffffe00fe00ffe000fffff0007ffff003e03fe007c0ffffff001ff800001ff800, 0xd516a2f4e6eae7ddecee21ef7a7b04ff7df922fffbf146d30ce99d672a74c6a9652c0000000000000ffffff007fffff803ffffc003ffff8000000000000000000000000, 0xe7b803dedc84837ef6f7bb04212048efbbeff742208223e3dedfdb844443f7118233ff800ffff0000ffffffff800000003fffffffc0000000ffffffffe00000ffe00000, 0xfbff7f071b171bbf7bfbfddfbdfdff8422865c84450cbbfde712e238978b785e1bc3fffff00000000ffffffffffffffffc000000000000000fffc000000000000000000, 0xfddfbbf7efffefd07c8301e83e4190f83d0860f87a10c3fe0fe3fc7f1ff180600c03fffffffffffff00000000000000000000000000000000ffffffffffffff00000000, 0xfe1fc3e7f3e7f3e07f03c1f03f81e0f03e0c78f07c18f30008030040180200001003fffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x1
  | 5 => 0xc5
  | 6 => 0x570
  | 7 => 0x423
  | 8 => 0x36
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xb9f5ffc5
  | 5 => 0xff94859afec8ddb8fe894c7efe2c5a80fe17d1defdf8ca60fa564b10f9ce242ef8995115f86b565bf65ca545f6066cd9f38eff22f0d4d3a7f0bfa57cf070381eefa5e6caef878198ef0d6a4bee9827d7eded75bded8f4b96ed0bed22ec896305ec854136eb13c532ea38700eea00c13be979211ae93c7135e8abbab0e78681c8e775a140e748ecdde6db4607e5cace28e303c9cde0c71dfddd7d59f7dc8ce921dadab0d6d977e303d8305102d7f9c44ed70fee3bd62117fcd4fc37ddd25695f9d1694a18cfd0ab57cee4eceace7cd1ecce6ddd84cd6d2e57ccf74eb3cbd2c398c8cecb67c7e7d2afc68124b5c5ab26dfc5a06bfac5736a77bfbeb9b8bf70df57be5bebe5bd946637bcddcd30bb395e38bb124f8bb82a4355b7ac61e9b1cc8f13b162aa89b0597591aff707a1aed0991fad6e97f9ad27d895ab1ce170a9db580fa851e39ba7c84ce6a738a788a5a48750a5457f02a2db1e8ba010db8d9ed152909ab20594982cc4039318a18891701d278f50e4988ee42f888ebf60f189291184877e66e285c52be9831739ce811325ae80fe103380075edb7fcb25747f1071fc7edac71278ea0cb77806a80677a0242377873ee47609202f75ee74b475e64f3575b285ec7505da85700b9b516ed18d396dee087e6c64d7cc6a359e2c6a282bfc6a2521f968e3cf5665f72e906573d0cb6573a129649fb69f648b2dfd63c988e9638ecce362d8f102620a9cdb6182db5b60e4391d601cfea45f2b98ad5daf23bb5d7ab1fb5a572d7859e183e45963b319595f914a58b70d33589004f1572dc7655700975c5512f92551bc8ec2517825bc4fde19e14f8838fa4f19a70e4da16e114d62ee8e4d60dfd14a4b746749e6197747b500ea465233174501078644d4146240303ef039dfb78f39094deb3849dc0337cd674634c222c3331c9d2432c9a0d0313c70702f83b7fa2c7e6f4f2af3842d2990b65a287a43d52266647820ee203a2062f65f1db428431cd157b51a4b198517f73184178cc47216b5a82314a29cfa116278310fc84704084a55260844fa0d084316ac0835992607e04c7e066a5af403de00ba021ac88301f73d2a0019f8bc000483a8
  | 6 => 0xffff21e7fff52439ffe6bf26ffa1da82ff98b534fee2a0cafebaa69dfeabcc33fe273ef5fe0c7815fdfea959fdf1cc9afdef9cbffda8c872fd719a32fd25d81efd1f7594fd09326bfcfa8afdfcd60708fcd07e9efcbbf5fcfca7dd2afc8db7adfc770795fc47c8b7fbec7044fbce45c5fb1675d8fafe943bfae868d1fad3e02ffac5a7e5fabb9073faba327bfab9dd26fab87bb5fa2958b9f9f047b2f9b86779f93b528af8b1dccff8aa8875f8995115f8891cb3f873a94cf8468c85f7d051acf72c4ddef6f78595f6f6292ff6d4e51ff6a106e6f53377bef5293eb4f4d7d311f4d68142f4c0da32f4834b49f4682fb2f42f24d4f427f2d6f3c35259f3c29229f3be687bf35d9236f2f4d1f7f2f4a3daf2e9c092f2c2a209f2b1ad35f1f0857ef1d39c20f195d289f190ffe8f103be34f0d4d3a7f08772dbf05c3aecf041da7df03e7fdaf018a632efe3329aefc9dab0efbfd0e7ef652969ef26cf02ef11f193eee64233eea8b4feee322479edfa8676edbce805ed9010ceed76f90fed1c12eeed13e67fecfd761decfd63adecc64c2dec9708b9ec854136ec3e137bec13eb3debeb57efeba71e6eeb767e33eb48435beb048439eaa9840eea621836ea1f3935ea0df4c1e9fc3c59e9c44295e9952308e9251f55e8e97761e88c6c86e81535d5e7ea2598e7e53309e7d0373ee75d9bfae729dd63e71a5c3fe6e3ee6de6b2416fe66a6b7be656e8fce5f218b0e5f00a8ae5b27ba1e54fda71e521861fe518b6b8e499e5bfe48cc28ee47289fce44d9bece42ac80ae3b651bee38fb975e381f100e37a0321e374455ce34a0cd4e3391ca9e303c9cde2e2b23be2ad1de7e2673e59e2578027e1de93dfe13d2c9ce0fa2aa8e0d424e4e0ce83ece0c71dfde0a09499e0935cd7e055c177e03e3ddcdff5399fdff0a755dfdbd97fdfb7e911df9f9955df5cffe8df46fc79df1f70ffded45094de6101a6de2d9b42ddf9b7ecddf86069dd8965cfdd54394adcf2199bdcecb532dcda0160dcb4949fdc2b5a07dbc4192edba83bf0db850fc8db7f9b69db749f3bdb4ce37ddb1392b7db0a7eb1daf1eb93dae81331dadab0d6da8a334ada0eb139d97b7da2d977e303d95a937fd945db2bd9132db6d84c8194d82f15bbd7fc2a5dd7f9c44ed7e171c7d7924637d78b90e0d772d1bfd76bbfb5d72a2ea3d71678e5d6bd7993d69ec57ed679d3c6d6507d58d634d2bcd5a1ba54d570516ad5664674d56437b7d5415b10d5231b71d4d7b722d48f5d26d405e76bd3ec2b31d38ec922d386b07fd35c7db4d32395c3d2565c38d24a33cbd1cfc4f1d1961611d181ee99d14e6725d0880426d05c9168cfe7e614cf832f70cf414341cf1b3e94cf0eafb2ce3d2744ce099af2ce092837cdd87e9ecdc521f7cda39561cd8fad5fcd4c6b54cd365e48cd22a825ccf3a5ddccd76c48ccc53b54cc770f54cc660101cc1ee509cbea5888cbdd0c2acbd38d33cbca4bb4cba66108cb980046cb964a51cb6d9f53cb5c4b62cb3cba4fcb3af1decafd3425caf1e72dcad48586ca21baa5ca0fb1f4c9fcbf9ac9eec4b6c9dd68c2c9426867c8ec6fb9c8d139edc889e09cc7e7d2afc79f4790c768d0a0c750ba55c64c9bf9c64461a6c6100270c5cb2ff1c5841f9fc5528be9c54d9ba8c545c1c5c54426dac5381a83c4dca01fc4baa83bc49f1019c47929f1c42a88e4c425f12bc3d295a2c3c50c37c35dabf8c318ef61c2ce791fc2b6fa4cc2998fe2c24d477fc2414eb6c22987e7c20f2bb1c1ef3763c15a9f17c12262a8c10ca5d1c0e3510ec0c3e09ac0a43635c04d33e9c034b2f5bffe559abff317e2bfd0bf2cbf71612cbf6c579cbf43651dbf149a37bed5fb9cbea4b95abe7b9bacbe05d0a9bdf941dabde26a3abdc7bebfbdc6f66cbdbfa231bd082e65bcdf2490bcc57aa9bc872427bc7cde12bc5f81debc5ecb21bc1e29cbbc1dbadcbb7e7039bb684102bb5ddca8bb3f0fb2bb25ad1cbb1ff50abb1df50ebb178a30bb055876baf06862babf140ebab296f4ba74a992ba63f3b1ba0fc341b9e1dc45b9787e7db94b3dc2b946c352b93fc856b8e81e55b8d94cfab8bb06b8b8089f3bb7fa2617b7e8910ab7e79504b7acf4cdb7aba9eeb784bba6b76682f9b7501cc9b641533bb6327007b62637a4b5e23756b5d028e3b5b2eb81b5409a4ab4cb4368b499e5c7b48aea6cb46d5b10b4673852b4593d6eb4481fb9b43e21d7b429e73ab3e5fec9b3b24fa2b37c77d7b3633780b321c715b3106d0eb2ef3c5bb2bcf0edb2b02c24b2a8933db289cf6fb2879e43b1f2d01ab1d6ae24b113b55db0eb14d6b0bd175fb0abc42cb08dce10b07d0ac7b075acb3b05991ddb03e97baaff985a5afee9857af873524af730faaaf4c99bfaf350101af1ad81eaee6f70faedb17e7ae6bd4afae459aacadd0789badb51517ad645c39ad4ceb34acf3015cacf02098ace96d35ace1b399acd8ceb6acd5f935ac5c7d7aac4a7c02abf6c4cdabedd234ab56cd7eab1cd76aab0aeb8faae47e34aa69bc5eaa5ca735aa3694cba9f25cc2a9e3e6e6a9db580fa9c0a901a97f12efa96eb7b1a95d32d3a94f37efa9341c58a9269768a92207f7a90e8599a8f17820a8a91519a8a60146a8a1f65fa8704961a79b032ea7708393a72279a1a6b9e092a6883394a62c434ea5fbb9dba5b78029a5886dc6a5328cdfa4e492d8a4df224aa4d4af9ba447db12a443fc8fa422468ea41d9e24a375145fa32e15b3a30caa56a2fbd7bda2e28294a2dd4abca2c031d4a2aaff4ea2a4c4f1a242e5b5a1d7ae1aa1c5912ca1a0a695a188c235a17c7f28a132e14ea101c3bea0dd78f1a07bca17a0694efca054bc699fb5becd9f901c589f79fbc79ef563249e938c919e750d709e2231b49e1cc85a9dcf93239d76075a9d6643e29d4c5fb89d4bcd909d3da35b9cde2ef99ccf77519cc391a29cc2a7579c766d449c72dc8c9c47f2b69c3a1be79c1ca59f9bd2849d9bb096f19bafdb139bacd4c39baabd7e9b7e2e159b558d8e9b4c24ec9b482ce89b47227e9b3985949b28233d9af5b7939a7e68479a6cebe799f771cd99e8bf7599d51ccb999f79b999516fc7994998d299321f5499222ab99920ff11987d006f9864a28a985ad7c3980081ef97f475f097cb9eea97b763ec97abab4d9790ebf1978f2712976b12cd976183059755ab9d974777ea96fcd99496ba303b96a5e5d796781f3e95e2835c95daffc095b8ad5695a711459587a51c95215e6794d2a139945d460b9431ee7693eb5da593b80d2b9364bb479361c2f09333c0309312c2db930c6f17923e80b59230f41691c5ab1591c5637c91a37f45917c20e39172aec1916c55fb9124594a91154cb0908b6e77904b880f8fc7a2e48f88ff458eb3a1d08eab41c38e95743a8e6db2da8e631bd18e52c0938ddf8d178dca3b698dbd3f9c8d8a355c8d77230e8d5618f18d5452438d47f9c78d1c2d718cda406f8cb4a96f8cad5e6d8c9041308c66fff98c577d868c3d726b8c090b488ba03dd98b9de9748b6c3c768b31ffd68ad27fa18a639e9689fa951089c32b2c89bfec2d89bfe21789340a1488f7d43e88c6f1098839c44b8830df888807db8e8802699887e08ca787ba8d6e8797dd858750ab68872c3410872351c6870a301886e4186c86cc35a386aa4974865b98fc86330d8e861a53cb85fc224b85c65c2f85837c59856fcbd884e9c58e84c58ba684c19d5084b2950384ab5ca48496c2ed844f7ea5844afed783e8e83a834ad4118300d13c82f4db6d82d5879882cee91c82caadc382b6c82882ab4535826d1d8f820b3bdb81cb9b13814aa38e811325ae80e297f680e22ef6809ca90080772576806236f7803996708023260e800214e57fec35c27fb749cc7f98072b7f8ca9177edb05c97eae11977e83829b7e61e4697e5cf18d7e3578a97de173197dcf33ff7dab4e6a7d9032d37cddfcfc7cda7e787cce1a437c9b6cce7c61d0cb7c458be77c445cb27c41e7b87be89cf97bdb5ca47b92882f7b5c23407b4c3fbc7b25378a7afdd0487af5e72f7a8afc2a7a5991b37a4029087a2704967940a9537915ba7b78d82b927852821e784bda4a77f077f977d979cc77b2727f77a93eb5778ad983776e9db77759b6cd76c5d3bb76bd7b5b769efc307608622c75f0cda875ba067375a61b087592a3817521383a7519208f750f450d74bd74bc747d6a4a74434d3573e71bc373bd166a7393f9f4737b71687301897072fead6172facb6b72f441e172c67ebc72c52e8072c395f9725b2bf0724b055f71bf777c7191674f71466f2a70f10ebb708684cc704f2dc170134f6e700bf18e6fed2fe76fda44906f89d9b36f5dc3066f5533be6f10a3716ef5fa6e6ede9df26eda7ec26eb10a0c6e95ac1d6e57e20a6e1c45d66e0bb4fc6dce26136d928b516d5cbacc6d17cd516ca86d006c67c0c96c3a13526bb2f1426b9f62c46b2f186b6b0721b86afe5cad6aaf80126a4bea466a359e2c69d4db1169be57e26997c01669822d3e69546a1b69356966690cab806907178268f5657668c8c30f68c76a45687dfe5f687d98cf6848cb626847742068278ed567ae3043679677ab6761948b675d15e46736d2e5670bb98c66f3631766ca97c666c182be66ac6070669af9a86692b78d6684c2af65c6a0d865c4dec3658d724e6580b1e264f574e264d03f1164aaa1c064a79e8a64a29fc26490410c648f7306644b0f8c64177cc4637b56fa633ff67c63285ef262b51a3b62b33ce162a380c3625a67f56233b5b6620a9cdb620208b86173c6bf610974e860e3928960c3d67460b3940160631167602aae8e601cfea45ffe197c5ffd1c395fe8e2cc5fd9f0115f8bb0f25f897a855f7255775f1b8a685eaffaad5e70229d5e17971e5df1595a5df149df5dbd64c65d192ae15d0356f25c967b615c37af105c25ff755c20112b5c089dbb5c011f165be48aef5ba25af15b8360415b4506a85b430f9b5b31b5b15ace36a25a766a465a6f38485a6a60e25a59ede459f4150759eb6f6359bfac7659a09c4158ff590658e43d6f58d9843b5822936f57c4bca957aafe1457319e1356c94583569d0b4f5637e8b655ff6f6955c52e3b5566fea75528738455228a315505b33b54e4106154be4d725494b3ef5481ab73545921fa54241b3e54024c3b53dd186e538c91835380893a5331391053224c84530c02705292078d5224f38251f306cc51f00e3e51a14b9d518f88cd5170009c50acafda50545335503065af502bbacc501dd80f4feb2a9a4fde19e14f6c64c74f5941ef4f45712a4f0d187a4e43a4ff4e35f1ce4de4c3ff4d76c2624d5b7a004d5a97044d4135cd4d261a364d135e544ccf89b34c9e2e6e4c214c8d4c0dce464c07b1244b9069524b875c2d4b5ffc2a4b2e4f2c4b2de3374b0636d54a535b844a43f96e4a34a8f24a2e895e49f5114449d97dc449aa043149a235b4498a8b074975370a4955e577494eb51d49449fe7493c09cb49370150491e210849171bfb48ef04bd48e17e04488a3d954875f75b4859eb7d4850f78647ddcdb347cc3ba74788020e476dcfaa474ec3ca474ddf37472144fb4701612346a227c84697461e468d5ec0468a89e3464417ac4632db7145ed7dca45af7f60452b163945194b5644e1251b44cb484044a6c24144978f75446fb9d44447f82b43d1741d439b7ebc435f1ff543399f804331ed59429b104b427f7c004267cb77425ab0f242509185419428ef419184a0417283e2415038f4413931054133be3b412fae4a40fdaba540f8bb644090fba44087bfdb4087a3a040729b2540676923402449ad40209f1b3ffba9263fd350823f8a465c3f702bf33f5a73283f18eb7f3f08cbb43e99a3dd3e8e93f63e8085883e28b7393df78b5f3dba4b6d3d36e17c3d30d5b23d2498dd3d187d443d0014e83c9448933c7c1ee03c63ca2b3c5d7f843c079e9d3b9822493b1276b13afdee0f3ac6209d3aa579e13a9633843a9409133a7de5753a06931339b70d1b39a058fe397216283962864d394fa65638ae1db737fa5f8c37a0a0aa37910acc377f30da3776106f3760cba83750ab73371360be36cd4cff36cb14c636a3d6da369bc5e03685547f36325a4735f1d4e535e54a5135ca74e235c6bfcd35ba128c359965e3358e4b2b356895a63553ffd63537338a350dfeb634e5373234ae722634662674344e65ee3444dbb333fe438e33eadad333a545d333a17a083353d35f331703963309925c3285a8af327baaa8322cdbfd32197b4131eda67a31e5e37f31d1576031b93c823194f84f3182375031537a053147e1a530cb83e1309f5c4b307e1edd3012580e2fe941932fc567512fa99e712f914a602f8c2e052f7988932f6166552f5fcbd82f395e7d2f33b52b2f26cdb72ec33eb92ebb8cca2e6ddcd92e4e41a62dfcb2bc2da418382d51fcb72d0f03092cde98ee2cd485e22cc529aa2ca36ba42c969b2b2c38edcc2bb012a62b99d15b2b752b1a2b1e2f662b19c36b2aec70152add13dd2ad391ee2ac06f632aa146802a9388422a437bd72a0c51a929fd543829f29d1529e27e7929a46ca72932c8b128f80af028e279f828ddc1ee289774892809f0f12782f5fc27537e152741a682273eb9d4273d45fa26f894fc26af3703263ddc26262d39b42589517c2588b38e2556a407252a32ab24df3c1424d4762b24c941a62455c659245434d5240e3bde23eb953823e98ab123bf88c623a37b9f23741ab422e23bcf228a0fc322754f9721c498dd21bb242b214c9de82141886621338d822129c6ba212035df211871eb210db957210c08ae209cd2ff2094b1051fd30e5e1f9c02c71f507ff71f1c47181e920e6a1e416b891e0850e71dfb674d1dc564ea1dc4d40e1dbbd6131d626dde1cc8e86b1c88ed271c78f07d1c59ba051c17f5d61bde8fe01bb602a41b1bf9731aae7dc41a9ae9891a8567491a8086311a595ae81a4c9e881a2fe00919f01a1419c7e81619927b08197ab2df19493be918d0339718b8ba5e188582ea17cbdaaa1795b5fb177da45917543c8316e7877316b6e45b169d45641698f41f1691930c16596303162bea87161a8b5e161a43c51600e77c15f4990d15dfa3d215d3048a15c78f0a15b55ba21592cd80156b68f0155981e9154a997515074d1214fc8f8314cd4a751443d4ba1435d1e21405f77f13f1853613dddf8e139430a6136283a813201428130ca2c112eb3e931290124a128669ba11dbe00111b9725e11a9328c10c8494410bfe0a610bbe042107635ee1069677c10075d3c0ff438c40ff3ca340fd078f70fc658610fc11cbf0f85ceff0f81e1b80f65d7730f34ca540f25da8a0ee614950ec8f6ff0ebeeded0e531e1a0e4c9a620e2a017e0e0e871c0df172670dad331a0d6d85dd0d65d8f90d4cb4870caf7c570c8ea4940c66fede0c368e330c3326ac0bcfb3380b8114590b78320f0b5568d00b1085df0b072c170aff29bd0af7186e0acb94dc0aabe0060aa333570a8c74bb0a17f36f0a0a650009c4ac210950bd58092242ca09167d9908fdf8f408a4ea0e08a45eee08587e29082fdda2080ab6c607d5006907c1519107ac58c2079fb45a071ba8f20715e327070ba871069f2d0d062bbfdb06207b5c05f41c7505a5b4cc0580dbe1054cac2a0501085e04e9c4b504b71740047b40f9047210c504640dcc0456f52e04507fe8043bd3190431cc8a042ffbb103d82fa703d729a8034294e30304d0c302e1082c02ba21fe02932b2c0242af080236536202002eb301f73d2a01f41a350156d5a20129212d00ddcaa80082144000771a83006e2c90003d7d42003878b70019b202
  | 7 => 0xffd830fcffc0df0ffebd31a3fe3e2521fdfea959fdfd788cfd6600a2fcfa8afdfca1d93afbd4df15fbc2f9cefbc0eb11fb7c0978fb3e23fdfb279760fae84316fad3e02ffac88666faad7ec6f9f047b2f95668b3f945192ff8a7ab75f8a2bc7df86a85b9f7f1af10f7d051acf7ab1a7ff79c56caf781db80f7625cf1f6df07cdf6a106e6f6458312f615367af5cdbbd8f54b7da8f541d473f53b3dbaf51b033df4ab195bf49fa063f43584b7f42f24d4f4203045f3c786b2f3341fa2f2f8fdd6f2ec3997f29f4a45f290c86ff24f422cf247ca3ff1a3e53cf19550eaf157c201f1100366f0cc1af5f0815645f07f4b51f07a2fe5f06302b0ef64ec71ef347c68eea83318ee87f89bee5632caee0b0464ed5d71baeceeda41eca11500ec8191acec6cb5caec66e3baeb85d4bbeb66cd1ceb48435beb2bb6d8eaea32c5eac61044eab694c7ea997bdfea8afec4ea58937cea5530e3ea0a91c7e9f0ffd5e9447714e9251f55e9162ac6e8f098b4e86e6da8e864bafbe7d3ba73e78cd26be76ffefae76fe9e1e769989be769592be6cd162ee6b2416fe656e8fce635629de62d7286e5f9b959e5f4a1c5e5341a00e518b6b8e4c6e9d8e4ac8c71e4a49fa1e4828412e4236911e386b827e30559e3e303c9cde2c68156e2216656e1923308e17ca864e14700b4e07ae98de0538bffdfe0a690df8f7660de10658bdd961412dd86c55fdd54394add2a382fdd261b1fdd15b38fdc3f368adc1ce2eadbf5409cdb870aeddb3e0552daff2866dafd29ccdafac06bdaf1eb93da5ce8e8da494fcbda3b9620d9d0a21ed99ef520d940cfe7d9132db6d7f5e3d6d7e171c7d787c1efd748c910d7450026d728e9b1d7030970d6dd8d49d67ba1fcd5dcd2d9d5d3cff9d56235fad5619db1d55ed1e6d4f5777cd458657cd3cdaac5d37987e4d35403e1d284d25dd2828225d20c24b0d18de2edd14e6725d0c66fb8d095df0fd05c9168d01486fbcff3aaffcf832f70cf7d84c1cf79dc53cf5497f3cf4bc1cdcf40c557cf249ce1cef982c0ce94efa1ce8de1c9ce73f4dbce6ce435ce6c4f1acdbe6ff3cdb27f2ecda39561cd2e823fcc8bdf0ecc84a6afcc614e99cc134bd2cbddf1fbcb3b1e48cace2578ca79bf14ca1d4e81c9eb71fdc978a9a4c8ec6fb9c88afb86c86f716fc86ac109c866781ec83b6ce6c7babb99c79093d7c76ad4a9c6cd913bc6c33b6ec69bde50c6875ba2c683dd6ec6465d3cc6379462c62330a3c5eccfb2c5a87e0ac5528be9c4d065dec4b3c883c4914cc5c47929f1c43b1ad6c427f60cc3c50c37c2fe8195c2b6fa4cc24e6029c2353013c181d98fc0f64ea3c0f603f9c061f9babff63e2bbfed6619bfa1dc4dbf97940ebf21be37beff0403befebe00be82fe02be7316f4be285244be25aaecbdf941dabdca37b6bdc6f66cbd91a311bd45706abd1d663ebd0be870bd06f266bcf84bd8bc868e58bc6e78acbc1dbadcbb7d5623bb683d2cba9e788bb9deca8cb9d9805eb9a9c304b999cacfb98ee27eb938e596b9311557b8f23194b869be2bb8380cc3b7fa2617b7322688b71b26e2b6af82b6b5bec6c6b533ce6ab51569afb4e1f0d4b4673852b4593d6eb43e21d7b40d4a1eb3eb8cdbb3443aaeb315c9f3b28a22e7b23f5e37b2253451b1ca6510b16fe7f0b13f6a55b12db426b122f463b0e5f58bb0e5d1deb0a20d1ab057486aafee9857af44fe68af3ade96aefae7faae4caa39ae28fbd4adb26e2fad925709ad80a620ad4ceb34ad29e898acc6efc5acb4427dac749cb9ac58d5a5abc94de6abbc6c45ab9229afab6b6484ab2a661eab01a8fdaaca4b53aa8c86ecaa7cb363aa78a77da9dcd625a9d504dda997d165a97f12efa951d12da94ada5da9238dc5a91f23b8a90689caa8d4be2fa8704961a860c008a7e4f373a7dea5e2a7b2a9b7a762c490a731fc97a723692da71b2ed2a6f95c5aa6f8af23a6ed5d79a6b9e092a68f28e4a6883394a6449a07a6439c3ca623aea7a5e17103a5ca93eaa598079ba5886dc6a54d42eba544c019a4efc50fa4eca2b6a4df224aa490164ea4736b06a430d917a3f95b36a3e1e7c6a3d5007da3930f0da35caa4ca305cde5a2f1061ca27a26d9a1abdbf5a1659bb7a14ed026a1238e4ba0ebe589a02a18529fb18f659f34deec9ef563249ed663fe9eafd6789e4788789e1de3449e1cc85a9df674f39de060649dd63a769da9c5e69d56ba899d01bd8f9cee4e319ccb98e09c58bf119c34ddc89bef56db9bd91d3e9b7e2e159b558d8e9b08e76f9af1ce6a9ae2deb89aa480c09a42f4399a1431e8999f79b9999d759299970db0998808cf99516fc79906d10298ef55b79852a4cd9827df7b981ccbd6980b76a198040eab97b763ec97618305971ebb35971cd9d897093d3396ab57759631f7859611bd0895e9baab95ddf00a95d06c62958eeda1958615fc953b514c9534c40b94cea1b694bbb1e4942ad96d941ee77893ab5651937001a4934beadf930c6f17930a6af092e68be992af767892a2727e927dfc3e9194d4d99163d512912f95c99124594a90e2a4d3904be9bb8ff1fb358fe00ea38fd96c9e8f734ef48f6ec24f8f4766538f3f97778efa8f068ed242358e63d3ee8e05d97f8ddf8d178db3c57a8d8d2bd28d7a07088d77230e8cad5e6d8c6ac9208c46cd728c14b5b68bd0199e8b6c3c768aecf4668a4d6a418a4903788a2abe8c8a28c8fb89fa951089d08a92892c366c890281c188dd64188860edab8841e5608840b32e87ff62888659cf9386514b4b861a53cb8613ad8d85cc4af68574f21d84b077d584397cde8423858783f0898783c95278837a2b0b8359ce6f832b574e82a9bffb828d24678288ecd3817daba18122532e80e297f6809df2a7809ca9008098d9718023260e800b8dee7fe420ea7fb4effa7fa345647f1872257e8f07327e8ccddd7e6c58dd7e4510b87e3700bb7dcf33ff7d942d087d6795367d64569d7d56e82c7d36adaf7d16883c7cebfa677ca6554b7c9b6cce7c4b825d7c095c9f7c02c4177b77454d7b64d9497b4fca147af5e72f7a7fc5227a39076a7a18cced7a0ae80579f41e1679a95966799b9314799457d37915ba7b78d82b92788cef927881dfe2781fa37c77d23c6277c328d277b4b9f977b2727f775a1d5a7706171e76ca89c4769ff8c6769c335d764daced7647ddf4763a92567608622c7583715f752f12c974b7e2f974a63dfc73de97e8739ccecc73978aaf7390e2fc73895cb17379d61e7347dcd072acdbf972a3d9d07286ed7f71ff9444713abe467131faa67103065a70da030a70d75c5770bbc40370b4d58c70af5bda70814e22704fe820703f6e756ffd91896ff03c8b6fda44906fcf99366fb0b3e76f8378166f6631136f1af08d6ec35d606e6d7c796e103f4e6dffac166de783696d4b6c326d44f68d6d24bc106ce1887e6caebb486c9d3daa6c47b80c6c36af6f6c19d1576bc4df436bc0d2ac6b779d476b3dd8756b2d773a6b27fb9a6b0721b86ae195b76aa7b3a46a4e99a269addd7a6959e41b68f97fea68e1366e68d3267168c76a45686eff93683052be67b2cdfb66ac6070669fbbb4668de61866449b9b65cd56d865b1be84652b2e3a64f574e264eb2dd864aaa1c06410eb0e640fdab763c7d9cf633a36ec6300031f62ec589a622f23dd621f32b1618a5e2d610974e86070cc31601df61b5ffd1c395fdbeb365f8bb0f25f4494235e9076695e86d5075e4a07585e141f545df3d5695def7a6b5d27c8205c5b50e85c1c069f5b63f05f5b04bb2b5ae06b8a5adb6c855ab5e60e5a766a465a733b1b59dfc910599bebdb593e112758c4ac0c5892609e585c3460584ca00258228b0e5821bf0857b5e4ea577931355773cbf357152d3256cb4fe955d3cfbe559fcce555923cf15582538355813940554a14dc554828b254fd640254ada6165494bcc9540f782153fef96f53edb07353e0fa2e53718207536ca226531bee1c52e9cfea52c590495292078d52522fc052433b9b51d2693751b2fea751a14b9d5192c42a511fd6f150e0c15150a7058d50a0973850664ce04feb2a9a4fabe08f4f32a2844effd1404efc2b144e43a4ff4ddd88cc4d2ea23f4d0ec1fc4cfb3e0a4cb161324c9e2e6e4c6ed68f4c38a4774c08e0284b2e994f4b2e4f2c4b1bf5834ae9b7d44a50b52e4a2cdfd248e54f8b489f76ce487e980c48629ca74848beae4836feca4802c5e4476dcfaa476b0db1473b53d24732fa0f46a227c846867f574679453445fc99c545ce691745af7f60456a24d1454ae442448a7c12447e1851444a7d21443ce76944015f5d43977f9b433bb393430a8bc042d7de4b42c8cc4a42b5eedf425ab0f24258accb42327b5e42131b2c41cfc79041a7d92741539dc64120d21d4119393640e316b4409a4b82408dfe6d40729b25405ee83f402493d03feaecef3fe63a923faa8c7c3fa690433f702bf33f5743fd3f3cab043eeefdd73ec7783c3e09f3f53dcf07613d0693f03cbca8783c5d7f843c3d4ccc3bc4d6cd3b8a4fa93b525fc53b469f2e3b3cbcee3a9633843a942f5d3a40dec33a2bf0e83a0dd4ff39dadfa3398130c4397412d2396a49f839662f22391e994638e8328c38ae1db7386d018937b061a837991af7376eda863722796f36d94f473609f0aa35ca74e235c675c1356895a63537de1034ae722634a67632348b4ba8346ae3eb33daf29e33bd9c3633a17a0833a0aa9e3361abb6334fc8433309ef8632d324803282ce1e3275a578324b90e631d5866931b93c82318e18973147e1a531156aea30a95931306493f330627af430114c8e2fe941932f5fcbd82e676a202e6044792e2b1e4e2e088ea92deaa1c02dd7d9492dd0540d2da418382d35a5392d2bac502d0709432ce6cec62cd8d3e22ccea1142cc529aa2cc325832c8f15782c732fcf2c5625932c4d2cd62c0268262befc37c2bd94d232ba4f62a2b7143ad2b4d8f6c2affeb2b2afbb4822afb0df52ae8505c2ae5fe522add13dd2ac389bf2a8260482a2eed2429f7c9f529b7c8772998c936295929e029139eb5289ef3062845c2c428428d4027b641c22782f5fc274ab8512745e66526eda66826cb80ea263539e42609e8c4260191ea2556a407252ad63424c5ff422463d9082353e18f230de44c22a2946f229dae072290222321e4719a21bb242b21b920042194ac72212155ae2109056620cb4231209cd2ff20932036204389ed1fd30e5e1fbe59031fa47af21f07ca081eff84651e4e52da1e08043a1d7c5d2e1d31987e1cabbcc41c7d23d91c3249141c152eaa1b6813321a2fe00919f5f57f19c9030019b85ddc195dfe9118b601a118996ded18774aab186c79c31833d125183088101821684c17c4e1ed177e9499177e64821774f9981745eeb1173ff7aa171d113016e9528c16b98f4b16b7263916a18581169e8ddc161a8b5e15abb865158dd9ed158224081561df9b151f855c143d14a413fff5f413c3a29813c10c2513a395c413712f5013712e0a136283a81335148312c9daf1127ddcb11231781111a9328c11a19e7710dfe3c710d3ab4a107a4233105ceade1036fa601031984e0ff3ca340fc11cbf0fba172b0ef4b53a0e9cf53e0e23bb8f0daa0a020d9f9b820d5045420d4cb4870d0ef4ce0cb5ecee0bba6b9a0b8d720d0b78320f0b1dbe950aff29bd0aa5aec20a9740ef0a40a0a80a0ef3aa0a02d1f709c4ac2109a3efbe098cef3c09167d9908b99d190874788d082fdda207baa1b706b1698206488404064660e606207b5c05e33b6805d5bc4305d28bea05703cb404ddd66304b717400473f6d1046528b604606e37045e4b190454c589040c0d6703f90b4903ebd2ea03d1231e035fe06f03288f7502bc5af40299f101028be10402365362020f141f0204ef4f02002eb301e90d510177caa200fc546900eb2bf30061d24e003d7d42002f032c
  | 8 => 0xf42f24d4ea997bdfd99ef520d4f5777ccf832f70cc8bdf0ec79093d7c6875ba2c5a87e0ac4b3c883c43b1ad6b2253451b12db426b0a20d1ab057486aaf3ade96a762c490a6883394a3f95b36a35caa4c97b763ec971ebb359534c40b9163d5129124594a8efa8f068e63d3ee8860edab8840b32e8659cf9374b7e2f970bbc4036f1af08d6b0721b86a4e99a268f97fea5df3d569454ae44240729b25396a49f838ae1db737991af7334fc84331d586692cc529aa2b4d8f6c2add13dd1fd30e5e13c3a2980fc11cbf05d28bea04606e37028be10401e90d51
  | 9 => 0x2add13dd
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x9d312
  | 5 => 0x2ec2040000ab2130000b833000014c22500014b2250002e12230001f025100000ab3000008f21300002220300004724100052e20300010d2410000612130001413400004ae1040002252050002942230004aa10400001b2410000e922500028a22300020920500017320300007120200034730200019b25200004e34100010423100021f1010004ae10300026c2240004e12040004aa10300000a74300026022300000c20200016125100023120500000a623000216b1000007b2200002161000000412210001c610000027632000011e2500000b520200010a2520004a3b200001c67300002643520004aa1020004aa6400002161010003572040003362040000892010000cd2510000c82530003aa7100001be234000454b300003092040004652200001e52420001842140001a724100011b2040001d43030002df2130001a020400016323100019a24000013e22400018f24100021b2500003e435000017e20300014b22000051f2400002532200004983300004132310004ae64000021b3400001e321500025c2130004ae73000049835000009f23100030d20400008c22100008b22400020522400000a10000041a2100000742410004aa73000003421300000a74000002e2040002521040000e22240002103030002c8b3000025210300021f1040002db2300002c810200048c2130000192420000b32140003f935100032a35100000a1030000922140003222500001862120002c02410000782140000ab2150002c87430003aa1000001c610400005a20400009a20400021f10000001020200027020300015322100016432100051e2100000002020002521010001c6103000507242000523b0200021b3410003c32030003fc2510000b832000012a341000252b2000021f1020002161020002402420004ab22300006830200040520500025273200022723100049422300023f3300004aa10000025f3510002533120001d82030002167310001c61020001a83300002912250000b831200042e21400020223000025334100004420200031e2510000b83520002526300001e22040004ae6200001352020002e925000000a1010003a02040004ae1000002c81010001c66310001593500003d220300000a1020003aa1030000e123000014520400000a10400023b25200018621500050ab020003aab3000000420400031320400021673000021a25100000a00000015322500012a342
  | 6 => 0x22b36000003010200006a3310002982400002841030002d010000002a1050003cd34000030d31400002710200025d101000221a020000246210001a821600023120400002410500006b35000010d36000006a2200002147400002cc2040002ff2240000c4204000223b13000001603000221b4300039234000021fb1200001f10500005a7430002bd2040000c321000021f7100000bc22100041b7100000d030300001f60300012a1000000bd2100003032400000c91030000c81020004121000002212030002d065000018e6200000c134100013310000000a10100019f7500000071050000783250000a331200000110200023922000004073100013d3400001fbb130001fab4300007026000000332100037934000019e3400003e635000024b1020001a330500003210000023410200014a642000325b500000e5b010002901000002c53300001f62040001fc2240003e63600001fa20300039610400003273100005b3250003af5000002d43250000307410002bc2040001f522400008230400024936000013636000021025100002a74300001324000002775400022310100021a2410002211040001bf34000008c34200020b1010001252400002c825000026932500013f2500001d820300013363200020474000019623000005aa2100003d34000001f7410001de2140001962400000896020003ea3500001db20500000110000034d2050000801030001f224100016420500016c34000029720600031ca0200012d26000006e32000022310300000a7430002211030000363240001ea1010001441010002922500001fb1010001fa1040001043100000017410001106310001bd2240001713050001aab1300020a3040003023100001ee341000223b0400007210400028f6200001b720500042133000024331500000a20200006a3410002893510002422310001a6b1200024510000010c26000030e730000032a5200014634000010925100019fb3200032435000004d63000033e7400002da20300012f1000000fb2300002702040001c52410001fb1030001f62030001fa1030000bc2410001f310000026b250000153305000204b010001073410000ed6310001f360300023fa2300035334000004d10200031d35000031520500000833400024565000028fb520002263060003123400001ca340000030a030001603010000e36410003afb200003aff300000e36420001bd3300003be22000033b10400004010200003c34100031f3040001a52430000cb2050001902120001b310300000aa120001192260002a734000019fa2000033a2060001293100000502160000371040001752050003afe400001ed3600001aa1010001223300002216120003e434000021230400002463100000f32000013f6400000c86230002d7a31000221a03000193a1000002aa200000c064100000a7030000c064200019f10300033b1030000241020001b31020003093130000b121000031b35000000c2100002f223000030d3610001aa10300015bb1200001a3040000191040001d633000000f35000006430100011c613000156b3200033b7300000c63030001a610200019010300001022000033524000018e1010001b23140001622240000053500004103300001faa03000120303000007a2000014fb34000144b2100001430400019f1020002d334000027920300019d1020000232260000da2200002c534000009364300014ab32000412b300003d6a4100001c2060000c963100029da2100014f2040000e43300002e520500017e1020001cd10100019010200010d3200000f96130002193130000806300000ca3300002a12600003c834100018b2100001752040001f62050002d53040000806310000cfb410001ff20300015925300018c210000296260000133b120001a23300000462200001af31500012fb3100037320300013b2240003041040001cda1000008e3400002072410002d43120003626030002841000002b674000014f1020002da20400019f7100001cd6510003b22300001f730300015b10100000aa050002d710400007264100031d30400015610300011cb2300012c20300035510200007321000008a2100001f03040003ef22000042136000014f1030001272040000cf6130003ce3500002a82050003b0240000110b210004021000003ab3400001022050003d6a020001d033000007024000014a1030002d7b5000001732000026f2040002e424000011d20400013a25200012fa4200005ab2100012fa020001441020001363500001566020001fbb5400028c20500015b10200033b10500012d23100003260200015610200010d2130002943040002d12400000b42030003f62400002d71030000f9b2300014f104000304732000339630000327b300002503100001b62500001ae3200000e5b2100014a1020003bea2000003f6320000edb21000133101000066210000027613000355b5100029d10400012f1030002aa30500029db50000175206000190a1200032510500011525200011425100005434100017b3060000376430001b23040000e3b3200028f104000040b0200024bb500000ca36000011722300020a3500000e1b3100020630600039334000006630200029d1000004092600000dbb2100011c10200014931400014c3610000cd20400040d3400000277150003557540001331020000d1b310001101020000cfb2300008960300012f101000374b300000603400000fb2320003c924000004d62100003a34000029d1020001852050000023500000c8b130002e335000023f1000002543030000196400003391000002f73500001f320300010220400024d31000017d2050000196430000c0b3200030410500028f10300012a6030000277140001aab5200032b2400000cd22400011c1030000b9b120002483030000f910200013136000011010100001122100009224000028e2600000271000000ed10200003e2160001873040000d824100019db5300010c31200025834100000a6120002d761000024f10500009bb3100024b1040000b034000008371000014fa040000a72340003257320000ce2310000e3103000342b300003223500000ca2310000e11030000be205000034216000093b230000f91030000d9330000212350000377a1000018eb5200023f1010000c32210000ed1010000d11030002d71050000cf1020000252100002ef2060001bc341000089b1300005a1000003f035000028f72100004860300009f30400004d64100009122400016f2420000a2340000083b120000c81010002993040003ab35000024f1040000e3102000038340000196250000080b2100002410100009a30500024b1030000a32420000fc3620000a22420000e11010000c01030001d73050000721000000ba33000009e2420000b910100004c33000001022600000a1000003047420002f0240000098242000325b200002ef2040000d11010001022060001fa7150000092120001a6a200000942420000cf10300041b7200000062060001992400001d63500000c4203000092241000028306000219361000109101000072b310000931010000c225000005f20300005a74000014930400009b10300008d2520000c01020003dd3600000732140001d03400000306030002412050000b910200035510100009310200005ab31000109b500003c82400001f3a0300010910000028d30400002920000008c23100020410500028f10500024f7310001096510001f03600001fb10200008910100014ab540002d773200010820500009c30100009b10100017433000001fb5000007c2300000e2231000048b130000003060000552340000db1000000326120000801020001172060000c910000027b1020001a23500001d43140000502140000931030000113230001243140000b035000027532000009132300006925100032636000006824100028c206000037b130002041040003be62000005c24100014fa0300008910300024635000041a310000133b53000204a31000402730000032b0200007210300006a23000012fb52000030b130000c9101000030100000080101000190b500001e23600001f310100002ab320003961000000ec210000027b430000352350000d1a010003d610000006c25000009036200019f7150001e420400020120400005a10300024f1020002e42300001b2360000290a0200041b75000024a63000004810200001fb1300015b60200002721300008f202000211330000073312000072101000019b2300027823000003f1000000c965100013c3300000232240001b53420002583100002b610000002223100004810100036210000014835100007b36000000ab3200001c203000007b320002ac25100020473200001a23400002410000003f10100001722100027b75300038523000011c101000001b1300006933000039326100000165000003710000000e2210001b235000009823000019f10500014132000019d1040000371010000d33140001ad35000005031200003210100038526000004810300003010100002b3020003d52060000277200003f32600002d12300003d520400010334000002a10300003f10200002710400019fb30000214b300001901050001483140000191010003b92060000613500000f91010002252200000533620000d33100000371030000c1240000083a2000005c34000001f10100020925000019f10400021410200024f74100020b6300001eb35000003210200001910200003010300022930500003932000009c3510000c9b5300002a10200006d20500003c31300002326000002710300015426000000a1030000e170300014f7150000071030003e720400009020400024f6500001e33600001873600001901040002db2260001293140000011010001f310200001f1030003e3203000355b010002d763000000f251000001b200000191030000f33420003af5020003af10000004d1010000d11000000e920400028c2040003af50300028a30500005a6100002c02500001e2340000214b410000ea3400003aff1400000a10200008c24100000710200002ab3000007920400040274000005aa5100014132100002ab500002d7b2000013f732000100a3100037f30300000f21200031d36000021a3420000011030001493600003f8242000355100000093b5400010d2120001cd10500007c24000020723100041835000023f61400027b1000002993500003a2b0200004d65100009c34100032771400012234000021474300000d3610000223300001441040003af73000010c3320000f33230001930000003aff2000013f10400027b104000007b300001ba2100000302030001463500000b13200001542030002047420000ea3030003afe32000007b500000b522500036c3100003b520400006a2400003dd3500003277130000b735000009bb500001331040001f371400012f1040001243610003af504000027a1300040d3600002542040000891000003af40300012a10400037b30300018e10000009b70300017e00000014410300019d631000072b2400013fa300001901010000fd26000019d10500013f1030002162500000e02400001007300001d92210003e630400024f10300018924000011a3420001d634000019310500016634000019920300000aa020003473050001091040000e43400001cd7320000393210000b73040001243510002463400002ee24000015c34000004db5200012a1020000ce33000006521000013fa5000000331000037e20500010010400009ba410001560000000e57300001672210000d172500002462000012f7030000f9104000040b5200003fb5300038d21300017e1050001e2350000214a210003bb3500000ed104000109a3100010624000001a35000005ab410000442050001091030001982410002e326100005d2030000a63300003b52030000c42050000082420000481000001542050000e510400013d3030001a23400000cf1000000fd2030000652150000d336100010010300038525000014f10000009225000003264000032761200021f1030000f9b20000362b4300030e1000000963050000db1040000c81000000e5a51000412a2100010973000012f723000350340000024b5200019e3500002123510000d934000015b1050000edb200000d1105000109a510002141010001852040000c333000014e3200003afe300003682240002ac21000007725000020734200012a00000032710000017d20400014f101000190a1000004a204000225226000076304000204103000083b500000e51030001e83050000c010500005c3500003f626000003e2150000d33510000b910400001b2050001441050002493400000db1030001567030000ba3400001382400002f36300002906320002e333000011234000037e20400005aa4100000031000035223500013f1050003aff4000016f2120002041000000d110400010900000017e7320000cf10400006c2600000613040001eb3400003482230003771030002846130000c91040003741030000c81040003be10000009b10200032774000017436000011ca100000c0b3000010000000027b64100012f1050003b92040003e92040001d131200012a1050000b91030003a02030003621040002e030500029d7030003b32040002ac2200003afe200002f36200000023100003ef2500000ad2020003c92600002df20600015b731000284a020000891050001863400002cc2060001863240003741020002df2040001567430000831040000fd205000032a320000e50000001de21600032023000011236000032422400008010500009b1040002ee23000005a7250002bd20600000620400010910500018c34000003a30300017435000036210300030eb210000db0000003852400001f37040001aa1000001ae32100029b31000024a6310000033410001447020000cb2060000c97320000d10000003b52050001447320001001050000b964000003273000012d23000009b10000013f7310000c900000007210500004da1000005431300008910400024f63000019e3510000533200000ca3500001ba216000032a4100013c36000037e20600008310300024633000019363100008010400024f10000005d20400030723400018520600000170100000aa4200010e2400002e336000005a1050002346310001433500001e426000018730300017d2060000062010003271030000e5105000193a2000012a72100035b21000010c23000010820400003072500038d6100000e110200028d35000004d1040002f62210000033130000db1050001bd33100009b00000022e20400005ab5100004810400013d34100009f35000009e34100008965000013c35000004010400003936200003f10400013f1020000c910500028861200021f6320000c810500010973200014410000005a10400030c20500018926000038120300010d3300000371050003263500001172030000e1100000080732000144b5000016f34300004d10300000a7150002d420500012d25000003210400008d35100008300000003010500001b2010002046310000ab3030003202400002f310000030e1010003ff24000011735100002410400004010300003935200019f7200002f310100022310000009b1050000c420600007274300017921600001f1020000223500000e573200006033000010c2500000942400000c8b420000191050000720000000ad3120000462240000e17430000a42060000321030000301040001eb3300000db73200000a10500000710400018635000000e2060000271050000d420500006935000012fa0100030eb5000010010000004864000000a60200033bb500000241030001062300000e735000000110500033b10000019a2230000831050003243040001d43100000c1331000030a05000284b430000c97420000c87410001153100000a420400001f1040000a32410002c410200004d0000002113400002132260001f030300031c100000014350000040721000100a5100003f731000082360000007b3100030410000038c34000034620400000a1040000da3410000400000001082060000e510000001910000029c2510000cfb510001fb1000000377410000721020002982420003133040001a671000000233000004420300013826000000110400005ab3000013d2500001aa62300034f25000003700000006824000007023000009b74300031c6500001d63600002a210200020473000003200000033526000005a10200001f1000000163040000092140003051000002cf24000001f6200002a125000008c3320000e1a2100002a00000010063200004d6200000270000000cf75000032a21300029625000004d1050000240000000c731600003836000016e2310001a67400004092040003c53400000c875000036920300001974200028410400001822000032d3140000b33250000837310001a6b5000021410000004010500001900000026d36000030565000029d1010000a32610002993600001c721600026223100037324000039030400028c20300001b203000027101000339b5300025934000026436000003710200000a00000000700000023f2230001e334000041b7400001a23600003b77400003f033000041d306000032105000001000000082350000098340
  | 7 => 0xeb60000003100000005b2100001e10300001d10100003060600001de5200002410000000b10400001c10300000fe50000026b6000001f10100001b10300000a10500000060600002820300000310200002810000001a241000002102000021e50000005724000019100000029a6100000870300002a24000001d40500000170300000110600000e70300000010200002465000001ca6000001c61000002570300000e70400001c10200001a10300001910100001b10200000810400001ab30000007102000018b3000000060500001810300000e100000025b50000017706000029a6000001450300001ab40000026b30000012b50000014504000014e02000003b51000014f15000001706000027604000017b43000014e5200000ff2100001a101000019103000034b60000012b0300001cb30000031e40000018102000009e5300001cb60000016b31000008605000023b40000031730000014f04000016a60000015b31000003754000007e5300000ff54000019a2100000ba50000015100000010632000002751000006103000006f20000031500000001100000033a4000001aa30000014e4300000df2100000175400001df20000012b60000000753000014b3200002b330000030603000023a60000013b31000014f03000031f4000000f63100002eb50000021f40000012b13000002b04000014505000014404000012703000014202000029b61000023715000017104000033a6000000cb40000025b4000000df3000002760300001861500000e61300001610300000450000000d631000021e3000000ff3200000510100000c62300000fe21000015103000009f1200000f403000017103000005603000005b5000002e340000029b5100000fe52000024e2000000f501000007f1000002860400000410300000b64100001410300002ba60000003a21000000a21000013103000016101000009f5300000a65300001210000001210100001510100000df32000014f42000007f5300000de21000024f3000000d40300000270500000de52000029b4000000d501000014401000014102000027100000013101000018240000021f20000008643000007620000019a6200000060400001560500002e73000001210300000310100002a710000006f21000014405000009f4300002eb3000002aa2000000df2000000210400001730500000cb60000007f4300000bb4000002010000002f65000000110100000010400001110200001ab6000002bb50000018715000009400000003206000014e42000009e12000014f4300002b71000000c60300000f502000007f2100000df4000001fb6200000f504000009e51000007e1000001450100001960600000ff43000009502000023b61000001601000006630000023612000007e5100001df5000000663100000750000001cb20000033230000000704000025303000015604000025740000006f5400002c703000010b02000015a2100000d502000029b3000001ab21000035e50000013b4000001276000000d400000004f1200002810200000df54000020b50000014a0200000ba60000035a10000014e03000008100000031e5000000de4100000c10000000fe42000006f3200000a60400000fb21000006e2100002aa3000000640300000cb21000019b62000018613000029b5000000f40000000560400000650100000f404000005613000004f05000009602000012750000015705000035f20000035f5000002510200000eb43000014e1500000463200000db2100003325000000950100003410500000cb13000009503000028714000009f5400000750100000d504000019b52000032606000007503000009e42000003603000003713000007f32000007f54000012303000014f52000007e4000000bb3100000070300002e10000000a10000000162100000ab4300000f10200002ba3000000160500000fe53000004f31000018b60000021f10000024500000010102000004e12000004e0500000370500000ff41000004403000016a5000000361300002ab40000016b40000004e5100003110000001df10000009e31000012b64000004502000002643000025100000009b12000018b2000002a63000000e760000009f50000007e3100000161300002c75000000650200000f405000008b1300001ca3000000f101000000641000007b1000000e104000013b30000006504000009504000002704000006f4300000d10200001871600000940300000de5300003470400000b24100000f50300000c101000006e51000007504000003a0600000062100000a704000005b2000001f10200003310300001f72400001f606000021e40000006f50000016603000012b4000000b10300000e10300000d40500000d101000009f0200000a104000032105000011b6300001f20400000fe4100000c10300000ff42000012a60000006f10000013b6000001670300000d503000006e4200000d40400000f50500001ca50000006b2100002a22000002cb40000030604000021f50000008604000008a6000002c74000000910100002a61000000b101000015a5100000e36000002071400000650500000640400000810100000a103000020704000005b60000007101000000206000007e52000009f32000004501000017b2100001a10200001910200001f60500003010500000df50000017613000019724000004f54000007f30000009e40000013a4100000d505000004e42000017721000024e4000000940500000910200002b61000002fa5000000bb5000000c70300000860300000810300000060200001df3000000710000001c71300000940400001562100001de3000002e103000002604000005b43000032605000031e5300000750200002070300000160200002c10400002c303000018a5000002b103000035f1000002162000000610200002aa6000001962100001861400000fe20000004b12000012b62000017101000009e32000006f41000009f31000014715000012623000019603000020b60000004504000007e30000009505000007f31000029b6000000650000000ff3100000610100001374000002cb50000010b63000015102000026b40000001705000006503000002a21000005a50000006405000015a60000006e4000001610000000de54000003b4300002bb3000001236000000510400000fb53000028a03000004100000002b1300000fe3100002b730000031e3000002a64000001210200000df31000016a40000031f21000001b43000003203000000b3100000360400001de10000006e41000006f42000013b2100000df41000008705000004101000032604000017100000004e5300002a10300000aa6000000640000003326000002910400001a72100001972300000510300001cb41000027105000031f53000003a6100001235000000db5300002610400000fe1000000de3100002ab5000000361400002371000003430500001a10000002860500000de42000009e5400002e740000001a21000004405000023a3000000410200000c740000002606000007e5400000a705000004503000024f4000001de4000001260300000f40100000bb2400000440400000310400001672300003363000000ab65000002101000030653000009f42000017704000018a30000007f20000025104000005a6000002610000002aa40000035e2000000a721000029710000024102000009e3000001960500001f603000001104000007f40000000103000000a06000004e0200000510000002fa40000023104000019623000004400000031e20000022104000014e0500000cb0300001372300000310300000d401000015a04000008b6400000450500002e631000018a40000003301000009e41000002103000007e2000001710200002c643000007e4100002b63100000110300000c34000001770500000010100002cb6000000910000000b62300000ea60000024e53000006e20000006f31000035e40000014100000000603000021630000006f51000024e30000031f3000002ab30000033650000023a2000002c100000018b10000004f0400002110200001ca61000006e3000001410100000940200000c303000006e31000033a3000001f10400002bb6000000ff10000000601000006e52000024e50000009f3000000fe3000000ff5000000ab2100000f40200002e72100001e10400001d10200001970400001ab50000004e5400001ca40000003a0300001ca2000003010000001c10100001970300000de4000001b10400001cb40000021e5300001871000002a632000029642000004f3200001f100000001606000027706000024400000013b42000027653000009e02000004e04000000706000004f42000003a5100002664100002eb40000018a6000000d40200000640100002f603000035b2000000ff2000000b72600000de3000001a104000035b5000001910400000ff4000001de53000001a51000024f5300001cb50000004b53000018104000004e3200000e102000008a2100000d104000004e4100000c10500000570300000ba3000000bb6000001d72000000fe4000002eb60000025643000018a20000031b2100000a603000031f20000029a50000014e0400000b106000023642000023b20000006e5000000e603000024f4300002264200000db2000000a10200000de43000009401000013340000023a4000002a712000003b01000023b6000002534000000c104000002601000002b24000018b40000013100000012740000029a4000000de20000024f2100002bb20000004402000032100000001b6100000910400002361000002eb21000000b24000021f53000031f5000002440200000b105000032603000008102000000100000013b50000007104000024e51000006e1000001450000002bb2100000ba4100000a101000024620000004f03000025b0300002ab2000000eb5000001710500001de50000004f02000023b30000021621000019604000013a62000023b5000000e714000021e1000001df5300000910300002961000000640200000b74000001610200001f64100000c721000006f30000007e42000021f4300000810500001f604000007103000015104000002621000007e21000034b05000002706000023a5000001e64200002b231000029a30000006105000009e5200000020400000210000002aa5000002ab3100000de10000009e4300002e33000001310200002a612000007e5000001b64200001df43000021402000034703000012104000007e4300000b34000002aa61000009640000021501000014f0500001df4000000070500003310000002464000002f25000000ab60000006e5300003262100002ab6000002860300001df2100002450100000610400000874100000a70300001a64100001964300002450300002ba21000007721000018a10000006e32000003606000000a51000024f32000024f5400001d40200001864000001560300001c710000007f41000018642000009e5000001de5100002bb40000026b31000000201000014e1400001d400000004401000024f5000003366000002ba4000000510500002fa6000000ca6000000b102000021e2000002cb03000015204000025b6000001110300000bb30000006e54000002605000029a2000000df1000000410400000b10000000372600000eb51000002726000024e3100000b75000002a620000035e30000035e10000006732000018610000005102000004e03000005721000035f3000002a23000000ca50000006f5200000600000000ea62000023b32000022b32000021400000004e43000021503000021f32000021f54000034100000004e31000032a21000021e4100000310600000b350000002106000014f32000035f40000017653000017703000024f2000000ba4000001d501000004e52000029b20000001102000033a50000000106000017b0500001d50300000cb5000000160400002ba2000001df3200000a714000021f3000000260300001df54000014602000005714000001603000026101000013721000014f1400002510100000e62400000500000001564100000310500002860600001de20000024101000027605000020b43000034705000002105000004731000008a6200001fb31000021504000018b50000001105000021403000004f4100001db1000000400000000010500001362000001010300000570400001de3100001264300002ba5000002c35000001eb32000014f54000000a04000003621000031b2000003060500000230400001cb3200002760600001d50400001bb3200000360500000f10300001d403000027626000014a0500000510600001fa04000021610000003714000014e32000002741000009f40000012340000008621000026b50000003000000006f40000014e13000004105000001714000014502000002000000001704000025a6000001ab31000020104000019b13000000743000009500000014f0200000e101000011630000001000000031b5000001f103000018b3200000d10300000000000002f10000000ff3000000c10200000de5000002c34000000fe54
  | 8 => 0x102000000e53000000f10000000f53000000620000000f43000000f21000000e10000000402000000e51000000500000000501000000503000000f32000000f54000000e40000000e31000000b10000000504000000403000000101000000e52000000f30000000405000000100000000502000000404000000e30000000f31000000505000000e54000000f20000000f40000000b52000000e20000000e41000000400000000401000000104000000e42000000103000000e21000000e50000000e43000000721000000f41000000000000000105000000e32000000731000000f52000000f51000000f42000000f50
  | _ => 0
def Z_I (s : ℕ) := bar 270 (Sgen 270 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 1 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 1 0 = true := h_4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 47 150 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 197 0 = true := (@span_join (Z_I 5) 150 0 47 h_5_0 h_5_150)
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
theorem h_6_1350 : span (Z_I 6) 42 1350 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1392 0 = true := (@span_join (Z_I 6) 1350 0 42 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350)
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
theorem h_7_1050 : span (Z_I 7) 9 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1059 0 = true := (@span_join (Z_I 7) 1050 0 9 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982167873083473900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 270 9 (fun x : Fin 6 → Bool => (15982167873083473900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (2 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982167873083473900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [13, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 11]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982167873083473900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_128371__k10

theorem PEqualNP.Outside.V_meta_128371__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982167873083473900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982167873083473900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_128371__k10.upper, PEqualNP.Outside.V_meta_128371__k10.lower⟩
