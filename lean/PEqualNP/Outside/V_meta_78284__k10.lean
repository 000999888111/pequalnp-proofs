import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78284__k10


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

def rows_I : List ℕ := [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 24, 24, 24, 24, 24, 26, 26, 26, 26, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 32, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 11, 25, 35, 11, 14, 22, 35, 11, 15, 23, 27, 35, 39, 43, 51, 14, 22, 15, 23, 29, 39, 45, 53, 14, 15, 22, 23, 30, 39, 46, 54, 11, 14, 15, 22, 23, 31, 35, 39, 47, 55, 11, 14, 25, 11, 15, 25, 27, 29, 43, 45, 57, 11, 14, 15, 27, 30, 43, 46, 14, 15, 29, 30, 45, 46, 11, 14, 15, 25, 29, 31, 45, 47, 61, 22, 25, 23, 25, 27, 29, 51, 53, 57, 22, 23, 27, 30, 51, 54, 11, 22, 23, 25, 27, 31, 35, 51, 55, 59, 22, 23, 29, 30, 53, 54, 22, 23, 25, 29, 31, 53, 55, 61, 25, 27, 29, 30, 57, 11, 14, 22, 25, 27, 30, 31, 59, 62, 14, 22, 25, 29, 30, 31, 61, 62, 35, 35, 39, 43, 45, 51, 53, 57, 35, 39, 43, 46, 51, 54, 39, 45, 46, 53, 54, 35, 39, 45, 47, 53, 55, 61, 14, 22, 35, 39, 46, 47, 54, 55, 62, 43, 45, 46, 57, 11, 25, 35, 43, 45, 47, 57, 59, 61, 11, 14, 35, 43, 46, 47, 59, 62, 14, 45, 46, 47, 61, 62, 51, 53, 54, 57, 25, 35, 51, 53, 55, 57, 59, 61, 22, 35, 51, 54, 55, 59, 62, 22, 53, 54, 55, 61, 62, 25, 57, 59, 61, 62, 27, 30, 43, 46, 51, 54, 57, 59, 62, 63, 29, 30, 45, 46, 53, 54, 57, 61, 62, 63]
def xs_I : List ℕ := [0x2d5b55ed36ffb69b7ff6acfeb5ffdb1b37fe5bfd5bfdfd596ffdfd4abf3fe78000000001fe00007fc001fc007f000001fe07fe07f3fe000ff1ff807e7f87, 0x32aefe96ff565b7fd5abff575fcbecfeea53aff7fcaaa7aff95bffffcbfffe801ff800fe00007f8003fe001f80007fc00007fff8000007f001ffff807ff8, 0x3bfcab1fd9986feca60dfbfdfa953eecccfbfd26ad4bf6feb292efbfffc9987fe0003f00001f800003ffffe0007f8001fff8000003fff80001ffffff8000, 0x3cff3ff860e18ffeff7f319863263f7f7f9c32393275ffffffff49d4d552cdffffffc000001ffffffc000000007ffffe0000000003fffffffe0000000000, 0x3f3fcffffdfdfc303851c2e18c383fbf9fffffbeffff3830c4e48e2726a3117fffffffffffe0000000000000007ffffffffffffffc000000000000000000, 0x3fcff3df7efeffbf3f9ffcfffffff03010e0c3c0c381c0c30700f038383c227fffffffffffffffffffffffffff8000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x3
  | 4 => 0x39
  | 5 => 0x6b3
  | 6 => 0x12f5
  | 7 => 0x7e7
  | 8 => 0x32
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0xf12c6e62a2dbf72f429e601e
  | 4 => 0xfeb16a8cf5a4352ef535b05be84224a5e715c614d8dab260d874995dce3f97d1c83f83e7c4ccf0c8c457a041c3ce439dc2d0d723bb4bcddbb3c3f7069b2c0d1398cef31b94e2a2ee8b4b439288b69308869d99f9802c04927f02588276999bc774805ff0703323156bfa1575641e74fe61c2091a6152a61b611294bb5801a69857e8fb1552da578c52ad496f4e8be38f4ad8838f471e4f1c455e817c427b0af94095b24c4092ce663bb2a0fc3744a1512d6d24e22c41b04e2824e08a17855c3e150873c514c0faf41442c8df11804ca80d33ade50878cd420418b7fa030697860012dcf2
  | 5 => 0xffc1a3dbff887c28ff7d6485ff77b644ff2e70dfff118d9eff09741fff018e30feefde94feeaf6c4feeabc3cfedcb6c9fea302bdfe8f0acbfe7f006efe7874a0fe721ef6fe6dc404fdff35fcfdc3aa96fdbc4604fd9880dafd6979fbfd5d4461fd50c3cdfce0e9f6fcaf7a95fc9db18bfc73f334fc6db110fc2dfbd0fc2508c0fc1ad85ffbdca9b6fba7a4c3fba626ddfb659fe3fb2fc84afb1eaeaafb0966c1faf8b3c6faee6873fae707fafac7499afa8f858afa6f854efa59b8affa0c7d93fa09962ef9a4ff07f949faa2f93d3fbcf8f3d010f8bedaebf8b06d71f84a914cf8042a86f7e857aaf7bb17b2f7931505f77ec7d7f7424d8af6bf80ecf6bccd4ef6675082f649e31ff63c077bf60c734af5c19ee5f566f17af5317fc5f5230bcdf50ac0a1f501b80df4e89ba1f48bd996f4702994f453d93ff43bde73f42c3d12f409b96cf3ad2427f37034dff369afccf35b026af330b35cf3118437f2e3b0cbf2c404b5f2796b51f23c5ab5f2337442f21119a8f1eaff33f184b870f16e01f7f15f8861f147d6abf12fd2b2f115b01ef10b133bf03beba9f0084a8bf00533e9effff5c5efbb906bef5b1a7beeddafd5eeb4bbf7ee376bc8ee0e17b1ee05d72cedf8cdd1edf3b501edda4d06ed9cef60ed94627eed80730aed7f3409ed344a4ced0f6e84ecfe0f68ecc64620ecba1781ec7d30d6ec70453eec23394eebd792c9eb68b710eb619c2beb4767ceeafe4804ea6b91d1ea5e3558ea5908d4e9f52683e9922e50e9123dbce896f6abe875b2e6e8583470e843ab64e82fce73e81cc4d6e81b7fd0e7e853ece7b03e52e77c29a6e779a39be6ff00e2e6d6fd44e6a7cf4fe6a179a1e69927f2e692974de67f1b8ae66a9a8ee66563b0e5e47d0ee49a359be48f9eafe48a2896e46f80afe449e147e41ed57be3f5beace3e00f28e3b0cc50e362567be3469b93e2eadbffe2b67da4e2944a56e2426ea2e23933f7e20c98cfe1f7919ae1d0a2c2e1b1c72ee19d5226e18cdf2de16fff5ee164165ae1566583e1443ffde118853ce0f63face0dedf7fe0a7414ae0869bc9e059e81fe034c611e02a06f2dfcdc332dfbf5030df7e5ee3df5cc741df0ecd06dee72605ded8f7b0decdbe0adec5399edebd5ce2deb685dcdea5bb5dde5d481fde4d1598ddebce11ddc320dcddaaed73dda88a95dd861c70dd596683dd3222d8dc84d9badc4155a3dc4010a6dc2daf91dc20f8ccdc0a2eb4dbd8035adbccb465dbb178c7db4b2a77db28401bdb207e61db1e1c9fdae89787dab3dd9fda98a087da8ae2a9da68d680da314d0ada0cc115d9ddfd90d9d01042d995d8bbd94fec84d93925f2d92cbe5fd8fced3cd8eb94ccd8dab260d8830b5dd863ee74d8600ba5d8507e21d81da5dbd80f9879d7eb2161d7ae1a06d772d388d73ec1d6d710705cd6e68d4fd6de2985d6d9d66ad6d72025d6b9d721d6939bd5d674aae3d5fe0e3cd5b64560d59e9664d519afe2d5079463d4f2c4bbd4f12938d4df24f2d4d3802cd4be3affd47a8181d46a1325d43e6626d43d5d27d42ed10fd3f9a056d3b3c4d0d39ee9b1d3688e71d3652ec1d308e013d30346b3d2b4c954d1f2ce4bd1eef33ed1666b68d16571a1d1276db0d11d0e67d117d499d116b956d10ac720d107ccdbd0cbf6e1d0c97216d098f9b8d0984a7dd08b3b3ed071cfe7d054a01fcfcc68b4cfc38276cfc09a4ecfbd5293cfa094e6cf693913cf45c024cf23fc6ecedbcc0acebc8eb0ce9acdf6ce881b8ece77b333ce7570b0ce7533a0ce6b8f8cce2bc7d9ce1ba9ddcd98a024cd81e1e9cd639023cd4f42bccd1a0761cd11ebb5cd03e773ccb6f093ccb35381ccae88a5cc723ccfcc2ab177cc118da3cb9e43a4cb50fda2cb38029cca85e841ca5e93f8ca240a16ca15381eca040359c9fb6b66c9b7a4bcc98f31b0c96768e1c8e0b541c8d2e13ac852958cc839962ec7fc2974c7d5de54c78957aac702d46ec67514a2c670d046c644377cc60e6491c6050603c5f42f1fc5dd7191c5c0e804c57edaf2c573ec7fc5731f53c55b1b5ac53ff053c53c0382c51f4028c4fe3653c4ee58b1c49a33b1c49995b0c46056c2c4499bbcc42b3e6dc41450fbc40fffabc3866323c363eadec34f45c7c2ea87c5c2e26442c2ab4e50c289772bc267401dc236473ec212b8cbc20a2a5ac20866bfc1e26b2dc19058b5c18c6abcc14fefb1c116aa41c0767a53c0727d98c026888dc0208128c00e14dfbff121d6bfc5f13fbf9fa057bf8e3efabf8044a7bf0d1148beb63f7ebe84517cbe5b739ebe47b4b3be3015aabdf0cfddbdbd76f8bdbd6df6bd703286bcb5369bbca035edbc992ed0bc868cd4bc408432bc2f3cbbbbc23a25bba8db29bb5c043fbb4bcddbbb2b5318bb19aab3ba82d986ba4fff8dba425a92ba3be762ba027b67b9f73e7cb9e68d66b9db40efb9db3a62b9c25342b9aedcd6b9a4251eb97e6273b93b6ba1b9019996b8a9771bb8a17febb85b4476b84e6b8cb8295faeb80b57d0b80321ccb7ee84bfb7649604b725da1db6f4ef4db6c1105db6a9905ab692acb6b684bd3eb60bc493b60384acb5f3120bb5ee9ea3b5e6bfe9b5df8908b5dc5220b5d5dfa8b5c6dc49b5843e85b51c7313b5057cffb4d058fcb479d427b4600eb9b3a8cb96b363e306b3214f15b2e2bc92b2b2765bb1e1bdbab1d6361bb1ca34ecb18cb040b16560feb1650a01b151b113b14597cfb1435d3ab127a1bfb035775cb00ce6cfafff2fdcafe2ff2fafca5930af8dc3cfaf8c6bedaeaa7c2eae19e10dae12f4a2ae12a70fade662c4ad8a2f8fad79814cad713b64ad6351ebad3ff08eacf4cd7bacec5411accbcf95ac99f63bac73796cac6b6af4ac51d10aac4f5a04ac339bd7ac07a3ceabff73d1abde876fab7bb441ab515382ab35cb96aa99097baa962407aa7f1b21aa3bbd06aa373ed7aa36a7e8aa2316f7aa1a0764a9fd3f63a9fb59fca9aa8946a91c71e0a8fec8d4a8f8e053a8c83055a8955bcda844bad3a824e8fea81daed9a7e4de4ba7c73552a7b82480a7ac264aa7a28a7ba79b1ae9a794db7ca76ad905a7677a25a72ac7a5a728bf18a71a8171a6d5b64ea6b3e2f8a6780082a66da4aaa65742f6a64586d2a6438548a60842d2a5e74cc4a5ab7ed6a5a4f638a58520c5a5537fbda54da941a529132da514fcc8a502f047a4fe07c4a4fab94ea4f989d6a4ee8ae8a4d973e4a4c7b2faa4bbe21ea4914116a47fcc1ea447ded5a3eb50b8a3e24b2aa3668bc4a3152344a2f92182a18636a9a12352dca110a3f4a10057d3a0ec99cca09b369ba00134159fe400929fc72e7f9fa3be679f8dd5929f8cb9139f5430b19f1dfe289eddcb559ed4a6f29ea58b9c9ea223d79e7b243c9e71f7ff9e6b5b079e6816c19e43af109e26b40e9d9530469d5be4f39d5684c49d52dd639d24b4b89cefd3179cddc22c9cbe43a39cb00f0b9cabdec59c64ded69c3e05e69c301fdc9b8154409b72b5119b49481c9b38d7a59b199d889b09a49e9ac48c0b9a3959d49a372ef99a31a4529a1f77c7995fcfd0994a88d0993737719916419b986b61c198684c2998138fb597fed52197e0ea6797c53fd4978d8e8e97481db496de6d68969288c595bba15d9595e19795932462955217a69546ec649538344d95216761950f3a969503b5f094e2a2ee949dc640948e1adf945c6f289451d13594404df1943923d993e391de93b8d42b93b44fd6936fd8f092d6ae4f92d494ca92bf61b792be8fe492b3fc239291065a928ed5aa927ac8759250e85a92279b3f921a3b139217fc989205a51e91d4fc9c9182b72d9119008c90ff650e90c73449906bccda9053b334902f183890110edb8ff34c288fd239828fc817f68f9afe928f6129798f5b4df38f528afd8f3611608ee820a38ed11dda8eadafb38ea96b918e8d81a88e19fee08e0146458deb89398dd792c38dd575cb8dc9d3978d57b62d8d4c46a88d30bf0d8d18be1c8cb456af8c868d1e8c6640538be71b538bd8c41e8bcc28568b76b4668b5dab698b5268d38b4cd5038ac85aad8a8910188a6967f98a639b788a5c9e738a30ad938a0e4fb989d66685897246808925172888ed49c888b56fff88a127748892b7df888e9a1a885b75ae8836b28287b19b3f878be3dd874983078718be2186ab015086a5a65f8689ad2c86801e3486763b678623ed92861fce23860f2b5185fb8cf18569a72285685fc785561c0b8545423984dc9e8984d593e684bcedd8844eeb2083f130e483e59d5483a76d278377852e836148bd8332a460832c46008320f823830b6d9c82fa74e382cd9a55828dbcdf826b9238825a6a78825582288202905781dc4c3181d62190819a3909818e9a9381704de38164cf83813d8f938138cfd980f7183d80e35b2980cf7bad80af9169804df6017fde7f187f875b497f6823857f3911917f2f35897f2309c57ed970c07ed82fd97eca24fc7eb353807eaf21617eab23837ea127a27e8ebe937e3161c37e2feda07d79fe227d0f97d07cc5b7167cb6e3b47cacf9177ca13ff37c49f1b97c48b1677c2c957e7c1cb22d7c1052a57c0b627d7bd164087bc663917b3abb537b2d9a4f7b0ea6be7ac76edd7aa3492a7a69acf97a66cedb7a2cd6d779de099f79755dc5796cde3a794af319794045707939f39f792ea80c792aa2f07916848278eb05ab78c6901f78bdfe9478ae5003788b630c7870b448783a4edd7802bbfb77f6983777a72000772f8a1e77246a2a770d984477011707761f15b875dda1bb75cac9d475a667b17582d044756b538a7556b24d753ba56d752af8207517485274cdffeb74cc6bd074ca1445748a387f7428fbb174044e4974031aa173fd1f2073bca85d73b91e3a738557cc7352416f73496ff473347a397311e03272f3c61872df44617220909671ffe06371f7ecf771c288f671c078ee7197bc4c7185eaa0714dd3897137499c711ecb2e7113ea8070e98c4b7066a2c8704e3f7a7040b646703985a47029a3336ff24f8b6fcf79f76fac9ce86f7490c46f4b423f6f40f6e66f3723186f34ed466f2cc5dc6eefd4b36ee979a16ee8081d6ed418346ed3b5fc6eaef4c36e8025dc6e4e038b6e11b24b6df9ff666de26b596dc6e64e6db546a26daed8126d8083596d75cae56d3db6e46d1736c36ce8db366cc4d50c6c9394d16c86408b6c4a9f6c6c3784206c1881336c0f419c6c0747526bb21bfa6bacfb686b860bb46b7a5cdc6b3e5d656b272f5a6b1242ef6b089a916ac857a76aa8834e6a9640ef69f3ec7969c406a269bc0bdb69ac496a696fb397696516b4693dedda6914539f6906af0268f2584c68b9638768b65359688be100686fd798682f277867ea80ba67dac29d67bf9e7267bd5a1567b814296740ad506709766b67039d1c67014b79670105f266e2e0ef66bc4f02669d48ca66703f7b6620ed94660a6ca065b057b365950a4b65708721656aeec96550e9ff652286a364fc980c649de412646e8a6f644b1c2a6425ded5640f355663dcb26063b3e64b63b02b4063569bb1632fafc36304336262fc668262e7fd2862e51ad662e40a60629124be627ffb5b626b10826257dee86255d3a76246ae446241448d623d4e46621d70cb61d5e1ed611f9cb7610cfbac60ebc95c60e7982260e087c860d7ce9b60a00dec6095bbd5608079716075834960614c3b605353da601263fb6008055e5fff8d975ff0ae595fccf1d75f7c54a85f4bde765efdc9095eecd8e85ea50f465e8ee4205e7fde4f5e3f58f05e1034db5dc5090a5dbb2f705d9d8f285d4bcb395d3f49285d32b5dc5d27f0525d2185235cd22cb35cc59d915c8897d55c66e1655c55d49c5c3aa5835c172d465be94fa25ba1b3245b9c87ca5b93196a5b4406c95b4210235b3b5cfc5b3663785b0663125aefa64a5acbc4925abb850f5a9258fb5a728e3c5a5afbc95a51e9ff5a41343e5a26d59959f73e6059ed50bf59e1e8e259acd48b597f520458d4ee0258d488ca58c31694589730ab588c2355587756f2583db8bf5835f7865810e5fc57f3ebbf57bacd3657b390c057a8fe6e579d5dcf578c996f574c40cb573a3bbc56fddda456ceb42056861faf5636a8a4560229e955f8968155c7864355bd5109558d37dc5580a6b955676fdb5554087154be637254a9b76c549a3b40549709c8547c2803547a859754793ea95458cff55426def653efd78653d5bb2c53c6a54c53a417b75398e6e35392e234538ceac05351453a52de9c2852d66c2b52ad496f52561d18521246e75205a8d95201ac7a51e58cb551d06d535198d7765159239851534734514cd75451250e24511f7c8c510a9ab75104581d50f0ffbe50e41f5d50ca3627506bca055036ab25501858144fcc09df4fc114a64f98804a4f836e174f4dc6c64f49e5784f446cf34f0c41204ef85de84ed6b90d4ec0b79f4e9e6acd4e91002c4e7716384e7239f34e2e86f64e12133e4dcef55a4d90de274d5a3b7b4d4602ff4d354e0d4d33b3534d1d12f84d0a15614cfa35b64ca9e4184c840a154c739fd84c674dc84c352cfb4c242b2a4c0c97014be6e35c4bddad3b4bc8bde84bbf1c194b859b504b8318664b7e1f584b64ec6d4b0a2c514ae0f3134ac79ca74aadb7634a88900c4a611a364a4a56554a218b4c4a17560a49aa5af349a3ffdf498d6d2f4983ae0a494390ec491b37a448e53eb748c0887048b5812748998c28487f71464870f152486276be485090a7484998fb4828054348193cef4812e10647fcf95947fc664647922e4c47871722471e61b94708c1d8470354b146f8b09846d5dc9846d0ae2e46a4a68d46a25058468fe3ad466a72524652a61b462b290b45e203dd45bb774145b1d4764594921245791c31457659b645689cda4559215a44ef24ee44e1034b44cc404844c99d7b44a35424447f978f4430d8cd43f7ad45435badba4354844a434de7a4433be25742ffd62b427b29a9424e024241e565bb41b98cd941b4a72541b15ab041a8589d419fbb53417a8bc0416d4d0f4158d61e412a1c2940f48f3a4088706240328ffa400141023fd0d6fa3fb064a33fa290e23f9d3ba13f915d033f5b420c3f3fb1ec3f00e26d3ee06aca3ed4c6753eaed7573e8c2ca93e5d71b13e5cd9813e10f0523dec5a233ddf8da53da7cf6c3d9afc3f3d905f5c3d7ebc3b3d6f39e03d69dd8f3d3ce7503d211e2d3d2011543ceee83d3ce9d5863c7c2a083c58e4ec3c0a4dbf3bcc1c303b2c94213b1612213ae760613a8209db3a5868f33a423afa3a1ef52939fbaf9039f396c539e13dcd39c052f3392830923927e0b4390a985f38fcd59138f016db38a497e1389e7662389d254b3890207d38859f50387dd5263837b47c381027c637bae16137ae552c37981791375af86b372f7c0a371e9a0f368fb9273671f6ec366c8d35366944de366315443648283f36233664360c1bfd36012a9535fdeb4635c92c8e35c2ddbf35aee02a3589bc9034b1edb934a0cbf13474322234258a0833ff50e233e0b01733c219d933858eb4336a967e336671db3346777933369b8c3308762f32d3a9a732c6a02d32c0980c32b694cc32adc35932ab26f7329c5e0b3259278332399362321f01c331b6feef317985cc3131b930310e3631310dedf530f01d5a30d3abea30b3e07d308c8acf307a3ae83077c624303123562fbabd752f66a5a42f27029e2f19a22d2ebe3c9f2e7467d42e5a57942e550cf52e545cbc2dddf1ea2dbd24042d38b8222d2df9032d24275f2d15152a2cf9a3ae2ce2dfd72c8d0f182c8bc2892c6127982c5fe5de2c46c8ec2bf7fcb12be1a0da2b7e47e12b6584642b4ae2f82b4329232b17fae92ae280f82ad6a3d72a730f1d2a6d94872a63c2282a3d01fa2a36d9002a1b51b82a0a414129da6b8229a60f59298d63d6297709f8296af7b22969cc13293e0b45291b577a28fd037e28f4055b28eb529528daf1ba28bd971e28ba83b928a69c06289a3c60287eb65f28681b4c2852279e2843f98b2815d94327f62cfc27ef8fbc27cf605f27b5d39b27ae9915277d212c276ee232276a699e2759eff4274264be273a574027389a2427230f8a270867bd2705464527047fa726ccc1c726c31fd026bbbf57268a18ff268165c02632840d25f8952725943cf525781ffc25680126255efc9e253f34b6252ed3b0251a10a82513ff3124ea9a3b247ec04d2477c826246ce752246c7d6e243ab88a2439e87d2416cd1423cec74023ce0909238fcf0f237760a6236e045f232750cc22c9291522afa12a229184ab227720832276c3f6225ff8a421d6c12d21cf7d6721a7518121828ca9217248922151864520789e68204f73d22039e33e1f9916be1f82b86d1f5318421f2fb9c71ef2e54f1ec376161e7a92ea1e64d5511e428d1e1e2fd4661df232501dca940c1da775211da120b51d9af4811d8ab7961d46804c1d343fbe1cd120701cc4f6781caf6ace1c4485971c3e30cc1c34176b1bccda441bb372491ba9347d1b293b1b1b26a6151acddc861abb2c551a9b33f41a642c131a591dd11a4a60241a3876431a2bfcdc1a1ea8961a0d4c8519cf922219c86c5e19af04631929de76191bd03a191a6d9618f788f018f1dd0918ba6d4118b5a1f51856259d184bd3201800401d17d6e30817ce4bc617af0138178f311917855c3e1765ce4d1752d090174e1dc2173ba39d1729c9c7171f4a4a16d2ff6116c74f5e16a32e37167d451816794bfc160de96c15f9c4b0158510bd156792de154511581526ba5314c0faf414a67e7b14818ddd147eac19144dd330144a6a43144017a4140d3a71140485d013e34c5613e1605213dccdb713c5badb13bca5ab13a2d4ab1367fb9913000f1d12d2ac5c127c86ac123a1b0d123737271217a2cb120e3ea4120ad64d11a8e39411600b7511477e6911345f7b10ed11da10e3af3210d8cff610d36bbb10caa6fb10a068c11095e17d107a3bb31064560c10158c1d1002f71c0ffdb2ea0fedc2940fc82ed90fbe13600f9d589d0f9d29c00f9528a00f81955f0f7b3b500f64ba250f4a6f3b0e9c82290e2558b00defd17d0dce17f40dc9572c0d8916640d6858250d5faa8c0d5d83410d5709bd0d54b5790d49a48a0d31a1d00d2b1ce00d17491b0d0d35610d04cad30ccaf7280cb8cb480cb21cf30cb010300c90ebec0c82b6800c4e91270c3ae8b30bfebe4f0bf6b9510bf0cf450be184440b5316400b5047930b4c56420b29b4620b03c6d90b00bd890ae523b70ae433440ad2388c0a948d860a8b3d390a8611d60a525ba90a4ccadb0a285a110a16a5d709eaf9f409d3c7cf095b8e8f09455c4709244fba091b9efc090ea01708f29eb908e90a1208599117085177bc084f6c6007face5f07605382071fe1d406f535be06cf8d3506cc06b706c7a6b306a6c8d60616a08006053f6b05ff52d905f39f1405f02f0405d620ca05d3fbe105a443cb0533736104a30ecc049642460494f5b3047a4d4b0437823c0425357e0419eba203ec929803dc3f230376f35c035c62a503572bef0310bf9f02e9e58002ddf2fd02bb44ac029123b70287b5eb026eeacc026853320249624001d079c101b6b75501b11145019a6d7d016400ca014df0a900f64e4100cf882e00cc3e8300951abf00674ee800244043000a2f48
  | 6 => 0xffffb83cfffec050fffe61fffffcc03efff2c118ffe3b866ffe38405ffe364adffb65f5cffb3e09fffac05d9ff7da90aff5b176cff5132fbff317758ff20f8b3ff0f5befff018e30feea61a3fedadb0efecc015bfeb40f11fe98e988fe8f0acbfe86ea09fe76dd98fe6644b2fe47b43afe1617e6fe0323bafdf0542ffdd2d8ccfdc3aa96fdbec6b6fd9a4685fd8d9fdbfd8a7981fd808419fd7ff47bfd763e5afd427a79fd3e2c1cfd3a0c6ffd149a60fd129e30fd003eb3fce71d2dfce5bd18fcd10d60fcc75971fcbc63a5fcbc2b67fc8b777ffc7e0069fc76f342fc764d72fc5fc9dcfc584338fc541773fc4d2073fc47f857fc2e5105fc29765ffc204e67fc1ef5c0fc1b65befc14bb5ffc0715fefbffda98fbf8bb86fbef92fcfbee1888fbea8247fbd3fc0cfbcd4a5cfbb41277fbb113a0fbaf0670fb8d5fdcfb8b68a0fb6fbe6ffb43dbcafb3288cefb2fc84afb192057fb0faec8faf42dbdfaf2c161fae9c74bfae14f32fabf2812faad844efaacc186fa2a071efa27db31fa1e48c5fa0dadcdfa02a818f9ae0a42f9a6c7b7f990e728f987a9bcf985a8eaf96acba6f9620d43f95181dcf94bc8e5f941d06ef93b1295f926ee51f92189e8f91580a3f911ccd8f90c10a3f9030255f8e606c7f8dcaf0df8d6b833f8c12d76f8c02663f8af7251f8aab6bff893b5f9f87f9d44f86205a5f84e88baf83cadf4f83c02aef839e2ecf83712fbf834f0b4f831a18ff82ee59bf82b562cf825ce7cf8210633f80cc12ff80b3320f7ff811df7f1d849f7f10389f7e0be1df7d71d70f7d4a5def7d3f444f7cc6453f7bfaa7ef7bb17b2f7a8d3faf7a669a0f793e4fcf7931505f77ebe6bf767095bf7397e63f736a4aff714fb08f713bc59f6efc484f6ea1350f6be9789f6bccd4ef6b64030f6abf3dff6a18c1ff6786f8ff677534cf66b6185f648903ff6331ac8f62297fef622939bf61f9165f6145dd1f5fe4d3df5eb4324f5d9c2dcf5d74612f5c9defcf5a680e8f59f91d3f58cbaa7f5725c51f5712c21f56ea303f56a060ef56189e9f55923f1f556bca2f54e2721f53d9855f527aafef5146e6ef4ed8c9af4e5d69ef4e37ae1f4e0a220f4c2af18f4c0a852f4b7dffaf49c4c7ef498b197f45580f9f43970e0f43561e7f42643fcf4195c4bf40d0122f40573dff4034395f3f7232ef3f381d8f3e4d37bf3d9eea0f3c04529f3b89e66f3b82321f3aebe79f3ad2427f3952a63f3921954f3910d8ef38067e7f37822d6f36bcbe8f35b026af30d0065f30c4efbf304a213f2edfbedf2e399dbf2e18e48f2dbb631f2cd2678f2cc1768f2b8d3a6f2a5f714f287c7caf281cd38f28002d0f27e55def2628530f22cd9cef22ab858f226c4cdf21f5ca9f20b92e7f20810eef206329ef205ead6f1fc55edf1f143d6f1ed041bf1e96669f1d41113f1cba637f1b25f1df18a4b48f1885dfbf16d5d52f15f8861f15ee2a2f1534cfbf14dfe80f1412014f140b58ff139171bf134ce4af11eecedf108af7ff0df01edf0d69967f0ca34c0f0bc3661f09a09a8f0974e0bf0834c61f0616745f05f32a8f05991c0f0598d5df049c186f044cb41f0325e08f0187393f0180edbf017b288f0106b95f00e3114f00c2b2ff00aa87ceff7cb79eff6716eeff53439efee502fefe5ee2eefbe0cc6efbdc44fef94a375ef85d38cef80714eef7ddc48ef72723aef6ee077ef62e73eef5cfbb8ef5b1a7bef5a6d72ef254256ef152ae7ef11f519ef1179dbef0f6447ef0d024cef02ac1beeff38e5eeff127deef5da5beec5f111eeb05404eeab03c8eea06d43ee90f758ee80f77fee74b226ee6a3a46ee6287aeee5cedbdee551f77ee4c5752ee4b0e77ee40c768ee30c649ee21539bee063a96edf3b501edeb12c1eddf683cedda4d06edc66503edbe4e4aeda995f4eda247baed95d6fded781ee7ed61473ded57854aed4eef31ed380c12ed2eb011ed0ebf28ece0f06cecdfb9f4ecca5f3eecc74096ecbed799ecb504f0eca889ceec764b6fec72cb57ec6f75e0ec63d60dec5a68c4ec48b216ec26f21eec09ed95ec045cfdec02cbfeebfbb5caebf83e17ebeaf9cfebe95a5eebcdd953ebc07da4ebbc5b98ebb95ec3ebab2c0beba2f68feb9f5567eb92b328eb825506eb81cf62eb629ef9eb4f13c1eb427b48eb3b2f3eeb38a437eb357193eb22e0f2eb20042feb1a13adeb163aaeeb0ffd79eafe4804eaf990beeaf6129deae23771eadac5fdeac95357eaa6c635ea6a4160ea678901ea60cc1dea5f8804ea50fae3ea3b1d22ea3109e2ea11af54ea087fe6ea01be78e9f793ebe9f52683e9f29ba5e9d49d54e9cef3b2e9b3fe09e9a419cfe9959798e98855c7e979b1cfe966f4b2e95ff83be94bb67be93c5123e929e797e9138e82e8fc44cfe8e00c59e8d5e24ce8cca8dfe8c5cb5ee89d229ae89b8897e8987afbe8929357e889b20fe88054dbe86d2cd7e851adafe841f25ce82fce73e8214888e817295de807b87de7f7cf4ee7ee9d33e7da62abe7d2ddf2e7d1547ae7d0243ae7aaebbfe79211b2e77a58a2e76d33d4e74aef53e74981c8e743e0f1e7352c37e726034fe71539a3e70d0eafe70b8b8de6f0afc4e6b822bee6b0fbe4e6a7cf4fe68c8c92e66b002ae666663de66563b0e65c8d28e65591bde64f47b0e646b433e646803ee63ea2eae6395692e6388182e6251297e60730bee5eb009ce5bbf151e5b741a8e5b6d571e5932ceee586b1cce5828ef4e5813673e57c6d32e57c13a2e578e849e56e151ce568111be566cd43e5514635e54c3671e544480de5287d73e5020f42e4f3b76ae4ed371ae4d91bdde4cc0f7ae4ca6335e4b54c67e4ad495fe49b5fabe4902364e48f9eafe48049abe468dcc4e453a1b7e44f5abee43be441e4291848e402abf5e3ff4b70e3f9f515e3f55322e3e121c5e3e00f28e3cc9333e3c3fc3ee3b4b4d9e3a0bec5e395e746e393d3f6e3880d51e37c845de378d7f0e3745ee8e36b104de3589478e33ec0c6e339c510e30cf3dce2fb81f2e2f9949fe2f50646e2e754fce2e1c43fe2c411afe2a311e5e2921fe0e2901f52e2897537e28114cde27a94e6e269a7c6e2645ce9e256777be24aecd8e246620ce244d17de22f7fe6e2233516e20a1617e2048d71e1eeb048e1de1107e1bf8e58e18dd1e0e188ecdce186ae41e183c4a1e17a4a0ce1617b06e15e3663e1566583e13c9f9be13c7a17e130e168e12fc0aee117e578e0f9ad27e0e24267e0cc4d79e0c66728e0c440dde0a16af9e09fbfeae089e96ee0759f2ee074a920e05f1e35e05dd2fde0592083e042b3b2e034c611e02a06f2e02826fbdff95070dff18c1ddfec8238dfe253b5dfdbff6edfd56c36dfd428ebdfb274f6df9e2193df958d0bdf8aef81df7e5ee3df609d9adf48b6fbdf407878df2f852adf2e7deadf2b52c8df2aaa04df22ceb8df10cbe1df047ea1def7e36edef32793deeb739dded8f7b0decf859cdec5399edebdd323deb913d2deb32c29de89d5f1de85f355de7cc4cbde684f03de604d63de5e2cbede10d782de0fa044de0c3b6bde0559bddddc196bddc57a92ddaaed73dd9bb96cdd91ea06dd91cf94dd8fadfcdd67c858dd63085fdd4bab7edd42d53add29b157dd1a5d87dd05cfc8dcf24970dcd9eb2ddcd1d2e2dcd0b5f5dca4f015dca24f82dca053cddc84d9badc825584dc81cfbddc769ef1dc5ed633dc5a2bdddc4d2cebdc3bec6bdc37958edc351575dc2a7cbbdc218d14dc0a2eb4dc0769b4dc01f218dbfd1b1ddbec3750dbe85978dbe474e2dbd6f3a8dbd26609dbbf9a0edbbb4da0dba88b34dba66d2ddba1bc34db98c33adb8d7c20db89640adb6d3374db4b2a77db33c942db2f0590db1e1c9fdb1c4a79db02e359dafba4ebdaf9e428dae306b7dadbd0a6dad0514cdac1577cdab5ec84daaf20ebdaad153cdaa64dc9da978ad3da8cd5ceda86291cda77408cda72310bda6b66a0da5b46f3da342b09da02fbceda0155bbd9fbb553d9ed676dd9e4b7d2d9ad7220d988fa4fd9671b03d905da7cd8fd9bcfd8ef8256d8d05342d89cb90fd87ee9c2d87a63ead87589d3d87121d5d8682c3ad8507e21d84659e0d8322d50d8249e4cd8188b73d8126ddfd7f756e2d7f6f238d7be396cd7ba96d9d7adf2d9d7a6e262d76e4457d76be25bd76af66ed727537fd710e008d70e8fd8d6e7819dd6bf2120d6a43b07d69de70bd6939bd5d68ea9a4d6889dccd675fa56d669603fd639cbc0d6333b4dd627aff4d613ba82d60ded88d6022909d5ff4fb4d5f5f37cd5dde185d5d5681bd5d341f8d5cbb4dbd5b063c6d5adb7ffd57f5528d57a9b9ed577ae02d574035ed56652aad55ae406d5509c74d5456895d540d85ed52394b4d519afe2d50e4164d50be0ecd4fe4023d4d8e6d5d4d3a0abd4b04a5cd4a93f16d4970909d480cac3d476287ed46c0a90d461657bd45a42dbd457813ad451a859d44d4294d44ba56bd44a7551d4431f30d4415669d432cc5fd43231cad42f89e8d42ecd67d42ca272d42be070d4247393d40eccadd400cdf5d3f9abb8d3ef60ced3e772a4d3d74e81d3d71884d3cff404d3cd61d3d3cb217fd3b3c4d0d395e29cd37bfff6d36b25bed367c2d0d361e4c4d3592495d357cdedd3416c40d326fb30d308e013d2e7d6ffd2cf01f0d2cb8997d2b59ce7d28142e4d26eb14bd25f33bdd23eda81d2388299d231510cd22bd67cd21b9cd7d214a2a9d2104edcd20bea43d2098c82d20714b9d1eef33ed1e449ead1dd989bd1cca6b8d1b03e82d1a7f2eed1a72854d19d4a86d1945130d191bb38d17d4eebd17ce989d16c813dd15edfdad156caecd14fb40dd1410945d138202ed1228d4ad116b956d103e14cd0f3769cd0e82986d0e08cfed0c5e4d8d0b6c027d0b478bad0ac1c3cd09e3037d09a141dd098f9b8d08b1284d0851457d0671c30d064300fd0635b1ad0453f71d0400407d02682a3d0122cc5d010def1d002dd0ecfffe7aecff02b85cfc4d4b3cfc37c3dcfbfba64cfb8a884cfa9d5c9cf76dc43cf70a062cf681357cf62c6cacf629465cf5dd176cf464c29cf464b83cf4589d6cf3d4a12cf2a7e92cf23fc6ecf0c97daceeac083cee6b6fcceda24b6cea9ac67cea6cd04ce9acdf6ce73a898ce695992ce5030e4ce421a4cce408425ce31aa3ace2df0c0ce26b55ace1f3e07ce0bcf2ccdd5b627cdd46425cdb396c3cda416c7cd948a95cd7fd03ecd6d1916cd66604ecd653fefcd61d81fcd59c252cd5236f9cd3ffb19cd2e4afdcd2247a2cd203ea2cd1eeb52cd10855cccd5b6d0ccd481b7ccd199a4ccc3feedccbfd586ccb64360ccb39d7ecc9e7f4dcc9c33f3cc7fe367cc6c3481cc660f91cc60395ccc5f4711cc5cea37cc56f6f1cc563d95cc448528cc367bc8cc1d20f1cc026618cbe4fb00cbd83800cbd1b248cbbe935acbaa0713cb9eb29ecb9b0312cb93e38bcb925203cb8a01a2cb81da0ccb6cdadecb632b42cb61ed57cb603433cb4ff67bcb4dc4dccb381f17cb2d354dcb2b551dcb05aa61caf3da3ccac90461cab470decaa9d1a7caa9a024ca9ff23bca997b48ca92311eca865b79ca7c5819ca73095eca5d7077ca51671eca303ed6ca2aa301ca2995e5ca258ad0ca150806ca050b84c9d8b076c9c9bf79c9c7034ec9c4f0c3c9baeeb5c9b7a4bcc9b2ba07c9a5fc1dc9a1483dc98970dac985c732c9795cecc96aee90c968e0fdc9465c1cc93e5f8bc92dac0bc92c3d8bc9227c4ac920771dc9172ecac909cec1c8cfa9aac8bfa2d6c8b6ecd2c8b5c055c8b55a19c8a7998dc8a617bdc8a07838c883c522c8760bf9c864b988c8609ac1c84fe3bdc83f701dc81ab93dc812fa59c8101c23c8053748c7f47f1bc7eb8dd1c7d1290ac7b72c95c7b6f48fc7a7a554c7a55e86c78857b2c77f92f5c76c11d0c7667edfc7612abec755c27dc74f2e53c7437a5fc738f689c72feabbc6fd1319c6f8c915c6e67b61c6d19bc2c6d13fbcc6cb7c61c6c6b2fcc6afe732c6ab4b78c6aa8508c6a620cec6a3e265c69c4142c699df37c688393ac66c409bc667d842c65bc690c65bb6f2c636db8fc6336edcc5f8a2a6c5f3673dc5ef523ac5ebfe0ac5e76bfec5dda7c5c5aebf87c58945cdc5867dadc5817185c5731f53c5476873c5310ec2c52d9c14c525e567c4ee58b1c4cfd419c4cd93d8c4cabf85c4bb51b5c480f0bfc448ec3cc442bbbcc43ccd33c43773d7c435f124c42b3e6dc42ab33bc4231421c41e541cc413c447c41136d6c40bcc89c403745dc4027db7c3fbf288c3fb49bfc3f73124c3db4803c3d9ac8dc3cc7521c3c9a141c3c554bbc3b5ba93c3b54492c3ad21d3c3abb9f6c3a924f0c3a0318ac39a291fc3866323c374b976c366c123c34d1b0cc3384af4c32d98c3c321b871c320f59dc31b5465c3177fe0c310f621c307e9cec2e013aec2db9cacc2bc4000c2bba9d7c2a5b57dc296125cc280681fc260e451c25a778cc256f292c25449cec243bb55c23bd599c231ad13c231833ec21e2053c215fb30c2020e8ac1f7c970c1f5feb3c1e8a705c1e26b2dc1c4efc6c1c21f5cc1bf40e2c1be627cc1b9651ac1b60786c15f441fc150d75ec14a7b7ac126d9a8c1175edcc113d245c1128fb4c10886d5c0f5a7e6c0f2893ec0cd5bf0c0c21877c0b8938dc0b8257ac08f5a56c08f0a92c07d62bdc06efdaac06d9101c067002ec05e26b3c057312cc00f601bc0028be9c00008debfdee45fbfd5999dbfca0ef3bfc8ce5ebfa8059bbfa72222bfa5cd12bf885eedbf5062d2bf4a86a3bf455c55bf43c821bf340caebf2d4075bf2cc06fbf2161c4bf02aec1befda18ebee9b3f5bec5c769beb81c2dbeaad64ebe99cb0abe84517cbe7c438bbe5dd70cbe2c8ddcbe1cc74abe19a6afbe145a2fbe1430e0bde1fb57bdc0e040bda7ef71bd8fc7c2bd6d6f80bd56de0bbd4fe650bd4e115dbd42c49cbd297d58bd25b7eebd1b291ebd19f6cfbd1949f1bd0d013cbd0a4d9fbd03b785bd012af4bce7e72dbcd1253bbcc6d13fbcbbb063bcb4fab7bc95d052bc8db7c2bc817212bc7101b1bc555e5bbc469b12bc440aa2bc14dff2bbf2aa4ebbeb2c5ebbe7d3abbbe56d2cbbd7e1a8bbc7659ebbbe9a9bbb838674bb64c647bb4b765ebb3f811bbb2f0c11bb271d9abb0caac0bb035cd4bafd4361bafbf462bafb0cffbae9f4d9bab54a96baa2abcfbaa26b69ba89f84cba7d042cba69ec1eba63ca2aba6293b1ba425a92ba3e7bc7ba38f046ba2c43d5ba1ddb03ba1c7141ba182eb3ba164944ba07ef45b9e28a50b9da1631b9ce967bb9c4bc5bb9b25648b9a7b5dab9a75c4ab98ef55ab98615e6b97f188eb96f90b5b962a093b946f65bb92a131cb91abe04b9083cdab9046485b9038d27b8f83da9b8e50b9eb8d89207b8d82382b8cbd527b8c28aa0b8bdda3bb8aa7f09b8883368b863c356b859efe3b81647a5b813c0cdb80b57d0b8097c00b802dcf1b7ff1c02b7cd306eb7924d9cb783dd20b77db82fb7665a94b7660673b74f4c35b7409e0fb7129da4b7109375b70d6409b704ce56b6e9378eb6e889bbb6e0ab53b6dd7b07b6ceea43b6c75ce8b6c1105db6b39baeb699a4dab68e2e9fb6763580b66e29afb64fca7ab63fe090b61f3e32b6162b7db60a855ab5f3c51db5f35a20b5f19daab5ead700b5c33e3cb58fbb5eb58ed591b587833cb57ee2d8b573406eb57284b8b56973c6b5491cacb5409718b53bdd0fb533da27b50c5970b5072c4cb4f72c2eb4ea0a7eb4d9815ab4cb665fb4c92700b4c780edb4bcaeabb4b3e0d7b4a1b985b4a04f68b4997cd4b489c0b9b485c83eb46c3e2db46813ebb46166b9b4600eb9b45ae665b4528e87b44814a3b446ae68b4361267b432e4fab4306efdb4249918b41f31ffb41ae855b4183855b3f32c77b3f17e87b3dce0beb3d54160b3be4081b3ba16e8b3b32f39b37b41eeb3750b83b373d923b364f451b3632e3cb35aafadb3569b70b3562728b343b671b34295bab330e1b5b32fc749b32f69adb32ca4c7b324f442b316bc45b313cc6bb304eb52b2face44b2e46527b2ddb099b2d609d6b2cbe6dfb2b13bfdb2a3fcf0b28c3eaeb28b8e8ab28b4e2fb2808e7db27a0073b277dd83b27493afb26b7300b26b07dab24582d8b23a17afb1fe77bfb1fbf63fb1f0aee0b1d6361bb1ced45ab1cd5175b1bb11a3b19e3e9eb1932e0eb1705f89b160ddd7b15b7095b1435d3ab11389abb1064be1b0efb6fbb0eb991ab0d3ceb8b094bf8ab08c843bb088b160b084e3d1b07beb3fb0688e85b061d111b05ef258b04aed24b0464a51b035775cb02d3ac0b00ce6cfb0079c68b0023c50affeee7caffbf89faff14c7fafec40faafc5df1dafc534e3afb8c4c8afb4e0aaafb22e55afae8927af7cb8c8af7b158aaf5f11eaaf51ce44af2e69f5af2867e6af2103abaee83d75aece8d65aece2d43aec4defaaebe066dae9d79b3ae936c74ae92feddae8f6d2cae79f002ae660d56ae589b49ae4aabecae3b8d2aae386045ae2e4476ae26fdfbae25e792ae2358ffae0aa466adfe07e9adf2f587add7bb8cad8dd36ead8a2f8fad779250ad7785dbad5166b2ad446de4ad441dfbad3ea51cad39aec5ad339f1ead2fd017ad294555ad222d40ad21a955ad1849d2ad13a151acfd77b5acd10622acbf5ffeacbb5672acb51e70acad4e92aca95ae7aca78b21ac9c6a7dac9417ddac8e06b6ac74dc13ac650133ac50204bac449001ac3ada47ac38e579ac339bd7ac224d0fac214771abf41577abe8b87cabdce488abd355ffabd1aa70abc7ce30abb08137abaeaf2aab972b03ab6c2628ab6b84a2ab511992ab471837ab3d9bf8ab327e5fab20c173ab16df06ab13dbecab12ca45aafe2965aaface12aaf779a0aaf470feaae9117baade571caac08e30aaba9546aaa142feaa998b11aa929629aa8b15ceaa7f1b21aa7b0143aa6abf68aa6a0282aa6301b9aa52f89caa4f6d21aa3f8a4caa39e7d8aa393630aa32e0b4aa27741eaa00c293a9ff772ba9e881f6a9bcf5faa99b3f6ea9943a61a9930e77a9862caea983b797a978ce5da970b13da96f7bd5a96f7155a96ece9ba952f0f1a9442996a91c71e0a901c5f1a8fec8d4a8e19b58a8d3d7d5a8cef352a8a3b72da8955bcda88cae23a886fad4a878e12fa8645774a85a160fa84e259ca84ceeffa82dc472a824e8fea8248247a81b9dd3a8174fa6a7fa78a7a7f760aca7f2ac4aa7dca7e7a7d85ef6a7d61e23a7d23b9fa7cacbd2a7bebd0ca7a77179a7a745e1a7939435a7930b78a7905104a78d2d6ca7846d3da77dc6d3a7791c4ba76cb4e8a769a684a761e4e4a7548a6ea753e440a74bd4dfa74b88e9a7444688a7327060a72a833da7267b46a724564ca6fd580ba6faf380a6f6e1e5a6f39a3fa6f2e156a6de4804a6dad946a6cfd7c4a6c54467a6c449eaa6c13a4ea6aca4fea68db633a66b86c4a66468e6a662d644a63a7b86a62a6921a61b8d92a60bc4c7a60785a4a6010ba0a5eb5486a5e9bfd5a5e08404a5df7b94a5dcc9c0a5dbcdc6a5d731f3a5d270fca5ce9086a5cdc43ea5c72156a5c18c60a5bd2403a5b0c941a5ade7f4a584b130a57d31bda5713911a5675237a563d3f8a56368d6a55f0313a54dd5f2a53d1eeea53aec36a53713d5a53361bba5284931a4bb7607a49f6ae0a48c7f84a489484da48641c1a477845fa474a76da44a0c74a43c2799a433d662a420e664a41ed6eda40fbb57a409603aa4090649a3e88fe4a3dc2853a3d4a4bfa3a343a8a39e6ac1a3977b90a3935bffa38e6842a3889d5fa38435f1a383fbf2a37f1433a375a0b7a357cd92a34bc210a33a0182a3312c9ca330b4e3a32b7839a313c4e8a311ffa4a3059b4fa30420c6a2f59269a2ea8299a2d4f50fa2cd7554a2ca9908a2c97692a2c547faa2b0a3c2a2b06466a2aab03ea2a55a26a299328da2966612a28b0ad1a288a32ea26090c0a24bbd82a231859ea22cdcd6a22b0c6aa1ffaccda1f16656a1ef2bcba1ed8a95a1c33680a1ba31bba1af2ef5a19d44cba17d6f43a15a430da149d0ada131a99da12e8a9ea12d926ea12bb993a125d253a1048c19a100ff78a0eea9e1a0e30759a0d82f11a0ac35cca0a11648a09d5811a09a92b4a04c20bba042af2ca01348da9ffd7d3b9ffc89bb9ff79ef49fe9c6979fb0e1239f90eab79f85de049f79c2fb9f6367bf9f54e9799f4fc7119f4f690f9f4034e49f324ef39f21b57a9f1fcc179f18ac339efe9b119ef3d8159eddcb559ed4a6f29ebaf2fc9eb8f4629eb0cd629e9f8f5a9e88b91f9e78b3b29e6eebb29e6d00f09e5dc6189e586f9c9e5619b59e55eba99e4c8e559e4bfadc9e3ca6779e3b65829e3207e69e31e8459e26b40e9e2661299e0edaf49dee7d239de720cf9ddad46e9dcec58d9dcbe2879dbf57239db52e019db4b9829da2732a9d9a89539d93b8459d890c869d88dbd89d7f8ef89d737e589d6ce3509d5585189d526ea69d40fe339d3674ee9d345ba39d1ecdb39d03474f9cfd7d589cfbc53d9cfb38af9cf2a8749ce8a3729ccd0e469cc237ab9cbb3f349ca1102a9c64ded69c5db7de9c57867e9c51abcf9c50628b9c4a3d889c44f5fa9c3c5e9c9c33a4419c2906629c1f050b9c1218f49c0d0d3e9bff27a49bea0f3d9bd1948e9bce55b99bc755c49bb8b4709bb3567a9bae79669ba7c6e39ba6d8a29b94eda19b8154409b7474089b6d36de9b6a4bd59b6735659b59575b9b5547bd9b49fccf9b37457e9b3451a79b30cdf29b17f7539b13c1ef9b05a73e9b016c119afe513a9afd36939af6bc259ae7caf19ae56cc69ae4eb9e9ad32a339ac797af9abfc5a19abfbb0b9abdec699ab381e29ab202829a8f5fe79a6941c89a675dbf9a482f549a33e46a9a2f162e9a1f77c79a0a538299fdc11799efa85799ecd2cc99e12a8d99c93fee99b9652199b5f78e99a79fd799a675ba99a3b55599a21e619989798d9981dc369971f2bd995c576a995baa8299553d50994f16a1994d8713994a88d099482c3f99458ee99934086d9926769d991856d598d236bb98cbb0f098c86d4c98c6ddb998bbea2198ab675798a4fd3398896531988861129884499298809e70987d0368987703419874de05985fb751985621c5982cf8ca9810c4249804f53597ff43ca97fdbf9f97fb7d9b97fad86897f3a7c597e8a03d97dacf9097d3f08697bac82e97973a3c979633a497868a8d97836b8d9779f9fe9771087e9767cd02976195a99752fec5975112df973c81da973b3f809731a3bd972ae1b2972a516e9703ebe896eeec6096eebe4296e4d31b96d96efe96d4d75296cb6b2096b974aa96b77c3b96a6f9719696e9eb969288c5968939e796841b459673403e9671b84296671e4196602cf2965ccbe69658ff9f96402514963d6ea89629796695ee66ab95ea898a95dd86fe95daaee195b0ffff95b0200b959d41369584b078957c200695692e3695692114954ce86b953e5bcc953951b5952c58149524ec1295216761950885c494dd7e1894d3db3594be7be394a42e22949fd35d949dc64094902d8d948f01f7948e1adf948c326c9486cd03948271e894654b1794565efc9451d135943cd5f2942f423f942dd491940f727e94093f929400e24593f3183c93e1ff9893debe6f93d9691f93ad5819938fb946937cfcb39375cf4b9370c1589361c920935e35e99334ad7f93247016931a9d0d9318372c931268a0930c586192f4587292e6449d92e4e61992e364d592de792592dc00a292d9ebff92d3a73892d36d1d92b642c392b3fc2392ad0deb92a3b72092a1234f928a9411928a85ae9274b5c6924e4637921cb5bc9217fc989215776791f705dd91f4707c91ddf50791d2e23791caf98891a71f46919c679a9182ac2c915bc44b913ae64091135fad9104d9479101796990f0aff390d728d190ce9d0e90c5ea4d90a8c09390a73dcc90960af6908e975e90854caf90839c6090773191906bccda906371b9906163b6905c294a90551ea59039fc8b90036f1b8ff2ae468fdcc8fc8fa5a0198f8762838f77ae0a8f6cbc678f54dbaa8f12afa58ef213008ee0933e8ed9789b8ec026368ebabfc78eb050f08ea89f058ea84cd48e96b3688e8b92288e6d75d48e3d43138e3401408e1584048e1114d58e04391f8e030fa88df937178df589b28decb6238de506e88de38c908dc9d3978db8107f8daa61368da7b4af8d9f4b8f8d7cf7128d723f038d707fbd8d58cfce8d5882f08d556b9b8d5203918d4ce91d8d4606ac8d428c968d3385828d2ee2918d2428168d0d1ddc8cfdeb278cf47aa28ccf7ac78cc3feb38ca5a1c48c868d1e8c8095e68c607c4a8c53519a8c3f09758c33688c8c1412098bf8e5018bdedd468bdbf56a8bcb544f8bcb2dbe8bb957ea8baae3668b9beea58b93f94f8b8795e48b351e7b8b2ede798b2996ea8b20b2ba8af8fa9b8aefc8778aecad358ae571cf8ae473328ae0371e8ac85aad8ac52b4d8ac4ed828abb870e8ab0b0338aa602578aa07a928a7b13228a66999a8a5b7dd78a5260f48a49b3728a3ab78d8a2c82ba8a26c8028a22d8178a1f0dc58a018c2889d7c5e689cb72df89c8a18889c1d080899c3f0a8996dac089946efd898e1155897c1b5b897becc68973de8c8930052b892cf57989263555891b250c8913ce7c8908484c890455c988fff0d188fd391188f46fa888e24c8f88cf4f9788cb563388c57c8288b5096188992376889786d588935c93887e495f887b55c78878655188735d4b88288e4a8820a9cc881e9ed9881ab2468813a5d08808296687fc3c8687f798f187de77e187dc474787da1f3987d1bfc387ca15ca87c9fd5587c7f67887ac86f0878cf04787816fd08774fb1f876bbba88769a0ac8752026587503cea87283a3d86f25a4e86e31b5186dea50986cae1b186c0dbd486b3d25586a5491b8699d8348690717a867dfe92867225248620d225861bbc56861973ec860a2f448609686085f5789585eba9a185d933ed85a4e8a6858afbfe8573dc0e8566b7508558e2d6851affa384ff176084e73ffd84e024f684721727846a05d9844eeb20844df473844d3af284460533843a6f70842e7f4d8421d8c3841789a2840b9c9b83f6beb083f3f9dc83e633f083e1d98483bc3f0f83a65e328395e2a6838a59e183839d4583768999834cb08d8342495f831e4fab83111b0c83106e7083071b2782f9dd6682e675aa82d5977082cbc8f382c33d7982c2ae6082bf2fce82b9d0e582b9a6cf82acd6b482a742d082874bbe827c7c6882400830823aa48a821c3908821bd320820ceb91820835c08203668b81e54b5581de7a6281daebfd81c7a93681be7d4181bc49b281a8a4a481a2daf881a19329819d8210819ba71e8192c8a9818e9a93817f313981721f9a816fb68c816f66a38169509d8167f38381402eb781322c908118f8ad811271fa8112239080f7183d80f0dc7580d4a38f80c5482880b1b63080a9074280a72b1180a3cabc80a024bb807ee66f807046958064404b805048fc8042b992803da9d88039e9a8802ccbd7802b0859801401248013b7797ff457e07fdcb4df7fcc0c6c7fc8125a7fc1c4a27fbe49ce7fa4d3e17fa0b9ce7f9c4e7a7f9bbdd87f97d4d57f906a777f7c623a7f71a1e27f60e6d87f5df4aa7f5542677f42e3f97f4151f77f40637c7f3f24947f2b1edb7f22c2487efbf25a7ef83caf7ef03fb37eeb7cbf7ee5ddee7ee5804d7edca13b7ed970c07ebd32dd7eb7f7c27eaee4757e9dd23a7e9608107e8e750f7e7de8007e6c4f3f7e4d53ba7e495cc87e3327137e26f6867e221ad47e1d74367e08ef287df7eeec7dd0ca637dd031b87dc688167dc557617da5ae187da24f2a7d9b2c9e7d6f723e7d6bbe437d5bec427d4560f97d4080b27d3d31d57d33860c7d327a797d2fb0007d26b0f57d1d2afd7d13bced7d12a7207d106cc47d06a9c57d0267d67d0224567ce390047cc822467cc369c27cb6e7d67ca91f097ca78e527ca59e797ca4ffe57ca0ff747c9734b27c8fa01c7c80ab447c5bd88c7c25ef697c2467a77c07f08f7c0737f37c00b7ea7bf4effe7bf2938e7bef29207bdb10a97bd164087bc658cb7bc0776b7bab42287b9e94c67b8f61887b8d93557b8997d57b853a7f7b7fd3167b5db9087b502c207b347a9f7b2e12957b28a0b37b13f8ee7b0621ee7af08d0f7ae011587ac190817ab2558c7aa3492a7aa1fca27a8fb03e7a62abbd7a2c9bfa7a25d1cc7a2175b17a19e1027a07d7707a03b4ef79f9f93279c4c64379a87a6579981741798d1bf5798a4bbb798a17d2797d7d31796cde3a796634de795591067953cd457952da6a794e2e09794436637940457079334480791ba1b5791af34079133ee07906c11e78fa556278ee853c78ec8c5b78e5bef678d0635a78c777ea78c6901f78b490f578a24267789ff015789c07ac788e02f578892b12787f05fb787d571e7841ae3278338e2d78150b23780770fb77f6858577cfba4577b3e607779b6ca4778bec10777f73b57756c0e17747719e773f0d907735c1ee772ba2b2772620df77246a2a7720db117719d204770e9b0f7700436d76ee540f76ebded476c6462576b9658976978c3d768900d87685f27976806fe27679a0cd7677062a7675f71d762b1be77623db7a761caefe761400a3760e70a7760c885f76086e9775fb1c0375eab6f575e57a6375e15f6175c69ca275c4094b75baf32c75ac372275a503a07599b31d758ee28c7580b79f75801c2c7576509e757146477569235575644ad6755cf245755aa65c7558fe1175511afb7522d4dc751c15d17519f2897508465775033aff74f46fb974f055a674d66f8974cc5ef074c8c52d74c5721574964fa57480b67874708b5f7464be6c74625c6574462bda7422e79c7418c7e373fdba0b73d9cd3f73d11b1373c4194173b91e3a73a9f07b7381629f73803221737b0fb9737a5da373753460737262e173700c7c736b0301736342337359d4d973592ada7351afcd7350ea7a73483ffb7334f1f5730de3b072f3c61872ee9eb772e163b972cad80272b928c572a9937572a928b772a542027291028d728d88337272fb7d725dc07e723a239c71ea2e1e71e9a05e71dfab5f71dc401471d5cca971d116cb71c6dc7371c1cdc671b38f3871b28b2371a5e8c9718c2260717762ad717298bd71619f407161630c715797b6714dd38971499e987143d885713e0dbd7138ce357109e2b6710975ca70fdaba670d0b2ff70ca783270ba332f709b373b70842e247082cf2670827919707cf4777075e6f87075228270610557704e3f7a70485a38703d619c701d45557018d02a701557e56ffba5df6ffb4ac96febfa9a6fe4edab6fd7dffe6fd2214a6fc9eb496fc7afb96fc404966fc08bb56fac9ce86f9fbcb06f9ce89a6f90c24f6f832a9c6f7630c26f7490c46f6c894a6f433ffb6f394d336f34ed466f22368f6f1acfbe6f05decb6ef324a46ee344916ed352526ebe49e56ebaa88f6e9f37296e9aa4826e8f16b06e8a147e6e83db4a6e6e1ce86e5c2c756e5a5ed66e34488d6e1311c36dfd3ab26de26ea76ddf125c6dd694356dd1a54c6dc517c76dad55466da00a2e6d90fd286d70d7916d6902906d5040736d4012ab6d260c966d1cb2916d19fa216d089d3a6cfe895b6ce8db366cde27ca6cd045db6cc8d0996cbdf4c46cb974c86cb4add96c93e2236c9394d16c86408b6c7c3fbd6c77813d6c75fa676c655a296c50a37a6c37b5736c3389256c2a17966c284c086c2621106c1c11b76c10c8116bf40f0a6be289366bd2264f6bc282e46bbdb9f76bb055096bac7b8e6ba19faf6b9f53ec6b9c51266b5c36286b59484b6b5012206b4382726b3e7d996b34719c6b3243926b27059f6afb7d836af685596aed00eb6ae2c4e36ad5eb1f6ad242196acfc31e6ab341d76aa710656a9beb696a8793656a7d6c516a68b7506a579b776a2f1b3f6a25a9b06a180afd6a11ba4d6a0a28a56a08cfa669f0e96469f06c2b69d2ec6769c931a269b504e269b4acb069aa464f69a85b8d69a801f9698355ed697486a969658ae46960c9ef6959e87f6950469a6944301a6933a106692f34a16914f94a68f1ace668c7d41468c100be68b96387689093bf688e6775688be10068872aa4685927066847834168429cec681a07306811df9a67f9f74267f26f5867ec5d4867e7b05167e4173867cf86ff67cd002767c9d71f67b9e6a267aeb14f67840edb677fd5d56770ccdf676ff94e67693da06752ce01674fddd4672e88226724df52671b3681670771a76705dcab670534a7670432276701537566f7c95e66f0694c66d14f5466d12d9566c81d7766bc4f0266b8dcbc66b5dcb966a7237566a2453866a053b4669f39736692247066831d9b666ba53a66643b2b665992f466330a5a6611fb78660a6ca06606f82f65f3a53465ecae2365d432db65c04e7a65bbb23865b0edad65a4df37659bf4416585993a657cb05465540557654ccefd653fa46d652cc2116518d28465185dc264f8030564e8f24864e5161364d9bd5964d78e2d64d2867464d07d5164aed51a64a5833864a2b58f649a4c926496ac8a645f97326457813f644be9e16444711d6421711e641d43f9640e9d8b6407de4c63ddaa6f63cd447a63bd4de563b47e7a63a2309863833f0b6381dbda6380e5cd637dea3a633cba79633378ac632d94a06329f84863232564631bcf4c631033c662fc668262f177cd62e6086f62d8830662d3d0cc62d20a9e62c2e25562c1d89662acadb8629e054b629ca4736290c7a26283acae6280926c627dd9556257dee8624c4a55623b470b62182d97620c926761f0213761eb209661eaba5d61d8f92d61ca943761bbff5c61b85bb061a83fba61a724e1619dc2b2618e6ad161841876617691a56170657b616ef01a616c392c6163b72761631e1c616179086108bb3560fc75ea60f45ced60f1ec0c60ef037b60ddb40c60d0ea6c60c5924e60ad230960abde8e60a8f2f86094fd6060758349606a1de660614c3b60611c3060536a656052187460514d00604b06f360247803601bad03601263fb600a25ee6008217a5ff0ae595fefab9e5fe12ad55fc7374d5fb870815fb702c25fab964b5f9d536e5f9105325f8851b35f82670a5f7ffaf85f7c54a85f7a5e955f78b8825f78837c5f71f5985f4ae67f5f3a63b55f39aadc5f3959975f2c5d8f5f27a46b5f1b111f5f154c875ef9d10a5ee2a55b5ecca43b5eb9164a5eb5e9fd5eb4084b5eadd7295e9a52e45e8deb4b5e71ee185e71a5ad5e6448955e5620885e4ff4ed5e3c50e05e3618155e202ca05e02d4db5dfca0075ddc0b385dcba8825dc787b25dc030015dbfbbed5db3c9af5da764035d9f7c925d9d8f285d8e927b5d7790e45d5fd2e35d512cd35d4bcb395d41fcb15d31b2ab5d2eb7b95d1af05e5d0a80c05d02142a5cf866645cf563245cea26dd5cdb5a7c5cd7e5dc5ccdecfd5cc46c1e5cb7cb905cb4108a5c9dc6245c98341e5c94aaa95c6d80325c5a90285c55d49c5c4af8865c35e1be5c3216845c2bd47f5c1a9ae55be210ca5be0c3065bd635e75bd4c9f35bc6ac815bc5b31d5baccb955b6615b55b598cc05b4f30885b3354605b1dfe555b11a9bc5b0ce5965af62a595adf23d55acd719f5aa657fa5a9d6dcc5a9767855a9744d35a968cc65a8f9b055a8ac5315a5cedc45a5741f65a46ad705a4590355a3720a05a3577ec5a34b1085a347b545a26d5995a20c13d5a174b325a0c31335a0271285a01ee0459e7497f59e3e5f659ddf48f59ddedc559db1b4359cf996459c293e059b48a5059a3e432599dc7315994c26459839527597e46aa596db7ef594e78e0594cc9f459380ce9592f930e5923489c58f75f7c58f550aa58d841e158d0de8e58c889d658c2f80358c026ed58b0be06589c94d3588c23555884616258819ec25875693958714ddb58702c08585ad212584f6a1158487e20583db8bf583188a058310f105830ae2e5829f2da5810e5fc580243d857c8cb1f57c436e457aee5ed57a94dbd57941279578f9acf5782982a576656055764a0af575e6542574e42cc57499853573c63b45712eeb8570e4acb570e0fe356f7119b56ea787656d02fdb56b846e056b243415699f01156978f3a5695915b56918714568e1c1d5680d010567dc2e3567c88f6566156995653b122564e94675642e6415636cdf356337e685629580e5606090d55f6e62b55f27e1a55f0611c55e7925a55e2922c55dc9c3d55daee7055d57b7955ba193e559d68425594f250558fdb42556f721c5567a37155576ded5540c0a85535defa5532bd3e5529f23b551bd2b955145de3551315a2550577cc54ffd5e954ee455654e891c954e257c554dcfed854d70d2154d44fea54b3ddc054837de9547bb35c54654a4e545651015447479c5445d89f543e785b5433709b5406980b53fc719853ec67c953dc5b5153dc55f153d4bec353bbb31f53ba096b53b9a2f653aa744c5368a57c5365c8165343a966534314c953313bb7532f6611532633a3531b885b531a0172530feffd53041c0952f5a9c852e87b8552e63dfd52de9c2852d66c2b52c26ff352b9bdb752ab2cb752a91ed6529bf91d529880e95294feee52555c0c525103e5524b4a365248bcde5244b09a522d51345222a452521c9df1521b7899520eec3b5209510251f56b3b51e4e87151d33f7d51c7e6bd519f563051973254518ceb10517b5da85178e8715177906551746999516bc95a51687a7d5151f99d51491d96514197b05134771151339f1651313ca4512bc40a510a9ab750f0ffbe50e5a6f550da5c1c50d467b150b96afa509e57665093001850880aff5082af755080d495506e1a18506a46b650513811504fb04f5046dc505036ab255032809b4fd2b27d4fc339784fbaaa304f6deecb4f5e4bf54f54b29f4f4f43954f32b4274f177a814f08e36f4ed8ed594ed0bc534ecd26f34eaa16ca4ea85e794e9967834e7716384e6038d04e5253504e4c477c4e46f4384e28cd6e4e1044b84dffc1ee4df453fb4de8d4284dd0be094dc883114db8649d4db1ec824dabcf4e4dab08b94da97f674da701064d9f1d084d84dfa64d81d9284d7976b14d6b140e4d6493ae4d61abc44d586f764d5712e64d4fc2524d49e4604d4018224d2cf1c14d117abd4cf2c0924cc5060d4cb7c1c94cb473ba4ca5a8e44ca112b34c99ff834c99ef684c858e654c768e544c71853a4c679dae4c63c74e4c5ed6d54c3bfbb14c145a734c0f8ee54c0c97014c07ef1c4bf51f134befe6154bee53b44be99b5d4bdbc04a4bc33ff94bc1aed34bb71ce04bac075e4b95d6a84b94e7874b942eec4b85f11b4b7c85d24b6709494b4ba64b4b2db97b4b2c32494b1dbca04b19c6864b188a834b1432414b13b2414afde0744af858d74ae4ae314ab5a8d04a9beacc4a9588a64a816bd24a6ed0264a4dfd744a2441c64a2156844a194eee4a0e442e49fb3e2649fadfff49f7265749f241f749e35c8e49e0605249d77fca49d7526449c5c4fd49baa24d4998c223499421f24991a518498be11f49829508497de3144974e03b496df8294964bedf493c0969493884804919d5bf4911362a48e6dfc148e53eb748e10bdb48b5812748aef76748aedb37489858644889c531487229fe486db922484a6a8d4834945d4829f0fe4826bb3c47ddea4547cc23c247c37e7947b2f0fd47a07d0847922e4c477f01bd477c67b7476cd8e847659a5e47500577472739054708c1d847069a2946fb1b0e46f7b59946e4716d46d9dda546d3c6cf46b8759d46a4a68d4699bdf6469735e5468afa14468999ae468909264688951346811c1e4659716746563595464fed43464e673846425982463a27834639bcb6462b8c74462b290b4628e13c45e8273145c2fd2f45bb774145ba1b3945a187e1459204e645902df8458ae6e845791c314577b35b457427bc4573c5d645669f2e454398054534be7245307d9f4529c08d4526e19f4525b4da451ec0a945136f3d44f5ca5a44e1034b44cc404844ba1b3544aec2ca44adc1c144ab8dba4499b901449550104466519e4463c17f44422f0f4416553443f533f143e3b65b43dbdd8543cde2c643c7d670439e23cf4396ae6b4386839f437694e3436495db435429aa43508e094349bdaf4344bcdc4337ae1a432e0a9d432df38c4326b76d4303a39d4300f9ef42ebf07c42e37d7d42d6527042d2f4fe42cd217a42b38c4242b0bc5042abc97c4290001a4289ef644285e3ff428186b8427b29a942675c07424e3bd942456aa1422d162a422300b842160906420d02bb4208d0b141f40b7341f18e2241daa67a41d4108e41cb52d641c800f441c68b6a41b9f81e419c6f0641931ce041920e5a417b64bb416a44154168e4ac4168d3db41673a48415b1dec413b2cea413732f14126de4b411ee42b411cdb51411b9c8541155fdb411128404104eeea40fe1f7d40e4e46c40de124f40d8827240d097d240d0735a40b0f87440ae3966409f95b0408c70de4087b83d406baab1405d9c0d404102e0403aa4024014c7883ffd6ef73febfdf63fe3bc313fdfc6133fd52fb43fb9bd593fb126f63fb064a33fac04ed3fa55b3e3fa49f6a3fa20c073fa02da33f84f40c3f2ccbaf3f1f8ddf3f0ffc1a3f0c02ff3ed70dda3ec9a2f43ec8a0603eb8fd3d3ea6f15a3e7736a43e6668023e5a63e73e50f2583e4b40f63e4821863e3a17613e35714d3e23aa2e3e04c8703df914173dedc0703ddd962b3db870733d9afc3f3d98db6b3d905f5c3d82ba973d61702c3d56abbf3d44a4443d41ae493d2ef7883d211e2d3d1f54c73d000f6f3cfc228f3cf3d17d3cceec343cc6aefc3cb6e5903c8936443c81065b3c70241e3c6da78f3c67c8713c64beed3c58e64e3c55f6013c454fd83c450cb83c40b4df3c3f74873c36d6a13c33ccee3c2fbd453c05dddf3bfe0f663bc8c10f3bbeb0d33bbc439f3bb18f563ba48f033ba441073ba1c20e3b8a536e3b7f16ee3b7c76b33b7b267c3b75985c3b65e27e3b5a5ed73b4b8b823b4690a03b3a17273b2c94213b1b429d3b13bd703b091ab23af112fd3ae7651b3acc071f3acbed8d3aca821b3ab6d98b3ab5577f3aa5d4a43a99a3403a7823cc3a7718283a5e6efc3a592d933a37eba73a1eeddc3a1a9dc83a17f84b3a1440593a0bf5e239f8ba8339eecf5839edcf9d39db4ab339d7718039c052f339b1deb539a86618399ce00e399c90463985a23a397e9a60397c47cc396b1ae23960fe3d395b3c3e392d1102392a376e3927e0b43924d4e839166a4339143af0390b5b603905060138e36f9e38cdfe3738c1f53238982421387dd526387d150d386cdf9f38649ff53861212e383eb42c38294c973822cd6e381e0bbc37e75d2837e2ee8e37e0c66c37c7a84d37c5fd5a37c471c937bfea3937bfc83437b9ac2137ae552c37a96d76379a8f65378a25793780c0703764fbac3760099a375af86b374d6da0374957de373d5714373b4098372de30d3723462a371cc0753703cbae36ff197436e780ed36dd5f5a36db42f836c7ed1b36bc104a36a9484636a764513686c81b3671f6ec366c8d35365eb0c5364dd070364d716c36282f76361fdbe536147f72360a117336012a9535f98ea935f98e1e35f12f2835ef025f35d43ba935d4139c35c90b5a359a29723583e75b35734d6a354bfe4e35492fc935390c653531d78b352c891f352154c1351fa595351d9fb8351499b93511880b350208b734d86bb134d6baca34a0cbf1349fc194349e7b9b34826fb1347f79723479b650346d170934659093345b9497341e0a1b3416975e3411fbdf3410f351340ab05933ff9f8a33e24b6a33b9f8e633affb8733aa6bf933a5a73d33a472ce33a47088339403783367a590335c28bd33554962334c7d3b3346777933439b3533428a99333db74933386869331a1473330dee0333088df53306f1cf3300d3c932d5662f32b913f432ab26f732a8f600329d762c329c5e0b329745de3288ce0f32874f3f324b10fa32471938323e743532068ab63201d73f31fee24b31f3a5b431e6eb0f31dd35d131dd29493190576c316a9cea314c966b3120abcc31156f85310c0aec3104ef6130fe54b330f0dffb30ccf5b830be179d30bdc6cf30b9867130b3e07d30b1e24f30abf6fa309e2bdc309e00b73098c8da30821e44307a3ae83076684730693af8305375d6303afdb630327d49302d712130255bc930242e0b301fad99301a488f3010bbb22ffc3acb2fc91dab2fc4af7d2fb69d9a2fb3c13a2f82a4732f7d28cb2f7a79302f66a5a42f5e47d82f5d994a2f5058322f4f3c562f44635c2f0a6c7d2f081e972efc13e52ef8e0112ef8ba472ef6a8382ee3b1e92ed71e9d2ec382af2ea354972e8f64162e84aaed2e72f08d2e69cc2a2e522e592e4fce582e4f5dcc2e4585e72e33b2bf2e333b132e2db9d02e23e7bd2e1d8f552e18fc7f2e1819622dff5edc2deaf04e2ddfd2f82da96e3d2d9ef2442d9b7fc32d98631d2d90a8b32d8cb9632d834e5f2d70b6b22d53aa302d3bb0ec2d37822b2d361fd32d220bce2d00562c2cf3a5182cdca19a2cd95e472cd4145a2ca0b1e12c7f01cc2c71a9af2c6e97802c6c51d52c5155622c4d6a632c4764ca2c471bbe2c2f44d92c0fd8512bb588e82bac68012b7ff2da2b738c6a2b6877a32b6584642b62ff162b25ea582b1981692b1679782b125ee02b1167ca2afb8b9a2afaf1362af4945a2aec2b872ae38f882ad7abfb2ac538b92ac4285f2abf19002ab459e12aa4b3492aa07eb42a88c66e2a7a30f82a79dd0f2a5cbdd22a5950c42a4b308a2a3151b52a2f94062a222ed32a1c6b972a0bacc52a090bc82a06371829fe40d629f8421729dfc61829da6b8229c6dfa829c16f3b29bf57b529b65c6129a64193299aa9d42982b695296d7ee8296c0950294b11152941c6902912e37928fff14628f5c40d28f480ed28e951bd28dfb51628dd748828ceb09328c348f328c108be28bbd48a28b6b34628ac7d45289c10ce289092f628882e2328751ef1286f117e2869c10328623e47286058ca28558f522852279e284baa9f283f7349283ea7a328359f8527f9b2c427f0d1b827cd72e327c9fa1d27a181582790fe8e277b367c277a9eec277660c52773abcb275aaeb92757b1c52756f86b27468c46273b38a5273a4f8727367d6c2728abb727235898271cc4e9271893272715e53c2710154f27047fa726f8713226ec95b226d32675269daa112693df6f268a18ff268165c0264cf90026400e88262528a426208557261d76e925c41d2125bb241e25b4d78025ad8b27258a94942588cd682582068925781ffc257634ce25659e85256398b02562f63a255cc47c25453d01253a8290252b3cba2521a5c625208dcf25139a9c250f23602505a4c424fb92e424ea380024ccd7cb24c2822224c1984324b68c9924b47afa2494ddc0248af50224771a91247224f82468cf442440fa442436bd02242e7f4124234017241efbc62415420123fa85d923f9755923f7a85b23ce090923c521ec23a7370d23a4bce223a11bb0239d8b88238fcf0f237dd4be237a8c3d2374992e236d5250234f0fc6233801d0232aeecc232309a4230f99d82305d63622d0bdaa22ba0b9e22b120e6229cf9c622958548228dccd422868967227f3890225c16552253e5c8224c0aa9224a8afc2249215b2245a89b223e8e7322141cd0221116fa22001ded21f0364921eb299421daf83e21dadc7321d4278121c32e1121c0a59921ad21d021a715f721a57df9217e722d21744930216596bc21583a69214f34872145b57f212e7840212ddb4e2127d6d821264b25211dd82c2115d26c20eb8b7520eb0f6f20d0f18c20c2cecb20ba3e9120b4670420a1a871208b569b2084e4ca208305ce20553f4d204f73d22044b33b203f4763201b2ebd201b1e891ffde23a1fe6888f1fe613fe1fe0a48f1fd49b8a1fd28ba71fcbda8b1fc0302f1fb335271fb139c31fa74e5c1f80229d1f7641a01f69e1c01f66f2e41f54f1d61f5318421f4d23251f2fb9c71f20a7391f007fa41ef2e54f1edde1191ec836151ec4b23c1ec376161eb488b31ea8a6511e97c1161e814e931e60f2aa1e5d78c71e530d3b1e4cf5fd1e155c821e029b0c1e01912b1dfb537f1df85efb1ddcc84b1dc25a3b1dc0573f1dbcedc01da70d501d9d81861d9b98481d81591d1d74a52b1d63d3691d5ef8cf1d4c59721d4652f81d44d69f1d16606a1d0414421d020d871cd857011cd1e29f1caf949c1caf6ace1c9bd9171c90edbe1c7f7bab1c7e6c661c79462d1c6f7e3b1c6c05681c68398b1c45030d1c4485971c3e30cc1c3d2e8d1c2e491d1c2e44ba1c2856441c2676051c1ffe671c15f33b1bfb7e0c1bea39e31bd1c0401bcb256c1bc7cb531ba96fca1ba35a411ba10c451b9ab3f41b9537f21b8d1f781b83baee1b7a08641b7564ba1b7439ce1b5bda461b5a8ae91b4c85361b4096d21b407a9f1b31e2d11b23b2cb1b234ca71b10050e1b093f9c1af919771ae3be451adc2e921acddc861ac2b34d1abdb0091aa9d6651a7be0271a74eacf1a73e51b1a5d7fe51a57934c1a540c891a49971a1a30909d1a1216571a0d4c851a0993611a07102519f8a2be19be891b19b62f9019af046319a2b2ad199b1c60197b31431976ff17196e5ad7195d32071938d27c1936d9f2192113021903676e18f788f018d1bcac18c098b818b4272c189d19591883db6c187b2cee186be8c5186aaa241867f259184d3a5818335224182ea9a918177fc8180732dc18035efe17f98ddb17e8e8d817dc93d917c2a23417b4e6ce178f5f5f178f3119178eb3ce177d3f121777adec17676a851765ce4d17570c6317565345174de0ad174c9147174ad4a51744666b17019b1816f307e416f072de16ded4ea16dbc75716c2af4c168822aa16815055166cd30e165c5a79164151ae1622ea9a160bfac1160abcd215f3c20915df7f5415dd374315b8fb7215b3db1815b335b51578d12c157225be15627eb2154f0ef01548584915391328152d9cf215259aeb151ad5c2150b48a31501141a14d8b66214d0fc2c14cf6cec14835059148166e914612947144f80b4144e44c4144e2ba11433dccc14326b7d142e4549141c474c14088e2c1407d8bb14055f4b13f24b1613ea66f813e4d89b13e4105813e2819513dc6fda13d9950013c9213013bca5ab13b03cb413ace9ab1391b5ee13770145136775ab134ad6871341eb31133d01c3133ad0de133871ab1331c7d512eba2c612e1c60c12d5a61112cf98b212c4a54912baf77a12b9f69612a9a4b512a0d651129961621295c503128a6fbe1288c40412736a2e126abca81268b95d12554290124abc05124318c512301118121c86f7120efdc9120ad64d11f3f92911efe5d911e106f811dbe81b11d3878211d32da211c4629011c3917911aa81a111a85e8f116cf6f111523c13113f0c49113715ab112030661117e609110e9fc110f8b51b10cd670e10b3a133109a3ece108f368c1084d38b10813ea91078f17b106abd2f10666fd3105dae2c105c0b0210573c1a104878e2103e3742103c3d051039591f1020014f100094100ffdcfa50fdcfa500fd763520fc74d820fbd91910fa7bf5b0f9f3d2b0f9d29c00f912b260f8d93d70f8b5b440f83d11a0f7c675b0f79e3e30f66f7230f655fcf0f64db630f60950a0f3e8cb00f35944d0f13deab0f1378230f0264930efb8aba0ef60c100eeb45b90edb6a270ed6b53a0ebb42060eb67b9c0ea8450f0ea36c740e975d990e8f2d9c0e70de3d0e6e95f80e6bd26f0e66d73d0e5882e80e4ddefd0e41f7850e3914460e2d15840e10b6120e0ca2ab0e08f93e0e02ff940df7ec730de03fa50dde96510dd944ce0dbe0d5d0dbb78f80da790740d89a8210d7f361d0d73be0c0d710a680d6858250d62893d0d5d83410d5b659e0d29d83e0d2276bc0d21c1530d0e1c850d08ba390d00ac360cec9cd50cdf66430cc00c760cbcbb300cb6dea30ca9c12f0ca85db50c98f83a0c94a8710c88a8f60c7fa31b0c759c920c6cda320c606c5c0c5ea0cb0c39db7b0c2f84690c0c620e0c01b7e20bf5a4800bf134040bf07aa50bb70b120b9740d80b8c1f6e0b74a0860b6689400b64725f0b5047930b399b870b2c133f0b24bb870b1377b80b08a8020af70a620ad4a4590ad2388c0acbfdb10ac6da0b0aaf309e0aa0072f0aa002920a87e3860a842a880a68b87a0a58ef9d0a4c819f0a4bd2e80a32e41b0a2c83ea0a289ee90a21f9ae0a1a4b070a1362da0a084dac09ff845109f5669209f4010d09e5f5b209da111a09d7640109c8c31609b4908709a03d74097eea45097bfc2209783ee80974787109720d49096f40b9096da3fc09668c20095f4a220948e860093224ee0902037208e1cc7308adb85908a68a3f08a1864208a00500088e92640886ba0d08751456085bb5570856871a084b8367083a1e6b082ee33a0808f15208077e0508042dd307e397e407dd5eca07c6815e07b9d04a07b5924a079cdc01079004fd078baabd07877165077d429107574c21073fb18f073f92cb073ddc340733d69d072dd51506f5217406f06a0f06d687a506d43ea806c7a6b306c191a606917a5b068ead42068ab08706828c52068112b40678f69d0675eb3006604b1a065ae0790651859a062419a0061b1c78060f482806087e7905d60d1805d5188d05d3fbe105ca3924058b63eb058518d80581dad8057721bd0550cd48051c4ca30515416404e9604504e90f7704ddb86a04ccecea04ccad8104a30ecc04a096b404909be4047f7d94047eeb52047a4d4b046aa03e044f1b47044ec0c30446008304457c4b04253f7f0404e6df03fe716103f54ac703b20a2e03aede360388e1f203848f1703819ebf037cb44f037a84fe03776094036e0b070365c3840348ae9203273a8d0326259003243b130321f0e0031d10df02fa85c402f4db7202f2bc5102d621f10295aabf028ffc4d0288eb500283c3ef0277cfc5025d55290258b721023d42dc0217bb0101f37ae701eb482a01e3ea7c01d485e101cdbc0d01ba08a701b68dfc01b073c401a06c38018d736101831dba0174afad016f247b016400ca0151a7910148c6cf013f46890131dda201301ae10122026c011fd578011e7d3d011b3f7800f42a9500e3229600e2f8c100df070000cc3e8300b6351700af5d7b009c416f009b81790081e91b008014fb005a8d8100561f4c0048a0c60046a9bc0043c56a0037101b002e17b50021f9f1002162e2001aae560014301000044145
  | 7 => 0xffac05d9ff5132fbff206fc4feea61a3feb40f11fe7bf640fe47b43afe30539afe2bf3b7fde0ee5afd6844dbfd480b9ffd3d9866fd31c11cfd160361fd05fcc4fd040605fce71d2dfcc75971fc9248d0fc8899b5fc85efa2fc76f342fbb63063fb971cb9fb674b82fb43dbcafb2fc84afae159eafae14f32fabf2812faa1f3a3fa79b51ffa77ea16fa73194ffa67674cfa4317b2fa1ac9bdfa132553fa09b3c4fa03bd37fa02a818f9ed744af9dff2bdf9dd7178f9bacee3f990e728f97c5998f9659cf3f927cc9df91580a3f8c8c639f8c02663f8b89760f8aa3ab1f8a6026bf886f5d9f87bb992f85d9a98f825ce7cf822c398f7f1d849f7e4fd32f7cc6453f7c1dfa5f7bb17b2f7b1865ef78062d1f758e1c7f736a4aff733e7e8f7012d38f6e8d346f6e50307f67a03fbf677534cf64b01ecf6217dedf5f45739f5baf270f59f91d3f57968d1f55923f1f5517db2f52f831ef516a6b2f4e34d3ff486bfa3f47614fcf457eebff44ae073f4496a0df437dac2f427864af3f7232ef3dcb660f3952a63f35db1c5f2fe38b6f2e83a53f2e468f9f2c36b04f2b2e83af2889404f27e55def278113af26a5725f269213cf2530d31f247a89df241e25ef22cd9cef225ed39f20810eef1c3b32ff18878e0f181ccc6f14ea3b2f13e20e8f0f09a1cf0bc3661f0aeb22af0974e0bf05a27a5f0598d5df049a4dbefd828dcefd00b10efabfdc4ef899ab3ef85d38cef8029ccef5e3a3fef209f44eea182b2ee9682daee5babdaee551f77ee25dc87ee1daee9ee063a96edff8125ede0995aedda4d06edc66503eda247baed7422a5ed2eb011ed2ad68bed21bb88ed158af5ed0a9172ed0407a7ecf858bcecd96d38ecd02791ecbfa4c7ec9b5c35ec8c63b4ec8a8857ec72cb57ec518a46ec2d3f7bebd57f49eba2f68feb92b328eb8b5262eb825506eb4769d6eb29b549eb1242daeadfe715eaa17b37ea9e56c9ea8b4f8ce9f52683e9a419cfe98a34a4e97fe204e915e2b3e8fc44cfe8ee8d0ce8a33f67e894da2ee88c84afe87c8d04e8601fe4e84d65c8e8373b99e832a7d2e80a1b39e8021d05e7f12e84e7d341f7e7c606dde78178cae7640cbae742106de71fa27ce6c72dcee69b1d9ce6478c33e644ede0e626c558e60730bee5b7901be58a84d3e56b3830e568e519e55cf2f4e4ddee77e4da6544e4b57561e46c4491e4270ddee422826fe402abf5e3d39d8ee3c895cee3baedb1e373e386e350f97ce33ec0c6e337009de2f3fa11e2e1c43fe2d6d07ae2a51530e29ce1b0e29c26e0e29bf97ae2921fe0e269deb9e2645ce9e24aecd8e22574cde2233516e2048d71e20073bee1d1d191e1bf8e58e1bf1c4ce18fde53e18dd1e0e1620928e10c0ea5e0f9fce2e0ea0df0e0e71ed0e0cf3a99e0a3d137e0a156bbe08ca00ce089e96ee06d8d1be043dc19e0349bfadfe361b4dfe253b5dfc64a0edf6e1737df5dc1d3df43bee3df333c19df2b52c8df083940de839e36de65b737de5e2cbede507634de05a9f5de0559bddde83e6eddafa089ddaca085dd94e721dd90e677dd0d95d8dce38d07dcd72197dcd1d2e2dcd1a794dccfaf25dcc92443dcbf2c5bdca24f82dc89b2f8dc81cfbddc3ace17dc2f24b6dbf1f3c4dbef7160dbd3f029dbbb4da0dba88b34db8d7c20db850b48db84a4a0db4bef0edb48e92ddb402eb9db20b8aedb1ca7a4db16d6b9dad3ccc1daad153cda72310bda6b66a0da606d93da36c7bcda32423bda286bdcda11c9e1da02fbceda0155bbd9bb5c78d9730c6cd96c7797d9545a54d9329fbed8f7c8bed8f67eccd8e3547ad8c62fd0d8a2c6fbd88a4b1dd887498fd846dbc8d8184fd0d7e788b6d7bdd86cd78cf150d7542d76d7262555d70ece0fd6e9c772d6c95c5fd65e68f2d65541ccd644bf02d5cbb4dbd5b47f41d599b383d55c71ead51b854dd4f8b5c0d4c9e3a5d49812a7d4878fddd4795a24d44d4294d42f89e8d42ecd67d41a086fd3d74e81d3ca2d62d37c0b1fd33f5c4bd3134ce8d30756fcd2b31b28d22859a2d21b9cd7d1eef33ed1e63285d1dc0a18d1a420fdd18bf5c1d17b72f7d15adf18d1228d4ad116b956d0e2aa33d0b6c027d08b1284d07f8059d06b2a7dd0400407d03f9403d02c56bad00b2332cfffe7aecff421d9cfd05ec6cfc9bd8acfa6db0bcf92942acf681357cf5dd176cf572459cf3e5f0acf110ba5cf0c97dacefde313ceed6049cedcdd7fcea1d668ce8a408ece7f69b0ce36cd17ce2df0c0cdec6118cde6178bcde02962cdb129d9cd6d1916cd6a354fcd5fe649cd5f0d97cd5236f9cd25cb59cd156493cce3149bccda8d93ccd5b6d0ccaa237acc808cf0cc6a444fcc3a0015cc1d20f1cc026618cbfa0976cbeb1b34cbb72036cbaa0713cba09d41cb925203cb61ed57cb5a0491cb104bafcad0fae9cacf3c5acac0781fcaac2134ca918fc9ca0d48ffca050b84c9fc305fc9c20fa1c968e0fdc90c4cd2c8cda801c8a6c48cc89f7ea8c87ec9c5c863236ac8378f4fc8101c23c8069d6ac8053748c7f101bdc7de1518c7c0d78ec7a33e18c781cc80c7682f19c72feabbc7222120c6f3b921c6eff042c6d13fbcc6ab4b78c6a412bfc669dee3c6694dc6c668a742c6319879c61b33e7c5f6c179c5dda7c5c5d86e0cc5d6fac8c5c167e4c5b2f39dc5817185c574d1b9c56938cfc535764fc4f4d425c4bcd127c4ab781dc46a4501c43773d7c4231421c406edf1c3c8551ac3abb9f6c3a924f0c3866323c35bcc9dc33ee3dfc3384af4c320f59dc2db9cacc2bc4000c2a319c8c280681fc2733ebfc270513cc26360e8c231833ec1ead1a5c1e7054bc1ad9e19c19f5b37c174916ac15a71cfc0f2893ec0c12107c0b8257ac0b5d0ffc0aea458c0ac5f5fc090273ec08f0a92c073cd58c03e5506c02fcd76bfe8cc2cbfb5dadebfa46ef6bf950a68bf5720cbbf455c55bf41bb4ebf39dd06bf114889bf0abb75bf00c5bfbea15dfcbe7c438bbe4560f9be284b74be0b9ec5be04ebf8bdc0e040bd9ca6d8bd68892abd103366bd012af4bce6e409bcc47686bcb4fab7bc88ca4bbc816aa6bc134eedbbc46a0cbb5433b9bb0a4a51bb074761baf513dcbae4605fbace5058babb60e5babb0f8bba9dde59ba7d042cba63ca2aba548782ba425a92ba164944ba0685d5b9e28a50b9a7b5dab995b872b9725cbeb96f90b5b9083cdab90151edb8d89207b8c67aedb88550c5b8801ae2b85711a9b83bf3d1b813c0cdb80b57d0b7fee636b7fb2a7bb7e7dc6cb78c8a9bb783dd20b74f4c35b72ec475b721a8b4b7129da4b70d07d4b6d05dd8b6b3c1a2b6aaa1b2b6980e8eb6763580b5ead700b5d5c860b5ac083bb5882358b56d17cdb55c9503b489c0b9b4815802b4600eb9b45e68f7b40c9092b3e9613db3a93012b3569b70b33640e3b316bc45b30e0e7ab2face44b2f0a266b2b1ec58b2ac123fb23a0675b213ae05b1ea5939b1e90afbb156b083b1402fa3b10a63e1b0c30081b0a73b5bb0838b59b06616bfb04e6899b04a6724b03ddc9ab02d3ac0b014561cb00f9024b0091c4eb0023c50afdc207cafccdf9aafb8c4c8afb053f0af7dbdceaf7404bcaf5f11eaaf24adffaf1bdec6af076de8aef5b51aaeea0c36aee107c6aee00c86aed59fd2ae9d79b3ae4f44e3ae3e6078ae2e4476ae00d456ade123c5ada71774ad97c03fad6f1c3cad6810bead536fdead4cf3f5ad2ef837ace9823eacb29b67ac9c6a7dabddef50ab972b03ab91f3adab83b1f2ab6febe0ab3e94fdab3d5d9aab12ca45ab062f39aaf779a0aabae879aaba976eaaa50ad8aaa142feaa5723b1aa52f89caa393630aa3576e3aa2f9aa3a9f869f2a9d2c30ca9c36f41a9b8976aa9b2bcbba9862caea970b13da94fdca2a94bab96a93f59d8a92cc06ba9289b53a8f41bf2a8b197ada887a1fba876c0ada85a160fa8306081a80adad2a806401ca7fbd4dea7fa1c65a7dca7e7a7d9076fa7c12b44a7c0fddea7930b78a78d2d6ca7846d3da76cb4e8a73cd05ba733e798a6fd580ba6eda365a6a69fd5a6a131b0a6870d8ca648544ea6281889a5e3412da5d270fca5a86a2da592917fa581a5cca5807d43a56368d6a562bce1a55cdb40a54dd5f2a5307440a522f478a50df65fa4fa2336a489484da46e79dba4407b20a43c2799a4188d27a4080a5da4017f7ea3dd910aa3a704d3a3935bffa379fdcea30d960ea2d4f50fa2be543aa28eb3d0a2834bfba26c1088a25b8dbea224575aa208916ba1ffaccda1ecfcdda183c5a4a11c1666a100ff78a0e6f654a07602ada0203f08a01663dc9feffdba9feba4fd9fae36df9f9644ac9f85c1e29f772f159f6367bf9ef782379ee93f539ee0bcc09ed69d5f9ea89d569e55eba99e3f285e9e0edaf49de3b0959db4b9829d5b49a59d4693519d2642cd9cf7ae709ce91c679ce841489cd8999d9ccabb039c9328b59c51abcf9c1c3fad9bdc4c879b9c32a59b9b15269b695c829b641f019b3d98939aecf6199ad5f9909a93e6469a6b37309a56ab4599634218995c576a9952a8a199458ee9992822e798c74a2198c2394998bc343d9871952a9861e4ca98270dca98108c509804f53597eaccf097c9dcaa9751890696f3354b96ed1d7896b77c3b96a6f9719672e1ec96671e41965ccbe696590c5596330e9195f8a16b95ea898a95e135f495b20a4295943ad2953bc9fc9531eb8c95308db5952b473294c6a1b7947c28bd942f2ad3942dd491942bf29d9400e24593dc3dec93d7432f93ae973e93a6de83939ebd399375cf4b934a169792ed4f9892e364d592c8376992bddbce92adb58e929537e9928a9411927f75fe926ea1579263950c9261f118923b850b921f0ec79217fc98920818ff9179ecd4915af905913c60b291230ded910ee1d2910ab79790f0866990b1023290722bf89053877a8ffc34008fefb2b48fef854e8fcdb5888fbf115c8fa9aa228f900ff28f6b815a8f4265a58f412b118f12f1e18f0584078efeadb88eed09268ee0933e8ea84cd48e6d75d48e251b1b8e1cc6a28e0cbb908de469838daa61368d723f038d4606ac8d43d7cd8d3385828cfc81dd8caa62cc8c84df338c8061b48c7956688c745c698c436e758c3f09758c2fdee08b8daba68b8232068b5656d58b45d40b8b3689308b1493cb8af670c18ac5594b8aa55e8e8a87c1e18a863f508a7eeffa8a7b13228a76746a8a1f0dc58a18e26c89e6b23189d07c8189a907898997cd5089907ea189857893897a6140897517f58963a4e588f46fa888db454288bfc43788b50961889786d588935c9388735d4b8857f709883b33a2882a49138808296688005ca287f0873687b7e8d08786fd8187816fd0877a226a87296eab871aaec886cbc9e786cae1b186c66c5086c45f9b86a5491b866fcf208623cde58605796685d1f043856bf785854f2f72851affa384ff176084ec0fbc84e238a984db8cf284d1302784abcbea8479c65684364ced8425ca23841789a2840b3a3483dd729983a1d6318385dd53835851218320414182fa7ed3826e28eb824a986f8247f02f82277b7c821db93c820d367281c4f00a81afba9e81a2daf8816fb68c816f66a380d4a38f80bf279280a024bb8066434380140124800a7617800964c37f3f24947f22c2487ebb26ac7e9608107e6a86b67e5987317e3c04bf7e3929907e2fc82c7df0d1127dea44af7ddc7f927dc688167dc08a747d9b5fce7d7819907d5121127d26b0f57ccb341e7cc86c9b7cbe0a177c9844a97c8fa01c7c07f08f7c055ced7bf3bb927bd164087bc72aaa7bad21867bace44d7baafeb67b9b8c9c7b7fd3167b69bc4b7b5db9087b3dec497b28a0b37b107c297af08d0f7abce5827a851da97a39b45e7a368c6d7a2425047a15e95d79e83e3b79a87a65798a4bbb794e2e0979393f077933373b79176fcf78b490f5789ff015787440857815d70c78150b23780770fb77fdb5f477f0e2197786ba9c7756c0e1773f0d90773b15f6772a6f87771f0eda76e26adf767335a27603c3c575e57a6375da3dfd75948e887570e36d756c34297569bde2755cf24575511afb74ff753274bb878174b0eec074ac81bd749c5cd9748bda0f74530b717449b263742f45117422e79c73e602a9735a48c87354b6207337c05c7304722172f413ed72d3e5fe72c88b1f727e275c725d7dc5724777c3723a239c72311eb2722ef6f1720ed5637203c67b71e0121071c58b8f71a398717184bff5715b2cf77156e4337154b3907149e8f57122f718710975ca70a303d2709f073b7082cf26707cf477706f74af705749dc703d619c701557e5700ff8a36fd2214a6fc060216f9fbcb06f8dc38b6f433ffb6f2022176f1b7c966f0f5ce16ef0f04c6ec078006ebaa88f6e1aa2816e1762286e10a74b6d92c71e6d817e006d70d7916cf45cb86cd045db6cb4add96cb420046c730f926c3774ba6c2621106bf8e7266bd84d2b6bd2264f6bcd0a6a6bc282e46bb74b776bb23dd06b9c51266b917c826b7186396b6561426b5b44766b22a1586b1f66ec6af9a6116ae49c876ae48fec6ae2c4e36adeda0e6ad84d516ad455bb6ad242196aa581a76a68b7506a5674106a563b246a423a746a25a9b06a0fdb456a08cfa66a0756436a008bd869e81c9b69e705e769aa9f9a69982106696e78066945f0a46933a1066905baa268b9638768b6238d68a9f771689093bf688cedf66867498a682da2a867f9b0b467d9210f679a97dd674fddd4670534a76703be5f66fc0b6b66d6d8c266d0c0d566b5dcb96624c452660a6ca065fa63de65d42b9565c7c67865a85064659b4621659965d2652c237965144587650e075264d2867464afc24f64a2b58f6477f2f56475abb1646528e76412d78063f889e863c3f29f637b3493636c73b9636c51306368bb046354e8446345eedd6327035063052a4262cf2d466279cbc261a83fba619f89476106976360d0ea6c60b7b28260ae650c60abde8e607100e96048c3875ff30ca85ff0ae595fe590325fc7374d5f950ce65f87f5515f67539a5f4c1d705f3e094b5f1b111f5efd388f5edbf51a5ec4844a5eb70c9a5ea1bd125e939a555e88467c5e656d425e4c08855e1f89195e1f65c65e0513d45de680bb5ddcd3485dcd68535dc787b25dc315f85dc0aa055da764035d5174c85d50d39c5d1d40cc5cf563245cb9c0e95cb58f7c5c9f3bde5c6fb2cb5c6adc085c69062a5c47b98a5c0e2e825beeb86e5bb7f4a75ba8b8a55b9104165b7d1da75b79b0e55b2c6e755b0b91935af7128f5af62a595abd39385a7d5a0d5a7018875a432d555a3577ec5a20c13d5a06b9d05980b0085950f701594eb14859419029591f400f58f75f7c58adf7ed58a9e2e258714ddb585a3d315830e1aa5808a4e157a47a62579fbacb578e97cd577d466157499853573c63b457386350571f629056f7119b56f4d1f456ed3e0056ea787656b26700567a860156734cb856337e68560e96e65604177b55eecbe555e7925a55d3bfe655c4b134559d6842558d8897558be6b155847155557876ae552bab0d551696bd54fc64c454e90ad154dcfed854d8891554d44fea54ceae86549d22f45499cf94548911275483faa15471064454565101544b789d543e785b5433709b542838b553bbb31f53a55387537abc27535967985342937d5341ead1530feffd5307bc7d52e87b8552d7491052c2c61c52b9bdb752b68c5152b61ad5526d09ea5261cf575221864152158d575205767451dccab451cdcc2b51c6a87651943dbe516bc95a51687a7d5151f99d514b342950f9fa8d50f5dd1c50d9501e50d467b150af8e4a5052a17e50513811504fb04f504d4ab25032809b502fe91450242fca502250c1501b53735008f2904fc0b3d74f5a40424eee56684eb13db44e8ae6bd4e3ef40c4dffc1ee4dbf6ad34dbf38044db8649d4daeb53a4d8ff43a4d7976b14d4f500a4d452a714d35d3744d23a8f74d1763044d004ece4cf40e8f4cf2c0924cb473ba4ca5a8e44c99ff834c847a194befe6154b692f044b431fa94b29f6a54af9f9c74ae4e06b4ae4ae314ae0379e4a7433d64a610e454a2637454a1935484a1229644a0bdb5349f21d9249ec857049e7f1a949d77fca49d7526449b706ed49924fda492bc7f148ec46f348dd52f548d6d27d489d621248679d40485ba02548384886483702c3480a8a4e47f7cae647aeca9747a8e6054796710d4759defb47495c314726027b471ad01846e4716d46e0455346193abc460b5ab845d083cd45ce96fa45c438c845a8f01545986d4b457ffc3845791c3145512e0b4534be724525cb6044adc1c14479c1b2446dcad2441ee5f143e9981a436d91df432cf6d142ebc0a842a3aa6e42936ed9428eeac54287962d42730bdc42198b4341bd490d417c07eb414d85004144837e4101a63b40f98221408ec0af4085dc11405f1150401adb07401a19bf3ffd6ef73fc2e75c3fa4b55c3f872ebc3f4dea003f49cb6f3f0eef9d3ec7a5403e762cfe3e5a63e73e56dba63e50f2583e35714d3e329eeb3e1f7d523e1c04a63dd29d7a3dccb4c93dcb7d263dc369ae3d90a6263d8c9c4a3d6138223d4ed79e3d20cdd53cfb3fe73ce214543cb4cbfe3c56b5d43c55f6013c454fd83c3ae8c63bed98473b97159e3b922b373b7b267c3b6239c73b6185423b3a58423b3a17273b3741963afc6a963aeec6cb3ada43c23ada3c653aca821b3ab40fdd3a8c9ed83a807f643a7f14c83a7823cc3a62b3083a2479963a1eeddc39eb61a439c27a4439a06dae399055c5396eb6c739143af03905060138cdfe3738c1f53238c1e5a338639833380be5e537f26cb637ef3b4737e3d92637e33e8937e1e9ec37d839b337d309e637996aee378831273771cd1f376d4471375e93ee375623163703cbae36ff197436e1622436d46a4536c7ed1b369b7f5036927d43367e1fd9364348d93633111c362638423624a39c360eea9c35d4139c35c90b5a35bc558b35b5c8bd3543fe23353d8f653530278f351fa59535173b20350e0d4a3509588734f7e21934e2fb2a34d86bb134d721a334a0cbf1349a234a346d5266342e6cbe341e6d853414dc7a33e24b6a33c5848c33a5a73d3377b43633467779332881373327b60f3317334533102bdf330dee0332fb340832ab96fb329c5e0b3281e9243260e50532490ef532388c2b322358f9320b1e3a31fbfe8f31a6277b316d552e312bfbd43120abcc311df57531156f85310d21d230f4d09b3098c8da309624b0308adc6630868d85303abc35301ba7292fffe5352fc3550d2f7d0b8c2f7a79302f6dd3922f6c88c22f52ccf52efacde52ef8ba472ec5f4e32eae682b2e3a3b0f2e2db9d02e1c26cb2e009ef62df2e50d2ddfd2f82dd178d62dc913b52db9878d2da4002c2d2e7c182cf3a5182ce417af2ca0b1e12c35b5e82c2f44d92c1ab78e2c1824cf2be6d1072bce19562bb9b4c62b9a92e32b7402252b5023622b392b252b25ea582b1692c12ae38f882ad72f852ac538b92ab3929a2aa856532a8a89822a79dd0f2a4bd1052a4778c22a222ed32a06371829ff3ad329f090c929da6b8229d4c6b329b625782982b6952978adfd296c09502929990229214a4b2913df31290abec628e1a59e28dab42128a6ce9e2869c10328631fc7281131932805d22c27d7c14727bc330227b7957527a5b188277f5f76276cde4c275aaeb9273b38a526c6db6b269b8654268b038a2678623f264ca173263c1ea925f1f11e2580beb2257deb5f254385b72525746e2505a4c4247224f82419becd23a11bb0237a8c3d234edfba233b1b8522fe73b822ee622b22d9e218228f3e7b226e9e2a225c746b2253e5c8221fb94922141cd02201406321fca7d121e8b26e21ad21d021abd88a21a5af0f215d53ee21583a69212ddb4e212d6579210cfb0d20d0f18c20ce1f7320b531a9208a63fa202b8349201b2ebd1ffae9a41fe8acb21fc0302f1fa024c91f9071021f6e0ec31f6091ee1f5c06831ecfbe951ec9185e1ec2ed021e61a1701e57999d1e3d720c1e029b0c1dbcedc01d1f66631d0be9391cc8aaba1cbb10141c9407e31c74890f1c61160c1bd42ead1baa71581ba96fca1b9e68531b31e2d11b2b41b61afeaee31ae3be451ac80c701ac39a291a9153b51a80d0eb1a63d85a1a4700561a3ad69f1a0ff6a11a05f53519ffcc5319f5726b19b62f9019aecff719ae158b19a0c1641996eac91976bc53196e1291195c1b1219181bfe19171d8a18f788f018c098b818bc69f018b843af1852c77c184a2e9917f4560417f2409417e3923f1798caad179581da1771b9a5176136db173ac0391735ef141709a7f117019b1816eac3ab16aeebca1688f2fa16646b8b1661f5ab166006e9164e1bfa164151ae15ec404615d90d0b15ca7b51158046461578d12c1561f97d1546aa961545184f1537b1be15142ba814f115e914d954a814d7755914a618e0146ba9a71436e3a314298c9f141faf9b13fd1eed13e4d89b13da662213d3e2fd13cc92fd13c3603313b03cb4139f645613942969134ad6871344d17b12ede9bf12b897e812aae84912a8151e12736a2e124962ab124466451238dfe1120f63d8119019ab118d073b116cf6f1112fc85810c052e01095af8710813ea9106abd2f105ad887105403710ff275e90fa6fad30f655fcf0f20e8350f1378230f05d8ed0f0346f20f0323bb0f017d240ea36c740e8bafbe0e2c6c280e1c7a810e0ee99c0d97c5e40d79af9e0d62893d0d48a9c80d0d16ca0d0abb0e0cbbd62d0ca85db50c9b08840c7534440c737c660c64b17a0c06451f0bf706d50be6d6fe0b74a0860b6689400b609a2b0b56751f0b4634240b08a8020abdc5eb0ab64d410aa4b92b0aa26c140a8f79090a3c8ce20a1a4b070a195aab0a17abc60a171ed70a14257709ff845109dd0c6709cf051b09b94a3c097478710968f4270958715d0948e860093224ee08f1d66108e3534108adb85908a6bd71088ace4f084b332f0849b62d08484c1a084260230836534207ae7a3407aa305b079df76a0787716507851f1b0763b90906d43ea806c7a6b30695e38406087e7905dda60a05b73c6a05ac416d053c0bfd051c1dad050b9ae30501e6e40501596104e9604504e90f7704e0db1b04cc624a04b13ae604a09c330497b5a00442287003e7487303c017a803b252bd03ad64ad038d95950388e1f20381920a037a84fe033deadd032fec350321f0e0030946d902f7a1de02eb390102e1708e02ce6fd902cbfd5e025cc821020163d701d3390801cf48d401947f870112ef630100886f00ef358300ed7fe300df0e2d00a0037a009e9b020095371b007529ef005d86e1005a8d81005a601b0034484900156d25001219af
  | 8 => 0xe9a419cfe33ec0c6e18dd1e0d3d74e81cf0c97dace2df0c0cb61ed57c280681fc231833eb6763580b5ead700b3569b70afb8c4c8ae9d79b3ae2e4476a85a160fa54dd5f2a3935bffa100ff78965ccbe68ea84cd48e6d75d48d3385828c3f097588b509617b28a0b378b490f5723a239c707cf4776d70d7916ae2c4e36ad2421966b5dcb95af62a595151f99d4534be723ffd6ef73e50f2583b7b267c38cdfe37329c5e0b3120abcc2869c103273b38a520d0f18c201b2ebd1e029b0c10813ea906c7a6b3005a8d81
  | 9 => 0x6c7a6b3
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0xc230000017204000006214
  | 4 => 0x15a2150000842130000c224100005e2130000522520000e32530000842150002432140001f72130000482510004772310005a02040000362530000082530003c620500013422500015a21300002e2100005192420002942040000e834000025520500016632100027a2040001032140001442040000bd33000018420500017820400022d2150003c82310000ab35100013620400009d74000000c21000013120300013120400031621400036021400025234100008a21500008921500006222400003621400025a2130002d521200005c2140000af00000058421400005321200018434200018c21400013220400019920400017e2040001222340000e6351
  | 5 => 0x2b8206000fc0262000005260000dd72600008172600002a1213000162203000285301000a6f21400098c263000baa206001245360000b8e3620003bd101000b6b650000fba3400012b0303000f832060001dd22400008421000052460400005c3500002ec2030007912150002da205000106223000d05206000f63215000db83030004e626100050d26000085a2050008983600001f63600002c020400054c260000d5e36000005e2100007433600009363610002d8360000f113400000f820600108920600007d3500004b7261000bb13040000192150004a8205000b1b321000dd724000017f3600001c321400049f26100024f24000077c2160008692060000ce2160000222000000f160200061e3500008953600007f2226000266210000d21206000a0a205000fe4205000c25221001129221000ef52060010133500008c4260000e79260000eca20500058a20600121c3600004543400005de20500077c2150001402030005be21600006a3600010ee3500010d334000011e204000de2205000aa335100008220500016621600001f34100028a2050006a2250000012a4100038f20500098d2060000ef20300097b21400040e221000f6b36000015e351000407263000ca322100009335000106d360000a3b35200056321600021a6120011a420100071330400003f2160002e32040003d12610001672140004b7204000049203000cf12600006403500006b22050012f12050003c02610000ee360000f39360000c1e3600005312160008e43400007882260002c32030009f134200049021500057120500024b35000011d20100068c21500038d26100021820600004c20100043620500101e360000dac360000ec120600060d2600007cd361000267204000559632000362261000677360000266215000379206000c042050011133600002ef20400013930100002920500111020500073a3600005576500001ae33100008f2210007032050003ce2140002372030006e9206000d212050001ce31300068023200006762300009b22400013e3300010e33600006702360005c0330000300261000084225000bae23500085521500054c2500006bb221000d742050002e9261000419215000182224000056205000d78360000300240000845205000ebe360000618206000960360000fb42060000453600010e33400002a12040000473010003ca20600065b2600000ad223000fe42060009373510008ac2130000d12040001c2235000353220000bcb3300006aa2400002cf62000070a223000a663600004223600004112160005893300003e22030006f9361001218360000e5f3300000063010008cf204000510a010002db206000243a210000e233000027b262000f21360000709206000060301000f6c216000b733500000622100001842350008dd2050010ee340000fcf206000b013600005d332100053721600086a3510000de2420000ce215000e0c35000107f34000043b2600007722160002993600002402510009047520000473610004642060002a52030000f36210002b12500004c72060000713610008a5360000d64206000811a51000c223500002bd2050005fb3210009433610011133500001d3202000d5e35000053721500056e2350001133600001f326300109b260000cb72600002b22060009bc22100010421500027621000024b340000ca26340000ef206000462360000b692160005092260008a6210000abf2600007d2360000fb520500016d330000b502050002f82160007862060000a73100008a6261000078206000573261000dfd2060006a13400000661020007ea3300004102400002f6205000aa33610000b83020011ee2050004df2100000ad2250001a326400078c213000bd8350000c042060005343600004e336000086f21500075026000001a100000067b42000eb0b5200006d331000344216000e33361000a69305000e492210009022060005cf2620001832610006d33600005362260006bd22300016f26300077420500042f206000cd6205000324216000a3236000002120600015d261000d78350000062215000a693600005082260006ae340000ca5221000f893600001312640001ac205000e5f360000bc86140002c6323000f4120500047836000051a3610002853150007183500001b4206000276215000995221000ba4260000e9d36000061e36000090b62300090461300071060300078c2160000d82610000d62410007732060009942130000d124100040e210000c223600008552100009a23600003c23420007483620002653230005c86140010bd3500006f13410011cc2140002af2010000b826200039c2040000e42200002ef2060004ad3510000fb330000af22150004033600004b726000020c21600007d360000bb23500009862600004d02060002022160011443600000e03030002ce6030012432060000762610000752610009f62260001643600005bd2230005be215000579350000c273500007aa303000165360000a663500001992050001f0202000d052050004d020500036a3500000de2050000f8205000051340000a0a206000fc920500062921600005b2020006283610000302210012b626000055d350000a13260000bb236000002025300006034100001c261000b6226100105720500000b2610011ab3600000022610003612030002132130008a8225000ebe3050010712050001992060008b53600006f3350000204221000a4c236000ef8205000531214000a6c652000b092230008c2223000036321000a0c230000885235000953206000490216000c5b2130000b1310000927206000f272050007982050010ce205000d4c2050011e7360000899223000372215000fe320600092f215000078205000f67a030000732600003f126300084a20300010d221000d73204000070340000f812060006773500010ce2060000e42260005d736000001921600024c320000559730000e8a204000b722050006b220600083a261000c142210004be3010001ce3030000d6320000027210000aa82310000f5321000b90360000904b51000a663400002d5a4200098a20500075e361001245305000b9c30400027a3210009572600003932050009af654000ef52050004e4632000a222050009a36140005643610002c32060007cd3510008a323200025e22500013222300010d22600010c216000dac350000878216000e5f340000298a4200028a2030002e42050002132320003192160002cf625000240630000eff2050000e4221000cfb26000004731500041121500013632000027e21500003630100052336300011b3310003e02210000d92230001a32230000d7206000c6d205000b9c360000ad23300012342060009f72500003c320300001c20500105e3600000023500000973600006e8a51000243a430002e726300024826000037f2060010a8a04000581360000165340000b0e3510001872600008b5340000a13250000af76500004e13500000b72050011d62060008d72260004ce2050003e63120004e1340000858205000ba62050003d63030005d8205000aa82040006ce604000f133400001c82060006513200003dd205000c102140007ee2060008df652000dfd20500116320500042421500002721400088222500041b2050012e93600002692040002c73600004e4a500002b22050004e33040000112060001c223600004920200024e360000d7834000001c2060010252050002723400009d0260000547a140008d821600054f3030009f726000093d2620006ae350000e752510004ad361000e50205000d50362001193205000228361000c6f2030001ea20200069d2630000c72500000523300004233630000cdb010001842320000a920500083f652000ec63600009fa205000c032260000fa2040000d821000083c206000085340000c3436000047f36000074e204000812652000443215000b2925000034d22300109b2400001c5260000fba33000037d2120002a9214000e19360000cfe26000122a2060011713600011722050009be36000021e212000ae9221000bd334000051020400003f2100002a42200008b934000002a2020002862250005976040002762160005712040004cd3600006ae3600011713500000d7205001281340000d432050000322020004852250005ac22600071730200001120500030e204000a7420600004d200000e02230000165350000fa93600011ee2060012f12060002b0314000030210000070360000a652250002833040005b526300017626000013e36000064f2060010e335000044321600090471000069f2600006f935100058b3520007242350002ec2040011d5206000298a5200002f2060000f9216000b29260000587263000202214000a5430300038f206000e65360000bbc21400030e3610001fe340000b343020000d3206000c9b204000ad8206000e072040006dd2160000d9262000efc2060001e430100109b250000baf3600012a6360000f676500009022050001c32160008a53300006e86510001d6203000f272060009ec2600006ad21600004b33000074a24100067db5100069e2320000fa2050007d32040006553500006303610002ce6040008973610010bd3600004ca2150009c22040006af3600006752360004ed3510006a865200066721600074b3410008652210005802050008602250008973210002c924000017930100036a340000678654000dd920600097d22500127f20500061c204000afe6030012a63500004e136000121835000119620500013f3500009722050004b0260000672204000efc205000c6f2130005d02400001622050000a4213000dd725000063e330000016320000f3d26000019920300066832100010f20600010c2140004613500002e13030002153400005e120600007c20300053922100122426000010a30100033f3230000e422500050922500020036000061165100095a21600127f2060001f13510000a92060000e0340000e602050000d3205000cc736000070920500117e360000b8b2050004df25100124a23000019a341000c2736000058b3620000182400006aa250000ac03400004f13600007de2520003d9205000549210001164303000be52340009a82150007882250003a32230003db301000e3c20600019f210000e5f305000e13230000423323000628315000b02206000095210000cfc36000045d20500102e2150005d0260000a7b3630011d6205000fe3205000fde2060011ce20600005520200117134000067d71000054a2050005c721600078b361000b712410003f1231000547a13000427323000fc4260001150232000ee0216000cdb3600012e360400089d20500072d22100058520400002b2210000b7206000522205000ad234000013b22300024073400001c2040004ed361000093340000b3a241000034210001098360000fe62060005286520006e92050011632060006aa260000a6e2050002db20500001422000061f26000010235300055d340000e5d205000afc2150001ae33000045d20600032d215001122360000b722060009b02040000af3320000f820300105ba0300101735000011d20500024d20200051d330000b733600001af2600000ca20400103236000026c34000030f3400002a5206000a7420500072320600083c2050006a22600003873500000ee3400010ae36000087320500006136000078620500077d2210000ab2230005922610000a122300004d220000da420500050e216000ab5214000ef6206000167205000f13360000640340000d4a2610003263610010413500000d826000008e3600003dd206000251331000139361000514203000494206000fdd3030002aa2050008bb35000048c65200048a6520008602260011db2060006e63600007bc22600002b220000a8023400018f221000240a5100092f21600007736000005a3610006a636000042f204000b12360000795206000cfb26100060e221000459631000ff22140001d8b320000212020001527320004e473100016d22100000730100113726000043d614000f13350000d533400003b136200117e35000043065200076926000027c26100032421500071b2050011a7360000068205000fba3600003b1312000b2f21200040d614001193206000123301000256360000a052600004c8203000510a040005d336100085332100074d000000da52050002fa2060003fa6520005c7215000e033600003f26520005c0360000cb93600005de206000df8340000dac340000228341000ece3400012d63300000ac26000020c2100001942020001d422000011a2230004192160006472050000112010010413600000032100000603610005502050002162610001fe350000f7b3600003b36530006e121400055d360000a8920600030f36000001c20300057321000021536000036d225000dcd2600001bb2050005ef2150000b13200003956520000f36240002b82020007652260000cc2600001f1361000e1d2160006b322100034e2260002f936100029f30400037a6140002c226000066420300053622500065f22500091a2500009df260000191216000408324000cd72150001d536300002410100074e2060006b1340000463206000ad8204000515215000d4320600080c20600064320200050e2140002113300010d336000005a231000d1d2040002b72100001c52040002122600007032060004f92040003082130006a1360000f7b3500003366200008063610001d8a42000e3c205000c6136000038d250000293260000056206000550204000b3c260000baa2050002be3130000ca2050001fe3600002ec20600024b360000d3d20600109336000011a2250001283500001192340002f165200013e34000058b3020006bb2260011443500000f36200007842050001e826000060721500008220400010c2120000f32240002a1206000464205000c942050000e62350002d834000036b33200097726000119d23200001f2050002c16520002bd20600030121600009e220000647204000001223000a462040002f821500030f350000222301000efd21600058c204000c602150000e03500002692350000892300001d8b52000d33613000264340000d3d205000102363000ca8305000e1d21500096d21400009f2250005b1215000f1e361000228351000567225000def21600034526200075b20300018e20500014a2020000a2231000ab2205000ad8261000f3d2050007c62140009f4205000a9f260000fba35000025a654000074320000c532140000a42610002b12400003dd2040000873100009fa2060011be26000060e226000bbc215000020a53000213206000ab126200056321500010f205000e3e2600004d8205000ff22160002be3230010952060009fc23000043121400104a360000461360000052210000162206000130303000ac7340000640360000ced3200008772600006222050002ef2050008d02040001b420500084f204000d1d2060011d52050003033040005312150008a920500028030100028a2040001c92060011db205000e012050000b720400075422500017736100089b260000dde32000002b2230001de6310000ed3310000e036000003e2600000143100003ac3600003f261200000122500017735100001f30100014e2100008ac21500041465000065620400078b3510009082060000363610003722140011223500004e626000049e22400049c320000478340000420350000a1326100058a205000795205000f76221000393206000432215000b8421500042c21400013e35000028a2060006a1350001128205000824351000a3c3400000e73120003cf215000f23350000174651000f652310011bb30200083fa0100013b22600024362300004a2300005712060007ee20500016c3500004083210011fe2050001526540000163120000703020000c1301000d29260000a4e261000f87350000ac73500000963010005082210009b6312000da420600116d26000014f2600004f92060002e3205000255202000ca636000113a31200080c2050004d13500007002050007b5351000c1a3400008902050002c320500001731000097c26100000520200047a205000677340000ecb221000b84216000f412060005603600001b9263000298b020002363300000de2060000ab2260000a12250000fb310000580206000017320000e5d2060008602210009cb36000004621000027e21400016720600008f20500042f2050012e1360000dbb2620003cb350000cbd226000cb930500015e33400078c2150005c8a14000bb2340000026200000a3c350000243b0300038121500006420500047835000064720600005b20300013032400000a200001025206000a6f2160004a82060004c72050009c721600013935100129d3600003b3000000000332000319215000f93360000ae1360000f2336000064f205000037216000ab72600006512510002d5b4100012b2200001442020011693030001e82300000596510004da2210002b12600001472060012eb204000d64205000547a15000c172260002406310002482300004b223100038d2600000523310000206530008e035000038c2600000da26100005135000047f350000883261000015203000784206000fcf2050003d920600037f205000a2220600021c223000105212000d823300003d2260000a81216000028260000aa426000021d360000bb1360000cf236000018e206000d492060007652210005cd2140000581010000723210000703410001622040001c324300009826100105bb21000243b41000aa8203000980320000113350000702312000a222040006d7260000184236000351341000ccc3400009082040002f10000005aa231000d1d205000112360000be5360000e193500003722160001893230012862260006e8b0100057f220000060351000fc9206001085360000088202000945360000c7d2600003273140002d500000092720500124634000043620600005b224000230202000d0c26000031a2040007032030002a9215000f1c3230004572600000973400000c72600004022410001f826000026022100001f342000fe2205000e28260000532205000fee3400001413630000cd7300000682060001812020001eb602000fee360000e1e3420003b135200027621400015e361000104216000e06350000e043600008ad2160010ee3600005392310006bb2250002232140001526340003dd20300011130400025a00000048c6140010732050001f62140002450000002430000001a320100016321000038a204000d492050002c32040000ad2260003b72060004eb2340006d03020002c73400003a430200055020600012836000020c21500020422600093420500020221500001921000020f00000074c2610008ac2140001b520400056f2040001aa2150001a92030001eb00000031d35100032f20500079420600007e3230001113600002873600005502030004aa614000018202000062216000de122600016d30100105ba410004912140002f935100001d2010008496300000ef205000fc82050003cf2160005d8206000c6336000051a351000b4b2630000752600000042030005472140001332100003873600003423600002152420006e223100013132300116b6520009db221000fb42050002c735000015622500079121600014a2050001ea2210005cc2050003d82140000132040002ce203000fde20500099c260000133213000fef3040011fe206000a7a2150007ff2050000d3204000166215000afa26200110d22500069f2610001740000002fe36000122a2050003742240002456030006d03420002a12410002a1243000ec12050000933600001520000007232050000ef225000e8336000089d2060000de2040002302030008732060000fc3600008c4250000160204000cec20600087a2160001b4204000e06360000859b52000cd52060003db234000f522600002da20600010d22500012600000010c215001265206000beb26000003f2150006ae3030006943600007bc2210011ce2050007e7360000a2021400085521600009f2040009b120600007c33100036d340000af523100091a26000053622100108b2060002a5205000f8c65000047a206000a8920500049420500078c214000d456040004953120002ec205000cf63600002302310006513620006002310008fb2040005d02500007902260000cd0000011e52600004632050006e920300033120500069f250000bfe2610000c50000011282060009f7240000c343500006e434000011d20600050634000076c2210004f9205000676360000f6f2160000822060006fa341000dae221000ef62050000ee3500005162130006573620011db2040010bd3400003442150003873400006d0352000ec635000051060400037920500000232000108920500036a360001088230000272360000973261000e03350000327235000067000000bd336000031a21400005900000062220600074e2050000540000003532210002fa205000b1f323000bb9313000e1022100087a21500098d205000fb821500042421600002b225000272350000f6b3500000ad22100020132300116e330000aaf2060010853500000f3a240002cf62100121c350000a9c22100002000000076c2260000513600006b32260000120000003573600007ac2040010952050008a3236
  | 6 => 0x37971500058563100062f6060001cb7050007d636000048f323000150b40000164a620004c131300058ef0400007bb200002766040006197130001242030005b9b5000065820600049e60500014536000027f750000035a300002e92070000bd30200003220500040435000050830300030a1020002c63130000693030001c631300005d6030004b01000003982270006632060003e3403000049a250003f922000010a6130001106210006e46050001681000005b010000018da300001cca5000007d60400038b2040004f733000000410000019cf540006a13230000b63030003042070005fef510000aba030005f86060000ad301000087606000243b020000edb300001b4100000504b400006552050002a661500003870400010920300016860500010a60400066d6630001fea4100019ce3000007da04000540101000268714000542a050000c8f5200010a61600030ae03000364a60000669a61000150a600005f97160005ae2700003be20200066266300002c2100003fd6140005fee420001fba030000af20300026b32300020d2230002ba7020001fb604000192e430002ea20400069210000009460300005820500018ae430001daa2100003860400018730300029920700004ab510005b910000016860600002c610000385b6000007bb300001feb510004b11000006782070001913030006276040004d32030001e0606000141e030006d761400048a33000010a615000004b3000020027300005422300049932100067171400064310000028720700064db300002b2a300005fe1030000c84000001501000001d5b400001646620001e0a21000121323000383616000533203000526b6000025a60500018af40000540614000192f530004c072100053770500056f60400018f20300046461200010e21000027e3230001d5b5000075740400033160300038db4000063c634000755b4000018af530006ab2030003c07040002cc614000141405000159207000383215000290b600007b26040001fbb410003802260000f120200070eb30000192e02000487e43000487f53000520a40000343f010005ff6060001e01000002562300003012320007cbf400003a82210007b460500005c3020003851010007a5f400003b8b600003492320001ef370000273320000062b2000051f60300046020600062f664000224e4200044c7050000d62200002ba6140002c060500031920500056a2060000de7150005f8605000224f5300044a61200009d3300003cdb500006dab600006552300006006060007537040006c070500034070400032d320000145b040002eb726000445250000526a30000035b500001b7a400003ab2700000353600001f9321000051a400006092060000d63200001ce2210001a032100007d20400043a63200027c20700007bb60000035760000670a500006006040003b93030004773600007647040005752700004d01020003fd61500010420500061961400004e21000060220600013f3010005aa2060006c01000005b07160001057050000e6220000487f2100001fa50000627a0500028d61500049ea600006e46040005506050001c327400007b6250005662700001bd3300001ccb500003fd214000522b2100022133000014b205000353237000141e42000311b600003b2100000428614000604a500005b6750000407b300003e3e0400008630100024c206000004b520001b327100017ab3000024b20600000820300019cf210003f1b30000049a040003e3e5200070ea400003b1a0500008770500001d70400045123000060466400019ce510006036630003b160600000a31300059db4000010560400049e66000042d23000034123200001a6030003963230004df3400007751000001056050003d52030002bd6050005fe65100019240000023f206000141f010004b7b3000051fa6000071ab6000029b62600058ee50000192f210002bab600001a22620003c4a60000192e0100009c10500079bb5000042bb600005f8604000141f52000224e2300070ea5000004a6040000e360200064da400002766140001ccb6000023620500002ca500000ab6020004662050000193730005fef3100002b20200002d3010003e3401000573a5000029c32100044f3700000de7050005153030003fd1010002245040002b2a6000010a602000741b40000786a6000022410100011a70400033910400032f2150000113720006ffa6000000f37300018a10000058ee030001b4a510006ce60400018827300008eb40000755a400003c0b500005a010300002ba020005ce20400019e60600040661200043d362000716303000308a400006c0b6000064373400002130300033110000006521000020230200000936000032422700063e6130005ca20600030530400038570400046610000029a71600030e7130005ba10000004db300005856250005f82050004ae715000343e030005d410000010a7040005a650000011c6130005282700006c0704000192e040005941010004c07240007966060006bd2210003182260007a710000026861500018db5000026821000036c1000001e53700004b3221000670a300000212320003ecb50000220b500004e9230000349340000587b400005ad60600050fb600005be207000425350000038b3000024f61400031f3230006f037000031822000040a303000150a400005c87500006001000005c866300055e20600067b10000030e1010007d92070006e42040002afb60000150a410003fc7400003314040001b7b3000034310000006b25100024c2070005fee500002d3a050000c8100000777100000244702000331e020001c9a3000006161300009f32100032c2050006bd205000301330000224e31000521a050003722040005ad60400017a330000196a40000331e030004123600005fb33100023f2070000b12030003c0b6000061ab60000487f2300038371400061971200035f2230003e823000014d33000015aa4200010c2030005b4614000521604000141f3100006161600041d230000678205000243b520001056060006e9b5000043bb600002362060003e77040001013200003c3323000141e010005fef4200044a10000015d2600006927040001057060003c86600000eda600003bf60500034d32300014b27100014a273000742204000466a040005dba600001b32310001fea51000051b5000057a2210001ff3020002241030005fe5020003b110000056fa600002eb22600042870400019cf520006886120003922210006823600005506040003222700004b7b500002d310000044ca600000e1b50000325b4000002a23000032b3500001b53230000e6225000327714000192e5300059d6610001e41010003d760300043bb5000001d702000196b500007cbe400002c53230000616150005f971300017fa05000786b400001332730002c83300006552310005b360500009f2100007d46040001af212000420a610000e361300013022300001b212000504a4000000830300058e1000001dab300000876040001d21000005852250001a13200002ab23100011ca1500019c40300042c20300001db600006511000003f1a5000002b61300010f2300002822030001fba600000fda600001aa60500007522000026a2300000c8e210002a4100000314a300003ec36000014535000067171600029b6200001892060003e3e410000ca3020003e3f5100019240400013cb30000224e53000673f50000257a510005361000001d2206000420614000407a4000040e26000027760500012b3300000ab6010005282030002e036000044c6040007a9a030000862060001aab60000255a5200046620600007b72600051c3030000b43300003df3600007b93300005e5207000150a5000017c2060006fab600003df3500004683210004201000005fb6150004be2360000d032000033f3030006453210005463600003f1a40000056b020002842320005fef530006bb350000573b21000496b300006276050003ce7040001aa61500043971200050a3030005fe50100003870200034f3030001e9a3000027f7600001b633200014836000014140000027760300019c5040004a12210002efa60000097a51000587b30000192e3200051820300054e7600004f3a4000054635000019c101000243b3200002b61500029870500009122000010c27400007bb4000034c2210003e3f230000a52120003c72200006e9b3000079bb600000c8f020001082730002bd6060005dba3000017a3400000ab70300015920500029a216000192505000327604000311b30000737f02000035a500003823030002cc6130005fe505000101273000496b4000019210100011c61200009d23600015ca5000034d30300033150000006f500000331e2100070021000063ea400000fd2610001e4102000150b60000521a040005b9b6000028e205000141e5200014e60600043a1000005b07140000b8a50000611b520000f830300028220600015ca6000063cb6000035f3230000e3a150007d4204000196a50000407b5000040833000046460600025f32100033140300031920700003ba600003ad36100027610000048a236000404a3000006b22300040b30300035f33100002735000037060500038da3000071f3030000c8a210006f9b600003272050003b2b6000039633000048e7050001414040002d360600019ce210005406340001b4b6000053f6340003a134000042060400047e2150007b8b500003707060003cfa600000772200007c86050005be2030003fd7150006e2303000386100000632706000319221000243b62000465b60000350a500000c8e0400016b3400000e126300022440500049e60400001fa60000192e210003953600000c8f430001f620500042070400016cb600005fbb6000028d1000000c8e5300015e10200002c7040001b6207000004b500000d922400047022500016233000066a22500001fb500000712350000b8a100000d82710004b7a30000165207000430b600007e5b40000214330000089370000775b5000004962100003740400050fb4000005e3030007d5b6000072d3030005202500000d02710003d770300049ca60000292b120002eb72400052066100010ea15000325b5000019c1020005b77200003cfb60000757e30000141e2300065822500006321400015b20400043ab210003413300007d127000014460300014c1020001ae21200025220700043aa6100007933000005420300011c615000379210000097a600000e361200019210200014150500010122000012332300023032000022a3700006663030000be21300071e34000019cf4300024d20600003bb6000006170500014110100050f6130000bb2610002cc21000024a216000128207000636203000673e500002cc604000218210000290100000038b6000012820500023a2030001453040000eeb2000047737000004aa5000019ce5000037fa3000013e6600001b81000002fa206000192f540005046610000947030002d96600003db712000407b4000002d2210007143400001486040004543130002d13600002c11000000ac27300039220500013b20700010821300023a2070001e9b6000036d37100075660300055e2720007cc3500000231030003b1a060001d5a4000019ce520004fb6640004076130005363040004066340003603700007d4a040005ca3130000eda500001a12200000161020001fea4000018da400001702060001d4207000292a42000355360000402614000164b510005b832300020d2030005dbb4000011b332000192e03000224f230001813210005fe40300007d6060002b2a500003081000002241050006ea20700009222300012720600026422300012620400064da5000067cb600006f73500001e9b400002c010000036c70400053f7050004657600007e510000013eb50000076b4000011d61600043510000067ca300003e6b6000006170300018b3020005a223200015c632000076b50000224f03000005101000404b5000033f3700002ba70400027d2030005a1a500004d7206000141e3100016520500000110200001a70400051f60400010a7140004e4664000367a4000063e6030004b7a60000788a500003fab600005b676000004da5000043727000029a714000038b50000687b600003bf7360004a03030002a4705000150624000308a610005f810000015a63400007d100000331e53000331f2300019120300011b3310005f96030001d4206000560203000144b2100060c2030004f3b6000015b20500043e3700004da61300043d372000099330000742a0400014320300019cf300000e361500024a37000010c3030003541000003c572100021f3210001aa705000732a600007cbf0300014730300004aa6000005da510001122060000c8e010006052040003dd614000616203000262b50000141103000141e050004102260000c8f5400023c2310001593020000d42020001013400003e6a30000573a4000005720300013ea30000542a060002173400003027500000712710006582050002244030007b623000029d60400008ea500003f1a6100006f1010002efb200000222030005c8a5000038b2030000c85000001773210004253600007a5e5000061910000005b330000392206000141f5400015cb600001d260500013b2050001d5a600002312730007733700003e93200003e3e2300023c330000168706000331f140000e02300004f3b400002afa600006f73030001332230005a1a400004287050000c84020000f33300005b42040000de6040004c26620001f926000063ea600005e920400038671200018da500007a5404000226261000038a510001eb2300005e96050003797160001c730300019c4050002f23300002ba1000002a61000004123700005b0614000794604000127207000548b600005ca2030000522730001262070003ecb030007a5f500004b76630003836150000532210006f9b400002d410000077eb30000548b3000011db300000402030007cc7500007946050001fb2030003f523600016c60500037973500013460500017db5000056f1000001e4105000229220000563303000290a5000061c3030001e0a530000fdb6000003c3030003e350000034ea6000002ca5100001a7020003b26140005dbb3000003bb5000058b321000314b400004ae664000775b6000001fa3000003f22300019cf5000044c60500064da6000038aa400000c8e140000e32160001dc206000327a610004a9663000753b500002cd3600002c06140003fe2030001d5b600006e4a040000e1a510000b72070005ad70500067be0400017020500007d7060001e41030001a12210000b720500036c7310000d4340000604a600001153210003b8a60000354b6000035837000072c2030000c8103000737f030003f1a600003507040007a5f5400011220700049c63400002cb610006bd2070004fba600006c1b500002bd604000302b40000490203000292a1200023021200077d21000032332300072330300067bf040007a5e320003277040001c233000002e2710001b7a6000029b64300041a206000536b5000076e20500002c7020006823720000c7a060003e31000002db360000015310000141f030005f96050000433010000b0102000592330000082b300003c8b4000027e30400067b5000004da71200053760600001c2620006782060001d260400038561200077b2070002f2762000521a0600001fb300000b620600017c2260000302030005cb6050002d121200026b3300003f43030001fe7130003df37000079723500019c1050004a120700017110000021a231000038a600007cca30000281613000241223000526a5000037962400019cf010003b8a5000009c10200002f2300000e9230000192f320001feb4100046660500035470500028936000035e33000059a205000350b5000074661000019e6040000c8e4300000727300032e22100003d2300000eda210000042610003e3504000331f130003d76040000c7a0500001137000019c103000004a30000456303000134b60000511231000082a6000008e612000192f430000eeb5000079460600001a7060001563210004666610001363300006e9b6000046566400036c62400046463400018af4300042c30300010e7150002e03700003021000000c4320000265a4200066c2130004672030001921040003dd1000005b830300024471200038361400015cb5000018a10400017f2050003b53210006ffa500000582060000fa76000029d7040001cab300000c81040005bb3210002244010000032100002473400001f02030006c96040006426040001c12720003eb20500039423500067bf5000019ce400005b71010001e9a600004172600001ec22100039023500019c40200000d343000032207000325b600004b320500057e2050000faa300005fef5000044a6640002d632000001c2600000063030001432320003d770400067bf0300034e6050005fef0200043f7510003ad37100028d7050001ae27100057b2050002053030001924020003c46030000617120005406320001aa10000058d33000042723700006f1020000b01030001ccb3000053675000071a10000049c71400017a76000018a4020002a4706000325a4000029b6210001daa5000027f350000663a040000f532100043966400015ca41000119604000757500000755a5000043aa600000b62070005cfa6000031171600030e7150004c2a500000ab60600015aa310000faa500003a13700006bf70300068b3030005fbb310003cf712000097b610005426060003e3e53000004b2000007ba4000006c2060000552030000c8e54000643a020001cb6040000653210007472350000fda400002ab20300002b7040000ac2230005d462000062f1000007b4606000150a53000076a500006c710000002b100000395370000522a4000047f30300042866200073710000055d2060001d320300009c1030001c9a5000018f223000196b3000068235000019cf020003fc36000012a7120003ddb61000141f2300014b206000651b4000004ab5000059c270000186273000536360000755b600001fb7040002eb6260004d123100029b625000331e1400010930300013b3030003e31040004a9a600005226600005b7501000220b30000559203000141f420003fc35000003bb100002c92600003f72300001aa7030001812300002232210002c07040004176620003132030005ff60400001d6020001b8b3000016860400063c70400030af050001d5100000020301000141104000224e540001f63030006f9b50000367b600006c820300023a3030006372050006ea20500001422300040610000020f22000016f27300040e2500003ff2360007c8a6000034422600016b2310007802300000132010007e5b6000018db4000022c260000367b3000021a2300002503600003e350200035e27300013e260000407663000019330000314b500003ecb6000007ba5000004a100000145b500005fe1000005fb1000000aa23000049e1000005c8b300003fda140007ccb4000010ab010000de1000007c81000005d22210003f8215000144a5000038da4000079b10000002cb3000060ca030001d260600040263400053770600026d2700003fd6160005b7f3100027a6040000c7206000224e5200010a71500019676000006f103000347261000521606000452272000141403000061b600001892070000672300001a410000035537000048e72300011aa63000159272000504b30000402b60000421b600003fd662000222a2000059c22100066d60300018ae2000050fb500003b8b5000002ca610003d7a60000546b60000058302000692b50000097a500004cd3030005b7b5200006c2070003fa6610005cf60400010e6160003282050003c07600002d360400017c20700039e2200004fb60500024f7620000cc2300001aa704000625100000367b50000325b30000224e21000308b410000eeb60000224f4100014e6040001c720300001da510002a6714000364a3000010a101000244b020007b420600019ce4300010e215000712203000105a5300012a6030004a12050006253600000c840500048020300076ea050001b222300001fa2000014f330000504b5000029a6160000c7205000364a400002a471300010a7050004dcb300005fef0300068037000018a500000404a210001f927000008ea300005e9a04000315206000192e540005552600007dc2030000351000007733600000073030000ff320000687b500003f16600000023030006ed2350002af7600003dd664000026203000144a4000046510000004a6120003db66400077020300000b2060002efa6100018ae540005b6b6000018db6000004da400005f8a050003cfb6100011a606000379610000292b520001dab500002ebb410001b8b5000019a204000755a30000673100000385b61000331e040003e3f4100033e30300003861400044a6050001106260004171000001282720006886050004a9b400006321000000a830300005d6250000403030004ae61400073f6040001003210003d7a50000670a6000017db4000012627300002cb600002eb6240005cb100000481232000393203000129a60000123223000031201000421a60000546b400005206600001924010001a4a500001bd3200007e0a6000059db5000007bb10000257b6100033150500038db300006d522500020c3200003b8a4000002c61200017020700020e32100045520300016c6040004cc205000255b620001b8a500003276050000c62200001fba5000001e2310003e3e50000325b200001cb605000224f02000192f030006f1370000522a500000e622600013ca400004c0b500004b32060003c06140003bf63400006b2300002f020600003bb40000526b300006f9a500000ba3020000b9370000104204000673e030001b8a4000003e3030003982060006421000002986030006bd2060002ee20400013b20300049b2230007453400003cdb400005a16030002d46060002c0705000129a30000526a60000343f510004217050002a6a60000292a6200046460400039930300077b20500029d6140005cfa500003b26640000be3200001f93610001ae37000029b725000550a0300000c2300001051000005f96040000a62360001b32030001057040000a421600026420300011c6140001aa6130001652060004e3236000276b600003a76640000573030002c1b400006a522500005a2310003ce7060000962060001057240007a9604000573a6000058d350000522a600006a02030003c4704000737e0400037961300064db500007d42060000fa3600002f73210004583230002c2223000526a40000056a62000430b50000090205000737e0300000b207000756a5000015b2060000046230004d82150006c770400001a604000141e540001196050007426050005b42060002e12720001602200001562250000b01050007d5a30000439b600000fe3400004712230003cf10000003bb20000645370000058221000331e240003fab500004c120600077eb400003e3f530003431030002987040001c9b300001812200006271000005fee400000aba130006c1a600004be20500044732300028e203000302b6000023f303000364a500002c220500029a6140003fd71600074220600061ab300003696230001572200004641000000e03300003dc2700006006050007ccb50000224e4000061e604000386634000428b600004583030003856620002db3700003276060001414010000b010400044a60400062e3230006f9a300002eba2500043d2700005463400002493230001feb400007b4a060003dd6040004391000002c630300013b2040001af3700001122310000b8a3000037f6230005573600003ce7050005b070400067cb5000029d10000011b33000009d23700010f23100007c20600055e20700022eb400000ec340000343504000331105000076a600001fbb500003796640004ab2040001a4a6000002c10000036a23700051c70300054220400003b7400002d3a060004293230007cbf5000063f2700005ff605000343e5000029e2040004222320002afb500000da27300008f3300006c1b600005686040005146060001b4b300002bb2230002f3203000192f010003cf61200003b3400000ca20700013622000001c2500007647120000d32230000e632100013cb600000242320006523030000567020001262050001bc33000007bb5000052b3200001196300005013210002b527300011060400010c31300059d10000072620300025f3700003315010002e82120007733050007ccb3000028c20700036c66400053f60400024f61300035e2230000a532000011c610000367663000097b5000038aa410000e361400030ae5200036462300001f100000192e31000470205000192f51000199373000786b3000017160600015ca51000651b6000074535000024533000061ea600001b320600001db500004da60400048f20600007ba6100012422000011a70300020e37000011c21400033d2310000bc2720003e71000002183210002f33010002e92060000003010006ce1000005b6b400000ab6050002801000003027400002ed32100034e6340000617150002942730004852050000702030004bc313000076b60000430b400002722050004d123200036cb600002002200003342270003a92700005db36000006fa520007d4a06000407b6000015920600030a1030001dab400003b120400062fa02000112205000343651000405b5000065523600007123200010f223000281b600002d32050001feb600000ce204000126203000520a600005aa205000097b200000de6050000b8b6000001fb600001abb0100019c5000004c7232000061604000129a200000d2b6000053f7040005b3603000192f4200037e270000062a51000619705000343f310000611010005fb73100009827300029aa1500013462100067be5000048750000006f10500071e3230005e72030006f53030006272060006007040000eda3000056f63400010f22000011c10100001a60500032b330000158310000049202000345a2100030a5040003cfa610003db704000487e0500008f272000224e500004aeb610006aa27000008b26000014d340000298703000439b50000150b5000030ae0500016232300009470400002e2260005cb60400015ab520004752260007cb100000106b60000141e0200027aa600007b4204000331f530001bc220000602203000603b5000054e1000003df2320003e6a5000036cb5000061aa30000404b300004c6303000308a410003922070001b52030000e36160000d2b200004f3b500006daa600006b4a200007cb5000007a5500000007233000145b6000062e30300000321100013cb40000280b600005a6f01000298b6000012a70400021a34000021a330000141e210003b9313000141f510003062260000e321400040c2050001083030003042360007bd7030003146630000112200004f937200030123700000f20400024a3500004ae10000022123100012c30100076e60400000f30300015b3030006ff10000077570400061c323000670a4000024c2730000617040003116130005b634000024922300043620400000d2030000093100006af37000017aa300006c4207000292a020007d0a400004512370002212320007b2a500002503700000ab60300076e6050000662730005ff70600001fa51000340a600002e832000067410100007ba600003856140005fee030000c8403000051b6000017a36000021a2230002252050003f16500005b460500042720500027c20600003430200019ea060001aa71300012a60400030af310006c976100037fa600000ca206000405b400000d2b3000004db600000d210000026a220000141f430000e31010002f266400034e7320002302710001f92300002ef6610002741000000cc33000030d303000343502000196a60000680360000148b600000393300001aa6040000502210001c330300043f0000002747160000b62050005d46300004db371000035b10000546b5000007210100013460300000b30300004b2610001fb66000008021000003ba4000042d2360000ae22300002736000041520500029d6020001dab600005fb70500035f3300002d121600017ab4000043bb300001b32070003062060005b7f51000331f2400037fb500000dd230000192f41000487e030000ce3030005b74050005e822500079660400002b6060001b4b4000050a2030000b222000003c2730006daa500001312020000692230000fab300003315040003cd10000037fb300003fab4000058a3500002d46640005461000002d366200038a100000651b510001af3300003262700002f272500014a3210000e933000017f605000134604000741b3000033e3230001f62040000c8e5200058736000036776000008ea600002c966200030ae0400002f2230001e9a5000015cb200005c8b600000c8f030007d5a6000022450200036b3210000582070000761000001663700003a7634000292b0200028d605000045321000035b600002c16620002c063200002c7120002b2b3000024f6050001716050001f32040002bd6340007cca60000343f530002ba6620005a1a600007b4a0400071aa61000737f050002447160006ff60400016c732000086221000257a4100049b2310003435010002b66310004b32070007993700001042030000bf22100020e3710006823700002b26630005b7e2400013d21000001d71200029323100002cb5100030af520003b12050000b8b50000255a420000f13020000db203000490303000259102000742a0600024fb61000786a4000049c10000028c2370005b420500002ca60000222a300001fd2730002a666300023c2320001e320500043970400010a60300056860500006161000030a502000421b61000520a500004a12060001f522300001db3100029d6340004000000004a435000034350500012a70300004ab600000983040002c1b6000056f7350003866140000c8e510003873030003cfb310005b7f20000292b6200010f3500005a6e420005ac21400033150300004960400059db600006582070002a660300015621000006c20500009220300011d1000003c01000003f32060001a4b410003fcb600001f93710005b7f5400019636000029066400010a605000224f51000466a0200002e22000028d634000271226000364b400000982310002cd305000737f040005a22350003796340004c0730000141f410002b8207000192e4200061ab5000001c10100055d2030001df2720004b7a400000e3a160003cc2040004b7b6000013eb3000048b34000028166200028066100029a71500059821400003f32100006b2200001c02050002ef1000000c8e130003b8b400007d5a50000224e4300071a714000196b400000b4350000192a0100028160500027a66300017a7500004217130000ce3130002c835000037fa4000005c20200055e2050006327040002776340002766320001b93020002746140003553230000fa7400000b8a600005183030002cb3240000612100000c53630000616050002d3a040003af32300010562300036c63400026d2600006197040001686020000dea300000c77040007961000007d5b500000091020005d4a600007a76060000cd10100025623200043aa4100068922100078625000012a71500024a36000013eb40000224102000192f040005dd303000087a040001be2730002b66040006c820500025422600017f60300011d71500007b6240001573300006803050004066050003ec3030003fcb4000025121500056932100004da3000004724000030a50100024f20500025975000015230300019020300025a10000000e3030000af323000302b500001b12720000c8f240003242260002587260006ce2600000031000002776060000fab100004047500005b4a040005d5262000487e010001ac26100008ea4000011a72400003d2200000f71010004871000002b660500078a30300015320300028930500031822100005b2300001c9a400001d73020003277050006ab2040000e16040006272040003e6b3000030eb500002986040001d330300016d20300070ea3000019ea0400024f6630004382320004543030003bf70400001da60000281a60000262b40000192f02000487f0300049c6040003e6a6000034123000010e615000526620000141e0400015ab410005152030000a11010000b8b400006dab300001a460400039320600015a610000625b6000043ab600000f82030003e532100038f2030003271000005686060001cca300002a02700000c530300050d2300007cbe50000134704000106705000141f04000794100000173226000692614000049a02000189271000466a0500007d70400046732300023f2030003442050001d4205000520650000141e430003a42050003842050003172310005b71000002b2b400002f27300001a4a030005a6f310007b42050002a67030002212360002493500006436040006453600005a6e51000420a50000364b50000062b5000019250000020520300028d71400037d2030006046040006c420500039920600000b2040003c826000030a100000119b600003e6a4000022e6210003942060001762730002d460400024f72400016b23200034340300011a6050000102000005a71010000e371600037b370000170272000737f4300027c27200071a7040001862320001925030004051000001863300003816060000edb60000220a50000087a050005ec207000370606000224651000561370000536b0400020f3200002b2a4000002423000000822000041a20700058ee020001b77120002f2b30000082b5000067a20600001a602000220623000000200000087605000213215000737f540001642620006197060000f62200003c330300006c36300015622000047437000076030300002430400027932300012a7050000e621000006b3730003632050003314050002747150003fc3400000ef30200015f2600001472070000e17120000de7320000872040007371050001bd2120005af60300030235000013ca5000035c225000417b4000018db30000230330000404b6000015c66000020a2060006fab300002672720001623730001522030001d2a040004666060000d92050001b23300006d760400001fa610003b2b5000015327300077760600019cf5100054e704000236203000141100000526b4000058a27300002ca30000274605000522a300001d83700000c8f2300013020500044c6150003867040005872620005f820600015836100000a3030005fb704000305323000192e050002403010003972030005f82040004876030000a53300003622050005a610000036e3210004e471400030e70400019c40000019ce420001f62070000482200005112360007e06030006b3604000737403000198321000222a4000000e223000385b5000001a705000420b600001d836000026f30200035220600004336100013722300025a60400048ea0400012b23100005d62400003923200039820500004db4000034a20400003031000046670600002f310000192e520006fd61600043561600010e6100001ab10300067ca5000019d3300002b82050001fe66200018ae520002f92130003db1000001fb66100002530100057027400039a20300062576000018823000053a30300032573000030a403000298a6000010e6120003bf60400074260600024471400001da5000070eb6000023d22000005a2230003450000000fa7500004c26040003c8a500002cb3600002c9b6100011c21000006733000007da0300029a215000035b300001941030001415020006daa3000007b10000013cb50000192103000311b500006892070000de61400026d2210003cfb40000051b400002a660400042161300002736200077760500024b20300078665000003e20300055060600067f30300018a1030005a6f53000054303000224f430007a5e4000008e7140003380000004e46160001c9b4000001d10000038670500055227300061aa4000027a60500008720500009132000000c31000019c5030001072060004d82100001da62300009471200071337000040c20700063c10000070eb40000520b600003706040001102200007b4a050001d26310002245030001fe1000006cb203000466a0600030276000077eb500005b230300032420500073260400025a70600019250400029d7050007e5b500003212050004e46150006fab500001cc6610000f92060001cb6340000c7a04000004b400002747050000e1a630000f622600018a5040005a64040000ab100000192f0500028c230000319225000109323000420b5000029ba2100000d3230000f22210006892060007e260400006321000043ab5000076a6150000063730000c8e2400067a205000257b3100046d6040005342740004d12360004ae6050000223230001967500003532320000fa340000526b500001cca600001b86630001b76620004646050000c8f040006c770600007d7350002447300001b46620003cdb600004f3b3000056d270000520b4000049e260000343e410002f620500052b2730003122040000273700006f820300007671300002ca310004453030006f9a4000049b2300001caa4000015e1030001aa6620004aea0200019120700070eb500004c723600062f6050002baa60000141e5300064db600002d36050002c9a500005a6e230001a46610002cd37000058e40200075310000004521000010ea1400019e66400003d33000062c2200005dbb5000019c65100001da610003b1206000257a6100044aa600003042040002efb400003fa1000001947500002a67050006e4206000496a600001af32000001a20300006a73500042110100002b60200018e22100019666200076e603000331e130002cb3210000c8e50000224f5200013ea5000051f26000051226200014c10300012b2320005a610100002c6140000d32060000de7040005c8b400007b53200000f1372000004a500004a9a400001fe71200018d61300022450100011c7150005232200006652100000617130006c1b4000014110200074521400024a2150004b52350006df27300049c6300007d0a60000038a500005c8a400001b7a310000b422300001d61400002423100014d22000053d3700002ea20600006a7210000ac203000192f31000466204000753b600004216050001c973000058ee4100078626000053760300032422100002b60400001fb400004732050001f63230005cf61200010570300015aa520002f020300030af040007d5b400003fcb500002686100002245050004b7a500000c7604000741b6000017a6610005a6f5000019e20600001aa0300040610100026620300058e50000019c1000002686120001415040004a523400015aa4100058e1030004a223500030a5000005146040003373030001716340007571000000ae2060004f830300077b2060000131020001e062300016c6340003c46140002621000007c630300061e1000005aa20700016b330000082a400000ce3230005dba50000224e030001f63130002d13300000f43020003fc10000028937000058735000017f7040003c46050005ff10000016866400037e3720000b8b300006e41000000ec323000603b300002563500001532050003851000001646630001487050005a6e3100015120600030ae410000c537300062570400030ea500002a92040001d120500079937100025a6060000b52700001172030003dd70500067a2260004e12620007a5f300002c53030005ec2050007776040002af3600003b86140007b2a6000015c66100015cb30000220a3000014320400043a7350001bb2730003ec22400069f2030000be33000002c73500042170400054220500019e1000003a52210004272040007033030003cfb41000788b600002952050000a62700001382050000c850100051460500046020700028160300006d2200007b21000001af2710004d72740002bd0000000bc22000001f7350001243230000af37300014c6520001a92610006c42060005a610300009e2600005a6e500006fab4000074260400042871300076470600014863400019cf420000792500002b600000022eb5000054676000014566400058ee130000e37150002b20000001e9b300005a832100014466300015ea210003583720000fda3000028230300040836000064db400003ce61600013e66300000822300029920500054210000061aa600000c8e0300019c50200062b2040003ee33000029d606000311b40000192f5200033140000008c3020004217150000ea2200000c76050002752050002446140005467500000eb320000404b4000019c621000134663000141f210004ed360000627a0600053676000019d323000121206000308a6000004db200001925020004ae7050003ce6130001003700007b8704000035a400003a42060005a6f0400000832300051cb030002872060005063030001296620000842700004d123000004a60200058e1010000c720400017a3500000802710000df22000041a20500008eb3000018d7140000aba520003dbb600003c460400078b20500011ca140001363400005a6e530000c8f530006e03030004572230000af3030005736030005b070500026620400026420400022eb600001003600007be270000402705000504a500002602250004ae60600011c616000290b5000028100000028000000000620100061aa500005b4a060001f922000016c1000000deb610000483400001fb2600006e420500073210000011d63400008e1000000142200003ce61500071a70500066da60000276705000607205000308b600000c770600011d70200002b60300011c6620000fa3500000212030002777040006d7a5000012434000029c22000005520600025f3600001196310001dc2050005b610000012820600040a2030006ce6600001687140001feb6100073260500058ee5100004922500019ea05000504a300003c8a400006a63100001b122000065c27300026800000019c50100010e66200006c3730002412050000dd2200000611000004673130000c810100048b3030000183030005db76000016461300006b32300004721000016ca600001d2a0500051fa510002a46060003816050001d332300034420700019cf4000010663400029d60500008830200009470500017d100000259000000102623000281b610000fd760000341304000403230000504b60000688a6000004f32300064da3000070d35000011d70400028f2200000cb37000079b36000042930300030af030000fd6610004de75000042223500019c50500061ab40000314a40000786a300001e5360000343f540000fa66100002433000011a604000141f5300024c20500020034000027ab6000024b20500045632300001e2230005d4a5000010e7140000abb620000c8502000420a600000c23020005b46060007432030007e06040001b93300000cb36000014150300029860500055010000078666000010610000014470300063ea500001b7b6000023f20500063627000001d604000004a610000ee612000496b600006d7a6000078b2060006f03600000ed6230003ad3700000e3a14000331e050001162300002ba6040002c9a0300040c20600017aa6000045933000004337100011062000015c26000013127200019e204000097b600000e361000009c1040001b8b4000014720400059935000058ef030000ce20500033522000073f6050004a9b300002a67040003c4715000786a500005a640500046626100053f7060006c1a30000755b30000277705000106a6000003c2310006f93600000e16630000573230007966050000eea200002182210001b7a500000de6640002d320600068922500067a2070004812300004582030007a76050003c47050007453700003e3f04000417a600000c220600047730300006210000049f3700001cb1000001163130005212050001d12060004a820700056d2600004653600000062060003b87150004da6030003816040000d26640000e130200001927000010432300021e20500002737200073f6060000083100001aa61200010c32500010ea160001e0b5100005a230000119a6000015a7300005fb3600000c86530002b822100046570400010210000000d303000737e050000c76610003242060001d5b2100003ba3000006171600058e4050002522040000ac206000548b50000340b600005d4604000280a410004ae6040004c320300023c2300007b81000000c8f130000c6230000757e4000011127300048237000014150100000e203000007270000082a500003492300002241000000b866300024a21700050d2320007a9605000340616000420a510001b8b600007ccb600001457040002c437300029b221000343e04000788a600003cfa4100022123000043727400006f1040003ce1000001f72040003f1a300002b820600009460400011c7160003e6b400002b2b6000000d3730002f262400070ea600000ad22100003ba50000026303000406a60000673f4000015c1000005062030003811000000063230004d42300003e3f0200011970400034e63500028632100023a2040002543300005ac210000281604000343f500003c1303000536b600002b33610003db70500076e60600042a274000148704000276b610005367040000f82730000c8f01000520a300005f960600049b35000001a7030005a6f23000537604000420b310005b67400003252130005a61050006c93610002cca510002817040003406150002c9a600002ccb610000976340000b7206000094613000756a600000e170200040660400060cb62000788a3000007ba410004874020005a22360001b7a3000009a3030000172010002bd10000008e6630001b63030000b62030005d62700001e0605000542a0400028db6000004da6000021634000030234000002b7160005b635000059821500007a2070006886040001cb70400008761400001924000067c36000013ea600001403700005da3600002afa4000008eb6000009ca200003e770600030e6150002907040005cf1000000faa6000030ae510005c8b500007d5b300000836620000c63210002b660600058ef410000826230005982100001ccb4000040d27300058e1050005ec2060000c760600046020500079b760000692b6000030863200006e2070000deb60000308b400002a66050003506030000012010004c21000007a9a6000043ab40000035b400004da60500007d6320001d2204000435706000144b40000487e410000c4230000757e5000030e61600058ef2400000a20300030a1050004b7b40000082b40000560205000076612000268614000314b600002746040002746060001027030006f9b30000268616000244b63000087a0600058622600072e3210004875050002c061500058e1020003c036000011d7050003f1b5000002c10100038ab500004211000004871030001e07050000c85040002b66300000d26140006e4a060001a46600005212040005737030003dc20300008f2200004cc2210000d4302000687b400000023100000e22120000572040003fa26100006a634000627a040001992050001fb1000002e92050000be22000037fb6000004db500001b620400012d3210003c4b6000015b2030000b727100017db6000011e24000010b2300004673030003253300000ce2030002c32030000b6273000757f5000008eb500005b460400054e36000004822600006263000063cb500000616120002cb35000058a3600003e6b5000004f2030000fdb2000036d22100005d6640003086350001b4000000262b6000014e60500001a100000673f030007d420500010e21400042161000003220600058e40100038022400067cb3000021423000003e20500019635000003c20600030e10000001fa400000566630000516620001ab0000000dd33000056810000051fa5000019a2050002b610000004d66300049ca50000673e2300010d371000673f530001a400000004a664000417a40000150b5100058ef5000001e3030003ec703000056302000097704000327a050000466120005912700005a430300011d614000761205000788b3000027a6030002992060005b4a050004176600002816140000d2a600000fda50000386706000352203000487e1300019400000051410000012b230000141402000487f0400003b6230000976140004fb6040000fd3600005c13030005933500000d32030002473230002393710000e420300007b723000786b600000c8f51000220b600007542060005c8350000038662000546a5300001f23000067be030003f42030000f53710000c850300073f10000016b23000027710000002230300012a614000435704000755b5000003566200001e2060003c8a300003b023000002b706000037f30000004a4000024a320000673f410001aab610003532350006a522000002c63400002b6120000e62210006272050006c1b3000005530300048710100058776000017a0000001173030003f1260000314b3000043bb400002777060006c07350000c850500000a2210007b410000008a330000343e4300034420600062627000062323000055d23200001925000016870400013ca60000526a520002c1b5000010670200008720600002b70500001f63000046570500001d66400034123100007d612000406b0100024a3400001652040000ae20300001a631000487f5200024f6230002747060003af2740005b4100000061a600007d46060000fab600007632030003d7712000110a200004a9a3000019ce3100029d7160001680000002245000003b16050002e035000046d6120006e9b400000946060000842210003bf6060005c8a6000038ab6000005e2030001b4b5000011ab610001472030002163730001aa71400015b2070004a82050007262060006e460600030a40500015e00000000b2030000d037000015622100000720300027c2050007d4a0500032f21300042161500010a61200006a614000132205000741b500000046610001cf3400002d736000035460500005a2730000511000006426050001c933000044c6030001242230007d06030001d835000010e716000165203000343f040002cc610000055223000501226000062b300002bb20300014c000000062b400003ec7600003ad3600002063730005aa2250004b1b5000067cb400000ec2300000edb500007cbe030000de6340003fc76000013b2060000c520300038db500006e4a0500019e6050000291010000303030004fc2260001c9b500001410000007e2a600003182250000566130000871000004de760000603b4000013e0000002afb3000013c00000022eb30000057313000325a200007566040000ad3710004a9a500001e060400010c3230005f8a06000379614000788b4000040661300015a102000082a210006c062400042b7040003fc7500005f8a0400045e2700005fef4000001b10000053327000003a27200009d2310002d3204000255b420003183200000dea60000451232000331f040007e2a500001e0a0400062f604000127205000126206000038100000259104000144b6000003871200012a0000005a6e0300030ae4300019d3400000121000006c7705000587b500004c1303000280b40000496b500005af10000058ee040001142040006f62240002c07160005ce20300013220300039933100051c70400011020400067b72400058e4030006bb3600006dab4000035470400067bf130001e9b500000c7100000244613000035612000141f0500002c7140003dd70400011c215000331f0500042b605000104206000308b500003c7321000673f4300073750000046da600006327050005426050001716040006b23030000fe3300001d12070000ab70600014510000002427300000f3420005dbb6000003923000015ab4200030af5300002b71400011c00000002022100002f3500007a91000001a4704000343e51000408320000788b5000029b74600015ca4000024461600054220600068810000001427200043570500011a000000673e400002eb2240004d1237000061702000112204000141e41000056b120000132600003ce7120007a02030004a9b600005b36040003982070003b92030000c8401000757f300002c9b600000f0204000212203000327a31000145760000110000000350a600006dab500006276060006f97600007e0a5000010e0000002402420001892050000712360004db27000012a60500008e6130002ad3030001b6373000421a6100010a0000005cb6060000faa400004f62700001b23230000ca205000102605000082b600001c9a600003e77050001050000002213500003391010000d5303000383a1500024461500037fa5000002120100077eb600003e3f500001106240004e530300017c20500043010000050fb3000014150000019e2050000d26040000632150000182010006d760300038ab400002c1a5100017ab500000e42040000e221400058ee520006bf1000000fa000000327b510007a760400074210000013eb600002003200003ec1000001feb500000022130003673600001c9b600001e020400013d32100009460500067b613000062b6000028da600003701000007c82600004b52370004e62600005e520500053f10000014e70500015aa51000243a4200015ab61000406a6100000a20100077761400005db50000370a030002eb6250000753200002c9a400000ed000000119100000367b400000fa7300006ce6050003401000003e3e3100054a2250004272320000fab50000220b4000024a330000082a300002303700006c1a5000069b20600032c3030000e3215000548b40000292b4200009d2300007d920500067be1400069430300015ab630003b8b300006c1a400007422050005212060007c860400038da2000075da0400029da210004a523600046d1000004217120004d32700001cb6060002afb400004cc2070007a51000000e3000000695205000673e410004473030003cfa4000078d20300014e1000000edb400000b8a40000216241000786b5000030ae0100057b223000062a600006257050000046240000333030003ad30500069730300058ee5400027760400001e20300072927000010e21600011d7060006ea206000364b30000265b30000354a6000001820300017ab600003e310300078f203000417a5000030c2740001e53500001d220500007d6310002b2b50000487f4100036c7300000d20000000ab2030001b8612000243b420000af2050004c010200057030300028e20400054eb5000067ca600005c43400000ab6040000c80000005ad6030000c70000003a42070003e3f52000487f2400058ee43000141f020004067140001aa6140002fa27300009d2040002822040005433300002436120003dba610004812360006e7230000343f520004c2a600000b62040004871020002ef26100014720500019cf530000ab705000292a520005b63600004dcb62000276a6000066271200006a63100016c7050003042030000b80000004c13230005ff71600064360500034350000046da5000061e6050005fe5000005703500006602030000b000000001832300024fa050000616140004a9b500005e520600011a10000014d3730003bf7050002a47040000ab0000001b7b5000070220300030eb6000034340400002cb310001473230004da6060000e62270000d27040001b7b400000a92200004b1b600003ddb600006602050005b3a60000280b5000066d60400057c3630004a227000061e61200048f204000340705000331f030000192300001933700004874010001e9a4000012a60600009c000000587b60000062a4000054674000051f7040005376050003f12500000970000000a93200005ad605000603b600005343030000940000005b7f01000220a60000521605000035a600006f9a6000066da5000011a7060001d2a060005211000002c91000007c8660000487f05000370a31000224f4000012e3710002cb2730000c8e2300022440400003420200064c2050004562030002c0706000504a6000078b20700007d60500009710000002b605000536350000343f0200040270400015cb400005af60600073920300023d3200002522050005d4735000343e3200034e71400008700000030d2030001003500002ba7050002bf22100019ce4100024d20400058a3700007cca4000010e1010001ab1050001aa1010004a820600001db1000017a73000008200000028da61000354a610006c01010002d46050004543230003eb20700010c20500010c204000343101000364b60000105621000651b50000648102000642606000192e5100008a23000030ae53000522260000643a6000002c6320000fab4000064b27000005e20600013ea4000019c10400001fb2000005a3300006b510300016a37000047020700039420400007b0000001ae33000011b37300023a20500018d61200017da50000220a400005a6e040002a32620001d2704000004a6000068920500074536000015ab31000196b600001941040006ff664000788a400000542050000e23400002eba2600001f63200006c2040001921050007d5a40000604100000325a300001163720005dba4000042b100000224f540004cc22500007d70500028110000022ea4000040821600011336100004920400006f00000030236000038db200000497260007d41000002a537000003bb300006c52210000f53700007a16030000e1b0200064137100004960300009d2320004cc20600006a00000048e60300014e7060007a5e3000030a404000757f4000037fb400000aa3300001bc2300004222360003eb20600054260400009833000034e604000343f0300040273000036972300045c2700005b970400006200000006100000041a22600028026100014810000028d70400067bf53000405b6000005d000000687b300002efb600001a42600005793030004fb1000004281000005b6b500002efb50000350703000257b5100045527000043ba3000030e7140003212060006da66300046660400011970500018d615000056000000224f42000487e0400005100000003022300001a6060000cb350000255b520003242070004d530300030620700035461500011c714000331e0100067be2400004d0000002c33030007d92060005a6f03000110a0400030620500001db3000004900000006b33000030ae320000022030006ce6610002767040006142700005103630003e3e0300067c7600006cea6000042c20500017aa500006c172000066360300039a30300071334100034e61200002120500070423000030a50500015e10500029d7150000e937300036910200010a10000003b00000066360600030a101000417b500003122050002793030004df323000018204000051a500002cb37000040210000003800000000431000038371500030ea600001b32050003b160400010a60600079b704000487e5200058775000056f6050006b4b200000712370006f03050007252200001717060000350000003391030005407150005e42040005fd26000014c1040001aa7150007d0a5000029aa1600035530300017a74000000a20400002c000000004b600005c8a300006437360002502740000fa3300000632160000d13610000c77050003cfb5000052026000054eb600005ba60300017aa400004852030001b4a500003bf1000004874030003ce71500067b5010003e3f4300076470500001f0000001457500007d460500067ca4000001d0000003e3a21000755a600007cca500004182700003b1a040004207120002c060400001a0000005e72700002d62200007b8b600002ea2070000c23730003df236000062a500003c8a600007641000005b07060006fc7030007b46040003e3f240000ba37200000b2050000d2b500003192060003493300003e3f030000143200002c966000019c4040003696240002d735000030ae2100010e61300002cb500004de3500005fb7600003e31020000c8f50000224f310003ce10100033c210000742a050001067040001f62030003cda63000224f50000224e5100007030300022e2210000e37140007e210000034e1000006daa4000010b33000013c612000004000000192405000673500000144a600000aa3230001487600003b270400015ab6200051f6600000d0230000470206000687663
  | 7 => 0x9405000013a60000017f4300000f750000013b40000000f6000000eb4000000840500001710400000ff2000000af54000005e6300001de4000001df50000018404000014f20000023e20000000100000010703000004e51000010e3100002cf03000004b3000000df3100000510600000de2100001b100000027204000004105000029726000018703000017402000003e62000013406000020e0300001240600000fe41000016f5400002ae0300000cf13000022f30000009e43000000400000003615000004e6000000ce63000010604000010103000008f6500000f505000020706000003106000000b3000000f103000024f50000016f15000008e4200002ce03000015f54000007725000003616000009f40000005621000029b60000010f5200000820300000aa6100001df60000004f40000009f5300000bf21000020f05000015f6500000be5100000050000000ca5000001140600000fe60000015106000008f52000018b60000007402000029b40000014f14000010e6300000361400000ee5100000af3200000371000000ef63000006405000031f0400000ae62000016404000025100000014f5100000f100000002f64000022f5000001410500000fe13000013f23000012f43000013106000003a40000012106000015404000008f05000000f3000000a710000021f4000000cb60000022b2100000860400000e40400002ce0400002ae05000013f42000012f54000018e60000006b30000007f62000000b5200001310400002aa03000012105000006a41000007e5400000de6400001840000002a606000006f6500001440400000df23000006e43000011f41000011106000009f2100000ee1300000ff5200000940000000ce24000005406000031203000003b4000001410000000cf61000031604000004405000011f24000017e5400000e505000007f24000002e52000008f3100001340300001240300000e10200000d405000008e6100000910000002a50000000a713000006f53000005705000006a4000000fe61000016b6000000210500000ea5100000340600000c40500001740000000bf52000010406000012260000001f5300000af3000000ee20000005f26000013b5000000de4300001140100000df0500001de6000000ae54000004f65000007e60000005e51000013f3000000b403000016e6000000af6300000d506000003f20000004e43000004b6100000ce4100001ae3000000ee32000016e61000003f16000015e0600000c50200001b60500000c103000013e50000005f61000003e5400000a500000015e16000007e05000004f5300000e613000016403000007f1300001f100000007e63000008e0600000e10300002461000000b504000001e40000000f62000006f1200000b101000010f43000006e62000003f64000000b2100001010600002c704000015403000008a05000009e5300002272100000aa2000001010000000ef54000014e6500002762300000ae4300000de31000001104000010f24000015e0400000ce40000024e2000000f406000008e5200000a50500001bf0500001bf03000004a6000000a712000008f6300000a10200000ce1300000d70300000be1000000ee63000014403000013e54000012e2500000940400000df0600000d103000023f1000002810000002be04000007a21000004b40000014f60000008404000016400000012e6000000240500000be21000010403000006a51000028703000000e51000013f1000000df6500001240100000f760000005f4300002b606000005e23000004f60000031f06000015e26000004f2100000d100000020605000009e32000004e61000007f60000011e50000023e4000001be0600000010500000cf25000011e52000010e5000002375000000950500001876000000ae3200000de23000015400000028e60000008e2300000426100000b102000003f3200000af40000003e1200001be0400000ff4100000f106000008505000014e25000002f6500001140300000ce61000004b3100000bf43000007e24000002e4000000ff24000007f6100000a103000014e26000016500000006e5300000a613000006f61000013e64000012e6500000d60400000be5200000af51000012a21000002f5000000740500000e406000013e65000012e6200002af05000000b50000024a30000009e21000014400000001404000006404000018e0300000ff10000025e4000000ae63000008e31000011e62000012100000020205000008f03000024f30000020f04000013e62000012e64000007e4100000910200001d260000003f50000031a03000003b20000005e61000011e65000024b40000007502000006e31000031e04000010660000005f24000007103000004e5300000810300000d402000009f54000022a32000010e52000004f62000006505000001f54000013400000012e4100001240000000610200001ce10000031f0500001fb21000001e32000008f5400000c406000000f50000003e6400002d603000000405000005405000011e64000013100000003f1300000ef1300001040100000e10600001f623000004404000031400000004e40000002f32000029b5000001470300000ff50000002e6200000cf0300000eb3000000ef4100002d604000001f42000008e6300000b405000011e43000029f30000011f5300000e104000003405000029e50000020606000007e13000005e14000028b50000004e32000006e12000005506000000f65000011e6000000a406000005103000008705000006f20000014a5000000450500000df43000000e24000003712000004101000003f30000030b5000000e403000003e43000006b51000015100000007a6000001140000000cf4000000df54000010e6200000cf41000030f6500000c106000028623000003506000006e6000000610100000fe5200001672100000d105000003102000007f25000000f5400000cf54000010e6500002ff54000028704000024a40000006f5400000c105000028b60000030b6000002a20400000e71300000f40300000760500000b105000004b60000010b50000007e61000001f10000006e3000001ce40000005e43000001e5000000d40300000eb41000004e21000010e64000006e6100002df0600000b103000003f6000001472500000840600000af43000015f04000027f0500001f72100000a10600000cf10000002e50000015f03000030400000002f63000003e3200000510400001d10000000ee3000000af14000010e4100000ce03000010f5100000410200001470400000a101000006f60000015f0600002461200000fb40000005f6500000b402000002404000022b60000004f5400000fe6200002010000000310300000af50000000f31000000e61000012e03000005e2400000fe65000012e05000010f23000003f6500000a403000029e4000000ae30000009f32000014604000004e62000000261000000a30000015f05000007b60000003b5000000ee54000002e03000008606000009f43000008f23000024b6000000810600001ae5000002af04000002505000003e1300000910400000820500000740600000fe64000002102000008f4200000ab3000001ca10000015e0300000e40200002b60300000ef2000000640600002ef65000027500000008104000001e42000001f5100001150000001da2100000be2000000fe4300000ff5300000940200001de0300000f35000000de65000027e04000006e20000000e30000000b20000029f60000004a40000008403000020623000025e0300000ce25000027e03000025f40000002e3200000d40100002df26000011e0300000ff2100002cf62000029f4000000ee64000024e1000000540200002ee02000007f4100000c403000003b30000004610000007106000000e54000030b3000000be4300000af20000001e21000004406000000f63000008e0500000d705000010400000006f3100000210300002fe2000000ee6500000610600000ce60000007f54000001504000010f0400002bf65000001100000028721000007105000006f43000003500000023e1000000b40100000bf10000002f5400000ae51000000f20000006104000025b6000000ee6100000fa60000022e3000002de1300000de2500002ae0600000ef1000000ea2000002ff30000009e2000000a402000002e6300002ce53000011704000007401000027a0400002d606000007e0300000ee4000002cf04000024b6100000ce6500000de0300000de26000003b6000000ca4000000ee12000000e4300000ef5200001572100000650000002c105000005f14000016b21000003714000001e1000000050500001b62100000ce62000004f3200000072100000950000002be23000000101000004106000006b20000008703000024b2000000ab40000005f51000006610000009e5400000be5300000de24000007e04000004f43000005105000024714000003f4300000d706000003101000004104000008e5400000ff23000006a6000001ce5000002af6400000110100000be5400000ef43000029f2500000ce64000009f10000003f5400000ae6100002210000000de4100000df61000008e03000023f20000030f50000001f43000003105000008401000018704000005404000018f0500000ae6500000ce4300000cf2300000ea61000004402000006a30000000e3100000e71000002be06000001e5100002e40000000be30000030f6000000240600000340300000df53000014f5000000e61200000bf4100000ae6400001ba0500002ae5100002fe3000000010300000af10000029e6100000062300000cf51000016623000018500000006b6000001ff0300002a105000000f5200002910600000ae4200002550000000af52000007e25000008e6400001562300002d40100000f400000006e5400002af0600000bf32000006f4000002c405000016f05000008e65000000e63000016f0400000740300000ef42000022b40000028f65000014623000006402000027f2500001af5000000af1300002b402000002f0300000210600001ce2000002b10000001ae40000008e6200002d400000007f04000002f40000009e31000009f5100002cf6500002cb50000001405000006e50000026f6000000210400002c100000020f0600002de0300002c400000008e21000005e65000013e40000008f51000011f50000004e54000015e0500000c70300000df5100001fb40000007e6500002de0400000ae4000002bf6200002ff50000006a2000000ef50000028e2300000762100002be51000005403000006e64000025f64000009f4200000cf53000002403000003e65000027e63000031f03000007e6200000f360000004500000024f65000004f50000024614000014e60000008f43000023f53000006e6500002710600000de0600000361000002b400000000406000003402000026e5200000ee4300000bf3100002a40500002ce60000021f20000029406000007e64000027f03000013f60000016f0300000cb40000001f2100000110500000a610000026105000028500000006e6300002570300001860500001fb60000006f10000001f3200000af1200002bf03000007e43000028f03000030f30000007f23000005e25000001103000025e53000004e64000008621000006e32000006f52000022f64000024e12000010e0300002af65000004a5100000de53000005e2600002510500000ab50000029f26000025b50000021e3000002ae43000004e65000005f04000029e5400000bf4000000de0500000da21000003e1500002410100002310400000ce5100000ff0300000140100000aa3000000760300001da50000007f51000000f43000021f53000031606000000106000023e50000003e16000029f5000000c603000005e21000006f4100002af53000029f64000009f41000000f24000004e63000010a50000020f61000004f1000000be32000000102000023f30000008f41000008605000007604000005e13000002e54000005f63000022e51000003e14000008f04000004e31000004f51000013b30000003f1000001ff2500000e400000028f2000000ae1300002210500002740600000240200002ff1000000040300002df04000003e42000003f62000021e4100001b500000024a5000000fb50000013a5000000ea30000005f54000027605000026405000021104000020e23000004f4200002aa0400001f603000028f6200001b60300000d50400002010200001f50000002a400000027f26000003f53000029f31000028e5100000ab20000005a2100002940000001fe63000027e54000009e42000012f0300002540500000c504000007f53000015606000029100000024e30000002e6400001026000001f10600002450000002be03000008e43000026f6500002b605000006f42000011a50000023404000001e43000028f21000006b40000026e04000027f64000012621000002e6500001ce30000016e0300000b400000008603000012a60000009e5000001ef0500000d400000028f50000000b1000000eb20000020e05000024f40000014624000004b50000025f65000026f5400000cf6300000ca60000014b6000000a504000002e60000025e42000024f61000023f54000024e54000006a5000000c400000023e3200000ee5000001cf3000002240500001da40000007704000005f53000000e5200000bf5100000fe40000002e02000002f52000025f52000004f41000006f50000028a51000028f04000028f6000000df04000024f1400000be42000007e5100001ee62000023f4200002de06000021404000000f10000001e53000003f52000028f4300001bf0600000af62000028e63000006e41000027f1300001df64000011f60000028b21000027e2300000371500001e106000009503000020402000022f6500000d603000001e54000002f4300000ae5300002760600002a60400001bf62000008a04000022e4300000570400000850200002d100000018f0300000ab61000026f32000004e30000026e62000020a05000013e3000002df0300001f406000021f5400000a104000001e52000022f53000003b10000030b40000021e3200001be0500000ff60000020604000024e40000020f6200000d621000000e6200000ea4000000be40000015b21000016100000019f64000025f13000018b21000005e54000025e6300001de53000020e15000031e0600001ce51000001e20000012e04000018e0400000a400000001f40000004e42000031605000008f61000024f32000023f50000009e52000000e6500001fb50000024e62000018f60000021f42000004b2100001be53000004a6100001d10500001ff2600001c105000027f0600002a20500001ae41000008e53000011a60000003e5300001fe54000020f2500001b10500000ee6000001ae1000000910300001a104000000e64000005f06000007504000020e06000001f31000028400000018360000014e0300000810200000ef6000000650300001ff64000027e64000019e5200000ae60000027400000000b40000002f42000009504000008f06000000e41000000f51000022f21000030e30000022e6100001910500001e406000013e60000011e04000025e6000002af03000008504000026e54000013f40000026f6300000aa40000007f63000006712000024a60000021e51000024f6000001da60000006f62000000f23000007e2100002a206000026400000031603000010e60000020f03000025e52000020f43000005501000000a50000020e63000025f61000006e5100000550000001ef06000022f60000004503000000f40000024e1400000be50000003e20000018f61000030e40000023e4200002cf5000001862500001ee54000024f63000020603000023f5100002c50000000710400000866100001ff13000011f0300002b50000000350400001fe2300002fe4000002540400000bf5000000610300001d405000022e40000017f6400001c405000008400000024405000002e4300001ef64000001f30000023403000023e3000000750500001b40500001b705000008704000005f23000020500000004f6100001a404000006504000028e0400001d660000000e50000025400000022b30000005e6400001cf10000022e53000004e52000018e23000024e43000022f6200001260300000d606000003f12000023e21000015704000016f6000001df65000012605000003716000007f0500002440000001570300001de4200002350400001810200001110000001ce43000019405000004a30000025f60000003e6300000510100001bf65000017e50000016f21000021e4200002240400000eb5000002ce5000001b60600000410300001fe4000001be21000000f2100001af54000006b61000015706000014500000007663000008a06000005f03000006b5000000a614000017105000015f2600001df52000020e2500000666200001cf5300001b604000005505000007f4300002d605000020f6400000310400000cf50000025e5000000450400001ef32000003e5000002140300001bf5100001ee02000006f32000022b50000011603000001e31000022e32000019f65000010f0300001af43000024b5000001fe64000004f2000001570500000d605000014f2500002cb6000002250500001ff21000020401000019e43000003505000004a21000024f20000002500000016e6300000c500000006a31000012660000010e04000013f6400000c623000012f6500001f405000015603000019f53000031e05000004e50000021504000013f50000016106000015e13000005706000021101000005623000004760000020e54000004661000020502000015101000005f13000020103000000e2300001872100001ba21000004f3100001df1300001cf2100000850000001de6300000740000001fe41000022400000014e63000000a61000003612000002f62000011f62000030f4000001bf43000006f5100001f50600001be6300001f103000003f42000018f20000014106000002e5300001af2100000640000001ae51000024710000013e51000012e2100001d50000000ee10000003a20000006612000021f1000001ee6400001fe5000002250000001740500001310500001210200001ef0300000820400000af60000001502000020e4300000510000000ae50000019f02000019e62000021e50000018f62000011e5300001e405000031e0300001fe13000018e15000002504000005f64000020104000004f5200001110500001cf4000000550400000fe50000017f65000004502000021e20000020400000017e4300002be05000001f50000018f25000003f63000006a6100001ee43000016406000005e0600000050400000350300002a60300001de52000001e4100000f70300001e50600000f50000001ce53000010f6200001ff6500001df6100001e102000003713000015f1000000e610000017f53000028e5000001af2000001be5100000ef4000001bf64000002662000030100000021f5000001ae4300002fe50000030e5000000110200001af52000005e0500001f400000009f2000001d40400001c404000022f40000002f02000005400000003a5000000ae10000029e30000014406000016f26000009e40000007f03000004f6300000570300002bf0400001b402000016e15000000f61000004400000024a20000014b50000001503000031100000015f21000019e53000003f1400001340500001ee32000000e53000015e65000012402000019f6000001cf2000001de2100002d500000029500000010e5100001ce3200000350200000ea50000004b20000018f43000016f65000010603000025f03000018e6300001d50500001c50500001050000001250000001be1400001d10300001c10100002a605000010105000014f2600001940400000340000001ae3200002c703000015f1500000010400001b505000003e6000001e103000007705000014e5100002a20300001b103000017f2000000ff62000017e6000001a504000004a5000001140500001a101000016e0500000436000001ef65000013f65000012f62000025f5000000aa6000000bf30000014f0300000165000001df40000000502000013e42000012e54000002f53000014f61000021e10000019e3000001350000001cf50000001f20000028e03000000a4000001bf0400000250300002a10000001ee0300001950500001550000001de1300001910200001ce21000027e05000013f5200001670500001df03000012f2400000fb21000011f6500001670400001be43000014e5000001ff40000018705000011e2400000ce50000016f4300001d62100001ae2100000fe53000005e04000016e23000006b3100001c10200001af3000001d603000015f43000000661000012f0400000f105000015e2300002ae0400001b10400002ff4000001df54000011f5400001cf54000009e30000007500000013b60000018e2500001a102000000f41000000e40000002f60000014a60000018f64000019e0200000fa40000024b3000001bf52000030e6000000820600000250200000cf60000018100000024e5000000ea60000014f43000006e10000022e5000000ab5100001de61000014e23000003613000001f41000017e5300000ef64000010405000017f62000002506000018f10000003e3000001ff6000001be6400000eb60000001501000012f05000013f31000012f3100001ae52000013e61000012e6100001e400000019f54000005e03000017404000014f0400000560600002aa05000018e54000009f50000016703000008a21000010f65000018502000019e6000000df25000018103000011f13000010e2400002d726000011e63000008a03000004e10000000f53000016e6500000fb6000000ee52000017e32000016f24000005605000009f3000000cf65000014e04000001f52000000503000022e60000017505000015e1500000150000000e105000003e10000008100000015f24000010f54000023f40000027e06000004e2000002bf05000016f10000027f0400000f40500000bf5300001d406000001505000003a60000014e6100001540600001b406000018e43000014f2400000de61000008e0400001a40500000af6100002aa06000031500000000624000016e5400002de0500000cb5000000ce2300000d106000013e52000012e24000000f64000017e20000002400000016506000013f63000014405000012f6300002b60400001810400000050100001610300000ff65000021f30000015e5400001fe0300000df0300000c10200001b20500000770300003050000000fe24000015501000019406000018f2100000be4100001510300002cf60000000506000013404000012405000017102000018f04000016e0400000c100000010f50000010f3100001d400000011e54000014e14000010e6100001cf3200000b10400000ff54000011f61000004f30000017f54000029725000018e6400001450600000ae5200002df0500001bf1400000d50000001b106000014103000024f10000021e4000000471000000ae2000001af32000008f6400001a10500002fe10000013e23000016e43000012e4300000560400001b40000000a10500000ab60000011402000017e6200001350500000a71400001250200000aa50000004a3100000e405000004b51000015e4300001fe6000002bf06000011b60000006f30000016104000019f30000001402000003a3000001910600001de5000001af40000011e41000029b30000019f43000009e51000016f61000014e4300001510400000de04000000a6000001150500001910400001110300001ae20000008e5100000ef65000009105000015f1600000d40600000ff1300000fe6300001461400000ee41000013e31000016e24000012e31000006e40000014104000008105000005603000010a6000000cf20000006710000007f65000007624000018406000015e24000010e54000019400000011f04000014f65000013623000010f63000006f6400000ef30000000404000013a30000012f6000000ef51000003e40000007100000013103000012103000025b40000027725000020e04000029e60000003a10000024e6000000b40400000ff40000017406000011e1300000df26000000e60000013f54000014e24000012f2500002710000001040200000de5400001260400000031000000cf62000004a2000000a40500000ce54000005f05000006b41000013e63000012e6300001be03000003f40000027604000000b60000007e2300002ff2000000f72100000fe0300000df6400001ff50000010e4300000bf54000006e52000005f25000010f60000027603000011f5200001160400001af1000000710200001f703000018f54000004f6400000cf2400000ea41000018106000010505000004b41000006105000018e05000016f20000018f1500000af6500000fe54000011e6100000ef32000003f1500000aa5100000ee62000017f3200000ff6100000bf2000000000000001710600000ae1400000eb51000015f20
  | 8 => 0xf53000000e40000000104000000404000000f54000000e32000000f42000000f10000000e50000000e42000000f51000000403000000e21000000504000000100000000e10000000101000000f43000000e51000000405000000f21000000105000000f32000000103000000401000000e43000000400000000e53000000e54000000e52000000e20000000f40000000f31000000f30000000e31000000502000000f50000000e41000000102000000503000000650000000f20000000f41000000501000000f52000000500000000505000000402000000000000000e30
  | _ => 0
def Z_I (s : ℕ) := bar 247 (Sgen 247 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 3 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 3 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 57 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 57 0 = true := h_4_0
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
theorem h_5_1650 : span (Z_I 5) 65 1650 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1715 0 = true := (@span_join (Z_I 5) 1650 0 65 (@span_join (Z_I 5) 1500 0 150 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500) h_5_1650)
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
theorem h_6_4350 : span (Z_I 6) 150 4350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4500 : span (Z_I 6) 150 4500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4650 : span (Z_I 6) 150 4650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4800 : span (Z_I 6) 53 4800 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 4853 0 = true := (@span_join (Z_I 6) 4800 0 53 (@span_join (Z_I 6) 4650 0 150 (@span_join (Z_I 6) 4500 0 150 (@span_join (Z_I 6) 4350 0 150 (@span_join (Z_I 6) 4200 0 150 (@span_join (Z_I 6) 4050 0 150 (@span_join (Z_I 6) 3900 0 150 (@span_join (Z_I 6) 3750 0 150 (@span_join (Z_I 6) 3600 0 150 (@span_join (Z_I 6) 3450 0 150 (@span_join (Z_I 6) 3300 0 150 (@span_join (Z_I 6) 3150 0 150 (@span_join (Z_I 6) 3000 0 150 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000) h_6_3150) h_6_3300) h_6_3450) h_6_3600) h_6_3750) h_6_3900) h_6_4050) h_6_4200) h_6_4350) h_6_4500) h_6_4650) h_6_4800)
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
theorem h_7_1950 : span (Z_I 7) 73 1950 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 2023 0 = true := (@span_join (Z_I 7) 1950 0 73 (@span_join (Z_I 7) 1800 0 150 (@span_join (Z_I 7) 1650 0 150 (@span_join (Z_I 7) 1500 0 150 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500) h_7_1650) h_7_1800) h_7_1950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 50 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 50 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034874223708160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 247 9 (fun x : Fin 6 → Bool => (16927034874223708160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (11 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034874223708160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [12, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [14, 10]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034874223708160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_78284__k10

theorem PEqualNP.Outside.V_meta_78284__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034874223708160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034874223708160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78284__k10.upper, PEqualNP.Outside.V_meta_78284__k10.lower⟩
