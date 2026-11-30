import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78830__k10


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

def rows_I : List ℕ := [1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 28, 28, 28, 28, 28, 28, 28, 28, 28, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 38, 38, 38, 38, 38, 38, 38, 38, 38, 40, 40, 40, 40, 40, 40, 42, 42, 42, 42, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 13, 19, 37, 41, 49, 14, 19, 22, 26, 15, 19, 23, 27, 39, 43, 51, 13, 14, 22, 37, 13, 15, 23, 29, 37, 39, 45, 53, 14, 15, 22, 23, 30, 39, 46, 54, 13, 14, 15, 19, 22, 23, 31, 37, 39, 47, 55, 13, 14, 26, 41, 13, 15, 27, 29, 41, 43, 45, 57, 14, 15, 26, 27, 30, 43, 46, 58, 13, 14, 15, 19, 26, 27, 31, 41, 43, 47, 59, 13, 14, 15, 29, 30, 45, 46, 19, 22, 26, 49, 19, 23, 27, 29, 49, 51, 53, 57, 19, 22, 23, 26, 27, 30, 51, 54, 58, 22, 23, 29, 30, 53, 54, 13, 19, 22, 23, 29, 31, 37, 49, 53, 55, 61, 26, 27, 29, 30, 57, 58, 13, 19, 26, 27, 29, 31, 41, 49, 57, 59, 61, 13, 14, 22, 26, 29, 30, 31, 61, 62, 37, 41, 49, 37, 39, 41, 43, 45, 49, 51, 53, 57, 39, 43, 46, 51, 54, 58, 19, 37, 39, 41, 43, 47, 49, 51, 55, 59, 37, 39, 45, 46, 53, 54, 14, 22, 37, 39, 46, 47, 54, 55, 62, 41, 43, 45, 46, 57, 58, 14, 26, 41, 43, 46, 47, 58, 59, 62, 13, 14, 37, 41, 45, 46, 47, 61, 62, 49, 51, 53, 54, 57, 58, 19, 22, 26, 49, 51, 54, 55, 58, 59, 62, 22, 37, 49, 53, 54, 55, 61, 62, 26, 41, 49, 57, 58, 59, 61, 62, 29, 30, 45, 46, 53, 54, 57, 58, 61, 62, 63]
def xs_I : List ℕ := [0x2aab7372b2bb7558bab17ffcbfff68ffb5bfdac55ff95bfb4abfe7f6957fcff2f800000000000000000001ff81ff000ffe07ff0001fe003ff807f87ff00ff0fe1f, 0x35558d8fef558bf757eeaed7f250b722ead1757ff277addfbfc99bbf7f9337ff10000000ffc0007fc0ff81fffe00000000000003fe00003ffff8007ffff000ffe0, 0x39fe07dcc467de6267fff4995499fbc3133befea64a2fe91d4d2cffbfffff9552fff00ff0000ff8000fffe0000001ff00007fffc00001fc00000007fffffff0000, 0x3e7fde070987effffcc4c8e268e2fdf7dfe1899388c4fffdfffffd23a9a59a994fffff000000ffffff00000000001ffffff8000000001fffffffff800000000000, 0x3f9fefeffffe0385870b0f078f04fe7beffdf7ffffff311e2723123c4e4624ee97ffffffffff00000000000000001fffffffffffffffe000000000000000000000, 0x3fe7f7f7f1fff3f9fff3fffbffffc07c0c3e061c0f08c1e0383c23c070784700e7ffffffffffffffffffffffffffe0000000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x3
  | 4 => 0x3b
  | 5 => 0x5f8
  | 6 => 0x11c6
  | 7 => 0x7db
  | 8 => 0x32
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0x7be6ca115fd6d9d414e4ed31
  | 4 => 0xfe1cea97fcc8e73efabebe4ef1cc30e5f1921747ee1e19d2ece94106e0bfb101deaece11d396beaed0d950c9ce2ec008c8d43527c5fe4bf6c4ee2f21c4e7122cc4cb06efc41d928bc3f2632cc23a6cdac0a1f4c7bf108425bdf8e996bc84576fb68addd9b1d89b2ba8d721efa5eb84c7a492048aa1e8f9599f91cfa79b9208699a7aed9c94cd4c5a8fa368b58eeb6fee887b64cb86309a16851f346b848a4d4b7994ad7275ce205668ab3cd861b7a4525d84bd3553cfe80449aa31f244a4614a3763e4ea2d3705b42894710d263256e924775c631fb612801d3eb9ef198ff576184f5b930a2266ac096f7fbe
  | 5 => 0xffadb52dff7f4320ff7a967fff6f1ab7ff16d931ff0fc9dffef7ca96fe35fc4efe2f4460fe1f66b6fdf6a5abfdf47340fdd81961fdd0334bfd49c3fafcd70514fcacffe1fc892afbfbf2d98dfbe0e861fbc144d3fbaf2bf0fbae9a09fb8fdc12fb49fed8fb38e7b0fb318eacfb23bcb3fa68c6fafa53e7dbfa49a9e2fa3993cafa1ec398fa1c68d6fa0c1206f9a772d6f9a290a8f981913df932bc48f913aa6df8f2b3a6f8e887b0f8ba8cf8f8b40c0bf8b3c729f8a8f977f88838b0f8497dc6f8485276f8435cd7f83f3d4af81d3cdef7fd0da5f7ed10a3f7ad95adf76368c5f75fbc1bf75f51a6f74a281cf6dc392ef62fcb32f5e88b31f5dbb83df5b66f21f58de7a3f5851a24f58331a9f51cdb5cf4fcde99f4fc9cf9f4fbdcd1f4c97b80f4533916f4370499f424332cf4110943f3ff9591f3fb7da3f3f3ade4f3cef68cf3c382eff3c03985f3b5b0f6f358dff9f3495fb4f3449688f326a13ef30a327ff274a690f25fce49f2514ecff1d4cc7df19565e6f177e00df1103337f0d5511af0d4528ef0b2f7d4f0a00cc2f0989244f08473cbf0626ee9eff1b05eeff145e9efdb06f0efd56280ef98a97fef93d3f5eeab0e00ee8ea3a6ee8b21dfee85b842ee57abe5ee53f7a8ee3214d6ee01b709edc2c7d0edaecf9fed95e60cecf15037ecb47027ec96d34bec67131cec4c6111ec17d262ebd68acbebb1e792ebaa28a4eb681b76eb462dfdeb3d9f7beb040056eae5f3c1eae34312eab85335eaa6af7dea66c0c0e9ab3924e97702e8e95a8a79e92a8687e916680ee913cfa7e8f525cde8c76717e895db5ce825c838e8104c12e80cb9e6e7e7f716e7c229ede75976d0e722770ce717ac85e70c6eb9e66e2dfbe6523ef2e62591ace600d420e5bec1cde5a44304e5a12d66e528c78ee4fa3244e4ea98eae4d33068e4a6354be4039d70e3fe9764e3bc0246e380301be30fb79ae2daf831e2c569b2e285db42e2764843e25ce621e256ece4e1b2e176e18f0cc8e1757ce9e1302ba7e121119fe10e401ae0f51b8fe0d92f51e0a24055e09a014ce071e260e035e687dfc6f38ddf96b19edf72578cdf32e11edeb60a37de60fdeaddeae5d8dde98cacddc94123ddc60e86dd6524abdcec3af2dcb40b77dca41bcedc9591b3dc79327edc5fc4aedc4df689dbe3a5bbdbabc0acdb95d9b7db575df5db083c86db03f3b3db03b899da8a619eda697fe4da3545a7da29651dda294ea4da0baa09d9fe060ed9b305e2d95d2121d947ab6cd92a77ffd8f10f1ad870767ad86e5e38d83e50c3d828a5e1d8101c40d760addcd72c50ecd709b461d65531d5d648df19d642e16cd57385a1d571f9b8d522d849d51e2ed5d51b54aad4f83313d4eaa321d4c0a285d481c804d474838ed44fede7d3cda1a5d3c27bfcd32f7be6d32b2172d252bf34d21ce245d1b508b3d19a6136d1913081d12c852bd03a9d0acff6deb4cfa1f755cf1110b2cf041bd0cec5409fceba6ba4ce346a53ce03edfbcd8df8e7cd5296c8cd0677d1ccead822cc6d50c3cc30336bcc2d8d6dcc1de6e6cbbd16c4cbb239b0cba7b6abcb7a1a91cb092e45caeee887ca84d7a5ca57aa6cca56e4a9ca4fc0dfca39d221ca29961aca025c36c9eeee1bc9ecf84bc9c36fb9c9a933bcc972cae2c93aa2bfc8ff2b70c8cee92ac8c1fc1fc88b2d08c80675efc7961013c7798445c7767060c76d328bc7540c4bc712bb63c6b53a83c6b0d645c66a4e6ac634aaacc603889dc5e897cec5b21b25c57d02fcc4cbddd7c4cb0667c3d0dc34c36a026fc360a4dfc35c7632c355bd08c2d79e1fc2945079c278ea50c25f2a21c25563fcc23b27ffc2366d3ac227e656c2140127c2030bb8c1fb53b2c1bf3cb6c159976bc118d510c069e792bfa4de98bfa18110bf55f821bf2c3972bf1cd212bf141f89bf0fb8eabf0d65ddbeef8c5dbedd2ea4beaae87cbe81f604bda62570bd4e1e11bd043a72bc2f93c1bbfe108dbbfd9509bbc17f8fbb7c108ebb38fb2dbb3835e5bb35db92bb11b61ebad6f02abaaa4307ba8d47f5ba527036ba1ec6f0ba0b2aa6b9d72dbab9caa3e8b9aac953b9a55020b994a31ab9738f6fb90f5630b874b854b867ea50b844a980b7f04a86b7c0fffab79f5a20b77dd68bb7786dddb73cdcbfb716e8e0b70da053b6ed7a8cb6b3eb94b69467d8b67d8374b67b86e3b60ebdfbb6021be7b5f3b244b5f073d6b5bd263ab59edc72b5814044b515f16cb50d7681b4b3a716b4863db8b4587f46b4207d46b40e04d1b3f7689bb39d4187b37f4947b3183a25b2fff59fb2e33a7eb2de7349b29d1ee9b290b74bb26921fdb25c982bb2374463b228a0adb227bf51b1b9f5e3b1a95cebb0f9de93b0b27aeab0a52e48b057b9a7b038f250b01579f7b00fcaceaff0605cafe0bdefafc4b325afae580eaf45dfd7af0ca1c3aee43343aec86e09aeb50656aeab942eae98956cae49334fae434bdbae232b1dae1e827cade58b33adc7fe13ad9e0af8ad66678ead343400ad2ab282acb17429ac4ba319ac1b58f3ac0d9491abf685b2abe54d81ab5afe20ab0f9ac9aaf6c651aaf13986aad11a43aaba94f0aa693826aa5a5e2daa3fe253aa3a208faa2a6691aa03738da9790f5ea95fea99a95dc19fa91716ada8d051e7a8beea90a8af2467a851d5f2a8233311a7f75a54a7f393cea7bfdecaa73d8871a718b592a6dd0983a6c1fef0a6718b0aa653761fa64d7212a6095606a602d69ca5cb1051a5bd3cf7a56ee4b3a54770fca539ddf7a51372f8a4c2decfa49f88d4a46f541ba46721c6a3ff6b4ea3e0d284a3d199e5a3d188dea3c7bab3a3754a86a36ea514a35a175ca31c4935a315e178a2cc14d2a28f5c77a22ed399a21b5b01a21a465aa1f59cbda1a028aea1949224a170bc47a162462aa1586a64a1582434a12be2aea129f35aa1294049a125939fa11b96cea1176c39a09a3822a03e84ae9fa16be99f6efdc69f37d69d9f2a1a659f25eb559f1704cb9f03b48e9f037f4d9ef60e579ec3e8d89e9b4a499e6b76e99e683de79e5d04949e1abfa59d98325c9d6ff7069cff65f39c8843169c7e3e7a9c59aef69c5812059c3daf779c3c71549c3559629c3542799bc8c6a29b9208699b8d65559b6a42fd9b292b779ae378cf9ae2a7039a76a9819a631de99a5e69c89a4a4b4f99f3f7c299de91ba99b9466999b787e2999f9262995fb804995ad7339931e40b9909c4eb98f5038198d015d8988fcc2e9867e2689808aa0897c9cae097c8a6d09795a8d19787bafb97810b329780f758976952ef9735560396d0dc7296bb789196366e969634db3995d8e7fc95a2d533957e96dc951d3ad9951bb118951a37599512f1b194fd3b6994ca855994ad496994845c8494570ea394432e87941b03a593bb1fba93854f7093756d129370a893936168c292f05e0b92e54d2392dc3f929297dc85927085fd926952a29263db5b9257e74c9212b1d9920c340391e5dd59918a213e9186f7c491771313916b8b3b914a1c2f90f6ed9090b9503b90a2f8a390a183ec900c5b418ff20e2c8ff168068fda67d08fa737cf8f34d31c8f2a001e8f2616fd8f05bdc38eff63fd8ee1d27f8eccb5f38ea99f268e99a8dc8e655ca88e5069468e4e0dd98e0b27dc8daf2f1c8d8f2fac8d889e288d3f3dac8d28e1808d0f5a198cfd16598cfcf7528cfa7f278cd1281f8cbb37b98c7ee0d58c4584228bfc9a1d8beb87448bd9ca8d8bc3a52f8ba988908b9eb1808b99b10c8b3bf8e18b35f04d8b197f5e8a9e28468a672e768a6240648a61be088957120089204b9a88ff5e9b88f453eb88efb6148834493687f8e75587bfeab587a9cb6f8797b20687566a308725bfb2871f25a98706bc07870532fa86f9620d86e0021c866fc5ee8649bfb6863c6d42862c251e85bddc67856be86485631c62853ed7db852cbb2f851ce01484d7786584ae0e938450d697843f1b078435288a84076cd683cded2483ab73a183a72a76838c1d018381adcd8377527d82a23f3682a20b68829b8f07824c6d98823435bc81f22d6e81e90643819152de81873dd38181b7f0817f567f81493304814851568118e15d80f41a8980dc97c180cbace880c39e8180bcbbb680bb6bd180ab783e808adb98804821c87fa507d77fa10a5f7f9338777f7e07aa7f7cd3117f2865087ec25c1f7e5f0ba77e538a487e444aea7e3a5b127dcf4cd37d84d8c07d41fff07d4002d67cab5fab7c1c859e7c09d2d67c032ddb7bf68c337bb1d26c7ba5108e7b708ce37b61873b7b2d834a7a8421b17a7273287a4ec9e97a1bd2867a13ac337a0ff1f579f4e6a679db274779d4900779ce932079c4942979a762fa795da12b7950d9b378f6302978c9d117787d3ea478357c2f7832fea277fcb24677d94b3577b5767d778cb9d477896eb7777ca0f47763f2d3775f33ac7734e8c5772f2d1c772aa438772810d4771b3fde7703af8e76cc4f557692477a7682aae6761453fe76071e2075d84c3675d3f43375a904ca7584cf2a75481f0d74fbd49174e6fd5374d85a2574caa949749ebd747437581073a76b2a7392dc6b73545ec47326cf1073140ba87304676b72c4fe9272bddcca72bd619672a687d67283dab9727f5432727659fc726f13237266844a726087637249263270d892e770bdf9c67093203570515b68704c02607039c2f5703593e5700229166ff127ef6fee8ff66feca9e06fe897366fcbd46f6fc98b1d6fb6a2726f559d6d6f4d69886f1e534d6f1693c76f02b8286eeb55136ebaee8d6e9912636e8db9016e7a38346e51cdcb6e38cd316e1c297b6d70cce46d5064976d267c636d21284b6d179e1e6d10d6846cf0f9206c81200d6c66336b6c2a56696c0ede756bfe1a016bfcd64f6bab0f546b7c8f696b5f16396b15cefc6b13eb386b042ae46b0207ee6a9d1bc26a9c7aa76a790d306a768e816a63df6a6a58ffeb68ddf6a368cbb73868c7882868c0a8b568bd0ef268a3b42e689fa71868941d59688e0fe268888661687a8b79684c6389684896b567efe9a3678b73d167453a5d66ec067f66e378c266ae1dbe65e258da65c82d7865a9926165386119652e8842652aac3565279f7164d440aa64af941f64400b49641bee5563e7a51463d1022a63a89da563a5e1b463a5df7b639b5dfc638522ed625aeaf96257b85d6234fbc86232173c6202aca26166d0c16150f2bd6130e681612d3fd66120df8f607c6881606b3357605a3f5c6039a8ae6037c88c6024a5b1600151345ff435545fd72ea05fd30c695f6c3a465f45a34c5f21b5365f1510b45f12b6845f0d60d25ed651ce5eaa228e5e3a29995e0f7ed95e0c9fe25de180565ddf79df5dbdcaed5dbca0785d7915255d513b095d39057b5d238dfd5d1aa8d05cf37a725cd1ff8c5c62f66d5bf31e5d5ae9aca05a82573d5a65bee95a5356135a3987b45a07a62b59fb3a9559f494a559eb227659c85bf9597d8a1c59667b6c58cb9cf158b699f4585798195857335c584f0a4858179fb557d7978f57c49d145797b3535781bfaf57619b705753fbe0573c16d15725e5085702e69856c71bc356adec8d56ad715956aa9a47569e942555fa98f6559639ae55856eb5555933fd5553b43a5528407354dde8605472c1735450fc05542838e75423e8d454138c045411b1f653cfe80453b99ae0531246f252f2c7eb528d2ed85284c2145250db4452038aa851d9ea3b51bad08a5199799b51832494516a639e516516d4511e799d50b51dee50a613a450a2e1075090928c505691574ffa8bbc4fcd3ce44fc8ae204fc5d5764fac87754f9ba24f4f7e21404f4dd2ee4f40656f4efc61814e8d2b854e8c8d394e3012dc4e282df14ddd82ac4dd857ea4d7771d04cfa021a4cde737a4cc9fd6c4ca0013c4c7983514c17a0854bfa46754be008e74bd3acb74b9ed4894b72c1234ae970534ace27084ab4917149e388aa49da9c3749b83d3b499f8210499115a0496abef64934d54a4920fb2348c49f3a4889a609486c3a34482becc447c949c147c1652247bc4fcf47769b32472767cf46ef574f46eeb46d46e7f4c646929a5f45d9c61945cb422e45af11ef4562272a44fcbc3344f5193a44a4d4b244a1040f4491177d446c7844445609bc4430c8cc442bb699442844d74421acb643ff326143e8bd8343a2fb31438e8f58437b6496435fed93434f710d434c656b433915c24314da4642badb0542753e2641dee93c41c3e6f341bb8765413624b3412f2a7340bcdad640932b06408c9368404ecbea404e44123ff3fdfe3fb95c123fab95493f91d4943f79e9093f71ebc73f639f4d3f60a3453f58aa853eceb87d3e09060b3df19f2e3da2d19f3d8eb0763d4fc6173d35b41c3d2121d43c8bf1513c7ab1c63c210bdd3c0550e63bf7440c3be46cc53be165503bd7c5443ba21ab93b9897ba3b8bd2873b8bcdad3b6206353b4f40333b4ccf483b458aac3b2047093ad1e5423a84dedc3a6df52839bd37f23920e9aa3911ea6438ff923338e32d9938cb954738c8525f388719903885f24138379d503742a42d373ace3f370931c3370256b536a70be0369bcd963671c6de3640a0613611ad6f35ed000435dda65235cd7de935bf3caf35b8e87c35b250ca35a4b387358180a93563827a3553831a3551c2e33542028d351de594350e8f9934ddaf6434a9a5ce346a37f4344e72e4342d05fa342a8bfd341dc1f03405273a33dbba7933c2bb3a33b2b16033b23b4c33b0dbb3332a634632a9552c327503b6325e07823220229f3201c8b031a3dea7319186763170a71431662147315d898a3143a6ad3110f9c4310c0815310617163100e0c030e4971730d6669e30cac4d730afd712308faad5307acc08303d4855303a91e12fc73bd92faddb032f469f382f388cf42ecb35fd2ea3a1b22e98f0422e800e812e5efa042e5130f22e4ffe902e04f28b2df39eb62de1d1832d84e3b32d65eb6d2d5aceb92d18b7fc2ceadd322c972b732c480a042bdf3f002bb00e362bac22392b5857562b33604b2b147dc92afacb062ae49e482ad804892ab49c5d2ab3b7062aaf4fb42a8976052a82933a2a28134629f8158a29e98ba629e55fcb29a2ee0729980b59296740472966e1e3295ca808291911362916728228cf3c9828a4d4622862c5b22846197f283fcf46282d307a282ab41828096f0a27f4820d27dd9b2e27ba758227ae5f8b275d2a40271202c426ceef1d26799753266c62bb264fa91b26283ecd262220d525cc0c9c25b259c3255e807d255ca1d5255b4de024f339ff24d6ec1824ab5e00248b1d47248984c424811af9243e167c24384aac2412660423d21f6023a4b24a23946aa4238cbf492389aedf2369f8cc2334a3cf22e9d85b22d9a6bc22d4776621f9348a21f8d62621d45fc421cfbc0f21a161e7217340f8216ec120210f994620c10de42068b02120244ea520045d251fe35c3d1fd664aa1f90f7221f74cb401f4d5c391f4c83e51f48a5491f43bb791f054cbb1ee56f351eddc0691ed30f811ea4f3631ea03af11e9578ea1e842b6a1e51ac451dee96181dbc39bc1d5d524b1cd33d5c1cca3eef1c890b831c84aed81c707b291c6734941c6413a31c5068991c371a231c265ee71c1ba3221bc302881b2b0c011ae612b41a8d81a81a31a8b319b968d2199074eb194043ff1926275918eaa09118e99ef118cc4e4e18c0e37c1882774018755080186858ed1851e9691844e73418394407182e56fe17fe39a917f536fd17f4c3ce17e200ff17be8a4b178c76cb17323ad0170d696616dd75a216bc75c816b9558516a5a61d16943184168f3aad164e2dff1646737015f8d0b115e7974c15d4b5f915cd975415c9b3261591817f157a8f291542ac8a15384bad151affc614fdb10f14fa9ec214dd605f14dbd18514512645143c660513c387dd12f09af612c4a07712b8bb1c12a6c38f1244bd161220fd66120d572011ffaba411d2783a11b5c12711782ceb117323ae115ccd351152d7bf11244c8211146b83110b11e11086b811108194571073f542106e0ce81004cc690fb844cb0f6f69e50f4c3f730f359b890f062b8a0ed4ae0b0ea88e690ea333500e90944b0e8ac4f40e8a4e860e7ed2010dd8652e0dd56f8e0dcb4f0f0db594080db52b2b0d9878590d9315930d87a9a70d7cf8cb0d633cfe0d441f140d365d0e0c9f581d0c524f570c20c27d0baeb4550b1c14b60afc835b0aa8a66b0a7db0130a646c7d0a12b9ce09b971c8099d0624098631aa09554824095262a609255e830913889a090d9f16090b7ad008f68dba08b0d9d0089b6dc30896c0ac08468c430827c2a407d9b1a907a757da07a5e5cb07a312a1074d8fbd072c1bf206fae2d506ed4ee206dd2679068979e8068259190665d658062e2f1e062509d6061fce85061239e60606909a05e076d5058d72780586f32a05568ac20546252305453216047d745c0462512d0435a2b8041caa28041b0ba303f16d2203b0f9fa03ae08f90364db03035e7201032e245d031f2f38030a2e2b02a6f372027ccd2a019d6f13018ccf5a018a7498014f984c00c9eee500c8be1c00acf743009f9d9500574457002e8f82000e87a6
  | 6 => 0xffff2d06ffec1d86ffe5cc58ffe3c7bfffda3626ffd5e45affbbea03ff9eeb4fff96aae9ff7f4320ff24fa1fff17074cff102f43ff0b6da2ff00033ffef2a241fef21e3ffed740c6fece8001febc0f9ffeae1009fea5428dfe94196bfe7b0e42fe4814bdfe431eeefe3b8127fe31b321fe0e351bfe015ab4fddc8a2dfdd49575fdc7880bfdb4a8f0fda09889fd76556afd5cea6dfd49786bfd3d1421fd3b0c86fcf7066bfcf553bdfcf494affcdf4115fcd43125fccfca73fcbc8c3afcb93187fcb71444fcaf8275fc96e543fc8fc7eafc8933c7fc840dabfc821ea4fc65e083fc542ffefc346a8efc34215dfc337e36fc2be770fc1df3bafc154b9bfc0cc6cdfc07326cfbfb7f7ffbf6e5dffbdabc4bfbd9352dfbd12164fbcfcd11fbc32a5afbbe6fbbfb4f928efb4cf8a7fb48e537fb4823b1fb451ab3fb31b3b3fb30b3f6fb1211b7fb09d54afaee28b6faddd473fad9f869fad6f6c5fa9e3157fa96b33efa933717fa929df1fa92582efa72c5c0fa6ea31dfa6935eafa686568fa5f2e7dfa26e394fa1c68d6fa073541fa02bdd6f9eaa4f6f9e5b923f9e05f43f9d88188f9d685c6f9d13117f9a23341f993bfdcf984a0f5f96ac9a4f94bb10cf947accaf943bae1f9412162f93e7b3bf934e8c7f92f8d7df926ccd7f913789df904cc57f8e5a593f8c36e25f8bc6513f8b9b182f8b97a69f8b44019f8ad2c35f8a7dcd0f89d32bbf896bd11f894f522f89487b1f87bf526f877c09bf875bc02f84976fcf833060ef83062d4f824657ef8236f1af823697bf81ef021f808c2c1f7fc4155f7dd7d03f7d96ee4f7d88c74f7d80bcaf7d43a6ef7c9379bf7c87021f7c2fea3f7c120edf7ad95adf7a22386f77b16e7f771f297f75f51a6f752ac44f7325a2df72affdff71c392cf6e5002bf6db538df6daf0a2f6d7b16df6d4a540f6bf9eccf6a45fa4f69f1280f6926e99f68ed584f68c775ff683b3cef67d16f3f66689b8f64a07b4f649e636f63b2cd0f62582fcf619f64af60dd36cf60c5ef7f60863a6f5f2518ff5eedeb0f5e9cd1ff5e09ae6f597682af595b107f56a455df52065f4f4ed7880f4dca984f4bddbb3f495fe11f48f440ff4864072f45a466cf45063fef447821df4424b3bf43335a6f4308d1ef42db90bf3f690fcf3f3ade4f3dad97af3ced614f3caefd5f3b09c4ef3a405faf393e160f3831b01f382f29af35e56a4f3449688f33b0f1ef3244c71f31f681af2fb2a2df2f0d7abf2d5b733f2c3c527f2c156d5f2b42416f29e1242f29cfb65f29aa944f2992984f2925c5ef26a6d7ff2577736f25134cbf232697cf225c5fef20a5a3bf1e593cef1e1052bf1d4cc7df1d4cb26f1d0e6f7f1c181c0f1981b26f196f312f18b2607f1719dbef166657cf1479747f1327f41f115486cf1098d01f0f71150f0f6b410f0f0cb42f0eed8f3f0d354ddf0d1a7d9f0cb71c0f0c4fa51f0b95f6ef0b681a8f0b2f7d4f0ad467cf0a33544f09c4ef5f08b7672f07dd375f0710cdaf0667f92f0546a98f04bc1f1f04af8ebf03ec12cf02d1abff02c0593f029492df0261690f02558c0f01a02fcf009079eeffcf270efe209e2efb7d5e2efac2a80efaa3285ef95a47cef93d3f5ef92d28cef7845f2ef6b8ad0ef4be3a9ef4b7ea7ef3212a6ef2462dcef1e6ba2eefaa3cfeee3a02eeedd0274eec7ede3ee930a34ee90b5b8ee8ea3a6ee728f29ee7112a5ee6cb1d2ee4433d0ee2e95e7ee295c6dee206affee15d104ee079b5cedfdbe4bede40e5eedca2327edc0123ceda4eccded9a1e43ed7f3326ed71d428ed594a71ed1e2bdced06f070ecfb8fe8ecec3e2fecccda79ecc874b2ecc755d5ecc6f9f2ec9c03aaec8676e5ec8565ecec56d215ec5042eaec3a93f4ec322ea4ec29362cec247e76ec177643ec14e6ddec113bedec0c44e5ec09b1a1ec0904aaec039d66ebfc5849ebf09434ebe1750eebd94213ebb46fe9eb96e82ceb6aa60feb5f679eeb57e041eb55b96aeb48d107eb440c1beb2cff59eb0fc7eceb003d50eae10fcceae090dfeadcf72eeadb7c66eac73db6eac4a82feac3a648eaab8089eaa9bf3feaa9bb21ea9c4e7eea9a6045ea96cc96ea778811ea6147adea4fdec6ea43b3cbea423fe1ea36f003ea2f81c3ea2a0f69ea17de19ea12263eea01f509e9f94ffde9c06cc7e9aa4af5e999101ce982bf85e95df8eae9517216e94e7a15e94875ebe9414b86e92e4338e9148420e907b83de8d80c7ce8be4282e8bdf9d6e8badf18e8b55741e8b4fc34e8a018e9e876a41ce86f48c4e86b7082e8610009e858846ee837d25de836e752e836a650e82c0e3de82a9c8ce824c6cfe82343a0e80cf374e7f8ae26e7f4d947e7ec13f9e7dd72eae7ca46ade7b91e7ee7ad3fe5e7a0b8f7e797a845e79128eee790a97be7775581e76ef6b7e7656d8de75f3a10e7475669e737ab40e72d06aae7220957e71e1dcbe70a9d98e7013df9e6eb8969e6d2eb47e6c2ef19e6b98119e6b91d52e6a96093e6a7c547e6a357aee6998f9fe687b62ae67899cde6773e16e67602a1e669ae9de65da9cce646146ce6382d40e6372cabe6364d5be63132c8e62fcdc3e62591ace61ac8d5e60d1ad9e5e8b23be5db223ae5da5b2be5bc5fa4e5b371d2e5b0cc12e59c17c2e58282e4e57d7913e5687fd0e56876abe566f43ae55a68f5e559a62ee54f07c2e51e89e2e517d2cbe4f14406e4ea98eae4d5ee70e4d33068e4c91ae7e4c4d52fe4b672b9e4b5627ee4ab7b58e4a62e5be49591a9e47c2602e430687fe42da1eae423b37de417e11ae41504f7e41201b2e40fc235e4039d70e3f93edae3e44690e3d61fcae3bde6cae3bc0246e3a9a9d3e3a38985e3a1bc2fe397f055e38abcf4e375ace7e33d74cce32e882de31ee81fe30a8d85e30511d9e30508d4e2f33bf0e2eee80de2ecb9e9e2d7b54ce2c8e446e2c569b2e2852421e28190c6e2764843e26f3c52e2612e37e25f9f07e25d3063e24f8c33e2408358e239d98be2383c26e1e36659e1de0a79e1d6c52be1d33fc9e19451bae1843854e170be2ce15dc6b4e1432ee6e141f120e14166a4e1260d52e123719de1214fd0e121119fe10c86bae10b1044e104400ae0efbe5de0ee8890e0d9e3dfe0d9a582e0cd9734e0c8db95e0be0280e0b25ffce0af0450e09ee7b7e0909e64e086cd8ae0865921e07c14abe07a81e0e0455c81e01349e7e006e70be0022cd7dfdf4731dfd94aacdfc8bd05dfc5315cdf9d873bdf96b19edf93323cdf77a8cfdf54e35cdf4c9001df4b1195df391700df1b5809df174660def4c518deef9e0fdecc3ab8dec66b27deba3fbddeb61a9bdea7fc4ddea7db5cde9dd5b2de96a2b6de7aa67ede6c4f6ede599a8cde55a4dfde5092b7de4e53e7de4e44a4de456615de40b937de326fccde2d544dde295413ddfae728ddfa7413ddf8e87dddf51e70ddf12837ddec147ddddc64a5ddd77004ddc1a028ddbc57f2ddb1fbd4ddb1f6c1ddb07e25dd8a4d3fdd7c18dedd67e930dd5b0f2add3d6f9bdd38229edd0dd7b3dcfe42fcdce40508dcce73d7dcc85cf8dcb00500dc8a6a37dc800fd2dc5c8080dc4fdb0ddc4fce9adc482f84dc3b9e16dc29e498dc13047ddbffc1b2dbfe021cdbeba35bdbe693e1dbd1a85ddbcfa028dbcc8201dbcbf1dedbc48aebdbc07c70dba47a43db999b87db7ea677db73cd3fdb575df5db4da0c6db4caae9db3446a1db30dfa2db21f526db1f7cd9daf77ef4dae5eba0dae18076dad89e43dacf6433dacbcdcedaba2019daa1f47bdaa1e655da6ffebcda6941f8da535200da3fa06fda319a85da2d9823da274710da162c97da15f0afda071ccfda0476a2d9efbaf7d9db2a6ed9d70438d9c78c4dd9b565e0d9b346b4d9b34413d9a8dba6d9a59efdd99e7afdd9743149d96f7f1fd94d8163d9345f2bd932bc08d9255819d91ba314d91366b1d90a39d2d8f4805fd8e6698fd8be27ecd89e3702d898db4ed882c7bcd874aed6d870767ad8628966d8595dd3d858e29fd853e667d84380f6d83151ccd8150fd6d8138440d812a68cd807678ad7f7157ad7de836fd7d593fed7ba4addd7b4c049d7a8cc5dd7622d0dd7585f6ad7542277d74f9634d73ea28bd73c55dfd739cf9fd7185153d7141115d70b800ad709b461d6e79922d6bb4856d6b942edd6969f05d68ac469d6809f97d6738526d66d3c4fd66c0c5cd66a76d0d668de56d6659fbed65bb38ad6427934d6414f69d62f1f6bd62ac6f6d6283ee8d61c4182d6110d66d60f6f39d5f9dd73d5ee8ff1d5db1833d5d464c9d5cb72a8d5c6cf6bd5ba6a11d5b91f9dd5b0276dd5af0e9cd5930968d5902434d57d405ad575f94bd571f9b8d5650c26d56462c6d5569799d537a70ad52e1eebd52e1802d529c100d521399fd51e2ed5d51be598d5120415d4f52989d4ed5820d4e2ca20d4e1c2ddd4e0d6fbd4cb62cdd4c573ffd4c0a285d4a4f8c0d49e3931d499aa70d493f6f4d46cd33ad4639ca0d45de621d4541089d450abd0d44c2c79d424067fd40d11bcd4089739d3fa92b0d3c9fb83d3c63ae4d3b669e7d3ac22dcd3a3dd29d35c7806d3542481d346630ad345fae6d342b45dd311c2d2d2f291b7d2e61f74d2d30c08d2d0a446d2bffee5d2bf8c66d2ad3016d296fe05d2534af6d23cb774d23a1f90d2379340d225be49d1eceaadd1e5bc71d1dc714cd1cbba5ed1c61166d1c4b04bd187a560d16563f2d16371cad154b8afd144d04bd12988fdd126bce9d11ed403d114bbffd0d06c39d0be8dc5d0b18fa1d0abe237d0a49acfd09f9353d0996b9dd0541b1bd043525ad03d2fa0d03b4cccd034ef4cd0205845d007696bcfee25f6cfbb0ddfcfb928facfaf4065cf9a7259cf8cc53ecf8ca64bcf5dd9b2cf4fb98fcf4b3730cf42a653cf359c19cf2c9fd8cf1d0f1ccf1c5754cf0fd847cf041bd0ceedfd54cee76ad2cebf48cdceb9bc67ce97f70dce930c31ce8ba848ce83a6cbce7b48a5ce5920fbce477563ce450c70ce4102dfce3f765ace0f349dce0e7983ce07233dce03edfbcdf95c39cdf00395cde4fd44cdbbb543cd9a9c50cd96f8fdcd91c734cd871dcccd7be7dfcd758913cd6c8479cd576842cd5296c8cd48893ecd397c40cd32c0a1cd302d74cd293dcfcd218d95cd1d1556ccfec77dccf38edbccf2022accef0584cce8666acce75577ccd67351ccb1c7f6cc987b57cc94f761cc7c5b1ccc75553bcc5f5887cc3e171fcc36a63ecc3535e9cc298741cc20eabecc11ae67cbfe7dd2cbd22fb6cbcbf6d4cbca8371cbc3de51cbc25224cbb576eacbb43701cbac2918cba70130cb944da2cb9129b6cb82a3fccb7a8749cb7813b7cb725ec8cb4e116ccb4880b0cb416d10cb358322cb02530fcada041acaceabb7caccce49cac8e0d6cabf3692cabbecd1ca9252d8ca7f2b2bca72a89cca6b7ab1ca66fe97ca5b503bca57aa6cca4bd67cca4642d7ca3f6ab1ca37d4aeca2c8e34ca0ddf5fca025c36c9e093d5c9c4f55ac9c36fb9c9bd6905c9b9e33ac9a933bcc9a665a1c9a3c13ac97d8f17c96e9c75c9558d2bc93aa2bfc9345e87c9265961c9262985c9239819c8e83504c8d0834bc8cd410fc8c24c97c8c0aaa5c8b3de18c8a2d796c88b6d42c86ffb13c86b9b64c8637a75c8525314c83ea69ec829d060c81847edc814996cc801ad9bc7ffd1f8c7d75324c7ce77cec7b27700c7a5c0ecc7961013c778792dc778202dc773225fc7481068c729eb50c717a3efc7175af4c703addcc6fbc79ec6f985bbc6eb153ec6cd80cbc6c2c714c6a00c31c68e2125c676f187c6683c56c65f77dac6579fd9c65087ffc646c677c632b8dbc628ed40c623bb77c6237aa2c617e98ac6077d56c5f05fa8c5eba0f6c5e69740c5db8f00c5cb7083c5c4b4e4c5bcfcb3c598e4a3c592af7ac591a905c58bed9cc56f138cc5686794c557b0d9c5407dc2c5343d06c53200e3c524fdd8c51cf69fc519becdc5116e0fc50b5ff8c4de7ea4c4dde1f4c4d791ddc4cbddd7c4b9cc5ac4b47bbec4a79cd7c47e33f9c4759075c4757ec5c474f25ac46b995fc4616791c455d294c4549457c44136d2c42f03a7c423c85bc3f61e59c3cc42c0c3c77d5bc399fbdec39466b9c394595cc3859f8ac373d8c5c3634e2cc32f4cdec2fedc4fc2f5855cc2df8ac2c2d4d928c2b33dafc2aa2d41c2a1fc6ec29c7b37c28fd5b1c27475cac2728818c24f5d48c23b27ffc23859e4c234f93ac22d7861c2246f1ec200d579c1f45f1ec1e0887ac1c50391c1c3252dc1ba6fe2c1b84da4c1b114cdc1a369cbc1827349c17a2947c16d325ec16c28a1c15ef41bc1500373c14f890fc145d25bc13ddf26c1381450c134cbd9c12cb44fc1120d26c105b101c101ef56c0efa986c0ed1646c09f9fb8c09d4db3c06e9c63c056ac4cc05459cec0535b35c04d37bac033c4cac03144fdc0221919c0169bedbfea231ebfe0877bbfb8e976bf94d745bf8d0007bf7ed099bf70c1e6bf368094bf30138fbf1bbe3ebf19b486bf1759c4bf0ef4a6bf0d65ddbf02db0fbefad2ffbef8691fbef48d5fbede5cb9bed13b47bed0b1e4beca54d1bec9ed7bbec4ad1ebebc8914bebb5e0fbeb6c507beb62009beb4bef3beaae87cbea9ddcdbe85973abe853e21be7d08e3be687819be4cda0abe3d2f3fbe3759c4be16ec1fbe10b7dcbe0e43c5be09deefbe09306dbdf3444ebde79c81bdddb50fbddc114bbdda85b5bdd22f7dbdb71530bdb6f21bbdab4e0bbdaad31cbd9b6ae9bd844f53bd8108b1bd7072e7bd4dec89bd467001bd3f7b4cbd2fa67ebd24663fbd1d93f4bd12442dbd0f8114bd077308bce47b16bcd32e86bcb99b96bc9a7fefbc9807b8bc88129cbc5fd8c7bc5e3703bc475a5fbc422ee7bc40806dbc334a9cbc317845bbdce99abbc1cc8ebbbdd4d1bba219a8bba19e74bb94c50abb92d89abb7e2907bb7b5bf2bb74dbe8bb717f05bb5f01ecbb4b79d8bb40fa27bb38fb2dbb2babf7bb26ea81bb1616a5bae7bf9ebae63408bae36dd7bacfa37cbab1c375bab00307baab630dba9a83d2ba979d76ba92933cba88b74eba86c22fba74a002ba5c0607ba5a09e6ba551970ba4b29fbba4a2bb5ba430910ba20eca9ba1f6113b9f76142b9eb5320b9caa3e8b9bdd85ab9bc062db9bb2ae1b997a544b9958e9fb9951efeb993a75ab97fe5e8b93d2698b91006efb90f32f3b8df48e1b8de9c80b8d2668db8afa295b8adc7fbb895d420b8861f01b87653a3b867324eb8540e88b844f67ab844a980b83c7b23b81e9e56b81999cfb7e6f506b7d6610cb7c207d2b7ba8adeb7b6647cb7a94e07b799f91bb78b0eaab77dd68bb76aadf5b75be1beb752a3a6b740babbb71d0a0fb714ffe3b70efd26b707a029b703a3d9b6ebf349b6ea03bbb6deacf9b6d9b777b6b6de17b6b3eb94b6a8e062b6a03808b69016d0b677ea62b66fa952b6693f5cb663ba7cb65eaec5b636a41fb60ebdfbb608be89b5fd9e3cb5e7b95fb5d16f8fb5c1e457b5b65a82b5b0edebb55f7309b5241be7b51a0919b5134e5eb4f3a14db4d004c4b4ceb9b8b4ce5a08b4aeca08b4a71afdb492bfc3b48e7fcbb4861dc6b484a139b467866ab45aa2b7b433d87eb42bd6f5b41a9a8bb410e82db40c6c5bb403b25cb3f8647fb3e81da0b3de4544b3d6caf1b3d60a2db3cb93e5b3b80315b3b707d5b39f0bb3b392344eb38158a0b37f4947b3778b82b36b9084b3183a25b3122138b2fff59fb2e3c717b2e35942b2ca1d21b2c36673b2b15556b28fadceb25c982bb2573abeb2516f7ab24d1f24b231eaebb2259b9db21b1e68b1ff4fa0b1eacdabb1dca395b1cdac0fb1af9a47b19d3572b1976682b1745e74b16c3879b138f6b0b1389a78b1387cabb12b4c62b0f92691b0e6c097b0dcda13b0c49a9eb0c1c9b7b0be547fb0af0440b09b117fb08a4515b08a15b6b0863807b06f86bfb04c7f21b03f2fdab01c9817b00fcaceb004c9e0aff8e70fafd2aefeaf9a21c5af898c66af85b836af7bf7feaf5a767aaf42185caef0a308aecfcb19aec3f708aec1deacaeac6a56aeab942eae9ab2ccae889c1cae823484ae80642fae6432eeae485222ae434bdbae1e5e9fae1d7912ae105761adf7f927adf7d294adf1674cadf0d1d5ade5b471ade58b33addfa230add260a9adbe3014ad9f7ebfad9556d3ad93d0fdad91e65aad903647ad6380ddad332bb5ad2ab282ad245124ad2365a2ad180df5ad0d3bebaccd0ff5accb1365acc4f40facac8eceaca2dc70ac95a69fac951083ac8fa928ac877a22ac8375cfac5d8828ac5a1d55ac348c38ac242891ac225206abd631beabc6c315abadda57aba147e5ab99a785ab555ab6ab4e9e4fab361701ab2e4e6aab21a211ab1756ffab05fdc3aafc8028aac797c1aac7669daab88436aaa76af2aaa33f0aaa9ff7e1aa960882aa94fae8aa794373aa71551caa6ff6beaa6e97d8aa6c3757aa61df28aa3a208faa35ad33aa35a76faa2f29b5aa22593aaa0ea0bfa9fe2cbca9bd29afa9aa2d7aa99693c1a991473da9675e51a960a55fa956a60aa9568ee1a95048c2a942c8dea940f883a93f647ba92d05c2a9142c23a9017b02a8fe21aea8e53c8ea8d55dcaa8cc8621a8c52a7ea8bf8516a8b4f551a871c207a8669b1ba86198d7a85c5b87a85bdbeea84f6efca832dbe0a831a1f0a82c1608a828f241a80dec41a7fdf1fba7f6c699a7d40c9fa7d2049aa7d0dad1a7b9ff62a7b7ede6a7a02cffa79e8c4da79a6cf9a79a4fbaa77f77caa756f3e5a75347c6a72f2645a72a8d63a714f969a6f62731a6da4665a6d66c90a6ccb276a6c5fa18a6aa28d7a689c6d7a685ec80a681788fa677c2c6a66dd296a66d0613a653761fa648a1c0a63f617ea6271ffea61a2298a61674d4a604960fa5e91a8ea5c18e42a5a47516a59cca1fa58fbcf2a5892f3fa57b547ca568effba55e5b31a55b2543a530312fa5273ffba5156a12a5154c9ca510ad94a50445b3a4fedfffa4f7bc79a4f4b8e4a4ec1198a4e5cf9da4c95aaca4b1137fa4902495a47255f0a46a41fda431f450a4090984a3ff6b4ea3fe4d30a3fcc5c6a3eb9013a3e2949da3e0e7c3a3d860c9a3b59ef4a397f206a34a7879a3409527a339a263a3144b7aa3118dd4a2f56501a2f4c8e1a2c59de5a2c15da0a2b87a88a2601599a258230da252d110a22e8297a22df5eca22de141a2288804a21bf5aaa200e35fa1f719a1a1eea862a1e8a34da1e6294aa1e20b72a1d158bea1ccf1eea1c40647a1978770a1941863a19082a1a18f85e5a1859511a17730d1a16c239ea1642fe7a1635b14a15bc67fa14497dca13d512fa1262a07a121a68aa120f837a11c6c3da10daa21a0f88f5ea0f38d1aa0dbb1d1a0dbaef3a0d653b3a0c91ddba0c7c07ea0bedd5ca0abc837a0ab6e6ea0ab622aa068ad33a0524ee3a04d1746a0491068a04500d7a02c613ca02971d5a0129f5da00f43d89ff1fd379fbae9559fb0efda9fae20ed9fa69a899fa3a6aa9f8c0d259f8855a69f69862c9f6860d39f57edd69f4e67189f3005d59f2d286e9f0796839f03b48e9ee3fdea9ed155c19ec7de7c9eadf6d09ea823e09e8b3ec49e833d459e813a6e9e7eaea29e7c44759e7a431c9e6995aa9e6774d29e47d0b69e44c3be9e3792a69e181e759e0f90dd9df04f749dedab959de28b699dbb2e6b9dba116e9daa35f19da0a1dd9d9ca5419d9118799d86ad279d8091489d70c2219d65143c9d5f3cc89d5d95ca9d5d7c049d5930de9d52101f9d416d129d35f0069d1ee7569cfc36409ced616d9ced04079cebd5d79cc3e8939cb3bd099cad2ea59c8843169c3542799c2c5b8b9c24c0b69c0f025f9c03968f9bbaaa1c9bb271d59b97eb419b9729589b8d65559b8759449b76f00a9b6331b09b5abdb89b5792289b5351e39b4802f99b42c8679b38efb09b2f224c9afffe429ad70ed29ab369ca9a900bcc9a87a59e9a764f5a9a6262969a5dbe729a4a4b4f9a47b0359a46fcff9a33bb8c9a297bb39a260ca69a21294b9a1633189a147ec79a031a0799fe17e199f6242a99eaae3f99e196bc99de91ba99bd7eac99adb62999a0a8439996eb7d9995a5cc999525719994016299928dee998857be998367a29982fc96997c54459979427c996a9250995f321f995b51a4992f36209914c21f9911562b990e6dc898fc3af998f6190f98f077e098e8cb0398e4432698db7c0b98d6f51a98cd008698bb776c98bb661898b57af3988b0c789880990d985efda9985365a4983b307a9839e496982c766b9826f7899820ce6c981a49e997faa59a97f2418c97dd162f97b2aaaf97b1c57997ad716397a3a50a97801c6f977ee545977979ea9765b2809758cbbf97505f87974eac37972b2a1f971b60d89717c0ba97144fba96fb89ed96f8cf9c96eef5c696be2c58966a7b2c965fc208964bef9f9637a9d49624568696230cbc9617cdfa96160ed09615b7f19609ca3b9609798c95f5aa4095def4fd95cdd7d895c974ea95c8acbc95a1f50795a0a9ab955c089495314f17952312bf951da4e3951d3ad9950c2b9d95087f6795071e0b95067e1194fd3b6994f09dd494efd14b94cba8e794c4cbd494c17d7094b2e1ce94af535d94ad496994969992948fa082947ba34b9475b6ac9472cbb49457961994540199944707029446c7409418b3a4940a6c959404f16f9402d0a093f8172e93e8806893d9f73c93cae3f393a13eec9391f285935d70db9353fbb1934a37ea93455e0d93343240932c0b8e931e9571931d402c931d2dfa93130d6192ff808092fedee992e3efd792dc3f9292ba9fda92b02fe692a584f89292aad6926926069257f5d7924d87b69240f2d79236402792329c869221b5b6921dde389211de7d920c340391fcbed691f6e70091c8662291b7383d91aceec391aa85d491a34a6e918e2f3c918d619a91880d5291827f5391736c7691711846915f39179140a4e89129157a91128d5090fadd7890f30fc190f0f1ec90f08c9290e559e790d6863b90d234d090cad64e90a32ca49070b9d29069c39990534cbb904b5fdb90449ef2900462569002ef2e8ffcde2b8fcc31a48fabf30d8f9788298f8bff388f8401f98f814bda8f80ea098f5d95368f5427e88f3d11a98f3c8d028f1a52368f1709838f08e6048ece06c28ec91f628ea4ef7e8ea024348e9bbe7e8e5d95198e5b692d8e5303148e11d9348df71d1a8de9cbca8dd1a29c8dcf2fba8db507028dab11e28d9e1fe08d8428068d81c58e8d71b3228d6f81578d6f17f58d5a011b8d56c0178d4612628d3a469a8d2a2dfe8d282f918d250b2b8d0221f78d0041488cfa66738cf8cc988cd1281f8cc717218cc5cb978cbef85b8cb9e1508caea29d8cab56d18c72cdc58c6f86be8c6943898c64008b8c59e58c8c4863428c4584228c1c67db8c1314fd8bf86e198bf08e328be740f38bd7aefb8bc0f5328bc073318bbde6318bb51bd78ba270948b92ea518b85b4808b6f50818b430dc68b4224298b3f59a68b3bf8e18b1adde58b1436728b0fe8e68b0c8efe8af6f1f18aeceed68aebdcf68adf7bf98ade97018ada389a8ab3a9f98aa4c78e8a9e7dd68a9a47568a99733e8a976bd78a8eb3198a8ccb098a7ae1df8a6c382a8a5035108a46df098a3adb5f8a376d028a33580489f6c2cc89f12d5a89e2463d89e10a0689d84f0289d2992b89d013b789955c5f8989e94489687a7e896533348958ffbe89571200894ad3b38937e867893520e7892ee840892b923c8922bb4d891847a188fe645888f357d988b986f588ae1da088a5739d8894e371888ed26e8886232b8876ab93887604f0886db2e0886b016c8865e709885e25e788506f09884e5bfe88310664882c0f108815f63c87f65e1587ef897987e4dfa987c4adbd87b5a9d787a3e350879f98738765b0ae875970dd8754cfe0875054ea874f991b873cd42e873618ed8728778287248fa88700806186fe811686f8b35786ef895c86eeb72a86d99ee986d891a586b2acfc86aaea3486a9a7988699d359868bce3f86813234866faf5686625085865041bb86482f7b863f35d2861ede31861a7c9b8601759a85f6e59a85f1b8e785de029885d6390d85ca5db185ca544685a8d7308587374c85862633857dad81857249038569a98f853d198f8539f153852cbb2f8516a8d185168d7a85104c4984fb37cc84fa6ab084f7074a84ebd9cf84ea083b84d3159384d1d96b84ce45bc84c6637684c1582a84b63ce684b221d484b0500384ae0e9384a94edc84a509408490b022848d721384877ef084859c2584779df1846ccaa18459ca9f8452e9758450d6978448c089843464d7841cee8983ffacf483fc110983fa853583f7f7a983f36fa783f06a9a83ee1e2983d8eddd83d727b083b97bc283b27d8583af0aad83a0ff9d83708b44836e6f1b836c2cdd8365c0b6836416c983550f5783485e8583481fd38340e0d6833bddbb833506cf832c15b183221457831e68bb830dc9a782e3883982cccfa282c0769b82b8add482ab780382a938ea829b8f07828e568b828ae66b82836b5382743a80826e4aa18267e5e48259b30782580dcb8257b4a582489f4082449ab58243967d8239f9f5823989e08237e079823435bc823091ff8226180e8219d53f820c38cf820bc0d7820a253c8202b59d81f22d6e81e4eafe81d29b2c81cd61c681c9dcaa81c76a7781ba8fb181ba89fa81ae256f81923ae2815dd5d9814f4c8b81493304813be2a8812b473e8118176e811135e480ffa72380eadc1580df12f080dd713080dbe59a80da6bff80cbace880c9a53880a2f0eb809e729f8089b7f0806d16a18058cdec804e48af80456d438037c40480375ff380318cb6801c115d801a0116800dfe747ff8b5297ff883417fc80d307fc3c73b7fb683eb7f9ddc867f8aa79a7f83f4eb7f70f10f7f6b932c7f6aba2a7f5deafe7f56c9e77f49fe0b7f47155d7f33abaa7f32e7567f32d82a7f2bc79c7f2ad70d7f23181e7f1ed19e7ef4ab387eda60eb7ec4858d7ec258de7ec17c087ebd59987ea3798d7e99b4617e6ff6db7e48ba177e3a5b127e24620e7e1d8c457e0fa1c47e01b65f7dedd91b7ddff2cf7dd0ebc77dca966b7dbb75707dbb14d87daae7d87da881bd7d77f0fa7d7465dc7d6e5f0f7d5d43f97d57d7b37d4244467d41fff07d39cab77d19acc77d045a6b7cfebee47cf017c97ce964187cce8ad97ccdfc917cb182807cad3ef47ca1346d7ca000617c9bca927c8e94c17c8563ea7c76bb087c6360417c52d9d27c4b70057c1d16b37c0d3d887c09d2d67be967ca7be5930c7bb4089a7b83b54b7b68f67c7b5cb9137b5757207b4a271b7b4a21657b3d93d57b204ace7b1794597b16ee3c7b003ee47ada93837ac34cdd7abd264d7a7beacd7a79c3487a7810287a5f56097a42f2677a3fed5b7a1fb71279fb344e79f1941679ea477579e1cdd679db274779d4900779ce9320798186097980c76e79666a3479665be6796559ee79526421795040a9794b14aa79451ac87939e6a57935f66a79177dd778fcd1c178f6cd9b78ed6aae78c6613678c5e05e787d0a5d7874a4cf785f25f4784b7a8e7845210f78328dbf782405577815e92e7813516177f5013277d93b6b77c722b977be7e2c77be1a4c77b957b377b8825c77add1da77a508ce779800767787a6fd777ca0f47760749c775f33ac77572ec1775309e6773f6a4877356dd0772121a577131a0976db9c0776d3348776cc4f5576b4f52c76adbce976ac6183769fffad769eaeb276660bc87663cc25765d1235762f0f7a762e3dd47607ae6b76071e2075eea87a75ec184275e77f3275e31d1375d18eb175baa74575a2631b7585de7b7573109e755b9b20755365af7549c7f77535d396750abbbc75076d1574f52f4674eac94974e9b07a74e1deae74deb90474d8e8b574d539c274d2354d74cfb06774c25a5e74be60e4747f61487477874f74716fda745ec3547447554e7443d813742bf08a73f3deda73e4427a73dc1b5e73c8db2673bd853873b284c7739c7e8b7397b3f07392dc6b738797ec736f8bb1736791cd7359e8ce73509df4734a3cbf7331370e730ddf10730bb78b730a046b72d4522572c99ca972c7de4872bc44c972b69c54729adff5728d20ee728a21be728836ee727f482672608763725b798e7248d8e37235d29772060e6b71f85e7771dab9b871d1faac71d081be71cd827771b75b5b71b04e2a71a54c98719f22057184e7a67172f3ae7152160e7147c71b71455934713b98d1712401ca71206e0a70f231ba70f1631070eb570e70d892e770c742c770bebc7d70a2e170709eb260709c23c57094907f70854c1370687871705b74307059dc82704f067d704c0260704b4bf67049c4ec703de88b7039c2f5703593e5702315c0701316f26ff9d6986fefb4456fec956c6fe897366fc992816fc806eb6fb1ff5e6f959b836f8e30896f79dd526f6c1c126f65a0b96f60d68a6f517cea6f3976e06f3487b76f21e62f6f1fe8116f14653f6f125e636f11709f6ef7ce126edb66836ed472f86eb7279a6eaa979b6e9f0edc6e99ff356e99a2ae6e9095f96e8f3df36e7d94bb6e7973756e6ee5586e6986e86e5f185b6e542e776e504f696e4ebe446e4ce0766e3d83d46e3d06656e1f4e8d6e1ef97b6e17d2be6e0ea77d6e0bf26e6e0504e16dd8248b6dc9c3046dc81ae16dc343ad6db96edb6d997f506d98edbb6d8f9ade6d7f9b496d6adcf86d6a261e6d28b1c76d27ed6a6d267c636d1d684f6d11558b6cee9ebf6ce910c66cbde4cd6c92d90a6c9113826c8c66af6c6872f26c49af816c3134a96c1e4cf46c1b430a6c08f2be6c017ff46bf986106be137316bd9a7326bcc5eea6ba393896b836d626b48b4b86b3702206b2274336b1ae4796b13eb386af62ec66aed6dd16aeab2f66ac7c6da6ac1e6656ab4f4376aa7c8dd6a9547316a921e966a9148b46a81e1c36a7050516a3740db6a344d4b6a3005136a25bf1e6a06a88069dadffa69d74d7769ce125b69ba18e069b82b3169b03b6469926d056977dae36975e1786959ecf469528d03694a17b66944711e692e1808690de3eb6906b89468f11a1668ea7a7368e0194568db1b7668c8559468b30d1f68a6d6fc6894481c688fc4ff6884f5c66875958e685f0f446859081e6858f19d68337a5868290f8a6814f8c0680ddfd86809d2f967efe9a367e3712d67df822067d156d067d126b167bef84167ab6d3f67a0f5846794184c678ee12667831cfc677ee04f677bfea4677bd6c6676d4148674db8016746a2ca674570116737a76a67167c5b670fdbdc670f88fe670552d0670237976700d99b66f2472266e1228366ded4b966c6f9f966b52baf66b0e94b669e854b6684b5ad666dfe1a666ad02c6666dee2665a0f24663fe8a3660f8fcd660233ef65e312d265d82a0a65d00ad665bf86a76593cab06576ad316563c9ae654d967a654b7172652aac35651b57016518be8064b21c9564a05f8c647b5d9a647365aa646f9a62646207d1645d26646440720964310b6a64285cfd64250889642378806408576c63ee8e2763e3fc5063d8b7d563d1e8c863d1022a63baae6263b468766372798f63120f5162f2eaf562eef85c62eec12562cd81c362c3150f62c1f95662b0251362a310ef6298753162879c9362875966628479c76273b93d626938a7625dca766255a167624a1f74623d65d3623770fb622c2a596227ee3062194c2b61fea3a561e9f7e361e8835761e6c0c561e4814661ddcf1b61d8837c61d0f0a661c9587d61ab0e0561a459a86183797161806262617e94e46164486161425ae76141a506613dcec7612730cf6121b942610da81a60a2c72960a0b77e60860d08607d9de76068f10b60634b13605e0d3d605a3f5c60537004604645576043c5096039a8ae6033bcf16020d569601c7a455ffb21f05fde530b5fdabe9c5fd8ee715fc99bad5f9b59f55f9747135f8964ad5f84c3205f826b975f8237405f4145195f2eb1ae5f254a8d5f1f4e965f062ac25f05215e5efff25d5ef8d3255ea691cc5ea4a3d25ea0c4045e963f905e929e2f5e75be5d5e6d2f575e64e2405e4f8d195e3e611f5e1b85a85e0c9fe25e09e1f05e08a1745df40fb05de086c95dd6bfb15dc989e05dbd61c45db1651a5d970e025d69896b5d5c81ab5d580bd25d4720785d3217a95d25558a5cf055ed5cefc0a55ce95f2e5cbf3b8a5cbba60f5cb56cc35c93bd9f5c8276315c6701225c65c3df5c62f66d5c5efc2a5c51e35b5c51171c5c3727835c32679e5c2d0d3d5c1c92ee5c029b845bf2d4c15bd5cbca5bd008d55bcd7a3e5bcc4daa5bca40205bc69b575bc185b35bbc04435ba588a75b96877a5b9014235b8dd1555b7b380d5b69416a5b5e219d5b3c55055b2fee135b2f97ac5b08ae945ae752cc5ae2de155acd26535ac9653e5abc30bb5aaf890f5aa504ef5aa27aeb5a8afdd25a7a469e5a74dbc45a4b9df15a3987b45a2f8fd15a2edfc35a1528475a1256a559d3994959b8048d59b1e2d659a54a5b59a2aeb7599f9c5d599c5154598d6e6e5972af7559515538594e45b85945ff9e5932abc1591cf276590259a859008ba358f79a6958df445c58ba33ac58b43f1858ad66f858abdc8058a0bb5d589b3669589ad678588d1633588a0be45887c090587570a0583ebf02582d4e3858233d37580e29a657e8df2b57d7308057d69bc457d1328057c9893857c7df0e57b73ed057aaf214579f5ed0579c6295579a1104579715a1577dc6b3577343ab57714add5767739257648c1b573a347157387f235731c34b5730a912572ee96b5726b77a57010c1956dc01cf5668b3f456649951565b7e23565b63bd5658cfc55654b6845643595d563d325e563aa5075634791656257e675622396f56216f14561ff4d95609859255fc88ec55ea001555e766dd55dceb1855d717fa55d1ba2f55cc554f559e2543559639ae558048935576a1655570d5fc5565d47055512fcd553dd2d0552f52ab54fa560d54f0f06d54ee6e1b54e78eb654e43a9054e4010154dd44b854cbd54754c9cfd154ae50fc54ac0b4454a0666e5498e75f54973be4548a8f5454827b3b5471b4555471728d54684f3d5466541c545e41ed544ac80c543c61c4543b21215435cadb542cf268541fc59853c6338753b18dbd53aeb328537b9b35537a65c9537416075360ee3a534e1ba8534947b553479e2c53446b8f5336f93253346f2e53151e1d5306d00752db71a152d0314352c50fd152ab921a52aa200a528a209a52854e4e526d28a2526bc43e526a38a8526978b6525ef51b525773de5252d7e75227d2205201ac2851f85c5251f01d6251d7f3e151c77fb351b631d951aebfc651a88ef251a01d87519b5e1f5185f01b51830db85181de02516b288151692212514cbf1f513659f05117117e510bff8251094a2150f91a9450d367cd50c12b3850be637e50bce9ff50b52c7a50b101c250a613a450a2e10750a01de9509fb940509637c850834fb7507619e6503ce6575031cc9b50314a9f502f8593502e6cdf502cbbb3502205b94fd1f8844fc8ae204fc4c2b34faf720d4fa47d6f4f8fa9ae4f8dcb064f8c4e4e4f64b9734f5344a54f52d0a14f3f91554f3714a34f268c574f25aedb4f24bbda4f2130114f015ad44efe984f4efbc07a4ef68d944ecf26a14ecbc9144eba90684eb772aa4eb1e91c4eb090af4e95c6544e957ae34e834c6c4e74d7044e6d49854e6b30084e61ce584e610b224e4dff774e4d16784e4673544e3f4a834e315c6a4e2677764e1e84fc4e0ee2b44dffc1504dee326a4deab6b74de7791d4ddd82ac4dc792144dc706e04dc681694d9570914d8c97904d6ed0624d5dd1e24d5dc98a4d5daafb4d5018fa4d4e56874d4803444d31b8554d216bca4d1fd5b34d02fd444d00e7064cff73484cfa43804cf8485f4ca377f04ca03dc24c9751a14c7014974c5341134c4dcf1f4c2faa694beffd514bc006cc4ba13afd4b9fca364b9ed4894b41fc984b364ca64b364c0c4b1bc0944b0606304b051e494af6eb574af0e95e4ae970534adf136d4addb6534adb91e04ad925694ac96c904abab9ac4ab9c6634ab709bc4aace9434aa964124aa94b554a7fc2994a5e0d504a5d87274a4ab8b34a3ed30a4a32ff524a2726674a1571cf4a1501fb4a09627949eea12249e547f249dabf1649d2695349c177e349af9ab749a6975349912640498354404982afd74981a073496eb585494ede42494e2d2a4934d54a49220d91491fd5cf491648eb49161f5f490cff1b48f2c48448de1b9448dd646348cb086e48c696664889a609487ae458486c3a34485eee9a48329a29482465e9481ffea647f8672f47f6adb647c1652247bb32d747b7767447b5126547b49a6147a28681478db4bd478b60ea47868c0a4783c23c477e951547511341474dea8b474c84ab472fb29b47276f26472767cf47141011470a684c46ee3f7046e7f4c646cbfa3346c350ad46bb56fb46accfbe469872ef4695cefe4685216c46638810462d75964627d86a462764d4460a09c446034fb04603304c4600c4a545ff729945f01de145e276b645d9f78745d6d0884576bd214543ed584543deea45356c3345324c49452cafda4515eafa4501ed5f44fd2cf044f462f444e9a71544dc644144c76a8d44c6048044c2359644b8e26c44b8c26544b6619b44a835b34483b74344274a97441e36df43d2409143d0b4fb43c840e943c6ef6243a6c91243a3c7c5437107b0435ab7af4356aee2434f710d434f4e67430f5e5942fa4dc742b7808c42aef71242a8df3a429d8dd44289cbd6428852204283ccca428084c842596022425761024254b8da42306b7d4227a78b4200a9c841f2d24141e5056541e0216d41dd116741c90dee41c81c9441c1289f419848ee417bab964167206e41593931414b166c412f2a73411d3fc941184858410fa619410cd89b4103567a40f2d1ef40b5c93b40b2eb3140ae050840aa118540a87314409b702e4068e5a13ffced423fed68c63fbac3c93f8b9a973f7f129f3f78e44b3f6d0c223f6bd3773f5bf8d93f423be23f3d1f603f07676a3ed203213ec908803eba23513eb887233e6d4f143e6a56613e6636be3e65751c3e5892193e56f77c3e4b50ce3e0fb19d3e0f04cd3e09060b3df1bf373dea3eac3dea1d843de35f993dde4e5f3dd53d883dd523583dcb62f53dca3e7e3d8f7edf3d8f21333d62e4353d61af963d5429d93d50e8883d5025ca3d4855de3d4831d83d3988443d396a7c3d330c0a3cfd179a3cf6c7503cf24d553cde07f53cb02b223c97d24d3c84929e3c842e9b3c83364f3c76076a3c49ca1f3c3d97113c37c49b3c3698503c1988743c1483ac3c0f164d3c0729bc3bf800fc3be8b9dc3be074413bc740433bbdbfa93ba2a8513ba11cbb3b7851443b6e637d3b6a0a1a3b621a8f3b5de23a3b5c65693b5300683b50e22c3b3ad37d3b2f97773b2047093b067a513b00e96d3ae9d0933ac8d4fe3ab3eaa63aabbed93a78cd813a69633f3a4e38d33a4cc38b3a0d9fd93a0b47fc3a084cf039f80f4b39f3f3dd39ee62d339eb2d7439e3635439dd0aaf39d9be3839cd80dd39c2b5af39a96e2939a6e46e39a32b0d39a1cb5b39906ddd398fd4923987b469398695c7397d855c396dcdf5396923bb3968b0ae39594ae0395833623947c014393b392e393a6757393425f9392d64713919376a38ff923338f6fbcc38e56bad38cbad6b38cb9547388da20d387b49f33877399a386dfcca384fa3dd381d8eda38196e183813d67537bf9b1637ac9c4337ab72a1378ff8783777e211376cd9cc3763f76437617538375b785137328bd23701de2636ffa23036f82b0136edec8536e6deff36e4888036c5ac5936c336ba36aefc7a367c674d36779e4f364b40ce364a512c363d1b5b3638cf3b3634fda236285b2a3625dd4b3621732235eb797235e1462235cb9d4d35c8617935c25c9435bf3caf35b9e89635ac8dbf35a3ece035a1bc57359850613595c2f13590fb81358f0bdd358b18c9357d690a356be19935571c3d353f2ca5353ebda13529c69035258312351d0524351996e7351530243507fbad3500a4b134deabb134dbf9e734dbbe6234d93ef334d1f75534cabb3834c9b6ab34bcc9de34b0765d34a777e834a677ef349624753486478b347ed9653469388734690da1345941023450df1e343f554634349c94343310fe3433096e342d05fa342c85b43424dcdf341f752f34149149340057c033e7011b33e563b733cfa28633ce470e33c18bba33b021da33a82a0533a81dc133940351335eea4a335d4450335642e53355ff7f3348c9ae332ad1ed330adeec32ef7b1132e86d3f32de1ba432dd2e7732d74ba032bf289632bbf5f932ba93dd32ba385332b05e1232a35578328f2c8a328a038e3281f6b932805716327bac0f3275c89532706a5e3254a9f2324bfaaf321d60e632188a0a321078ab320cf637320aeed3320163a431fb7faa31faa4f131e1c31231e0ffc031d12c6831cee69c31c577bc31c5023131b09b3231991792319186763188f00f31808a74315ebfb3315d898a313e664a31174eb73110f9c4310d941c30ff5a0130ea672c30dd832530b7ea023094b342308d595d308790763081bb2130667e17303d66e4303d4855302e07e93021ecbb2ff41b922fed6c942fc73bd92fc26aa12fc20ae92fa5f07e2f75ed092f5af3812f5969112f58d4de2f4e09af2f43d3962f3d1d392f38b5fb2f2f61b52f2d489d2f1d254e2f1b35002f0cae3c2f0c9c132efaee3c2ee658182ee328562ed623cd2ecb62542e9a8b2c2e89a7682e650cb82e5e21bd2e4e115b2e4ccf0d2e4bdcd92e4329142e3a229d2e3056022e22efc42e04f28b2dfd0ff22df33f5f2de1d1832dd8e7912dd457e92dc279162dbbaf182dba73f12daef9672daa2f002da6e9242da1f6fd2d96a7162d9177112d8d69742d71b0362d6c5bad2d5f3ab52d5caf7b2d5677b22d4c9f592d46cff72d39fcde2d18c2222d10cda82d0d8ae42cff21fd2cf490d72cebf8ab2ce2d3612cc6967f2cc2e1bc2cbc7f7c2cacaabf2ca59cfd2c972b732c8ae09d2c86ac332c6f45b52c6c18d72c689a982c5f702c2c545dad2c4be7ed2c3a1e482c3a12042c3357fd2c2c72532c1c66b02c057c602bfcab882bef38932bdf49d42bcd364f2bbdee822bbcc6302bb768db2b879ef42b6df4952b4c2c962b4123042b2cdb842b20e46d2b1caeaa2b13d0962b0ffbaf2b028c932afcaa312afb80d32af272fb2addeef22adc04322ad804892ac8172e2ac7e66d2ac3a1ac2abe18fc2ab361942aa00f322a9ce3162a9357e72a8a84862a8976052a76b9152a2b0bd52a27e59d2a184b7929ec28f829e78f0b29d4728b29d2867929c71beb29bd0f8829a2ee07299eef37297c5b6f296aac612966e1e3294dafc32949de45293e9493293dbb6a292e1b052926a7852916728229058afa28f4e1ef28e472b728e190ba28df5a1a28d6f0cc28d5b99628c9938a28b56a5428a60571288c67b1287af74c2860fa192838233d280e5f5128086edf2807e14c27f715a127f49f3d27d2ee7027c155f827a711ee279026ba278043fe277c83cf277242a52751f5c5273e790b272e21e32728d7642711c11e27015a6a26fc976f26dec35026b9169d26b494ae26853cdc267e5a2d267997532657db722654adc7263c23432633eb402633e1ec262b396726277f5d2601329825fc475d25f7374625a49f4225a3569425834f80257be2fa25636a24255ca1d5255c4390252e14dc251cd4e0250cfe542502cbf524fd9b8d24f1646f24caadad24c7ba8024c77b1024b77ed924a851372493497c2490f71b2486efed2471c89b2460e845245dc438244e993e24495d1e24455d2a243de7ac243b86502439d03624384aac243534b9241d1f1f241c36742411bb6f240db18823ed482923afb19423a1eff223a11bec2396f7322395d2ca23946aa42393a0f62389aedf23797f5b2372fd41237268dc236665ca235392cf23500d3f23483f652333f8d02321880323108c7822e59fff22bb581122a9ab6d229de6242287bd2a2286e45d226687c9224f03cb223b97622215017b220d51a622094b5122021cb521eabdad21df318221db1a7421c5331b21921e9b217384fd2152f3f8214cec6e212b30862114f6c32111594b2104551c20d9afbe20c99a0120b4402720b28577208909e4205dc444205cc1772048ebfd2035caaa202cb1d9202a879b20288b23202738342014a69c200447ba1ffaa0191fd8cc211fd664aa1fd5e7341fba1aea1fb7e6cf1fb1a1bd1fafb46a1fa8ed071fa655d11f9998a41f8357841f8327211f72f3741f6a7c7c1f6861071f50e3fc1f4f021b1f27fff21f225d851f1747f51f152d411f0f06b71f0e90131f0d66031ef923051eee06991ec5d62f1ebfaa2d1ebbc3c11ead32001eaad73e1e8a346d1e892b891e8619701e854dfe1e2457d51e1d0fa31de830381dc68ddf1dbd90a01dbc39bc1db8f2b41da8a2cc1d99d4501d81de591d5bce0f1d596f531d538b611d3efd111d253dbf1d2191701d1f8fb11d11aa681ce02c301cd465d31cd2b9331ccfdbef1cca3eef1cc9cbd81cc5357e1cb7e1351cae40121cae2ab71c9fa5cb1c90d43d1c890b831c82c8671c7f3c6c1c7a789d1c6c5d341c5dd1871c455cca1c41a5d71c4062cf1c265ee71c2595391c1c4ec71c1375fd1c1304ec1c060f5f1bf85a0d1be997241be5ff2b1bc49c641bc13cd31bb8485b1bb092701ba86eca1ba039031b9985131b96ad021b7a41191b2fda671b2158471b18a7251b14b3571afd0bdc1af9b1741ade0c761ad8d5a61ac7013b1abcfea31ab55ff01a775b3a1a756d641a60ed241a4b54281a48a37e1a3d73241a2412de19ff4e2919d7a85e19c8cd0319c81da019af987419a4011f1986ba3d1957c59519519f22194b8aa11946224b192dc37a19206f6a190b20cc190543ff18ee442a18da7e1718c0e37c18aaa36f1895fb8b18827740186ac0641863c0be1841c98b182a8422181d7252180d165617f2701917e200ff17d0940817cfb8d417c2879017c2639c17bcffa317bbc8a417b451c817a3436517971a451788d30d1785f842177ffadc17629dc1173c87da1738a37617322f8c171c65b2170d9cbb170211e316f7969016be2b2616bc75c8168595271682dbc0164dc71e164d9fd1164ae6f7164030fc1634b48116248c2e15f6c40615f5bed915ec0cd115e838e215d4b5f915c0aaa015be02dd15b64c2f15b3468e15ad8d6f15a39eab1582cd2e157e8d74157b32bc1577e44e156a3c101564ad76155ba14e15566e9e1553c47c154e6b7d154e0141154c797815441edf15363f241534e31d152ef38e150df3bb14ff53e514ff1abc14fe517714dced6f14d4224114cab2a014b3e3e5149db167148d73a0147f19be14675efd1458d74514574baf144c115d143c6605142c8a9d1428a1451424f5ab1419d47114183dd7141620441414258113d67b1913d5006313cfcea513aa9b6813a6a79a13a41679139b3db1138b5034137fc4841373f22c136ac9e9134a9a9b132c04ac1324aa7513231edf13049e5c12fb0dae12debe9e12cafab512c6f9ba12c5fc8612aee75912ae3e3f12930f9c1292de3f1291426c128fef8d127b8627125ac1461236472a122da0141229e68c121edfa211ffe3f011f9bd6111ceae6b11bfcd8711ba152f11b86b7711b659f611b5c12711b30e201199b92e117a116f115b1a201152464711374d50112d1a861127efce1112587a110b11e110ed93c710eab2d210e5d90b10e0fd5510dcae6610d2dc5610af6695108194571064a62f104c9437103c15cd103bebab102aa10c1009f3c90ffb67b90ff8a96f0ff492040fef18410fca97b90fc1f5850fbdd86a0fb47fa60fa18fd00fa0e1ea0f930b430f6bccc40f64c0770f576df40f4e8b4d0f4c9a280f4335d50f4263120f41f57d0f3916e90f3622b50f34ebb80f0253540edd9c300ed30e650ec24d050eb680710e98b9130e88b8490e7e01140e7b22880e7b19cf0e6774550e5a9fc20e55416e0e5482580e33603e0e2fc6380e1680990e14c1710e0baf7e0e0a1bc70dfc30530de862e10de5b8bf0ddc7fb90dda46a20dc94af50dc833670db4e7950db0959d0dabd91d0daac3f70d9315930d5593510d3efa440d242c3c0d1e37fd0d156f900d10888a0d0dfc650cf4167d0ce676400cd7bbf70ccfe5f60cb457d60cabde2f0ca9b1f10ca919440ca663280c8412aa0c7db9520c71612c0c6187600c3e08210c3dbadd0c20c27d0c1baf3c0c11ec010bf921380bea2c1b0bba78af0bae2cac0ba4dd410b8ef2220b8e5e440b7067470b5025b40b45958e0b453d780b3f97f40b32cd7b0b2413d50b16569a0b139fdf0b0d7a6a0b077c8a0aee1cac0aed36900a91acc90a79c5940a5dfecf0a4a6df80a4a5fba0a48e2620a3c3a770a1d37510a12218a09fe4f1f09f6f19109ed0e6309d3bb6d09c9419309b21a19099d06240999a109097d8359097c6683096ea2a9095df8a70943e623092f79ae092d685f09275d8f0926529309252b7a092244f7092033480913889a09079db908fca5a108f86f6408caf8e208bed36708a4cdd1089fd4f208810c840879922608608a9a0851a0030841b0ac082dc22408167cfc08107655080e0b7d07ffbfec07f104a807e7afab07e33ec607d98f0607cf71c007c816f807ae508907ab062407a757da0787f1d00785e0dc07766f2d07748afd0772215a075a29480742ae660737dab20729f5c50728d7370725d8db0703ae780702fe0106fae2d506f1192306eecd8006ed4ee206d3d1a906c1ba7b06b9d07d069cfd8a0688a68d0685130e06735748066e73fc066c3ae5066a79100669a6fa0661464d063f9977063f720506149a99060d16b206042dba05ced13105b950fe05b6207f05a7ebd705a2d40505a27ccd059a151b0591a9810587f9ff05822393057c40dd056aa18805614601055e17c2055264c605464c1905462523053c28670522b4b205156ea00510165b050b3a6b0506737904b44d0004a9223f048b157b0485c9a7046d97cf0462487e045c89c60451f0a5042e59e2042bff20042bf32d041a18750404b65f03f73f8903f3862503ebd5e203e270ee03b0f9fa03a6ec3f03a27650039970cd0385f9f903708ff0036f0c8f0367c805034740ef03396aff0325593a030c5b3d02eff31202e9f5f402d12ebd02d0815602ccb95802c6113102bd9e5002a415cd029ddbbe028de5d20282f1b0027a44300251753e02440e5c02390b9b0231fc4602298c94020e5ac602066b8c01f3931301e767e201d8add701c88f1b01c74bb201b71fbd019cc032018ccf5a018a74980183e219017f34ad0170c9980161fdfa015f25c2015ced250150ea0e014e6b05013f3cd900f2acb700ec46e100e9e53200e2e3db00dc563e00d8eee000c8be1c00bbc57c00b1c6a300ade00600a6c8c900a2f48900a24a190072d81900728b41005525f3004f7c3d0048e5aa004708c7004271300031915d002a70d5001e6a2c0017d51f000d60fd0004159d000300e4
  | 7 => 0xffe5cc58ffe3c7bfff17074cff04c5a1fef78fd0fec6d0ccfe97b8f1fe8611c2fe16dc67fdffb3c8fdf1e587fdcbff0efda0f573fd8d021afd6715d1fd6629d9fd5cea6dfd59f53afd4cbf69fd3498a7fd334625fd20f8a6fcf1ea93fcdb415bfc2be770fba2e1b4fb9b3840fb9901aafaa87344fa92582efa6935eafa073541fa02bdd6f9f8114df9f2b0f9f9d2bdc1f9a07278f964a808f93c2f96f902b30af8dd81abf883b104f87d2103f877c09bf833060ef82162dff8002ddff7c7e38ef7915f2ff74f9adbf6926e99f675bbb0f5e09ae6f5bf6a6ef597682af57fec59f5330932f4abe4c3f493a3c0f48f440ff47016c2f447f003f3d8190bf382f29af34ab2e9f29da300f245686cf20a5a3bf1fd25a8f1e593cef1e193c5f1b521b9f1981b26f17c4e78f13502edf11a6276f0f475f3f0f0cb42f0ed5011f0e7e54cf0b8e722f0b681a8f08b4fa4f087247cf08598e6f02c0593f00ea223eff986f1efe89658efdd7a7aefd4e566efc7ec38ef92d28ceedd0274eedc8b76eeb816a1ee774c58ee5ecd14ee5a2047ee4d2cd9ee3dc5f1ee15d104ee079b5cedf987c7ede40e5eed92b2c8ed76083fed4ef77ded472891ed3d98baed39f2c0ed2471e2ed045dcbed02d235ece9b230eccfae18ecc874b2ecc6c0e2ec2993a4ec0a78dbebf48834ebf2fc9eebc44e57eba6161eeb86bb75eb7983a1eb59c4c5eb453be9eb3cb68aeb0fc7eceacf245beacd98c5eaca6628eac07480eaade733ea95ebb9ea6147adea5b2f33ea49ef2eea36f003ea2fbf72e9f5e9e6e9f40a35e9ea6c87e9e544a4e9c06cc7e9ba9091e9660537e96479a1e954bea5e9517216e947f8bfe9414b86e9248b55e91f01aee900bfeae8ff3454e8fa0acee8952cb8e82c0e3de80cf374e80a0a58e8087ec2e7bb6c31e79eb47ee77e9286e75626e4e74e9176e74abdaae7475669e73653a0e72c0d94e7013df9e6ec7e45e6c74d97e6c6c847e6c2ef19e6b91d52e6ac28f4e67602a1e660fce8e65f7152e65da9cce64379a6e6399563e60897aae5e8b23be5da5b2be5d19e4be5d012b5e5c04b7be5bc5fa4e5b371d2e5687fd0e566f43ae51e89e2e503c72be4c91ae7e4b663e2e4ab7b58e46ccd4fe4270545e41bedcde3ee725fe3bde6cae3a11af9e397f055e397a6a8e393e528e33256a3e3314b38e32e882de322671ae30c1836e30469c0e2f33bf0e2df72e0e2c569b2e24f8c33e239d98be216a8cae20972f9e1fee14ae1e6b45de1e36659e1de0a79e197f4ebe15dc6b4e123719de10c86bae0e5a338e0ce4bf5e0be0280e09be506e08c013ce07d9539e046b32be03f370ce021bc4be0184fece0143601dfae8487df6e17f2df69e877df54e35cdf2325f0df219a5adeef9e0fdec66b27deb4c4ddde9eaef0de55a4dfde523561de2af948de295413ddfa7413ddf8e87dddd884eeddc79e94dd794b17dd788ceadd67e930dd4d8db3dd191e55dce92e4ddce40508dcb86c24dc91b85cdc84828bdc800fd2dc507635dc4fdb0ddc4fce9adc4e12bfdc13e0d0dc13047ddc102bf3dc0948bedbd1a85ddbcbf1dedbc07c70dbaae6a6db947eccdb76778fdb575df5db3446a1db099c7edaf98f70daf0bb9fdae3e4e5dab5bcaadab43114da81fd6fda7d1b77d98ba283d97ac5c1d977c5a7d945eb38d92fd46fd9158074d90b23a4d8f42ecdd8e815abd8dadfdad8cdaa09d8a63d35d8942dbfd87bc507d86961ccd85c2bfbd85820ecd8205678d81ecae2d812a68cd7be0ad1d7bc52f3d7a9a843d73fc3b9d732f5c5d6d06dd3d6c92251d68d6eb9d675bd72d63ab5f2d622e0b7d5f4fef6d5e65ed5d587a9fcd58631bed5818729d57d405ad578fbedd571f9b8d529c100d5120415d511670ed5077ddfd4f52989d4e70f64d4e5295fd4dfcd92d4d623b1d4c0a285d49e3931d484ebb0d4753f30d472514cd442c206d413a801d40a6661d406d9b0d4019177d3bfc586d3ac22dcd3538b93d33ba155d32b534ad31f7fa0d31249cfd2fa7981d2e61f74d2dc2d9ed2a0cbc1d256a662d2451a85d23cb774d2244dd1d2186d1cd1f16115d1cd4cacd1730e7ad12a074ed10dc92dd0fc3719d0faab83d0a49acfd08412ffd06d9cb5d0189f31d017139bcffd2350cfdc7fcccfd5d6bfcfbd9bb3cf743d68cf5b9ab9cf519e13cf37e67acf1d1044cec23f76ce83a6cbce6e062bce5920fbce4ed98fce2fbec6ce2757dfce0f349dcdfae5afcddea78ecd91c734cd758913cd5fe366cd56e995cd397c40cd32c0a1cce5ba6bccd67351cc9c5aa4cc80751ecc7a5c9fcc6c68becc627b02cc0e1626cc0de615cc0a0e52cbc3de51cb8b4b22cb89bf8ccb6a8708cb4f8c1acadecc5dcace0221caca7d34ca4eb83bca45232fca0baaeec9e0b21cc9d99917c9cbe662c9beb091c9bd6905c9a665a1c9a3d875c951537fc94d3283c9331e8fc9265961c8e83504c8dc040bc8b3de18c8b20125c8a4e122c876bebec865f298c84c236dc8351702c813c71bc800d5cbc7d8e6dcc7a79819c78194c2c780092cc7302f33c72b35f3c717b958c6f985bbc6eb153ec6cbf18ac66a0275c632b8dbc617e98ac6077d56c5d6fbbcc5bc1bf3c59df61cc5479d1fc4de7ea4c4bacf9fc4b47bbec496b81ac4035057c40157a0c3f61e59c3a65dd5c32d98f6c31886a1c2c853a9c2c2c5edc2af99dec2a2db24c208a867c1d329adc1d19e17c1c3252dc1b114cdc17a2947c15708dcc145d25bc110f7a3c105b101c0a9eb43c05ad00cc02d5fbbc02890a7c02852e2c027d35cc015c7a7bfed5efbbf99320abf8d10f7bf30138fbf1759c4bec1213abe9924c4be85e1b6be7d08e3be3fb058be3571debe16ec1fbe0e43c5be029ec8bde506d0bdddb50fbd760c1fbd72b189bd7072e7bd24663fbc50a846bc42b947bbb67886bba00bacbb38fb2dbae78922baafb719ba9a9caaba8243d5ba60bd08ba2bbb7eba1f6113ba1b3a66b9ecd844b9ea9022b9bb2ae1b98d19d9b98b8e43b9727909b94f6ed7b909405cb8eab9afb8ea8f83b87dae5ab867324eb844a980b825a874b7e806dab7e280d3b7c207d2b7a21a7bb796554cb77dd68bb7532236b740babbb717d5f9b6ea03bbb6ddf657b6b4c274b6a1f920b67283a6b65eaec5b65ade02b631b8d1b627ede8b6109635b6080062b5d728e2b5ce20c0b5b1942ab52a5045b5134e5eb51317a3b4e29c89b4d40ba9b4c6d5d8b4acea06b4a8bce7b47d5069b47bec4db45557cab41f53cab41a9a8bb3cb93e5b3b5d1d6b3985465b37deca3b3797d65b33f9dc3b335cbfcb3143818b30f7e33b2e9d790b2da5876b2c36673b2b911a5b28fadceb27e960eb26322b0b263166cb2546231b21f0e1cb21d8286b1fbb118b1ea1a5ab1e7ea37b1e52e7ab1e3a2e4b1dca395b19d3572b17227bcb16c3879b1448c9ab1282a02b0be547fb0a4a9dbb0958bb7b080fb36b0747516b07235edb04c8ab1b03a9574b01f28c1b01bb5e9afe51679afab36d7afa55fd7af8e9e05af7bf7feaf72e2adaf42185caf364af4af268bedaf250057af1d217caf0b759eaf0b0056aeb973bbaeb6099daeac3deaae6432eeae50c450ae45cc53ae3abfdcae26755dae14ce2eae1409adadf7d294ad7bf2e7ad5b9a54ad5a0ebead3ce9e2ad073e87ad011184acec944aacc04f76acb93671ac8375cfac374095ac2bb9adabfbbd26abee8755abbc0a2babb1014eab97f260ab7d0947ab70f38fab578fceab4a8c1dab32ad13ab21a2b1ab10b8e0ab0149f6aac3cad8aab88436aa9142fcaa8fe3fdaa3d8317aa3bf781a9e032f0a9a1da63a9816d65a93f647ba9369e1ea8fcbe7ca8f0ddb0a899d939a892ea11a8675c0fa8669b1ba86198d7a85c098ca80dec41a8038b74a8028217a7ee2cdea7d40c9fa7ba35f7a79a6cf9a77751b8a74a2393a6f79396a6f2ea68a6de5747a6d66c90a6b97553a68da51ba63f617ea63e1befa633271ba60f334ba5b8f36ea5b7dc60a5987b1fa596ef89a552dee1a5156a12a4db76a7a4c934d8a48f5536a4732a56a46a41fda44fd44aa431f450a42ffad7a3ede219a3ea8efda39f3db9a370a461a35e837ca34a7879a3473191a3450f6ea2f56501a2f3d96ba2cafc5da2a840d4a27dbb04a233cea6a1f9ef04a1d0b2a9a19a231ca1978770a1941863a18c06a6a16c239ea1642fe7a1551319a14acbfba1492881a113d24da0e81996a0bb6d5ea0ad3426a09102c7a06c017da0524ee3a04500d7a02c613ca02971d5a005c1109f9d5e8f9f9d44729f6901e69f3b4c779e77fab69d920d4a9d9118799d705ade9d6552e59d405a629d1b63829d0edb929d0ccf0d9ce7a9d39cdf8ddd9cb00b219ca996459c557d4e9c23a96a9c1b8c829bbdde179bb46c499bb2e0b39bb030169b9abd6c9b8759449b4802f99b3ff7359b3019759b1e1fc49b0faf479afffe429ad5cfa59ab369ca9a5243a19a4a4b4f9a2c175f9a2bf5ea9a0cf5039a09d34399f237bd99c6fa5199bd93b199a0a84399989cd1997a74a69961b5049911562b990318ad98fc3af998f6190f98ecbd7398e4432698bb52d998adbe1a989b78ac988e26039888c73a9880990d986c8b08986aff72985efda99842a1db98172d1897b2aaaf97885a41976f5e1697636361974bbe999733953096c1f2029678f8e1965d89fd964c3b7f96329365961f3b1d961569569609ca3b95fa443d95f8549095c974ea95b9f5d095ad3ba9959f8bbd959ec3509594fef0956a6c649568a3979564e3ae952312bf950b5f5294efd14b94c4cbd494c3403e949fd4f4949e495e9423fa4694116749941091f29407c75c93fb89bb9354ad98932e2442931a32ce930a258b92f53bee92d625e292cbfc4b92b6a63192a64121928ad431926cb2c39267da7d9265dd51924d87b6924a8c5a9221b5b691fcbed691a34a6e91950cf0916ee667916d06be915b2d4e9140a4e89107c17190db4f8890d6863b90c001a79039b7369012977590110bdf9002ef2e8fcc31a48f841b0a8f8401f98f73328c8f5d95368f56353d8f5612318f1214538eddb8df8ec6b3948e9c8ac18e891c4a8e7287db8e67fe6f8e5e93058e5d95198e5b692d8dec1fb68dd89fd28dd4576b8dbd384b8da584628d6f81578d6743ec8d62bbf08cf937e28cdc4a1f8cd199288cb7348e8c6943898c59e58c8c144f488be6a1db8be6062c8bdc5bd68bc9ef6b8bc92cd38bc0f5328bb764f68bb6e6468bacc2398b8f4da28b4116028b16b1c48b0e9dc48b026e448ada389a8ab3a9f98aa569b98a8eb3198a8af26f8a7fb00d8a7f780b8a4dc7228a3adb5f89e881d589e47d3b89b381eb89693fc1895a14328937e8678918305388f357d988f1cc4388ee1fac88d4a7a48898158b8896638a88814b92886db2e08836536187f0f50e87e7b32487b535fa87af43cb879f9873878bafc1876ef2908749fbb08748bed3872a277787232e1386f8b35786d99ee986b960368699d359869685c58694fa2f868bc35386751a35865041bb86472113864624a78601759a85e0df5a85de029885b0b2b185b027a5857dad81857b9b52850fd529850e79f384ebecbf84ebb55e84ea29c884e3e0f884d98c5e84b4957e84b0500384a50d74848ad1cb845c8e228425b576840516d683f36fa783ddb3ad83c1758c83b97bc283a092078366b26583411c58832c15b18322145782bcbe3182b1bdbb828e568b826e4aa1826b63d582489f40824286c7823bd8a182257f738202b59d81cd61c681cd1b3681966908815d2c33812bd89080ffa72380a80fd88079944b802757ff800ae7db7f83f4eb7f600ede7f3552e97f34217d7f0f64a17edd1e3f7ea91f087ea3798d7ea0c5087e3a5b127db56cff7dae15c77d90761f7d5477437cd1d5177cbcf8c07cacde377c8563ea7c32864a7c0345607bf8a6a87bec403c7bbf07027bbec7067b9d7e957b842e137b36e6e37b2a6b1d7af722577ae9ec867ada93837a846da17a79c3487a786e787a420ad279d1b09279666a347940ac81793a041b79081863790338a07900247978c1dafb78bcc31878448108781fa0b8781f8a28780f11a677e393e577e289dc77abf448779c77227795dc1a77953e6a776f1282773d3d6f773532e07719ff0a76ab464f76972af47687fcc8764181ec763357fe76232f7e76091c557607ae6b75f660e075e77f3275ce12b1758a57fb7585de7b757c0008752e8c4c750075e874d8e8b574d75d1f7476e8ec747690537450fb45744919d4743acaa8742bf08a741be43d74171ba37415d3c873ae69ab73924ca9736791cd73393635732e4faf72ab9eba729ef112725b798e7235d29772341ec77223f77c71e3f90471b6a75371a54c9871587916714559347100611c70dc3005709c23c5702ba2fa6fe278206fabf34d6f8d877d6f8896496f8726f06f7213ab6f5e93636f4eb65a6f1bcd636ec987146ea38f086ea130cb6e8c5f936e7d94bb6e6768b36df6698a6ddc56896dd233b86d915b346d6a8fc96d369c1e6d35f0346d267c636d150a336d08dd2f6cf8bea16ccefd8d6cb3711e6c9f070e6c8d4a666c730d0d6c6f70406c6bf75b6c5b414f6c2805196bf078b76bdaf30e6bc0377f6b32db1d6b314f876b2274336b02d8376af7b6a86aeb6efa6ae87f856ac7c6da6a9d92ea6a3005136a163af96a105b0069ee0ef369da2b3469b82b3169a868ee69a6dd5869884217691c405d68f8e37a68f5645d68f1e8b368e82e8c688fc4ff6876b07e686b6a92686956ad6845696768349948680c6ac667fdcfe867d156d067ca684867c37e52678ee12667830f71676e714b670552d066e706ed668c7486666dfe1a6666dee266464fbf662158df660c849965c7e477659603e965938070658e04d5657de7c96576ad3165729dac656567db6527522a6518a27c65060f1664f3e9cd64eda93f6462c8156461b432645592446452a185643f5092642378806421ecea6416899563e4143663667408633d643c63302e6b632cce5263256050631e497362f66d3062cf624862beb05d62baeb98628003366278df7a624a6b1f62462394623770fb6210b9bf61e980dd61d4451861c70f4761941b6061806262616effcb6161c9fa615591396121b942610470af6100e42860fbddcc60f04bec60bff8f060824a326079d5cf60784a39606c9ffe606b1468605e1984605e0d3d60547b386018bf645ffb21f05ff9965a5fdb804f5fb12c025faf9b865faa07a15f9747135f8781075f3e1d785f0bbb045f062ac25ed844025ecf3cc95ec206f85ebf33c35eb34d225eb3491d5e9e64605e9a320a5e796d805e72612b5e5088ea5e3fde2c5e32a85b5e2a92755e0d1bde5e003e715de659725ddf34145ddd01d95dd6bfb15dc989e05dc12a4d5dbc8f6e5db1651a5d74ce315d580bd25d4676cc5d17f1e25d16664c5ce5f1f85c5efc2a5c5aed6a5c528faa5c0baf0d5be915bc5bdfc1d35bcc4daa5bbacaf35ba669c05b8dd1555b8c22f25b6d58dc5b479ba75b3b08825b0e236a5ae930d65addfa3f5abf84d65ab13fc45aafb42e5aa504ef5aa27aeb5a9e78315a74dbc45a4ebbdc5a260fa35a2303ce5a14d03a5a1256a559efd95a59ec300159d9351459bd2978596d12c55945ff9e5941517a5906a6be58b4153d5896c2465877482158589de9581809b0580e29a6580ca9cf57f55b07579165d1578430005753eec85750afba572d8d745712b1f256f6b8fd56e3185556d1c21d56cd9f3c569e3b5c566d39495668b3f4565b7e2356566e6356459ca0563d325e56274fa656257e67561ff4d955f9703955ea001555629bdb554698cc5524412c54ef47a354684f3d5466541c544ee7895438390a542f81e454237c48542178f5542134f353fad8c653565a1b533fe4605323fc8b5316c6ba5306d00752ccf06552b815cf52a548ac52990a195252d0825251b1055244849e522cba255227d22051fa5c2b51c8cfc651b57231515da686515c1af050c8806750c67bce50bce9ff50a9fdf350a2e10750a01de9508e96595081608850701e51500fe27a500e4dd84fc8ae204fc2189e4fb30d804fae9ae74f89a4074f643a4e4f5d42a44f23aee34eff2d8c4ec54dea4eba90684eb290514eb1e91c4ea07c744e957ae34e435c3f4e0ac9d24db17bc44d9f7ca64d9570914d7d30444d6ed0624d5b66804d4803444d3b89254d2cb26c4d281e224d1419ab4ca377f04c419f154c3081c34c1561634c06ab5d4be68a2b4baea2304bac96464b72bb414b364ca64b2545024afc66884adf136d4ac6004e4ab5f1004aa8d9f14a3bb9c4496eb585496a76fa495d4129494e2d2a491e67c248ebc31b48cd802248c872ee48b755a84886df12487ae4584879a94148753688486da22f484ad23f4848ab4f48082b3347a32db447654bb4474c84ab471da28746803d0a465a6ca04608930d4525c0ee4524fb25451ef06c4500ca0e44fa6edc44e15a5b44c2359644b6619b445a67e3442a798f44236af64407cd4243f98b0343ec553243dd26ec43bb6dd043a1e0ef43a15c5243997754437ad72443735063436ffcad434b89324309154e42be490742a8df3a42845d1542789a8f426a433b41e0216d418054d841726710415e93aa4159393141590ada414b166c413413fa412f2a7340ef592c40c5463d40a873144097a71640738c8f404ebe133fefd4a33fe29ed23fd584713faca7633f7120c43f295a3a3eec60e33ed203213ec6c26d3eb281413e30f4f83deb0c3f3dc207de3dc03b163d5af5c93ccbcd5b3cb45f083ca6d67b3c9c2e343c8df0b63c65cbcd3c6440373c49ca1f3c1bd5df3c090bd83bf3deb43beabc8d3ba8c7553b71be183b6e637d3b43fbbc3b2f97773b29ecd93abb32c73a953c523a78cd813a4e47b13a41698e3a3f5c203a3433bd3a3426253a2bd42a3a28ed1b3a273e983a039e7539ddaa2139c2b5af396aafc939544cf33928421e390ec24c38ff923338f6fbcc38948bb938864527384a9d7238328542381998fc37f3072d37a5a328378ff87837766f9037405ddb370ad5de36f77adf36df85a136acb3bd36510bb7364b33df3649a84935b9e89635ac8dbf35abcef635a4fc6b358796df354caa783546534b353dd4f8350c73a934e7ec9334dd5bba34d9f98534a2ee2c34a09ad93482a7463478d383347306d93450df1e34113c3c33bbe11c33a82a0533a81dc1338d7d4a338bf1b43382017a337d5bcf335b0020334fbbab332ad1ed332ac4cb3265cde63254a9f2324dd11c3237bbb2320aeed332048c30320163a431fb59ba31ee23e931e2e44431a4eb443199179231918676317ff464317ca5db315385a730fa596030ea672c30d3a55a30c35eed30b7ea023094b3423082df832fc2b7c82fb569bc2f75ed092f0ff2892ef86d542e9d874c2e9975cd2e36f0ae2dfd110c2da1f6fd2d69c7b52d64c8462d62c3e12cf3ff182cf2b6e52cc2c0702c8ae09d2c897aaf2c7aa2592c7a8c572c5f702c2c3a12042c32c3af2c09bccb2bda56172bbc09c42b3e6e7f2b253a452aa50d4c2a8d4dfd2a80182c2a536e5b2a46388a2a3167532a262e032a0e9a1e29e8268029d4ba7c29bd0f88297c5b6f29737ce629635a7f28f55a9b28e190ba28d7976028bfc04e2881bf1028780ec72871dd6e286681f427f715a127c7d94e2794cbce278795fd277e47b027367eeb27354e1f272b6a10271617ef26f18a6e26e5f566266055c1265ff469265565a9264586bd2637a4062633e1ec261caa3025f7374625dfb6d825d3774925c9da3525bca4642563fa6f25566cf8254b26562539ddcf2523daed2521759c24c4b7f224c2c57b24923801248ad8502472d510243de7ac2432e7e1241c367423ed482923a23dd42393a0f62376a535236665ca22df2a7122d6832522abc2f8229e8d272267f648222d0f1921cc35c321cbd4ce21b05db1219ad06a21921e9b216d27bb20a1a538209196d72054d567201f28972001442a1fe581011f7443bb1f49df0b1f3bd50a1f0d47931edbb1781eacf3711e5849661e583d221e265b5a1e1d43491e06bb001df9852f1de160691db8f2b41d8807211d64da4c1d513f491d11aa681d062f031ce32ced1cdfea3c1cd2b9331ccfdbef1c7e1e751c6c5d341c0d306f1be5de3d1bdbcaa11bba1d1a1b9a868d1b96ad021b93d0371b711eb41b6809631b63a4e21b5d68911b566f111b4921051b373f121b14b3571ae4f1031ad8d5a61aa4d7131a095e0819ff4e2919cae91319c8cd0319ab4444198c51171975faed196aea1a19438a751915428118f8eb4e18b3a2a41895fb8b18789c85183e24f5182f2d36181d72521801c0f517ec110317cc4edb17c71a2317629dc1170d327e1708abf416adaaec16691c3c16619ed4163ca7f4162d5f8c16248c2e1604bb7615f6c40615ec0cd115c132b315c0aaa0159b0ed715566e9e1553c47c153024a114846d9a143ce7041427f0661422ac2a1415765913fa393d13a3f84b138f93af138edd191363d88c1339dca413037c1e12adc834126a73d812489a71122440d9121edfa2121b1bd311deaf1c11b9082511b86b7711b5c12711af6a7511374d50111d43e110dcae6610dacae910cd951810c0c83d10b7b78610819457105c170a1012c79e100b4fed0f78c6150f3622b50eea8bb70e9d678a0e91dc8d0e5a161f0e2fc6380de74fb80ddc7fb90dda46a20d78e6fc0d5511090d330bb50d25d5e40d111b720d10888a0d0e14d50d00df040cc0cdd30cb724d10cb457d60ca9b1f10c8f60f60c4775990c2a7a070c1a9d080bf921380b6fa6c10b1234de0b077c8a0b0471090a902ad90a5dfecf0a12218a09d127c809bdcaf409b21a1909ac30e80995314a097c668309091adb08caf8e208c678c90880d7560873a185083358c50812fa8d08104c380802237707e0285b07ccb7ca07a757da0785e0dc0781aa580772215a076a75aa075a294807548c5e07457eca073dcf07073671210729f5c50688885e0685130e067943fb0671d4c1063f645905d97ca405b6207f056e4eff054c70e8053efb8d0522b4b2051ef369050f0135050b3a6b05067ce104f230e504d77cf304abd31d03e351c403a27650039970cd03936f980380c1cc037e0c77034740ef02b8414b02ae68570288e27b028756e501fcd38501dd0d0701be9ba001b5d03301a1088e0199861b018a74980170c998016197ba015ced25015461e9014e6b05013f3cd9010397f000f53e5300e75a7900e2e3db00de497500d86e6300b1c6a30072d819005eac0d004eead80024cc6b00068dff
  | 8 => 0xffe5cc58ede40e5eea6147ade9517216e82c0e3de6c2ef19e65da9cce5687fd0e566f43ae3bde6cae32e882de2c569b2dc800fd2db575df5d812a68cd57d405ace5920fbcd758913c8e83504c4de7ea4bf30138fb6ea03bbaf7bf7feaf42185cac8375cfaab88436a79a6cf9a2f56501a0524ee39911562b95c974ea9221b5b691fcbed68d6f8157865041bb83f36fa782489f407235d297688fc4ff670552d0618062625dd6bfb15dc989e05d580bd25a74dbc4580e29a64eba906839c2b5af33a81dc130ea672c
  | 9 => 0xe2c569b2
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0x2631200001e312000009321
  | 4 => 0x33532000007f3200001983300000e430300013e35000016a2350000c82150001bc3400000dc32000009c3020000112150004023210000da34300003332100030f20500005321400003d3020001e23310004182030003b134300003d2140000a43530000282040003e823000056a22500006b21500005321500017030300003d2150000282050002d23430000a43300004e92250000f632100002234300041a30100002635000009e3310002343430002703300002b020400027034000010630300022930400020820400006b3120003753100001733530000af20500007f2310000b73510000b22030001ea30400005e353000075351000262341000581321000002204000185341
  | 5 => 0x5583510000483400002382600002027230000de3500005852060008a2360000c373600008c4260000e8320600093321600086530400006365200091d2040003cc351000cac310000cf5360000a8d2400002e6350000fc8206000282a410007b52410006c7226000b32205000f66340000a5b204000da5250000d8d36000034b250000cb426100012526100030b204000025654000024623000ed5340000e5a3430000a12040006a02150004df360000282730000e0322100089a304000025a1000024f263000d15206000ff8302001104260000ec8205000245262000e433400001102040000693300007a834100008c3050007a93600007f5b020005b52060002ea34000111f350000ff52600006f3204000f9e260000334351000d6b20600047aa1300040c3130009e6205000f543300005f43010002dea1500074426100086d205000202a42000df03210008d82060003892300008803600009022600000b3220000401341000d1c250000054220000d053600002eb3600011412060000e52100003a9323000559321000257226000255215000c4a26000013e21000032360400051335000005a312000dbb3400007273100006ed302000c3c2020005b520500041f20400041832400052b20600026e35200113a35000035e22100096020400015f202000f7826000051431000056934000012d212000f70360000666260000a013040002c83150009343600000b0720000e6733000001d205000e8221600023a226000dbd225000b612050004ea3500008d03600003c62250006723210003bd3240004de21600059d205000941260000899340000bd626000069b26100047aa520001fc362000d416500005772050001f735100052b20500038a204000828206000d81216000e4422600100d3040002a42250003cc36100048234000088c2040006d9304000ed420600036a3130000a821200079825000017b205000c432600000813300005423120003013500005f6206000a112600001bb2260005cd2060000743020000247130005cd2050002412300005152150000ab320000eb82600010be2060007b92050000003100004b126000007332000030a2350009ca205000b7726000022b21500056f250000bcf25000000d3500005e826100113a3600001172250003343610002d8360000b8e3410004802060006123400001d92100001742050007f03020001413300005da3600004f23500005b12610001072160003ce204000d772060003f9340000ef72500000502600004ae260000eca3600000c8205000c62206000ac735000004026200053b216000001223000e132060003d5361000585204000c293050001a9250000a3f340000263221001105360000756260000d3b206000fa16520005d13210007e6204000bf3221000fc82050000101000004182050011be26200019322500025925000040f205000060236000024720000a3b2060005be260000053203000686206000016201000dae2150004312400007df221000ef52050006913310001c321000057920500041f205000031203000bd534300012b206000924206000e25306000f613600000f13600007c92500000d32060001e4205000fa9205000c2a3600007d13600002ec2060004ea32100004430200094a2060004df321000f273600004a42620009ab36000004b61200038a2050003ce20500021021500108a2050008ed2600002a3350000b9a2060004df3040007842050001af360000ce3363000a153410009c63500001562040008ef20600095960400059c21600015a350000173320000d25350000fb53600005912230000ff3300011b5206000151204000c21226000adc22600060526000088635000013d205000300303000e59260000347a41000afc354000cf936100046f3510006662500009ca2040001222040011412050009432600000a83130000602310011b520500006d210000054213000a1536100051136000042e34000034a260000087340000201202000dba205000347b210003e823100097920600033e33000111c2600003de2610005da340000394360000eaa2060005e82060003ca2610003d6350000d6136000062d215000a7e216000c7c2050000a120500087f34000098a351000f313500000d93020008e73120000552060000f02230002b7a410001bc36000096a361000a622160006f3203000349360000d4a21600066a2060004a52500000b920100099d20500005121500041e21600034a261000f14330000e34206000af0a03000f663500003723510006c836100007f35000033e350000da5240000bd53620004f936000002c205000c0c34000000036000007a220000ea334000042a3600003042610000522030001a62600002f824100022826000103934000027321500029932000032e331000a852060002e23500003cb10100068936000019522600095a20600056f2400001293620001e4206000421203000f3136000031e3500005173500006b42310002f7350000436250000b28303000c6d2050005842400000052040002e73400002732160000f334000065235200048836000064d3610000a8202000d1c240000888350000e3234000097c343000fc1260001143360000b2f30200101d36000000e205000afc3030009ab3500002582240001382310000de3400007d3260000f3e34000022c2260000b2361000fa6341000211221000f1626000010b205000b18323000bb43060000d22040003b73600002c0205000901313000003221000a56360000014a52000afc36300015120500024f26100007934000061a22300093b30300013d2030010242050001d72210002ee2420003f33130008df354000b032060008103500006c07350001222050002ee2140002bf2020008d13410008cc34300076c204000d1e20500037b20500056936000088e36000073ca050001c321500009b2300007e426000014c2040000de360001199350000083226000fd321400001a360000a0b205000c3e3400002143410002bb205000f593510002043300004952030001d22610006c07340001cc2310008282050001c321600015a360000c4272000004e226000fe836000012e2100003f63040006fb206000544350000851360000df0330000aa03630000733400000a1206000c15340000be96320005ae20300090436000019726100034e2600000f33120003a93130001c630500119936000081836000037e3600000162050009dc3030005fe206000202b0100117a20600039531500059d20300000422500022b21600016226100051b7500004a52400005f6205000051216000c93260000060230000bc434000047b203001043350000ed33510011bf32000019c2600004182030007a335000105e260000f0036000002c206000012360000a633230007cf3600008f1206000014a130003ce206000bf322600014d202000c336140007dc33200028f3130001c9203000a2336000047034000081b2060010be20500096620500117a2050000772110007c92600001d52020005fe2050010f620600041e215000c2a350000f90340000cc72500004bf623000c92206000f7c330000ef52060005293600007452600004362400003fa3010004e8326000b05201000de93600008cc3150001043400010e5304000bf426000008c3600000bd2310003863600004883500006e82500007ec3130000ec32000053b215000afa63400034b2600000751000005c02620002c5320000dfc2060002de6040002bc30400063e3400000be7210001d83300003ed3400000c23430008192040010f62050008502140000772610005d63140009792050003322150006d7260000ac63400000e334000027c304000bea3500005a6360000c26206000a752150009176500008e73400004f37340010b3360000f113600000502610000e473000007d3510008d13630002083600002f52050007063430006c722100006e35000006a351000b4c3020006ff3430009176140006862050000793210000292630007c9240000da52600006e436000016d2260002012620008fa363000a6c65100021f36000022925000065633000063e360000cd726000000a2040000042610007e52060005262210003963130007da2060008e221500062c203001180250000c953500011412040000c310100076c206000ccf3500001fc321000c9220400009e250000b142040001af3020009a2243000000350000bcc26000085320600062520600035d351000d663600001a625000037d741000e572600007dc73200083b36100111521600002e221001139350000d1c260000bc036000026e30200099d206000a962240005113500009c02060002a422600071431300008d3600001013310009df65200021520400002f3200003477200002dd3600003a63030009cd652000c6035000020b750000b55340000ba73400000463600003953610002083400002bb2030007fc215000614243000031202000538362001143350000958205000c4a2500001d92150002332100004e12150009b52210006103210004de2150001341010002f4b02000c6c62000059c2150004802050002c935100070a206000cfc2100005b52030005ae2060000ce301000eba2600000ab3120001a6220000635205000bed2050004b23600000343230000992210006212050000402230000e47100006cf20600066120300027920300096f3600001bc33000108a2060007413500003ce203000a64260000e132030008ff654000f753500010242060000c4360000bd62500007a2363000a0e2620001b62200001d721300040121000047e3410006583300004db2620004212060002b77400008ab2060006be3150000d320500052b2040007dcb32000559343000fb535000084d2430001a0350000147220000c7c20600026a3310002cb3050004e234000057c215000bed206000a8520500006d2610005402200006d93030007143230010b33500000373200004fc2160008a66520004f026000039f26000082924300070632100008f3130007a33600000843600005283430010e5306000baa30300027c36000062e20400010721500034c203000213741000af96040006e13600008f123600047e351000df835100004a340000a3b205000bb120500087265200020272100094a2050001293020002ca35000012726100061c3040002422230001ef3200003412100001b33520008496520007c82430002fe7140000793200007052600006fc3600004d6343000c15350000c6d206000e5925000070c2210004342040005122050000b72500008346530005d8206000fa92060008fd204000cae225000c9220300068a361000c4a24000009a2010000e2350000bf93600004b2343000b242600007832430004892310004e720400019f721000ef321500057c2160005d9305000fc4260000386350000d7a35100019d33100074f2600005e8205000c722250008d8204000ff030400017972000042d2060002c72600007d063400022c2250007cb6520001ac60400074b221000478343000c1536000012c35200095a205000b693140007c565200059925000046f343000149b020006723610006873600004f2360000793350000c26204000bd6240000c34221000b793600002ec2050002b7a510002a33300007083500004512160003ef216000423321000ed53600008ab20500004630400015f2600005992400007716520000f13500004133430000e47400004233600001c3214000bc9360000ac736000041021600059926000010832400104336000024a205000bdd215000ba46130002863020001ab2230002bb20600087161400069c3040004d22060000be7410003d5332000084305000c9220500079120600024a2060003c1321000dc92050002c8361000d823510004e531500008c3300000de3300001ee2400006f3206000bea36000026e3420007d325000028422100083036000047e36100108535000035d36100039033100004835000021c2050003903600004df30300052836200000e2060001683300002b7b210008513500007a420500004bb1300030a2360003d42050009812250006bc6320007f561400024c2040009c0205000ee2216001199340000c2620500045f2060002cb3600005ce30300040f20600095b2250002137210001f734100001472000091d2050004ea36000070a23600008c34000026e3620008716150000312230002c936100088634000025a2060000402210001c636000029b351000886360000d7b2500001a926000034521500045c3050002de3320005093600004fc3630008ea2050007cf3500009562060006a824100060f360000a9820600086b2150011412030011a826000009e240000744260000bde3600006d22240000cc202000004310000a053500003d8206000b793200007d135000003b310000f00350000dbb34100091d206000f9d360000871730000298321000af0a02000c722260007f56150004f3a530000b07450002693010008ffa010006c0631000f1b3200004a0362000ee660300074136000096a31500030633000057136000026721600076c2050001ed2050008a33510000ae3010009e6206000ca1205000e1f360000a05360000c342250004753610011423030006d9350000083323000bef20500011222300009710000020c21000032c2260005f0360000129332000085a0300054321600005c301000e36260000e112050003962320000e472000095b2210004212040007502050003db3500001b33620006262310004ba2600007f8225000ffe306000bdd2160009f422100016d22500054b304000c6f2150002dc2260005f72310009703210006c07210001eb21500053f634000ed53500000163020010a7205000405360000ac73400006ab2060001bc32100061a26300059d2060001af31200080a60400005b3210008ef2040003cd362000c6f2160002b7b31000202b02000a2f2040003cf362000967206000bcf2600004f365100013d2060002de732000f663600007a52600002403130001222030000e236000018821500012c3620003d5301000478202000347a51000f0d2050009a435000070e2600009a3340000c3a2310008e420600014135400043d2060003bf20400088836000053832000044c2030004e536100018922500062b20600096c2600001e81000006252050001f7361000129343000bbc223000bc5206000b7135000001a3100004fc21400006a3310003236150006c0a420009b220400043d2050002e636000000a20600026d26000030a3600001f122600086d206000de1350000f5b360000f13350000e25340000cd03040007432060001522210007b62040008f92500009a3350000ffe3400001202050002ec20400025822100116f350000e8320500087b31200044820500056f260000f003400008d62600000a52100008103600003bd2030004d52420000b2332000f3e3600002ee2020004416230011302600004a62060009e93610001882160000e52160002fea510001e1204000aeb350000071231000d2736000088e35000004836000078920300036130400037b221000ccf360000b4f3410010a8340000cbd3500006f3205000f2d31000015c36000002c20400000d34000024936300004d301000b71360000026203000360221000940350000e8a35000056a3510003d6360000dc92060003e76520000b2301000101220000d1036000002d2100010522600004362300004df35000104e26000018130500001321000021021600005620500012a20600001a321000eb9b020000e23400003bc22100041f20600080f22400008f2320006662400007933400006fb2050000a1203000cc6210000da121500081835000037b2060007fe2150002e9000000c60360000faa2040002772130006c0a520004342240001cb36100036e6520009ca20600050d2050009f4225000aeb3600005912620007123500002a33400004bfb52000a0b2060003ef2150005432150008a235000033e3600002672150000886020000d621400063e3500003c62260001e3360000dcf306000c153300005d5225000028210000054221001164b2000091333100042c2630010e73400005673500005c620500029322100000732000091d203000f133600001fc32000002c20300038a2060002611000002fe6530003943050010ea341000c823150008b6221000f1f2040002e5630000f422050002c020600096720500006520400019a3300002f62210001ca6500008d820300017620400043d204000a8e3510001b4320000f3e33000074322400078d34000016a3600008e636000023c2430006ec2040005ed206000083221000aaf341000bef2060008d8205000ca120600066a20500009e2600002a7634000030202000c4031300030a23100021300000020b0000004eb2610002983600004f3752000e8a3600004bf7240003e7b5300012c3020002806530004bf75200082a2160002b02160001d92160002fe7120005022040006763500001d5212000c236130006483610006d93210004f234000017e320000045303000d7874100024b6530000e463400113a34000112535000050d20600101b2040002db2240007bb3510001ad2030006c722500090434000031c2620005e22300005f23600001ac0000006cd2040005da3500008ef205000a57205000193226000ec8206000eaa20500046826300019f000000a66306000c337500006a02140009733600006d93600008e630500020b65400000a2050008be2040005673600011af260000410215000001221000fe2a03000dce260000ac63600005fc32100022720600027824100054b3600003d42060000223600004a526000005820100101920600001a3500000163610001cd65200018531200053832100005f32000073b35100000e20100016d2210001193600006873500001eb2160005603600002903600004bfa1400045c36000080f2250009022610010a72060008e4205000e3420500015a340000039340000a013600007fe216000af0a10000e963500011253600007933600000db3020008ed2610009942600003042600005852050009242050005583610007892040000e40000007d92250007bb3610009043500009cd750001107303000436260000181360000c71b020000be0000001e42410009a33600006172040009d22400000992240010753600006ab2050002a3360000f073500002252600005fc350000f3e3050005ae204000b61206000011200000c9325000021126100059d20400046030400000d360000085000000282712000b322060002932040009403600005dd2020000fb652000721204000cc7260000c29360000309350000f0d20600057720400029b36100000a2030005b33600005b52040000582210001d7261000557204000a8e32100109a35000004b00000073b3610007432250007f63600000422210000e5213000367260000ae720400013d20400062b20500002500000002400000035e226000a3d6500000140000001302300007102140002fe750000421205000515214
  | 6 => 0x24810400003b6620000022200000dc320000248f5100011e27200003666400011e206000672605000021340000241102000034612000339a300004c15000000fe7140005b51000000c9b400002a9a50000004750000112272000268a6000019930500077e70400057aa5000002f63100022ab400007926060003b1a600002351020000fa7040001c9a5000019de2500026a35000002b63400065d3700003dcb510000cfb200000804030006f56060000b0b61000759b500002ef204000040e4300019937000045110000078910000005e6140000c9a400000d2605000123a020000822600000ff7300005f3a4000043bb5000064d2210000805010007c210000002261200055033000021c705000053b3000074fb500000774040006ff6140003e7101000720a600005b5f4000057766000001d623000052b300006192600005f3620000623a50000235a6200006d61400004a7040002a6605000012f41000077503000073230000367303000644b6000066db600006e2b4000066e2050001f510000045c60400002b1010002e7a510000ac615000064602000241e5100032922300000a22000004c603000040f540000d260600001262300001db10000011631000310b41000111a0500000d6640006dc60500065634300000c63400009c60400004c604000160e4300026420300029b6120006ffb510000056340001203130002c12050003d6b5000019d5050007856050006e2a600000046620003dca510002b82030000d170400052cb300002527500007bd7060006c4b600006f7b3000077410000062ba210003d6a500004c1e40000248f0500023560200014010200034120300011c30300061f3500000d67350006721000003dba50000689604000145a060006dc6140001ada31000717b30000080e4200058b71600022cb50000775b300001333500003dc6040006e030500035b360000525a020000977120001e832100012f34000024aa400006db10100012120300035bb3000022e7050004c560500052e240000012e4100006d10000009d704000077e1000022e10000003e240000626b5000019d40500075f35000031b32100002f636000111a06000683b60000241500000466a6100029b6100003b170400001f3130004f7a40000432760000525b5200029f2060004552020000483030002e7b41000684e0400022560300033c20300064470400013832300014a30500036c30200003b6040007977060005f3a500000df270000012f540000976150007bcb600002323600004caa4000040e26000000f704000080f510000f5303000339b300004cbb0200030310300028820600013520200062134300040d36000004040400012e62600061f3430002d2a5200004527000028d6030000347400001d7e50000153a21000725203000245323000077f2300025bb4200061a343000176703000040501000785a0600003a22100048970400029930300002d2400000022260000fa3500001f56040002203700001605050000192400000b07150000e722600032c2030000352500001a720500007260400073e2300000b07610002701000000fe7150002eb10200026a36000071b6040002b6a600005b550000025bb0200048c22300010e30300036d26000058b7060000d26040001016060000aa2610003d1b600005bda6000009771500029a100000248e020000f82070003c85000000e02200001123020001cd2070002153600001adb3100036da30000469605000148205000179b5000009f70600066e20600040ba5000044930300014520400006aa300002f1a300002d8104000241f3100019df2100006e20300051174600016040500019ca500002a6612000298a300007ca6040001766030006726040005e13600004cba52000276a410003e76040000fca300007bcb500007036040000804040000daa100000ff70200003fb21000055200000040e530002ea30300012232000035ba60000729b600005492310002f1a600000124040007a6b600004f22400000774010005d42060002b41030000932720004427040002442200007ab207000059a5000002b7140006dc7150000125030007d43030003ada30000034b400002a020600068c1000007bba6000021970600050c100000077f4000019de230005d610000042a60500000b26100008b2730004426050006b12030006c37060000be6040005f42070007d874000044122100026860400017820400029a60200071a704000252b60000077f200004522320004b2b600002f1a500003bc3230000862710000a7a600001dbb4000022565000058320500072eb300000fe60400066364100003e200000380b5100000db600005d1e0400032d10100023a205000511745000731b400006b620600036fb6000011c213000040f210000d6a500006d563500029310300069820400000a3100001152050003b3a5200029b7030000d16060005e51000002402030005172210001b1a400002e7b6200049f3200005ac7040001681000000c973500022cb6000015d20600002b724000415a61000015213000352e4100019df23000775b5000002d2000003525020006cba60000064716000180203000111704000138340000556b6000002f732000219100000352104000012e510003e6a5000017671200039070600035bb400000ac71600025ba320001213230003df2050000712200002712210007653030000b13600003dba400005567040002141000002972710004c1e500000232000000732200000c12200006446140004cba620003e7b610006fa70500003036000046670400018a6030002902730001ada5100001e2000001f3321000012e050001db1000002b6b400002d133000018133000052c3600007b22320005da6050000163030000bbb5000009c60300059b330000123a300000771000003c8e500004c92050004ba20300001a2000000a7b5000001920000026d1040002dd32300035ba4000006c20200069320600019cb300007852060001d910100001271300017560300004f7150007d8b400003dcb6100001321000007740500002f6340000b0a05000339716000194a6100079ba600003521000001b435000004040500014822100021425000043c203000644b310000cfb400000072000005c620600019de510005e571400064e6250001a2b500000727040005a437000068c6030000022000006f9b3000041822000030e2230001cf3030002742730003823050000d61000005e570600060da620000043100004ea221000449223000672205000352f5300050c7040000632030000502230001fb2020000cd3050003eb6020000e720600026b223000031302000183321000276b4200036da40000623b400000b9704000052a200000fe6060001332140002a420300036aa6000002260300026f60600000435000016870300071f1000004b2b300005e1a4000016a2310006caa600007123030004c560400002f734000201a4100004527300003d100000276a4200057da510001df6230000dab500000dd2200000cd3700003d1a610001a6350000011b600004f36040004726150004cba12000473203000451a060003e7a610000d2205000525a5200001f303000201a3100079bb60000525a1200024110300071f7060004e1305000077e030000f8304000272a500001353020000fcb500002d8102000340b5000002fa410000b96050004c1f50000450721000080e010004aa1000001016020005f7b50000663b520003f471200068ca6000007e712000080502000233b500003e27020004f410000024e26100024d2730000124050000a62300003eba5000001240000028d70400067737000068ee030003fea6000000da5000003322300003475000011822500021c60300014062100011c223000077e5300057db5100014c1010001023020000ff10000031330300045325000019d10200007d31000047271500023f2730000591000005e1b40000160e5200016bb620002b410100003fa5000057931400051ab5000012371400011a20200029f203000077e4000009fa3000048ba0400008560200034620300077db50000012f04000080e5200000f2010000b9a60000684e540000beb3000003b704000339a50000004b600006f9a5000006b71600046e10200056f3420003d72210006cb60500009db6100002b73000001f2030005f510200031232000000c606000077e2000012130300019df24000684e310005f3b4000006da050006f9a600003f822300060da420004607350004b3b600003dbb6000046e6240002a9b40000235606000080e43000034a60000450b5200005360500055f3540005a530300054232000010170600027f22100005e61200019ca6000055c35400032d3600003e7614000684e210001f42050007bab6000019df31000077e140004ca26000048b1000005d1404000684f5200051b2030001c9a4100014110000055433200055334100000d6020003e3b3000057ca6000014570600068d61600048ba050006742200005bce0300047271400066310200022423000058b7140000633230001b4360000160e3100048d3200000f620300060eb500000127200000d16030006dc66400041b740000145a050005282050002b6b6000004f70400015636000003da5000054632400036922300042320300038e6060004de1000006bda6000060c2300007851000001d7f030007d87500005d11000002843700005b220500023023200053f35400004a7350000fc650000556b50000616203000684f42000341303000012402000241f41000065350000059b2000027610200053b3210003dcb21000141705000077e520001a720400060a2060001a72030004782100001823200003802600005ddb30000208273000050303000380a61000151370000275b5200046073400010030300010160500026820300020426100001922000045c6060001f420600004ab600006c4623000040e0100016e60500006b6060001e12200000405030003dba300000fe613000644b2100012fb40000276b620006f56050001a52300006a03500004727040000b071400028d7120001c9b21000340b600005d1e030001d622100047c30300033e2050004102500003e210000002f7350000fab04000672a0500066db400000ae22000059c323000021a6000029f2230006b323200008050500077460500059c3030005af2300000d17060006af231000040e2300068032100002b6160004e53400004f6b600003037510004deb50000160f320004c1f300000646050000775020000227150001f12730001d710400021820300007b303000194704000052b6000004aa31000080f0300012eb400007c26060006d1a4000043bb600002ea31300040db60000040e540000002210003fe71500012d3500005c66060003d6740000080405000789b6000050d34200017820600029b70400044d37000003434000061f37000019cb400003f47350001b3b30000034b6000007e60600009c705000223360000684f32000004b10000310a5000072eb40000012e230000fab500001dd27300007740200001250100050334300035e220000059b600003bd30300068d6620006672060002b6a300002563030001843230000a82050000002010000c0a060000d160500068465100042d271000048203000071320000683664000012f0100012832000048520400000fb6000063c20700052a20300006b70500021970400061310100006d60200070ca6000004d3600002b7323000040e02000700b3000015d20700067966200006b704000040e050002146030007d62030003dc73600014560400035bb6000006d6050001bf30300004e20300065d35000026022000010e36000005e61000010d3600004f7b3000018a60400009f10000009870400064e72600067910000012a705000012e010002bb30400010a3500005b5f5000020b3700004cba420002093700005482200004e534200045a2060003fe71400077db6000031066000064d2060005793040002043600004f4206000194a600005e176000030b2300001d9704000457206000684e3200064b20500041b7500003f473100045120500006460300032360500041b360000256313000085a14000012e54000077f5000047734000008521400037e3200000fca200001c2203000176a400000a62340003fe6050004507300004deb510001dbb500001fb302000623b3000001da3000019d10300043ba600001b1a500000f537000042d3700004dd32100040ea600000977050004b7204000148225000040502000720a500004dea610004963300007d8340000684f430000fe101000589a6000036db500007d8b600006753300003dc73500066e20700006d7040001d7f2100000f602000077f530005ca616000120303000531323000525b020003ad760000012e200005a63730005ca6300005f42050005bf3020004cba0200046e7230000c9b600000942200001a127100042d33000006d71500052b606000282313000276a620004cbb120005bc10000005a21000060a24300022820300038b712000097614000644664000684f03000731b6000004040200013321500005610000009a10300009c7060001e43700003df27200003b70200048030300036da600000fc26000049a2050000af2030005de60400004f60400038237000004a10000000c60500029ab5000070c60500025ba420001f56060003162300000d6a4000035250400008430200004aa50000646a5000033c303000168605000161b60000077e540000d1b410005b737300002b61500063726000042a60400026a3210005853730005e1b600004e6a040003eba600005b5e240002a82320001713030003d67500003c06260003d636000056d34200079a3030000bba500001d7f50000040f030001812300000ae33000045c61300009c60200051b204000275a5200002d302000225b600007d9b500001802730003e2a600001182260001d9a5000012a70300038e60400048e2310000856160004dea500005f3b300004d733000008010200049b3300001601030004b3a6000047320500056f37300057ca5000040bb60000065360000655206000339b40000533b5100013923000071771500048d3430004691000001d7101000598373000077f5400038b73100064d2270003e270500064c20600055f373000004b30000113b600005b5f2400036e33000073ab5000051d3040005b370500050cb500006dc10000058b6150003db74000045c71500044361600073a10000018435000060f664000085a630000d2a0400011435000009871200077e7050005c620400012e62400042a7060002e6330000209202000715b6000014cb5000050c61400062c1000000bbb200000976050001032200005b5e54000352e520003b62400006dfb4000016d33000055436100055337300004c7050001bab6000002110000058137300004e313000081704000533a6000006b7060000d1703000085715000403a420001773400001c427000014cb300006c4a400003b110000048420700000f1000005b5e13000270b600005e57050007206040000a436000012e721000080e5100000fa500004dc2050005743730001d7e210001d75040005463730002db6200001d71020001a137000053f37300062ba2600046732400076b3600007bd70400068361400031060400000f6210000daa400001d97160002972700000ff330000077e23000715b50000683b6100056536000056437300062920600028c2200005c6a060000c83300003a025000038b73500017d3230001f6a500005a63040002be3200000057600000647040001c9a4000046e6230007b420300052cb600005f66620005b51020005b5f2100009320700045e7040000343500001e0331000352f4000004230200050374300055d606000080e050000032300007842030005553730005d42050007856060005bf2430000971010001c973600022cb4000054f3730000727140001f6a60000683b510001b310000043b10000006b1000002db2200001d910000037aa6000021f370000683714000012f2300013a27200014e331000422a210005e56340006d1a50000445354000123202000002224000160f4200003da6000006a60200011820600062c7050003b3102000775b4000004010300005e714000005b3000037d25000047271200017d303000111205000276b52000525a620000d6b400001d7f530003c07250005ddb4000024a66000006b6030007977050006f73600000333030000976040006d57060000f824200079ba400005d66640007d9b3000019df0400052cb400000d6a4100014621000050d37300014170400064ba0500008561400010d2230006f776000052b625000012e240003e3b400007caa500000281020004d23050000fa76000037a74000003e32000013835000007710500013735000049770400002b7150004de71300071020300022cb3000036e2200000ff60500051f2030000c9a4100013234000011820700057a260000715b40000111a0400011120600009f70400012e3400003f1205000759b6000010f21000019a2300005ca66400004f6030007d8350000238220000040e2100012e72600047a323000021a500004d73320005193730000a820300040f303000731b30000077f510001192120005a43500004233030001f1303000080f3100014c604000683b210005e8206000525b420000121010005cc2030002cd303000012f2400001430200011c34000041b1000005752430000fe2120004e53730002116040001601020000081030007a6b300005b5653000077f430002bb2320002476260000332030000ac1010004c23310000033430007bb60300000133200042f6260002681000002c420300040220300014820700006d20500016bb020001f57050007ad360000113a60000219702000106340000145206000230230000004a5000014ca5000020a7040000bc203000160f040004dd3730000013200003e73320007bc10000066720500036fb500003e2b3100049f340000085a150004f93730002af1000002a32310000fb2030000852150001d740100042a606000012e030005d1e050005f61000001262030002ed303000247726000160e420001605030004caa600003e2a610003993200000af2330003ab22500002fb0100046820500016010400012f7300003dbb5000052c760000375b600000c910000010020300058b6340003b835000006b604000012f2000058963400021c70600019d5000004e1373000323604000375b400000a42330004cab5000064d2050005fd303000424b50000052a40000072b600004372040003ebb60000503b4300052ca6000029b60400064b2040005b5f4100045c10000024710200028a3070006e030300057a661000098a5000049e2040003cc34300003676000050ca5000015d2320005b5400000431b02000140721000380a6000002f1030000a7b300003d610000061f3600001df6040005622030005b420700031625000051c270000233b40000424b600001236040003dbb3000042d2120003543020004f36030002e92030006c4b40000070221000466b6000016ba020005f6b6100000f6010001152070006c4a500000c12720004f7b6000051f3030003293040001d7f020000153600005ca71500004ca200007a4b60000240303000461a500000bea600001f6604000040f410000fe7040004e7724000235b6200035f2200003e7b21000102370000241e020002d2a420004103230004f7a6000036aa300003e530300064b6050000d13410001a337000009d6030000c9b500001953300002c63300005da60600048d3720006d1a60000432b500002a67160002623070005f6b410003907120004c1e43000034b5000038e7140004473050001202230000af2730000121020001c910000012f750000072a60000415b5000002fb210001604000007caa600001cd20500051ab600004a76340004cab600001f560300011a30200019cb500000a7261000194b6000046a2030004311000000fe605000233b300004a5372000113b300001605000000a42730001e13200002512210000383700005b540100000620100049f372000011a50000003330000012f250005e57240006f6b5000001da4000030b2700005b55030000cd32100039b354000219705000157b5000041f30500039934300022ca600004c1f430000c07050005336620004da3040005dea6000022432100007e100000214a50000533b5000006d61200056d2070000453300000ea10100036aa4000046737300071f70400056c2060000801030006ffb6000022122300063bb50000012f4300052c6610004e7725000052b400001b3b400004c1e5300022ca300003dca0300063d3700001ba7500000e13710000e037000046960400000c60200007c1020002726040000c230100008e2230001cd30100030e2030000ed2600000771040007d9b400004016120003f1203000225b500006d1b6000000c70500002fb510005242700005036250006513300000df24100038435400040ea400003b171400022e3060003c8e400002e762500006db61000004b500004cab3000038f2050003f4614000059a300000df2040004f4606000179b40000623a300004773730004c1e2100011423100056033000055c205000059b400007d8b500000ca3400004c1f520000c637100007d27100009f6050006392040007bb60400029aa30000160f210006ffb500001c32030003773320004c36160000792210001666050000f63030004453730000e03200000fcb600006c370400050c6340004c110400028c320000401b510002d210200053f2060005ddb6000000536000051d36000026866000005f10300067960400013634000067735000014cb60000248f040005bce010004603620000712720006d1b400007a6b500000022250005f562000014072000030b3210004c1f32000623b6000000fb5100003232000045a2050004052100003ac2320002f232000010e3130004f46040004563730004012100004572050003663210003dc61400040310200025ba5200052b60400004524000004cb210000dd3200002e77250004f366200040d7040004431000004512040006ed20300004f7050000af2230005b5f23000472a61000268b60000052a6000012fa50000012e040001b3a3000035f3430004e86040003e7732000081b500000367050007c26040007317300001bb20300002270200004220600008d1010000902100000fca60000090321000021b2000002a303000275b620000442060003e27120003b3b620000e220700016a2230000be7020001e530100010623000029bb600002721000001d750200040e66000055d100000160f4100039723100003bb610004727050001c9b300006f9b500004e12040003e7b31000080f410005e1b5000020a70600042a60300040d76000074b3300000fe70300050ab5000071d230000040104000460a630005f3a300005d1f0300026fa0600019ca4000038e70400026a370000077f130003fe6030003fc3210004de6640001f222000006d6060000ce207000075302000683704000080e0200012131300064b604000016233000059a6000033c3210005c6a0400048b6040000442070001f43020000482710000c020600019de01000626b40000176a6000064ba040000fc25000047210100017a210000272a6000047010400014ca6100011d2200004203720007313300005bce0200022ca400000281030002b3360000166604000097a60000225a400002383200004dc204000484243000194b500004017130005ac70500006a6040005b54040004ca6630005f3b6000055d6050004c563400038f2060004f7b5000057a1000004c366200001322000004a630000111605000268a310000fca4000079f62000009130300032732100012a6040004c16510005c927200019de0300006410000026760500004f70600038b73000026860300006d6040004b820300040363400003c21200037aa300001d7e540000fa30400001d10000002270400029a604000233a4000052833200028322000002722100016ba4200079bb50000275a620004d23700007ca6030000b0101000623b500001b630100073ab600004aa6610000121040004ca660000403b520000703210002476200001672200002913200002f1b6000009e22100008010100036ab400000081040000873700004a461200022927200000d7020000333500000af31300029bb500004016130005331000001c830300012f760000235a060000ffb3000009771600040eb400000771030000a623100063e20500077f20400063c2060003163300000be7050002df204000140b620000933020000162230001c9a600002be3700001b3b500000a7b60000352e5000033220300042f72400071ab50000160e020000092320003b3a62000040f5100001c23000003db500002a6704000431105000123a31000148206000179a4000007e6030002b6714000401b41000297241000168704000466100000145205000080e4100037e33000075e2700000805030004c3a1500006a70400009da600003d1b4000017c2300002686050000862100000801040004c32150003d93700000567500003f4a6300052b1000002102500000646060000bc30300016ea600002e63210003d16340005b5405000077e1300007750400005f1020001e3100000160e030007aea600004f32030006891000000771010001a73030004b72070007897040006202030004fa20300047266200004a60400004d1010002cd220000472a6000006d7060006c4b500003e6a4000022e7060002c922000031960400047b2300000c83500003e7b3200035240300001db200006b62050006f7b60000276b510005f3b500000033600000a7a40000684f04000403b42000703a040000856150003ada400003c062500029f20400029ba510002523500002712240000092100001df6210000c010000069420300006460400009c6060004f4a0600040610500000c70400037510000005370500014072500016050400019de0400057aa400002b732100001620300057cb3000003520300046066100004f6060006223700000775050005ad32100045e66400022130400039b323000252b0400049a20700039937200057aa6000003d6020001a83030000b1305000012f530004516050000e720500011160600041bb6000050627000019df2500035f305000080f520000183010002e77240007b920300004120200045223000001da600003b1634000432a300001222120001152060006773600005e1a500000401010000081010005b3704000461a60000252760000179b60000201a610001667050001d470400040100000029bb51000012e2100014cb3100000c1000003adb5000001822100017f101000451604000424b40000693205000077f030000363600004c37160005ce303000080f020003ab3230004c15010003843730002e7a620002a0207000700a600002f323000029432100029ba610003a83720003c8f020001457040003f40000000d220400029232100002175000052422100035bb500000cfb3000060eb600002527040000bba600002c532000043b61400060636000047261000058320600047620500033b1000004ec20300057e20400047320700001b10300035ba300000c0a0500022e7040000c060400021e30200004f716000432b400003c8e3100000f6040000f730300043266200035b7600000a326000020a60400018aa600001f03040002a6706000469a0300008110000027f30200001710100051db040005f6a600005d1f040001373230006f7b40000040e510000405040005d15000006722040000981000001c3303000401b5000014075000006d60300014560600000037100044737000045eb6000000b1000000a710000032360600004010500018aa500003c8e210007032040003de24300057a66000012fa400003b837000066db3000027f34300027130200051d3500006447050003c8f520003db00000025ba12000460a030004f7b4000006331300055d604000497612000339b600003ca6160006232300003f4b200004c3b63000160e0400003f70300026a240000626b3000079bb400003c81040003c8f4300024aa5000022525000050ca51000081a500004ee3030003197040004c1e320004572260003ed2060000121030003843700002b120300041566100026c3210002a671400036635000016e1000005bcf050003d6b600004b3b3000002f736000008102000275b1200003b6020005532060000032230001b62040004a71000001bd24000035f372000589704000141b6000036d66000029b7130003c01020001292300002dba030000cc30300039060500030b22000001427000006a100000134220000241f050002a121000007e6040004016620004c571400029b21000036aa5000058b1000003fe66300021c1000002afb6000007c751000225a600002677050007151000005e1a6000008040100072770300079d3700000a83030001d9b600000401000001b1a300003f46640004f420400016e71500036e34000076b32100064e620000040f2300044e24200055f33000038ba6300003fa600001b43700003d3205000684e50000012e5300001250400009e3400000774030004c1f410005372060003eb66400001210500006db010004aa26000031aa60000011a600003e66620006e2b6000033c3700006223500006bd6040005b220300022aa400000d210000016ba1200005ea51000012f030003e266400000f70300019220300001da50000623a6000010830100002fb610003db66300072e7500000d6a6000065c26000026760400057ca4000021ca2100022ab600005f32300004f420500019da05000334a5000031910000024a1000000c07040004b2b5000011e22100046670500062c706000214a400000125020004c1f02000080e040002323210004976050000e62130006e6a410003273700003eb10000034d3700003c810000040c206000352e540000b96300000a7a610003d16610001687060003c8f3200040522600018d2310000977040001b3a60000011a400004683130005132050004e86030006af23000074fb30000646260000428203000606340000700b500004142040004d23600003ca6620000beb60000161b400005cc3030002a72040003c86510004c1403000161715000059b5000022032100069620600021e3430000405000004c51000007426040004c5a6000010c10100072e3500003f12070004412040000ec3010005e1a3000033737000006b60500036ab6000038b000000101100000451a0500060a20500011170500009c6050004ff205000656321000215321000252b50000214a600004fe2250001ae2210003741040003762030004b2b40000774606000352f5400026c313000211b61000021a4000003b1000004f7a3000071a1000003e420600017970200040ea300004af2070007036030006c2a210000976100001d961500004040100051a1000000fa3600003c8e32000211a310000dc2200002f932100071e210000028b1000028d6050005f3a600003b16620000d174100002270600015d231000549330000672a0400014c735000291340000352e210004fe2060001282200000f5203000160a050000832200004f23300000822010001237350003ad66200031a604000161b5000058b6060003e525100013423000029ab510000961010007591000002e63500006f7b50000432b6100018a7030000c132000004c605000352e3100052b60500029b7140003d11000001d230300050332000030b3710001d97140001182050003caa150000bd20200050ab30000415b600001e36050000fcb3000051db6000016a23000048b2060003d6a40000352f01000276b310001112040003ca21500036da5000025210000048420500004f6050007943030004e6205000352105000352f520004437240004a460500000622100019936000006a7050006dc6040005bc50000041b760000372303000789b5000026d1000003dc6340005bcf030007bc70400062236000001827000029aa50000077e50000171203000717b500001666060002a66040003906130002f83500000b0a610001022020002963230004c14050001cf203000717b40000241f040000b061400058134000010171600016a3040002b734000057cb50000352f4300038b6640005ac1000006dfb500000d11000001f67040004ce20600021110000024840400066620300064b100000497606000352f3100001240300033b1050000537040001d32030006fe30300004a2300001e3a600001dfb6200026e22000024140200038066100062c70400004c7060004842060007aea300000262210004aa60500058b6050000ffa6000022ca5000009e24200037a66300033e2070001d4b210005493400005b31000006c71030002d13500003fe70500022922000045e7050006063500001cb303000375662000334a400001ca2200005b5f0300038f2070001d750000029436000024ab210003c8f030004a820600029234000025ba6200040923000003f1000002d62030004582070001d620700036d6610003c84030006441000001313010001f560500003ba6000007e7030005d6a6000040d100000101715000466730000214b5000012e102000113a300003ca7160004c1f010003c85010000b13700002a9b500005897050000805040005d660400067b30300003d7020001577040004caa3000079bb30000085b0300003d7040000fa6040005e1b3000044736000048f2040005c6605000080b020003d6760000375b5000003a30100027f3210002a66150001b1b400002aa36100079ba300001802230001f57040000775010002a83500006ff1000007aea4000012a6050002cb203000328203000623630000157100000415a500002e71020000352010003eb7140004c1e51000282303000352f230000d17260004c1502000485206000123a60000469a600003806600001e37030001333300000b53020001df100000606760000647b4000026c32300026c3700001d460300040ba300004482210001333400000452300000361000000623230003dc72400012f3300003cab63000319b5000024850000007e706000621370000059b30000189a210003adb4000029720400000db5000037620500035f3700001d47050002eb1040004c1e42000123b600002f1b50000088307000667207000056350000097b600003406620000ff7040005d1f05000606b40000233a5000027e37000004c6060006d9230000339613000052b5000037b251000080e530005b5e5000022ab300001d4a60000352e230002676060000be60500036ab50000334663000401a410002692120002f12210004622050005943200000e82130006466600002713210004c1e300000d17250001bab300003b160400077320300063bb3000074f76000075623000021c71600000b212000168715000077e2400042a70500002fa6100029aa6000002260500018422000005676000064d2070001e36040003ed2050005b3b600002c120300023932300015b7240005113200003c8f4100051d76000009da5000064b2060006896060002766340002b6b500002b4104000352f4200015d2050002a02050005f36300002117150001772200003401000004303200001c9b500006e2b50000545330000040f040002117040004c1e5400016d30200002fb410002d2b52000319634000077f5200004050500020a605000603250000700b600001333600005ddb500003122200001d7403000080e030006e2a3000012f3500003f470400031066100065410300019410000001010000000e10000073d20300004c10000002b6140007bd1000000fd230000008100000334a600000ac73500040d70500075e2600006c4a3000000da6000002fa510002bb3300002931050000b910000040ba4000016734000011423000002135000004f6020005e57040002003050002a9b300003b836000021e3720001143300001bf3130004c110000079ba500001f6b2100011160400006220300076b3050000d6a6100006d6130001b1b500007cc22000050aa500005f6a5000006f3010000857140000b960400007740000015632100060610000024b220000421205000241e540002a6100000497b610002f166300021537000000c6040001f03030001d530100032f2060004c15040000093100000c9a6100074f3600003dca52000045232000005b6000014e2210000217410007a410000015132100068410000013632000002176000003d604000443606000230350000036b600006067400000b63010006cb60300003b6050004a760400031e20700006470500071b10000005e6130000bba510000851010004092070004151000004deb6000009f60400026d105000040e24000012505000606b6000006d7130001df72500014b34300001c3100003132030004c140400034f272000176b500000d2a060002213700001df7040000f8221000577604000182220000241e0300000f74100014c7040000bbb6000050aa6000021c625000241f540001ada61000647b60000053b60000113b40000248e520003fc2260003f820500028d60600013822000019df050001372200003d1a400005b22040000fe6150002b6613000194b2000021c60600052ca5000002d202000390603000679a600000f8301000248e130001252200001322200005b361400048910000000d70400019cb6000008a2400005bda5000007772400004c7030000892720000d27040004a4100000160e4100040ba60000241e3100060f1000002af63400021c6150000857160003fe60400026923200052234000026f10000029b10000065f20300020a614000248e43000352f0300051c2410006a830300003fb4000058e3030007597040000af3030001043020001372230000727350003dd225000248f540004a7a6000012d3210002a6634000241e2100010173400060f6050002ef2050004e61000003842310000fe713000080f040003292730004fe20700006d71200029b66200029a6640000cd36000011c22000057cb600000ffa61000380b500000986030000c06060000fca500005f4206000192205000241105000241f5300077b3030003c84050000721000000442050000552200003df2060002532200006e2b3000028d61300071ab600007a4b400001ada21000472b60000720100000248f24000161a6000019df030006c310000052ca4000003b7150005976040002ea2050004ce203000248f430005f6a400003231000006bd100000241f4200012fb300001a2b200004f7a500003101000004e620600006d3010001062200000d6b510004b720500010e32100010d321000235621000241f210000c0a040001c9b600004aaa6000000410000011e2070002c22060000fe3010002c120600017c2040005de100000729b30000093206000595370000056b500002b82050007007200003072730000e220600077db300006f61000000c9b210007aa2300000b970500033470300050f303000160f050002726340001b3a40000004b200002706610000f82410005f7b6000038f2710000133210002df20300030e3030002af7040003407120002b66120001ada410004a46060000fc321000241e050002f1a4000041bb400000fa10000005733000045437000048e2400001c9a51000004740000040e04000432360000004a4000000122000063e20700008822000012a60300022c00000026e320000235100000004b400006ca604000401a61000052a100006796050000f532100065637000060675000033471300070c6030002686610002676340001ba1000002a12260000ce20600029f2070004e66050001d7e520003e8203000091203000352e40000646a600005976050000c0205000052a5000007430200071ba500000cfa4000064ba0600038b762000700a500003c8e510005c620500013d30300057aa3100001db600000442720001601010000e93210002526640003c85020002146500001a63600004436050007d9a30000145605000248f1400038e1000006bd60500028d60400029ba600003d9350000160f0300028820400052ca3000035f3600004f3a0300047822500052cb500003197140004762030002c8272000241f3200016e705000401b610000cfb1000016bb12000050203000248653000329230000040f02000654104000161a300007d9b6000013337000005e1010005bda400001d7f520003ada5000012f36000009f60200024a2600002df30300057cb400006c4b300003912150003c8e42000021b500003102600000976130000fab600001b73600001b1b60000157b310006637200005813300004011000004f3605000606b50000460a04000700a40000021b300000986040002336230001ba3500002c43030001686060003862040004602040005c61000003d6b400000367040000e12210005891000001d7e4100002fa06000268a0300029b6140003b160500022e6340000beb310001ba61200051d75000022c6230005f7b40000248e1400045722500022a6610003c8e03000451a04000053100000113a400002256630001783310001d7e31000241e320000daa6000039b33000044e205000688370000080f010000977140000fb2050000263010006e2a400006f5100000194b300004f6b5000009aa2000069f37000019de540001d71050001d7f5400021c63400003920300015d352000684f50000106223000248f210003fb3130000b0332000340a410003c8e540005ac7060003823600006ff7040001e30000003525000000793130005da100000593360000241f4300040bb500003843300007a4b500004421000001d7f2300016bb4200003fb50000334a4100009e24100009c10000074fb400007bd7050004e8a600001d7f310000341000000a43210001db00000004aa3000009721000045435000014ca6000017820300020a63200015637000012aa6000023a2060001f6b600003e6a3000037ab4000000630100019df540006d1a3000054923000043b70400074961600019de2400051db500001513500005dea500001b932100016e61200001db400001503400002212300001c90000000473030001b1b300006e737000057e2030003c850400019de3100029a704000225a5000012f74000015d203000040e0300016a37000057a26100033460300014b372000072a3100026770600027e31300015033000040c2040007aeb4000001f2230001372030005037200004016100001766130001f666300076b37000006b7150001f561400034120600010333000017910000046110000026f6120003dbb40000072a02000142313000160e5400019df0200015934000006471500003660500026f6040000492100004dc2030002822500000b0b2100004f61300019de02000131221000729b400001576040004f4a040001dbb600003c840400033220400019d10500019df530003f12060001b30000001bd2030004427050003292310002414030002485030004a7a500001e36140001102100006c4360000040f010004ea2600001d7f43000225703000248e010000132300000703020000ff7120001576140006c37050007d8100000113b500004c1f4000026fb5100012d3600004903030001db6610007c26050001d961200002b7160003e4204000015310000248e040000fe60300023827200075c2230000be7040006f67040003bc330000211605000432b300005bcf0400022ab5000019df01000145a0400037d2300002481000000987030001d466300066db50000160f5400006aa6000002f3010000bd302000775b60000503b2000005636000038c3700004f4a050003107040006d570500018910500002f6350001d71000003c1220000113a5000044827000019d100000194000000432a510006026040001c96300004f460500019de050000c060500029aa3100013b360000160e320005f7100000050204000221273000248e2400063bb4000026c3030001d7e4300044d3500005d420700010e37000010d37000030220400024f3200003caa14000270b40000275a02000241e4200078560400010a36000036fb40000233a300003ca21400001530300018900000003035000049710000036fb30000442b600000111000002356230003eb6040001c9b400000a82040000cfa50000533a4000001db5000002fb0300045a2070003d1a6000021527300000c706000235604000272b5000051a7040003d93600001ba663000248f030004543600000347600002d93600006f9a3000049761400072522300002fa030004572070003c8f510003ab330000380a50000176a5000036633000003d60300007e705000160105000160f530006b62070004512060006c4760000340a51000319a500005ee2030001b36630001d7f2400063c2050000a7a5000036c2120001b16120003c8f500000e130100000331000072eb5000029e221000011b5000051c27100012137000012037000000db30000684e030004e86050000f53400001d460500077460400011b3600003df20700006d714000334a5100026fb4100000932100003db510002df206000235b520002dd2050005f5720000401a530000fa7500003e260500003322000026f6050003906040001df6050002d72050006026060001052200000193200001d9616000160f02000241f51000042207000700a300001baa600007d9a600004aa6600001236120000daa2000002f23100019c62300060f6060003801000000213600003c8e530003b170500041b34000060e7040007aea5000002920000050420300001331000003b6030000775000006a03600000e93700000d6b500001601000000043400004c5705000194634000100340000160e050003ad3600007102230003e2704000008a200001530000001d9b500005bd6030005e3230000401a600005b62030005082030006932070000567400002b120600002c221000123b510005bce0500079f610000362370000489b600000b0732000002227000533a5000003fb600000bbb400002afa5000074fb600003d1b5000026fa4100016bb520000dab3000037ab3000068b2030007ba1000005bc603000742100000153a0300057726000048b6060000ff6150003ca61500033e20600006d7050006da603000011b400001dc32300003e2200003c8102000340b400000f33700003c8f530001bab40000424a500007d87600001e12720004e6a050000d83200000bba400002443200005117200000b0b310004af2050004aab4100003fa4000017966200029c2040001d74040001661000007d9a5000000d10000067220600011530200070a2030000153210005d660500013622000006b60200063e20600024b23000017666200000322000024140400004f1000002912200006f9a400004c92060007bab500001d750100005eb510001a720600016e66400019df4300001210000045e100000235b420003caa530000472030003c8f400000c9a600005b5e0300010160400051d704000729b500001b62420003dba6000023560500070c6040003c8a420006e4223000731b50000233a6000004aa600001ce2720005c660400016861400016666400005eb610002682600000cfa600001616630004b3b40000511b200004976040000df3720000bb1000002a1321000432a5000012f0000003d634000044d36000012e0000001baa4000048b20400018e32100011c3230001baa30000225b21000466a600001576620000b0361000157a600004af2060003c8e4100012a00000020a7050006532030002a97150005da604000052a3000065d3600000dab6000011d3200004c92070006caa5000024aa300000ba33000015366400012300000000560500037aa500000217400000cd37100057ab510004caa5000057ca300004263500001d7e23000683b500000a4370000178303000401b600001687050003adb30000235a4200003b7050000ff7050000be1000001d7f040005d16030000493210001172210007bab4000014c664000113000000391350000785a040006dc6060002242200000443020000d6b60000178205000072715000646a4000049c35000048b2050006026050005933210001456620001451000004b3b500002afb5000012e6250004e660600004040300024840500010524300000476000019d4030000be61400007260500076123200021173500071f7050000ac630000160f4300060e10000008a23000017d2030000af37000041b3500000ef10400077eb600000ff0000004f3a60000056b4000007030100019d5010000d16040002b33050000fd2210001f561300026f2060000fc00000037a3400004bb33000024d20500019b2230000b12100000ac61400000fa600001d7f5100037b30300045820500009f70500015d20400016861600048ba0600004a61200077e1000000daa500004e660400012f6610002f1b300004713200001e3705000362350000432b600000d83300005c6a050002b33700003c81050000ef00000012a6230003ca61400048720300003f6030002df2050000cfb500005976060006f9b40000380a5200007e704000225b400001236640000e72070007ab2050002df32300032c30300072eb600001852230005bce04000081b6000032f2050000252210001ef30300004ab610003db34000016e7040000b0b32000059a400006ab3030004426150000932050002323030004aa6040001f42070000dab40000403a5100044921300029bb6100005ea6100060a207000647b5000026fa51000458206000161b3000026710000009861300063bb6000022123100002f1010001136610004103030003e6a6000015362500001240100031e2050001116610001482260003d43200006d1b300000051000000ac71400064b6060003c8f310000d22060000da0000004792300001d74020000b9b600001e4220000248e5300037aa40000489b50000160403000424b300002485040000d60000001b3b60000080e540000d03200000d10000003d63500001292200001d6205000672a0600012fb600000ff634000021b4000024aa60000248a040001622610000fe6120001d7e0400003120200015f22300024150200016050200016e6040002352060000fc663000270b50000319a600006831000000cfb600000fa664000152303000310a60000053604000700b400001332160001e432000002a203000077e2100012fb500000226020000e220500000f62300000d61400019df510000c0000000233b60000785a050002a9b600000be00000073f20300006470600076f303000301370000403b4100006d615000125230000098b500001b1a600000ef652000060220000151303000053702000415b400000057040000d2a05000241e520001d6206000080f54000401b400004a4604000210203000048340000626b600002ef2030000726120000ce20500078520400050aa300000b000000025230400000fb6200009a10500071f61500045e605000077f2100020b2300001182210000c020400014727300073ab4000043ba5000021c605000022604000241e43000235a520002f02030000653700001262230001d122300016050100007d220000597100000056634000472100000080e31000077e51000123a500001f660300003db600002523600003ed2070006446040000fcb400001e37040000da66300068e50100031a60500008e30300009d00000009f60600009c000000077e4300025b21200009a0000003623600004cab40000080e2100004c6140000d6630000211a600006ca60300044920300006da6100019d4040000d26340002c22050000003010000970000002c120400071f713000589b600005dc303000056b6000041e2710007ab20600066e27200040bb400007083030000cf6630002b82040005343030000804000000b06150000fe61600046160400014c6140001d7e03000080105000080f530003b3a3100041526100012125100000f6030006f9b6000014cb61000241f0300005361400000d60400077db40000022705000098a60000160f520000c06340000493600001b3a2100003b61400007c1040000ca2200000be6620006c4a600004a6303000077102000077f2400060f6040003e3b50000646a300004de704000352e03000040e25000577100000080f4200012fa60000742a500000bb66100021c60400004ab500000b963100001537000050f3040002a1225000080f2100050ab6000029f20500045c6050001f57150000ca32000008100000025d3030000800000001813500002b6b3000014cb210001016120004a620300006c3020001d4b600000b0664000053a600000343600006e931300014c714000241e0400007e60500007c00000006d1010000ac6640000722020006df100000040f050006c825000079710000012310000050aa400000805000002415050000a766100004ab510000216240004fa3030000ffb6000014b2700006dfb60000380a030002882050001cd20600021960600005f1040003b3b41000072705000040f2500066123000001f3700005561000000720000006e2a5000044c33000035ba500006896050003dd27100009f63100049220300009d66200009c6310001bb2060005a43600001adb610003e3b6000050ab400000fb22300063822300006d0000003572210001dfa60000080f050004e6a060001604040000986620000976120000413020000553200002db624000021b6000014160400052ba2100018227200037620400078520500024140500036fa5000002fb310000633030006d5100000064000000040e41000157a51000080100000339a6000004220500005f00000006024300005e0000005e56160004bd2300007d9a40000179a410006471000000303700000971000004dc3130003d12610005d1e5100012fa3000005900000020a100000390606000111100000040e3100050cb6000051aa51000080f320003806040000b432100030630300062022300001db300000ac6160000d270600003530300000fb5000005600000052a30300016a27300040bb30000797704000053000000040102000081634000040f2400014cb510002d63030000520000001202030000ea2030000d162300022eb0600003332300004f0000007d836000019ca30000141a6000004c00000029310200045c7160001c42210002f1b400006845000005bce240005e57160001373030001562730003c6230000077653000163230000230231000577a5000004a000000141a610001dba50000040f5300000fb52000157b6000018b2050004516060000cc20300037ab60000012e25000040f310005ba33000002260600051d1000004fe20500016ea02000012500000352f5000007266400002810500040c20300004000000031a10000003f0000004f6b300000cfa3000003d00000003b00000029ba5300071ba600000360000005b5e4000007f330000388223000080e32000004360000012e43000248f53000056340000081a6000006d66400017e2210006021000000daa300000340000006d570400000332300006a66400038e6050000943400000be61500037ab5000023a2040000fe71200055431000009761600014ca5100013332000002f0000002c52200001732060000646140000fc6600001d4604000012e130006a037000026f101000339b5000000570500036ab300006d1b5000005f6520004e6204000717b60000012f2100076130400058b6040000280000006f6b600001bab5000013e2720000596630004d5203000080f43000005a6000018ab50000241f02000153a250005e57150003fe704000085a1600029b712000623a40000248e050003adb600001d3303000085216000248e510000220000000210000000081050001d9a6000029ba50000742a6000001d000000077f1400065b22000011e2050000536320001e3b6000014c10000006a6050000fe6140004f6b4000026fa610000526610005b02030006fd303000012f5100031e20600009d60400004f6140005d67150003e2b6000044360400004c623000577a60000012f130007bba500000221000007a463400048b605000275b02000012f050001532250000120000007a6b4000009d613000011000000040f4300012827200000f000000098b6000000d00000000c00000019de43000415a400002a660600000800000068ef4100069230300038026100067260600000500000004040000024230300041bb500000ac71500000400000009d10000058b6120001237040000a7b400003483300006f560400040ea50000101704000248e0300003f6230000b622100003d662000004a60
  | 7 => 0x4601000001100000024e40000008f62000007f64000014e06000002e65000002b61000003102000005101000003f63000017500000000e2300000ee04000000504000001e2400001ab40000008f41000007f1200001af1000002fe03000006e1000001ee05000006f31000008b60000005f15000001e51000004106000000e1400000060600000aa50000005b40000024e20000005f42000002505000014a21000025401000003e50000004f65000030400000000e6500002ae30000001e62000024402000005b20000009e3000000b10400002ff03000004f4300000240500001972500000a104000016a40000000e2100002f60300002fe21000023f10000029e0600002ef0500002410000002ee6100000b50000000150200002510000002de5400002240400000310600002960600002f40000002362300002ce54000019f4000001972400002be65000001f2000000050100001bf6000000910200002ef61000016f1000002ae4000000da40000028e50000016615000029e2500000bb50000002f62000002e30000003f6400002e40000001ff6000002df54000028a50000005a30000028e5200002de6400000040100002cf5400000b400000027e54000003f30000016a5000002e70500002bf6500001560500002d40000001f72100002ce64000008104000025500000007101000019e40000016715000029f2500002be2500000af53000006103000002e6400002ce3100002ce4000002ae54000029e6500002be43000012e20000018500000021403000028f5200000a40000000ce5000002260400002ae31000029e13000027f5400002c40000000af5000002040200001570500002be13000028e62000020a5000002de5000002b400000001f6300002ae1000000510400001e660000027e6400002ae21000029e43000005e6000001c605000030f05000008b30000028e4300000210300002af52000029f64000002f64000027e31000003a30000008a30000016714000029400000028e13000025e54000004104000028f6100001661000000b101000016a20000000f23000027e2100001aa40000001f50000011e04000027f62000003a2000001aa20000001e61000024e54000028105000028f5400001c703000027e0600002372100001ff10000013703000027606000027105000027f53000009e51000023b40000025a50000026104000015704000002a6000002fe06000001603000028400000002a10000002e52000027f42000025f54000000e2500001d703000008f21000002b50000027400000007f42000028e04000023e54000003b20000002712000025e64000001104000024f54000001f61000000201000014100000028604000008e63000007e6300001e403000025e2300001b62500001f100000006e52000020a30000014604000013b50000001f0400000de60000024e31000022e5200001fe60000025e13000000104000005f52000000f25000025f6100001a710000023f54000025e5000002b500000024e21000025105000025f5200001b723000023100000005e13000023e64000000603000001e23000003103000030705000024105000024f53000004f53000022e04000023e23000025f4100002f606000002106000022f52000025f1300000810000000ce1000000810100000710200002170300001d403000024f42000007b40000004e6100000cf20000006101000023e13000022e6200002b10000001ea60000024f21000023f61000000e13000019e60000003260000008b50000023f40000017f03000002f61000022e13000023105000023f5200002ff0500000af40000002e20000022e43000021e54000002f42000005102000022f64000023f41000019f50000008400000007e4200000740000000af60000020e54000023f13000002612000006503000030e03000022105000022f5100002160300001be60000001e6000002cf50000029e04000001106000007e60000004103000017e04000022f24000025400000018f50000021f54000022f43000029f05000005e5200001bf4000001d704000005504000018321000027a05000024f32000020f5400000510500000bb60000020e50000021e6400002ae20000001f65000027205000029604000003f4000000010200002fe0500000571000002350000001c40300001fe52000020e64000021e0200002cb50000011e0500001be50000001f13000004e53000004504000003e62000022705000020e31000004105000021e3200001ef05000016a30000005400000000f26000021f63000023f21000020e2100002bf03000020f62000021105000021f5000002366300001ff52000000f53000020105000020f5300001ee25000017e0300002af1000000450600001fe62000020e10000021f43000022f14000018e50000021f32000009750000020f42000001b1000001fe4300001fe0300001be30000022663000027f06000020f21000014703000003100000023400000004400000008a50000016b2000001fe1300002f60500001b40300001ff6100001ef2500000ff4000001a50000000df03000020e30000011f06000005a4000001f10500001ff5400001ee65000006f1000000ce20000011e03000022e1400001de5000001ee4100002762100001ff2100001af40000003e4000000350300000e606000027b62000019f1000001ff13000003104000002104000007a4000001d60300001ee3100001b10000002ce50000018e6000001ef63000018e03000007e20000022400000021f0300001f500000018404000007f3000001671200001ef24000020f32000028f0400002df3000000b66000002166200001df5000000350600002270400000060400002066100001ef5300001de60000022f0500001ef31000003b50000017404000010a3000001de42000003f52000006f20000000703000021e0300001de3200000110100001df63000020e3200002be0600001ff4100001ce6500001d10500001df5400001460300002db3000001f66300002ff06000024500000021f40000018721000014e05000000105000020f4300001df03000007710000004e60000016403000025f4000001df32000002f1200000210000002b60600000050000001ef4300001cf6500000d10000000ee0300001fe41000008b4000001aa50000002e6300001ee6000000e70500001ce0500001540300001e66100001fb5000001ce4200000ef0400002ff0400001ff2400001836000001ce3200000340000001be6500001cf0300001ae5400001ee43000029a0400000be03000021400000009e5000000070600001c10600001cf64000001f5300002ef6000002040300001df43000022f0400000210200001ab30000019360000020400000001e6400001cf5300001d662000019e2500001ef5400002920400001cf3200000460500001bf6500000060200001af54000000f63000004e03000007e3000001160600000e62100001440300002be05000016e4000001be25000018e5200001ae64000010e60000000e2400000fa10000028f5000001be41000002e12000002504000023b2100001ae3200001de4300001f404000002101000019f25000004705000017614000013e5000001f50300001ae4000001be3100001ae1200001ae2000001bf23000019e6500001340400001af6100002eb60000017e1600002b605000011500000009f20000001103000018f5200001b10600001bf64000010721000019e4300001df0400001a10500001af53000018b21000004100000002506000023703000018e6200001ae1000000170300001cf43000022f06000019e1300001bf5300001e404000006f3000001af41000018e13000019f6100001bf3100001af1200000010300001e501000003a60000020710000012500000017f16000016613000019f24000011404000002f5300001f400000001e53000018e43000001501000017704000018f64000016e50000001105000017e2600000ea21000016e1500000aa40000019f51000018105000018f5100002cf3000000ff50000017e53000019f1300001fb21000012f3000001560300001ce43000006e40000000e63000000505000007f10000018f24000017e43000000106000015e05000001506000002710000017f24000018f4300000ff2000001ee5300001d404000018000000016f15000010403000016a61000017f1500001d50200001cf54000016e6500002cb3000001bf4300001af31000001f24000000502000017f64000005f1000001e100000017705000016e4200001b620000017f4300002be04000015f0500001a662000002f20000015a60000016e20000004f0400001e400000016e32000015e65000018604000023f03000016f6300000b604000019f41000000f1400001ef60000015e42000002402000016101000016f1400001de03000019663000016e1000001be4300001ae31000018f1400002b604000015e3200000a100000014e65000016f53000015f63000030f0300000f402000016f3200001866300001ff50000023e60000015100000015f04000029f03000009f5000001c40400001bf5400001af43000019e4100001c502000010100000005a5000002ef0400000b704000020b50000017f54000015f5300001df5200000e404000013e65000015f32000014f65000005f50000002f30000000601000007b5000001762300000db50000018e14000014e2500000140300000d403000019f54000014e4100000ff30000025a40000018f21000013f65000012e43000011e65000014e3100001ce53000017e54000000403000016f43000014f23000013e25000023e4000000d62100000ff10000014106000014f6400002cf6000001d400000016662000019100000004f03000013e1300000be6000001b40400002e70400001a403000027a03000017f6500002720300001b50100000af03000015f43000014f5300001a502000013e43000012f43000010623000011f65000014f31000013f24000003b6000001cf62000002a30000007a50000013f0300001566200002bf04000012e53000014500000010e25000011e25000030703000013106000013f61000010b40000016e4300001940400002cb60000012e21000014e04000011e13000025e40000019503000013f5400000a721000012e30000018f10000013f4300001a612000012e10000001b50000011e4300000ae6000001300000001ab61000016f54000015e4300001be53000011f2400001b50000001850300001ae41000011704000010f2500000da50000012104000012f42000011106000011f61000022f03000009f30000013f5000001a610000010e6500001c40500001740500001ab41000015f54000011f54000010e41000014f43000027e05000019e5100001a712000016e3000000fe20000011f4300002760500001750300001200000001100000001462100001bf6100000fe54000010e3100001af52000010b30000010f63000018e2400000e60500000240000000de40000010102000010f24000001704000019713000013f14000022605000010e40000018b6000000c402000028f0300000ee61000025f60000027f04000019f23000016404000019e03000010f53000014e4300000b70300001362300000ff54000010f3100002de60000017e64000016502000003a5000000de54000016f2000001fe40000005615000018f53000002f40000019b6000000ba50000020f5000001b40500001540400001ab31000006f50000014f54000025a60000011f1400000fe3100001a40400000ef61000014f05000013e1400001c400000015502000020a2000001265100000150500001162300001ae5000001e50000000ee2100000fe21000007b6000000571300000df54000017f1300002f50000000ee53000005a20000016e5300000f10500000ff5300001940500000de64000028e03000002e50000013f5100001360300000561000000ee43000000506000002f1000000de2100002860300000ef2400001aa31000011e1400000ff42000010f43000018f20000007b20000001a6000000ff2100000e10000000e10600000ef65000006e30000015e5300000f000000027e0300000de3100001066100000df6300002760300000ae0300000b40300001ab50000025e60000029e05000016f1200000ef1400000d10500000df5200001af30000012f32000011f51000019a4100001440400000140000000ef4300000af1000001740600000e000000014f0300001450100001870400001bf2000001a40600000df43000018760000020b20000010e4300000df31000002a20000029605000015f02000003b3000001ef04000022e05000029e0300001976000002f100000000e15000008e60000013f10000005f60000024e30000019406000013503000010f5400000ff32000029603000016405000005f30000014e5300000040000001840600000ae50000027a0400000940100002720400001240200000ef5400001140100000ce4300001250100001540500001150300000e62300001b40000000df2300001ae62000013e54000017f2000001a40000000fe32000008e40000027a21000014f6100000840300000740300000d661000000e05000010b50000006402000014f0600000cf43000020a4000000ee54000019e6300000ff4300001040400001950100000ce5300000172100001aa41000010501000011e54000014e03000010e50000013f63000008b2100000761200000de23000005403000018e63000008f6000001850400001640600000ef15000004e04000004f6000001940000000ce2100000ef0300002950000001ab6000000bf50000010b6000000cf52000020e20000019a5100001440500000440100000df4200000c104000007b51000015406000018e54000017e23000001e04000012f4100001f703000007610000017504000011f6300000be52000010e53000029100000017f0400000cf3200001840000000cf2100000d60300000c00000001340500000ae6500000f403000005f40000005a60000017e1400001ab2000000f50100001162100000010000000bf52000005f20000016e62000017e65000010f2100000e405000016503000010e3000000fe3000000be62000018e0400000e50300000af6500001240300000b10000001140500000be4100000d402000020f2000000ae25000012e40000017f0500001440200000d260000011f05000015e6200000d501000015503000016e13000009e4300000be3100000fe4200001740000000ae4300002af2000000bf6300000771300000340200000cf3000000b10500000bf5400001e60300000ae13000000f0500000ee06000016e5400000c65100000af2100001aa6000000ee14000015e03000013f20000010405000016b3000000a10600000af6400000bf23000009f4300000bf31000008e52000009e40000007e54000003b40000002a5100000de4300000ff51000015e54000002f60000009e5300000af5100000db60000016e61000012f2000000862300000761300000af1300000a000000020a31000005e3000000ab5000001370400001240500001140200000ef63000014e21000011e06000005e65000014503000020a21000018703000008f52000007f54000015e60000009f51000019500000002b51000007b41000008e6200000df51000007e64000008f30000004621000009104000009f42000020e40000002a61000020610000008e41000007e12000004e25000016400000008e30000002e40000014e63000006e3100000f404000013e23000009f3100000bf43000013504000022100000005f65000020b21000008e31000007e32000010406000009000000008f63000007f63000006e2100000b661000014e54000005e15000013e04000006f5200000af41000015500000008105000008f54000007105000007f5100000e40100000072400002ae50000009e20000006104000006f43000005e42000006e50000007e10000004f2500000a623000013e6400000261000000ef0500000e725000012e51000008f23000007f43000001f60000011e2300000d404000012400000004e65000011504000005e32000002713000008f31000007f32000006f40000005f1300000d500000014e2600001540000000be43000003a40000007000000006f21000013e51000016a60000004e43000006000000030e04000005106000005f6400000c50100000e604000005e1000000ae41000004e1300002af50000019101000007a60000011e64000004f61000013b6000002de30000005f5300000bf24000009f21000027e0400000ef06000005f3200000bf60000004102000004f2400002760400001fb40000013e2600000500000001ff03000010e6100002ce30000012e32000020261000011e51000010503000003e5400000af54000011a21000016b60000014506000004f51000030e6000000ce30000004f1300000ce3200000e402000004000000001e50000008500000008f43000007f13000007f40000018f60000010e23000006f32000012e54000002403000011e26000009e2100001440600000d406000008661000007662000003f54000008f5000000ab40000019f6000002360300001bb30000013506000006651000010e54000003e6400001be4000002250000001970300000ab6000000cf41000009f32000005f4300000b40400002ee60000003e3000002e50000001340600000b501000008e43000007e1300000561200000f502000003e20000006e3200000a404000003f62000012504000010e62000011506000019a5000001af50000004f4100000a503000003105000003f53000001404000001500000002b2000000ee23000018350000004663000008f24000007f4100000e50400000271400000fe52000020360000005e43000003f42000012404000011406000000f04000014400000003f2000000de6100000d50300000300000000be23000024f2000000c40300001310000000fe4300000040400000ee6400001050200001760600000ab2100002e100000004e41000007a2000001ee03000005f5400000ae51000009402000007b30000010500000009400000013f2300000de5300000ee15000017e05000018f04000023e03000017706000005616000010f20000004a60000004f54000001b2100000bf5100000de42000002b3000000840400000750000001bb5000000af6300000640300001340000000ee26000000e06000008501000014606000007502000003f32000012f51000008e50000011f23000006501000009e3100002af3000000366000000de6500000f50500000c405000005404000012e5200000550200000fe40000011e2100000b402000002e51000016b40000023b60000011f04000007e4000000e506000003e32000008e23000007e4300000f405000010f61000004404000028e6000001e101000002613000005e4000000a40500002af40000010f40000004503000028a6000001af6000000d50500002be03000024f4000000e406000003f43000002f5100000460300001110400000da6000001140000000b26000000df4000001ff40000016b50000005e53000010e64000002e61000008f51000007f5200000d40500000df50000006f41000002e4200000ce5100002b603000001e2500000c502000004e5100000940300001af20000002e32000002f6300001010300000b406000010f64000005712000005f62000002105000002f5400001aa30000002e60000000e1600000ce42000010f30000002e10000013e03000007a30000001f25000020a6000000af20000002f13000002f50000020760000003403000008f2000000ef23000007404000001e65000002f32000007a41000004f23000023f60000013e60000002000000003500000005614000008f40000001e1300001b33000001710000000df61000000f1600001fe50000000a2100001040000002f621000001e43000011604000000e26000001f6400000ce5400000ee2500000540500001ae60000000e53000001102000001f21000002b4000000f102000001e0300000940500000571400000de6200000be6100002fe0400000b503000000e43000003e42000012f40000029f04000001f54000000f2400000440500000de5000000b603000001f4300000ae23000020b30000001000000000101000000f1500000a501000002f4300001671000000e104000023b5000000ef2500000c50400000266200000be5300000ae4000002260600000ee05000004704000008406000007406000000f6400000d103000002a5000002472000000df62000006405000000f4300000fe51000000000000003f5000000ae61000002b1000001e60400000be2400000c40400000cf40000029725000002e4300000ae5400000ee6300000550000001b10100000950100002f604000018f0300000be65000001f14000027f0300000de5100000fe1000000d703000004e05000000e03000002f1400000060500000166300000440600000be0400000ae26000025f50000009e41000003404000000f54000008e61000007e6200000850300000750300002c500000027500000006e51000016f30000006502000027100000000623000009e32000004f05000001e14000005b5000003050000000b50500000cf51000023f5000000a50000000ce40000019b4000000e500000008e53000007e5300000571500000bf0400000a506000005e12000006e42000005503000004500000027f05000001f51000009e54000025f03000000e5400002c10000000b405000004703000020e6000000d106000008e24000007e41000012f50000002404000002614000007a61000010f5000000e400000004e63000022e0600000a40600000450100000250200001bb60000005e63000011605000020b60000000f6500001810000000df6400000160400000340600001bf30000008e65000007e65000005e54000006e54000004e2100000d40000000950400000062100000c102000007b61000012f10000010f6000002ef03000009f40000004e54000002e13000029f06000005e16000001f1000000940400000bf6100002bf05000020f30000001503000019f03000014f04000008505000007505000016e6000003010000000650400002850000000af2300000e603000031400000004e6200000ce41000000705000024f50000000405000028100000028f60000019e50000002f5200000da2100000050300001160300000be64000003e60000020f1000000840500002df40000007405000007f5000000350200000e70400000640400001e60500000550600000ae24000022603000001e5400002e70300000cf50000012e50000016f60000013f04000005e5000002fa21000030f04000023e50000018750000003e52000004502000030f6000002fa0400000540600000b10300001410100000bf64000025603000000e64000011f03000003e4300000cf1000000a10100000af2400000250000001770300001bf5000002db4000000a703000001f2300000c105000004402000020b4000000ba6000000fe50000009e52000000e0400000bf03000008f61000007f62000007e50000006f51000003e65000006e2000000cf5300000be51000000f1300001ee04000017e06000030e0500000be50000027a06000000f0300000de0300000771200000aa6000002720600000ae63000002b60000025e03000009101000008e64000007e61000005f12000009f5200002f204000006e53000001405000017f0600002d500000019b50000003505000020f60000013f60000004f63000018b50000002406000001b60000030704000005e1400000040600000810300000710300002ee03000030b60000008f64000007f6100002df50000022e0300000610200000d660000006f5300000340500001010100000b106000002a4000002cf40000004e64000010a6000003040400000561300001460500002d10000000510300000bf6200001fb60000005f14000009e10000005b6000002df6000001bb4000001ae30000008e51000007e5200000af2500000bf4100001ef03000006e41000000f0600000140600001e260000005b3000002f40400002cb4000000410100002db5000000df60000004f6400002ee05000008721000001a5000000af43000008a60000002e6200002e40400000250300002de4000001b73000002ce6000002d403000007f6000002ba06000005e62000000402000009105000003f60000016f4000002bf06000004a2100002cf2000002db60000024e50000010b21000002e5300002b401000011100000004e23000009f5300002a402000029404000007f20000009f10000003e63000002e14000001f0300001350000002b20600000a603000008106000024f3000000710600000460400000070400000d10100002ee04000005e20000006105000028401000016f50000013a50000008a40000001e63000027402000001504000020f40
  | 8 => 0x401000000e43000000f43000000e53000000e20000000e10000000f51000000104000000f42000000f31000000f10000000000000000f21000000650000000e21000000f32000000402000000500000000e31000000f40000000403000000405000000e50000000501000000e41000000e32000000e54000000504000000404000000f50000000e52000000101000000f52000000e40000000105000000f53000000f20000000102000000f30000000e51000000100000000e30000000502000000103000000505000000f41000000400000000503000000e42000000f54
  | _ => 0
def Z_I (s : ℕ) := bar 259 (Sgen 259 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 3 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 3 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 59 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 59 0 = true := h_4_0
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
theorem h_5_1500 : span (Z_I 5) 28 1500 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1528 0 = true := (@span_join (Z_I 5) 1500 0 28 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500)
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
theorem h_6_4500 : span (Z_I 6) 50 4500 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 4550 0 = true := (@span_join (Z_I 6) 4500 0 50 (@span_join (Z_I 6) 4350 0 150 (@span_join (Z_I 6) 4200 0 150 (@span_join (Z_I 6) 4050 0 150 (@span_join (Z_I 6) 3900 0 150 (@span_join (Z_I 6) 3750 0 150 (@span_join (Z_I 6) 3600 0 150 (@span_join (Z_I 6) 3450 0 150 (@span_join (Z_I 6) 3300 0 150 (@span_join (Z_I 6) 3150 0 150 (@span_join (Z_I 6) 3000 0 150 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000) h_6_3150) h_6_3300) h_6_3450) h_6_3600) h_6_3750) h_6_3900) h_6_4050) h_6_4200) h_6_4350) h_6_4500)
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
theorem h_7_1950 : span (Z_I 7) 61 1950 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 2011 0 = true := (@span_join (Z_I 7) 1950 0 61 (@span_join (Z_I 7) 1800 0 150 (@span_join (Z_I 7) 1650 0 150 (@span_join (Z_I 7) 1500 0 150 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500) h_7_1650) h_7_1800) h_7_1950)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502465396736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 259 9 (fun x : Fin 6 → Bool => (17215830502465396736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (13 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502465396736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 12]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502465396736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_78830__k10

theorem PEqualNP.Outside.V_meta_78830__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502465396736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502465396736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78830__k10.upper, PEqualNP.Outside.V_meta_78830__k10.lower⟩
