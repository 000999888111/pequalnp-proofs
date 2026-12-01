import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107524__k10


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

def rows_I : List ℕ := [13, 15, 15, 18, 19, 22, 23, 23, 24, 25, 26, 27, 27, 28, 29, 29, 29, 30, 30, 34, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 46, 46, 50, 51, 52, 53, 53, 54, 55, 55, 56, 57, 57, 58, 59, 59, 60, 60, 62, 62, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 84, 84, 84, 85, 85, 85, 96, 96, 96, 97, 97, 97, 112, 112, 112, 113, 113, 113, 45, 31, 47, 82, 83, 86, 31, 87, 88, 89, 90, 31, 91, 92, 31, 61, 93, 31, 94, 98, 99, 100, 45, 101, 102, 47, 103, 104, 45, 105, 106, 47, 107, 45, 108, 47, 110, 114, 115, 116, 61, 117, 118, 63, 119, 120, 61, 121, 122, 63, 123, 61, 124, 63, 126, 82, 98, 83, 99, 100, 101, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 88, 83, 89, 86, 92, 116, 87, 93, 117, 98, 100, 104, 99, 101, 105, 114, 116, 120, 115, 117, 121]
def xs_I : List ℕ := [0x38e38ccccccb176da5db69ed6bf1c71999999606db41b6d1dad7, 0x92495f0f0f3f38e3ce38f2e7f000001e1e1e7e71c79c71e1cfe, 0x124bf0ff00fc3d2fcf4bf3f4738007e1fe01f8781f9e07e7e0e7, 0x24912affff003ff48ffd23ffa3800001fffe007fe01ff807ff07, 0x3f03ff5555517ffff00003fffd7e07fe0000007fffe00007fff8, 0x3ffe40aaaaaebffffffffc4002fff8000000007ffffffff80000, 0x3fffffffffffeadb7ab6de9bdc7fffffffffff80000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x9
  | 4 => 0x4b
  | 5 => 0x1f1
  | 6 => 0x5d6
  | 7 => 0x40c
  | 8 => 0x44
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0xf992c8d0ddb4d3a7dca0bf41cc203f06bf883b4097c31cc1624d733e5fcaf88638e74e09
  | 4 => 0xfc1fb469f9551520f304b5f4f2d881f7eebbd481ea65dcc8e7546eade6c32bc6e5d5ae5ae25801bcd9f9e232d5bffdf6d45cf353c45bcb04c2015b57bd2c4055b6d3d4fab608ba83b4d76d8cb15002c6af4cd463ac3693b3abd8d762a4e8d756a458fe6da407e381a231e022a0ed6037a0d023c2971f028496c6fea989294b408093110080153f4f800ca3af7e1096487d50523b79a454f073ef8efc72af492e6f48cdc969babc8567e7658c5e7ec7085a26f39b59967a5859893fb356c078365596c52d54a1112b523049c850f15da25010e2bd4f99bea74acabb6b49f3bbc748e67e2d48c3c9e03e32b7a53ae45dee3774ac7637116914331a227a2f7d3c9f2e2960842dc969ad2db2376a29854acd298068d9250955681028cc6f0dc1ead70a9f369302ee326001f04f6c
  | 5 => 0xffb41f6aff7aa584ff33382fff2cb134fd79047afd1de334fd16f706fc87b9e0fc0d7110fbbbd139fbb6f9c1fb9ffd5bfb853a3afb73908efb06b7f5fafa01b6fa7d957af85b03a8f858f708f83f7ff4f7d1cbf7f7cf9984f6aebdf6f5311403f416e4c8f242bbfff1d4b378f15f7a15f05e1039f0443c66efe82c0fefd60756efb848d9ef8fabf1ee70b853ee343ecbedc7c311edafc3faedadfc93ed7ee95cecca2277ec8f770dec58433cec329f4ceb381e87eaddf004ea0cfc55e9e94ad7e8e71902e84879f1e71517dde6ebb75de684c579e62ce92ce5e08eb9e4b9bf37e49feb64e45da72ee3e51d2be3bbbab2e3835163e28639a8e263591be25876e7e23fd052e19e9c0ee137de98e09e9fd6e06351c5e00fd95adf801989df3eea38deefd0e6db2162e2daf1b433da9546eada250556d93de141d8f48420d8d16ffbd88bfcdfd7bd52ead7b17c82d7875599d5a6ab59d56af496d56838c2d50ccd1ad4f8cef3d4f4e06dd441418dd3a6a3c0d17a77efd17245aad0dac628d0d1fba3d080c5abd07dccfccf4624a7cf1bad23ced534fcce38ae13cdfc6fe6cdf13acecdd0f045cd528162cd45eedfcb8dac55cb459f5bcb20d8cbca7c3175c9c9db4fc96c4178c9504c77c862a485c75dda65c745f069c73c4112c63ed1d2c62816b8c612446dc25c7084c20c47ddc0594221c0301d27be3e76d0bc0ef70abbe947c7bbd5341dbbb8ebfabb6a6554bb4aa8b6bb13e7e2ba798ee0b9c4a97db9beb386b9928bd5b855ea0eb8527095b6879ee5b633098ab5fbab58b5bbe574b45fe4bdb3cc0089b33e4de0b31009f8b259d796b23909c6b1d99c24b1d0acdeb18c2dfab1281701b1237fdfb0d68d1fb0ccb648b0b9a3dcafb28297afa98e93af8899caaf7c24a3adf35bfcaaebf635aae34de3aaa640c3aa55c23faa210e0ea8c99c27a8982801a7942c02a77b4117a6e3e4b0a6139daba611a35fa41d34b9a3ff92fca3b3e07ea36c9cd1a27c7216a2698179a1fcee81a0d3e4a1a0bcd0a29fdb217e9edf31d39ed54c449e541be29e5241719d59f6719d34c7789cdb73779ccfde219c94a56a9c2cfd979bc221e19b95effd9b2857759a304c1a999bea1c99620bfc9948574b990df2979837f8d59832376d97f2d89597e3bdda974642a496bd2b9b955f0fa29541539594b828dd93a6df6c939f318b937b54f292d215cb9237a35f919076769128a0018ffa7f718fbb58e38d8d99398d4cba0f8c7013b88b17432c8a43e9588a105a5a89babea0875793a587243e338692e69885cbc64f856e59cb84da145b8485f1348451f61984358073832ba3b1819498a181756903816fbd5f813b97e180f0f83b805ce1c480553b87802124a27f4f36117dd26f647dc9ea8d7d7f64ce7cc464ca7bfdc69579e43ffb794240f6793998a47865fea177f6b10577dc181a776d431f771fe6e87581c51474101c0073b69edb72ee803c721f568a71adf14b7064708d704a9cba6ff530b96fcf0a1a6f3b01bc6eea986d6ed0e5b56e9652bb6e316c3f6d71f1c36d3e76e06d357c946cc37a226cba2bcb6c5be3596bf43c9f6bb111d96b31be386910592d68f34c3468df573f67cce5f4674d68a967217c6a670d4746670967a2661c7a8a65c41f7a64802abf633cb78662484c9361f57c4c6175ac2061561ebe612e20aa610637fc61027e2160d2607260bc01df60b9eb635fe67fea5f306ca65e7b5b545e3bf0665d8080f75cc47a5f5c02cbb25bc462fe5b3408f35ac65e795abd69fc5abce4dd5a8520df595657f35929fbb058d6bb63589dcbb7589a3419582e30d358110961580359c657ab0b4c56ae4f17566242da55adde66546a7a5b53fcf6f552dc3bf5528bcb3451fb9ed751d2146c5181ee72515db333513b15bc50925bfd5004127a4fabda474f220d774eb32c854da657bb4da580d24da114db4d3d3bbd4ccea42b4c7a91ac4c0f076f4bf7d52c4b6d402a4ae21b474ac223974ab147874a541156483a64bc45b4ff5544f6f7e3444916c543e9fa20434ef32a430c7061430c6371430a47a442937a1d420ce99c3fa5db403f3dea6e3ebabb4e3e3a13843cec9d7c3b94c1a13b83baf13b41181e3b15acd23ab22e1a3a7f1a253a5b06d13962451b393a6bec3911796d38a7ded5389b20b73827f7ad3726740336fcf93e368dff393675f94035bb65f434fb7eda34bc584c3308672a322ba5af31f496b3314f7f9b311166cd301842952fd3cc962f96560e2f5c82bd2f4e277d2f3398622f22b9be2f100eaf2eadf3512d4604fa2c0788992b7ccd982af39d812ab584b32a1aadbf298e564a28c4c9d427c4872227aca2b4267a3aa72659a48725dde3722518cc8925095568239353bb2380684223265c3f2316e27622052095220026eb21edf1aa21e52fd2217fbc9a2109c0f820e55704205eec171ebe38b91d7d186c1d26607e1a65523019ead3d719bc4e271925f5161907924818956ca11815a5f5179ab2e71796198016aef0b416ab42cf1684a565166965f015f461ee15dfddba158ed26f156fb89b15656ff614d5085314bdb42213af80611305eb120ebe60300e7c1ccb0e1158960df44b9d0d84f1180d6d7ac50d4659c00cd346430cc1016c0c905e450c69b3690c01c1570a7b253f0a1b3e21085d0171084317d5083af0870814f5fc07b88fdc067e426e05eaf6d1058187e7057cbec4050af1f104e449fa0461239a042a644103ccd30303610d57027bb0e702621c26018025f6010529f200efd9eb00c5626700a41dee009d9f83009c0411
  | 6 => 0xffe61441ffe439d0ffd86787ffb41f6aff9af26aff99abfcff40a730feed21aefee1ac1afe595789fe58e178fe496263fe3f9d16fe37a9a1fe0a6c0ffdd5beaafdb6a0e1fd9aee0ffd5fda80fcb4c9e5fcb3b614fc817475fc5a63fafc4021d0fc0300f8fbed1346fbabed3cfb56206efb275c97fb25dbccfb25ab04faf697cdfaecf594faeaf75bfae5bf0bfada4faafac07fd7faa9dc90fa354b92fa30006afa1ea9e1fa05d98ef9e6c176f993de89f975c2f9f93be980f91d38aaf915bba9f8e60d2df8b365f1f8af90a6f8918b36f87e9999f86e33eaf8277264f791b4c9f7837f03f712147bf678f024f5b21736f5a90295f576aceef56d3f37f56a14ecf516f7d3f4f51f2bf48c3936f4617014f4529229f41204e7f3c1f1b8f3a28160f396869bf38a9fd0f34c3e10f302542bf2ed6439f2ccd696f2ba9860f2aeb267f2a21a2ef281cca2f268c0c1f253eef2f2316da8f22f0182f21c9fb8f1d4b378f1cce96cf1a7ebaff18b5550f1830ab9f17c0b14f12976e9f0faffd4f0da7f4df0d4be5bf0ceb35ef024e5dcf012aa8fefdb078cefd52c6eefc3d4c6ef818acaef60abf8ef58cbe7ef523a22ef385737ef3327daef07ceb1eee536d8eec36abeee294047edbf184fed4b8f7bed17bd41ed0f14efecd207cfeca95968ec5f31f8ebda083deba252b9eb828554eb57752eeb4ee804eb3091a9eb136394eaf56333eaea6b0cea2cc2f4ea22d7f0ea20fac5ea1e8a64ea1a410bea14d7e5ea009ef4e9e34984e9de1e38e9cacf72e9a70823e923edf8e90b6458e8d390cce8c390d4e8c0cad7e832ef28e7eef0fae7e99d3de7d98f72e7c4e4ffe7a91a08e77a06d1e75dbeaee7347d12e7054d36e6e770b0e6b58fb2e6a06ec9e6776254e6268956e6054860e5dbb268e59863dde55d2970e535015be4fe568ce4d11c1ce4b9bf37e49feb64e4669abfe457e22fe435a6eae3d87e27e3bbbab2e3a625f2e327069ce2949f61e206e88ae1edcbcbe1ea70d4e1e733e6e16e2f87e1476e0ee12fdd88e11e5231e10af8dfe0d5e6b7e0b28c35e07a218ee05bfd77e024c454e0206c6ae01a3abadff709f1dff54851df70d33ddf6467c3df0f283cdf073a83defba52ddef008dadeb4dcacde250aa9ddd16382ddc535b4dcf4c596dc94f3c4dc786bdddc769488dc562b28dc4a0723dbfdec5edb7bbf03db7996ebdb17ba10daca012edac194aadab90eb7da9eba0cda226ae5da1feef3d8dcd55ad8bd4dccd8967535d7e44484d7ac58dfd7a20f44d78ad6aed77c1011d753a1d8d7538851d737abaed724e1dcd7143c45d705218ad6fc01ccd6e6f807d6bf4394d6ac50d1d6a2882ed64f938bd643ff01d5f6146bd5d77b9ed5caf897d5be8eccd58f2553d555fc1cd5243918d50cbf3ad50a01f1d4b3ef83d48f67aed480789bd4807352d4702c0bd381b359d345a39cd338feb6d32e6de4d24659edd2421129d07dccfcd07c90ccd00cfa28cfeeddcecfb7ef48cface311cf450d6fcf28ef62cf1bad23cf0a8309cef59c4dceac1702ceab3773ce9bdac4ce71a122ce54178fcdfd3ba7cdaa8fcccd9d9fa2cd749e7fcd430a38ccfe6800ccb1e129ccaf2c39cc9fad24cc78b755cc6fb064cbe685accba942a9cb8173e6cb56fc62cb46b450cb42dbc7cad7bf36ca83cb62ca5f8f73ca51d988ca435e07ca0c3f84c988d43ec9835ab1c97ce704c95ede53c9323e84c90ceaa2c8bb4cc4c89b6001c88c4701c852102fc81dcad2c7d43feac7a89106c791685cc78f5bd2c7340173c6cabf75c6b1b840c661477fc64893c1c63ebd03c5d9c9c4c5b16242c59cb516c58b9bb6c5576abdc540bcd0c5304282c4ca4fb5c4b3001ac4a400d3c4334f84c3ff4d56c3fb780bc3da0879c3bacfe8c38a1d89c388908ec37359c9c36f2b63c33ebd9cc2e283f7c2b25a3dc2989bb8c288a8d0c26365f7c21fa430c1cd06fbc1bbd886c17afd1dc1787849c16f0664c1375e87c11161eac10c86a8c103e256c0e6128ec0b5fc51c0a42076c08ab630c04779c6c00c3e61bfd9557abfd92c44bfcf4959bf9cbac2beea5628be9f7b9bbe7b309dbe5057a0be4e3b90be298da1bd50d8f7bcf9da64bcf3d314bcc5713abc99da70bb9ee5fcbb8fce21bad0f3a5ba79c60fb9c02932b9a7aa16b9603fdcb94dc7e9b947d1e2b93802c8b9242231b9090b05b8eccf5eb8d652d9b86a792cb863a4a6b85afc54b83f9693b81def34b811d39ab810835cb7f43b39b7f23e80b7cb7f60b7ad9bfbb77638ebb7515185b70d68f7b6fc70a8b6bf7c32b6bbb541b6a34c40b68ce9dfb689d992b6414a98b63e8000b61d06c3b60f1c6bb6092ca0b5e265e7b58d7e82b55adb6bb511b665b4f2ef88b4f2e8f7b471b516b42986bdb413f1bbb412cc06b3ca8248b3aa5943b3a84e9db33029e5b32ed73ab31009f8b2c51047b29f961eb2903799b216a59db1f45bc6b1d2fbf8b1d0acdeb1c75d3cb194e32ab0e44b42b0c219c7b07ee70fb033c505b02ee790b0074fc8afce2defafad978aafa98e93af77a776af6a3decaf58ee00af4b5937af360e25aefddf6baef8d1bcaed99892aecf341caecf249eaec77e61ae87aa65ae5fbe72ae2cffbcae1f2bd3addaa37fadd693baada934f1ad94ff5aad8f849bad57bbf3ad52cfefad396b55ad27d7c2acf4ee51accd0b3aaca49b27ac935573ac85d45fac7482aeac56e044ac1b8075ac0a494fabff68dfabd336fbabcd138dabca0321abafc2d7ab831279ab36eaa2ab0ec8dcaaf425faaaeabafeaae34de3aaa128cdaa6ca6a4aa657b0aaa5321e8aa478c92a9fdaa3da9d209c4a9a86cd1a9774218a947fbf8a909d881a8fe0f7da8deea33a89c70e3a87a652ba7fc3179a6ecbff6a66e794fa646ff6ea635a931a601a59aa5bd3130a5970a20a58df66fa56f6d55a5316834a4f8d2efa4e713aaa4de6b58a4a5cedaa46bcb33a414d98da3f85b80a3d0859ea3cf7b41a3b3f78da3b1749aa3a034d3a38b8774a38a6a8fa364286aa344111da33ac353a331ff08a31f33efa308922ea2d6be13a2be9ba4a26d5b68a21b3866a207c6f3a1765e8ca16cdd11a13d6799a137d39fa116dffca0f779b5a0bcd0a2a0a72260a03ea120a0285c009fdb4f139f829c0c9eee6f1d9edeb58d9e566afc9e18522e9df02a0a9d67ba469d0f33e09cd7e0a49c87b2e19c6f43d19c6e989a9c437a239c2b1ae79c06306f9bf6afc09be6c7a09b821eff9b7532759b64f2079afd801e9adf87999a2f20d29a2e8f4d99e7c22999c99df599c22848999e37309997b156997016b79967bbe69948574b99243b939916c47798da4f48988ef19d9860cd0d983e9a10981149f697e5084c97db316b97bb97c997aa79ea97683b1097326d11971110d596ec5ec196cafb9696a4b28496863b1b95d7395b95cfb2c7956da9f0955f0fa29555f1af9555bf2f9504857d94df3d4394cf421694b828dd947dce929453398b942e27d4941f0d1993e57c6b9397115e932a3fb092be23099282c221920ef29d920e05e291fd9fa591f830d591cddb1291c410d391aefa6091ad2ee4919a5ee1919076769115996f9108a4fe90bfebd590a35222904ad818902e36d090130bc18fd357578fd21ec78f9a65eb8f5a2d178f0075e08e3ace7b8e14a7dc8df2405f8df122048dd490358db447eb8d8a30fd8cf5e47d8cdd0e938cc6e4828c840bdc8c5ebe178bf007db8ba16e328b33de518ad315688ac64e988ab361d18a750e8c8a5e28d98a3de0b98a21844589d0f43589babea0897575068912afd488fb6e8f88d97d9088b634a9889fc2c988942f8a87d5db4387bd0ac8879e1ca387077dd186e8334f86dcefc686b1902386aca8058661b83d85997cef8581f484856ef8c5856cdb6685382a7d851260a184cc9a2b84a1956c8465672c843f06cd84120c028400e5e183ec14f183dececf83dbf5be83da89c583b5dc15839718f48378ca24836d9387835b0c9f832f4612832ca91a82fb3cd882c7ffd782774f63825321cb8243ae9d8215d9ca820b89b781c8123a812e4d4c811bd60b8115639a8065da90803f2fb4803cc61a802aa2567fbf3b9e7f77f86d7f6a12567f481be37f23f50d7f0f10cb7e8532517e810ea97e5536197e2b22537e0581777e04a4eb7de476277ddfbf627ddc1efe7dcfe7e07daf38c17d92a56a7d7f972e7d4d1cdc7d26c1267d256f5f7c834a7d7c7d42d27c7576947c7524da7c31839d7c1e31e77c0e012c7bf119357b8e0c277b5c227b7b2c3c207b1181ab7ab7ed757ab625517a9f7b6a7a8ae5147a57ff397a53beb97a0dbea379debb1d79d391ca7981780479523b0f794a538679408504793998a47931976c79296bdc792811df7925dd03790b1f9878bb154c78b9c64578966a1377da0e2b779e46b977865a4d778261da7757b80677026d0d769b357d766700b275fc94df75f8e40a75f0a90e75c4ff5375a03cfa7581c51475818a14757d90357574e7e375500d9874c4c410749d4a2f749a7b6c74460cd8740e7ee7740b827273ad166b735516f873066bc672c3fc76724409a1723a8e68723561d6720cdb1771ff676971e0c2e071cea90171b3496b714e80ca713e3e4170eb638c70bce395705cee137050588f6fbc51886fa350f56f94592c6f4dc4766ec61afb6e7de66d6e653ea26dfe36d16df812316dd0e81d6d8d466a6d7312906d70fa556d0c8f8e6d0474c56c6f8c706bf309c56bdf9fed6b610c216b1f60ec6b11d8a76aebc76e6a9380926a24eab869eef9d069ad41026970cbd3693c116f6935d25a69135d18690da52968f8a87868b0bde76891703067f1549167e6b583679575e967617821675da79e67399455672690a167138046670d474666ce0664668c2e91668408d6667977b26634fd9d65e4fa4465bc5ca0658da613658da5b4657b083765675b96652a581b650d3dca64cdbf5464b5144864687a0a645d7d2f643be6066438bd9b64338c89642da8ce6419b8b6640332e563f492e663ac3c7063ab83a66351570963358804630bf80362abac5962ab24086238822162384626622fbf1b622f97e26213f1cf6174a566615f9f0f614617ce60a6f40c6098d9fe60822e4e60487b04602b24a860227fc45ff0a9a25fcc53025fc761765fb54c005fac47dc5f734d485ec7bde35ec1289b5eb2c5795ea8a97f5e8481915e7937da5e4ec7525e14f4785e0a0a6e5ddc46bc5d23c9fc5d0c6ce55d00a5935cf53aa25c7566015c4e70ac5bbb26eb5b3d07855b39dbc85b2eba995b1e062c5b18c34c5b0155715afee9e45ad351c25ac133ad5ab899685a5bdad45a1d89c85a11c81d59f549ad59f1cf3559c30a945986b5e059592876593e9db259110e5958c0a76b58ba004f585edb1c58341c235828f5f85811096157f2467457ba997b57b516bd57b2b6b05791370256ea7a4b56d8cf3856b53ac9568699ee563ed20f5624aba055e76fc855a8dd2c55a60915559585a75528b91e551c910f5507dae454f3ed4154e5c21254d6704254d583585492df2554826e615478a6df5462b1bb54511c62544c58a0542aa901540c646a53bfc66553ba9b2f5377b22953658c7e5351756852e99e5652c18cd852790b8f5230d4865228d72b51fe773b51fc984451c029505186d3c851342367510554f550cbe6e950c9e52150a7cf235094c883508411e2504d12634fcf8bda4fb0b8244f82d58e4f722ea24f2e0a694f220d774f178b344e957a754e8e1c464e89a06c4e1fb32d4e1bdeef4df8146a4df0e9af4dec64d54dbd3db14d867b824d1a0d924cc508734cb96f414cab80da4ca6ec4b4c8b46e94c67bd704c4696224c18defa4c049a154bfec8334bf936204bf6bc4c4bb1c1f54b8b17194b72bf1b4b3efe474aee7bc44ac585574a8d79724a808b664a79d42149e69d6249e0d01149c26b5a49b7dba149a92dfd49a79bc24990a447494029e0493b46c6491140a3490df08748dce7ae48d3735948b1cd3948590e814816bddd480a66ac47a1753047a144cf479c32504760da88475e3294474d1994473eed57470a679646dab9ca46d9f38c468f60954638d308460a24e445f20ed645d549cc45a6f218459fa61e452d5a4e45274d2c44d76fac44afb29d44ad422f44a777f3449e22744405adaa43e09e4743c06d2d434ef32a4329bc51431ba0f742f1297342ea2d2142cafcdf42483ff441e1b13341decdc041d6c27641b4904e41a66c954143a07a412589f241072fd8407e5eef3fe8fb823f87d74f3f65b5273f42be173f3dc1ac3eac462f3ea5268e3ea2a2ea3e99ff993e468d643de2c0d23d9f579f3d8ff1063d2eb26d3d25c8c73d0780e63cd8d9353c9a682f3c39f5383c1bd1c43bc771c13b8d5ac73b498c553b41181e3ac5d7313ab6f82b3a8f42273a56be983a01f0f839fd930839efa8df39928b09397729e83927ecbb39240b45390210d238a7ded538781a44387047753837e9a13836223a37d010e037776c793769a7d9375101ef373ba87f370708a836fcf93e36789787360c258835cedd0635b80f5335a9b0cc357a2c8f351eef8f3491b7ff34881b6d34507b1c33bc4e6833a494fe33677f3b335d6290332468773316a3713305f30832ccc20b328f99933289d74a3269f927322315223213f3203204222631fb026831f6e3e631e5f8a331c4c4ab3182f4383142ff9d3121917830f9c980308b615e306a3c90306005dc3010fc7b2fd9c3a42fcaa6772fb2f01f2faab06d2f8e684a2f7f73ee2f760df52f65a01b2ef76b0b2ee964322ece9a552ec3ea8a2e816f692e6ebaa02e4dac812e4d4f822e33162f2df0d08c2dcff0b62dbcc9462da5a3c12d9a25cd2d09103a2ccf91102cbc57912c7200b52c6b3f392c087d3a2ba1a6122b97d1fc2b62b7a62b5848b42aec6c082ab435f12a5d1b352a2fbb502a17e92e2a13600a2a128df729f49ce929bdedd829b1605a29a2e7c129390c6f29130b6b28eae1d428c64d832898185d27a17cd927784ecc270c892026e989b626e5864826658e812641dc63263135e52620e1942615fd62260d1b1225af1874259a2b362585ac982559bb0e254c36a4252ba1bf24f62602248f202c247f6d8124563d202452502024491b4c2410103423e7f1f323d8b6c62366cdeb23508fb3232cbb03230680e022dd1e6722c8dce922c7c3742294f3c6228effba228e5c6e2204edb121ef708621d985c221c62d8321a3c696217794a3211f3150209bb5b2206db8a72065c1842059f3031fb200b61f9a2ad11efa78a71e993b6a1e7abca21e6cada21e59b87e1e531b6a1e530eac1e2a6b451e2911481dfed7be1d93ce231d0e2f151d0771e31cf89d481cf68d791c0b87441c07c7681be5d3bc1bcab0091bc985881bc83fa81bad61c91b9d53d31b8726681b69a8521b68001b1b4381b31b23f5fd1afc9f891acda33c1acd57a71aaa62cf19e956c419e919fb19e6ae8a19e161da19609fa9191bd01818fb196218d7789118ad90cc188639a5188585fd1837f1bb17f2d3b0179c593117899462177582011764e618176278791743e47a1716edd716aef0b416a0a16f166a33151614b30d1608da2f15d92d0015d26ad1159f0dae1579f27815656ff6155157f8154988d514d8dcf414a960f114a5ecc514a0875914955895147672b614601709143703641413bb8113fc8b0513ebcffa13e6906b13663e0b1362a54212f30e9e12c1e04212bff4a412908a16125c4179121312e4120d8ef711bab5dd111a922e110e1d071106b1a510f4493410aa1a12105780341043368b0ff35f580ff1f0240f89efe40f7b18c60f6f10f90f608d6b0f5d7a990f4b32780f42c2ba0ef20ef90eeff9390ec671e30eb431f90e67885c0e65e78b0e3d10d80df44b9d0de1216f0dbbffe80d9dfd710d7704210d71666c0d6b37bf0cf253fa0ca298430c7191b70bf98d1a0bf561c10bb93a2a0b0b35ef0aeb1d200ae99eb10abd5c090a8ea57c0a868a9e0a4ea7830a3a531c09c0a07c099fd7160972ed4e09680823093ce56f0939bd0409348bf2092ea837092a945d09251607090d42ec0903ec000903620c08f4f89008eb3f040871b02c08215f18080675f607d86d6d07cbeded07b33fc807a39bc3079fc9af0792560f078bfd0d078130e20777434b0755e0e00738da970733a81f06ffb16006be227d068c6cfb06471737063de0da05f9987805c6d506058658cb056ba74005497a6d05468d2e052e191104ac0b1c047642b404627049044b32fc03fb79dd03f3df1b03da7ba10342a8b602ce602b02b991ad0201066001cd116d01b80e0301a5ffc70153863c01273429012241b00100a63600e3860d00dcfdc600d2a4a600c5626700a91dda00a06f6b0080c55c0059c945002517ea00231ced00210d92
  | 7 => 0xff1f807dfefab92afe3f9d16fe26b3b0fe1d9728fdcca0b7fdbd1346fd9c944dfd5fda80fcd85a69fcb3b614fca89afbfc723ca7fc23b2ccfbd25bd3fb7398eefb5a4663fb25ab04fb1cfb59faf697cdfada4faafa8fa4e5fa6d69a0fa110de9fa0b3092f9e6c176f8a4e5d8f868c13cf853feedf8447fd8f83ae377f81c7c87f704879af6f8258ef6e6d9f7f6a67c61f69d7c22f69207ccf6809adef67c91eaf64b5cbef61485f8f5e830bbf5c8a6f7f584a643f55b14f6f552cd4ef5325b56f4ea5b9ff4a98329f44621f0f42644cdf38a9fd0f2fa9918f2ed6439f25aae9cf2316da8f1c3006bf184b50cf17e9c78f12e90b0f10ade92f0faebaaf07f7670f058c6c8f04af2dfefe435bcefddd09fef818acaef2c0da5ef2bac1fef283f2beec36abeee889412ee8756abee6a50c1edda1941ed659e18ed0f14efed0a5a1cec70e68fec5f31f8eb7e282eeb73c304eb3ce425eb260633eaee10b2ead23925ea9f80aeea716205ea200351e95bc96de956037be8f5ababe8f36d74e8e4a8a7e89a405be87b61ade872c67ae855cad7e78a3743e6e19324e6b58fb2e6aed5ebe65c4a04e6268956e60e23a6e55f3d37e501d757e4af5a1fe41a369fe3d30272e3ac6135e3a625f2e3a5af50e3363d3de3283fcee32340c1e30e6730e2af59e1e1f821c3e0975229dff54851deb4dcacdea8397dddeff462dde053bcdd7899badd38a90ddd0b4ea5dcb2eb90dc805677dc6155b8dc0f84e5dbf6f277db9fb702db7996ebdaed77c9da7e8089da6a40a8da192b0fda0cb2c1d9cb0816d9bf28b7d91ff79dd8bd4dccd89fd502d89c4b95d8988c89d7f39b3cd7c05329d7a1b8edd7a131c2d78ad6aed781b8bbd73a93e6d705218ad6cb704dd66722e4d65e1d7fd5be0193d5b41f4fd5b1c5ebd576dc78d523dd8bd5182499d503554bd4b3ef83d4807352d46f5e04d3c625edd39f3242d259fddcd23184d3d23163aad212caddd19fe30fd1914b5bd18a0c20d161e339d139c54dd1329041d1295ac9d0cc727fd08fd735d06ff09ad02a08aecfda316acfb9ac41ce7b90c7ce775949ce40f74ecd319d38cd251092cbe685accb42dbc7cae47c5fcabff696ca9f335bca8aa0d7ca75f8d6c8ea7b78c8dd572fc8dafc63c882a6a9c7ff1ff2c7d29e86c78f5bd2c7297481c7130e75c6f8f64ec6f8e772c6bf8053c68ba380c67ead46c66b87bbc6503da8c641cf3bc63f4c48c60650d1c5f7d13ec59728c4c5831bedc55cc609c4e34f68c4b3001ac4843558c3fb780bc38cb79ac386cadcc384b128c268d986c23d55dbc2151903c1e96387c1deaaa9c0b5fc51c080fd25c032cda0bfdabc83bf335636bf2a7248bf1dd336be8121aabe705e7dbe51fd70be1acbaabda69601bd77b49bbd4d1f4abcf3d314bcd09c71bcad77b2bc46d30fbc14a4b9bbf4f3e6bba4ae2dbb96da44bb8e7ccdbb4ab5a0bafeffcbbab67fdcbab1ec68ba689838ba382bf8b9f245f8b9eb3c1bb99beb20b98c2836b9448d04b94054e4b91b424db8dfaf53b863a4a6b85afc54b852fb1cb82bf1e8b7a0261db78511fcb769d955b7515185b71205a3b6dd0266b6bfaa69b6bbb541b5c9d2d1b55a7629b4f2ef88b477d9a0b3e627c0b3c067f0b3beaddfb342ef57b33c345fb226c0e2b21a97c8b1fabf93b1ce4f6ab1acf52bb16c5483b15cc4dbb0e44b42b00a39e0b005db65afbca327af9be1ffaf6ff171af4b5937ae9b537cae6f2826ae6cd28badde8ba1add9e239acbd99f2ac935573ac56e044ac0bcc80abe0c7afaba27fa1ab3f2424ab2f19aeaaee1e0aaadc84f3aa6ca6a4aa478c92aa39d571aa2a0505aa02c514a9b07fbfa9af483aa989bdd5a97ddee0a96e5e31a9540b75a94db1c7a9427e2ca92b187aa8ca4213a8c1f811a8b182d8a8625ef7a857360aa856cfb4a8281d31a81a4948a8059dc8a7dc642fa70a831ca6f02580a688be08a6616d2da65fab00a65c9b5aa60d5903a5cafef0a5218f86a43fb8dba3c8c17aa3c03b5da38984eba3695893a343196da32da733a2d87573a2d6be13a2cda020a2be12afa26652efa2611235a256ebb4a2451245a18845c8a1739a54a16dac48a1516186a0eb2487a0de8c85a0bc665ca0acd142a07f9638a07779c0a06996c4a05028cca0421ce3a040bb84a0285c00a00f52d19fdb4f139f3e5b919f3833f19f120d529ec0b5a99e2f0ff99dd535769da5e5419d3584f79cd85f2d9ccf67359c4427749bc690e99aff799e9af2972a9a7b27b79a6abadd9a13b87499fd699599187eb7990941e99902106698b9aa6c988ef19d98036b6797fa51c697bb97c99741b98997326d119702374e96cf61cf960d2cd9960bddfb95f1cd3595cfb2c795531af594e4607294daa50e9448086594293e94941c15cd932a3fb0928e98369203b09a91fd9fa591cf66029152383690e9a50090b91dd190a35222901158ff8fe032978f7847ba8f6fcbe98f510f248e83d21c8e5192c28dd490358dc2e5ac8dba24908db6de258d9a75998d9a23a58d6ac84c8d43f43d8cf14c638cc6e4828c4f65ce8c2c81318bfcc2098bcce48a8ba16e328b957c568b5fa5708b3273978acb61b88a6bb32e8a5e28d98a2a5ed68a29544589d5af9389babea089757506894473b588d97d90885b4e0e88449dcd87eb0c2187b91eea87ab159b877b0cc286c9bdb485db13ab85ca2283858a25f8856f4c508529186384662ccf84415f118435f98783d96be283b5dc1583445244834395b98332f6e482a78e94828f4cff826e77a181b8015a81917c33815434b080acad9880a0b66b7f034f167eef74ab7e278c237dd5a73a7d9d4afe7d993ad77d7553617ce2bf377cbc98987cb877067c6cc0537c5d250d7c2b943d7c0e012c7b47e9437ad174127ac081907ab625517a8a60247a61e9467a3bc2a779ea880079e73ae179c88f287984cc0f7960be9e79424cec791f8f4678be99bc78b0c5d37837ec947801dd7077f1c7ce77c67bf876d34b83768b0b8976286c58761b844d744430b973d995f873d8c01d7357bccf735516f8732e515772fd39a672b7286a7254a42572329ca1721f489071f403e971ab3afa7192c1bd710418287100134f70f2803f70d8996e701678b76ff7dfea6fbb65d36f8ec2676f8ba0406f76e5736f7660686f1b58a96f1116d96e97c6be6e7de66d6e4024aa6e0d13516e01a12e6de6cc316d8d466a6d417e946cff5d456cd19a186c43b03a6c2a73ea6bf9f5b76be09fe26b8ca2e96b8913b56b74b7f06b30eb156a841b5669cdfcbd68f01ff768e8234c68a8d947686a6b2f67a9d5046777fdb06743b742670dcf2866cf908566ce066466c3e0ec66c011706680eed06619c0dc66047dd265ee7bc865ac6e0e657b0837657121996524edad64f823826463c2536430be1a63dfc6ab63d18da26366b619630e7a8d62fe65b262d7496b62b80ecd624e1eb362182a0461a0fd96614617ce61206e1e607ed5b86050e8b7601aadb15ffa2e105fe78baf5f56b1d55f48be2b5f2c51b25f2464545ea8a97f5e7e1a795e0a0a6e5df677155df406b45de77d935dd907855d4434185d02e8435cf96a485cd343a95c4f18285c2bf8e15c0f0f445b1e062c5ac930795abfd0d05a5bdad459f9b9c65986b5e059617f07590a348558bd052b58ade2ee589b94e9583d33c85811096158106cd0581011ed57d75b0557b7e1ab5791370257713d435747ae945727c04b57078a5a57071daf56cbbc2c56ab623b560b697455d056e655bf9a055507ca6a54f3d7e954880885547e501a5478a6df544c58a054029a2153ff71b653fa40a453d4c8f25339e4135325c98a53145ab6529edd77526178dd5228d72b51a6dfd251432a23512cc5de510ccbe9508411e2505b17194faeec9e4f8908f64f03c47d4ed18db74eaf4dee4e7ede494e6c23c54d7c3e8c4d1c23ff4cdedbfe4cdd63984cb251aa4b6052fe4b5f222a4aa70d0d4a883dd24a3af0c249cb90bb49acf7ee4964a1a349470ea4492b786c490551cd48c75c4948c13ac64830ce30482ea69c4816c32b47a357f1479e58b147796acb476aee1346d9f38c4684abac463be4c145f91b3c45da83df45add0ab459fa61e45960758457466e144c0a2cc44ac762d449e22744447317b44124d6e4407c36e43f26e1043f1cae64383d3f94381b961434fa904432cb96142ff0f3f42fe6bb242f129734258d34542054bd94194f3f7417cad624129e0c641072fd8408609254084a8894078fd1640752974407350ed40542b8f3fb7030d3ead3b863e978d403e6e203f3e66d1ad3e5054873e353dd93e18da573e030fcf3dcf6dfa3d8ff1063d12925d3cf7225f3c09603a3bfb037b3bbd6f4e3b024d4d3abbe6273aa863fb3a509e643a473f8139af461439891f753960d29c39209d2d39191b2c38bbbb7937d4c9a6378f979f3724e6af36b80047367fd1193544a9ca34c60df734b215a0348eca48343299d8342aac423402b75b33aed1ca33a4f71832c3e5153276ac11325e2a0b3250aced32313faf31f6e3e631af62c4318c7309315bb8b3315065373126554730ec3e0d30937857304111c430160d052f760df52f21862f2edc91da2ebd48b32e6fb4712e6bdaa92e24e71d2dddee7a2dd41be72dad4fca2ca58bcf2c7fa83d2c68c3522c60e3d52bd6d0642bcabd1d2b62b7a62b29094a2b1c9a892ae7a9cd2a867ed32a7e4e342a704bb9297a916329445f7929425e7a293fee1929130b6b28cbea6a28c2865e28abee2e28a68e78284ad6a4284551ad279e06e5279b4c0e274af59d273c3e64272ead7a26e58648263f4ba2261e2d36261bd129260d1b12257a85702578727c252ef40b2519d2c024e68bfc2496689124869da4241306a323d5c02723a6107e23a2b5ad2375719b230680e022dea3ea22dd1e6722508b65223e039022305471220ff73a21be80ef217b7391212161672094c7321ffd52631ff0fcc51fd3efea1fd1fa5c1f680a421f4ac7161f48f9031f4754191ed5669e1e85cb781e2a6b451e247d971dee85b61dd3d43b1db355441daf06011da786141d43209a1cf2c7371ce864231c6b2bba1c69c3fd1c47a5d21c315b2e1c036bb81bbb3a1e1ac23c46196372bf195feaf4191e6a3418e1412818d6083018ce4f3f18a5969d184e2c2117fe390f17f2d3b017ea55dd17e31c0817cf9d0d1776faf01745d3ab16f3babd16ac3a6316a3aec91695dae0167400821608907e15c5cd7e15571f571517782014f8df5314d41d7714c8c0b114b089081491dab814911a4414775fd114723031146a18a214249f4b13d2b0ca1362a54212551089120d8ef711beab05111c85b011021dac10e19f4b105976c510297f820fac763f0f78b4d10ee5285c0ebdae7b0e67885c0e52f4170e4a53170e3d10d80defa71e0db32f550cf253fa0ca390890c5720450c49a6210be9cd770bd08fee0bcd56a80bc110d90bbcf29d0b98c9d80b782edd0b4761230b093a7c0afcf1a10a8ea57c0a71f4ba09f922eb09f74f2709e9257d0976363b09754863096e28c20964c1bc093ce56f0939bd0409348bf2092ea83708cf5e4f088bb1ad0871b02c086ba9e30785b2a8070c811606f4727206e4d3f80647173705db265505d9142c05ce495d0574e06a05497a6d0548922b053f916c0531f5ea04fb2d7904de214e0481a8130442092c03ef5e4103d352b503b08374035636a6032fa9670323d9fb02e13e2702c7bc3a0217063c0203e7ac01d2dba1019ae724018169f8017c4e570164e3db015b9bf6012694ef0117c65000faced500bf238e0096408f00898c72001e60db
  | 8 => 0xfefab92afd9c944dfcd85a69fc723ca7f2316da8eb3ce425e8f36d74e3363d3de1f821c3d02a08aece7b90c7cbe685acc6bf8053c386cadcc1e96387bda69601bcd09c71bc46d30fbba4ae2dbb96da44b6bfaa69b3e627c0b3beaddfae6f2826a857360aa2cda0209f120d529da5e54197326d11960bddfb94293e949152383683b5dc15768b0b896f8ba0406c2a73ea6bf9f5b76b8ca2e96a841b56624e1eb3583d33c8544c58a04e7ede494cdd639848c13ac6482ea69c45add0ab3e030fcf378f979f32c3e515315065372bcabd1d2a704bb929425e7a284551ad1e85cb781cf2c73717fe390f16ac3a631517782014f8df5314775fd10bd08fee0bc110d909f922eb0964c1bc04fb2d790203e7ac
  | 9 => 0x97326d11
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0x220300001d22100000132300000821400000821300001120300000332400001d220000013204
  | 4 => 0x3b3040000343030001a722300003831300004ba1000000124300005e22300011933400009121400000132500004ba3000008721200005d21500015920100004a22500003e2350000c933500003422500002f2130000ba3150001752040000aa33500011b33000004a2240000112310000e124200009832500015730300000722500008233500002921500000e2200000583250000002140000c32130000f022000005233500004c3250000bc2300001962310000fd2040000c622300009c2230000f731400016f22400000e3150000762250000d220500016f2250000002130000ca20400008b21300001123000005d21400004ba240000f23120000272420000c321400004ba210000b131400005b22300003121500005522300008a24200002921400009231500004ba2300001922500006a20200004531200003f31300000e2240000723230000382420001c2223
  | 5 => 0x9c213000167304000286203000166a0200013a21200002720500017a2050000aa33500025021500021c3400001732040002ed23200002b2100000b42050001e02260000712430001252310000933340002c02060000aa2400001602050000f33130002542120000f13510000482410001e022400008e2200000a620400013a2160001d92160000303130002592210001632160003ada140001fe22100012b2210004772100000503310000683430001262150001e830400035ab5400003230100056920400028620600041420500052922000000024300005bb1200019a2240002bf21500020f25000018f3140004672050003ada1300007132300006f2210003513460002132040002102030000ee2260005562210000e722100039f205000348336000166a1200020d2040003ada150004bf21500008722100016220600033c3150000f62140004a221600033c3040000d721500031f2140000b02150000043210001cb23500039d2210000a72140004b52100000233230001d3321000413a0500001631200013b3120004782050000393200001aa20500002a30600005b6400004a2215000413a020001922250000202050000233130000a332100018a20400031c32300012823600010a32400031131200004530500018e3130001f625000042733000002421200013022100014d22300017222400012521500016f2050001022260000a6206000242314000028313000290213000160203000174352000294316000273b5400057e7130000c82310001372140003c23120002ad3200001262130001252360000c02050000a12140001202250000b92160001142210000842060002e12020000e4221000413a0400008821500012523000000820600037120500014eb130000f921400023d3260000f522500007e22600039d20500001a21600007b216000233335000022320000094a120000b420400029d3210000e722500017520400005033000007221600007122100048a20400007122500004021500028e340000166a130002063260003e7b500002423230000b02130000bb21500036c2050000a72130000312160002cb2130005152040001d336000002d3430001d332600001821600008e2250000872250000432010004f620500045332100011621400001b2350000482310000af20600036c2040000b42060004e02150001892250001a834500031823200002f2230000cc21600007920200005623400025b36200009c2160001dbb150001632140002cd21500036c20600004532100001523200001323100004021400007e22500007b2150000d620500028e35000005b6230001743350001a83230001ae21000022f33000029b2050002c020500015a3360002862040003022140004bb23600020036000001d2040000043100004a72250002ad3100000f921300001b2310003c33040002e72210004093600004c821600014c20400048f21500011332600013b302000273a050001c624100015822600023d22100040833200003c2120004772160005112210001292100002a32140003f02210004042050001932410005112250001ca2210005742100001632130000de3160002922320002d0b5000005a20100017633000043422100039b2060000be336000094b5400008bb5400025d2140000b03460000ae3350001ae31300041e63400039c36000012d2620003d62150002ef2040000e036100032c32100009d32500025c20400028e3600002e52140001cb21500050f22400018da1500005bb540002a32120003897240000793350000572250000c13210002fc2340002c12040000cb22100018da1300035d3320000be20400016535100021b2320004562200000533150003bb204000166a1500057ea040000162320004d921600039b2040001a322300000820500009472300003933600029420500002c32500002a3160000712200001d921400015e22100016220500002332500039720300034d2320000193250000df2310000dd36000015b21500000f20200039221500015a21400032c3400003896350003d6216000166a100000fc2130002ea36000001a2140000f621300036d63400048f2140002792430000b82040003652030001a321400001c21300018a20300011322100023d2050004772130000d721300011921500016534100030120400034d23600018da1400016920500035ab020001a3216000007b050002e720500025c21200057831500009e3510001a9205000166a140000932100000bc2030002f421200057ea030000b02100003cc2140000ce2160000be23200013a21500000820400041a21500041122500013c2240001563010000b92150001653610003712060000b820500016736000009e3140000162430000512100000a620500003032600020032100004821000010721400041363100025e3130000842050000af2050001b22430000bc2040001442200000fc2230000fc21600007122600051b20400004f2210002ef2030000f622300037122400025f2300000f62160000552050002253600000de2250001832430000d72230000d721600013a21300023a21300015a2150001666340002e72060001202210003922140004703600001d330400016623200007e20400001b23600010632100001a2150000482400001562430001072160002da20500025922400008821400015b214000273b130001282040002fa2210003a02030003262310001822020001352210002dd23600034522500022620400026b2130001022310001cb2310000940000003712260001a32130002cd20500010e2320000f031300021320300016c2320000402130002c022100029b2060001432100001aa20300029e2210002683210000e324300004d30100014c2050004703040003052240002972260004ab3510003032240000882160000bd2140001cb2360000002130000ce21400029722400006e2260000c02320000453600002d82050001aa20600014e7240000dd3210000de3040002572150004ed20400001b2300000b921400022020600019222100027420200022020400017320200018b21500000700000012723100025021600057ea05
  | 6 => 0x59635000183a0200021c2320000732130002c320700010433000022820600029436000017c50500002232100011720500011520600005e23100007821300033c6050001e52260001f731200005a2430000153010002aa3030001312300001112060000f83410002c13050002ca34000010b20500039d2050002052050000c934200009f23200008532100009821000024e23000004c6250001803030000b431200001222700005324100004a2060003743300000afb5000000023000000621000035820700004663100009432100008db120003b23500003a1205000372a1500008732100014820700016f22500017c1050001202070003b62300000fd20600003862400016331200002c6340000f72160002943160001d32240000b37140001b32060000296250000f420400031a2410001d06040001ab2400000262400000cab5100017c5000000dc20300009b3130001922040002682210002313600000523300002b432100013721700003e3070000be35000002a2310000072010001b42250002db2040000b322000001e6350001543140003f32300000eb22500006933200029430500012520700000521500002624200009b3720000e622500001732100039d2060003aa23000022720500006c2210000e2214000045205000014340000021230000401b6000001c23100025d23200001a23100025fb540000803120001a530400016222500007c2100002d73400000caa4100003032100011e3600001b72250001403300000962300001972250003762060001432270003bdb6000001020400024fa120003d930400017c40100019222400036fa0400035e23200019660400000b34300013721500002371000019720500018d22100016c21200006e3130002693050000702200000163700001b0340000049a610001bb2050002f62300000333430002be2060002e524100000c23100003331200002fb2100001a30400006a2250000737240000de21000036020600014724000014434300009b3520002013300003fb2040001a03060000b322600011f2160000252420003c375100030d203000234b650001772130000d52100000af6340001ce35000007d2060000253300001886300000523310000ec3300002d1b2300002cb6100006130700010e3130003db33000016a22400002ca0100011120300009f2150000a26340002c8b600000a061300004330100021e2210001622060000a624000019220700007220600026722100003a3230001122170000ca6130000962310000ff3120000c72150002132060002222120003602050001693610001887250000692020000052100002a923000022e2040000502030003582040003f32040002fb2050002b837000014b20500004722000002d7140002efa01000234a050001b9b0600009f31200008db040001d720700002ca5100002d61500030533000036020700013e3210001e82070002132040000683120002272060000772210000393300003582060001452050000caa510002d73600000722310001432250000caa2100024324000007363500040735000005e32100016222700040520700004f20200005f2400002c8a030001072060003a5634000011204000108a610000982150003a52310000596340001052230000bd360000236b6000025424000001435000012022500011f21400034b2050001086300000143300000d421200011fa1300002c630000200316000234a040001c13400002d420400039b2420000b3a0500000720600017761400011720400011520500018933100026b3720000123100000c833000004c62400004961400008b213000051303000111205000266b2300036622100026437200010b20400002232500001023000007d20700007022600031fa050000bc212000271616000234a06000183a030001d0b650002042020001142400002162130000ea2210001342210000583010002e224000009c26000025cb630001f92040002243400000523210000caa610002e73300000b421700002962400011522400036830400017cf5000026536000004f30100001932000015d62100009f21600016f2100002db2060000fb3210000542030000f233100004a20700008a33000039b2400000f42030000192250001d333600024fb6200001e63100030334000006a2210000dab310000fd37200040520500027c3300000043430003062200000b4215000012221000237e500001cb3260002d735000037d2300003dc20400034b2040000eb22400023c3120000912120003a2b600003582050003083600000e6224000073a150000c0204000236b230000df21400012435000000c2030001d23040003183610000b72210002332050002c320500035d343000059a14000196b6500012d320000007204000237e120002ab20500027920400006a22700026ea010001d32210002dc23200008e20400000a20200000f21300020134000011f6150002022060002d8a0500012731200006a2200000712210000db21400000e2100001776130000342400002ca33000000a30100026f20400012e2050001322400002f9b600002d3232000188b2500023740400033130500007720400011b34000010c22400006b2270000c42040002cf32100036371300008233000037c2040002c231200033ca0400002fb600002e020500000420300025ca010000b32250000052140001e03020000b3a240000e72070002492050001c231200005921600033e2420002bf2070000643210001ea27200020923100033424100023750400016122100006f20400002eb60000188325000168b540001b4370000237f13000167b5400023710000016120300038636000000a221000029a14000237e520000522270002d737000026ea04000363a51000119b2100037c2300002832050003b23400001a03050003bb2040000d73700003a120600017f34600015db5400013061500005332100024b2150000a620200034b20600003533000004122100009623600001822100026023200007021300032533200021a2310002ef6050001273270001703310003647210002d074000001635000002d215000188b010000501010000943040000c020700014720200014e21200008723500001634000003a2270003631010001693360001dd26000019133000025822300032a60400033232500007d221000237e540001191010001967230002b83600000daa6100001120500007c2250002982500001d820700007722500003a2250000122260001aa30300017cf4000007223600011832100023750000032232400002fa5100002fa62000237f400001c333000019923000030023100017f3130003762050001d5b2300025820600005771200006c2040002fe20400011f61400014031200014f31300006d2250000553210001d8206000271a1500020136000024232100023421200012020500023321200002010100008e2060002d07200001d233000008c34000008d7120002672070000b3a210000093430000d032100012433000000b320000028232000237f5000037a6500002c43210000b3626000196a0200015a3040001b9b23000057a610001d8205000023a610001196130001172260002ac23200024c2140002383300000813500001ac3620000002600002582050001533130000732160002f43210001ab2410002d0624000108b2100015863000040030500010e22600004b3030001233130001703300002ed32100017cf30000000201000237e030001f92060002c763100023f2040001482060002aa30500001120200017520700002d214000237f42000073b0300001432000002da130003a120700005921500017cf100002b834000025820700002234300014e26000023e232000024230000194b230002666500000c53150003382040001233030001553300002022210001a161600005222600012520400036122500023420400013d23200001922100023321300001b2100001d720500023740500027d221000308350000188b630003cc2040000122250002ef6040000b36150000fc3360001d72060001bb2210001cb221000188a610003053600000e4b5400011fb0600001a3600001a034000003a2210002013500000fb3200002ca36000021d2320003c52040000e4a510000dab540000953200001ab31200015733000022720700002d2100000173200000e52020003013510000cab200000c931200024f75000011971300015f23100026f20500017ce12000073a130002ed33100015db6200023740200036f7510000b36250000dc2040002ca3700000e12400001b82030000873050002716350000dc3160000db33600017c4040001533620000bfb250003503500000813400002602150000933400002371040000043320001a16040002af35000005820500017f2200002d933000016b3300000d633600029f713000059a1300014e2410000fb33000008a3210003782070000aa23200039d2040001922050001fa22100012020400002da160000d330400037820500014724100031734000040734000007362500023320400040520400017c50400025c63500002d61000013936000006a2260000693150002d32140000d42060000a0b650000c23260000cab210003cc2050001bd20200029933200025763500017ce5200029fa5100015531200017cf130003aa27000026f21200000720700005b100000353330000136b6300027634000029a2320001322410000596240000633010002d0a150000bfb6000017f243000130b2300031163500037031300020137000029d20700012bb620002466350001fe3400003722150001d0a0100008db650000b36200000dc213000196a060000d4332000177a150003762040003fd36000029f101000029a1200024d23100000820400011c36200025fb600001a1b6000012e3170002366310001752040000d03040001482050002c82030002332060002fa6340002f96140001a536000017ce5400017c5030001293210002b83500002346120001e82050002b83300000c4221000109243000385206000108b630000883160000a0a610001052030002ab2060001ce330000086317000057a510000b3a2000001733000027d2040000803160002bc34000040520600017ce4000022c2430002c430400029f7140001072070001553020003f7630000225231000060203000266b6100005e3300002102020002ac215000057b5400010f22100002d10100004a2050001ec204000130a0200002a23000027724000020d31200001120300016a3210001a1a1500020220500022432100006131700017ce32000237f5300009821700031161600002d6140000c6262000046b250001c331200022c32500021224100004722600008a3620000bc20600027172400008d31200007820300024c2320000e4b6000029d20500020d243000158a010001a160500005431600010034000004120600017ce3000016c2040001e82040002bb2040001093050002fa6150003a836000002fb5400002eb5200002db6500002cb6500011fa160000dab6000026436000017cf4200007d20400012a216000177a130002ae3600002c32060003f8b600000b020400012520600031e226000183a05000119a510002bf2050000b0230000023b210002cb23200001eb0600023d36000003e31700016421400023c3300001f322100039c20400012236000008db030002a03600002bf20400015f230000112215000237f5200006732000017c4050002c8a020002ab20400023710100002620200013f3400003a6204000237403000188b4100028863500038824000010720500031161400023e2140000582210000d73600000d62100002bf2060001d56340001ba2020002c23030000afb6300036a26000008a3200000aa243000038b130000e72040002e53210000caa4000001a3260002a33600001d925300023e2170002af3400001c230400001531700037d205000049b060000ca21000023b6040000a2b230000013700002912520000a0b2100017cf320000633320000613120001b82050001e62050001f734300007b3300001c924100036020400014322400017ce0200028a60300017c4020002c763000017e240000237e420000933600000cd20700014721200001c23000003931200018d23000000f2200001b1b60000033313000237f0200022120400022820700002b3120001b963100022435000013f23200021d21400017c1040000323010001b163500018f2320000db2320001e82060000296040002fb20400003722100002f72300027d2060000736160000a630100021d2160001372320001f9205000136a010000d730500032326000011f2130001fe36000011fa1400012ba6000033b2240002582210000a523100026720500017ce500000133430002576340000512210002e622500031833200015932100031e2250000b3a030002c92260000c020500019463000011f61300005961500024d23000008137000026720400004a2040001642170000823400003dc2030000c2221000237e140001946310001e524300007361300018423000024663100019c2430003e520300005d2410001c632100000521700005a36000005d2400002332070001913600002346040002c86030001b722100037d204000059b6300029730400017f2250000fc31200026720600009d230000084243000234a030003272040001752060001813070001342200001fa2060000b421600018363500030923000016f3040001783040000653070000bf60400012b7510000d734000004f2120001f530500007720700011c3010000f721400005961600004b362000183232000035321000115213000049b210000472410000c72320001e43040003cc20600018560400009022000019c325000046b6300031737000024e20400011900000003b231000348a2100016d23100021b225000038b62000005216000032231000031243000288614000049b0100016924200002cb230001922060000532100002bb213000029b620001586310003df3060001e5220000016360000024231000072230000081330000119a610001833140002d7214000119714000120221000311b030000b720400001eb2300007f20300017cf0200015624100020a624000059a1600017532500033c20400009823200008f2120001837140002042050002066140003782060000cab6100037c2050002d93120000ca61000007321500007022500002d71500032f2040000cd20400004961300002e604000014370000288a610001d72040001472420001273260002fc20400027c3600000f236200010871000023b6030003cc207000234a120000e4a610000b3a2500009436000000b32700014531300010c21300034b20700001d21000037820400011b33000026ea030000cd20600012b6240002832040001ea20600017ce4300007720500035036000015c3430001a17230000702430003d12260000b3a060001e522700000f2100000f72170003a12040001202060002f72600003e520500009f21400006630300007f20400002a260000029a1600004cb020000a622100012e33200021d21700007d20500017cf5200016423200004663000026ea6200017c10100012a2140002272040001d56310000ca0000002c42270003042040001b320500002da15000237e400001cc20500003a2260001b3204000271630000303330000346202000029a13000246a03000028210000196a04000308370000023604000346243000112214000213207000196a030000b30000003b9203000348b540003df37000028422400016f22300004b3020001f92070002bc330000103221000257a210001bd2060002132050000be3300000772060001a037000009233000035d32000022c20700029d2040001b96350001b4226000047230000234a6200017ce4200009721000006c20300027b2040003fd3040001b1634000196a050001df3240000aa2410000912130003b62600003433400000a27100001482040002ab207000073a16000004302000007221000237f0300012735200038920400006a2430001553500000f92130001da3500001966120000f83320001196140000672210001622020000c220300029320200031fa1300022f3300001972260001da340000059a150003d7b6000024031200002d61200008036000002d7130002d2304000228205000136a030000fd325000023b600000fc3240000e124100012520500018d225000183a520000c72160000cd2050002d733000007c32100009f21700023f26000017ce140000052320000112120000813600002282040000d72420000c22040000730000000d22210003df30500013721400030f3020001d620500027f3300001072040001962040001836320001342300001f12120000a071000014e2400001433070000577130002c320400002d21300029d20600013721600002da140000962210003a626000017c1000001543040002666300002c13040000072050003533400001b320700005972000011e3120002886300000522100000fc3300003a56300002582040000af63200002d6130003df3400000570000002e6304000029a1500016220700002621200007c2270000f72320000982160000d826000039d2070002292250000a263100015c20500001f23200001222400017c4030003a830400001d2310003083400000b42140001dc3600003de36000003f2210001de20700004900000008d30300016d33000021b2240000a624100010e35000008730400001331200003430100008820300037023200033c60400018362400007222100010435000008d70300009922100002360500001a32100014b20600007361500036524100004722100017ce530002d163000014131300002f00000002e00000002d00000002c00000004b3120001b63120000cab4100013f3120000297030001752050000c02060000290000001872130001cf30700001b2320000f83510001b42270001a1a1400014520600007022700023a36000014420600008824300009b34300002d616000003240000141205000185b600000ca7130000230000000693140000802430002a22120000c533200004d34200001e00000010c226000154312000130a040000736360001f92250002002240001de2130000223620003ce2020002cc20200009532100013063500032aa0100030c340000093321000168b6000022433000019a22100019531300001436000026930400010934000002d71600002d2160002ca3500003b3305000237e020001d8204000408240000038751000376207
  | 7 => 0x3c60600000050000000623100002bb40000006a5000000c71400003ff0600000e100000008321000027102000015230000001a60000027103000000104000011605000037b2300001b70600000b32100001462400003320600003fa05000001760000043603000029b6500002d704000042220000028b06000017760000005635000004636000036b7200000b72100001b614000024103000010b30000029100000009713000024104000042b7000000361500003ca05000021704000002624000015a5000001b606000043a60000023e0200002db2000002da70000013613000012a7000000460700002020300002fb50000026221000034b7200000c301000023f03000033b23000001635000043604000026b65000032b73000004706000009a61000030b23000026621000012631000009221000031703000007b60000025b65000001231000006a3000000061300001161400000ba40000004603000038a0500000c72400002e706000002321000023502000009101000019b50000034b4000003ab20000006730000017a6000000660400002350600002310300000272100002310100000e60500001063100002eb7300000810000002db72000023e5000000f614000001100000001304000029b4000000e62400001220300000970400000d621000011a6000000960600000970500002e70500000170400002c221000003a21000019b60000042a4000000971500001fa20000016604000002b2000000a605000021321000023b5400000d604000026a30000001721000017b21000007b2100002bb7300001b705000037b40000032b3000002ca6000000bb7000000c63500003320300002ba7100003c604000035603000005a0600000b63200003d10000003710000003a72000003d30400002db7000003ff05000002100000015b40000023f41000034a7000002a603000038a0300002ab7300002ca70000017321000000101000030603000000106000006a5100003d704000003705000023e61000037b3000000a63500000460600000632100000920500002eb70000009614000029b70000028b72000033a0500000863500000763100001f102000006631000022b2600000c70400001f10300001e103000016a5000001e10400002fa4000001170300001d100000001a50000023f51000019a2000000bb2100001e61000003ff0200002c60400000930100002371200003a703000026b73000002a3000000c616000034a40000005634000025b72000004635000020a03000006704000003704000008303000020b2600000361400001fb5400002d72000000e60300001eb65000002623000004605000007a50000001a51000010a72000024b6100002db5000003910000001db6500003775000000ca0500003d33000002a60500003022100003ab50000003602000008b0700000da5000001c100000001631000025b2000003ea60000020326000038e04000008616000018b7000000a607000005605000000612000017b04000042a70000032b6000000f62100002450000003170500000c61400000c20700000e704000023503000025a6000001a502000015a70000027e4000000e705000042b3000000860400002340000001a50600002da60000016b6000002fa2000001a101000037730000002b3000001a103000026b5000000d703000001b6000002bb6000000c204000009206000006b30000014b3000000610000000a60400000161400000322100003276000003560400001f50000001b30300003060600000c60400000f20400002e704000027e5400001a500000019100000023e6200000ca7100003fe0500002350000002bb5000000bb4000000da70000007b70000003100000007321000023404000030a03000021b60000034b20000001a6100001ab54000038500000019b20000035624000010b50000030a0600002aa7000003320500000522100003fe0200001a10000001ae60000022b73000015630000033100000038e0300002d32000003c205000026a2100002350400003fe06000020705000007a72000018605000019b65000039b70000023f6300000562100002d60300000bb60000023e5200000861300000c100000014a6000001960300001af43000031615000023f61000006721000018b76000011b60000002a70000005100000012a6000003ca0300000c70500001ae63000042a5000003c603000021b7300001af30000017b2600003e604000002a5000002f614000016b65000007604000009204000025b50000004707000018703000000105000009a0300003db05000026b3000003ca7000002c100000032b70000016a60000020b73000043a50000015b65000034b30000004a21000023e5400001af5300002350100003810100003a32000000d10000000c206000016a3000001db7200001da20000020a7100001cb60000010630000001b2000001310300001210000001310400000870600003aa6000001270500002c621000016b7100002110000001cb4000000f100000014a10000006b60000014b16000042a6000003fa0400003db60000015b7200001c36000002172100000010000001cb73000043a20000023e60000019703000023f60000037350000002a6000001ca71000023e12000020a21000002b10000033a04000026230000014316000026630000032360000005606000024000000034a6000001af60000004204000034a3000003ab70000032b40000008b21000023f4200001870500001772100002022100000c715000042b40000009a0700000ca03000004604000031b6000001a50100001bb23000001360000011b26000015a40000021705000009605000030203000029624000017100000030a0700002062100001ca6100003733000001ca5000002340500002da5000003820400003020600003110000001ab60000010b7000000f60400000da6000001ae02000043a70000031b70000010b6500000172600001fa30000001b7000000fb26000016b7000000a70500000eb7600000772100001ae6200001922000000db65000012704000019b7200002fb40000023f12000030a05000012a03000009a2100002970300002340200001a404000029723000029b6000000470400002310400000c70600003c605000017b73000016b73000016a3100000db60000001a7200003f10000003510000001426000003062100002310000001a504000011360000039b60000015b73000015a3200001af6100000910000000fa2100000cb0100001ae52000042a30000035a50000029a5200001af63000038f0500002260500000bb6500001bb0300000a60600001db6000000960400003e605000037b6000002910200002260300001072400000f221000017b6000000ab17000014b72000007704000003b6000000f603000008707000009b76000022a70000021b3000001ae5400001cb2100001a503000008b17000007b62000011100000035a60000019a5000002ba70000006b76000005705000005707000021b70000033204000020605000020b5100003a60400000d603000006330000030607000014a7000002ca50000013b6100002000000001f00000003fe0400001e000000029724000033604000007a30000001b10000017a61000039a7100000410000000a100000018b60000000102000012b73000000103000023f50000005b76000030207000006b21000004b7100002fb7000001f104000009a7100000570400001e10500000520600001ae3200000f606000003b62000002b6500001cb5100003360500001010000003db70000022635000002b5000001c760000001a3000001c00000004010300002260600003fa02000008606000010b73000042620000043b60000001b2600001af4200001b70400001b100000007100000009b71000023b60000035a7000003020500000eb02000038f0200003aa50000001b3000003ea03000000b5400000971400000da21000014b1000001a400000021631000020204000029b5000001a40500003c20300003f503000001326000018704000005607000002a6200002063500003f50600000e60600003820300002660400001e61400003f10400003ea70000038a0200003f105000001b7100000c60600001d62400002e703000043b70000020606000030a2100000870400002d604000010b60000022100000038e02000001b0400001623000001a000000010a3000003e603000009a0500000fa7000000cb7300001af3200002e100000042b50000026a5000001032100000bb7300001a40200000860700000c60300003d30500001b61300000560400000ba7100000c60700001c635000003604000010b2000001a104000003a60000037b5000001170500000e60200000ab23000009b01000012604000004705000001b50000014a20000008b23000007b73000038e0600002fa70000006b23000006a31000016a7000001700000000fa04000016000000017b3000001260500002fa60000015a30000030a0400001736000000a60300000c71600002bb30000032b5000001500000000830700001ca60000008b0300001b636000042a2000001c32100000ca0700000862700001cb3000003db7600002fb30000003b7000002610000002aa6000001760400003aa20000038f06000038a06000026a60000018a6000001c72100003a603000021a30000038604000023e03000005b23000034b60000004b23000007b5000001e10100000ca04000003b71000043b5000001af02000005a2100002060300003cb26000002b72000013500000026a7000000c20500000a70600003bb6500001af50000002a71000031704000019620000004621000006a60000003a70000009621000001b73000001a31000018615000003603000011b70000037740000009a06000013000000002b21000000b6100000360500001763100000c62100001663200002b10000002c60300003ab6000003aa7000003850200001af5100001200000002d703000014b7000003850100001563400001623100001310500003810300003060500001100000003810400001260300000f605000002b60000020a04000015232000038100000014b20000001a7000002060400002ca2100002bb70000020a7000002fa30000023e4000001ae43000014a40000014a3000003ff0300000d70400001000000003860300003ab65000016100000033a0700001462500003db0400000f000000039b6500001af5200000460200000570300002220300003c100000001604000002b7000001a10600001ae4000000d00000001af1000000870500003360600002fa5000000ca06000038b6500003360300002fb6000004370300002625000001072100000bb30000034a20000042b2000002665000002da2000000bb5000001361400003d70500003970300002a100000022604000030204000014660000009203000009a0400000370300003a704000032100000037b7600002a604000011704000033a06000030604000038f5400000960300001ae5000001ae4200001510000001cb7000001263500000bb4100000c000000023a61000034a50000039b50000011615000005603000015b61000038e14000037b7000000b000000035b65000013650000020100000030100000015a60000043b2000001fb60000038f03000038e0500003e10000000b100000034b70000017b70000038f0400000c10100001063200000a00000003fa06000038f6400001af40000033b7600000f703000032b2600000f61500000900000000c613000030b7600003d730000026a3200000e62500001ae6400000800000000700000001176000000d624000009607000042b6000001770500000600000001cb50000007b30000024b50000015a5100003fa0300000870300000d22100002fb6500001ae30000001b2100000c60500003fe03000023f0200004071000003db3000000ca2100002db6500000422100001c625000009707000009207000006b70000005b5100001730400000f705000013101000021b2100001310600000500000002db60000004000000033607000019624000014b60000002b4100000c636000011a61000001321000023f4000000300000001861400001770400000b634000010b2100002cb6500000200000001023000003e203000038a04000037340000002a40000014b4000000c221000022a0300002fb20000006b50000010714000002b4000000c203000017635000034b50000041710000016630000033207000016631000039704000004a0400000100000003850300000a63600001b61600001b60400000872100003f50000002bb65000009615000026b7200004370400001563200000362100000000000001bb7000000863600001b703000007635000015b6000003ff04000018100000033a03000006635000010b40000014a50000008603000014b50
  | 8 => 0x501000000506000000102000000103000000b54000000f43000000e63000000f53000000400000000502000000e03000000b60000000e61000000404000000f01000000504000000f62000000e51000000e40000000f63000000500000000e54000000503000000f03000000e31000000f41000000e02000000405000000000000000f31000000401000000104000000603000000f52000000e43000000f51000000100000000106000000402000000e41000000e64000000602000000403000000e60000000e53000000f32000000f21000000505000000105000000f42000000e50000000e32000000f50000000406000000f02000000f54000000e21000000f65000000f60000000e65000000e42000000e62000000f61000000f64000000f40000000e01000000e52000000101
  | _ => 0
def Z_I (s : ℕ) := bar 103 (Sgen 103 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 9 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 9 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 75 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 75 0 = true := h_4_0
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
theorem h_5_450 : span (Z_I 5) 47 450 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 497 0 = true := (@span_join (Z_I 5) 450 0 47 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450)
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
theorem h_6_1350 : span (Z_I 6) 144 1350 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1494 0 = true := (@span_join (Z_I 6) 1350 0 144 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350)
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
theorem h_8_0 : span (Z_I 8) 68 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 68 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792615507306605433415140376576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 103 9 (fun x : Fin 7 → Bool => (340266789792615507306605433415140376576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (31 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792615507306605433415140376576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [12, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [13, 15]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792615507306605433415140376576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107524__k10

theorem PEqualNP.Outside.V_meta_107524__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792615507306605433415140376576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792615507306605433415140376576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107524__k10.upper, PEqualNP.Outside.V_meta_107524__k10.lower⟩
