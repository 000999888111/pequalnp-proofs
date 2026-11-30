import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78378__k10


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

def rows_I : List ℕ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 40, 40, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 33, 7, 13, 21, 33, 35, 37, 41, 49, 7, 14, 22, 26, 35, 38, 7, 15, 23, 27, 33, 35, 39, 43, 51, 7, 13, 14, 21, 22, 37, 38, 7, 13, 15, 21, 23, 29, 33, 37, 39, 45, 53, 7, 14, 15, 22, 23, 30, 38, 39, 46, 54, 13, 14, 26, 41, 13, 15, 27, 29, 33, 41, 43, 45, 57, 14, 15, 26, 27, 30, 43, 46, 58, 7, 13, 14, 15, 26, 27, 31, 35, 41, 43, 47, 59, 13, 14, 15, 29, 30, 45, 46, 21, 22, 26, 49, 21, 23, 27, 29, 33, 49, 51, 53, 57, 22, 23, 26, 27, 30, 51, 54, 58, 7, 21, 22, 23, 26, 27, 31, 35, 49, 51, 55, 59, 21, 22, 23, 29, 30, 53, 54, 26, 27, 29, 30, 57, 58, 13, 21, 26, 27, 29, 31, 41, 49, 57, 59, 61, 13, 14, 21, 22, 26, 29, 30, 31, 61, 62, 33, 35, 37, 38, 41, 49, 33, 35, 38, 39, 43, 46, 51, 54, 58, 33, 37, 38, 39, 45, 46, 53, 54, 33, 41, 43, 45, 46, 57, 58, 14, 26, 35, 38, 41, 43, 46, 47, 58, 59, 62, 13, 14, 37, 38, 41, 45, 46, 47, 61, 62, 33, 49, 51, 53, 54, 57, 58, 22, 26, 35, 38, 49, 51, 54, 55, 58, 59, 62, 21, 22, 37, 38, 49, 53, 54, 55, 61, 62, 26, 41, 49, 57, 58, 59, 61, 62, 29, 30, 45, 46, 53, 54, 57, 58, 61, 62, 63]
def xs_I : List ℕ := [0x2aab736aad17b6aad17ad96f7697fdacb7facabff2b7facabff24afff57ff47fe000000000000000000000000001ffc001ffe01ff001ffe01ff0003ff80ff81fe, 0x35558d95fbea595fbea567f8ab6916575bbf7fc8cd5bbf7fc8cdff915abeffc440000000ffe0000ffe0003fe0000000001ffffe00001ffffe000ffc0000fffe00, 0x39fe07df324c7df324c7f2b0cfbe1999fd13d4d167fd13d4d167fffbffe479c9dffc03ff00003ff00003fc0007fe0000fe00000000fe00000000fffffff000000, 0x3e7fde01c0b07e7fcff184c10fcfbefe621c272189ffdfbffdfe932260c8a2909ffffc0000003ffffffc000007ffffff0000000000ffffffffff0000000000000, 0x3f9fefe7fcff601c0b0607020ff3df7fffdfbffdfe621c2721891c438310c3211fffffffffffc0000000000007ffffffffffffffff00000000000000000000000, 0x3fe7f7f9ff3fff9ff3fffffffc03e06183e0383e1183e0383e11e07c0c1f0c3e3ffffffffffffffffffffffff8000000000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x3
  | 3 => 0x1c
  | 4 => 0x8e
  | 5 => 0x7d8
  | 6 => 0x12de
  | 7 => 0x7c1
  | 8 => 0x31
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xd9b395e56f2ceeb039d25596
  | 3 => 0xf6c35219dacf31f8d2275dcdd05c4e3fce020936c4e5978ec231a6d1c15e5f0fc1078b87bf1feb86b347f90ea3987a919cccc4b390adbf5d8cc3c24d85c69c837872a0536ffba1696f2ceeb05e078e4e50010aee4a851fd53d9f7af32be50649235db1391f951a061b169a2802c47608
  | 4 => 0xfe10a8aafde65abffb61fbc9fb0ee361fa309a03f5493759f5273300f4ec3c4ef3a82e7af3447189eb79e8ace9cd3d36e8ceaadfe81398fce796422ce5fd8762e4338a55e3989241e0dc9e64de1ca728dae870e4dab7d56cd8157319d678cc3ad5c3e432d44a1af7d2f61086d2275dcdd1a54625d1370246cfd993a2cd3c398fcd38edd9c8caceacc885072fc6d70b30c6aa7788c561b9cfc101fd6bbb97fce9bb362938b9b05ce8b73bde2bb5f823cfb32ca159aeae217baa7ac06ba9ca1dd9a6c3ca4aa42ab9e3a3b34d3aa2290dffa099ea109fb0324b9f48689c9d350d099c7e2a6497a055e296d116a195b8b5e1922c3e398c56da9e8a5ad971831ac6f4828f89237fb8abd07e47121f7e3a7c207e1109457ddf48707ccf729b78b3d3a2773c50bf770355aa758f21986e66b9506d1db746660e591a65bee5256534e7116495088c62ad688b5b9a5ffc5a4c96cb5545b54e54f5e667549f12df545c7baa508209444d8b09864cb058dd4c1aaf864bdcfeaa4b92020e48c5c6d44884a5e1442cfd6043cbc6e53dc9a11a3c2d1ad73b4808cb3b2949dc3733d8fc336b41c93356bd6132ccbf4d30fc78582f67878d2efca4fb2ea2b3d22c9271d62ade06ee27e006b0252c15f32401faa922c9a9cb221a5aa821e3937b2135a04820d42955205b49a51fd14b911e69b2ad1bf14e2f195e23db173eece216426830152b3453115f0b7c0c0a27ab0b2442b30ad719a70a2e18ac0961009d0897f682086e65dd084e27d60692e9b30617ecae03778ff102c4760801708f73
  | 5 => 0xffea9512ffdc64b7ffd7af67ffb79a31ffb0c6aeff55357eff53fc57fee57a00fedbdb30feccab38feb1ea87fea2a76afe7ac125fe63bd53fe2a2056fe1d8288fdfe0847fdf82921fdf04b44fdce8181fdc53ad7fdb12dc6fdab3ed0fd711af6fd63af31fd356dc1fd208e4efd07574ffce00d5bfcc5f38efcc56a68fc73a3d7fc170731fc0b17a5fbe927c3fbcd760ffba8683ffba84f91fba76343fb4db953fb19f6a0fb0120a3faded8e9fac914b5fa8e90ebfa7fe8d4fa6eda48fa61df8bfa5efabbfa316b10f9faf858f9d40e47f9c65a89f9b3b545f9740c20f943b749f935ec78f9188c5cf902f8cef8c213b5f8afe1bef89d246ff89b8879f88bde87f82c8fdff813091bf8097b5ff7fd5b6ff7c33f7ef7b562cdf790bc0ef78731c1f76e6bc2f7497f4ff72131baf716f2a1f6c052f9f6ba9b04f6b86799f6a388bef69f8060f65e83f7f638d8c2f5fcef8bf5e14aaff5de2df6f5d58b13f5ab17b6f5a07c19f58b0bd3f581a966f56bc011f547ee81f5373a35f5284dcaf519a927f4f3a057f4f01eb9f4edfc71f4a5857af448b1e6f4242052f40d21aff3bf6205f3bbfa6df3b50a47f393a8edf3367f23f2e643aaf290dc60f286ffa8f2767fcdf26fd310f1def719f1b5d500f18acf22f17686b9f1554e42f14d2204f130efb0f12b261ff1230573f11b05fdf1132444f10ff161f08c0267f0863d8df0621170f053f4d4f0112f68f00caaaeefd9a8bbefca2689ef901102ef4cbda7ef0ca327ef0c01e5ef03ca7deee8b22ceee19da9ee3729a7ee128ed5edfe959fedb5ef78ed8a275bed88b6d9ed78f780ed3ba6feed081a5eecc6293bec9a845cec652536ec458170ec1f969aec1455eeec12e7a9ebfd833eebec6fd9ebe57c6ceb86a132eb6ef3f2eb66b249eb237fb5eb2074feeb11af06eaefb2d2eaee34e0eadf0c6dead66e34ead37f22ead2ce2aeab763edeaafa57aea4ef3fdea3996c8ea2dea1aea133c5ae9ef757ae9e2bb61e9763b41e959bd37e941f4c8e9225808e910385fe905eb74e8e3e04fe8dd3ca1e876b4fbe86fe9aee8575f62e8512d40e80f0d40e7e461e5e75e2de7e73192fae6e1f456e6cf96d3e6cabac4e6c8e3e0e6a550b3e69bab26e680ab6de639186ae61906b2e6128fe3e5fabb2be5f241b3e5dafe31e5cb7bfee5bcebf9e5ac0b86e5abede8e59d93aee5725eaee526f164e518a158e4efb7f6e4b272c0e4a7ec89e4a3924de4338a55e406db10e3de70c4e3b75b0fe370970fe36559c0e2ea6ff1e2b533b7e2b31aede244810ee22fd1e0e1b9b338e1a55de2e18b4758e1380a52e0f17a1de0ed71e4e0baab94e074e5eae06ce66ce0617449e060251ae03bc914e00314b3e0029830dfc0e4ebdfbffcc0dfbb86f6df54ed3cdf298961df1ae4bcdf0de47ddefcb70edec69137deb60dfade77f2a6de1f8b18de1e382cddf5f1a1ddf2407edd1dd04fdd0dd5a8dce933fcdc74565adc612e16dc0f07fedbfce38edbed2adfdbd940f1dbc32731dbb76e22dbaecb0edb83abb8db82132bdb6b4becdb4e7864db289881dafbe32bdaf6f8cbdaedb5a3dabc23e3da9d6ecfda800797da5e0358da213282da16bce2da112050da04770bd9b6696bd9ad5bffd9966426d9964baed991526ad98879e9d9749540d9622373d94dd84fd94b25ffd92ea713d90ef24bd9027f71d8f91bbdd8f64e08d8e65e7cd8c785e6d8c0e62fd8935614d88c2d59d868fd40d85ff0b0d841cc28d83531e5d7e23381d7c0afcdd73f8f95d72cc800d7203fb9d6efabc4d6dcec5cd6c38057d6941597d68701f5d66a3efbd5f49770d5ef58f9d5cfce73d5add275d5aaedbcd536765cd53408d1d502b639d4d0c6cfd4879203d451e44fd44470fad413fb46d410d7ffd3e8d888d3cca022d3c89671d3a71317d394fb90d391221cd3818c50d35770cfd32007b7d313a8c7d30e29f3d2d9e039d2a7ef03d273baf4d20d407dd1b228d4d19c6b5dd18125bbd161286dd12d2679d127bc34d1093d9cd0fa68d5d0f91d1ed0d758ffd0d72a59d0a768e9d08780bcd0798683d057db28d024703ad022fc56d0196cf0cfcd265ccfc214dccfa316f1cf7c56d0cf723c28cf4ffcb8cf21771ccef8c3dacef58aa4ceb5402cce95550cce670210ce26f0d6cdd33019cd981602cd2f34d1cd014636ccfcf2bfccefeea7cc597980cc580d99cc3e4f15cc21072fcc15abbfcc0b4796cc0021a0cbf95f6ecbe201b4cbb861f2cb9084fbcb6177fbcb03d3b4cafc050acab8668acab7e2d5cab6766eca842d25ca6c77ccca6135f5ca25bd0bca1fa35fca13317cc9fdae23c9f50ccdc9ba5f89c96c72f5c95ee6afc9468406c9183384c90a2401c908c837c8e93ac5c8e5d3d1c8dcfa4ec8db17f6c8be9380c89398e8c873312bc850579cc844da6ac823178ec7c5daa7c7b2bed0c7b0b63bc7685ef4c74610ddc72be2ddc702c91cc6fa90b2c6fa35b9c6e18518c6c99384c6b770d7c6b333a8c6af989ac6abd8b0c6a062e3c694e25ec6813c56c66446a0c63b4b60c601c740c5bb342bc57c7fb4c56e3c3ec556423cc549ba23c53fab11c530f7fcc51ffac8c4fd654ec4f1b4f5c4b08e57c499b4b4c471de05c45af7efc45575dac442cdbcc41f2028c417690fc413acbbc40588fdc3f8bdc5c3e0bcf3c3cfe222c398c0b9c38c6014c37cd1ddc3755846c352f74ec3418a43c311bb7ec2c150dbc29188c3c263ea4dc2253bb9c1c3a01fc1aa63bbc19972fbc199645cc17bec92c16be7fdc13d6520c0db7c21c0db48cbc0ccddd5c0c9294ec09db869c09c0d1ac091f749c042c388c033d6c6c02c7366c00436c6bfda825fbfd80c91bfd3bbcdbfa0609fbf995546bf916c39bf5e7b84bf5b2595bf3faad5bf06a333bec55fe4bec40cbfbebf950dbe9883c5be90a91cbe86155cbe708eddbe5ca643be51a617be46e5babe3814f2bd64d24ebd4b342ebd3ee22cbd3b7b63bd2d4bbcbd1965ffbd106b5abcbb63ecbc8a1812bc814a4cbc76ba02bc2fbc40bc1e9c6abc11301ebc070769bbf18a68bbe6cfbfbbc15d07bbbe16bebb5cdc4abb56d856bb405f3dbb29f627bb25dbf8bb0c2deebaf796feba840ab3ba5ad034ba4e1ec9ba27608cba1fbcb1ba038fe6b9fabb6bb9e5c04bb9e08ca7b9de9392b9d7eaa9b9929aefb981eeb3b95f4b65b955819cb94412c7b9357372b91fff33b901cb0eb8d8bc04b8c24fdeb8bed128b8b003c3b897fb06b87d0693b84d8eeeb833a70eb81f59bdb806ab67b7a272f4b79981fcb770ba63b73bde2bb73aee77b70f83e8b6eaca21b6e1dbbfb6d9a588b6d97967b6a369d0b6786395b66504e3b661311eb65865b2b63bf96cb618ed5bb60e61b6b5fb6252b5e92e8cb58044a2b50b0b7eb4f5e852b4d23817b4784914b466ae47b449f9d4b4148a74b408d1d7b3f87a16b3dadfa7b3afa205b36c2ed4b302f0b5b2f6de4fb2e8c423b2c0c326b2a61698b23ad450b20744b3b2013a00b1ed44ccb1dd4d90b1d34f67b1b2aec1b1999160b151e7c4b14366f7b12ed32fb116592bb0d1b987b0bfe302b0a81036b08e681eb026bc94b026a5c5b02050e0afb504b5af9a87f5af462fc0af42177daf151ea3aeeb5496aee481b0ae3d2f98adfd3b8dadc180b7adb1c459ad978c11ad1df180ad1bcc03ad119695acbbef06ac673325ac66aab8ac662a57ac4b1821ac0e1dacabf1a216abf0fe46abe9af92abc6e974abc0139eaba71de3ab8e0ccbab1c1fd6ab08e115aa9d359baa878b88aa82b460aa57c4b6aa3de745aa3bd04caa0a3b00aa09aacba9ff77c4a9e875d2a9d4029ca9aac075a98350e5a95fd6c8a93c3acea912c888a902e8a7a8e63b72a8e4a104a8668e3fa862a8c3a797fe67a78ee64ea76d351aa72ac0dba70456bfa6cb8d24a6ae3969a67dae19a65aaa3ea656d32fa64f59b8a63fcec7a6183e3ea6167dc9a5cefbf0a59b04dca541b271a52c80faa511ec21a50f907ba48a71eaa4890776a4673272a459d7afa443413aa41ce112a3e5f655a3d1797ea38db678a387b198a352ee82a3419ff7a2f8c4c4a2e953b0a2cbbeada2b03943a28f626fa25639e2a22c3d18a20652e6a1eef7bea1edad0ea1d969c0a1bff6fba1746a42a1658582a160d60da14ca7daa1383991a120cc67a11d6c78a105870fa0fe524ea0e27b09a04ce48ea0351401a0021c8a9fe779b69fd62ed99fca25f59fb0324b9fab2ee69f8e9bd69f6ff9889f60f2299f503e979f48689c9f39293c9f307c7b9f1d37189f0d85119ef5580f9ece60929ebb43579ea73bc29e9be7179e8ea88d9e63754d9e5f11879e30c1f09e2b04029e0fd3109e0f530a9df915b99deb48319de218279dc9cd879db292579da01b8d9d831a289d1458389d105da89cf3885b9ccb941a9ca288fe9c95ade19c71c9ba9c5dee8c9c5691439c4cdf279c17287c9bdb79129bc348719bbaf7529bb0e61b9b9d915b9b548b429b1986e29ada18ea9aa69c8a9aa51eed9a9820a49a7f18b19a5b5a649a1df5d299ef8c2199ea54b599e9d02599d984f599a1da43996d1e00995f13a0993db92899017a9798e5aa3898d6b45e985d5887984e49159847f9859847f34c983581369834b51e97fdb09697f9475897f4b80a97eab08697e731fe97b68ea4975ee62b9747c3ea973aa8bb96ce101196ba9014966c8eaa96636f2b9651bade9638b2a195d84a0f95c9d9c695b1c34b9574b7f795479279950bd16794fb834994f981c794d4d2d194d1ed9b94b7852c949aa158946ca5869424de699415407593e96c9793d615a293af63b393acf81a93abcbc693a0aa90930cc0ac92c6757392a35bbb9263368a92405c4f923390cd922c3e399217ac87920e6a7392086ea191f446f091bf2ea791b640e791a5110c9165d30a91451bd3913c9ece913bfbb99137645a912724449126a810911d6cf39113d8f890b7325c90ad617c90a8b7ce9094f67890880036904bb026903d7a7d9006581f8fda46cb8fa5499b8f95f9cb8f5aed9f8ea9dee58e7b0d898e78e5298e6b635c8e23083a8dc2d9b38d95c1878d880a5b8d47eaa98d28fc768d14aeb98d0057a68cd7e3908c7bc92b8c3b691b8c1a3d0b8c0d1c9e8bf2585f8be85bf98bda6f998b6f81198b6ad1898b6675ac8b558af78b3550e08b313c498b1579728af48d448ae4686c8a9a7f488a82a9e58a7cf9458a53c91a8a45203e8a1a7a6489fcec5589f56ba889d8077489a8e7bc8943fac98923eaa789160a1e88f8c99288d2d57388ca07cb88c9b85288c525e188a338c6889ed769889474e788931f8888845cee8870905488198f628815b9b58807d0cd879cc4a887939177872e6a1d8720f21a871a20608711dd7b870a699886fd6e1386ed996e86d0daa386c2f8c986a3c03486907878867c0e55866ff9ea85b7855285ae6a6e859a2152856b2f2b8545dea084d7b6a384d2b9f284cdca16849d8aed84899881843c9b50842082f0841b000d83f4e2ca83ed450783696035835e3e9f835009aa834e418b8347a8c7833b959682f348f782e854a882cbbaae82980caa828e692e82709794824831a28221228981da890881c6e3ea81aa460c819833fb816608e381185616811315a88106ddd780dd7a9c80d6889e80c733ec80c6c771806c9463806623fd80440118803058468025318a800b27677f8d4eb17f45d8427efe778b7eec734e7eebbd4c7ed203207e9095f37e8e380a7e84fcb17e78e3147e72d7627e6d0ead7e2e1d3c7e1c7ea67de71e6b7de411007dda41037db493757d9599aa7d91184d7d8a537b7d7efce07d501f887d417c9d7d07cb9a7cc94c587cb472387c9516cc7c7d0adc7c67e3397c24b80a7c1a81827c14d8297c0c3f207bffc1f67bde930d7bd6ebdc7bd02c8a7bb9ab287b8f76527b8f6fe17b8912967b6f66f37b4f63537b37ce8f7b127a1b7b0a90667ac2b4aa7aac1db87aab9f9f7aa414ff7a06493f79a8db16796f32607960f926795d8462795ac6937956f746792f337f78afbaff78ac647478a43946788c36cf787dfddb78483c467838ba177836915f781a6f3277f465b577edb94a77c2975377b1677877864c27776345a3774a760b7745d74876f62cc176cbe87976bc0b25769d952e768b30c8768577637667d9b37658313e7658069276579669762742337618c02e76165d6475f08d5f75e678ff75d5ad1875bbffa5758472a67558e4f67525acfb74e41e6a74ca1af874be655374a4c51d748763f5745f553e7456b96c74516ee4740c6fa874031c4173c3ee2773ad2d8073a6528c736b42da7326daf973103d1f72fc4f4072e81e5b728838d1721905107218aa07720e8cf671f607e171e2160371a463ff713cf384713a3b8f71315a6f71145a9c70f2c11370ed96dd70beaa0570aba7817093a8b570749d12705a295270496ab97045297970333fd5700914556ff4ae486ff213486fe45de06fcd99b16fcabd586fbfdf086fba8d5d6fb9c3c46f8a23116f63e5226f482ca96f45c37c6f3790d26f2fa9f86f1fe44f6ef802db6eaf1a086e625aab6e3c6f1e6e22be8e6dcbeb066db4c94d6d6e07156d612ef16d3564ad6d32e5656d0b9fc76c6b97e96c64bbec6c0de3406bff80ff6bdfcb776bd0a5376bc854a46ba98fe66b92659f6b8c51736b6c43676b68d4fa6b449a2b6b0c110b6adb96fe6aca243e6a82af016a74e3c06a527e416a3f83636a33395969f7b20769ac5946697cf853697cb801694db968694bd288693fcf2b69385488692dfba76924dafe691f50d6691989b9691821456912034a68d0d42a68b0ec9f687c4c36685a31e06820528267dc192e67d6cdaa67145e45670d893a670053d366f2ed2166c19f9f66b06fc46672d78c6633fa1d662b71c565f5911165bee52565b3f4d1658723b5656d06cb655d8130655903e0654d0b266534e711650c4f32650c495664f0fd0264c855da64c2b1f464b8e2e864767b416443b424640de678640939916407419f63f61c1163f25acd63f08aff63d2bfe463c0e9e163bd838063a4916863866c416374ee046344c7d06330051862d199ed62cfaa6b62b55a3462746fd16245063362153df062120e196158e677613ed422612eec7e60f4410b60d3c0e760c8340e60c73eb360bb0fb760892daf6059da2b60083e6b5fdd86955faa4b6e5f7b88cc5f3cdfd05f315cef5ee8f08d5ed7c7985ec7381a5ebe10685ebda5b45eaf0d865e8a54475e6aea335e4740625e2b45e85e0952835e01a6bd5dbeb47b5d8efb725d75124a5d68e2f45d15e9085d12c38f5d04455e5cfcdfad5cd5a0f25ca859345c73757d5c5f14745c5b926c5c4bf09e5c2475815c1cd2035c0409c35bda1ff05bccc0a25b9350c05b6be53b5b49f8ee5b4565675b44398b5b24c3265ac2bf9c5abcb1ac5ab0c1385aa66adb5a9ddd175a5592035a52f9b85a2656265a11acc65a0e86c759bff99159a267fa5979a1ae593137f35923c83758e1f6d45875c83c58679199586156e7584aee2a5843a67b583f5f70582460fd581ae362581a5cd5581828bf580d4eb7580ce67b580a6a1c57d3085f57c849f057aa7fef57a3572b576913445713c08856ff59cc56fd752856f1df5e56ed897456eb8417563ee0ab5634584755db2f7f558e23fb556a5ca8556a31bf556835e85541a04255402e11552a751954ec127654abfefc548daf46547984d9542244e1541b51325402b61a53faa25953f9a2df53e8891f53e357ed53c7eed153a676f45383cad2531ef07e52f4e7e552e9811e52bff22d52b6e7fd525c2d6b520d412851fae1c051f7c13251c3db4851c248be51b3181951aa50db518072bf517efe2f5166a7be514f50be50fd39cd50ef4f9050ab082950a1ab8d5081f6485071d778503f84d15038506e5027160450185da14fd5cda24fb032b34fa963e24f9dbfa44f65e5254f596bcf4f57b5e14f4c655b4f2f84414f22f64d4f2086204f0746b74ef3ed544eeb9f4f4ed89e8a4e9ed5d94e9367e74e790b284e3c38654e2395554e083f134df93ddc4da25b814d9476714d60227d4d36a41a4d2fa9cb4d0ec2cc4cf93a7f4cd232374cc5c2be4cb962454cab420d4c57fad94c53a0674c134d7f4bfa9f5c4be711824bb8b9f64bab33384b80bc444b74e1cc4b68394d4b5395bb4b23a83d4b20b25f4af2ffef4ad5aa1c4acacc9a4a99a3524a1b19ae49d69e60499d7fb04989f40a490e3ee549002c0a48e26b4848ddf05948dc00d748b92050489427074861fabc484e99df48395ccc483634df48346fbe4832b128479183e64788574f477adb104765c0444762bec4473b9c5046f5a5e64672518e461c15d34609f34a45eba68e45bda88a45b6a1da458de7a54577ef53453f6beb44fe3fdd44e702f144cb973f44c833ba44b7c6c844acb7d54472f77544563710441177194402486543f002b443cb0ae743c5ba0b4399839e437c58234368fd794315dc0b42f0712942e6dbc84293e5c9428d867242801ac5426382c44257c9b5423ebc73423ae48f4234cc4e4222bf9942110d58420f428f420cebdf41e88a9941e7099e41e6765c416c5e29416b5eaf414d8e864147f3e0411956e141024a1e40fabc3940cbcb9d409b42fc407ff6974050aeb74049f897403314f1402f4e8c4021f6d64009437e3fca4e463fbe5c303fab20f83f72a3c53f6e9b7b3f516b063f1808783efc846a3ef0b9ff3eef02c83eebd1193eafacd33e9856963e919f313e83f7d43e8269cc3df57da53dc4f3a23d65179d3d56f0d83d4e05573d3533833d1497c53d13eb023d1173723d07b64a3d0101123cf65fbe3cc45d2e3ca723753ca58d163c702a063c619ac23c4f9fde3c48cc633c3b3ce53c1657303c11e41c3bd3933f3bc1cd963b56274c3b2949dc3b1515493af23fe23ae1dbff3a986d0c3a5570f33a4269a43a1e0a9d3a075c7a398821cc39733b5c39555c50394e09d5393b58f9392a75c6392153dd38b5cc8d383947ce383577d737f0c7ee37eb9a1537b876ec37a403b4379ac4683799db4637886ac3377785ec37597ea93739946c36cf754736cad12036752f8c36292ab9360f0b0c35c8ff4c35bd7403354d1fc53535780e34ebb5a334eb524934eb1d6334e78bd734d3a5673492c044348de85d346013d2344398783439f4823434a3f43431716834283d72342515b7342066e2339e95893397888a336b41c9331eab6a3303316832ca133332c77d2832be963332a0b629328afc023286a01a32630ff4323b1e60320ad59f31d4793b31adb2dc3198b1793196d0de31748fb93161be8431551602314a5c713140c8453136ec55312426e431182b4f3112c78f30f9709630dbda99308ea1063059e5db301c43f5301ab8c53009fc422fde5e992fd4aa812f8d841b2f81a4832f2b30842f1ca40c2f0793d92eaf1a3e2e6d63d82e66b8b82e3dbcd02e35bcdb2e07d1df2df6be982da2cf132d86a4242d8482db2d25b5f42d239c482d2157322d09ea8a2ce1475a2cc48a0d2cacf7aa2c9271d62c78ac3c2c6d99ad2c4ba8862bd22a852bc53dce2ba593a92b8519ac2b37dd3a2b01ee382af94dde2adeeec02ad638ee2acb8ad32ab7516b2ab355b22a93e1842a82113b2a0e9ed12a03e97a29ef040e29d17a5229ba883329b1dcc329ab5bfb29a8236229a125672957a08f2926b9d1289b46e828993cb6287b363428766e6b27a7ee6a279fc168278da1962754da4e270bf0e226d6fa8926b3801c26802ee5264445f725d359ba25c808e125c2a2eb25bf3bd32592226f2577b9fa256ba674254993332536ffd22507afe324bf38e22472b66e2435ffcd2421ed7e2413b88023d9536723d5cc6c23d1a95723bd801923bc101c2384ee9e2303160222fe1cac22b379e1229bf74c22837f13225ab0fd2245e1672242e4ca21d1cfa221d1966821963f3c21891865217b8b6c2135a048211266fb210a26982100f35a20ea379820c9c14c20642f44203e30dd20349dc02032f6821fa94fb41f7eece31f0674341ef8fca11ec3e75b1e720f5a1e1001da1de07ffb1d83263e1d70cd621d317e8e1d0b0d391cd999451ccb4d521cbd9c921cb2ee9d1caa39231ca90e701c929ce21c7a4b0c1c46acfd1c22ef2a1bfd661a1bf14e2f1bb8df721ba681451b8f5f2f1b41b0a21b2f91c41b2a5dd11b2138d11b1a5d711afc60e81adfac371ad534051a6a4fc31a39ff271a2e23c81a2c08e919f2479c19901e36191be2cc190da71d1887b6db1880180b183e73f918119038180e858117e3c28a17d8c45517c5f48217c47eb717b059bd179f017c17616c6e173eece2173e8e75173d048017308dfd171437e7170dbd7416b7143e1647cdba16379c9d1627107b160d02b8160c921515fe48e215d1b94515ab1521159d12671592b4b0157297d0152fe86e15288236151f244614bb19dd14ba41bd149d9720147fb0df1452a454143ecc7a142417e313f1e0ae13c92c4913a76f5813896cd51303c77d12f6f3a6128e743712776ebd124c19c5124809bb122e685e120653c511d1329411bd150511ae504d11a8909d115f2f3a114e40d4111e928910f6eb1510e85e50107483ed1063e42710631492100a94dd0ff53ae30f95290f0f556a710f41efc30f06e9d20eee2cd60ee5a35b0ee11bdf0eca0a830e8958620e266f270de725020d7326250d6f3ba50d668e140d47066e0d4564c00d30af6d0d1b0b840d0d63e70d06005b0cf10b7b0ce5e9990cac647c0ca218120c9cb61b0c3604c80c2143ae0c1b94380bf151810bdc0d4c0bdad3ff0bc42a180bb424730b9ed55b0b9e78db0b5275980b3fe6e50b255d7d0b02d7d70aeaabe90ad3d8170ac7c3740aaf04810a7fb9e60a68c83e0a222fb80a0a316209ec06dc09e7e38c09d0543809c79e6a099c36df093dc8b2092cf15b09277ee409167b0708b6ac0d086e1cb808661c8b0818628207ed036d07ce8e9407b7a46907b6b7be0704cad50686e4cf068474a90672217a066074ba063472d606237dd90622a99006198c8005f09a2a05d2390305d0f86b05b02fc90567f82b0524b2ea050641c504e9b2b104dc6cb804a774de0485f3b704574f76042dfa8a041e53e803ba2229037404c6036239b103500973034168c902bddef6029f739d028d6d880270f9c3024310440237eeb40227508c021630a70212bacc0209bc8601f6845901e97f8c01db01dc01b8fa11019d8ba7019115a8013ff4d2013ec4ae0138e7100137e833012a66c5011a5ee7010f4c1e00f861cf00dd852100ba049000a049ab0094b441007704ae0067149a0011408a
  | 6 => 0xffebfb03ffd78c90ffc62332ffc50f9bffafb861ffa5c381ffa16eacff9faeb8ff93e451ff8983acff770d0bff55357eff510851ff50b95dff4aaa2bff434252ff24c172ff1784a7ff0f1fa4ff002a7ffed9666efeccab38febfc036feb1ea87feae8f4dfeac38b4fea9b5adfea23414fe93a599fe63bd53fe459f03fe30f95cfe2a2056fe27d912fe25606efe21c494fe1dcc8cfe09a22ffe0477fcfdfd24b8fdfc4dd5fdf82921fdf6da4bfde7a491fdcaa221fdab3ed0fdaab1e9fda0b80dfd89a330fd76c63efd68a9a2fd65d366fd56357ffd552eb0fd4e6745fd39bdddfd2a6770fd208e4efd18cc96fcf59ba8fceaeeddfcd036a6fcb69d21fcb5f60efc80a113fc787d0efc67fce7fc63991dfc485b8cfc3481ccfc31663efc3005ccfc261edbfc25ed93fc205899fc0f5275fbfb90f8fbf7dc70fbe927c3fbdb3374fbd07d21fbcaa4d0fbae9f73fba92409fb9e764efb9b6905fb7da158fb6ef700fb637e2efb633a1afb5fd9edfb56a6edfb544983fb45d3c3fb4279f1fb2e1ef5fb1bf010fb19f6a0fb147e53fad772ebfad27016fad20896facb6124fa8e90ebfa6eda48fa557c3ffa450917fa449194fa3f6516fa1e0fe0fa1b6518fa19c0a3fa0a54cbfa00bf8ef9f986b2f9eb61a7f9d2b7ebf9cfac38f9c073e9f9b3ed33f9b3b545f9745d8ff968ee85f967d5d7f966e301f9646874f9619bfbf948db6bf927ee4af915fa46f8eb09cbf8def396f8dbd1cdf8c09718f8adde8ef89cc6dbf8952729f894c4b2f891eaf1f8811f73f862fecff85e1fb3f85ddbb9f8566188f8563cabf84f463af8499803f83e1871f83afde3f82ef64df80abde6f806cab3f802023cf7f79852f7e85420f7c45a48f7b9310cf7a998c7f79ae30af78bffeef78978f7f785d85ef7668233f74add67f7467e62f74290c0f729a9ebf71f4d86f70dd326f6e2ee9ff6c4abc5f6be03f1f6ba9b04f6b5fca3f6a92e2df6a388bef6999116f6927b1ff68ac8b9f664487bf66211bbf65e83f7f64ff1e8f62a1f02f628b7a6f6289dbcf624ed2df616fa68f5ef3a41f5c52424f5c4d509f5bb31e2f5a80969f598b46bf595dfeef5595f03f546a681f533ea2ff533cc7ef53390aaf51e0910f4f3a057f4e56127f4d4d62af4a205b5f48fc47df4796c85f4016f55f3e1586ef3de85e5f3d56061f3cbb22af3c6493cf3c427f6f3a9f2faf3a6822ff3a19339f37d33bbf363f2e7f35e296df35a2206f3595d8df341b1cef3398c82f32d9112f32744b1f31b14c5f314be8af2eca292f2e8e577f2d9b2ccf2d3e1fbf2ca8c95f2b6c115f2a83a3df2a2fcfcf296a666f291313ef290dc60f28fdcb6f28ac738f287e569f268ce06f25819f2f253d3d0f247e83df247b458f234a3acf232bbc0f2310812f1f77ae0f1d3bb6df1bb6211f1b0cbb0f1ae1862f17a1336f1507edef14d2204f13f37bdf133e7b4f12adb6ef11b05fdf1128e4df10e8bc7f10d7273f10541aff0f7521cf0f60b51f0d91bbcf0d27006f0c874bdf0a12a17f08a7b4bf0814dbbf0812332f07bec19f079ffbbf0794663f0700d5ef0585098f04cf7a1f0315ba6f02de6cef02060c6f01a2396f017145af00d4b41eff77632eff4a841efa96dbdefa3a4cdef901102ef8322f0ef716756ef5d83a1ef58952cef404db0ef3cb453ef169e44ef124964eef0a44eeeef1332eecf9200eec43f0aee887c57ee7fdea4ee673452ee3a4ff2ee388b63ee342b1bee1e54dbee02bec7edeb90b1ede71a1cedb29b21ed9c380aed992d5ced8f0a98ed8e3f56ed8c8a25ed8a275bed841c24ed7f93a2ed7b0bf8ed78f780ed699d72ed5db6d3ed3f75a3ed3c5e32ed2be4d3ed207696ed19c490ed084c2becf28f33ecea81e9ecd983a2ecd7f287eccf50b4ecc65b57ecc5a9acecb95c14ecb94d24ecb0f7b4ecaf48d8ecacff6eec9b8629ec7b48d7ec752ad6ec69a20aec652536ec61af53ec28b696ec28780bec1f969aec1c5e8dec0f2172ebfb2decebf582e3ebe054dfebd29b8eebccd00debc4a9b4ebc46cfcebbdc99eebb6817deba03b8deb9bf399eb9bda6ceb8de58ceb7c771aeb767872eb68d9a1eb467aebeb40891ceb2a53ebeb237fb5eb2074feeb1d0890eb170005eafa8168eaf36be0eaee34e0eaecfc67eadf1d12ead66e34eaccbdcdeab4e500eaa194e7ea95a2a2ea903b1fea8e0094ea759d12ea744668ea62ca80ea6021f3ea5f3052ea55dcf8ea4ef3fdea2f190aea228ac6ea184769e9f124e8e9d8edd8e9c479e8e9ba58e8e9b1029be9b0e54ce9a0fc5ae997daabe98efa0be986410de979acd9e97040e4e96eed26e96caef3e9658efee964f05ee96245d8e959bd37e951dae8e94979e6e93583cbe910385fe8c67ca6e8ba89dfe8b96079e8b9560fe8b1ffe0e8b00908e8986aa1e892f8e9e892b73ee88cfbe4e881dcb0e87560a6e87456f3e8426da9e83277d6e817ba60e80d99ece8069963e802da9ee7f9cddfe7f94c35e7f8337be7f63779e7ee4d05e7e8f924e7dbfa94e7d1df53e7c7380fe7c547a2e7b00ee9e79e28d8e78b2532e78966e1e7822a0be76d3879e768e188e7685cc3e762711ae74ed380e748c04be7424616e735ae31e729b204e726ef3ae725b873e709c632e7061a50e6fa4319e6ef38b0e6db8679e6bb6f15e6b10037e6acd3aee6a644a2e67edd5ee66aadd3e6628d2de66183b2e63580f8e61f9028e61906b2e6162b16e612fb31e60e00c0e606a9b7e5fa35a0e5e7edede5de4c87e5dc3ab4e5da9a01e5d0d0dce5b03915e5abede8e59b8f1ee5953aa2e58b6c00e5896b93e586c425e575aa69e56e3b9de5691363e5548903e5392395e52fa0b8e51eb3a4e51d0eace51b3d34e518b4b2e51011c6e4feba16e4c9a5a6e4c97222e4c83f23e49e27e8e49683d2e47df892e47db9dae471f0bee45bb874e40e6c1ce3ffeff2e3f13c2ee3de70c4e3d765b8e3b64f2ce3ab4adbe398352de393ae09e3738fd6e36559c0e3627b34e33e2ca0e33ae268e339fd44e31c206fe2fd80c7e2fa310be2f45314e2f17e76e2edf5c2e2dfad91e2daa238e2d7d592e2be6b3ce2b3ac11e2b32fbee2af1e15e2a19e1ce292164fe28c0797e281e2f0e27e4faee27440c9e255d989e24f8df9e24e4476e240ba1ae2358d1ae22e3fb3e21cb652e1f79b5be1f03547e1efca44e1a13148e1a1101de1928a21e18b4758e186edb5e18248cce17fcad7e17ac9d3e16b7bfee164f3a0e14ce32ee1322ce8e1313173e126b5eee11c9e66e11133c1e10e96cae105b845e0f55697e0cb195de0b66912e09745cce0961d80e070177de0659adce0617449e05f256be0558bfbe0547353e04fb165e049bf45e02fa143e02951bce027c1a2e00f341ddfe60a46dfe237e9dfc4cb54dfb64b18df85407adf572089df56fd60df4534cddf3bb0cbdf204cb8df14a09fdf1062d8df0d05abdeef4b90decab45edec758adde98e59ede959900de8a61a3de855cf6de82dad7de7f5b0ede7b8e11de6f4cacde4ad78cde36409fde3474afde17549addf74e7fddf593f6ddf4aa8cddecae2cddeb4245dda51546dd92931ddd91e0b8dd8a124cdd7aa84add46a747dd3c488fdd1ede2ddd17aedcdd04220add0343f1dcfc3e49dcf9b4f3dcf19abddcd8504cdcca5203dcca50fcdca03733dc9684bcdc91bc3adc8f8f8bdc8a4cd5dc64c6f9dc6392e3dc5d46bcdc48c8cddc4756dddc3fae39dc259f77dc134f86dc0f6770dc0ea803dbed2adfdbd7892cdbc8ce10dbc32731dbb1ca55dba5e6ebdba1d3c0db9f0c1bdb6be115db62ad29db5b9737db5875d7db24f593db1fa746db1c358bdb15229adafa3638daf23c86daf17353daf0e73cdae98446dadfad89dadcb865dad17c0bdad13ab3dac7d25bdabb79e7daad724ada8c7a59da879f16da55b3f2da461affda213282da1a65d3da13a72cd9fe1f53d9fb149cd9fa8064d9e52723d9e134dfd9e12867d9c8d47ed9ad5bffd9a2c6fdd9971246d9966426d98ce52ad98879e9d95f36e1d95e3e24d9339b1dd92ea713d929939bd9174f3ed90daf69d8f9e703d8e5066fd8c0b0a8d8bb428ed88fb6a4d880666ad86e24a4d86baae5d86b154fd868fd40d854c316d841b893d83d1d43d83a3433d80856f8d7f82989d7f7096bd7f2ffeed7ead7fdd7e1d013d7cde74dd7cb3cffd7b3100ad79855f4d774f087d76eb9a7d75e5eacd7596201d743e892d72846ecd7203fb9d71b1accd70dc477d701f8edd6f31986d6edf0cdd6ebac48d6bd93a5d6bbd5e2d6b74800d6abe271d6886f2dd68701f5d65838b1d63b0a1cd637a363d629cf37d625fc7bd62412bbd6226d97d612decbd60a5750d5fe2eefd5f98392d5e118aed5d7db63d5cfce73d5c75dedd5b519dad59e89eed59b19a4d5949c8fd58d0be0d5894d91d580733ad578cbf2d551f3b4d551bb4ed53abc75d52581ccd521f7ead4fef1bad4f0cab4d4ee74bad4e52c27d4e07a85d4d9d8b6d4d0c6cfd4c71e46d4c532ead4c32a02d4bfd431d4b7cc90d4aa9f32d47ea1f9d476bbcfd4760b19d472a981d451e44fd44ba76dd447b56ed43add8fd4389463d42358e3d41e8db4d4177dead3f8bd79d3e08457d3db24d8d3ce73a8d3c739eed3818c50d3816a52d369b794d364f89ed3478365d342340cd333a224d32cfc5ad2fdd712d2ebaa64d2b0b997d2a5433dd29c94a2d29ac811d289ba8dd2563d38d2536e8bd2386017d21f52fbd21465c7d2106340d20118ced1f1342dd1f03d61d1ecc5b0d1e230dbd1dd91f1d18f658ed18250bed16046c2d14f8a3dd13c1442d139ce37d126432ed11baf20d111ffdbd100ded9d0fa68d5d0ece3e6d0e970cfd0dc910cd0c65a23d0b9fe0bd0ac9ff7d0a9d506d09f3d9dd0892727d07f698fd0798683d071b098d06f3c97d0623364d0590a68d0573f2ed0516961d02abc18d013a088d0111a23d007db74cffb9a09cfeaba82cfcd265ccfcb9c54cfc7e590cfc75724cfc402decfa99d69cf964e18cf8e0945cf71e56acf6d7139cf632d29cf3c13e7cf2d93d1cf20a5d2cefac7a7cef806faceefd104cee2cd05ced93269ced4a9b7cec36bc1cebcd1deceacce8fce930902ce923519ce7a80afce7323c3ce71edb3ce6d2a86ce6b6dadce5e4399ce5ca9f5ce579d7cce5499f8ce4daa5ace4d13bece4b95ecce400e77ce2dede4ce2bf8ebce2bd1dcce219ebfce130a59ce0cb3b9cdff54e1cdef7500cde852b3cde3c4f8cde0bbd7cdc5ab7bcdbf592ccdbde597cda6b342cda6ac17cd8b9276cd85f306cd53ca8bcd519040cd4e414fcd3926fdcd345faacd338560cd2fb4c9cd2127dbcd0de951ccfa2e73ccf3b2d8cce699cdcccb0aefccbd2ad3ccb25405ccb0246bccacb8f1cca89144cc8c11a9cc6ade51cc5fdc6dcc31abc8cc288617cc25ea6ccc18ff37cc1626efcbfc1d73cbf0f9d5cbf0f1f3cbea498ccbb96ca8cbaa8a72cba6307fcb931a91cb71c83ecb64180ccb4c8eb6cb37258ecb2f3afbcb2e1227cb23dfb2cb23103bcb03d3b4caf3d933caeca660caec641acad8ce1bcad867fccad3a037cac7ca7dcab9ff39cab94288ca78ece5ca7557a5ca7307cfca5fe8fcca4ee937ca379aefca37439cca32d36dca2dd975ca2b516cca164e57ca044807c9f64e5cc9e7e4b0c9b93b6ac9a60f1ec9900ef5c98faa8ec98ac087c9812340c96c72f5c94ca90bc9225456c9201edcc91acad1c9103dcac90836fec90525b3c8f5909fc8efd36dc8dd2ce6c8aad11fc8a739adc89398e8c88df15bc87bde09c8631987c854e314c84d3c71c844dd39c844da6ac8368d58c81d20e1c8152cb3c8143befc8103656c80a48bcc808b32ac7d6569bc7cfc9cac7cd84c2c7cc7a42c7ba7d87c7a97481c79f2f27c7912317c78b10d4c788b89bc77c6338c7708684c75f0f7dc743ea83c7409cb0c715438bc70cac2dc702c91cc6ea214cc6dfbf63c6d4836ec6bfea2dc6b4e47dc6afc9a0c6ac5d08c6a4bb48c6a1957bc68dafa8c67d783cc66be543c65b9817c62e5dc6c6205748c60fcb30c60fa581c5fe277fc5f9bf59c5f912bec5f5de02c5f56bd4c5d28176c5a90994c59eab05c58e2d39c572701fc5591771c550fe2bc54965bec5492723c544ab42c53e0ee4c515bd32c4ee42cac4e2337cc4c2bb32c4b27b01c4ac5819c4ab6007c4aa6e11c4a8470ac4a4595cc491a22fc4873d67c48225c0c47fa5aec467e5d2c45fac9dc45af7efc45575dac43cd636c43975fec43887acc4180b84c41645b4c3f1527cc3e77caac3dfb9bec3ddd775c3bfb4e2c3bf1c88c3a14a18c37c0d71c375e5ecc36b02d3c34ff0b1c34fecbbc33b8491c32c83edc3282c39c31c1042c30ad8c7c30872bac2fde35ac2cf2448c2c9b10fc2c7220ec2c3fddec2ad92ccc28e14e1c282f55bc27a11afc26a885ac261b127c258657cc24f848dc2254056c21f6574c21d36ffc219c4f8c2151e11c1f60552c1f1ca58c1eee9d8c1d8bddec1d67f2ac1c531d9c1c3a01fc1aa63bbc19c5780c16ddb13c16a0eb1c163f07ac1626158c14a7ae5c13338d5c1306743c11114fac10368a3c101d0ebc0fe92f2c0fe5957c0e78528c0e02d69c0cbcc71c0c9294ec0a9b80bc0a72fefc099a5dcc08b49f5c08634d6c07d14edc0709182c07067ddc0701c61c03fc4e1c03d64d2c03cf782c038a706c02d52b4c02546fec0214fc8c003cd24c0013807c0003efebff6caf3bfdb7e77bfd400d0bfb5521cbfb49253bfb0845cbfac1d60bfabf167bfa14da4bfa0609fbfa03939bf9e3b79bf9267d1bf861eeebf7a1c99bf6d469cbf613bb0bf4d4272bf4d367abf3b9386bf09b0c7befccf70beed4546bed24033becbb749bebabce2beace45dbe901749be7e8d57be7baef3be70edb6be3f0588be24095dbe18134abe12b855be078cdabdf89870bddf1330bddb2038bdd87feebda83a6cbda6c078bd966c53bd909913bd8aed52bd77af60bd650e3bbd5e896ebd57b5f0bd51be49bd50a052bd503efebd4f2d14bd471422bd39a160bd214177bd0372a6bcff3167bcfb40aabcf9bbb5bcc64ba1bcc36d0abcc1399ebcba0b95bca04b19bc97436fbc85e693bc82deccbc733c00bc7120cbbc4b365bbc450a00bc2fbc40bbfcb39ebbf21e20bbeb6be8bbd48383bbcd71b6bbbc253cbbb77e89bb84d5f3bb5a0ecebb529529bb4aad62bb308859bb1e2ba4bb14cbf2bb0a8273bb003c87baf8acefbaf54ec0baf2de02baf18293bad5d9d1babaa724bab9b433baa64744baa559d4ba9222ddba8de297ba725ff2ba692e9eba5c9627ba5a0cdfba4e1ec9ba2fe3c3ba1bb634ba0d534dba02c351b9ff18ebb9fd4f01b9fd2969b9f998b8b9f2341bb9de8375b9bc822bb9ba1c08b9b3155fb992e458b9929aefb9878a72b9693700b968016eb9357372b933ac55b9312fabb91a8644b901cb0eb8eaeae5b8e0fb6ab8e0e6a5b8df52d8b8dc22bbb8c18040b8bed128b8b94334b8a874d8b8a8310ab8959b82b883ccefb84db4c5b84b4bfdb836d8e8b81f59bdb81abe64b80412b9b80074cbb7f74e7db7f5d4f9b7f0c309b7ebba01b7c89bcdb7c51735b7b5db83b794d923b770ba63b76e99c3b72024f6b71e5f99b71db85bb6f41379b6f07fbfb6ed28dab6e988b5b6e1dbbfb6d7ca6cb6cd9077b6c2c426b6c1bc71b6b7a1d7b6aacd35b6a3eab1b69a34b4b699c68fb68db61db6822f2fb67f460bb67b69bdb675126cb66ee104b66e9206b6585a6db6187340b60c208db5d79019b5c284aeb5b967ecb5a95ff1b59b86b8b597e5dfb5866aeab584d0a1b579c7a5b56e0d83b55cea14b55bd5f1b5596254b556009db5474bd8b53d154db536de63b526008db520eb24b51ae644b51a7d33b509589bb4fddb2db4fd9bb3b4fca1a1b4d15304b4c8e2e1b4c1430db4a3fb46b4a3aa56b48b8f49b489f8e0b47e441fb47cca87b466ccffb4528a2ab45223fcb44fece8b449f9d4b4436defb44320f5b4412059b422157ab4148a74b40a2eacb3f8e194b3f65976b3f32c0bb3e791eab3d4f470b3cadfadb3c73186b374c120b36e7eccb34a8cfab33e9d0eb33dda1db336a685b335978db3301578b32063feb31b7d59b3079eeeb2eed6aeb2ee0140b2e2680bb2c08d10b2ba2aefb2a59101b2a2c359b2976892b2511133b2427d4ab2347702b21ce80db1e41c95b1de2951b1d0a82ab1ce8513b1c8c09db1c359bcb1c14a58b1a8ba04b1a7fc70b1a11784b19ade2cb193f51eb1682bffb158e522b14366f7b1377c65b111c457b101f995b0fe4468b0f6cdb3b0d5c2d4b0d08aa3b0b0d965b0a1429ab09c01ceb061d0a5b05a0a10b05759ceb04cc341b0428f25b041602db032398eb02f9512b021dd39b01509ffaffd9b3eafefcb72afd9e631afc86d8cafc47864afbe8c68afb3be6fafb3847cafae1e1eafac2092afa9a95aaf9c00faaf8d5c1baf8cf07eaf875bbbaf7e7fd1af7ce6c4af6d84dfaf2acadeaf0dcc18aef9f20aaef8155aaef7a773aedff4a8aedbd239aed98a61aed4008caec3d082aec0222aaebc36b5ae9eb64fae9a9730ae94cac3ae9081eaae891f10ae7b003dae6912feae60cf69ae5894beae5833f8ae2eff90ae2cf8a1ae286bc7ae10a385ae05b950adfd3b8dadf53314adf072bdadbf88b7adbc1bdaadb9d80bad9a0902ad93b979ad88b9a4ad6eadbead66a505ad3e5457ad39590cad34dbffad223547ad1bcc03ad13e910ad0ea6ffad0a0397acf986c8acf716a5ace556f8accf18d6acca7094acca1effacc90373ac88a2d5ac87f589ac5f7dbbac4f474aac3fa937ac34f3c1ac34442fac124d5dabf0fe46abe9bff6abd9d105abd57fa4abcd6ed8abcb18c4abba26a1ab99e62bab8e0ccbab7e9ff2ab7d04d1ab7064b4ab6f582cab6ed935ab694999ab6804fbab5b1ba0ab2ba1bcab2a7a5dab010c11aaea15b7aad6ca0baacc075aaab4d05baab3e135aab2472baab1284faab0afc8aaa8d6e0aa878b88aa7ea4adaa75633caa5e7896aa5b5a67aa549c58aa51f01baa26739aaa26578baa1af10caa0e527faa01574ea9f08adfa9ee9231a9ed51d8a9e069cfa9d4029ca9cf8327a9c8a70ba9bc59b1a9babf86a9b4f3d9a9b0ae82a9a84596a9a34d5ea9941319a97cce39a96686eea95dbe28a94cf99ea943b01ba9304597a92f357ba9117389a90e58f4a90c6972a90a39c6a8fa5d7ca8e63b72a8e37cbca8c318fba8a9bafaa8a1e365a89bf966a89237bfa88abb74a875dc8ca871f857a86fa908a86eb8e9a86d3a8da8668e3fa85abd10a857ba23a84dc4c0a82d2d63a821258fa81fe842a816660da8160924a806afaea804c484a8015d59a7fb062ca7f5d526a7f4ae2aa7ec829aa7eb0faba7e57634a7e22804a7d67211a7a7bbb6a79cbd06a7938965a76ec0b2a768c0d2a7609027a73649d5a73568aea7270215a723e50ea71d1832a7097a79a70456bfa6fdc9b8a6f9a71da6f24ceba6ed5f01a6c93334a6c66afea6b66595a6b60e77a6adf651a6a6f72da6a33b6ba690c7fca67b79aca67afc80a65a0d03a64dd962a64b5a01a642ea1fa63fcec7a62d61b8a62c612da627a771a5f4984fa5ee7817a5e70a75a5e360b2a5dcc72fa5cefbf0a5c2543aa5b732bfa59b04dca5848287a57ca143a5720d55a5701578a556f7a8a54250a1a5130850a50c4f0ca4e7dd2ca4c3a3d6a4af98dfa4a969dba4a31ed0a47fc27fa47ce393a47b2ce4a478cff1a475763ea472f293a467fa25a465baf1a462de7ca457a308a4425ab6a43fe0cca43dac21a43c6e00a433aa38a423714aa418148fa4105d5aa4045a71a3fb7382a3f08085a3eea571a3e19b57a3d97ea4a3ccf21fa383a01aa37e0243a37ddc5da37d4c6ba36fea62a36c492da360d2e2a3599b06a350bdd7a33143ada32fa234a3067afda2f907b6a2f4be45a2ef2a12a2d52975a2cf3065a2cbbeada2c47092a2bd7f8ca2b6c4d2a2a8fbfca2a82d54a29d90a8a289385ea276711ea259411ca2578cc7a22b641ea22b1b62a22926aaa21b54a1a216def7a20b83aea1fe917fa1df26f3a1cca002a1c27e2fa1bfb5f9a1ba8626a1b9ed7aa1af5626a1aca9cea1a13ae5a1546f92a14ca7daa148b3c6a148b1f4a1407b6ca1313fbaa12dd0b4a10ae8d3a0e27b09a0e06734a0d32baba0c63c26a0b77308a0ab5f88a079d079a06489f7a062a6f5a057ed6ea04e9ed5a039bcb5a02536c8a020fddaa019f581a00b5fcda0059a07a002571a9ff9c54a9fe15ab99fd62ed99fac6a269fa632d29fa5d8c19f8e9bd69f82f0c29f6e0faa9f67fc2a9f55111d9f514c6c9f503e979f4632f89f39cbd29f1d37189f1702d39ef3f5e49ef29dc19ee097e29ed3e3759ecfaf049ece60929ec0f1ad9ea336ce9e9b09469e874ad19e8702239e7a87d89e77e1d39e4b26059e4752ec9e247b189e2244d59e1cd95b9e107d4a9e0dbd9e9dfec2779df915b99df453a39df252b19dd7f73d9dcf8bd39dcb78419dae67f59da8d7369d875ce79d667e8d9d506bc69d3641099d2e89219d25a29c9d1ad1c49d118ffa9d09526d9cf656179cdec5269cca66a99cc66a2c9cbcdf8f9cb7fea09caa32929c942b029c87c1f09c86fb259c7c94459c60fe8a9c5dee8c9c59cd699c590fc19c4cdf279c4c48849c48dfcd9c466bdb9c265c899c1f92019c12c0859c0b8d8c9c029dd59bbaf7529bb13b379b8d4bb99b88a0549b87f88c9b787ba09b6926489b39daef9b3754519b35d49f9b2d1ccf9b1a48d59b0a32359b0875a39afc8e5d9af039199ae0b6e69acb9de49ac30f919ac05e719ab71f539ab69dae9ab086269a9820a49a90c60b9a89d2889a6cf0619a68d2759a66b72d9a658ab29a5e31d59a5a695c9a4e780f9a3a6e2f9a36f6bb9a35aabb9a25cca99a1e7a389a1dd1be9a0d4dff9a09705d9a06b11199fbd6d399e9d02599d8002399c5c99399bba78b99b82a9999afb81499add31799acc40e99a1da43999b4cbc99971c5b9986a2cb997748639973d2d3995e57c399595231993bd5ae99371f4f993207c899289398991fe491990606bf99017a9798f375fb98ee1df198ed3ba098ecd23598deee9d98d32f2798d1b04198bf7e079880fa1798740c0a9865e644985ce9b39847f34c984298a898369499982fe8f3982760949821dc25980942129801cdb197df157797c8db7a97c7dad997c0db1097a7dde59791dc1c97913eb19790fb1397857719977a70f7976d35d1975e07d497596e2e97564b6d97413ef79731d45f971fa78496f9bf9796e2194096c10d0296beb56e96bbbcbc96a5e3b3968cb4cd968754ac9685cb219667e27b9659072896389f75961bf93d95ff7f2395f7525995f60f9895dd7b6f95da794695ce6a8f95c9d9c695ba5e7795b516c395a646ca958c599d957b3f909576bc9f957162179565156f953d85f4953c72b095301766952913c195075fb39506624394fa60c994d3fa0894b795b294a99d0094a3006194929c5d948194ff945fc1109427340d940e75db94052f9c93fe66d893e4742693c1133393b1604493a0c2b893985c399384aeb89365e32a936136b7934f140593487472933c0f629332df629328ee8f93255a5f9324d59c93230452931a806a9318f3e692f5945e92e3c92592cd23dd92c1858b92c125d492ab535692a35bbb929dbf78929d1d5e9295d3ce926044a792579b6792374e70922e54379222d894920f43a892086ea191e1b34091dfa61591b732a191a755cd91a4f85491a44459919d32d691999ed79198cb17917ee8539167307d915695139153b22a91459110913fdb0791315cb3912af00190fadd4190f7d50d90f419f790e62fba90e5b5bc90ddfc759098759f90948d189089ccc6907ef1f8907bda83907b3cb2904b01449037d29a90362c6290337e8c90274778900d302c9007433d8fdd81c78fd5e3058fc80d258fc6b3118fb81c9b8fa350458f9012c48f85f2768f7630108f73185c8f5b21958f43f2858f396a098f32e1a28f21312b8f1d3ac08ef058ad8eec10498ed157cb8ecc9b908eb0ce778eaf66838ea2c5cf8e8029ed8e6b84168e6b635c8e689d8b8e66f8548e4c67c18e3e99dd8e3ab1f28e2dd6038e2d8bd68e2ade358e2907ca8e25c25b8e23693a8df7d6b68df608848df28ec48defe8418dd687bc8dc3b1498dc0d0bd8db406698dae30168da900308d9394a38d92dd458d8d8b538d77f1018d7412ea8d7219678d6ffdb48d42a0418d2d84448d2931e78d28fc768d28a59f8d14aeb98d0cf8298d0921c58cde49b58cd8b9f18cd8879c8cd440058cd3b5578cc4d6018cab1da68ca982dc8ca6e2b68ca447e68ca1195a8c7d489e8c717c5e8c7069728c6ba34e8c63f5668c6229098c5e61278c5267528c4fe80d8c2ad3e28c247d508c03ec958be3f20b8bd7addb8bd087e58bb5806d8baf9a208bac7bde8baac8288b9eefde8b8df6798b7546398b5ba7c68b4d3d538b3ae3e78b33978c8b3384648b20c7818b155e498ad95c7a8ab796438aab28ed8a939b608a82a9e58a70ea438a6cfff18a3f99208a3f076c8a3214788a2dd0898a29ba708a246afb8a2144718a1b71958a08254789fcec5589f0a53f89e08a5c89d333c489c9c60b89b9172a89846593897d42e18972c042896af8018961e9bd89485fc0893e27b589070c3d88ff7f8a88fa2d9a88dee72688d2d57388cf674188ca7c4588c47f3b88b5cff888b411ac8897d1d4888a3b23886662fb88533f10884b411f8843a3ae88249116881d55ba880ab2d6880954998805273287f59f9687e3d97287d872fd87a524d187a21d608797cdad8790c794878a81d3875f6595874bb24d873d7d7987315d6b872685a08725ef858718bfbc87189b63870a69988708688286f9af1086ed996e86eb4dac86cec66a86cd56fb86c59ab186c598a786c245d186aa29be8699e3d986920ebd86907878868951858688e91b86575c88863ab0a98637f9c98628f76b8626be57860fb80d860d1c2e85ff0e4485eac74d85d7a21485bd217b85ba5fa885a799ae8597c5d385722561856cd97d856b2f2b85678586855469e58553d40885477947853e86c4853d83928515b24a84fcb78f84ec5dfc84ea95cf84d688aa84cdca1684cbbb0484bd67f784ba0fa584a3f431849b00f584812d948477fa71846e38f684672d648460ea8f84606d45844e1293843e7bee84308ee6842d5fb584107eef840b108484060a5883f0e4e083c6463c83bc68a283801368837f1acd8375db81837544588372483f835fefed835d5ed48352ea6b834ce657831dfa128310b2cf83014d6982fec3bb82fd29b782ed646682e3e27c82da95e682d0972882c6f61582c2705c82bce77482bc861782bbdf6582b67b2f82b2ee538299277482980caa825df78c8232e813822861ae821ab7c382077c7b81ed5d4581e205c981dee1d381d31a2181bcc6db81b979eb81a29f7981a0cda0819a8409817dfb59816bd377816608e381604f80815fa45381568301814b2ed8814530da812cc44c811867c08117d10f8113f448810d617a80d8454180cac57e80ca28c680bdd11c80bcfaac80b318fb80aa4b1780a3cd6580801d7e8052464c803b8fc7803b80fc80305846802d635c80245ad5800c32e97ff74a327ff14eb97feb4f667fea01007fc396a57fb5f33a7fb02ab47fa6b0b77fa62efd7f94b90d7f8dd06d7f7f9e4c7f729fa37f6dc5db7f6cce957f654e9c7f6346487f484f177f45d8427f3f884f7f378ab87f3778a27f20e7277f0fea6e7f096f8e7f02335a7f0052cb7eebbd4c7eeaea457ee5887d7ee5326d7ee112d37ed359ca7ed203207ed0bf4c7ebf78627eae835f7ea42f507e86e7427e7bdc5d7e6646f87e29d6a67e1e4a557e14c4427dfefafe7defe1f17deb805d7de764787dc9309e7dbd15617db350887dac394e7da41bf77d91cd857d709f937d6eae207d6b73927d662ad47d64e8237d61847a7d5f94647d5f584d7d59d66a7d270e9c7d23a7f67d1617a17d0cc4207d0c344e7ce77b7f7ce2fd217cde399d7cd231b87c8ca8837c8a18cc7c838cbc7c7832157c7831fe7c6874e07c54f0897c44466b7c41a88d7c3dea397c297c5b7c24b80a7c14d8297bfeca577bfb23b87bb77d867baf326b7bade8e87b960ceb7b77f4827b73320b7b5d3c287b5348db7b5081cd7b4ede747b37ce8f7b1a0a597b102cff7b0a90667b06ccec7ae45e1a7ad434297a8e04087a7cd42d7a7105f07a689ff77a6559f67a5dd7df7a53c08d7a3400ff7a1e22397a18b7fd7a0f645079fdf74c79fcafd679fc21c079f74fe479f537dc79f12c3579e87ce979e6a8c179e5b92679e2a1eb79cc1ee279c3fca379c24b9f79bc32b879b4701a79b4303d799f08df799105247988e2c87988aa2579794307796bfc85795d4983794435e67923734778ffbfc178fbafa578ec7cfb78e7a80878ac149b78963217787dc472787722f5786c9b13785c39b6785a2c5e784da59477b5f2d277a53a3377a3d048779988c07791d5097789bb457786db2c77841604777d874c776890157765bfca77638f34775e1c897752d0aa77434eb077393b977731ac0776fe167076fc946f76f6de2876f2c5ea76ea39ad76e8d03a76db9e3676d2bf5376bb987976b41dc276a6870476750cab7667d9b37657c4ad76504d3c764b2d0e763b15e8763adc34763632a07627423376242c1b761a13397614067275ff211775e5093675e4a68475d4639175d446b175d0f26275c2e77775b6b6e87596acf3758472a67580d91b75682dce754a6f347546cab975451afd753a2452751746a7750b640974f7854474f326a074eb827874e26b9274dcd10274ce300174c1a26974bd863374b4b68574b25b0a74b19eb374a8fd39745e1bea745cbd857456d5a4744e539f7448199e7445cec97443bb437439bd8a74395a3b742bf17c741f467173f3ff1c73ec1ecb73cd66ed73c803b173bde7a873bd1ebb73ac6c7973aad19d738d72117387159a737777f97354c7c7734a04db7340269373357c217330312f732ae518731971e37317d3ef730f2f9b730981a373021b9772ec749472e81e5b72ddd73572b9502972ada7a67291e3ad727ff91a7279c3e672535dc872287bc1722785f57223a0ac7213f74572139480720e65e4720b91727203343171fc504b71f5c98a71f4dfdd71ebd44671ea938971e1cffa71da702571a463ff71a195b3718f456a7160e7ba714bbdb3714afa257144dae7713e4af0713c6efb71366a9a712e80be70ffb1ce70f050c070ec972170ec5e1770e5db9d70a2c05570993665707ffebb707951a3706ea23e7046e8777040c07270329150701ac95b6ffd3b6f6ffcaeaf6febf4006fe087d66fdc956e6fcb197f6fc9fbe46fc097306f9c872f6f9159656f64c9bc6f63e5226f5ac4396f4ff93e6f3f7f9a6f17e0c76f0ce8516f0153366effb2c26ef9a8d96ef124016eebf7706ed4f3df6eccd5636ec6ab026ebb1b2a6ea2a7a36e9e36436e9e09fe6e9cdc3a6e7896aa6e6f0c1c6e625aab6e6090ec6e48bb1c6e41b6e56e3d30706e29ac266e2295f16e1e664d6e13a7e46e0a7cdb6dfb66926df249206ddce9256dd9ad1f6dd24df36dcbc17a6dcaf1c36dca97616dc80e936dc2cada6db207406daca2be6d796eac6d6dca466d6630bc6d4db3666d37ea696d2b07dc6d1880036d0034aa6cb736716caa5de36ca585ff6ca3332b6c9d94036c90d5d16c8451d36c780ebe6c7610406c5303286c5069666c4504056c3c1e976c20b5a76c1947f66c0e0d9b6be283ec6bc6bcb26ba0dfb56ba07d366b9e40ed6b99336c6b7b24c16b5d3c6b6b56c6236b52d1b36b47789e6b44b1a36b12be986af5adcf6ad38acd6ac4ef156ac033346abf6b6a6abc1c706ab9c9346ab592866aaa55a46a9b9d3f6a9acc696a972dcd6a939f6e6a8f2bd96a8d3c576a8774376a7caaa46a6cd5bb6a6253b26a5a0da66a3f208f6a2d83956a25d8e56a126e2d6a10bd436a0600a069fac64569fa9e3169eb212869d20f2769bb163a69b4817969aa8bdc699d9ec8699a6c6e6997ba17698a7ee96989708269559fd869441db4693db9b7693adbb36924dafe691fa4b8690b231c690941db68f0c8fb68ef3ea768eed4be68ec826368e70af368d6342068c8f44c68c5044568c2d19b68a1876e68900d706884a7b9687bb0d0686347e968629b97685b173f684f7576684ce1486800b0e26793f68b6790ebd46784c28f676ba35f6769f4a16767dd5a6757a1ef675225676746e50a6745f629672f28366722bc69672158a76714fc0a66ea02cc66bf6ad366a5460f668c569666851cb26647d7686646fedf663dfc9e663a50a56635b76a66345a5566328aa4663283c066227af96621fa2d6618aca866121d5d660ae09a65f1e06665e500d165e0d44e65d04f2d65c7964565aec2ef65a78145659b00c26580af35657fb79d657c4667657bbdcb6576947165634bdd655af15e655903e06555f8926554a583654279516508503e64f9afeb64f5e03f64f4b2d764f2d8c264e56aa464d8dbd664d36bdd64cb3c3d64aa2b906484977d647cb5ca647c979c647981d464775f006473f64264721ba16471fd39646cc5cb645316ce643c66096435d6b2642367ad642212e86420f17364200a6b6406e60d64040a1a63fcf7ab63f1b45463ef9d0d63c5b21963c0e9e163bd0b3063b4337d63acae0363a8ebf8639c70c96397b1dc638af5de638adec0637f165d6341ed29632e433b63281b18631ab1c8630576326302c9406302b01362f85aa662e806a362d3ab2062cfaa6b62be3cef62b55a346289532c62799313626832876254515162535aa46248ba9e623a252162205697620feb69620c718f61ebec8461e39ada61e29c3561d6076161c4435c61c2bdf961bf3a3961ab924d619a57ae617a4c916173e06161652ea76160c7436155c0fc612660c56115e7fe61143a0861104bbb6104d13f60fa185060e09d3e60d0b24660b5305b60b3c13a60aeefa360a70cd86095e3a4608b98836087ae5c607f71ee6078ae39606fcf636059da2b6052da2a604880d76042aeab60407c69603762866033a54c6028358360215f86601f718f6016a60b600f98346005df896002c6c25fe1976a5fd598dd5fd473e65faa4b6e5fa61f5e5f7fef475f315cef5f2c56135f2a7d895f2001975efb1a8c5ef702925ec999685ec6939e5ebda5b45ebb97ba5eaf0d865ea1f7785e9345335e89c1c95e84ad965e81140a5e78649e5e7625485e5a8ce55e4fede25e4740625e3741685e331fad5e2ff4175e097f775dfeff925de7cd8d5de34bbe5dd74d025dd376eb5dcd2e405dc44efb5dbd0c005da87d415da7231e5d9b6b965d73921a5d5ef47a5d50f6ee5d2e24b25d2132dc5d20a1245d07029b5cf8423e5cf525d35cef65515cee2b5d5ce8f4675cd401015cc9e0ba5cc672755cc4c0755cbd494a5cb92f5b5cb90aac5c98aeab5c92775d5c7938625c28c1785c24c8805c096cef5bfdcb665bfade735bf674385be4b9c15bdeaca45bda1ff05bd42a545bd402895bcedb275bbf42385bb8257a5bb423d85badb7ea5baaef1a5b74843a5b57914a5b4409c35b32544f5b04837f5aeeea395ae650175ae200eb5adca8a05adb6bee5adb34f45ac4f3955ab498225ab3a2225ab03fcb5a9560325a8f635b5a74d74b5a632c105a5b30ce5a4bf9495a44c8bc5a383a195a05f1725a00558859f9b92059f2006659e6e70559d5333159ab5fc459a92b6b59a7d54c59a267fa59986a8b598146065980f84d596f2545596bfab0596ae3df5965c72b5960d1635947a9e0594446b4593e7b57593a318c592c6aa85929b53f591e9d3258f5362858e85a5658cc653f58cb333e58c9e80458bbe59558b7999258b5aadb588a86745875c83c5868dc6b584df9a4582f6830582aeee458273eae580aa8565807b061580768835805924b57f9cce257f71a5957f4d8b357f19c8b57dd5f4557cc708357c58ce357c1d9e757a977ee57a04ae5578f1fac578b49605784c34e5772ce8857725cc7576f90d6576913445733e4aa571af03a56fba4ce56e1cd9d56d835be56bb657056b1707556adf4685696aed75692f308568525eb5681605f567afdab565ed5d956570ff556524f10564bfa8856410daa563d01515631619f5624bcd455f8f0bf55f6afb955f1374a55ec86b955e24cb355c769c655c1314655be3e9055ba79fc55a8ddb35590e5e45590cdb5558e23fb556c6bac55634ead555c4faa555293775546dfb455414018553ed44b553cb10f552d04b354ebb63654e5a90354e1173754db326454d486ae54c81b5a54c32386548c9792548515175483a5d5547a10745476280d5474899154678c2e5453adcf544144c1542f662b54128b8b54109fe7540e85ad5404bc2753faa25953e724cd53d9b5c953d2d1d753bc3a995392c280538d38815388956b536a751e535ddbdb5359c36c5354d642535425e1532787285325cb395314d4655306c48e52f9ae8652df15e852d30c6b52cad3fe52ad2b67529e4f9f529351165284ae4a52830b32525b8a2b5251a1855246bb005242e1b552404549523c4f2c522e77a85213a836520a11535207a5b651cbb14351bd642351bac26451b9751051b5f1fa51aa4a095198bb82518ff9d251853f1e517efe2f517d556a515ed49c5158dd97514e3135514785f651440aa5513bc15951235a3c51233031511f7f97511bdb38510c26a75101d02750da6ed950c25b2550be73dc50babfaf50a748145086ca1050851c3b50745000507345e4506781a0503e5a2f50322f5150256911501ad4b05004bd324ff96b014ff302bb4fdaaf3c4fd54ef04fc38b7a4fb869ed4fa98c5c4f9df1144f950c4c4f8ff86c4f89bc4b4f85dbac4f70f8784f70a39a4f69ab3e4f647c194f48f9424f3479c94f3402254f09bf154f0746b74efb2b2a4ef1e5aa4eeb9f4f4ed260e04ecd99154ec484244ebdf3b64e89946a4e84eb0c4e83a3b64e6f442d4e6d2a364e60ae894e5798534e54c6744e377a384e2d0abb4e29c2744e1c1a844e17e0144e13aeee4dfb9cb34de623ab4dc3c49f4db864854da7395d4d9f2ea84d9c9a044d89ad244d79132a4d6ceb6c4d6650534d4767e84d448f634d445f694d3c65fc4d3882fe4d1f38f14d0c30954d05b9924d011b5d4d0028004cf376034ce060114cca29be4cc84a254cb0da174cad8f1a4ca09ec94c9d61df4c8612f84c76bc964c692dc74c56737f4c536a4a4c535f584c44a4474c43a6624c398b054c0ea3284c091ee94bf4f3954bea3ce84bcced6c4bcc0d4f4bc14a464bbfda514bb8b9f64baa09ef4ba246784b9ca71a4b82eadd4b82b9744b3fa6924b3dd2e44b3b34834b3ac3da4b39ea0f4b2671b84b20d36e4b1b56784afc95124af9f0bb4acc9dbc4ac2b2be4abddc5d4ab791c94ab4bf8e4ab4953a4ab25a954ab113904a8a767c4a69ee954a6402534a61a7f84a5eabcb4a55823e4a5060ad4a48bce14a38bc8f4a35c9354a311c7d4a1324014a01118c49f8f73c49e427a249e34c4b49d69e6049cf279b49b4ace2499928be496fa910496baf024925f2264921580548ff5dd448f7c25148f0e6eb48e5bec048dc00d748d580e548a56da548a479d148820e8f487d0798487a4f554874322948719bc94865f2fc4864950e486312c04861fabc485c22224857e1bf48539e2a483e77aa483e14974832b1284821f0484821ef0947f9cab647e1813947b90b8c47a021af47983a36478e95e2478a84ae477e43ca4775776047643f294762c86b4756e5ad4756d37c473c54ed472ebb374724517a471d571c47186e5f46ff976f46eb3a9146e6554a46dbb28f46d8ea5946c8acba46c6312546b71eae46ad83974696779c4694a7d7468bdecd467e9130466d592e46655c774652309e464cbad54648af784642f883463e82e94629c3714627f95a4614fe5d45e03e8045c9754a45c9192d45c375cf45b6a1da459efb2f457bb8d24567f683455a63fc4550777b453975774538ac7f452abd36451ece6745111ab5450fef9d450e96f0450d2d524500c09944fb744444f808df44f128e544b7c6c844acb7d54499ce76448c2969448b462e44873d1044783b8d446b793c446746c04464b561445b57f64458342644531a1a445099b24449738a44351970441ff9e9441e30ae440fe4b1440b408d43fdc80743f002b443dd011343d2443a43d091a943cafc3e43bf18c143a09870439e569c439b9830439b544643954fae4394d36d4387c3e3437f7fb543722f35435fb4b54324cb7b431b5a984319b9164314a540430d8e87430b8711430b639842e6dbc842dbe33c42d541f742cbb9a142baa5e142b1832442b007c442afc30342acd4d342a76897429ec538428c1b52428ab559427b242d4264f437425cb22742368b57422945424221d5b241e6765c41e05fb641c83fc841c6af8f41bc911e41a8e704418b0f46417cbef2417211c04161534a415aaa9e414ea950412df669412b3ab541259766411736984107420e4100120c40fff8d840f338ef40e55c2140e4182c40b22660409f66de407ff697407bfd5e40730a1c40722b974071ea7740599dcd405357104050e6194044908540337d35402357e3400eaf10400ac0353ffd6fba3ffc8ef13ff4279c3fdac67d3fcd45fb3fb5376f3fa704b43f9e3aa83f64c4373f01b3d03ef7178d3ee5d9d23ee46e433edf60ab3ed7f9cb3ebb00b93eafacd33ea317913e9facd93e9856963e8d07333e7f63473e7d4c083e2b28c83e1568cb3e03e5a83dfa33763dee2e493de1e6553dd671653dc123133db208623da72f443d8e4c603d792d693d5b0f373d58727a3d34798a3d3065603d2746a63d25de5f3d191f783d16cedf3d1173723d1096413d0b1d313cfe1c913cf670803ce573f43cdbacea3cd5d5be3cc093003cae6be73ca58d163ca2f7653c8c828a3c85fb843c8149f13c7f4b933c7aed423c58d4263c48cc633c3e43443c38dbe43c2e3d943c2990d93c28e9f03c1bc9d03c13639e3c13390f3c132dc03c0b276c3c085a563c075dba3bfb84d63bfa82f43bf0667c3bec83ea3bec7fba3be7d6c23bd3933f3bb416333bb1fadf3b9deeca3b8cf54a3b8afb6d3b7a0ac13b5d9aa83b3c72b53b345a133b34196f3b1d1e0a3b184e183af8894a3af007753aead53b3ae914453addc1cb3ad471c63ad362b53ad2ea953aa8fa913aa503993a8cd46c3a81f3293a7684383a60ca413a6041453a363ce43a1a2b073a0661de3a03da2639f99bae39e65fed39dc8fa439d5a0ea39cd7530399e7bf4399ab56c3997b9cb398e84b93988b5663986d8693984b6b73965403539235d273912372f3911c98939044ee038ef2eaa38ed889138c3beb438b1508c3892caaa388ac1d93889919d3878cacb386682a43857b6c638476d2e3816c3ed3812cb5f380aae8437f3a38e37f2d2b137e6824137da5a3437d5196337c57ebb37c21c7d37b0f56c37ac77513796c60937905b2a37903ce6378ed2b937886ac337875ec73783985537696c36374b934f373c9a5a3733999d3732fbfb372f869d372b3c77371a78683707019f3706b8b436f8287c36cd935536cb3f4236ca347e36c622ff36b5c9de36acb4463683175b367f9075366c555d36684123364460ae362fb8f136093c9b36050de3360311c535f10de335d9de3c35ca900d35bc5e8135b90da035b4de9735a46dfe35a2458c35899609357abd18357547d035750580356e880135650aa8355b256d353f9104352b09743526ade335137f5634f5b5ad34dea7b434d06ded34cf2ce134c1cf0534b853bf34b2f63a34aefd75348b966f347d4367346c6d64346013d2344dd7d3344b28cc3438cdf83437b4cb342f2bf834182a0e341703ee3411799c3407f31f33f3d16c33f2938633ec4ea133e71db733e70d1c33e1313933db070b33d2f8d333cbc88333cb902333c99b2133b1468433ae85cf339b7f413397888a3385699633826ddb3365e434335636493344d96a3317cf0b330a59f432ef3f6632ee87a932de2d9132d7e34032bba41932af95ad32abcaf232ab314732a50c69328ccd96327b9a413269efe33267122e32531a6d3251e09f324a4538324670323220dc14320ce43131f4b6bf31ee79e731d9c60e31c9de6631c7c45831c3c26631b5a05131b0237e31a0d328319f16d63189edbd317f0e96314d75cc314b525431369fe63131ab89312426e43112c78f310304f03101942e30f69d7430ee083530bb6af130b912a030ae299230668a1930482c9b3044bfd8301f7a6d30030ccd2ff840cc2fefa2b72fe4852d2fc15d2f2fbac0c92fb9a85e2fa3ab302f72508a2f5a96352f53e8a22f4a436a2f4398d12f4263182f3a2e762f2b30842f09a62b2f00af542efb910c2ed5b9722ecc666e2ec3476a2ebde0b72e904ad52e896f502e88c3382e807b8a2e71b42c2e6185c12e5e2e042e3fb83f2e35bcdb2e2e314f2e0b8fcf2d8482db2d72f6342d594dbd2d4eb1402d4ca7082d40e04b2d3563352d25b5f42d239c482d0862c52ce40d102cda0b862cd7c73c2cd76b1b2caf8e6c2c9fd4af2c8da5ab2c8d53642c89210e2c87cfcf2c6f53e22c661c7d2c64e6ad2c62249a2c6187d42c5f64cf2c541b442c4f4eef2c4e93172c4a26102c334ef02c30c1172c3089a92c0c26b22c060ce62c03332e2bf3bf162be8ca922bd1e0722bc9618f2bb9f3172b933fa72b8ce1b32b73f4272b7101022b6316c52b4949a02b4945952b4157b22b3e0ad32b3753662b236c012ae20d402ac7b1532ac71f582abbae982aa89e0e2aa030872a8dd8092a851b0d2a8137522a791f242a4e6f772a47c3ae2a468a042a45d42c2a439a1c2a3ddfc02a2b7c092a0cd85629ed07b829d37a1229cf69f429c76aed29bdc33e29a7fd6029a1dfd72999afc4298a2a2a2986d079297841312976944629729d27294420742943dbcf293d08e92939a8f0292bde53291c76cb290f8f8229070b2228fecbd128fbaf8828fadc9528f5b7a828f4002d28a413fd289b46e8288dcc99286783492861c3452855b820284089562822346c281dfe812814f43d2803a6ec2802d77527ead67827e41be027dd635827c9176527aa6b4f279d464927991faa27921e2e277f0491276305812761e6802732302f272acd3b2720752f271dacf926fc199e26f63a6a26f06e9826e3b48026e2ad6b26cc775026b1a4f626a94dcd26954c21269518f72670b4772654ede62642a7e02637f18b262e8ee9262c812b25f1d40025f0621625d750fc25cef33825c9729625aef9c825abcecd2594f70e2588b490257f82e1257ee696257178b7256b7aac2567e29525639107255ff0c9255c292c253b4a342534de3c250b19b22505190a24ec97c624e958a224def14824ce6a3c24c0a34524b4b1b224a5e83424a40e5b24718c2c246dcecc245dec4c245a0fa72456e05b24556406244434d7243eba922437decf2434debf24322b02242524e3242122ea241ce346240901992408b4e22405491023ef02a323de8caa23db456223d0554b23c264a323c19d0a23bc101c23baf806235cb9772352aea7235049b1234c8a07234c516b233ab370232226022315d5672312fdb0230d7a812306fb6b22f54be722de44fd22c8995f22c56dae22b9e40922b440de22aeeddb229ab17f229a23a3228db4a0228646f2228471e222837f13227cab11226d2e9c2255f0322255d37a2236542422322f982220f11122099bf021e24cb621dd3e3721d1cfa221c6f37421c6b22421a0e7c821a0981a219bb0222193fa952183356c21727a47216e1e1e216557c12154349a2143dfc2213658ce20ed9d0e20e711a120d30acf20cfe2d020c3e57520b3cf4520af0c6720a7303220986b2420898adb20783fd5205b850c2059e56d20593bc420476e10202f6d6d202789b32022543e200a3896200693611ff900ad1ff1a9cd1ff18a721fe87dcf1fe719bc1fda02741fd409b91fd2f0731fc5bef61fc17dce1fbf83e11fbcc25c1fae5b2b1fa738681f8c238b1f75010c1f6604b01f62f07c1f5f428a1f41f5fd1f3f9fc91f348e3c1eeeab031ed66b631ed1c9d31ec8ec651eaeec331e96308c1e8d288e1e6238791e2ace701e14cbf81e13f7621e05d0221e0322f31e0012ef1df54a4e1de7eca41de539bf1d986d661d92fbaf1d8da9d81d89c9041d88fad81d80b5471d806c9e1d79d2fa1d796d161d71396a1d6daeab1d58f5691d52f1df1d1e618b1d1e378a1d1e08661d1ce8a11d0251341cf7a9611ce8e5001cde70901cc08d821cba665d1cad91761cac7c201ca98b591c8c5af11c7d9e841c7a4b0c1c76d3fc1c6f3e321c6a02801c65e6281c60bcaa1c5af8201c56a4911c4ccf6c1c46a5af1c3f0dd01c2cd5f21c26c67d1c1036401c0fe3b61bfe3be61bf146871be6543e1be637d11bda5eed1bc0b56d1b93cad01b8dadee1b70c7dd1b6624171b5989861b4ab29b1b3807eb1b3048741b28bca31b223b9e1b19c6c81b04c3fb1afe49471afc60e81af74d131aa4bbd81a9c4b5c1a9bd9ad1a92f98c1a82df921a7f1ac31a79c5ba1a6e35c41a53c6551a2b46391a10b9a419e969ba19d227ce19d218aa19c68fc819a82363198adc4d196dd8b2196a72d91960b883195e9fe9195067d31945a46a19447916192134ed191be2cc1917a2b91912681118f3d0aa18ea523e18dd65f818d5673818ce656218b3138218a90f3618a4a2931896cdee18938e12188a041c1888791f1887b6db18671b0b185d3bbf185c7686185a783f184fd272183e73f9183d88741820e357181f1cd4180dbdef180413da17ead62e17e36ca217dd0e9017db943f17d6cb5017cc94a317c1e04a17b78ffc17995406178c222f17868692177885ea1775e68617735c3f176c8fd1175a07a517564e3b173c5d611731a7ca172de603171437e717128f6c16fbcadf16dcc41616c0246116bcb87a167c18f2166fa164165887c6164fba38163c5c8d163012b6161b63c61614c577160fdfc0160fb113160b2f4d15ef76e415d61dfb15c12f3615bdb6be15b9fb2915b8782d159ee30d158ac397155d8941155d02d31547bbf0153995fa15343010152882361523e4e6150a6cdb1502c91514fffad814ede70814d8ffc014c0ec4014b070ba149230ff147f4ff9146a84701465186e141ffb72141ed447141c1b0c140715b014007a1c13bde2df139e3cfb139772381383b1eb136ca8db13695f06134675f41345ddbd13411a43131d8a9d13149af2130eb7e61308dcb613062a4f12de630e12d54cd712d48fb012ca4b3712c4639412bdd29112bd8d2312aa8c0212a3c62a127f973612754337127280fa1263f1291263ecc212628ef71255af86121666e1120e7efa120e31631205c7c7120532e711fe677f11fba15111fa11ff11f591f411edd8be11ce5c4b11bd150511b22dfe11aeaedf11a53126119497c4119152c9118b4391118635251184a765117f3aa4117eff86115e1eb1115822e2114cb59811414e0e114090e7113f80ec113d4829113b6d3b110675a111001dcb10e9fa4110c20581109c6d721095fa4410945921106fdeba106215331059c47f10526a391035928c1030eb680fed55310fe009a60fdec6c20fd6a7d70fcbf67e0fbf19280f8a71790f81de280f4ff2740f472dd80f4587430f16a3040f13d2910f1310d60f0df77c0f024d8d0ef415130ec8b5200eb303fe0eb06a690e9a237f0e8d5dff0e60dc9e0e5fbb9c0e589f190e51c6ed0e4f07fb0e47b6850e2d69fb0e25ea900e25b5000e0cc4080e0a591c0def68800ded7ee00de9fba50de711b70ddabece0dcc53f10dc6d1500dc32cee0da87a190da737330da2e9810da100620d773fdc0d746aa30d5f71e20d4564c00d355b670d1523040d06645a0d02fa950cee30260cec57a60ce9076b0ce5e9990cc2b8c70cb733440ca9a94d0ca7449d0c96ed0d0c944e670c90752c0c8de5580c84be560c7b8f020c77a1ab0c6d940b0c578e520c49b7810c4385a30c3e864c0c34a9bb0c22aa100c1ddaa60bd5dfcd0bc856240ba3d10c0ba2fa750b7a5e6a0b7872260b6d37cb0b653e2a0b5b27a20b5730fe0b54eaaa0b3949200b36f5260b31c8800b30df230b0a29360af3e91c0af281e40abb58a60ab6bf970ab306020aaf39310aa0cc690a96227e0a84cf9e0a8373220a60faad0a5ef0cf0a56e5450a45ef650a41a3550a3013170a2c67ea0a0a93500a03f30509ef5a5409dad28209d8378609c67acf09acd99909a0d753098b22660971922f0938917a093162d8092cfd2508fd77f308e9043108e15bbf08dcb40008be656208bd267e08a7e18c089ee2dc08953aaa088b8298087787b108701b450862469e0832f749080a460e080031d907f6826a07f5a9ac07f4f77e07de388507ce8e9407b87ed007a48e2f07a2c20c07a1b8e807a037ff0797d001078455cc0776971e075d3a9f07506622074d04d70749b7b80732897407246c2007221b400720f8b80714202f070dbd7f06faf88f06f320bb06d1912406b4279d06b16aee064dbc1205fa369105f64f5105f4399505eed78505e83e8405e658e005e5d1fb05e247ea05ceb6aa05b7550305b03d4c059427520590d8a4058c137205889c1005462515050434f904d41d7d04c5ef6c04aef25504ac891e04a3bde40498a8d2048f0dee047d0e17047238c5046a8e3f043b9c2f043a1ef1043935f704351d27042e368b041e53e8041d4d36040bf0c703fa70db03ea369903e91c5303dfc13203dc015003b7855003b59d8603ac7993039766ec03946e4d037ae06e03788fa103698cbc0363ecb2035e027b03585a3303579b510356110e0352a08d0337e82303367f28032a0c4c0326e28a03187dea031541bf030a304e03010e610300ef4e02d2a015029f739d0290d8c7027f848c0276e703025f75380238fc8902382b020237eeb4022850d8020fc3f801f52c2101e7298501db01dc01cd786201c9829801c7931601b956a401ad2b9801aab92001a906c00198ea1f017d107a016c1d130162e3b5012f78bc012ec10b012c1c8901193bd201188d8a01058e6d00f0372700cbd84c0097b4a30091f5580079d4e6007704ae0065415e0062e3d0005f6f6d002a768e0026d10700185f3c0004ad4f
  | 7 => 0xfff455fdffee679affebfb03ffa5e60cff8983acff56719fff2b9edeff24c172fefe5e58feda9395fed1b37cfea23414fe82fcc3fe6c899ffe243eb9fdf45fe1fdf2f416fd92aec9fd87793dfd51babdfd208e4efca95b3bfc972b43fc261edbfc205899fc1f281afbaa1ffefb95d44dfb8448e6fb59732ffb279675fb013b0dfad62a9bfad20896faa4279efa621a40fa557c3ffa51900efa0a54cbf9d2b7ebf9b3e3f0f997c5d5f971cc46f931135bf93022bff92b53c9f8fd2c1af8f3390df8b8606af8b41ffaf8a53618f8952729f8718764f83afde3f831dfb1f81e5fb9f7e77838f7d3eefff7c8e378f7c2cfcef7b4e81ef7af5628f7a62fddf791cf96f74add67f71281dbf7104e73f706b8d5f6f9f5a8f6f5d3aaf6ed17fef691eec2f64ff1e8f60d1e83f5e12bfcf5d457c0f5cdc054f5a1a0c8f593016df553521ef545e4f2f53f6f33f50f34d1f4f3bff7f497173ff461be26f4198f49f3d61d45f3c00400f3b9e4e6f3a0d437f3705ff5f3595d8df3477fb6f2c996ecf290dc60f268984bf2662ba8f2136ee4f1e7a153f1e4cfe7f1c2d5eff1be6dfef16517caf133e7b4f12adb6ef12320eaf0e8c34bf0d91bbcf0a0a680f057b013f02060c6f01b18d7efbf4395efb6cc1cef716756ef6d455def58952cef1f5c51ef124964ef0cd377eeeacc13eecef59beec69aa1ee929b77ee8a06e0ee4fe541ee438d25ee37e6eaee342b1bee23d8cbedd6495dedcf50ebed8f0a98ed8a275bed7dc586ed7308dced445611ed43c31fed2be4d3ed21e06eecf38559ece849a8ecb706bbec9b8629ec70fbd0ec56b02dec1f969aebf582e3ebe054dfeb9bf399eb835765eb71085deb60c1e5eb467aebeb1a5b2aeafe79ceeaf02ac2eaaafa18ea81fc75ea7584d7ea7350c0ea7073ebea54d396ea4ef3fdea42c4c4e986410de97a810de951dae8e94d0ba3e94195a6e91e5ab3e9124bf2e8db34f1e8c0b4a8e8ba89dfe8793a30e818b7eee816c86ce80c7b82e802ce08e7f9cddfe7db33d3e7946eb5e78966e1e783669ae7502c30e75025dae72e4e50e719499de711dbade7060eefe700dd11e6bc499ce6b2faf9e691a912e6862331e680e7c7e67edd5ee5f01569e5b03915e59341b2e579b8ace4f1696fe4dc97e0e4d531fde4d01ccce4ce8d14e4c02099e4bfec47e47df892e476396fe471f0bee4564474e4554e9be413c218e3f13c2ee3e20018e3de7b71e3de4c87e3d765b8e39b8236e39a9104e387108ae37ffa5ce3757f38e3738fd6e36b1632e362b281e35bf1e8e33e2ca0e3348547e2fd80c7e2dfad91e2afce72e29f0d7ee26dd5cfe233fd2be1f79b5be1efca44e1bd1719e1a389f8e16b7bfee164f3a0e1213df1e110561be1034ab4e0e52720e0e385a7e0c01741e0b6e7f3e0a7f080e0990d9ce0659adce05ba323e04fb165e0345e6ae0070850dfeb4e5edfdc00d2dfc62b09dfb3bb5adfb1d4e1df79ae81df0d05abdf017a7edefb0064dedbad5fde94d9b5de8a61a3de855cf6de7e2afbde6f4cacde493415de3474afde3334caddf57916ddc23620ddbcca59dd92931ddd7aa84add6e0cfbdd1ede2ddd0ecab9dd024731dcc146d3dcad4f2fdcaaa4fddca2be13dc9e978bdc8f8f8bdc1c0e02dc0f6770dc0cb14fdbfd2173dbc8ce10dbc4f9a2dbc2e946dba98303db614c23db5b9737db58cbfedb497773db1c358bdaadff7ddaa6e70eda769337da6be213da4e92c4d9d947d9d9c16dbfd99be7d6d98879e9d9834e28d974913bd8d17927d89d03aed8947102d88db01dd8864723d84ecd7fd841b893d7e39bf9d7df03aed7d5f5a1d7c51359d788a080d77b49a6d72b0325d720f3c4d6f99708d6edf0cdd6d0150bd6c6f6ead6abe271d64bd55fd62f7f9fd6066523d604cc2cd5f98392d5f01114d5cfce73d5cbbc58d5949c8fd55b8765d4d6d7d6d4b096a4d4ab8523d474f075d4653db2d451e44fd42d79cbd4177dead3f1b8bed3e9aa3fd3e2d398d3db5450d3d6a3c7d3bfc1acd3b87502d39f636cd3617b95d3380658d32da019d31cd9e3d30a20a2d2f3b27cd2e81ed4d2cf4caad2be6987d24a32a4d23d521fd2308af0d1f6e6a6d1d82065d1b1445fd1adf736d1aae299d18250bed17cbc8cd17cbab7d176be8bd14d3c7ad13d590bd13c1442d0e06b26d0b5f553d0ac9ff7d0913db6d087adecd0838ca6d0785626d02cb16ad02abc18d0263205d0123da7cfc7e590cf871304cf7cd2a0cf39f524cf12ab17cf084759cef9112bce7323c3ce5e8746ce5a14c1ce400e77ce2df851ce08614acd8885bfcd650141cd5616aacd0f144dcd09f158cce5c9d5ccd959f8cc95928ecc700fd7cc6ade51cc61eb48cc5fdc6dcc5773a3cc55b72fcc5547e8cc18ff37cbeb539ecb23dfb2caea070ecabb7546cab21528ca9a8f7bca7a9d8dca63e01bca1c2876ca104572ca0dbff9ca044807c9f6d529c9f64e5cc9f60d8dc8f33a36c8874825c8755b2ec86749f7c84815b0c7e5f7ebc7cfc9cac7871737c6e834edc6d4836ec6a4159ac69b02a3c687dee5c6784003c617ef2fc6131ea8c60fa581c60e0f4ac5f9bf59c5e90910c5d5338dc5c8906bc5bd29a6c5af3e49c5aab4a9c5850e1ec5812ecfc56c31c2c550fe2bc52f3cabc502e29fc4c2bb32c4aa6e11c45fac9dc4576280c4410cc2c408c847c4075f19c3c9ffa7c3c60714c37c0d71c339e0f9c314a00fc29a3a42c2011921c1e47259c1cbe9d0c1c2be72c1b49cf8c1a9ec48c1a91c99c175d031c156c960c14a7ae5c1450332c1197944c1179eb4c0fe5957c0e2001cc0db248ec099a5dcc096efbbc0964bc4c08b36cdc0858237c0470565c01babb3bfaceacabfac1d60bfa673f7bf861eeebf5e7de1bf251bf4beecdd45bedd98afbed1eb1abea2852ebe92ed09be199800bded4ab5bdd87feebdcb216fbdbcef48bd561b48bd11d49ebd0128dcbce383aebca6b75ebc9915e0bc7f2a9fbc7120cbbc34aa7dbc190287bbf051c9bbadfb8abba4ecd5bb782f39bb6369a0bb003c87bae3deb2ba9394abba9222ddba67e61aba64a84bba4a6d9cba39cac2ba30be23ba2a124dba0e7fdcba0d534db9fe7f50b9fd2969b9929aefb961cc5bb90fc67ab906a69fb89354c0b883ccefb845345ab7f5d4f9b7c20d0bb76e99c3b76b9e65b7538217b749b0d4b742871db7376231b6b1d200b64bc1e5b63f2971b62152a7b60c208db5ea6c1fb5c51e30b5bce132b59c53e5b597ed15b58cb845b585a2f5b583b531b54a0db0b547a2deb5394071b5316f5ab4fddb2db4f782e5b4e14000b4befcaab4a3aa56b45d5784b452d85eb45223fcb43b50a7b42451d7b401f4bdb39d5ad0b3890e3db37e0e6ab3725b9fb33e9d0eb336a685b33699d0b32063feb2eed6aeb2954db4b2821374b277e568b2676dafb25ffefbb2347702b212c42bb2122fbfb1e0a7c1b1cc06b9b12a51d2b1216007b0f65025b0dbb8bfb09c01ceb09a51c3b06793a2b06297ecb0542659b0251a83afd9e631afd13c00afbf71aaafb3847cafae1e1eaf8845dcaf8087b9af79f83daf510c86af2b93c5af290b94aef3dbc1aeb8e321ae9a9730ae7cfd4cae63dbcbae60be8cae5ddaa1ae56331fae3738b2adf53314ad7c1c7dad6d8ca7ad298971ad223547ad2073bcacfcede6acf716a5ace820b1acd9c080ac9fb072ac87f589ac43ea3cac36ce24ac2d440dac051f60abf7fbf0abd5a67babcba449abb35378abb296e4ab863166ab7d04d1ab7377a8ab330b44aab7135eaab2472baab1284faaa8d6e0aa81f3b3aa2f95e3a9dadc25a9cf8327a98ec1cea98bfe8da9865cffa9817b2ca96ce7dea96686eea94cf99ea94346dba93f47e9a9197351a90c6972a8ba419ba89237bfa88abb74a8899f01a8412ec2a83972b0a81da370a7eb0faba7e22804a7e1463da7b1ce83a791b461a78cf5a6a7573552a7097a79a6f9a71da6bd254ea6b64afda68d6472a60358e9a5e70a75a5d4d039a5d4b951a5b732bfa596d770a591e0eca57dc92da569151aa5611867a5607d10a522f97ca4e6c02ba4c13263a4b9b2bfa4372936a420ecdea3f52cf0a3c188e3a390ec00a383a01aa33143ada32fa234a3183a25a3098aa6a2fcc148a2f9a96aa2c47092a26c81efa2686647a25e6dc0a22b1b62a21e9723a2193caca216def7a1d407d8a194a450a17c0a95a1546f92a10ae8d3a0e97f07a0af9dc7a0a16257a074f920a019f581a00a7d44a002571a9ff0a6a79fed6c149fe7d8499fd62ed99fd44a6d9fc0c0829f8a7af39f76a16c9f6e1d1e9f63159c9f503e979f4309059f36da429efa3a2f9ecdde099eba12539eb450b99e9efd5c9e9c56719e76f4059e6584c89e4df6f89e4752ec9e3a71d39e1766459e107d4a9e00aad29df453a39ddc932f9dd7f73d9d8dc7ed9d7536ce9d57af419d3c81f09ceeddb69ce8b6a69ccbbb3b9cb7fea09caa32929ca084949c86fb259c70d1949c5b55e89c3f18209c041eef9c029dd59bd8563f9bd458c59bd1b6439bc44c959b6926489b5066979b4be63b9b4240a49b2d1ccf9b1f2c129b1e89da9b04da619ad145a79acbf5719ac05b979a965ef99a89d2889a66b72d9a36f6bb9a1dd6939a1dd1be99e05bb599ad85f599966bf59986a2cb9982d80b992c151398fa500a98ee155598ed29d098d2fab998cf97fe98aa22c598905c069865e6449860fc9d985b452d9827993c9804604897df157797c9ab4497a22e3897859f11975fef38975bf07697302663971fde23971da17d9714124e96e39afa96e03ccb96c10d0296647dec964aab5995e8177495b516c395a646ca953173c29526403a94bee51294a99d009491d25d948f93a5948c1ffb9468a0c794385bba9412b94c93b5d23193a5ea34939bd20193756ee2936d1d41936b299493354775932c423c92f7df0592e75b1192d9222092cd23dd92c2b87792a7a38092a35bbb929d1d5e9279eb5c926888d6921f55bb91ee524091ac73b39181551191701e0c911110fd9105d44f90d2f212907ef1f8906dce239047be4490200b52900e0cf6900d302c8ff796408fd5e3058fbd07288f548c5f8f472a248f051bc88f01e4568ef28cf98ec277e78e8ada1c8e66c05d8e59c1938e5677ce8e4ba69e8e41e19d8e25c25b8e01c99a8dd7380a8dcb32e38d98d9d58d97a8378d77f1018d6ffdb48d5193a38d463aa58d1ae87f8d0cf8298cefd7b08cc3b11c8c7792c68c4d379c8c1a831d8c03ec958b929e3e8b8460e18b5390628b2647a18ab03ed98aa39f658a82a9e58a740d1b8a41712b8a3214788a2c66be8a2115dc89d333c4899f88ea8972c8ca89696379895a4363894dc5a3892dea3d891a201e88fa2d9a88f4d3f788dee72688ac570588a0bfd6885d77a98824911688211ee7881fe1cc87f912e887f5b60d87e8e8f78761319f87561c2387259b618720d7338705e103869cdebb868b4efd8626be5785baa79285a4e79985a0be0f8597c5d3857874aa855d7e8b85287f89851c441084f26be284b1b5b484ac88e584a577b3847eacd0847e12478473b37584308ee684003c6483dda6e483c1601c83801368837d1909837b6f8082ed58ea82d79c4582addcea8299277482958de98293af778281958382744f44824f182b8243583c822861ae81a0cda0817f9d26817a2b95814665e981423d0c810d617a8092e76e808370f6805d3a3a805337f8805334048038bbbb803010e6802eb61e800129627f996b937f7aa71f7f729fa37f654e9c7f5c36867f486dc17f3f884f7f3778a27f1f993a7f1b6f2a7f1b511a7f0e8e117ee5326d7ede412b7ed203207ed10d787ecf4d9c7ec4eba47e563d0e7e43c8437e29d6a67e1de6cf7defe1f17de77da57dbd15617d9f525e7d98f0aa7d8c1ade7d83570c7d78b70c7d6b73927d5f94647d5f584d7d58070a7d1bf4897d11283d7c8e9eb47c5c71d97c297c5b7c24ef467c20da437c2071037bfb23b87be2e0ea7bbe058c7bb191087bade8e87b9e50ba7b960ceb7b8c0b087b69a2e87b3807c87b2fed377b1a06547aa95a6779f537dc79ea253179e5b92679a3b43c795d65b9795d4983792daa24790cb41678fb120678f8d7d578d130cc78b4012c78a830b6789fd0467855a32a784bec9578420f6a780889db77bf85e1773e2dde77389a2a7714ab29770d8b2a76fe68a276bb987976981880763bd13d75ff211775d0f26275a189047582d1b9752d8bdd752ae68874fee40974fdaa8c74ddc07d74ce300174c1a26974b95fdb749aed0b7484757f747a06727439bd8a7429bf0273e1df6b73dd14d273ca9cc473c5ed9173bde7a873aad19d738c9712735975de72e81e5b725df25872535dc87252dcac7223a0ac72104d4671cf0c6871b2a63b7135f8b97115400370d51b4970cbb27e70bfcaf370af7bbf70ac66aa70993665705ade2b704f0e506ff9a3b66fcb197f6fc9d4636fbb0e846f5ac4396f38935b6f0955bc6eda9c5f6ebc52e46eac73966ea56a526e7896aa6e6cf6136e6559e46e583b5b6e3fee3a6e2295f16e1b34706dd24df36dad87cb6da8cbf66d7baf336d69d65e6d4db3666d34265d6d2afe426d26c7556c3179636c0d32d06bc90c026b95c8d86b8e3e506b6867dd6b6678326b3e477e6b2a8ae36b1681926b0630b66adffb0e6ac80aea6aa4a1f16a8d3c576a8888866a7147a56a6df1a66a5a0da66a4477616a10bd4369ff33d769f9b9ab6997ba176995376369897082698037e0697caa4e6913441d690941db68f53b2568bc7d8b6892af3968905e0168879339687bb0d0684f757668331f8868201238680c6a6f67f9b79f67d9bd0967a0776c6769f4a16767dd5a67272d82672158a7671dede3671002c066e9e7ff66e8005e6681795e66744be3665bafb96616c17b65e6e36f65c732206566068365504ffc64e56aa464d458a264a2cada6495bcb0647fa7586454cc76644fc8dc6427a30663f3717363f1cd7a63c5d2f963c1b70e639c42076397b1dc63882704636f70d96339a50e6317747a62e806a362dabaa2625be9eb6228bc7e61f5cc0561f2353561c2bdf961a632f56173e061612f6d79612d38f861042d2460ceb1ea60b6cec060b5305b60aaaf6f60960344608562246059da2b6038275460373b005fe9f7835fb8dd975fa1a0b65f7289515f2a655b5f24a0665efba0da5e8446245e7098f65e5b4eb65e3ff0ef5e3741685e2c23485e106c165e07d9fb5de34bbe5db6cc915d8550725d73b98e5d6bef5a5d5f41fb5d50f6ee5d14e8905ce7af505ccbc23d5caced915c85ad465c836b945c8205265c80a6a75c4af5d35bc86c4a5bb1a7a15b8d74c25b45f1a55b45d6e55b431f065b0c05d75afad8795adca8a05acb7e1f5a88f2e55a87381f5a37ae7d5a3181f759ef899359dede8c59daa8cf59d66e6859b524f459a267fa59814606596bfab059586e6d592c6aa858e0c21d58a4a0bb587fde46584a535a5844e77f583b26865832a56b5827bc5f57f19c8b57e3e179578cac6157725cc7576f90d6575fa4a1575f3004575b7435573e36e6572a15145714dad556dd1b18568c96ce56684250565ed5d9562a2c815624bcd4561f5e155606a96655d3004755b92e9f5536a516551137f754e4cd2554c33cb354c1c7795415b4715404bc2753d00ace53bc3a9953721a6e53650350536053a6535e67a35347543952e30bdf52e279c752df15e852d17bb752b84e09529346b8525c8c5f5254dad85239fd92522e151e51c697df51a0de37517efe2f516c8cd8514905715136898950fdcc2050f0557450e2896650e0a954509d5d975076bf3f503924c74ff96b014fcdab7f4fa1c6104f4cb2e84f33714c4f0681a04efb2b2a4eef8dfe4eef50ae4ed7b2014ea66a314e83f8174e78a8a04e4e57924e10191c4dff40044de623ab4da88f7b4d9380474d50df364d4767e84d2029f64d02d6574cd9b3e24c9b32ee4c8821074c7ff9594c468ef84c385c664c2b968c4c0b7ced4bf2109e4bea3ce84bc62cf44b951ee94b224e7a4b13f2554aee31384ab4953a4ab0854d4a678d934a61c5284a5d8cc04a5060ad4a48201a4a2ca4f04a20752b4a0bac0d49dd5e1949750f6e492391b448e5bec048a1aa1848820e8f487bbad34817e6ec48041934480308bd47d08b5047b9cf8147b90b8c47b1aabd47983a3647945688471f871d46e5800846be78d846b8a197466fec77464d7ec9464cfc65463c207c462e32804629c37145e03e804550f3fa453975774533fa69452abd36450fef9d4500c099448b462e44437ea54435197043d7b4f5439b983043910e1943504cc0431d8cf34314a540430ffd3a430e849042c3371142b183244296da374290341a428b4dcf4220903341eefd1941db355a41bbba1c41b3867941ac1b55418fca49415aaa9e415a033c413d122a41399c4e413332084113f30940e71d4e40e55c2140c7ae6c40be13c1408f587c402d3ed84023a50f401539e7400ec7f7400780ff3f8bed8c3f8858b13f78bdb13f2208023ebda1443e9facd93e6a6b4c3e2d9ac73e25132c3dbaf1bb3d9fde7b3d7690753d1928983cad87243c9687aa3c7bdaf73c4ae6f13c48cc633c44da363c0b276c3bdd99983b911a8c3b717bbe3b6a28dd3b5a98f73af3c3443af007753ae914453ad2ea953aa8fa913aa0cc923a9a3fce3a819b053a6edf9e3a636ac439fe502839faf35239f1951a39dd6ae43984b6b7397edd2d396f0b91396403bd38fe837138f50c2638ef2eaa38ac34a53857b6c638476d2e38467905380d219e37fbfcc537c235f237bb4284377bce1e3770b35d3732f21736d35fd436c622ff36c201b9367d5fc4367989923650d64b364c494c361bbff036050de335ee5ef435d944b2354d97c23526ade3351acb323504630f349056d7346c6d64346013d2344b28cc34141515341295a4340da1143407223f33da824d33d0155c33cdb80733c794a133b411ca3357f6e733319cc6331d97763317cf0b330b9eb932bb0f6c32a41f78327c976332531a6d32385f3c31f3d5db31d9c60e31c7c45831b0529731582d52310d410530d2a81030b912a030929c0430747b543064fe7f30354a3c3034a2da2fe63fbc2fe377862fdb07102fa24e0a2f6912f12f29b2292ebff5d02e88c3382e82d2ec2e295b942e01fea32dea044c2d6855dc2d2280d22d0c78a42cf934c02cf6d2672cecbe322ce7467f2cda10932cc62cdc2c8eaecf2c87cfcf2c4349f82c2d7a1a2c24afc82c16143e2c060ce62be80e932bc383312bbde1d72ba342382b4157b22b3753662b368b662b1a16172adfc84b2ab401dd2a71c3ff2a47c3ae2a45d42c2a40c25e29cf69f429c3b3e329be38d529bbdb4d29a07aef29839a2f297e921a29678d7b294fd7112943dbcf293e0a622938f28b28c88da928b02cf5287f26262843236a282452d62803a6ec27fae98e27e8e7d827dd635827c91765279794602720752f271dacf926fddfaf26f03c7e26da362026a27fd426954c21268bb49c263ff9fd262b874a262871f6262069bb260d91b525e4e90a25bd707425aaebe825a0c29d257f82e1257178b72563910725504d5c25436911253003c4251b8fec24fb324a24d1621c24990663242785a1242122ea23f39f6a23a29835235049b1233453bc22de44fd22bf2f5122837f132283586a227cab112255d37a222ec6dc2227a995220aa4c72200cee121f26ea921ae63da21ab160921a2826c21627b32212efb9221033f8420e4e76120c3e57520a8aecd20783fd52066f7ac204dc09f1ff416f01fad2b471f93b23e1f348e3c1f3369a71f060efe1f02532f1ed1c9d31e6b08021e4037c21e3a79491e2a421f1db5debc1d986d661d80a79e1d4198af1d293dd71cfe7c8e1ceea5e01c87cc4a1c7d9e841c46a5af1c3e451b1c0fe3b61bb2b76b1b84b4871b626f6d1b59af7b1b5989861b50616b1b21eb331b19c6c81ad9df4c1acae8221a79c5ba1a54266b1a3cda7d1a2591711a1ebdd41a1bf7501a11f30419c34ae819bbf96b19863c4119716d31196b688719287576192134ed192073ca18d0190318b7a0cc18a6bd5f189959f218945545187b1a8d185d3bbf1846a309181f1cd418040b6517e79bb117e003c117a20d77179f4186179a3f3d178acc93178983fd1767ce1c1735f125171437e716a828e6169d580e16996355168e8689163a4979161e5fbf160fb11315fb14cd15df96f015bdb6be15af3ea315aa30451571c674156f73da156bd3e31543510c152b2dda14f2ed5314ef3ceb14aeacbf14a1d445149c4fb4143e30a5143920ee142fca1e13ef530d13ebeb4913d01ffa13ac01ba1383b975133bfde3132517c1131ec5ce13094c6c13062a4f12f6cc4112ebe7c712de630e129ec20412754337127442b81271e530122ae94f12039a5c11e4f59f11bd1505119152c9118d2ede11894dc2118110d31159760c113b6d3b11001dcb10fce91c1047223c0fd6a7d70fcd36e10fcc699a0fcb961e0facd7740f52df730ef415130ede7bd90ed012980eb80f300e8fbaf30e47e1e90e47b6850e4040540deb49f40dd5559e0dc892a60dbc8baa0db922440dac69710d8673ef0d7bc9080d52cc150cdad9630ca9a94d0c7da7020c1573f00bcffadb0baab39b0b942ba20b7872260b7267e10b5c255a0b583e220b19f06a0ae118680aa353af0a998df50a972cad0a2c67ea0a07c81509edcf7309e9715c09d6dddf09bd05360971922f09629916093aa26609177a1b08e9043108e8303508dec53d08dce5f508da488508d7c32a08be656208b1c595085a41ed07f4916d07e6bd6907da881d07a48e2f07a2c20c0793d8e506f9bc7206f320bb06f2a9e406e6771706ca430906c7012f06af4a6106a28b4e065974210637ad45062cc0d805eed78505e83e8405df47ba057e213d056926270538af420532d80105027e4104ec15d504ac891e046e7d1c042465ef041d4d360408299103fab7b603fa70db03eef75303b4de4e03788fa1035c083f0352a08d031b46d103185ab8030a69bc030a304e02e5e9bb02cacccd029f739d0296f9f90287f56702769eaa0248815102110068020b448301c793160198ea1f018a5b4e0188bafa017d107a0162e3b5014c5c130107dcf000bdd1170079d4e600110ae7000f696e
  | 8 => 0xffebfb03f3595d8def58952cee342b1beb9bf399de8a61a3dc0f6770db1c358bd6edf0cdcfc7e590cb23dfb2c4c2bb32c14a7ae5bb003c87b60c208db09c01ceacf716a5a9cf8327a94cf99ea5b732bf9cb7fea08a3214787bade8e872e81e5b6dd24df3690941db684f757661c2bdf95d50f6ee57725cc7565ed5d953bc3a994629c37145397577415aaa9e36c622ff3317cf0b30b912a02b4157b22a45d42c2720752f25639107235049b120783fd51ed1c9d31c7d9e84181f1cd40ca9a94d030a304e
  | 9 => 0x72e81e5b
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x333000000033000000a203
  | 3 => 0x1322400002b20400000431000000173000002322400001d23400000634000003834100001b20400001922400000f20400000422400001930300006a21400001534000001134200000c34000004c313000001330000001b3000007260300001320400005920400004334000003a22000004d214000049214000001000
  | 4 => 0x552310000cc34200033435100006334300015920300002b3130001aa3340000d521400012820400028d21500059c3520001563500004993140001cc31400016923000048531400009f32000030f6130004853510002e63320001d43500004c93510000e03420000632050002393430002763510001283130001753020001e53510000d06020000b73230002e63510000212030000d06230000c92140000633130003273510000583520000f830300025235100052a35000043c2050000433120001103510000a721400008520400029f3510002393530001833510003b43210003802350003592050001757020000513310000243510004f030300029f34100013535100068e2520001482410001fe2230001ed33000050a2210002922140000a735000002b30400015a3310003ef34000008535100026c2250000b920100009f3500000523510001403400004eb6200004232030001e023400054735100008522100000220200044e2250003b33430006473500000d07210004f622300005232000034a2030001d52040002ec34300025c3410002533410004873030001833410001552310001dd20100022d3410000b92150000b32140004e13210000c92150002592140000d12210000523100000f831200030f7400004893020002d02010001df3320000f3332000590a1200000222400021b3420001a23430003383510004113210001552430001a23140002252150000152100002912040001a32030001a320200044e3310000d000000005222300003230100039e3310007bc35000021620400010b2030001e320400006f35100016923500025735100009633000029d23100074123100028d2320000de3420002af3140000d0202000194234
  | 5 => 0xcc03600007d82400007442040007092500008f92410004d52010000cd31400118c35000002036000004134000029323000034f2150009962530000a43300005cc210000bd03610008003600000322020008bb2600004d8361000007a020006233140000fa221001036360000bae20600058435000000c10000108e60200022620500015e3410000f93430008bd2410002822400008f7321000057332000e89261000eab2040001d53400010b33500001b03510000443320001a7331000f562050000f532100048f31400006d352000004303000c6c31500069935300074634000018e351000d9f21600096136000012c2500009352630003bc203000b503610002ed2040010e8260000e8f23000022d3310004a8331000060243000e232620002322250006c53600002db204000b3036100046633500120e360000c2e3150002fe20500002f342000094324000dd0216000115205000d1533000013f2200008d83600000d33010000513510000e823200032720500051e206000ad9360000c4c340000ec13500004383610001ee2060004482320009b0204000e0e24000114f206000d442050002dd7250003482160000a6301000434226000f43205000d6f35000035a20500006131400105b3500004cb21300054a33000015530400029e3500000ff3600002e5235000082201000404362000479205000c2e3610005d3323000ef5305000c5735000067f20500046123600040b2210012ac2040009092050004592060006c03010005a7312000a4936000063d2600003c5205001137b0300001f32100019720600079d2020000763240011ca2300004e735000077a3510007f3340000e963600005aa340000cc034000032c205000d10360000c0e35000032625000021921500001b20200008922300010a33000036d6130003933610003ff360000ffe20500027a22300009d35100003b211000e73260000cc030500055b250000455330000163304000fc9260000cf2216000cb92500004593020001372020012c5205000b0e23000002421000022a2040000a53400004b5360000eb62600007a83210004a63040000162100007cc3310003f0251000014342000d1b24000036136100006e34100011d21500035a204000c463600004282100000b82610005fd2040003986020002a2350000b973600007273600005393600004a5302000e6625000006d31200044135000071d24100064d36000021a3300002dd7310008bb250000b7836000004336300003e34100006530100032336200003634100100c24000011520600015b3600001e4245000319362000552203000b553030003712150003142050000543600003482150006c8340000bcb330000b342040006153500002fc36200006d302000402360000b4b3500000741000006e532000034923500040f304000499314000ef53600002db20600004a7010000352050009b0203000ae12050002163600003422050002632400004473600000e834200070926000075a2530008cf35000064d35100031e2050003533300000dc351000869360000e7c231001259260000007a24000635353000f912160003633600002993600012912500010fc360000d9b250000904a130007f33600001df25200026d32500094f36100021032100053536000030030300014a2230009632310001152020002803040005f83520000322050007263400000e8313000c47230000ce33600005ea3610007f9205000bbb2050010763600008b92060008c734000033e61400001b2250002b3232000cb22060007c934000091932100010e2240000ab2010006e07500000a220500001d3210000a635100031d360000e67350000be22600001d734000022e2260010cb3600003b726000098a3600005643210002a6331000b97350000404352000220340000107223000f053040002572410002e723000100c2600000ee204000051341000ef03310000b8210000f143040007f230300009236000033eb520001193320005ed2050010db2050008bb2400000192030011b120500089b3500000452060001df360000ef53400000db301000849250000014212000730341000f432060001e52060006ec634000bca3600007dc33000092d260000aeb3600008d736000014b230000b303510002053600001bd3610004bd360000034204000175340000fce36000101971000123d205000b963500004123600003883210003cf351000b3f2600000762050002773100011e23600006f0360000388320000aab2500005d733100011f35000006134000006b20300013c35000016335000039f321000e9a25000070f20500060c2040008bd2510000792040011eb260000e6925000041d350000329350000e1a36000048934000027735000015934200051b36100072a3600000e9352000da32060002043600003562050001ce3300001e23510006943610009d0b130001e03620003262300001553030007502130003193120002d13600005736210000ca2300004882050006e1361000650360000baa20400010b3400003533400005252210001c3351000b622150002fc312000726360000ae12060003493600000d22230002542040000837500008602600004803530001073600001fd360000b8a2150009ee2160007e735000020e3600001cb21000018221600047b3530003862100004f82150003aa203000cbf7500004a9361000b6f350000bf136000073a3400001316140004cd36000014b2360004a931500090c3600006273600006e23600000db361000d0236100008e35100079a36100008b241000ebd7200009b52500000c934000085b3500005492530000ba3240001c83610002cd3600000a8313000c343600005db34100066a350000da63600007f126000015d3510011b12060000e02200000cd221000b222260005f836000078c35000005a36000026d3310004203210006c6321001018205000b783040003323500003af32100123236000077a3610000a2204000e8a751000b08204000a252050000263500003ad3210001593120001c633000073236100048132100091320500089b360000ca0360000ab321600042d2420001822150000f6250000c8b3210011292310002a63410000c620300025623100041f3320006b721500075f260000e73250000fc63060000822130001872040001053600006ec7210006ef350000c4c3600000b12060005b13500000e420600051e2050002203600011052030005e9321000434221000851a0100122436000040f20200016cb530004cc240000a2f31200039f351000bb6350000e3a304000bda21600055b240000e1f260000034206000d3c2040003a82060000f13010000a3216000a252060002ae2050009962630009b2204000dcf3400012317500007833400004413300001df3500007f421200013a205000a3f236000c5120600048820600054236000011e202000c59323000320321000f732060000d420500123d20600071d2510004e82030000837200000182310009f220600021d350000112314000a5e20500007d3310001bd3410000dc301000546230000a522050001852020000792050011362600002063210006a0361000af036100004721500077e36000010a3500001b432100006f361000615340000e613600001b43200001e2361000502100000bcd33000021a35000071d261000bbc340000474720000e7c2430009ee215000aef206000ad935000051b341000448230000e722240009182530008d32050009132060001c33610000a3215000a072150001a021000002733100064d36100003d3630004776140008fe26300125f360000635363000d2a3600009ea235000bd7260000264360000a16204000d5d25000023233100013c3600002b722000034f216000bf321400078e2210000f83600000f932000058f3410002d9250000d566120005b1303000003351000600242000976226000dab340000e382060005f836200017024000015d3610001133400001073300004b0250000bb233000041b3500000613200012317400004eaa010005ce361000688360000128203000ba92420000db351000eff206000cb3260000bb13040001072250000c9360000ad03600006d62200009443500005a83600001b23300002762050004cc2010006ef3600008c33400001a63600000fc33100045d340000c4c35000010533000090a341000c10221000be62400001c4361000254206000021101000bdb2050001133500003e9360000258321000c402040009147410007c72100002dd620000193202000b722060010ba20500050c3610008d32060009343210000b6301000f4f2350004bf705000ec134000075b2060006ba26100036d6240001f9301000b252600004bd3500001e230100009d331000dca250000b4b340000990361000585260000441340000a69361000da3205000f2b3600002a932000016732100052e34000016c7500005bf3200004bf71300118336000058936000089d360000cfe20500006e32100030722000022e2210007c72600007d426000055b26000079a351000fc92400004e3363000128206000cec2210001ab2500001902050000153610009cf2160003b63600004b02400005a12500012592400000d03010008452360002d82210002dda01000b2726100000d3100004533040006343400006b260500003e32100041235000016c73000002031000004a35100007620400077c263000064320000388360000ee826000008610100072920500042d2520005fc331000d10341000a80360000d8e3600003c426000002c3620011c320500072735000010f301000fc8361000a8d360001003b2000075a26300025e340000d3b2050005393040004803630007323410012212500006e0b010001e520500089a20600008832300047b3630000f6240000bcf360000634b030000d333100007a2210012812600008273010000033610006fb25000119c3600004623210001d46300001342300004bf6120007843500005d4204000afe360000adf20600005d301000c5220600013d33100114f205000df82060000fe2240000552100006e6360000d1132400011b3400003c6340000df82050000463010005eb3500007ec20500002f3300000fc3210003103300002bf20600127d3040000923500001fa304000414361000d7e20500060635000063475000003d3300011893600007e7340000e0f2350002542030000143120005b7b130000ac2060009cf21500071b3410005072500003ea3610001fb302000a8d35000076e221000be0243000a3221500056621400047920600063474000075b20500079c205000dcf3500005cd26000029e36000009d3610010db2060000403100001d4a02000bb92430004b026000073520500070f260000ac235000017c202000672221000baf22100018133000089d35000068d2600000c42400008f8361000b3c204000a7d360000019205000a342210007292060009b72160004763050006e6350000d803150001c1204000b4a260000e4723100006e3510002812050004ad330000c0a3300012413600000e4205000b63360000b70340000f1735000004520300004ab5100043136000045722000104a20600004332300012a30200047323000003e361000d5c2350003503210002323600001142210008203210004f130100013a204000a493500007c9360000483204000aea3610005eb3600006e073000067f206000742305000b2023200110b2030002f03500000333430003633500004747230001813600007453500003041000008263600002de2040009ef360000203214000b022540001fb3600003cc2600000f33010006b6304000e43350000476360000cea31500044f331000a51206000650350000128205000b45304000473204000248241000fb6340000cdb34000033eb320004746240011c32060002f33630003a724000003d3230006a2225000008360000a9c252000a9f25000057c35000002c302000bca3500006b26130004ac60400026435000015a32300034f2100001b4360000b903600000ac20500025620100062d20500031a2400009e4360000cbd2400012be35100020132100093923600016235100047462500051b351000cf036000066f2050002af3610005492630009f123200094d6200003bc2320001ee2050000e16340005602600001102400003f026100111c2040004ee21500070f20400002a62100110b204000af52050005ec206000e95360000272241000ce5241001189350000b65250000bed206000726350000114213000763360000d3f2500005ed206000332302000986313001231b0100013170400002e2400005b92030007f335000098235100019b33100100c2500005fa205000da635000050d2600000c32040001d4a130010763500005063030011eb2040003ff350000c0a36000110b205000da42600000be3400001c43510004f62610009c33600005922060000af362000b80b3000025e33000088426000015d203000d79205000419205000e3a360000c06204000cff3400001f93610007423600001cd351000857215000cbb215000d7e20600020d31000089b3040002123610007f33030000342030007b4330000934304000bdf21500036c6120007c72300011eb2500005773510006d224100041b36000123f260000d3b20600078f312000cf82050009e23300009063300004cd3050012443400001e9204000209321000151340000fb73500000653410006a935100089f6050004ac715000a85206000482231000df6342000e39360000767205000d682040000573620003cc2500000ce32000019b341000c47231000e0c33000022e22300021a34000004e3510001503400009903510012c520400004436200000a3310006973600004ff22600067d2060001753600007ab321000989232000ca42350011613610008bc34000089b3030004ee21600097b2120002f23510004de23100091f206000a162050008a2360000983b400011ac2050000012010008a13500007072160000b2223000625340000020350000cea36100045f3300002752040004f42350002dd63400116735200013a2060005f7301000c08205000a6e3600002773300009a82600008713610007f722100013f2210001f0360000cee360000d5536000049c2610000fe204000786205000e963500002dd730000d952600004cf23500111c205000008340000d293600001d47350009773140003ce2520009733410002a7221000c6a2300001a6340000403351000634b4000033e7320006f224200000d3600002dd6350003f92500003c7241000eae3500004c72600006432500003b22610000fc36100033e710000083a310003ac2610000092500008c1332000e9a260000688305000107231000a8a3500010bc30100073f2600008003510001aab53000a80350000732351000eaf2600007e52050001c92310004ad3050008a23300000c3205000aa9226000461231000aa82050000837300002192120000132310004d5206000459205000a1b2040008572160002103030003582500000b636100072f2260004042150003633400008942240009f0b300003f1235000db72500001f5360000b0e23100013c304000441360000b5d75000036734000061a20600094d22100078c330000a612150002b8340000e692400001773310005a9350000007202000614221000026360000b692340008492600006ef30400014f360000d4f35200006e3610005b130400078c3400005302410010ba206000d483610000203030003323600001802200007fd361000cff3600000d42030009fc3050006ae340000466301000c8036100018a7210000592410006a4351000112305000f1030600062c2160002df36000097f2600003bc2360001492240003b6225000036361000c422600010e533100021a36000005e201000c4723600073135000018a6240005cf231000a852050001f03400007243500003e736000038a22100068f36000019b30100024d30100071a341000522362000143331000c053500008303430006ef30300090635000041234000118c360000371213000f5e214000767206000079206000b31206000fa53510005562050012923500005692200001f0305000f30314000a1d3010000ab20600026f26300018a6250010d0b010005b02060002832610009fc3600002dc3620010fa634000dc032100091f2050003182600001972030005ce301000314206000db43210001123600004ad3600003e1360000a9e20500021d36000002f3100011f2350000257261000976225000c673010000f6260000772254000a6d34000031621500079d31300026d323001231b0300042534100033e6210002ae2060001c1203000a0f216000069304000e9036000057372400066f206000ce62050006560000001f9341000a5e234000b2671500085b36000002f360000b2e350000dde3620008f83510005c82150000692200005bc225000efe216000f40260001163306000efa215000e9a240000a332350007782040009443400001ff262000e0735000045f36000057c36000004b2300002ad36000009f3510001d2263000d6f34000062d20600016cb01000702243000e382050000693600009a5231000615750000aeb3500002b32350008d1360000398614000d87362000256261000c0536000043520500021635000001f3100007c93500006522040009f42250009f1235000162361000ba8206000715350000b0e23200026c361000289234000733750000069350000615b50000af53420006fb260000393230000bb63600004c03600000e321600078c32500000d223000d4f362000bae20500020b2210005ea341000540215000944360000d483410006a936100008374000015f360000896361000940221000019206000bf235100037821600068d2400000d42040011e23500006e93210004ad34000068e243000caf3230010faa02000e6135000047b304000f3a260000cdb303000d1c35000087721500004b2020005b13600004582420000c42600001372040010ba20400036f206000731314000db726000032c2060005f63510008872600001da261000204320000643240000735a05000954205000d5d260000023b03000c80351000232330000704340000d532060003e6301000632232000da2360000834205001292360000101251000e3b301000a117150006f3230000dab3500001c635000040324200048d20500127d360000c0a35000047226000002f340000d532050001fb340000fce3500006eca02000e073600007b36130010b33400000dc361000efa2160000452040000ac2030007862060007d8260000510351000a2a36000013e30100071a3610000753400007e1221000a1d361000d4136100002f30500062134300002a724000aef205000a7e2260002be242000a7b225000180225000310360000afe3500000882300007e7360000b2a260000a8a3600002bf2040007463600001603600001b4330000da235200015136000099472300053f62000009a2040004cf341000cc03300009946130005f5343000357301000537350000e8f260000e622600004c72500005ce332000e1f250000afd31200016c631000cf0340000c4635000027e241000dcf3600003e7305000ec136000014b2350004a636100026c35100001c20200033d313001287340000a1a360000f322030001d5360000afe340001231b02000af52040012c5203000e1426000107c205000f1931200045c00000049462500070c3600005af3210005393030006f7a310000083500009a523600121f35000005136100002e250000e59b01000108304000c1635000009e204000c0a340000e47230000735204000342206000466341000cce2140004623510009dd3600010e22040003aa20600001920400056634300083020500093436000035b205000018223000d09352000ef8351000b2e3600000942040003ba3410004203610010ec3600009402260001ea2300009ac2150001e421300017430200004ab01000b252500004143410002343600005736130005d13500005ab3500001c63400006e0b5300057e206000dab3600003592400002703600003ea3210002fb2050003e9313000274215000d3f26000033535100002b2000007eb2300004a12120005ea35100094d6210005e1261000036301000e6e2500009092060003980000004942320005cf261000cf035000046b3140002d3331000fcc206000cce2510004da34100003220400020d320000043303000f40250000e0f36000041d36000028b3320006f8350000ab8330000c623210006543050008713510008c832100039f34100001b226000c522050001833020005a8340000e5f3510004ad3240008517130007713210007b9216000963241000494615000d5d24000042e34100121f36000021821000077720600064e205000dd53620002db2050001c1206000db724000029222300034d2050004746340000d420600062b20500009420300011a101000006331001259250000cfe2060004782500012182610004fa3510000072240000c534000035036100040b314000e1a3500004633430000ff3050000452050001fb213000e192600004503210003f82310009f2203000e5c33000071420500015a363000c233600003ef21200000d3300005ec2050010ec35000040f313000bcb3600003d326000006d3620007d825000042e3420003d522100053736000001434100034d260000a6e350000da425000077d2500002bf2050004072400002312060001d473400035b206000a1536000045536000129126000027321400089c34100022e225000615740000592205000be72050005ff351000a512050003db343000fa2206000e343500001f935100128736000037036000099b3310003682120007833500007fd35100075f25000017531000126620600114a2400007b43600004fda130000ca2400000132030000be3600003572430001d473200025b00000066a3600000af35200028b34100055220600053f2240004cb2410009f22040008b53600004d73400005e93510002913400007ec2030002c82050004663610003a82050008273610005bc221000b7923500120e35000012e306000490215000af52060001753500009f22050002f03600008cf3600005e236000098a35000081435000021c2500004533500002f422100053fa200000bb2100007fc204000c6534100072c36200033e33200004a7510007292040002de241000da235000004e3410002742160000d4232000e0c3500001d40000010a62500000443520002ca2120004ab2060002f12050003ea351000b0e23600110b2060000872100005462310001aa00000071135000007020200079c36300079b321000ef53300007d22600011fd2600003e13500000076020005b835100046031500091435100002030400059723500052522500001530100077e35000058b20400046c2250002792210003562310001b036100012f304000275214000586360000e1f24000035623000025a360000afa631000da820500016c000000cff35000089434000018e36100059121500005a350000699363000566213000186312000d293050012da3400012c5206000fcc205000009240000d7536000065436000022b232000118330000ae432100028031400021d3400010cb30500000a2110003503510008693310002962510002e726000086933000010a3600003f320500089c3610007463500007342500003f12340000a2206001076340000ae73050001ef21200061a20500026f2030002a23600006c22160001d53500003d22040001cd36100062936000088e36000002530400000762400020e3500000e1000000afaa120002542050005f4330000a362050001c6360000035204000b9636000033eb51000160350000fa22050001792140007772050000fc3510000e3215000448231000899205000783360000140350000393235000d23b320004342250004747150010363500008313600001fb2420001f03420003e5260000223214000f3220400019020600048b234000970352000ce6204000af5203000c422500004f02040000342050008f532100057c34000017f3140005bc2260000b6351000845230000fc92500005a536200008300000062c2150006e836000009d3210005393500001492040006b721600013c303000335361000329360000041360000914b510005f121500043d2250001c120500008e361000c193610007c234000033eb53000137241000183312000337b2100056235000061333000017734300004a0000003aa2040002703500004ea713000542350000e6926000054623600002a0000009e925100025a3500007e336000002300000021c2600010fe23100071136000053f624000b6f3600003fa22400001e000000d75330000643260000977360000043313000f8e2050005b0205001287350000aa5260000fc52050009cc24100003e3510009c925100003635100046036100068f35000000700000012f305000455350
  | 6 => 0x40343000502100000297604000343a400006eb22000057d36000038737000020c237000522b5000003ba2000016e20700073b2050003f170400012fa500004081000003b65030000573200004a8a6000025cf51000372750000298f240006403500002876060005ff360000598f0300034d3210000922600000a83040004eb32000005a21300044f405000372b040005f625000004bb600004086320000033600006e8760000047b5000018fe0500067f7060001787040000513500005aeb600001f860500009e2300001f43120003d460500053f320000012f54000416f0500025cf420001bcb61000406b600001d471400048fa030002d1623000391323000203303000239321000002740000126a4000034f3030000cc350000235350000188370000509a610001bf7620003232210000c5a6000058f6130000f1a51000389214000213602000049224000145100000117230000081b400005f66600003723500000241000001aab4100044f103000568a500002946040000b010500003ab5000008d10000044d3300000d8b5000012d23000014f22500016c24000013a7030006c36040000f42400000df714000761e5000037230400017c71400044f50100010c33000003d23000063a32000025cb5200001920600001822000042e10000031ea050007102060003b22530002cd1040001c8e21000015603000298f500001252200005c4a6000010e2100001aa76100007b71600023170400008125000031132000022b7040000f9a500006726060004de6040003f1605000479720000526704000047a300001532300000ab35100079c100000012f5300031a6240003c1a14000024b2000060ca600003aeb0300021ea1500003bb50000004210000602a500000d8a5100004e3430000f160400043a34000049334000011c2020003a510000024bb610000f32310006c837000025ce030000b040400014c726000768203000106604000522b4000036721500024d33000039825300035a2300000e130300009b34000035c606000419330000443a0300014cb5000060ab5000073c23000010423000060226000017cb5100044fe2300044e204000343b3000013a704000780b600000d2b500003e5b400001572240002da30200008e20300021c73000012fa600002a43700002bf61200039ab30000109e410000b0e03000047b4000038b10000063770400054d6050002f730500002c6150005f420500000e2320000353040005053400004023500001172310001095050001c8f4100047134000041b340000002a50000081a3000069910000006c6600000ddb4000057870400022bb6100029136000050971300007a35000011a7030002981010007496030001b420300005421100026d373000568a400006e8100000007b610003ae61400013923400010e3210003ae706000082e130006632600005c4a3000028937000043cb40000402a5000006932300002234300012b230000002b600003a5614000264373000226b4000038da60000357a500001de2070006eca5000058720300005aa0300018fe430004543700001282030003792210000dfb310004a1a0500001240500032636000076175000002c6060000601030000e060400071835000021e6160004d11000001a42270001f932100000a6240001094030003966130001cc22600011a6040003b337200012e7130003263050001c8e010002cdf4300006935000059bb50000501a6000006a22000023db6000026f3030001067040000601050000f9b5000038ba6000010bb40000062350000423a030002bc2030004c450000020035000044f104000205b500002bd204000031233000662e0300050f72000018730300000f30200025cf0300017cb500006deb500001c8f4200026a35000022b705000368734000203b630001d036000000aa200006b210000053e2600002ed36100031b2050001f4b0200073a10000025c5000000993200005ff7400005ffb6000000b20200018fe0400077a3700005842500006403400002763300002cde510000a6b630005316030000f9a2000023e362000186227000012e2100004bb500005a3b600006d2a5000035d1000001fea600003813500003557200000fb23000018ff530005096150000203420001c8f40000120202000566a600006c37150003c53700002d720500004c340000468b50000368a240000e0203000082e120007116050002343720001272020001d0220000591605000297b410001e2b4000031e6030004303500005622620007267060000142100001aab2100017a2050005ffb400000a670500023170300006522000025c101000372614000251360000637360000203b6000022ba6000045d3200002ed37000042323100001ba6000044f10500005134000052a33000001bb500001de2060004e77600001466040003a470500071622000033e26200066da4000008ab310004b3b400000b0e5300000a21000011ab600005686500006cd60500002cb610001c8f52000298f1400059ba300001973210000c5b5000036f3400002cde010003b6f50000041b30000201b400005042070000343510004de60600002d101000003324000516b5000007b2150000e01000000196060005a93600002413600007963200000ad3300003b12210002462200005592400002d162400041935000055326000011010000071160400000ba260001467140003743700000f3350000509715000387350000687242000047b6100050fb4000036b32100032c2410005542500003042200001a236000040d231000041b610003017040002c1361000037a6100033ca240000bdb600000bc3500001af3020001762310003023310003813300002ee23500023536000014c6250002cd10000030961500060ab4000001210400018ff040004e87120000b223600032525200021e6140000c830300018ff540004067040000d5b50000020351000298e230000ed70500069e6040007a9b4000042e101000662e5000027a3230003553600000121050003c2a030003bb3230001787050000d93210002fe6350001c8f1300005a7060000377140003523400000f1b3000073b2060003cea40000602a600002c82300000dc225000007b210003beb30000346b500005102060003557600000da23500067f70500073af030000e1340000143a3000004033000014f2270002e46130003cea6000008d7040003fb3500006c83210000e23500000f52030005f6a40000308100000520b5000008250500016b2270000092200002bf24000015d3200001c33300003533700007a73200003556050000562200007a83400000033500000cf220000021b6100030a3050003db6040000ab34000005ab610004e7b3000035037000025d20400007a23000007b1010002fc263000212360000226b6000042ea6100079cb400005b930300007cb40000270b500005142710007a8a300002c8237000537270000688f0300016423700008923500003ab60000126b5000029d30400012a30200018ff240001413020006c360600017cb2100027bb400000192050000832350007bcb400005097120006f860600012ba300000953200000c23500001077150004cbe050002f83040001bcb510000e7b0100025336000060e3230006dab6000028536200008d6040001e136000071020700000ab3100000ab3000066272400013d3400003d7241000109e3200008f2200003dd35000008240400073b6050006ce76000033a20300054e260000298f0300002d7040000a723500011832500012523000035c70500019b303000757704000580370000198b610000e77610000442200006e8b60000718a3000054b330000106a060001172320000196030000bf30200025ce430001f4b120003f1b600000952200005e7635000194b6100030f621000735b6000038da4100018ff310001d13600001e320600015333000063db6000017362300010332300015f3600003086130006ceb6000000660400007c1000004e2a3100029e2250007ac50000001f3300004f5270000300b500000dda6000066bf0400026a323000538a600000726100000202210000f1b2000033b23000031d3700003f1100000037b3100008a70600001836000072cb600000003400000d2a5000002b2120002802200002d7206000226a500002712300002d72040002ca241000260363000114360000021b630000f9b4000017cb6300012b60200001960400038da300003ae6040000252230005aea300000572250000b050200060f3700002d7a050001b13230001c8f03000109f4200003aa5000049071300064660400044ff1300078bb60000688f040005c4a400002a13310005ec10000000b225000780100000298503000251b60000637b600004d610000013c37000042e7140003f1716000423a3100007822400042e70400039d35000008d20600003622100011920500027f2310004b1a600001af3210000d534000007322400058932300024f363000226b300001d03700006172070001fc100000315a400000e52030006923600000a96050004cbe0200029862100007265100003820200079ab600004b5b4000023db40000464b50000427100000294612000241b600005a93500005803210005102070000b010000008e231000190b300002bfa0300012232000019d22000002d6130004b1b400005012500004c82600002a825100043f230000088b60000003230000504205000124360000109e02000531a600000bb7050000352310006d73600004b5a3000011e36000026c23200066e33000065e3100006122030004e87050002417200001c81020001e2b500001d2301000012e430004bb2030000e020600044ff250002672210005c83030003a41010001db3300004842300005a437000006cb600000df6150003e1b400000021000001883210000db230000309a60000109f43000012505000298e130000b0e1400059620700010a207000106205000006a3100001c3300004fb22000050e7600000552350001be104000375a30000200a500000502030000f523700000a32000035c71600036020400042360600052610000034aa3000049071200005a6020000c570400073a50000008a100000294b01000012f5000079c35000059ba400002ed35000049f27000011bb400000353300000d872100035c60500056c32000042e6150001ac1020001043700003022050001a2370000287100000298e4300013ab6100035ca2100024e2360002cc3600001b33210004cbe0400061722600025c5030003a4a610003f571400049010000027c2060000a83020003383140001f03210002382100006a73600003016040000922210000124010002c53600002003400001f471200070ba600000e7b210002e47050000b2232000015a400000042140000d86250003d3a400002fe70400007c3500000df7150000ab342000172350000081b6000044f5040000ab221000066230000109f5300055d30300000332300034371500009b3030002262300001b26030000003100005316040006a9b600000db23700072d105000082e4300016a3700000a4370000203b0300064a3600002bf64000038bb6000008432000071aa500000d323700079d330000026214000522a400003377120003f56130001973700003023230006eca6000023832100009930400009c37000042e7150002a12050002ae3700003d3a6100029463400000b70600002d606000640b400003b6e5000003130300054133000027f33000027bb3000018f104000501b3000018e1030003ac60500025ce21000343a6100032030500004170400001d21300025d20500071cf5000017870600017d35000001c21400025cf400007acf040004543500002f73210002de32100025b22300010a206000565b04000394a6000014e323000574b400004696130002a360400025ce13000088a50000582313000337a6100024163100054da6000021310000001565000006820300074a2200003b610000001e7160000e0a050003e16240001f23720001022030000892320004d76310004c4e50000051b400005e773200015036000027a2030006b810000007f37000008323200010330500031e73100000c2120000052250000d5360000550b600003f56150005e76340001b2b600002bb70600050eb500002d76060001282050006ecb600002d7a060003aca06000624350000152b600002d7a0400036721000000275000017c61400007b615000688e040002e471400004710000018210100042810000061935000005a7140001e72300000763700005643230001dc35100008d20400043f22300038db5000020c2360003a471500004110000055e3120001673300003ceb600005962060004b8613000427b6000078d6050004a12050001d63620007a8b600000992270006726040000b0e020001283230006a625000015f37000025cf200001222200000962260007b9a050000693240003007350004b93600001737030006ecb3000011aa5000042e71300002c60500004b713000694b6000012132300002c1000000663700002ec3040000ea3040003e5a6000015b20300078bb3000022c20400008261400022e2530002ec2300001736030003b063100049c10100035db50000126b3000066b50000011833100002d10000001250200010770500070ba400005f6b500005911000003c1b0300009322000044ff030002b510000027bb50000088a600003a461400042f2700001c8e5000010bb5000006b20300044ff240000a6a0300023db2000074d60300027a30300007b613000591a0500001e715000372100000426240000024b1000042620300000aa500004c3220000057220000346a3000002d71200013c34000017860500018ff430002dfa500000517600000ab3020006403600007617400005f42060007a8b400002e471500006ca60000452b6000007623200050532000021a2210001bc61400045a32000039410000071aa6000005b2100006606150004122620000a96060006f93700007571000001aab3100070921000044ff040004b8712000761500000049370000012e520002981030006b26050006b870400043e70400039d3300002173210006625000006d71000000c5a50000598e230006d1b3000008240000048860600021ea14000501b50000047a600002092730002ed371000088b400002443500002985010001321030001aa3510002bf2500004c23230004c62200001243700002e83230000246040000232340002007500000d8a30000574b600001bc6130001cb3300000fc3600000f230200011e37000015130300024a37000006c2500000353700003eb22000028810100030a2030004d710000000b713000297605000012e100000d575000023d10000039ea30000565b500000352370003b6e4000003761500009e33000004a223000016320000694100000410a500002423700006d2a6000033770500020360400073b6040000ed1000001e2612000566a500003ac20600002c604000538605000088b5000027d10100001bb6000026920400072de31000562207000082f540002b4230000315a5000056510000008a60600044f5000007187600004e2a610003a5604000375b5000039f330000375a4000072d5050002802400003e5b300006a735000004f21500043e760000343b4000000b603000423b410002bd203000298e53000082f100000a960300000aa510005b810000039d23000055f6040000a6a600003686150001043500004a61000000e637000043ca6000047961400018735000025c40400026a30300004321600005f3710006c835000029770500021361200071cf400001c850300071c5020002d76040001e02520003e937000044ff530001c12030000103700001091030007a835000022337000072d5000004906140002316040002c137100043c7600007ace03000088b610000ddb60000082f3200018fe200003342030000377150002417210002752030000172000006d523100000b6250002985000000d636000013b213000201a2100035562500025c10300024c2300000e06030001a42260007b9a0600001910000002f2260000042160004e73600003f5a600002fd3300003351000000d5b40000012f20000116203000012f2100003ba6000049c71500032030300013e37000018836000025c5010001bf7300000e730100036861600011730400044fe050002fe304000088a300005aeb3000034ab300005ff3500001883050001cd2130001071000005016600005a83500004796120007b92040001c8e420005f2231000201a600001683600000ff101000394b500001b261400015260400001e2150004b5b300002fc3300001aa630000161220000015b400003aca0400011e3210005a134000008166000035db400001c8e23000037361000208b500000313600005452030004d17040003a47140006eb24000006832100035562600027b330000012e20000041a6000067335000060ab30000773320000522a500003c1613000186225000251a25000194612000298104000126b4000053420500067f1000003b72700005657600002cc30300030230300002331000074d6050000476120001b42230003d3b4000024ba0300004161400020310000025ce530000a43500000162400007307130006d2a51000387360000402a30000215a210002971000001b02120005903500002d4320000012f410007acf03000568a6000008520200002d6050001c8e1300018f501000598e050001123030001333200000066020003f227000050e10000009c360000598f240000f17040000c63700002881020003a6100000672205000509a5000005a6060000fb33000078d1000002fe3600007a8b300001143050001f4b5200069e1000006d7750000072a510001d4612000146b60000104232000207a5100017634000027d10200072df3000003ab10000640b600006ce750000028302000501b40000012e2400007f2030001a43210000b2330000390250000490705000109f3200068523000008210100047e63500024b6060000ab30100050d2050000066050002981020004d0206000200b400005e870600004a2310006b8b500001bda600000c223000019626300062a6040001bdb300001d934000007f3600002fe35000036b2300002bc25000028b603000006a030000216140000b010100018fe54000006b41000226a3000000f20000038327000044e6060000f32300003b6e0300002522000053c1000000fb340000012f510004a8a5000013ab600006c22250001666140000cd2020004823210003756600001aaa02000598f210000b930100028810400018fe410003a57040000763400004e77400004d1b60000109e010000d2a6000008d7060003b6f010004cf6040000bdb5000048fa3100048ea6000012fb5000077020500000a10000017f2320004e27350005a9370000510227000118350000718a6000027d105000468a5000014f221000012f240003ac60600056575000001837000002d70500012ba60000318b500006eb22500050f1000000c623000028b6040006fa2050000a3302000598e03000143a40000024b310001c5340000298e5000077a3600000663400002feb04000669a600003b6f020003d4a0600017633000009d3020003ac20400018fe3100059620500001eb630002bf650000024a300004972060005d6250000423100000688e23000203a6000012b6040000a510100042ea600006a22360001b736000065c205000236221000012e400003752600001a9606000688505000394a5000021ea160002036100001aa101000730b4000025cb4200008210400005a6030007b2230000780b500005f8b600003e1b500003053030001b137000041d10100027bb6000069960400035a2700002cde03000502a500005e0b5000004a3040000482200001797020000553700000941010006d73400006c5235000215a600000bd1000004de6050005b8605000372b6000047d3210006a2305000007b010006b26060005e87040003f220400035827000044f40300010950000056825000000c1000005863700004e761200025c1040001667050003b72030004823700001797050003f737000004bb30000308a5000043a330000008100000402b400004e86030006e870500066be410000d632300009c22000004934000002c7040005f62600002026060002772400002be22000015a2630004cbe510001d46020001142200000982300000ef3600003f03700007261000000e7b3100073b20400038420300053c6050002fe7600000303300005e81010006af2350004165000001172360004b3b6000038123200063320300041d61200021036000062aa50000072b51000015a5000060ca5000002232000063220400005f3210000f9b3000051e360000578b060002e46040006461000000b0f140002266300005bf321000012f030001f87040000c57030000e73510006c31000003961000007b910000007870400034227000012b63000000035000003536000000aa40000128331000513350000301a60000694704000047b300004cbf0300038ba030000dfb6100012bb5000071833000015773400027ba300004b176000050420600041060300007f22000018a3700004b1a300001062040001bda4000001110000079c360000452b500002fe7500003dd3300001c810300029460500050a36000005a60500033227000000b60200021d204000357b400004a66060000fa2300004237040001c8502000198a6000066723500047e73600056570400050fb6000034035000063d60400021037100066b40300075a250000200a400001fc7150001de205000427b500000b0e230001be102000534207000598e530000d8630000157a2400055821400039e66000071ce5000004170200072df400000cc3700005a3b51000002a600001c6b6000018a33000001e6130007102050000011010000001010005232200003272700001095010002feb6000064660600029460600022624000000ab2000059971600038ba500004cf10000068523600020074000043ca3000028d230000508604000010360000024706000024b300001fca31000198b6000006622000077d3600001bc714000082f4300003137000016d35000016c372000298f130007c021000066076000067c23500041610000017cb2000000736100034ab400003d4a0500057222100015263400015210000015c30200043e36000011070400051610000049222600007ba150002ed3600004a66050001106050001c8e0300063e2350001c8e5300030220300071e22000030b2400000bb6040004e963100016437000002030100021370600017ca3100005a30100047e7320000ab32100050d2070002262600003f1615000498b4000074830700061d23000027f2300000e02040001d4604000203b1300050e3600006ee100000109e4300047e63400009620600042e70500001970400043c3600003a46130003b06040005a3b41000666236000072b610002fb2700000fc321000593a60000173a410004cb50000052933000059810400010d10000009b36000073af040003d42060000af2100001533500002a9202000109e310006b260400007ca400000bda4000018f101000203101000019a040004d76040005f12030001d92030003a5b030001e2b300005981020005eca600003e3320000652235000298f52000315b5000000331000012cb4000018f5040006222360002a62030001b27030000121010004cb624000034223000296b3000006c24000053c60600012b6310003e5b600002ee270000761e400001bcb03000566b21000015b500004692150004e7b500002ea3210003cd370000479616000402a60000396750000468a30000109e210000fc2130001196030001393700006d1b600002026040000d2b40000201b3000021eb63000375a6000056b3500004cbf5200063f23600024b73200045436000039e26000057870500014da5000014670500007a34000024e23000049330300039ab600004c4e400005167040000b22310000c5702000166a6000071874000027b7300000f77130002d32610001eb321000200a30000357b3000031e2030007b9606000402b6000058f100000203a610005a3b6100066b5050006ee6060005ff3400004e860400025cf13000038302000330b6000012d35000069235000019d3400001c12210004237060002877060001c81010001ee303000598f0400074d26000041d6150001cd3030004542160000d2b300000352300002876040000d32300002252300001dd31300035db600000203020000816500007bc36000003bb400002316030004933600004d020700052733000060523600070ba300000f7a030001be1030002cb2700005f6a6000010761200071c10000024b635000088a400000b05030007267050004881000001f8712000688e1400029850400006934000007cb6000011737000012f10000077f3510000de2020000623400004b5a5000019871400031c2210006ceb500005081000001213400002d232000061d2060000d12520005e86160004cbf5300009b20300023d6340007313700004312210001aa3610003b33620000e0a030003de20200042d270000662f4000050fb500000892360005507040004cbe5400005175000000ab4000050910000016671200034532000001f23000050e75000008323600014d60300025cf54000198a510004713600000f1634000416e0400007210100011ab500001bda3000000ab4100024b6310002ec23100066be320006ce7040000b0e510004e7a400005217050005532700003886120004972070005c4b6000004c3600004a23300001be1050004f62030006c42600001c430300066d6030002cdf500000f9a100005a22040000fa35000026832100015232000066210000000532000014e3130000b0e130004a810000007b61000008250200046535000071a1000003d4205000688f240000125000002416250003f171300008a6160002136040006b0b600005aeb4000064122000000ba250002a31000005d820500010330300067134000018736000012e6230001321020000e7101000037b010006102070002037120001076040006c11000006371000007462200002d523200010d7050003881000002a7260000566704000646715000034361000568a41000708b6100005f2100002d0221000593a300000792100000b0e4300007b632000198100000012e2300059bb300005f120600022bb600001bdb5000025f33000046da4000014ca5100017c1010003f560400013d32000040b31300044e6050006fa60500008e3030004cb4050002cf313000109100000002b50000200a6000008d2050000962070004d66050000c56140000962050000f9a3000069ea600002e46150000572260006672370000066030001c840400050eb6000014a3210007663500003ac6040004e260400007ca600002036150005e01000007b960500043cb6000054e27000049a32000012933000007d22000002037100002333000019860300073836000065c2370000fb2320005653040001577130006e8360000089230000082e420003f171200033ca03000143b6000051e3500003d460600013e3600004393600003beb5000015272100029770400014c750000082100000298f54000522b3000038bb5100074960400017cb530002a12030002722610001283030004981000003f1614000119a0500051334000056b2150002c0360000007761000430340000567303000109101000346a4000025ce52000215b400006d7b4000046db400000a9613000006704000692370000534206000157a61000019a060001095030001c8e41000152a62000037301000082e3200047971600038134000005a612000002b100006e333000000337000071d3630001a9705000082e1500063e2370002262500001e32040006cd60600033b32000069960500003523600040610000023170500039ea600002d02200004e133000079c740000109f03000662e400000dda500001d460300040600000078b36000015f30300016e2210003533600000eb24000003ab40000166b3100041936000025cf2300016610000062e23700030630300001510000062b3210003503600004a86500004f335000030910000025c5020005e7b41000006a600000f1a5000005d2630001f86040006c83600006ff3210000a2361000078a240007b96040005ca2070001c6100000662f50000652207000416624000194a300003aca050000023600003d3b500004e960400040d34000010a20500046db6000050d2060006fa60400027f305000107605000298720000109e510005b860400060d2300001373700006222370006466050001ef23000037822100020270400074d60400077a30500047e7610003377300000f110000024b60500007a3300002037130001293400003c12160003d4a040004b3100000082f140000bc32000003bb300003c17140000bc3600000b223000054d603000047b600003e11000005012600004e2a60000501a300003fb370000538b610003db606000041b6000002d70600034e320000593a500001c8f230004cb10200017cb61000106a0500013b3030003beb4000059f2130004b1b5000018ff030000b0f030004cbf040005e070400010760200010b71500077d350000330b400002712360005e87140006ecb5000013ab210004cb10500062e20600001250300009f32000000b62600052160400046db50000021631000041b500004436060004c410500011837000007b71500067260500017f230000007b3100022e27000003d32000062d2260002981000001feb400000e070400005174000055010000016d3030003e734000070bb40000110706000051a6000060523700000610000012f6020000e7a4200031d36000010ba210000126210000d574000001622000021a2610003551000004543300001e271500043a320000198b50000270b60000048320000416f030004d7a50000610205000522b600004b5a400004a8b510004cb4040003887140000e7a0300073af050003dd3700000b010300059120500007ca5000021e61300060ab6000063770500026b20600025cf1000038861500075a2400002feb5000058423000021360500059ba5000021927300002c714000301b500000ed71500034aa400002092130000e0a060001091020000b05010004e73400000282020004d1b61000081a10000023332000012e4100038bb500000e77410002bb60600008270400070ba50000006b6000001c3100004287040003ab2100000152400002a360600020371500073b100000669b61000012f400000d2a210006172060001d13030006eca400006002200000e236000002c603000012e130003cc35000058635000012730200042eb6000005d3700001c8e400006ab3620004933500002026030002e9303000177203000078a5100043e1000000992200000eda210002d82130003703500002a36050001c6a400001781000002f63700000df73200078f2030006ab3200006e93600003886050004697150001aaa610006512600000ef3700000623030007763700003bc3600005322040004a160400019fb200003ac20500025122400004a3300002ce1010007af22000020370400001831000009a3300001106060003902300000a61000004e323200010670600024d2360004b136000002d6140003fb3300000e73610005d82070000821020002417300000403230002c03500005552050003f736000023db500000e5205000301a500002266400004e77500002383600001077060001f03700001c850100073ba050004e9100000205b20000082504000522a600006cd60400026c2300005e87050001b271500001e61400047135000063db6100008da060000c8203000375a5000024b61200039d3600005985000003e5a5000005a7040000da2030003f036000051823500000a61000078070400022b6040002da3710003bda60000357a6000007cb3000044fe03000684363000469716000516b600001666050002463200000416040002cd4010005333200004ae3050003d13300005ed2070000cc34000062b37000025ce500001d83700004653400005aeb5000000aa6100031b207000298f01000207b500001932070005ca20500022666000000b61400005110000076b330000501b600003e9360000143b10000266630000318a400005666040005653600001c8e540006d1a6000073ae03000315a300003d3a500004b22260003d420400042d2600002c535000012f6040000f220200038863500078422000066e36300008a705000060101000082e520001cf203000718b40000082715000082f130000076140000c623200072de500000f33300001b2704000520b300007997050000183720003b6f53000416e5100066b100000309b6000001ba200000f772600047f320000062223000718b30000190a400005f6a30000109404000179100000007a6100059bb4000072d1000003382270003bdb300003630000003b6e510004a8b630003b0a500000b010400020370500014c634000207a500000a6602000468b300000ab37100008a70200056b3600006da1000002ae360000318a600005c021500072cb500000d57600001b42630000124000001b27120004cbe230006e46040002cde200001c3272000082e140000023100001466120001a96050001b02620001f4702000200b600000b0e0500012532100045b3030004cb50500002d60200009b37000013a6040000c560400033a213000452b30000166704000019a0500003aa400004393400004e9a600000e773600043e7050006ce3600004c45050001527050004c41000001a72210003a6604000591604000226a400003ceb4000005a100000201b6000031420300043036000045a2200001ea226000109e4200018fe030001753020000892210003e33400003a8213000730b6000010ba4000035c615000194b4000014c63600035c6040001e13030005ed206000110712000133212000452a21000203632000443b6100058720600044fe0400000234000003ba100000b010200008d6050001962730004161020001a2273000082e040003ceb50000006a51000081a4000047723000007c7500006643600000a660400017a2060006c425000034c30300008210300005730400007a3700005653500005ecb610000dfb21000012402000402a4000062b3710000dc22000048f6060004cbe0300059ba6000073a50300042e60500019a27300047f2200000391030001122030004193400001e620600066f2200004c44030003782600003b64050004e86060000d93050004932230000e82200000ddb3000050eb040001f870500030170300011061500058f7040004027400004382060007a87400004ac224000088b51000761e0300014c6240000f1b50000520b600004843050003a570600004a23000005a73200040d3600003436140000121030003ae10000044e10000018b27100062e23000075476200062aa600004164040005d92700000693700001852730001076340001f860300001250100006237000000a10100006ca400006401000000b05000000e4330000337615000109f3100001ea150005f8b500002026050001467150000ed725000593a4000012bb600003022040004696140000ce230000718a500002ea2260000071010004b1b600000d210000005aa130003fb36000073ae510005aea400004d6a6000034aa6000020770400057e2060000b3305000051b500002c921200008da04000060102000346b400004953200003887040003b6e420000062310002cde240002862300000131030002be3300005086050000b040500001ba4000011061600073ae130001cc2250002383500006083610002643300004842310005372210000a320200013e32100053160500007b61400000d1030000d9370000443b63000037732000239370000718750000478232000143b200000ed62400019d23000048d3300003f735000048f60400004c3700003e73500000222200000d873500018ff050004ab235000012e530002036140007553030005fb35100014e30300073ae430003c17160000a97060004a1100000718a4000050a3500003f035000072df5000015a223000346a600001c8f0200053220700024a3500002c1350000574b50000416f040003403300002c823100000aa21000037a630001bdb600003dd3600000d93600000b0e540001542210004b2206000578306000081a500005ef362000565b600001fca60000428b31000479715000242360000562206000060104000126a6000046723400077635000007b6160005f6b300000b33700004a860400019320500007b7140002fc35000011833000001c34000044ea060006d1a5000003437100021370500053c6040001fc70500018f5000000787360006ef30300068d2200001723030001ed3400000d8631000508a60000688b020005e810000005a10100010610000067210000011bb600000ed62100017ca5000074e26000012b10000039eb400004c45040003383040000f9b600005c4b4000000aa4100000a72000011730500023e3020005182370000b07210006da70400073a6230004542140000a6a6100018023700051020500039ea500003b6105000511624000735b40000179605000338321000464b600001aaa4100006220300032b2300000e7a61000002b300001b2a600000b33600003e1b60000020321000061302000226650000699a600002e83630005d437300022336000013e2210004e210000017a2070004431000004de7160004ae37000003e3300005cf60400008a605000226b50000402b500004843040004b1a40000088b3000048520600006cb4000026622000073ba0600017cb6000006cb21000012e030001095020003da20600071523100046b2210002e46140004c4f500006d210000005aa610005f6b4000058fa6000008a7040007a8a500000b06240000726120004c4e5400050e3500000b0f1300068725000073637100020261400066be0300039d34000016a303000152360000024b210001943600001466050002da2210001c8500000194a50000082501000215a400001da27000058f6050006607200004a82500002bf00000012727200000334000001eb530000292300004e86050000293200000a6b600000793210007bcb30000416e23000598e040001673400004cbe14000509b6000010bb300004d522000001023000048e6040004c4e320006407500004b1b30000355704000298e03000761f500002f737000017c632000388101000408b4000044ea05000568603000718b5000002532000024d230000799704000109e540006ecb4000006c6500006e460300057410000010a271000109e5000001e61600039ab4000047eb410000b0625000190b500007a9b600003b6a2100003422100011126100011bb5000060ca40000198a500005a93620000be203000266a20000200b5000015120300079c7500001b26130004d020500025830200011832300001210200010c27200044b323000394b61000799100000346a500006843400002fb2300001af22100037110300017b22100016423600002d71300050260400059e3510004fb2260000bda5000044c206000082f420004236050006ee63400012937000005a203000270a5000004e302000399206000318613000296000000109f41000464b400000c5b600003711050004437060002941000004067050002940000000b0e04000166615000037b210001095040001c13130004ae36000034aa500006ee6040003173320001542060001f860600006c260000484330000468b400004cbf240006b2714000528220000051a5000050a3700002d76050003beb600002317120004641000004437050000881000002bb6030006c3a020003e5a300004002250006672320002027050001ec2200003ae7050006542200003e93500000042120000b630200040234000005a7120000076150005d53400006d1b5000005a705000047a500006f33610004c4f430000342400000ee2620001023030001d93700002cdf2100000e21200000ab600001b92070001461000004ac2270000d510000026c20400001c2120004da23600049720500041e225000215b3000000a7360003c93200002cde230006e737200056660300033770400013333000026034000008260300075920300075622000057f350000109f520003f3213000522a3000000b724000106a0400004b71500046d75000001ba500002db2140001bf6310004d42360000b05040002853520001162310007611000004bc330000012404000107606000749a600003437130003eb22100052160500041d7160003c161500048ea5000005a6150000ed6040006626200004c4f4000013a615000082e50000002b200000d12620000be3030004c4e42000472321000006b6100011d330000402b3000034c34000011ba5000008a7120007a8a40000498b600000ddb500002660000001c537000024b1000004236040005ff76000039ea400000b0f040004052240004393300004cbf210006d1a300000342420004842370004b623600044371500063d61400059810000004b61400062e232000688f5000069e6340004ea30300008d70500002d73200002d6040006bb3730000bc26100001e21000079ab400002c03700001b735000073b6060002de341000143a500005f66500003b650500002d61600020271500047823700003ba4000038123100009833000026a313000520b400002a1204000640b5000069463200070bb500001b136000041b320000410a4000005a6130005533610003cc235000081b500005f6a500001196210003db1000000217300004543400000f62370006222310006ee60500026032300003ba50000190b400007111000004613130000825030000b8261000296b600006172050003b01000002cd40200001b7150000f32370003c12140001af3010006f810000021e21500050e70400037036000072de3000021e7140001b260500002d635000467237000109f0400007ca3000041650500019061200000aa3100004b616000104330000708a030006bd2230004622310003131030000b0f5300010d615000372b500004e7b400007bcb50000296b500006e4a50000194b600000b050500039d2230004ab3700000ed6030000726130004ed37000044f100000007732000485221000357a3000024f3530003b6f030003131050004582320004c4f53000082f120004286050005ac3700003cea30000343a5000011bb300006fa1000001443300000f523600020271200077133000020c2320002bb70300079a1000003c110100001b61400069d220000126b6000017110100064074000029324100015272000005a713000662a0100018f40100060266000020261300024b6150000bc33000035db630002d523000071a60400079970600060523100028e2510001cb224000443a0500018a35000034d3050000912610002cde540001ec230000012f1300002d63600022b0000003886160002cb2300002fe10000068236100031ab500001b9206000452b400002e032000022600000076c32000026722000002c7060006b010000000763500018037000000663100068810000002d7150004e73500000d86240002fc34000078d6040002f11040004843600001b26040002b0330000389213000047a4000023da400000e0a0400051135000028ba500004b5a6000027724200012c6230000c4227000109e030005c73210001986040006d1b40000143a600006377600007183600002f110500066da50000416e1400001b61200004ba4000007225100027623100001bb400006e87040003c922000011ba100000db2360000d430100014f2070001c8f0100070bb600003b337000024433000015530300014e21400011733000022b6140003a32140002ed3210006c1b6000013a6050001bf7350000353050000d323100016d37000016c362000669a500002fc231000082f030004193230002e8353000490b600000a6b410006d7760000465330000346b600005507050002bb605000427b400000076360001bdb4000001f34300071232000040f210000005220000793203000610206000012f520004fc3500003f160400025d2300007a875000000ab50000469a150000163320004f536300006633000016434000003bb6000020200000005d27300005a7150000452100007b9a0400018fe0100065030300044e2060006ce3500003d4604000082f5300007e2020004c4f420004293300000612720001aa7350000217350003672140003f56050003301000002ec3500001aaa510001c66030001f4b62000021a520006deb6000009c23600027ba600006d73500000d33300005f8b300002cd10200047530300069a21300015273000040d32500012cb500003202030006a03400004d765000013d3300004a66040007412200006ce10000005b2710000a43300000d2b6000003630100004ba600001533400005d4330000012724000416f24000662e200001c6a500005a310000012a2400003b65040004342150005b8a60000270704000318a5000024a30300038221400003ba3000041b3300005ff1000002603410006d7b6000025ce4000024b231000416f510001d9303000372760000429226000735b500003fb3240001bf6340004002270002ff3050000093320001577060002cd4030002d635000005a60400063d704000602a03000082f500000e7a4100004a2730001e20000000b0f230003d31000002d6303000660360000190715000106605000166b6000039922100009922600030422100034ab500004d23730001393600001fc612000012e5000001e714000309b6100013aa600001f23620001feb500002cdf030004262230002383700001aa7320006273720003b6e540003f32160007a91000001aa63400025cf50000146704000416e540003723600000232400001d400000036822400012d3400000df10100023170600069f2300002316060003eb22700033922500007b730000338225000002b400001094000002d1a41000490a6000040d2370001dc3410002b63400004436140003bc3500000d33500004ae36200018fe2400006721600027ba4000044e2050001d6320000088612000416f21000687260000082500000194b50000416e030005c4a50000012e540000023500003b6e210004cf6060001d63120005b633000020c2040007ace05000330b50000015250000215b500001173600005ec6050003562250004e9a5000007cb5000078bb400004fe35000071ce400001c6000000416e0500012ba500005ca20600028bb2100072f20300060e37300075a2600000762360007b920500002460600013a70500014f20600021d2240001592210001fc60500055a320000408b600002de2260002bfa310000c23400006607040001d41000001bf000000416e520001be00000024e2040004953620002b02200001bd0000000172700006696040002103700003212350000562260001c6a600001a910000023da500003f17050005a3b400002853420000233500004be3200002b93200003cc2320001094010003d41000000c5100000409350000443b620004a1606000012f4300003ab200001bc76000055f100000669b600004c41030000125040001ac0000005cf100000511a24000340236000468a6000008a60400034820600023da6000005ab010000343020000cd3020002092030000dc3400003bdb40000355b6000039aa210004c53210000fa3700002df10000000670500053e36100035824000006c640000343b60000070210000357a4000001bb3000050e3040002c13600000e76340003d52100002fea50000718b600006601000001c8f5400024ba610005a72230000df61400015270400018f10000004532100043cb3000011aa600006cc3300000282000001602050001513230006eca30000266604000416f520003d521500028b7030003b6f4200004f21400019800000026a3630005622050006c2220000081b300002bfb410002bfa400006ce7160001493210005e137300027ba500001987040005781000000a66050002b42310002bbb210000a6b5100006c6030004de10000014422000041db630000432150002603530000bdb4000012eb620005c4b300003c2621000143b3000017635000034225000051a20600011a10000018f0000001f036000018e00000034d3700002ee23200055fa60000416f4300032637000040d33000024b71400060e3300003843130004886050006a6a5000036532100003776100066822000053e2400005d73030005787060002ea2210001feb60000757b6000051e34000020331300024b1010001932060000196050006c1b500005117500000092000003b6e4100022535200067f70400048f1000001ed32000064d30300038921600031c2060002cd5020003a46250001986130006a66500001c8f5300000ab2100002f2200001a960400004ba3000024f323000468a40000776360000770206000406b310001312200001b270500010760300014f2260001d83600001c8e510003db60500040c32100023322100024b60400057e22300004ba5000042870500018734000000b22600046d350000297b63000270a510005ec604000337b6000032725000001f31000000ba020000fd2030002d71000007615030004fc75000060ca300003c3360000440373000201b5000022b71200021e715000416f5400048d3400004c4f32000660b60000082f0400018ff250002c823600002461600056a2130001062060003bc3700003c1a160001fea5000006cb500002cd4040001683030001ad22100001e63200008da050000bb6050001b9205000501a400001796140000b04030000727140007b920600025c1000003672160004432050002e5235000336350000109f500002bfa5000030160300011e2130002bb20600005136000079c76000052661400005a614000410a60000464a500003b0a600006ce61500016835000065c2300002877040000da302000012f2300000aa600000a23510003b6f52000012f10000730b300004c4e410001af24200052670500059160600034d36000006a3200002bfb400004cf6050001292200003ee30300029850500045d34000052d3310003d3b6000026b2210004d660400021e7160006c360500008d60600037a226000109e5300048860400005e2000005973720000203400001c840500024b7040001fe1000006c427000054521300066da600002ff3700005a83030003a570500018ff21000179b600001bf6140001460000005a3b5000002c7020005116250002bfb500004b5b600001666040003b650000029e22400014120200018fe230006052300000e773500057d3210003097050000e7a510001c810000075d2700002d17130005ed20500035570500001b10000057b3700005173310000371010002bb6040001576150000824020006d52300001d4605000501a5000075927000028ba600000b0f0500014c3500001526250003b6f130001bf7520001b03200003b6f40000694b500001fc60400007b6120001320000002be22500035e2360002dfa6000012f00000005e2300003392270004e2a50000582373000338221000757b5000078d60600028bb5000008422000049070400003e20000012b0000001c8f500001796040003f93630004a17050002673200006d26040001c8e020003097120000b52020002cd5000001d4606000688e0300071c5000002bfa6000027f2360001373600005613500004e7b60000270100000315a600001aa75100043033000055f60500039ab5000036e30700011b00000002163400004610100044ff0500017d24200002f2000006ce71400079cb500003886040001f2352000072a610004392230004392300007bc7600000e773200016132000025ce23000041a510006a6a600005ffb500005643730003886060002a02350000fb35000077020700001ba300004093600001602070002cd50500011ba400003212370006a873000002c6020003322400003b6f410003bdb6000051a20700055e37200055234000051a20500025c5050001c6b5000001e61500071834000031e6050000fa3300001feb6300002220000047c206000509b5000018f40200001e101000394704000037b6100073ba0400026c23500031a70400010b0000007a8a6000005d3600001dc3310001183600006407600002ff3600002bfb51000194b30000735b300002672250000062030001070000004e263000000771500001570300022bb6300043cb500001b53300003272400004d1b5000044360400047e3610000376140001d63520002cde5000033223600054e3710006faa050002cdf040000a9604000082f1500042370500001210000003ab3000000ab510001947600003703700001c81040003df2200000c332000028022500050271400062a10000048e1000002cde250000052000002316050003272300005423730003453620000a9703000357b50000346b300002123030003ae70400073ae04000468b6000001e61200013a6030003a660500002d61200028523000031e6210005f6b600004ac2250001c810500014f20500001f2240000403730003f8320000357b6000010b6140006607050004287060002d17250000793700000ce22000024e23500010ba6000000e1000004cf6150006d1a4000031c2260003ac1000005f8b400002cde4300071ce3000033ca2600010660600063d100000002a400006691000002ee2370007223200000e700000021e610000109e04000408b5000003aa600001bc1010002985020002ea2270001ac10300073ae050000b22370006b070400005f3700001bda500005272200002692350001c84010002f73600006b8b6000031b2060000d5b6000069e60500027c207000300625000203b610007187300006cd100000004100000598a020005e0a6000011ba300000ef3400001ac1050006f227000038123000063db500000db3300000df00000072c10000072670400068850000048d3500000dd000000051b600001222300000197060000787350004b3b5000048423200054d6040001143700004a863100019d3200000d800000039c20300059bb600003f22410001c6b6100031f3600000d50000001e2a400002552210000e73410004b5b500003c33700004782350002fd32000011a603000082e540006d77400000d20000004a16050003f51000004e2a0200001836200001240300021ca40000298e5200013e32400015f323000502a60000662f0300002470400017c6040001797040000a42230001c8a21000207a61000015a600000812600004d7a6000072c7040002c823200018f1050002e462500018e1040000df63500043935000014c760000089237000343b500003b610200030536000070bb3000021e2140000eb2300000bd00000009b323000041a5000038b6040000d53500002e02200002bba06000006703000672a050004672350000832370000d2a300005e0b6000015276000018f10200070722000018e1050002cdf540001fea51000315b4000039f3730007a9b500000cc360000298e140006de7040002947140003fb3230002e022600058636000000036000000730100048f6050000503030002be3200001d63300006c170400029e330000749a5000044ea040000b0e0100041db03000761f4000035da600002136060003097040000a900000049c76100020c235000200b300002f33070000a600000021e101000602a4000038da4000074d66000045835000025c50400036032300046db3000018f4030004d72500007116060001d22210001b022000035c1000001f03500004e437200022b10000066bf050002cde5300000276000036636200017623000011ba6000000ab61000539323000190b6000010ba500004f62500000ab3610002c723700029e2270001cf303000688e50000526b6000004bb40000761f030002cde0400044f5030004b1a50000298f0400008d00000006822000040d35000047c2070004cbf050005002200000247050007aa22000047c20500006ca50000256260000081a200002a8210000126a300003727040006d7b500001d835000072de400000b922100039eb3000009b3500006fa60600002d7160005267150003cea500003ceb30000215b600001683400000820000004a663400025ce54000297a6000015771400007e302000266a600002df60400048ca210000a67040005097040000572270001ae2250003e5a400000eb22000015b30300013433000079cb6000000f2020001b2b6100007b00000001e6100003fb3400001e82060000e237000049c6340002ac2360000dda3000017c70400021a2060002bf1000001032130002ab2260007ace0400027f2320000052300000c23300001e2b600001c8e4300045823000017ca2100066be050004436310005973200006ee6120000232300003bdb5000017c10000001564000078bb5000016d2030007acf050001c850500021035000007a3600004c4f020004436050006f86050006a660300006c000000249360000498b5000078b76000058f6040007a8b5000044fe1300044e6040002cdf2400021cb50000298e24000549303000201a4000007c61200000a7350001952260000a97050001107050000197050001932250006dab5000049c36100002d71400003aa30000190a60000520a300005ff75000003523200066bf0300001920400010bb6000026c23700000d3100000ca24100071cf300000fb23100027c20500013210400043eb6000002d6150005cf6060001bc75000028d23700010e3240003dd340000428615000267227000082e020005267120003b6e4300047e1010004c4f030000f9a4000013210500005a000000137350000012e5100016020600044fe43000598e0200006936000015a203000501650000226a600000e77510003453720004002260001c840200006236000002c70500048237100001835000073320300038da500002667050002ec3300000dda400006f8604000384205000315b300004027500000312030001e32030001de2250002cdf310001bc61200017cb310000d93420002137040002c137000052110000004b000000598f050003a66060005132130002913500000470000006b0b5000025cf4100004100000004023000016723000024e2320007b12030003bc3710003f3214000315b6000030c36200055e32000028936000005a635000081a60000792360000118340000082f5200044f6230005f420700003b00000003a00000018fe510000f1b6000057d3050003eb2250005386030001a42250003eb320000296b400005c4b50000298f51000082e530003fa21000004c35000000771400000421500012fb6100003700000053e25000005163400018f502000213715000109105000082e0300007261400002d0000000093200002f63730005cf60500047725000031f37000017ca5100012d3300004cb1000002cdf53000526b31000207b6000004163200034e22000045537200012ea410003b336000002400000074da6000060210000001c3200003371000003e9321000146a6000079ab500001b722300044f4000003186030000343210002512250000210000000f9a6000001e0000007bcb600004a8b600003b330500026a3700006e4a6000030960500049ca610003f822000053e27000003763500001b000000186224000730b500002876050002037140001094020003cc236000019000000298f4300030537000058f715000521b600000f6230000298e040000150000003412030000dfa0300018f404000012000000297b6200020710000057d37000003023000066be0400042363100021e2160006de1000000592500004c4e0300025ce4200079c340000240226000146b6100000b000000521a6000006c7030000ef3500006a6a4000000a000000007000000020361000006000000143b400001bb213000394604000453240000143b500004cbe010007ac1000005386040000652430003187030000020000002513500006a737000024221300044b25000031f32300050910100034ab6000058f614
  | 7 => 0x3106000004e04000019e4000000440400001ea6000002ff1000000bf20000003706000021e4100002cf50000020f10000008b6200000ae23000028f30000022f53000000f6400001d10600000a506000009e5300000340200001435000000210500000950600001860300000910000001a50300001f402000002106000001405000020e1400001e500000029e30000018e63000006b6200000d400000008e5300001a603000030e5000000060300001ca6000000a40400001c103000008506000004e03000022400000000f6300002ae40000002401000009401000021f32000007e23000020b60000000e6100000da6000001fe2300001ae51000020f04000008f50000024e6000000ff4000000750600001ee13000007e0500001d405000022604000014101000018e0300000750000001ae1300000c501000024e40000006e1300001a760000017e61000016e0300001b40500002ef60000006506000008404000016e63000017f0300002fe10000020f5300000d71200000b50500001ae4300001de51000007401000021f65000005e53000027e40000005e0400001950000000c40000000550200002326000000062100001b503000004e1300001ff41000000406000006405000012f2000001ef4200000110300000360400000450600000be6500001a62300000af60000014f60000001105000020f26000003e41000024f4000000fb50000024f5000000ea4000000a505000021b40000020e60000005401000003506000015e6200001c40500000b40000002140000001850300001be6000000e60200000950200002250000001df4300000570500001a360000001402000000e5200000440500001af50000021a3000000df5000001ff65000012e5000001ae6000000fa3000001ef65000024e03000003203000023a50000024624000011602000002a2100000ae65000002e5300000460600001ce5300000850200000340300002050400002ff30000009e6200000de30000002506000014e23000005203000018e1500000bb4000001750100000310000002c500000007505000018e5300000ae4100001df26000016503000005703000018f0500000bf50000009e1400002f710000013e4000003010000002ff4000000010400001475000001f50300001a406000008e62000006502000029f1000001b10200002040000001e50300000de50000027f20000002404000018e43000000106000004705000023500000024b60000007e65000017e54000008e4100001ff5000001a10300001cf41000007e04000020f03000016e5400001ab50000013e41000016100000005506000017e41000013e5000000c60500001a50100001fe62000000401000029b40000016e4300000a40000001ef50000006e62000020e0400000960400001d501000012e5100001ee6100001f604000007e14000018623000010a60000004502000009f5400001b105000015502000010b30000010100000017e31000009400000023a6000000c704000006e54000027f10000016e13000021f60000021e60000011e5200001f400000005e2600000ff3000002db6000000350500001d60400001ef12000000a21000001e3100001cf6200001de2500001ae2300001e400000008f5100001c604000004e62000001505000017f0400000b500000002602000020705000008f24000008a60000005e14000017621000015e5400002f610000014503000007f2400000b623000016623000010e4000001eb30000015e42000029e10000007f51000003e65000022f04000004e5400001df53000016b5000001d50500001910000001b40400000250200002db5000002171000000fe60000006f1400001de0300001760400000840000000ce03000001500000006f25000001e40000015e3200001c503000003e32000016500000014e51000007e5400000720500002df30000018406000005f54000014e1300001be4200001a10400001d400000002e62000002a60000013501000007400000005f6100001cf05000006e24000026e30000004f1400000d71000001810300001560200001250100001ce65000002705000000e43000004f25000018505000014e43000029b30000002e41000003206000006f1500002db40000000506000003f42000005e64000017406000021e50000026f1000002834000001150200000460500001640600001a10600001e614000003f53000016e60000002e0500000640000001cf51000007a2100002af20000010e5100001c505000004e24000005f51000012f40000012e43000013e3100001bf3000000fe62000017101000016f50000018e23000005e06000021610000012e31000008b60000000402000017e04000016103000004f15000017504000014603000005e65000003e52000000a4000002af30000001504000016504000002f51000011e43000006605000013e21000012e2000001910100001cf63000002f24000004e21000012e21000011e32000003f43000007b6200000ee52000014e6000002e703000001e5000000540000001a40500001540600001bf65000017e2100000d610000003e54000001e54000008e03000011e02000000650000004f65000006b61000002e2100001df06000016e23000003a05000003f03000019104000015102000004400000018104000002f5400000b102000009f06000020e0500001ae54000003f63000029b2000001550400002fa20000008f03000014f20000002e2500001d500000003f54000024f0300001b50200000b703000021f3000000050500000b603000022e0300001050100001c40000001410300000cf0500000340000000fa40000018106000014100000017103000023f50000015e02000022f06000002f6400000f50200001450100002ff6000001df04000030b50000016101000001f3200000460100000360600002875000001fe0300001be64000002f2500000910100000de1200001af13000023a40000000e65000013404000010e24000012405000021f2000000e50200000ff50000002f1300000fe54000013f20000010e41000014e63000011a4000001710600001bf4000000ae0400000bb60000001e42000000e2100001310100001b504000005f0600001610600000fe4200001de0600000ce1300001840100000410000001350300001210100001140500000710100000fe30000010e3100001af2600001510300001250300001c62100000fe3200002070400000ee4000000be53000002400000001e4300001bf6200001110200000ee02000021f1000001fe6000000fa20000018e1400000de6000001150300001de05000014e03000013e51000000f4100000e702000017405000014e50000003603000000f5200000f612000016b2100000510100001410400001640500000ee32000018100000015106000009a0400002833000001a50400001ff03000018621000001f4300002fb2000000ae53000000b40000011e62000010b50000017e5300002cf60000009e23000000e5100000d502000016e51000027e10000001f21000010e60000015706000018f53000017a2100001ae2500001ee4000002fe4000000d614000000f42000024e5000001ef10000022e05000010f30000010500000006a60000018500000030f4000002cf3000000260300000362100001ff60000013102000001e10000008e2300001bf5000001540500000c503000009500000000e5400001210200000db3000000de5400000db40000008a4000001af53000021e10000000f03000007e5300001ee20000028b5000001a50500000de42000001f4200001040500000b503000017f41000018f2600000f406000011100000000f62000016f43000014500000006e23000015e5300000aa60000001f5000001a500000029b5000001310400000ce65000030f6000000de32000010101000014405000005e03000000f5400002cf4000001210500001af2400000ce5300000f10200001050400002850000002af50000004703000005e6300000f50400000be4200001eb5000001ef2000000e405000015605000003f05000002500000000f1300002fb50000016721000001e30000017f2600000be23000011105000004e2300000ce43000014e5400000a503000018504000009605000016f2600001ee1000000950300002210000002070300002fa6000000e102000010e61000015f42000019f3000000e500000023f40000012e30000003e5100000be13000016a50000013500000000e6000000fe12000029e50000009621000003f0600001d60300000ba40000002f03000000f51000012404000030e60000000a50000006704000018e2100000ae2400000850300001cf0400000bf40000016b4000001a100000017503000009e5100000ae4300001650100000862400000750300001e613000011b60000011404000009e1300001af63000014f13000030e3000000ee62000002e23000015f06000012e42000018f1300001850100000ce0500000ae13000006503000008e5400002e704000021b60000021a60000017e2500001010300001af04000009e43000028b40000008e4300000d500000016e25000006b60000011e4000000f103000006625000007e2100000cf0400001b400000024b40000024b50000005503000007e13000018f24000014f62000002604000007f06000028b60000017f5100000d102000012e1000002e350000008e13000006e15000013f3100001550300001750500001fe50000003204000004503000016f5300000d504000016e5000000cf1000001650500000ce04000006e53000012f3100001010500002ae3000000ba4100000e103000007e43000006100000022f03000010a30000009f0500002310000001ce0300000f106000014e04000026e10000003501000005e51000000102000019f40000008b40000029e60000016b60000016f4000000b40500000c103000006e43000000b50000017f23000011f32000015e05000005e1300001a750000026f5000000c505000004e15000007603000005f05000016f21000014504000009e0400000de62000003e04000013f5400000aa50000028b3000001a704000004e5300000571300000b103000001e4100000e105000002b6000000f716000005e43000007f05000003e4300000b50200001ae5000000aa21000015f5200000250300002876000000fe4000001ff04000015505000010f20000005a03000003e31000018f63000004e43000014e6500002d500000004e06000021e2000000ce2300000f40500000a405000011f65000021a50000027f40000005f03000009402000003a0300001d100000003e2100001350200000be6300000a603000015f03000002e54000010e2300000a103000014f5300001250200001450500000d10300000fe5300000a504000009103000002e4300000e40400000040000001a403000003500000017f61000029a30000008f20000008e6000001a350000000b60000009501000004f05000016f63000016f60000013f4000001ea6100001150000002ce50000007405000002e1300000670500000f615000008103000014f64000000e5300001aa5000000c10400002fa5000000ee4300000850400000ae6300000af5000000d101000006f2000000fe20000007103000030f3000001e71200001ef40000009e63000010f4100000360500002e500000013400000011e6400000b10100000750100001d60600001f60300000ff42000012f41000001501000016703000030400000012504000006103000023e03000005406000007a05000015f6200000650500000c101000008e63000010f50000011f4200002e360000004402000013f52000003601000000e03000011504000021b3000000510300000ef02000007e6300002fe30000010f6500000f713000029a4100001760300000b10500001d60500000550100000d40500000ff1600000010000000a10100000340500000410300002961200002ef5000000c721000006e63000009104000014f2300000450500002ee03000011f6000002cb50000008f6000000310100000bf0300001fa6000002de40000001e2100000de5300001840300000c40600000350300001cf6000000be0300000ef65000005e2300001a400000021b2000000810100001050300000240200002260300000a10500000050300000f503000004e63000029e20000004706000004f0400000b404000009102000016f0300001ef60000007104000003704000009603000026f4000000ce64000002103000013f4100000c100000006e05000003e6100002fe51000017401000002504000010e62000006104000012f51000004e05000016403000000e42000004715000003a0600000810200000fe1500000da4000001ea40000028e6000000be41000017e0300000e50300000db1000000df42000000240000026e2000000bf6000001ae04000000e23000029f6000001470400001ee30000009606000003a21000009703000007105000001f30000011f52000018f06000002e60000017705000007606000004a2100000510400000a402000010f2100001050200002ee5300000db20000002e6300000ff5200000940500001ea20000002f05000000e1300000410400000ea6000000f505000010b4000000610200000ee6400002de5100000cf53000026e40000029e4000000fb2000000df6100002470300000ae2100000310200002eb6000002ce60000015402000008405000010f6300000bf23000005106000009e5400002ce51000018f0300000140400000ef4200000ff1300000e504000007402000021f5000000df3000000410200000df4000001eb20000018e2500000cf2100000ba6000000110100002de60000008e5100000ce06000006f1000000210100003050000000140000000da1000000572600000310500001440300001ce0500000d50300001cb6200000ef6300002450000000bf6500002f400000007e2400001c60300000c706000017f0500000af43000000201000009f1300000810000000540500002260500002ae20000017e24000006e14000010e30000016e2400000de6500000c50400000be50000001e5100000440100002c10000000210200000af04000010f5100000a10000002e503000001f2000000fa50000008f4300000ff62000005e5400001340100000040500002d501000003b6200000b50100000af65000003404000003e06000005605000027e3000001570500000df52000012401000007f13000009f62000006603000004e1400000d50500000ce2600000010300002c50100002e40000000450000002be02000006f53000016e4000000050200000ef5200001df05000011402000003e4200000be6400002de42000004725000015e04000007f04000023f03000018614000008f6200002fb3000000cf6300000240500001710000000df6300000110200002d40000000c50600002fa5100001570200000a501000018400000014f04000005f13000007f6500001fa50000011a6000000ae60000029e5200002ce4300000950400002362100000bf4300002fb40000004624000008e4000000660400000b504000000e63000004f5300002ce31000002e51000006f6200000be40000014e6100000cf24000010b21000006e6000000ae6200000110400000850100001c500000003f31000028e30000009e6500002c400000003e03000017f25000028e61000001f10000013e30000005f2600000462100000bf6100001e710000016f25000007504000014703000009e0500000f71000000af23000004f6200001af6000000560200000a502000007703000008e65000009f53000006504000000e4000001f50000000262100000950500000df12000013e10000028350000013e53000002f43000000101000017500000003f65000007e6200001740000000f61400002b502000001403000016f23000028e40000030e4000002db3000000550400000af61000008f5300000fb60000016400000008505000010f10000012f10000006e6100000ea50000009f6400000cf13000027e41000015f0500000450400000f402000011e6300002a400000007f2300000750200002df60000029502000000105000013f10000002f62000001e3200002be54000017706000005a2100000bf53000005e25000006f13000003502000008f61000004f03000002e0300002be42000006501000009205000006703000021a2000001e61000001ab60000004e6100000e40200002ae32000006f0400000f610000014f65000007f6400000d61200001eb40000015f02000029e4100001300000000c703000005f5300002850100002d10100002be32000015e0300002df50000005505000003e64000029e12000012000000022f05000005100000006f64000018a21000002501000004f1300000450100000af5300000040400002c101000023102000009f23000004604000029e32000000601000014f63000003f41000009f04000028e54000005f2400000ae50000003504000018713000012e40000014e64000006f60000018101000030f50000028e41000002e65000025e52000004f64000007204000000e4100000f71500000ff10000017f06000008f23000008f4000002df40000015400000026e50000027501000007621000001f54000028e31000003f62000007f53000002f53000014b50000010e64000021e40000010f40000011f64000002505000006500000024e5300000d40200000fe14000006615000007e03000013f51000014f03000004603000006f2300000ae03000013e5200002ee5000002de5000000f71200000ff20000027e32000014406000029f40000027f3000001eb6000000f613000026501000000f23000027e21000002f6100001c60500002ef0300002fe2000000c403000001502000028100000005f6300002b40000000ee60000027e20000011f62000001f40000011e60000003a04000004f23000008623000021612000000f40000023e5100000b403000022e0600001440000001ea3000002a404000010b60000026e4300000fe10000028e50000029405000001e53000026e31000003f51000013405000009a21000000f65000010000000005604000002e0400000f00000002550200000760500002fb6000000da20000007100000029102000023603000026e21000008b50000001f3100002940000000de4000000db60000022e1300000150300000df1000001062300001140600002840600000a40300002de30000002f23000013e4300002450300002050000000fe50000009403000000602000012f5000000c500000002f04000025e04000010f62000006f05000029a50000012e53000000501000010e50000005f0400000ff15000028101000025e4200000df2000000de6400002ce30000001f52000028504000002f6000002cb60000008403000029f30000011e53000024e24000021e52000025e32000000e64000007403000024e43000013f30000010f6100000025000000ef6400002cb3000000ce25000010e6300002350100002740400000ff12000028400000028a4100001210400001c10000002366000000fe1300000640300000af03000022e04000005621000024e13000020e63000000f4300001ee50000021b5000000be62000000504000014f50000009e0300002ff2000002710100000de1000002874000000ab60000011104000000e50000027502000005403000003e0500000ef62000023e4200001110600001fe5100000d00000000ee63000022503000001f4100001ee52000023e2100000440300002cb4000001ee60000000f61000009e0600002fa40000009f03000010406000011400000029a6000002836000002610100000f500000024f60000023e5000000ae6400000cf0600000be60000027e51000003401000023e31000026503000018f0400002ae1000000c000000009e6100001de63000020f60000022e65000007604000029f2000001df0300001760500001760600000df65000022e53000021502000023f6000000b000000010e54000013f5000002540500000e40600000ff60000008e6400001af03000007e0600000fe64000002403000026e51000022e43000002605000004f06000007e6100000cf2600002510200002050300001cf03000021e4300002ff5000002550400002440500000df62000000f53000021f40000001e20000005725000013e2000000de63000000f50000006e65000018605000021e3200000ee50000003f0400000bf6400000a00000002262300001072100002fe60000021e3000001010200002410300000bb5000000900000001f50100001f10000000f10500001e50200001ce21000010106000023e60000024504000020e15000021e1200000db50000005e2100000cf23000025e6200000f10100000ce24000020e5300000a500000026102000017e05000017e06000030b4000000a621000004e6500000800000001a703000010403000018e0500000bf6300002340500000da3000000850000001fe2400000af6200001d50300000be6100000f40300000e10400001ee14000020e4300000d40600002410000000fb40000007000000024e63000003e63000009f6500001fe4100002ee0400000e10600001ee4200002310100000560600000140100001ce6000000600000002350200000da50000000f6000000320500001fe31000030b6000000070300000e40300001de54000008f6500001ee3200000cf2000002240100002af1000002510300000af6300000de1400001de43000002e6400000b10000000ae61000005000000009f63000007f6200002ef04000009e6400000b406000018604000022103000023e61000023a2100000400000001de13000022505000006f61000021a41000006e0300002873000000ce15000008f6300001c501000025105000020e03000008e6100000300000002e75000002140500002d100000005e05000007f63000005f25000008e5000000461400000d10500000be5200000c603000010f60000007e64000029a2000000040300000d10600001fe04000018e0400000a406000022e23000021102000004f61000024105000006f6300001040000001ce54000000a60000009406000021503000006e64000029710000020406000020f0500000fe5200000860300000050000000200000001ce41000029f5000002310300000c10600000cf0300000d40300000f400000006e04000003f6400001be5000001436000002ce40000025400000005f2300000c102000028f50000020103000029b60000008406000005e2400000870300002af4000000ae5400001f40500001a10100001ce3100000b104000020505000004f6300001e405000009e21000021e6200000ee42000007406000004e6400000b106000007f0300000c40400002ae5000000e50600001ef30000023105000024f2000001de04000002f6500000570600001f101000022104000018606000003f61000029a4000001e10200001ca2100000640600001f504000003e6200000422100002e10000000bf10000008e2400001e50400001d406000021a40000009a05000020e2300002fe5000000561400000e400000007e5100000a10200002440000000540200000064000001d10300000910500000a10600002961000000db6100000fb30000002f6300001d50400001fe61000018e06000009106000006e25000004406000002e6100002110100001ee6200002340400000100000002ee6000000a401000000e62000008105000023e4000002eb50000026f20000026f30000003406000009404000005e6100001b50000000cb21000008106000010a4000000de52000007102000006f0300002010400001de2300000fa60000023e43000004e2500000d50600002fa30000012f3000000de2000001ce0400000710600002110500000a60400001ae6300001c402000008f10000022406000006101000020100000002100000001f5300000240600002e76000000df60000003e53000028f4000000610600001f10300001be4300000ce6300000740400001e103000014b6000000c70500001c10100001be3000000c50200000d40400002010600000510500001c504000022606000022e64000006404000008a41000028f6000000be43000007a0400000510200000550000001ea5000000410100000270300001ae0300002340000000b50600000000000001be20000001f5100000920400001d101000002e24000021404000004106000001e5200001f105000009b6200000560300000c40500001e105000014760000030b3000000540400000310400001ce61000016603000027f50000027e50
  | 8 => 0xe40000000500000000e32000000e20000000e10000000404000000100000000502000000e50000000101000000104000000403000000e31000000f20000000f54000000501000000e53000000f30000000503000000f51000000f40000000400000000e52000000000000000f53000000f50000000e51000000405000000e42000000103000000105000000401000000e30000000505000000402000000504000000e54000000e21000000f31000000f42000000e41000000f32000000e43000000f52000000f43000000f10000000f41000000102000000f21
  | _ => 0
def Z_I (s : ℕ) := bar 257 (Sgen 257 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 3 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 3 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 28 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 28 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 142 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 142 0 = true := h_4_0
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
theorem h_5_1650 : span (Z_I 5) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1800 : span (Z_I 5) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1950 : span (Z_I 5) 58 1950 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 2008 0 = true := (@span_join (Z_I 5) 1950 0 58 (@span_join (Z_I 5) 1800 0 150 (@span_join (Z_I 5) 1650 0 150 (@span_join (Z_I 5) 1500 0 150 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500) h_5_1650) h_5_1800) h_5_1950)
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
theorem h_6_4800 : span (Z_I 6) 30 4800 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 4830 0 = true := (@span_join (Z_I 6) 4800 0 30 (@span_join (Z_I 6) 4650 0 150 (@span_join (Z_I 6) 4500 0 150 (@span_join (Z_I 6) 4350 0 150 (@span_join (Z_I 6) 4200 0 150 (@span_join (Z_I 6) 4050 0 150 (@span_join (Z_I 6) 3900 0 150 (@span_join (Z_I 6) 3750 0 150 (@span_join (Z_I 6) 3600 0 150 (@span_join (Z_I 6) 3450 0 150 (@span_join (Z_I 6) 3300 0 150 (@span_join (Z_I 6) 3150 0 150 (@span_join (Z_I 6) 3000 0 150 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000) h_6_3150) h_6_3300) h_6_3450) h_6_3600) h_6_3750) h_6_3900) h_6_4050) h_6_4200) h_6_4350) h_6_4500) h_6_4650) h_6_4800)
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
theorem h_7_1950 : span (Z_I 7) 35 1950 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1985 0 = true := (@span_join (Z_I 7) 1950 0 35 (@span_join (Z_I 7) 1800 0 150 (@span_join (Z_I 7) 1650 0 150 (@span_join (Z_I 7) 1500 0 150 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500) h_7_1650) h_7_1800) h_7_1950)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820294549632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 257 9 (fun x : Fin 6 → Bool => (17215830820294549632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (7 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820294549632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [12, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [14, 10]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820294549632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_78378__k10

theorem PEqualNP.Outside.V_meta_78378__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820294549632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820294549632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78378__k10.upper, PEqualNP.Outside.V_meta_78378__k10.lower⟩
